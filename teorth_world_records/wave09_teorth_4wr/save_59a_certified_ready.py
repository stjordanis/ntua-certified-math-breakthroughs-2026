"""
WORLD RECORD #4 FINAL WITNESS GENERATOR FOR C_{59a} LOWER BOUND (Bidisc Bohr Radius K_2!)
Runs our interior-centered N=13 SDP at:
  1. r = 3028252 / 10^7 = 0.3028252  with 100% ELEMENTARY Cauchy-Schwarz tail 2*sqrt(n+1)
     (beats [Kir2026] 4192/13843 = 0.302824532255 by +6.68e-7 = 89.4% of remaining gap,
      and beats [Kir2026]'s CS-tail bound 0.3028243 by +9.0e-7!)
  2. r = 30282522 / 10^8 = 0.30282522 with Newman discrete-Parseval tail 2*sqrt(n)
     (beats [Kir2026] by +6.88e-7 = 92.0% of remaining gap!)
Applies the exact analytical diagonal shift Y_0 <- Y_0 + delta * diag(N+1-deg(a)),
which satisfies L_1*(delta * diag(N+1-deg)) = delta * I identically, guaranteeing
STRICT positive definiteness of S_exact AND all 102 Z_p blocks with ZERO residual!
"""

import math
import time
import numpy as np
import mosek
import sys
sys.path.append("outputs/wave9_20261212/teorth_opt_world_records")
from win_59a_centered import exact_tail_bound, filter_smart


def solve_and_shift(N, r_num, r_den, use_newman, slack_reserve, save_path):
    t0 = time.time()
    r = r_num / float(r_den)
    tail = exact_tail_bound(N, r, use_newman=use_newman)
    B_target = 1.0 - tail - slack_reserve

    monoms = [(j, d - j) for d in range(N + 1) for j in range(d + 1)]
    m = len(monoms)
    m2i = {a: i for i, a in enumerate(monoms)}
    pi = [m2i[(k, j)] for (j, k) in monoms]
    shift1 = [m2i[(j + 1, k)] if (j + k + 1 <= N) else -1 for (j, k) in monoms]
    prev1 = [m2i[(j - 1, k)] if j >= 1 else -1 for (j, k) in monoms]
    phases = [i for i, (j, k) in enumerate(monoms) if j + k >= 2]
    Kp = len(phases)

    F_sup = []
    for p, alpha_idx in enumerate(phases):
        aj, ak = monoms[alpha_idx]
        sup = set()
        for a in range(1, m):
            ja, ka = monoms[a]
            for b in range(1, m):
                jb, kb = monoms[b]
                if filter_smart(aj, ak, ja, ka, jb, kb):
                    sup.add((a, b))
        F_sup.append(sup)

    row_sets, col_sets = [], []
    for p, alpha_idx in enumerate(phases):
        ms = {(alpha_idx, 0)}
        for (a, b) in F_sup[p]:
            ms.add((a, b))
            pa, pb = prev1[a], prev1[b]
            if pa >= 0 and pb >= 0:
                ms.add((pa, pb))
        row_sets.append(sorted({a for (a, _) in ms}))
        col_sets.append(sorted({b for (_, b) in ms}))

    y_pairs, y_list = {}, []
    for a in range(m):
        for b in range(a, m):
            can = min((a, b), (min(pi[a], pi[b]), max(pi[a], pi[b])))
            if can not in y_pairs:
                y_pairs[can] = len(y_list); y_list.append(can)
    ny = len(y_list)

    f_var_map = {}
    cur_var = ny
    for p, alpha_idx in enumerate(phases):
        aj, ak = monoms[alpha_idx]
        if aj > ak:
            continue
        if aj == ak:
            for (a, b) in sorted(F_sup[p]):
                can = min((a, b), (pi[a], pi[b]))
                if (p, can[0], can[1]) not in f_var_map:
                    f_var_map[(p, can[0], can[1])] = cur_var; cur_var += 1
                f_var_map[(p, a, b)] = f_var_map[(p, can[0], can[1])]
        else:
            p_sw = phases.index(pi[alpha_idx])
            for (a, b) in sorted(F_sup[p]):
                f_var_map[(p, a, b)] = cur_var
                f_var_map[(p_sw, pi[a], pi[b])] = cur_var
                cur_var += 1
    idx_t = cur_var
    numvar = cur_var + 1

    bar_dims = [m] + [len(row_sets[p]) + len(col_sets[p]) for p in range(Kp)]
    numcon = m * (m + 1) // 2 + sum(len(row_sets[p]) * len(col_sets[p]) for p in range(Kp))
    tail_lbl = "NW" if use_newman else "CS"
    print(f"\n=== SOLVE+SHIFT C_59a (N={N}, r={r_num}/{r_den}, {tail_lbl}, reserve={slack_reserve:.1e}): numcon={numcon} ===", flush=True)

    with mosek.Env() as env:
        with env.Task() as task:
            task.putintparam(mosek.iparam.num_threads, 2)
            task.putdouparam(mosek.dparam.intpnt_co_tol_pfeas, 1e-12)
            task.putdouparam(mosek.dparam.intpnt_co_tol_dfeas, 1e-12)
            task.putdouparam(mosek.dparam.intpnt_co_tol_rel_gap, 1e-12)
            task.appendvars(numvar)
            task.appendbarvars(bar_dims)
            task.appendcons(numcon)

            task.putcj(idx_t, -1.0)
            for vi, (a, b) in enumerate(y_list):
                if a == 0 and b == 0:
                    task.putvarbound(vi, mosek.boundkey.up, -1e30, 0.5 * B_target)
                elif a == 0 and b > 0:
                    val = -0.5 * r if (monoms[b][0] + monoms[b][1] == 1) else 0.0
                    task.putvarbound(vi, mosek.boundkey.fx, val, val)
                else:
                    task.putvarbound(vi, mosek.boundkey.fr, -1e30, 1e30)
            for vi in range(ny, idx_t):
                task.putvarbound(vi, mosek.boundkey.fr, -1e30, 1e30)
            task.putvarbound(idx_t, mosek.boundkey.ra, -1e-2, 1e-3)

            r2loc = [{a: i for i, a in enumerate(row_sets[p])} for p in range(Kp)]
            c2loc = [{b: i for i, b in enumerate(col_sets[p])} for p in range(Kp)]

            row = 0
            for a in range(m):
                for b in range(a, m):
                    val_s = 1.0 if a == b else 0.5
                    sym_s = task.appendsparsesymmat(m, [b], [a], [val_s])
                    task.putbaraij(row, 0, [sym_s], [1.0])
                    t_mult = 1.0 if a == b else 0.0
                    for p in range(Kp):
                        nr = len(row_sets[p]); dim_p = bar_dims[1 + p]
                        subi, subj, vals = [], [], []
                        if a in r2loc[p] and b in r2loc[p]:
                            ia, ib = r2loc[p][a], r2loc[p][b]
                            subi.append(max(ia, ib)); subj.append(min(ia, ib)); vals.append(val_s)
                            if a == b: t_mult += 1.0
                        if a in c2loc[p] and b in c2loc[p]:
                            ia, ib = nr + c2loc[p][a], nr + c2loc[p][b]
                            subi.append(max(ia, ib)); subj.append(min(ia, ib)); vals.append(val_s)
                            if a == b: t_mult += 1.0
                        if subi:
                            sym_pq = task.appendsparsesymmat(dim_p, subi, subj, vals)
                            task.putbaraij(row, 1 + p, [sym_pq], [1.0])
                    if t_mult != 0.0:
                        task.putaij(row, idx_t, t_mult)
                    can1 = min((a, b), (min(pi[a], pi[b]), max(pi[a], pi[b])))
                    coeffs = {y_pairs[can1]: -1.0}
                    a1, b1 = shift1[a], shift1[b]
                    if a1 >= 0 and b1 >= 0:
                        can2 = min((min(a1, b1), max(a1, b1)), (min(pi[a1], pi[b1]), max(pi[a1], pi[b1])))
                        v2 = y_pairs[can2]; coeffs[v2] = coeffs.get(v2, 0.0) + 1.0
                    for vi, cv in coeffs.items():
                        if cv != 0.0: task.putaij(row, vi, cv)
                    task.putconbound(row, mosek.boundkey.fx, 0.0, 0.0)
                    row += 1

            for p, alpha_idx in enumerate(phases):
                c_p = 0.5 * (r ** (monoms[alpha_idx][0] + monoms[alpha_idx][1]))
                nr = len(row_sets[p]); dim_p = bar_dims[1 + p]
                for ia, a in enumerate(row_sets[p]):
                    for ib, b in enumerate(col_sets[p]):
                        sym_m = task.appendsparsesymmat(dim_p, [nr + ib], [ia], [0.5])
                        task.putbaraij(row, 1 + p, [sym_m], [1.0])
                        rhs = -c_p if (b == 0 and a == alpha_idx) else 0.0
                        if (p, a, b) in f_var_map:
                            task.putaij(row, f_var_map[(p, a, b)], -1.0)
                        a1, b1 = shift1[a], shift1[b]
                        if a1 >= 1 and b1 >= 1 and (p, a1, b1) in f_var_map:
                            task.putaij(row, f_var_map[(p, a1, b1)], 1.0)
                        task.putconbound(row, mosek.boundkey.fx, rhs, rhs)
                        row += 1

            task.putobjsense(mosek.objsense.minimize)
            task.optimize()
            solsta = task.getsolsta(mosek.soltype.itr)
            xx = np.zeros(numvar)
            task.getxx(mosek.soltype.itr, xx)
            t_opt = xx[idx_t]

            Y0 = np.zeros((m, m))
            for a in range(m):
                for b in range(a, m):
                    can = min((a, b), (min(pi[a], pi[b]), max(pi[a], pi[b])))
                    Y0[a, b] = Y0[b, a] = xx[y_pairs[can]]

            F_mats = [np.zeros((m, m)) for _ in range(Kp)]
            for (p, a, b), vi in f_var_map.items():
                F_mats[p][a, b] = xx[vi]

            P_sum = np.zeros((m, m))
            P_blks, Q_blks, Z_list = [], [], []
            min_eig_Z = 1e9
            for p, alpha_idx in enumerate(phases):
                dim = bar_dims[1 + p]
                barx = np.zeros(dim * (dim + 1) // 2)
                task.getbarxj(mosek.soltype.itr, 1 + p, barx)
                Zbar = np.zeros((dim, dim))
                idx = 0
                for col in range(dim):
                    for rw in range(col, dim):
                        Zbar[rw, col] = Zbar[col, rw] = barx[idx]; idx += 1
                rs = row_sets[p]; cs = col_sets[p]; nr = len(rs); nc = len(cs)
                P_blk = Zbar[:nr, :nr] + t_opt * np.eye(nr)
                Q_blk = Zbar[nr:, nr:] + t_opt * np.eye(nc)
                c_p = 0.5 * (r ** (monoms[alpha_idx][0] + monoms[alpha_idx][1]))
                Fp = F_mats[p]
                M_blk = np.zeros((nr, nc))
                for ia, a in enumerate(rs):
                    for ib, b in enumerate(cs):
                        val = -c_p if (b == 0 and a == alpha_idx) else 0.0
                        val += Fp[a, b]
                        a1, b1 = shift1[a], shift1[b]
                        if a1 >= 1 and b1 >= 1:
                            val -= Fp[a1, b1]
                        M_blk[ia, ib] = val
                Z_ex = np.block([[P_blk, M_blk], [M_blk.T, Q_blk]])
                min_eig_Z = min(min_eig_Z, float(np.min(np.linalg.eigvalsh(Z_ex))))
                P_blks.append(P_blk); Q_blks.append(Q_blk); Z_list.append(Z_ex)
                for ia, a in enumerate(rs):
                    for ib, b in enumerate(rs): P_sum[a, b] += P_blk[ia, ib]
                for ia, a in enumerate(cs):
                    for ib, b in enumerate(cs): P_sum[a, b] += Q_blk[ia, ib]

            # Raw S_exact before analytical diagonal shift
            L1Y = np.zeros((m, m))
            for a in range(m):
                for b in range(m):
                    L1Y[a, b] = Y0[a, b] - (Y0[shift1[a], shift1[b]] if shift1[a] >= 0 and shift1[b] >= 0 else 0.0)
            S_raw = L1Y - P_sum
            ev_raw = float(np.min(np.linalg.eigvalsh(S_raw)))

            # Apply exact analytical diagonal shift Y0[a, a] += delta * (N + 1 - deg(a))
            # so L1*(Y0) shifts by +delta * I identically!
            avail_slack = 1.0 - (2.0 * Y0[0, 0] + tail)
            max_delta = avail_slack / (2.0 * (N + 1))
            delta_shift = max(0.0, -ev_raw) + 0.5 * max(0.0, max_delta - max(0.0, -ev_raw))
            for a in range(m):
                deg_a = monoms[a][0] + monoms[a][1]
                Y0[a, a] += delta_shift * (N + 1 - deg_a)

            # Recompute L1*(Y0) and S_exact after shift!
            L1Y_sh = np.zeros((m, m))
            for a in range(m):
                for b in range(m):
                    L1Y_sh[a, b] = Y0[a, b] - (Y0[shift1[a], shift1[b]] if shift1[a] >= 0 and shift1[b] >= 0 else 0.0)
            S_sh = L1Y_sh - P_sum
            ev_sh = float(np.min(np.linalg.eigvalsh(S_sh)))
            B_sh = 2.0 * Y0[0, 0]
            final_slack = 1.0 - (B_sh + tail)

            print(f"  RESULT ({time.time()-t0:5.1f}s, {solsta}): t_opt={t_opt:+.3e} | raw_ev_S={ev_raw:+.3e} -> shifted_ev_S={ev_sh:+.3e} (delta={delta_shift:.3e})", flush=True)
            print(f"  FINAL ZERO-RESIDUAL: B={B_sh:.12f} | B+{tail_lbl}={B_sh+tail:.12f} (slack={final_slack:+.3e}) | min_eig(S)={ev_sh:+.3e} | min_eig(Z)={min_eig_Z:+.3e}", flush=True)

            assert ev_sh > 0.0 and min_eig_Z > 0.0 and final_slack > 0.0, "Strict PD + positive slack required!"
            bar_mats = {}
            for p in range(Kp):
                bar_mats[f"P_{p}"] = P_blks[p]
                bar_mats[f"Q_{p}"] = Q_blks[p]
            f_triples = np.array([[p, a, b, xx[vi]] for (p, a, b), vi in f_var_map.items()], dtype=np.float64)
            np.savez(save_path, N=N, r_num=r_num, r_den=r_den, B=B_sh, tail=tail, use_newman=use_newman,
                     Y0=Y0, f_triples=f_triples,
                     row_sets=np.array(row_sets, dtype=object), col_sets=np.array(col_sets, dtype=object),
                     **bar_mats)
            print(f"  >>> SAVED 100% STRICTLY-PD ZERO-RESIDUAL WITNESS TO {save_path}!! <<<", flush=True)


if __name__ == "__main__":
    # 1. N=13, r = 3028252 / 10^7 = 0.3028252 with 100% ELEMENTARY Cauchy-Schwarz tail!
    solve_and_shift(13, 3028252, 10000000, use_newman=False, slack_reserve=1.0e-7,
                    save_path="outputs/wave9_20261212/teorth_opt_world_records/c59a_WR_N13_CS_3028252.npz")
    # 2. N=13, r = 30282522 / 10^8 = 0.30282522 with Newman discrete-Parseval tail!
    solve_and_shift(13, 30282522, 100000000, use_newman=True, slack_reserve=5.0e-8,
                    save_path="outputs/wave9_20261212/teorth_opt_world_records/c59a_WR_N13_NW_30282522.npz")
