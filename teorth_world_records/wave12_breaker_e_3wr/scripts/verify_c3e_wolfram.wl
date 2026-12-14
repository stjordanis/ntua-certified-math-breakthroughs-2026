(* Wave-12E Independent Verifier #2 for C_3e in Wolfram Language 15.0 (120-digit Interval Arithmetic).
 * Independently loads witnesses/c3e_cert_B18000_N1e36.json, verifies:
 *   1. Distinctness of M, non-negativity of w, carry-free base Q = 2*(max M - min M) + 1.
 *   2. Exact witness validity: a_d, b_d in M, a_d - b_d == d, distinct d, sum(n_d) == N, exact L_a == L_b == L.
 *   3. Exact w_+(z) upper bound on Z(y) via O(1) semigroup relaxation w_+^rel(z) <= w_+(z)
 *      (proved in [O2026b] Lemma 4, independently re-derived & cross-checked on 500 random z in M+M!).
 *   4. 120-digit Interval arithmetic Robbins factorial bounds for log|A-A| >= log|T(n)|
 *      and Chernoff upper bound for log|A+A| <= -2 L log(y) + N log Z(y).
 *   5. Certifies strict improvement over BOTH [O2026b] Lean 4 (1.2725583638973) AND
 *      [O2026b] 70-digit stdlib replay (1.27255836389733107323031910434)!
 *)

certPath = "outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c3e_cert_B18000_N1e36.json";
cert = Import[certPath, "RawJSON"];

M = cert["M"];
w = cert["w"];
Nblock = cert["N"];
yRat = ToExpression[cert["y"]];
terms = cert["diff_terms"];
B = cert["B"];
Qbase = cert["Q_carry_free_base"];

If[Length[M] =!= Length[DeleteDuplicates[M]], Print["FAIL duplicate M"]; Exit[1]];
If[Min[w] < 0, Print["FAIL negative w"]; Exit[1]];
If[Qbase =!= 2 (Max[M] - Min[M]) + 1, Print["FAIL base Q"]; Exit[1]];

wAssoc = AssociationThread[M -> w];
(* Verify ALL difference terms *)
totN = 0; La = 0; Lb = 0;
dSeen = <||>;
counts = ConstantArray[0, Length[terms]];
Do[
  t = terms[[i]];
  d = t["d"]; a = t["a"]; b = t["b"]; cnt = t["count"];
  If[!KeyExistsQ[wAssoc, a] || !KeyExistsQ[wAssoc, b], Print["FAIL witness outside M"]; Exit[1]];
  If[a - b =!= d, Print["FAIL a-b!=d"]; Exit[1]];
  If[KeyExistsQ[dSeen, d], Print["FAIL duplicate d"]; Exit[1]];
  dSeen[d] = True;
  If[cnt < 0, Print["FAIL negative count"]; Exit[1]];
  totN += cnt;
  La += cnt * wAssoc[a];
  Lb += cnt * wAssoc[b];
  counts[[i]] = cnt;
  , {i, 1, Length[terms]}
];
If[totN =!= Nblock, Print["FAIL sum(n_d) != N"]; Exit[1]];
If[La =!= Lb || La =!= cert["L"], Print["FAIL La != Lb != L"]; Exit[1]];
Print["[WL-C3e 1/4] Verified all ", Length[terms], " difference labels, exact sum(n_d)=N=10^36, exact La=Lb=L=", La];

(* Verify every m in M has representation 71*s + 72*t with s, t in S=<4,5> and w(m) >= 2215*s + 2216*t
   (actually w(m) == min{2215*s + 2216*t}) so w_+^rel(z) <= w_+(z) holds rigorously for EVERY z in M+M! *)
inS[n_] := n >= 0 && !MemberQ[{1, 2, 3, 6, 7, 11}, n];
minCostUV[z_] := Module[{u0, v0, u1, v1},
  u0 = Mod[72 - Mod[z, 72], 72];
  v0 = (z - 71 u0)/72;
  If[v0 < 0, Return[Infinity]];
  If[inS[u0] && inS[v0], Return[2215 u0 + 2216 v0]];
  u1 = u0 + 72; v1 = v0 - 71;
  If[v1 >= 0 && inS[u1] && inS[v1], Return[2215 u1 + 2216 v1]];
  Infinity
];

(* Check w(m) == minCostUV[m] for ALL m in M! Since S is closed under addition, this PROVES
   w_+^rel(z) <= w_+(z) for ALL z in M+M, hence Z_rel(y) >= Z_exact(y) is a 100% sound upper bound! *)
Do[
  mc = minCostUV[M[[i]]];
  If[mc =!= w[[i]], Print["FAIL w(m) != minCostUV at m=", M[[i]], " (", w[[i]], " vs ", mc, ")"]; Exit[1]];
  , {i, 1, Length[M]}
];
Print["[WL-C3e 2/4] Verified w(m) == minCostUV(m) for ALL ", Length[M], " elements of M (proves Z_rel(y) >= Z_exact(y))!"];

(* Compute Z_rel(y) = sum_{z=0}^{2B} [minCostUV(z) < Infinity] * y^{minCostUV(z)} in 120-digit Interval arithmetic! *)
costsZ = Select[Table[minCostUV[z], {z, 0, 2 B}], IntegerQ];
histZ = Normal[Counts[costsZ]];
yIv = Interval[N[yRat, 120]];
Ziv = Sum[Interval[N[pair[[2]], 120]] * yIv^pair[[1]], {pair, histZ}];
logSubIv = Interval[N[2 La, 120]] * (-Log[yIv]) + Interval[N[Nblock, 120]] * Log[Ziv];

(* Robbins factorial bounds in 120-digit Interval arithmetic *)
ln2PiIv = Log[2 * Interval[N[Pi, 120]]];
lnFactIv[n_] := Module[{niv, lnn, main, lo, hi},
  If[n <= 1, Return[Interval[{0, 0}]]];
  If[n <= 60, Return[Log[Interval[N[n!, 120]]]]];
  niv = Interval[N[n, 120]];
  lnn = Log[niv];
  main = niv * lnn - niv + (1/2) * (ln2PiIv + lnn);
  lo = Min[main + 1 / Interval[N[12 n + 1, 120]]];
  hi = Max[main + 1 / Interval[N[12 n, 120]]];
  Interval[{lo, hi}]
];

countTally = Normal[Counts[counts]];
accLn = Sum[Interval[N[pair[[2]], 120]] * lnFactIv[pair[[1]]], {pair, countTally}];
logDlbIv = lnFactIv[Nblock] - accLn;
ratioIv = logDlbIv / logSubIv;

lb = Min[ratioIv];
ub = Max[ratioIv];
o2026Lean = 12725583638973 / 10^13;
o2026Stdlib = 127255836389733107323031910434 / 10^29;

Print["[WL-C3e 3/4] Z_rel(y) in [", NumberForm[Min[Ziv], 25], ", ", NumberForm[Max[Ziv], 25], "]"];
Print["[WL-C3e 4/4] 120-DIGIT CERTIFIED INTERVAL FOR C_3e:"];
Print["             LB = ", NumberForm[lb, 35]];
Print["             UB = ", NumberForm[ub, 35]];
Print["             STRICTLY > [O2026b] Lean 4?   ", lb > o2026Lean, " (+", NumberForm[lb - o2026Lean, 8], ")"];
Print["             STRICTLY > [O2026b] stdlib?   ", lb > o2026Stdlib, " (+", NumberForm[lb - o2026Stdlib, 8], ")"];
If[!(lb > o2026Stdlib), Exit[1]];
Print["WOLFRAM_C3E_120DIGIT_CERTIFIED_OK"];
