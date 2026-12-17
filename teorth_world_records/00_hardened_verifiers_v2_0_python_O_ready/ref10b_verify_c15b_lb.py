"""
Wave-18 Hostile Referee #10B — Zero-Shared-Code Independent Verifier for WR-5:
C_15b (Dual matrix multiplication exponent alpha) Lower Bound > 233262811691165649905762705511 / 5e29
(conditional on [OAI2026] Section 12.1, Lemma 12.1 & Eqs. (12.6)-(12.9)).

Checks ONLY c15b_lb_cert.json from scratch (zero floats, zero asserts):
  - Strict JSON schema (no floats, no duplicate keys)
  - Exact script validity: 2 <= |k_t| <= 6, len == script_length, exact base_factors_b = prod |k_t|
  - Exhaustive coarse-word enumeration over all 3^m ternary words for m in {2,3,4,5,6} and all 3 centers
  - Dual simultaneous 1024-bit outward-rounded dyadic interval evaluation of BOTH:
      (A) Reduced recurrence Eq. (12.9): (rho, delta, D)
      (B) Unreduced 3-entropy recurrence Lemma 12.1 Eqs. (12.2)-(12.5): (rho, h_A, h_B, h_C)
    verifying strict center selection (no ambiguous overlaps), overlap of both enclosures at EVERY step,
    alpha <= 1 (so min(1, 2D/log2) = 2D/log2), and strict lo(alpha) > target_bound_frac > live [Du2026-15b]
  - Baseline calibration on [OAI2026] 7-step, [Var2026] 15-step, and [Du2026-15b] 34-step scripts
"""

import itertools
import sys
from fractions import Fraction
from pathlib import Path

from ref10b_iv import (
    IV,
    VerificationError,
    iv_exp,
    iv_log,
    iv_log2,
    load_strict_json,
    require,
)


def evaluate_script_dual(script: list[int], prec: int = 1024) -> dict:
    """Evaluate a completion script via BOTH reduced Eq. (12.9) and unreduced Lemma 12.1."""
    require(isinstance(script, list) and len(script) > 0, "Script must be nonempty list")
    one = IV.from_int(1, prec)
    zero = IV.from_int(0, prec)

    # Reduced state (Eq. 12.9)
    rho_r = IV.from_frac(Fraction(1, 2), prec)
    delta_r = zero
    D_r = zero

    # Unreduced 3-entropy state (Lemma 12.1)
    rho_u = IV.from_frac(Fraction(1, 2), prec)
    hA = zero
    hB = zero
    hC = zero

    b_prod = 1
    first_plus_seen = False

    for step_idx, k in enumerate(script):
        require(isinstance(k, int) and not isinstance(k, bool), f"Step {step_idx}: non-int k")
        m = abs(k)
        require(2 <= m <= 6, f"Step {step_idx}: |k|={m} outside [2, 6]")
        b_next = b_prod * m

        if k < 0:
            # B-centered completion
            rho_r_next = rho_r.pow_int(m)
            # Cancellation-free identity: (1 - rho)/(1 - rho^m) = 1 / (1 + rho + ... + rho^{m-1})
            geom = one
            r_pow = one
            for _ in range(1, m):
                r_pow = r_pow * rho_r
                geom = geom + r_pow
            delta_r_next = (delta_r.mul_int(m)) / geom
            D_r_next = D_r

            # Unreduced Lemma 12.1 Eqs. (12.2)-(12.3)
            rho_u_next = rho_u.pow_int(m)
            one_minus_rho_u = one - rho_u
            one_minus_rho_u_next = one - rho_u_next
            w_B = (rho_u - rho_u_next) / one_minus_rho_u_next
            w_i = one_minus_rho_u / one_minus_rho_u_next
            hB_next = hB.mul_int(m)
            hA_next = (w_B * hB + w_i * hA).mul_int(m)
            hC_next = (w_B * hB + w_i * hC).mul_int(m)
        else:
            # Inactive-centered completion: center i = argmax(hA, hC), tie -> A
            # Reduced Eq. (12.9)
            one_minus_rho_r = one - rho_r
            one_minus_rho_r_next = one_minus_rho_r.pow_int(m)
            rho_r_next = one - one_minus_rho_r_next
            z_arg = (one + iv_exp(-delta_r)).pow_int(m) - one
            require(z_arg.gt_zero(), f"Step {step_idx}: (1+e^-delta)^m - 1 not strictly positive")
            z_iv = iv_log(z_arg)
            delta_r_next = z_iv.abs_iv()
            D_r_next = D_r + (one_minus_rho_r_next * z_iv.max_zero()).div_int(b_next)

            # Unreduced Lemma 12.1 Eqs. (12.4)-(12.5)
            # Strictly determine center i in {A, C}
            if not first_plus_seen and hA.lo == 0 and hA.hi == 0 and hC.lo == 0 and hC.hi == 0:
                center = "A"
                first_plus_seen = True
            elif (hA - hC).gt_zero():
                center = "A"
                first_plus_seen = True
            elif (hC - hA).gt_zero():
                center = "C"
                first_plus_seen = True
            else:
                raise VerificationError(
                    f"Step {step_idx}: ambiguous inactive entropy tie between hA and hC"
                )
            h_i, h_j = (hA, hC) if center == "A" else (hC, hA)
            diff_ij = h_i - h_j
            require(diff_ij.lo >= 0, f"Step {step_idx}: h_i - h_j negative")

            one_minus_rho_u = one - rho_u
            one_minus_rho_u_next = one_minus_rho_u.pow_int(m)
            rho_u_next = one - one_minus_rho_u_next
            hB_next = ((rho_u / rho_u_next) * hB + ((rho_u_next - rho_u) / rho_u_next) * h_i).mul_int(m)
            h_i_next = h_i.mul_int(m)
            z_u_arg = (one + iv_exp(-diff_ij)).pow_int(m) - one
            require(z_u_arg.gt_zero(), f"Step {step_idx}: unreduced log arg <= 0")
            h_j_next = h_i_next + iv_log(z_u_arg)
            if center == "A":
                hA_next, hC_next = h_i_next, h_j_next
            else:
                hC_next, hA_next = h_i_next, h_j_next

        # Advance state
        rho_r, delta_r, D_r = rho_r_next, delta_r_next, D_r_next
        rho_u, hA, hB, hC = rho_u_next, hA_next, hB_next, hC_next
        b_prod = b_next

        # Cross-check reduced vs unreduced at EVERY step
        require(rho_r.overlaps(rho_u), f"Step {step_idx}: rho mismatch between reduced and unreduced")
        diff_u = (hA - hC).abs_iv()
        require(delta_r.overlaps(diff_u), f"Step {step_idx}: delta mismatch between reduced and unreduced")
        max_hAC = IV(max(hA.lo, hC.lo), max(hA.hi, hC.hi), prec)
        D_u = (rho_u * hB + (one - rho_u) * max_hAC).div_int(b_prod)
        require(D_r.overlaps(D_u), f"Step {step_idx}: D mismatch between reduced and unreduced")

    log2 = iv_log2(prec)
    max_hAC = IV(max(hA.lo, hC.lo), max(hA.hi, hC.hi), prec)
    D_u = (rho_u * hB + (one - rho_u) * max_hAC).div_int(b_prod)
    alpha_r = (D_r.mul_int(2)) / log2
    alpha_u = (D_u.mul_int(2)) / log2
    require(alpha_r.overlaps(alpha_u), "Final alpha reduced vs unreduced intervals do not overlap")
    require(alpha_r.lt_frac(Fraction(1, 1)) and alpha_u.lt_frac(Fraction(1, 1)),
            "alpha >= 1 unexpectedly (min(1, 2D/log2) cap)")
    return {
        "b_prod": b_prod,
        "alpha_red": alpha_r,
        "alpha_unred": alpha_u,
    }


def verify_coarse_words() -> dict:
    """Exhaustively verify coarse-word counts 2 * 2^m - 1 across all 3^m ternary words for m=2..6."""
    counts = {}
    total_words = 0
    colors = ("A", "B", "C")
    for m in range(2, 7):
        all_words = list(itertools.product(colors, repeat=m))
        require(len(all_words) == 3 ** m, f"Word count mismatch at m={m}")
        for center in colors:
            others = [c for c in colors if c != center]
            pure_center = 0
            per_other = {o: 0 for o in others}
            invalid_mixed = 0
            for w in all_words:
                s = set(w)
                if s == {center}:
                    pure_center += 1
                elif s.issubset({center, others[0]}):
                    per_other[others[0]] += 1
                elif s.issubset({center, others[1]}):
                    per_other[others[1]] += 1
                else:
                    invalid_mixed += 1
            require(pure_center == 1, f"m={m}, center={center}: pure_center != 1")
            for o in others:
                require(per_other[o] == (1 << m) - 1, f"m={m}, center={center}, other={o}: count != 2^m - 1")
            valid_total = pure_center + sum(per_other.values())
            require(valid_total == 2 * (1 << m) - 1, f"m={m}: valid coarse count != 2*2^m - 1")
            require(valid_total + invalid_mixed == 3 ** m, f"m={m}: partition sum mismatch")
            total_words += len(all_words)
        counts[str(m)] = 2 * (1 << m) - 1
    return {"counts_by_m": counts, "total_center_word_checks": total_words}


def verify_c15b_lb(cert_path: Path) -> dict:
    data = load_strict_json(cert_path)
    require(isinstance(data, dict), "Top-level JSON must be object")
    require(data.get("constant_id") == "C_15b", "constant_id must be C_15b")
    require(data.get("bound_type") == "lower", "bound_type must be lower")

    script = data["script"]
    script_len = data["script_length"]
    base_b = data["base_factors_b"]
    target_pair = data["target_bound_frac"]
    require(isinstance(target_pair, list) and len(target_pair) == 2, "target_bound_frac must be [num, den]")
    require(all(isinstance(x, int) and not isinstance(x, bool) for x in target_pair), "target_bound_frac ints")
    require(target_pair[1] > 0, "target_bound_frac denominator must be > 0")
    target_bound = Fraction(target_pair[0], target_pair[1])

    require(len(script) == script_len, f"script length {len(script)} != script_length {script_len}")
    prod_b = 1
    for k in script:
        require(isinstance(k, int) and not isinstance(k, bool), "script entry must be int")
        require(2 <= abs(k) <= 6, f"script entry {k} outside 2 <= |k| <= 6")
        prod_b *= abs(k)
    require(prod_b == base_b, f"base_factors_b {base_b} != product {prod_b}")

    # Exhaustive coarse-word verification
    cw = verify_coarse_words()

    # Baseline calibrations: [OAI2026] 7-step, [Var2026] 15-step, [Du2026-15b] 34-step
    oai7 = [-2, 2, 2, -3, 2, -2, 3]
    var15 = [-2, 2, 2, -3, 2, 2, -4, 2, -2, 2, -3, 2, 2, -2, 2]
    du34 = data["prior_live_record"]["script_34"]
    r_oai = evaluate_script_dual(oai7, prec=512)
    require(r_oai["b_prod"] == 288, "OAI2026 b != 288")
    require(r_oai["alpha_red"].gt_frac(Fraction(466101554898, 10**12))
            and r_oai["alpha_red"].lt_frac(Fraction(466101554899, 10**12)),
            "OAI2026 7-step baseline calibration failed")

    r_var = evaluate_script_dual(var15, prec=512)
    require(r_var["b_prod"] == 147456, "Var2026 b != 147456")
    require(r_var["alpha_red"].gt_frac(Fraction(466525061423, 10**12))
            and r_var["alpha_red"].lt_frac(Fraction(466525061424, 10**12)),
            "Var2026 15-step baseline calibration failed")

    r_du = evaluate_script_dual(du34, prec=512)
    require(r_du["b_prod"] == 15655155793920, "Du2026-15b b mismatch")
    require(r_du["alpha_red"].gt_frac(Fraction(5831570292279, 12500000000000)),
            "Du2026-15b calibration failed")

    # Main 95-step script at 1024-bit outward interval arithmetic
    prec = max(1024, int(data.get("precision_bits", 1024)))
    res = evaluate_script_dual(script, prec=prec)
    require(res["b_prod"] == base_b, "b_prod mismatch")
    alpha_r = res["alpha_red"]
    alpha_u = res["alpha_unred"]

    # Strict inequality against target_bound AND against Du2026-15b 34-step upper endpoint!
    require(alpha_r.gt_frac(target_bound), "Reduced alpha lower bound <= target_bound")
    require(alpha_u.gt_frac(target_bound), "Unreduced alpha lower bound <= target_bound")
    require(target_bound > Fraction(5831570292279, 12500000000000),
            "target_bound does not strictly beat live [Du2026-15b]")
    # Also check target_bound > Du2026 34-step exact upper endpoint
    require(r_du["alpha_red"].lt_frac(target_bound),
            "target_bound does not strictly beat exact 34-step value of [Du2026-15b]")

    # Verify decimal string matches target_bound_frac exactly if present
    if "target_bound_decimal_30" in data:
        dec_str = data["target_bound_decimal_30"]
        require(dec_str.startswith("0.") and len(dec_str) == 32, "Malformed target_bound_decimal_30")
        dec_frac = Fraction(int(dec_str[2:]), 10 ** 30)
        require(dec_frac == target_bound, "target_bound_decimal_30 != target_bound_frac")

    return {
        "wr": "C_15b_LB",
        "status": "PASS",
        "conditional_on": "[OAI2026] Section 12.1, Lemma 12.1 & Eqs. (12.6)-(12.9) (characteristic zero)",
        "script_length": script_len,
        "base_factors_b": base_b,
        "target_bound": str(target_bound),
        "alpha_red_35d": list(alpha_r.decimal_bounds(35)),
        "alpha_unred_35d": list(alpha_u.decimal_bounds(35)),
        "oai7_15d": list(r_oai["alpha_red"].decimal_bounds(15)),
        "var15_15d": list(r_var["alpha_red"].decimal_bounds(15)),
        "du34_24d": list(r_du["alpha_red"].decimal_bounds(24)),
        "coarse_word_audit": cw,
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent / "teorth_breaker_j" / "c15b_lb" / "c15b_lb_cert.json"
    )
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else default_cert
    print(verify_c15b_lb(target))
