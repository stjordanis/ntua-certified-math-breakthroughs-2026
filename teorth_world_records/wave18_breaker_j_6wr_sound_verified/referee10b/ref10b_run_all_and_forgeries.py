"""
Wave-18 Hostile Referee #10B — Master Verification Suite, 42 Forged-Certificate
Negative Controls (7 per WR), and AST Security/Soundness Auditor.

Zero shared code with Breaker J; zero assert statements (python3 -O safe); zero floats.
"""

import ast
import copy
import hashlib
import json
import sys
import tempfile
import time
from pathlib import Path

from ref10b_iv import VerificationError, load_strict_json, require
from ref10b_verify_c103a_lb import verify_c103a_lb
from ref10b_verify_c15b_lb import verify_c15b_lb
from ref10b_verify_c30a_lb import verify_c30a_lb
from ref10b_verify_c30a_ub import verify_c30a_ub
from ref10b_verify_c31a_ub import verify_c31a_ub
from ref10b_verify_c97a_ub import verify_c97a_ub


BREAKER_J_ROOT = Path(__file__).resolve().parent.parent / "teorth_breaker_j"
REFEREE_ROOT = Path(__file__).resolve().parent

STDLIB_NAMES = set(sys.stdlib_module_names)
FORBIDDEN_CALLS = {"eval", "exec", "compile", "float", "__import__"}


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def ast_audit_python_file(path: Path, allow_local_imports: set[str] | None = None) -> dict:
    """Strictly AST-audit a Python verifier for asserts, floats, SEC-INV-01..03, AUD-INV-03, and imports."""
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    allowed_mod = STDLIB_NAMES | (allow_local_imports or set())

    asserts = []
    float_lits = []
    bad_calls = []
    shell_true = []
    non_stdlib = []
    hardcoded_paths = []
    pickle_loads = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts.append(node.lineno)
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_lits.append((node.lineno, repr(node.value)))
            elif isinstance(node.value, str):
                sv = node.value
                if ("/" + "mnt/d/") in sv or ("D:" + "\\") in sv or ("d:" + "\\") in sv:
                    hardcoded_paths.append((node.lineno, sv[:80]))
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                bad_calls.append((node.lineno, node.func.id))
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr == "loads" and isinstance(node.func.value, ast.Name) and node.func.value.id == "pickle":
                    pickle_loads.append(node.lineno)
                if node.func.attr == "float":
                    bad_calls.append((node.lineno, "*.float"))
            for kw in node.keywords:
                if kw.arg == "shell" and isinstance(kw.value, ast.Constant) and kw.value.value is True:
                    shell_true.append(node.lineno)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in allowed_mod:
                    non_stdlib.append((node.lineno, alias.name))
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                top = node.module.split(".")[0]
                if top not in allowed_mod:
                    non_stdlib.append((node.lineno, node.module))

    total_violations = (
        len(asserts)
        + len(float_lits)
        + len(bad_calls)
        + len(shell_true)
        + len(non_stdlib)
        + len(hardcoded_paths)
        + len(pickle_loads)
    )
    return {
        "file": path.name,
        "sha256": sha256_file(path),
        "asserts": asserts,
        "float_literals": float_lits,
        "forbidden_calls": bad_calls,
        "pickle_loads": pickle_loads,
        "shell_true": shell_true,
        "non_stdlib_imports": non_stdlib,
        "hardcoded_paths": hardcoded_paths,
        "total_violations": total_violations,
        "clean": total_violations == 0,
    }


def audit_breaker_j_artifacts() -> dict:
    """Audit manifest SHA-256 digests, zero JSON floats, AST of all 6 Breaker J verifiers, and metadata honesty."""
    manifest_path = BREAKER_J_ROOT / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    sha_mismatches = []
    json_float_failures = []
    py_audits = []
    metadata_defects = []

    expected_titles = {
        "C_103a": "Heilbronn",
        "C_97a": "Fourier",
        "C_30a": "Stanley",
        "C_15b": "matrix multiplication",
        "C_31a": "Chvatal",
    }

    for entry in manifest["world_records"]:
        cid = entry["constant"]
        name_field = entry["name"]
        kw = expected_titles.get(cid, "")
        if kw and kw.lower() not in name_field.lower():
            metadata_defects.append({
                "id": entry["id"],
                "constant": cid,
                "manifest_name": name_field,
                "expected_keyword": kw,
                "severity": "METADATA_MISNOMER_NON_MATH",
            })

        cert_p = BREAKER_J_ROOT / entry["certificate"]["path"]
        actual_sha = sha256_file(cert_p)
        if actual_sha != entry["certificate"]["sha256"]:
            sha_mismatches.append((str(cert_p), actual_sha, entry["certificate"]["sha256"]))
        if cert_p.stat().st_size != entry["certificate"]["bytes"]:
            sha_mismatches.append((str(cert_p) + " bytes", cert_p.stat().st_size, entry["certificate"]["bytes"]))
        try:
            load_strict_json(cert_p)
        except Exception as exc:
            json_float_failures.append((str(cert_p), str(exc)))

        py_p = BREAKER_J_ROOT / entry["verifier_engine1_python"]["path"]
        py_sha = sha256_file(py_p)
        if py_sha != entry["verifier_engine1_python"]["sha256"]:
            sha_mismatches.append((str(py_p), py_sha, entry["verifier_engine1_python"]["sha256"]))
        py_audits.append(ast_audit_python_file(py_p))

        jl_p = BREAKER_J_ROOT / entry["verifier_engine2_julia"]["path"]
        jl_sha = sha256_file(jl_p)
        if jl_sha != entry["verifier_engine2_julia"]["sha256"]:
            sha_mismatches.append((str(jl_p), jl_sha, entry["verifier_engine2_julia"]["sha256"]))

    # Also self-audit all Referee 10B verifier scripts!
    ref_local_mods = {
        "ref10b_iv",
        "ref10b_verify_c103a_lb",
        "ref10b_verify_c97a_ub",
        "ref10b_verify_c30a_ub",
        "ref10b_verify_c30a_lb",
        "ref10b_verify_c15b_lb",
        "ref10b_verify_c31a_ub",
    }
    self_audits = [
        ast_audit_python_file(REFEREE_ROOT / f"{m}.py", allow_local_imports=ref_local_mods)
        for m in sorted(ref_local_mods)
    ]

    return {
        "sha_mismatches": sha_mismatches,
        "json_float_failures": json_float_failures,
        "breaker_j_py_ast_audits": py_audits,
        "breaker_j_total_ast_violations": sum(a["total_violations"] for a in py_audits),
        "referee_self_ast_audits": self_audits,
        "referee_total_ast_violations": sum(a["total_violations"] for a in self_audits),
        "manifest_metadata_defects": metadata_defects,
    }


def _run_forgery(name: str, raw_text: str, verify_fn) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tf:
        tf.write(raw_text)
        tmp_path = Path(tf.name)
    try:
        try:
            verify_fn(tmp_path)
        except (VerificationError, ValueError, KeyError, ZeroDivisionError) as exc:
            return {"name": name, "rejected": True, "reason": str(exc)[:180]}
        return {"name": name, "rejected": False, "reason": "FORGERY_ACCEPTED_BUG!"}
    finally:
        tmp_path.unlink(missing_ok=True)


def run_all_42_forgeries() -> dict:
    """Execute 42 surgical forged-certificate negative controls (7 per WR). Every single one MUST be rejected."""
    results = {}

    # ---------------- WR-1: C_103a LB (7 forgeries) ----------------
    p103 = BREAKER_J_ROOT / "c103a_lb" / "design_186pos_H185.json"
    d103 = json.loads(p103.read_text(encoding="utf-8"))
    f103_cases = []

    # Fast mode (skip 2*125^3 only after structural checks? No, forgeries fail at structural checks
    # or fast field checks; if a forgery slips past symbolic checks it will still run exhaustive F_125!)
    def v103(p: Path):
        return verify_c103a_lb(p, run_exhaustive_f125=True)

    # F103_1: JSON float literal
    raw103 = p103.read_text(encoding="utf-8")
    t1 = raw103.replace('"shift": 6,', '"shift": 6.0,', 1)
    require(t1 != raw103, "F103_1 replace failed")
    f103_cases.append(_run_forgery("F103_1_json_float", t1, v103))

    # F103_2: Row 2 shift 6 -> 5, H 185 -> 184 (breaks F3: 99 + 85 = 184 >= 184)
    c2 = copy.deepcopy(d103)
    c2["rows"][1]["shift"] = 5
    c2["rows"][1]["expected_max_degree"] = 177
    c2["new_certified_record"]["H"] = 184
    c2["new_certified_record"]["positions"] = 185
    c2["new_certified_record"]["alpha_0"] = 60 * 184 + 15
    c2["new_certified_record"]["supremum_bound"] = f"2/{60*184+16}"
    c2["new_certified_record"]["admissible_gamma"] = f"{60*184+15}/{60*184+17}"
    c2["new_certified_record"]["admissible_saving"] = f"1/{30*184+9}"
    f103_cases.append(_run_forgery("F103_2_shift5_F3_break", json.dumps(c2), v103))

    # F103_3: Stride break digit2_stride 6 -> 5 (update expected_max_degree so it specifically hits F4 unique decoding!)
    c3 = copy.deepcopy(d103)
    c3["strides"]["digit2_stride"] = 5
    c3["rows"][0]["expected_max_degree"] = 95
    c3["rows"][1]["expected_max_degree"] = 174
    c3["rows"][2]["expected_max_degree"] = 83
    f103_cases.append(_run_forgery("F103_3_stride5_F4_break", json.dumps(c3), v103))

    # F103_4: Scalar-vanishing break on Row 1 pos=4 option (exp 2 -> 1, update expected_max_degree=100 -> hits F3 100+85>=185!)
    c4 = copy.deepcopy(d103)
    c4["rows"][0]["options"][-1]["exp"] = 1
    c4["rows"][0]["expected_max_degree"] = 100
    f103_cases.append(_run_forgery("F103_4_scalar_vanish_break", json.dumps(c4), v103))

    # F103_5: Row 1 pivot constant weight 1 -> 2 (breaks F2a N(x)^2)
    c5 = copy.deepcopy(d103)
    c5["rows"][0]["options"][0]["weight"] = 2
    f103_cases.append(_run_forgery("F103_5_pivot_F2a_break", json.dumps(c5), v103))

    # F103_6: Determinant constant 1728 -> 1730 (divisible by 5, mismatch with 3*c_alt)
    c6 = copy.deepcopy(d103)
    c6["new_certified_record"]["determinant_constant"] = 1730
    f103_cases.append(_run_forgery("F103_6_det_const_tamper", json.dumps(c6), v103))

    # F103_7: Overclaimed supremum 1/5558 -> 1/5557
    c7 = copy.deepcopy(d103)
    c7["new_certified_record"]["supremum_bound"] = "1/5557"
    f103_cases.append(_run_forgery("F103_7_overclaim_supremum", json.dumps(c7), v103))
    results["C_103a_LB"] = f103_cases

    # ---------------- WR-2: C_97a UB (7 forgeries) ----------------
    p97 = BREAKER_J_ROOT / "c97a_ub" / "c97a_ub_D294_cert.json"
    d97 = json.loads(p97.read_text(encoding="utf-8"))
    f97_cases = []

    def v97(p: Path):
        return verify_c97a_ub(p, prec=4000)

    # F97_1: JSON float literal
    raw97 = p97.read_text(encoding="utf-8")
    t97_1 = raw97.replace('"Y_tail_p": 318', '"Y_tail_p": 318.0', 1)
    require(t97_1 != raw97, "F97_1 replace failed")
    f97_cases.append(_run_forgery("F97_1_json_float", t97_1, v97))

    # F97_2: Overclaimed UB (too tight by 9e-24)
    c97_2 = copy.deepcopy(d97)
    c97_2["claimed_upper_bound_rational"] = "851051119654438985519320/1000000000000000000000000"
    f97_cases.append(_run_forgery("F97_2_overclaim_ub", json.dumps(c97_2), v97))

    # F97_3: Perturbed polynomial coefficient p[1]
    c97_3 = copy.deepcopy(d97)
    c97_3["p_coeffs_rational"][1] = "-3709308096749103588149650316500797348656319/1250000000000000000000000000000000000000001"
    f97_cases.append(_run_forgery("F97_3_perturbed_poly_p1", json.dumps(c97_3), v97))

    # F97_4: Corrupted u_root_brackets[0] (shifted past root -> no sign change)
    c97_4 = copy.deepcopy(d97)
    c97_4["u_root_brackets"][0] = ["1/10", "2/10"]
    f97_cases.append(_run_forgery("F97_4_bad_u_bracket", json.dumps(c97_4), v97))

    # F97_5: Corrupted sigma_root_brackets[0] (shifted -> no sign change)
    c97_5 = copy.deepcopy(d97)
    c97_5["sigma_root_brackets"][0] = ["6/1", "61/10"]
    f97_cases.append(_run_forgery("F97_5_bad_sigma_bracket", json.dumps(c97_5), v97))

    # F97_6: Truncated Y_tail_p 318 -> 310 (roots remain in tail)
    c97_6 = copy.deepcopy(d97)
    c97_6["Y_tail_p"] = 310
    f97_cases.append(_run_forgery("F97_6_truncated_Y_tail_p", json.dumps(c97_6), v97))

    # F97_7: S0_sigma_lower > pi^2/c (548/100 -> 550/100)
    c97_7 = copy.deepcopy(d97)
    c97_7["S0_sigma_lower_num"] = "550"
    f97_cases.append(_run_forgery("F97_7_S0_above_sigma1", json.dumps(c97_7), v97))
    results["C_97a_UB"] = f97_cases

    # ---------------- WR-3: C_30a UB (7 forgeries) ----------------
    p30u = BREAKER_J_ROOT / "c30a_ub" / "c30a_ub_cert.json"
    d30u = json.loads(p30u.read_text(encoding="utf-8"))
    f30u_cases = []

    def v30u(p: Path):
        return verify_c30a_ub(p, run_calibration=False)

    # F30UB_1: JSON float literal (inject via parsed dict -> raw text so compact JSON is handled cleanly!)
    raw30u = p30u.read_text(encoding="utf-8")
    t30u_1 = raw30u.replace('"p":7,', '"p":7.0,', 1) if '"p":7,' in raw30u else raw30u.replace('"p": 7,', '"p": 7.0,', 1)
    require(t30u_1 != raw30u, "F30UB_1 replace failed")
    f30u_cases.append(_run_forgery("F30UB_1_json_float", t30u_1, v30u))

    # F30UB_2: Overclaimed target 40384/3125 -> 40383/3125
    c30u_2 = copy.deepcopy(d30u)
    c30u_2["target_bound_frac"] = [40383, 3125]
    f30u_cases.append(_run_forgery("F30UB_2_overclaim_target", json.dumps(c30u_2), v30u))

    # F30UB_3: Lowered K_frac (breaks outer/inner inequalities)
    c30u_3 = copy.deepcopy(d30u)
    c30u_3["K_frac"] = [468000, 200000]
    f30u_cases.append(_run_forgery("F30UB_3_lowered_K", json.dumps(c30u_3), v30u))

    # F30UB_4: Lowered M_frac below domino bound m0
    c30u_4 = copy.deepcopy(d30u)
    c30u_4["M_frac"] = [29600000, 5000000]
    f30u_cases.append(_run_forgery("F30UB_4_domino_M_below_m0", json.dumps(c30u_4), v30u))

    # F30UB_5: Single-state U[0] decrease (breaks outer CW)
    c30u_5 = copy.deepcopy(d30u)
    c30u_5["U"][0] -= 50000
    f30u_cases.append(_run_forgery("F30UB_5_outer_U0_tamper", json.dumps(c30u_5), v30u))

    # F30UB_6: Contraction break G[1] = D_g
    c30u_6 = copy.deepcopy(d30u)
    c30u_6["G"][1] = c30u_6["D_g"]
    f30u_cases.append(_run_forgery("F30UB_6_contraction_G1_eq_Dg", json.dumps(c30u_6), v30u))

    # F30UB_7: Single-state B_vec[0] decrease (breaks inner 7th-power j=1)
    c30u_7 = copy.deepcopy(d30u)
    c30u_7["B_vec"][0] -= 500000
    f30u_cases.append(_run_forgery("F30UB_7_inner_Bvec0_tamper", json.dumps(c30u_7), v30u))
    results["C_30a_UB"] = f30u_cases

    # ---------------- WR-4: C_30a LB (7 forgeries) ----------------
    p30l = BREAKER_J_ROOT / "c30a_lb" / "c30a_lb_cert.json"
    d30l = json.loads(p30l.read_text(encoding="utf-8"))
    f30l_cases = []

    def v30l(p: Path):
        return verify_c30a_lb(p, prec=256)

    # F30LB_1: JSON float literal (compact JSON safe)
    raw30l = p30l.read_text(encoding="utf-8")
    t30l_1 = raw30l.replace('"m_exact":9,', '"m_exact":9.0,', 1) if '"m_exact":9,' in raw30l else raw30l.replace('"m_exact": 9,', '"m_exact": 9.0,', 1)
    require(t30l_1 != raw30l, "F30LB_1 replace failed")
    f30l_cases.append(_run_forgery("F30LB_1_json_float", t30l_1, v30l))

    # F30LB_2: Overclaimed LB 26817/2500 -> 26818/2500 (with matching z=2500/26818)
    c30l_2 = copy.deepcopy(d30l)
    c30l_2["claimed_lb"] = "26818/2500"
    c30l_2["parameters"]["z"] = "2500/26818"
    f30l_cases.append(_run_forgery("F30LB_2_overclaim_lb", json.dumps(c30l_2), v30l))

    # F30LB_3: Exact-forest bound B_cert[9][2] lowered
    c30l_3 = copy.deepcopy(d30l)
    c30l_3["B_cert"][9][2] = "1/100"
    f30l_cases.append(_run_forgery("F30LB_3_forest_bound_too_low", json.dumps(c30l_3), v30l))

    # F30LB_4: Negative dual multiplier in step_certs[10][0]
    c30l_4 = copy.deepcopy(d30l)
    c30l_4["step_certs"][10][0]["lam"][1] = "-1/1000"
    f30l_cases.append(_run_forgery("F30LB_4_negative_dual_lam", json.dumps(c30l_4), v30l))

    # F30LB_5: rho_tail lowered 97107/100000 -> 95000/100000 (breaks Case A)
    c30l_5 = copy.deepcopy(d30l)
    c30l_5["tail_contraction"]["rho_tail"] = "95000/100000"
    f30l_cases.append(_run_forgery("F30LB_5_rho_tail_too_small", json.dumps(c30l_5), v30l))

    # F30LB_6: Last signed exponential coeff negated (breaks infinite tail M_tail=600)
    c30l_6 = copy.deepcopy(d30l)
    c30l_6["signed_exponential_bound"]["c"][-1] = "-1/2000"
    f30l_cases.append(_run_forgery("F30LB_6_negated_c_last_tail_break", json.dumps(c30l_6), v30l))

    # F30LB_7: Inflated gamma0 (breaks pointwise log inequality)
    c30l_7 = copy.deepcopy(d30l)
    c30l_7["signed_exponential_bound"]["gamma0"] = "106857897/500000000"
    f30l_cases.append(_run_forgery("F30LB_7_inflated_gamma0", json.dumps(c30l_7), v30l))
    results["C_30a_LB"] = f30l_cases

    # ---------------- WR-5: C_15b LB (7 forgeries) ----------------
    p15 = BREAKER_J_ROOT / "c15b_lb" / "c15b_lb_cert.json"
    d15 = json.loads(p15.read_text(encoding="utf-8"))
    f15_cases = []

    # F15_1: JSON float literal
    raw15 = p15.read_text(encoding="utf-8")
    t15_1 = raw15.replace('"script_length": 95,', '"script_length": 95.0,', 1)
    require(t15_1 != raw15, "F15_1 replace failed")
    f15_cases.append(_run_forgery("F15_1_json_float", t15_1, verify_c15b_lb))

    # F15_2: Overclaimed target bound (+2 in last digit -> exceeds alpha_hi)
    c15_2 = copy.deepcopy(d15)
    c15_2["target_bound_frac"][0] += 2
    del c15_2["target_bound_decimal_30"]
    f15_cases.append(_run_forgery("F15_2_overclaim_target", json.dumps(c15_2), verify_c15b_lb))

    # F15_3: Illegal step size |k| = 1
    c15_3 = copy.deepcopy(d15)
    c15_3["script"][-1] = 1
    c15_3["base_factors_b"] //= 2
    f15_cases.append(_run_forgery("F15_3_illegal_step_1", json.dumps(c15_3), verify_c15b_lb))

    # F15_4: Illegal step size |k| = 7
    c15_4 = copy.deepcopy(d15)
    c15_4["script"][-1] = 7
    c15_4["base_factors_b"] = (c15_4["base_factors_b"] // 2) * 7
    f15_cases.append(_run_forgery("F15_4_illegal_step_7", json.dumps(c15_4), verify_c15b_lb))

    # F15_5: Corrupted base_factors_b
    c15_5 = copy.deepcopy(d15)
    c15_5["base_factors_b"] += 1
    f15_cases.append(_run_forgery("F15_5_bad_base_factors_b", json.dumps(c15_5), verify_c15b_lb))

    # F15_6: Flipped sign of step 0 (-2 -> +2)
    c15_6 = copy.deepcopy(d15)
    c15_6["script"][0] = 2
    f15_cases.append(_run_forgery("F15_6_flipped_step0_sign", json.dumps(c15_6), verify_c15b_lb))

    # F15_7: Truncated script to 60 steps (drops alpha strictly below target_bound)
    c15_7 = copy.deepcopy(d15)
    c15_7["script"] = c15_7["script"][:60]
    c15_7["script_length"] = 60
    prod60 = 1
    for k_step in c15_7["script"]:
        prod60 *= abs(k_step)
    c15_7["base_factors_b"] = prod60
    f15_cases.append(_run_forgery("F15_7_truncated_60_steps", json.dumps(c15_7), verify_c15b_lb))
    results["C_15b_LB"] = f15_cases

    # ---------------- WR-6: C_31a UB (7 forgeries) ----------------
    p31 = BREAKER_J_ROOT / "c31a_ub" / "c31a_ub_cert.json"
    d31 = json.loads(p31.read_text(encoding="utf-8"))
    f31_cases = []

    # F31_1: JSON float literal
    raw31 = p31.read_text(encoding="utf-8")
    t31_1 = raw31.replace('"J": 10,', '"J": 10.0,', 1)
    require(t31_1 != raw31, "F31_1 replace failed")
    f31_cases.append(_run_forgery("F31_1_json_float", t31_1, verify_c31a_ub))

    # F31_2: Illegal depth J = 11 (breaks Eq. 12 at m=9,10,11)
    c31_2 = copy.deepcopy(d31)
    c31_2["parameters"]["J"] = 11
    c31_2["parameters"]["p_min"] = 14
    f31_cases.append(_run_forgery("F31_2_J11_eq12_violation", json.dumps(c31_2), verify_c31a_ub))

    # F31_3: Illegal depth J = 13 (p_min = 12 < h = 13)
    c31_3 = copy.deepcopy(d31)
    c31_3["parameters"]["J"] = 13
    c31_3["parameters"]["p_min"] = 12
    f31_cases.append(_run_forgery("F31_3_J13_pmin_below_h", json.dumps(c31_3), verify_c31a_ub))

    # F31_4: Overclaimed tight UB (below true enclosure)
    c31_4 = copy.deepcopy(d31)
    c31_4["certified_bound"]["tight_ub_num"] = "82196291938169198"
    f31_cases.append(_run_forgery("F31_4_overclaim_tight_ub", json.dumps(c31_4), verify_c31a_ub))

    # F31_5: Tampered [Tom2026] lambda
    c31_5 = copy.deepcopy(d31)
    c31_5["parameters"]["lambda_num"] = str(int(c31_5["parameters"]["lambda_num"]) - 10 ** 12)
    f31_cases.append(_run_forgery("F31_5_tampered_tom2026_lambda", json.dumps(c31_5), verify_c31a_ub))

    # F31_6: Tampered [Tom2026] z
    c31_6 = copy.deepcopy(d31)
    c31_6["parameters"]["z_num"] = "222"
    f31_cases.append(_run_forgery("F31_6_tampered_tom2026_z", json.dumps(c31_6), verify_c31a_ub))

    # F31_7: Inconsistent k = 25 != b + 1
    c31_7 = copy.deepcopy(d31)
    c31_7["parameters"]["k"] = 25
    f31_cases.append(_run_forgery("F31_7_inconsistent_k", json.dumps(c31_7), verify_c31a_ub))
    results["C_31a_UB"] = f31_cases

    total = sum(len(v) for v in results.values())
    rejected = sum(1 for v in results.values() for c in v if c["rejected"])
    accepted = total - rejected
    require(accepted == 0, f"CRITICAL: {accepted} forged certificates were accepted!")
    return {
        "total_forgeries": total,
        "forgeries_rejected": rejected,
        "forgeries_accepted": accepted,
        "by_wr": results,
    }


def main() -> None:
    mode_flag = "O" if not __debug__ else "normal"
    t0 = time.perf_counter_ns()

    # 1. AST & manifest integrity audit
    ast_audit = audit_breaker_j_artifacts()

    # 2. Full independent verification of all 6 genuine certificates
    wrs = {}
    for key, fn, rel in [
        ("C_103a_LB", lambda p: verify_c103a_lb(p, run_exhaustive_f125=True), "c103a_lb/design_186pos_H185.json"),
        ("C_97a_UB", lambda p: verify_c97a_ub(p, prec=4000), "c97a_ub/c97a_ub_D294_cert.json"),
        ("C_30a_UB", lambda p: verify_c30a_ub(p, run_calibration=True), "c30a_ub/c30a_ub_cert.json"),
        ("C_30a_LB", lambda p: verify_c30a_lb(p, prec=256), "c30a_lb/c30a_lb_cert.json"),
        ("C_15b_LB", verify_c15b_lb, "c15b_lb/c15b_lb_cert.json"),
        ("C_31a_UB", verify_c31a_ub, "c31a_ub/c31a_ub_cert.json"),
    ]:
        ts = time.perf_counter_ns()
        res = fn(BREAKER_J_ROOT / rel)
        res["elapsed_sec"] = (time.perf_counter_ns() - ts) // 1000000000
        wrs[key] = res

    # 3. Run all 42 forged negative controls
    ts_f = time.perf_counter_ns()
    forgeries = run_all_42_forgeries()
    forgeries["elapsed_sec"] = (time.perf_counter_ns() - ts_f) // 1000000000

    summary = {
        "python_mode": mode_flag,
        "python_version": sys.version.split()[0],
        "platform": sys.platform,
        "total_elapsed_sec": (time.perf_counter_ns() - t0) // 1000000000,
        "ast_and_manifest_audit": ast_audit,
        "world_record_verifications": wrs,
        "forged_negative_controls": forgeries,
    }
    out_path = REFEREE_ROOT / f"_run_output_{sys.platform}_{mode_flag}.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"ALL 6 WRs + {forgeries['forgeries_rejected']}/{forgeries['total_forgeries']} FORGERIES COMPLETED [{sys.platform} mode={mode_flag}] in {summary['total_elapsed_sec']}s -> {out_path.name}")


if __name__ == "__main__":
    main()
