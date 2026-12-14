import json, time
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_c1a_wave9_mpmath as v

def main():
    t0 = time.time()
    p = Path(__file__).resolve().parent / "c1a_wave9_jordansolver_native_binding.json"
    d = json.loads(p.read_text())
    cert = d["rationalized_certificate"]
    v._init_worker(cert["deg"], cert["alphas"])
    res = v.verify_single_cert(cert)
    out = {
        "engine": "60-dps outward mpmath.iv continuous verification of JordanSolver v62 native CleanRoomSDP certificate (ZERO MOSEK)",
        "source_file": str(p.name),
        "binding_cell_idx": cert["idx"],
        "dim": cert["dim"],
        "deg": cert["deg"],
        "alphas": cert["alphas"],
        "strict_pd_60dps_iv": res["strict_pd_60dps_iv_ldlt"],
        "min_pivot_lo_60dps": res["min_pivot_lo_float"],
        "R_max_hi_60dps": res["R_max_rigorous_ub"],
        "M_lb_lo_60dps": res["M_lb_lo"],
        "M_lb_lo_float": res["M_lb_lo_float"],
        "elapsed_sec": round(time.time() - t0, 3),
    }
    out_p = Path(__file__).resolve().parent / "c1a_wave9_jordansolver_native_mpmath.json"
    out_p.write_text(json.dumps(out, indent=2))
    print(f"Native CleanRoomSDP 60-dps outward mpmath.iv: PD={out['strict_pd_60dps_iv']} min_piv={out['min_pivot_lo_60dps']:.6e} M_lb_lo={out['M_lb_lo_60dps']} ({out['elapsed_sec']}s)")

if __name__ == "__main__":
    main()
