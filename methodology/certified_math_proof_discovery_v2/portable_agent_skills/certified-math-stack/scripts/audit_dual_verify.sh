#!/usr/bin/env bash
set -euo pipefail

# Auto-activate isolated user-space math toolchain when present (zero sudo)
if [[ -f "$HOME/math_tools/env.sh" ]]; then
  # shellcheck disable=SC1091
  source "$HOME/math_tools/env.sh"
fi

usage() {
  cat << 'EOF'
Usage:
  audit_dual_verify.sh run-wsl <command> [args...]
      Executes <command> under a strict 2.0 GiB memory guard for WSL2 safety.
  audit_dual_verify.sh pb <instance.opb> <raw.pbp>
      Elaborates <raw.pbp> with VeriPB and verifies the kernel certificate with CakePB (Engine 1).
  audit_dual_verify.sh lean <lean_project_dir> [module_name] [--allow-native-decide]
      Builds Lean 4 target, exports NDJSON via lean4export, and audits in Rust nanoda_lib (Engine 2)
      enforcing standard axioms only (propext, Classical.choice, Quot.sound).
EOF
}

if [[ $# -lt 1 || "${1:-}" == "--help" || "${1:-}" == "-h" ]]; then
  usage
  exit 0
fi

MODE="$1"
shift

case "$MODE" in
  run-wsl)
    if [[ $# -lt 1 ]]; then
      echo "Missing command for run-wsl" >&2
      usage
      exit 1
    fi
    if command -v prlimit >/dev/null 2>&1; then
      exec prlimit --rss=2147483648 -- "$@"
    else
      ulimit -m 2097152 2>/dev/null || true
      exec "$@"
    fi
    ;;

  pb)
    OPB_FILE="${1:?Missing instance.opb}"
    RAW_PBP="${2:?Missing raw.pbp}"
    KERNEL_PBP="${RAW_PBP%.pbp}.kernel.pbp"
    echo "[1/2] Elaborating pseudo-Boolean proof via VeriPB..."
    veripb --elaborate "$OPB_FILE" "$RAW_PBP" --proofOutput "$KERNEL_PBP"
    echo "[2/2] Auditing kernel proof via HOL4-verified CakePB (Engine 1)..."
    cake_pb "$OPB_FILE" "$KERNEL_PBP"
    echo "PASS: CakePB verified $KERNEL_PBP. Import into Lean 4 pb-catcher (Engine 2) via:"
    echo "  veripb_reflect verified_thm \"$OPB_FILE\" \"$KERNEL_PBP\""
    ;;

  lean)
    PROJ_DIR="${1:?Missing Lean project directory}"
    MODULE="${2:-}"
    ALLOW_NATIVE="false"
    if [[ "${2:-}" == "--allow-native-decide" || "${3:-}" == "--allow-native-decide" ]]; then
      ALLOW_NATIVE="true"
      [[ "${2:-}" == "--allow-native-decide" ]] && MODULE=""
    fi
    pushd "$PROJ_DIR" >/dev/null
    echo "[1/3] Compiling Lean 4 target via Lake..."
    if [[ -n "$MODULE" ]]; then
      lake build "$MODULE"
    else
      lake build
    fi
    TMP_DIR="$(mktemp -d)"
    trap 'rm -rf "$TMP_DIR"' EXIT
    EXPORT_FILE="$TMP_DIR/export.ndjson"
    CONFIG_FILE="$TMP_DIR/nanoda_config.json"
    echo "[2/3] Exporting kernel declarations via lean4export..."
    if [[ -n "$MODULE" ]]; then
      lake env lean4export "$MODULE" > "$EXPORT_FILE"
    else
      lake env lean4export > "$EXPORT_FILE"
    fi
    if [[ "$ALLOW_NATIVE" == "true" ]]; then
      AXIOMS='"propext", "Classical.choice", "Quot.sound", "Lean.trustCompiler", "Lean.ofReduceBool"'
    else
      AXIOMS='"propext", "Classical.choice", "Quot.sound"'
    fi
    cat > "$CONFIG_FILE" << EOF
{
  "export_file_path": "$EXPORT_FILE",
  "use_stdin": false,
  "num_threads": 2,
  "stack_size_bytes": 33554432,
  "permitted_axioms": [$AXIOMS],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true
}
EOF
    echo "[3/3] Re-checking NDJSON export in zero-shared-code Rust kernel (nanoda_lib)..."
    nanoda_bin "$CONFIG_FILE"
    popd >/dev/null
    echo "PASS: Dual-kernel verification (Lean 4 C++ + Rust nanoda_lib) succeeded."
    ;;

  *)
    echo "Unknown subcommand: $MODE" >&2
    usage
    exit 1
    ;;
esac
