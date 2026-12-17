#!/usr/bin/env bash
# Universal Lean 4 Verification & Axiom Audit Gate.
# Synthesizes CALLA's `scripts/check.sh`, `libp521`'s strict warning/axiom checks,
# and `bark-shield`'s zero-native_decide/exact-count audit into one reusable gate.
#
# Usage:
#   check_lean.sh [PROJECT_DIR] [OPTIONS]
#
# Options:
#   --src-dir DIR          Source directory to scan for forbidden tokens (default: auto-detect *.lean)
#   --audit-file FILE      Optional Lean file with `#print axioms` to run via `lake env lean`
#   --target TARGET        Optional Lake build target (default: default targets)
#   --expected-count N     Fail unless at least N audited declarations are reported (default: 1)
#   --constructive         Also ban `Classical.choice` (allow only `propext`, `Quot.sound`)
#   --allow-no-axioms-out  Allow zero `#print axioms` lines (when using compile-time `run_cmd` only)
#   --strict-warnings      Pass `-DwarningAsError=true` to `lake env lean` audit step

set -euo pipefail

PROJECT_DIR="."
if [[ $# -gt 0 && "$1" != --* ]]; then
  PROJECT_DIR="$1"
  shift
fi

SRC_DIR=""
AUDIT_FILE=""
TARGET=""
EXPECTED_COUNT=1
CONSTRUCTIVE=0
ALLOW_NO_AXIOMS=0
STRICT_WARNINGS=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --src-dir) SRC_DIR="$2"; shift 2 ;;
    --audit-file) AUDIT_FILE="$2"; shift 2 ;;
    --target) TARGET="$2"; shift 2 ;;
    --expected-count) EXPECTED_COUNT="$2"; shift 2 ;;
    --constructive) CONSTRUCTIVE=1; shift ;;
    --allow-no-axioms-out) ALLOW_NO_AXIOMS=1; shift ;;
    --strict-warnings) STRICT_WARNINGS=1; shift ;;
    -h|--help)
      sed -n '2,18p' "$0"
      exit 0
      ;;
    *) echo "check_lean.sh: unknown option: $1" >&2; exit 2 ;;
  esac
done

fail() { echo "check_lean.sh: FAIL: $*" >&2; exit 1; }

if [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

cd "$PROJECT_DIR"
BUILD_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG"' EXIT

echo "[1/3] Running lake build ${TARGET:+$TARGET }in $(pwd)..."
if [[ -n "$TARGET" ]]; then
  lake build "$TARGET" 2>&1 | tee "$BUILD_LOG"
else
  lake build 2>&1 | tee "$BUILD_LOG"
fi
[ "${PIPESTATUS[0]}" -eq 0 ] || fail "lake build failed"

if grep -qE "sorryAx|declaration uses ['\`]sorry['\`]|Lean\.ofReduceBool|Lean\.trustCompiler" "$BUILD_LOG"; then
  fail "forbidden axiom or sorry detected in build output"
fi

echo "[2/3] Scanning Lean sources (nested block & line comments stripped) for sorry/admit/axiom/native_decide..."
HITS=$(SRC_DIR="$SRC_DIR" python3 - <<'PY'
import os, pathlib, re

src_dir = os.environ.get("SRC_DIR", "").strip()
root = pathlib.Path(src_dir) if src_dir else pathlib.Path(".")

def strip_comments(source: str) -> str:
    out = []
    i = depth = 0
    n = len(source)
    while i < n:
        if source.startswith("/-", i):
            depth += 1
            out.append(" ")
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            out.append(" ")
            i += 2
        elif depth:
            if source[i] == "\n":
                out.append("\n")
            i += 1
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = n if end == -1 else end
        else:
            out.append(source[i])
            i += 1
    return "".join(out)

skip = {".lake", ".git", "target"}
# Allow AxiomAudit.lean itself (which mentions `collectAxioms`) and ignore `#print axioms`
out = []
for p in sorted(root.rglob("*.lean")):
    if any(part in skip for part in p.parts):
        continue
    if p.name == "lakefile.lean":
        continue
    cleaned = strip_comments(p.read_text(encoding="utf-8"))
    for i, line in enumerate(cleaned.splitlines(), 1):
        # Ignore `#print axioms` and string literals inside error messages
        no_str = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
        if re.search(r'^\s*#print\s+axioms\b', no_str):
            continue
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b', no_str):
            out.append(f"{p}:{i}: {line.strip()}")
print("\n".join(out))
PY
)
[[ -z "$HITS" ]] || fail "forbidden token(s) in sources:\n$HITS"

echo "[3/3] Checking '#print axioms' report..."
if [[ -n "$AUDIT_FILE" ]]; then
  if [[ "$STRICT_WARNINGS" -eq 1 ]]; then
    lake env lean -DwarningAsError=true "$AUDIT_FILE" 2>&1 | tee -a "$BUILD_LOG"
  else
    lake env lean "$AUDIT_FILE" 2>&1 | tee -a "$BUILD_LOG"
  fi
  [ "${PIPESTATUS[0]}" -eq 0 ] || fail "audit file $AUDIT_FILE failed"
fi

BUILD_LOG="$BUILD_LOG" EXPECTED_COUNT="$EXPECTED_COUNT" CONSTRUCTIVE="$CONSTRUCTIVE" ALLOW_NO_AXIOMS="$ALLOW_NO_AXIOMS" python3 - <<'PY'
import os, re, sys

log = open(os.environ["BUILD_LOG"], encoding="utf-8").read()
expected = int(os.environ["EXPECTED_COUNT"])
constructive = int(os.environ["CONSTRUCTIVE"]) == 1
allow_zero = int(os.environ["ALLOW_NO_AXIOMS"]) == 1

if re.search(r"\b(sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)\b", log):
    print("check_lean.sh: FAIL: forbidden axiom in log", file=sys.stderr)
    sys.exit(1)

ok = {"propext", "Quot.sound"} if constructive else {"propext", "Classical.choice", "Quot.sound"}
raw_entries = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))",
    log,
    flags=re.S,
)
entries = {}
for name, axs, _ in raw_entries:
    entries[name] = axs
bad = []
for name, axs in entries.items():
    if axs:
        extra = {a.strip() for a in axs.split(",") if a.strip()} - ok
        if extra:
            bad.append(f"{name}: {sorted(extra)}")
if bad:
    print("check_lean.sh: FAIL: non-standard axioms:\n" + "\n".join(bad), file=sys.stderr)
    sys.exit(1)
if not allow_zero and len(entries) < expected:
    print(f"check_lean.sh: FAIL: expected >= {expected} audited declarations, found {len(entries)}", file=sys.stderr)
    sys.exit(1)
mode = "constructive [propext, Quot.sound]" if constructive else "standard [propext, Classical.choice, Quot.sound]"
print(f"check_lean.sh: OK ({len(entries)} audited declarations, {mode})")
PY
