"""Build every local Lean module and audit its compiled declarations."""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LIBRARY = "LeanMuonDerivation"
modules = [LIBRARY, *sorted(
    ".".join(path.relative_to(ROOT).with_suffix("").parts)
    for path in (ROOT / LIBRARY).rglob("*.lean")
)]
lake = ["lake", *sys.argv[1:]]
subprocess.run([*lake, "build", *modules], cwd=ROOT, check=True)
audit = subprocess.run(
    [*lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"],
    cwd=ROOT, capture_output=True, encoding="utf-8", check=False,
)
print(audit.stdout, end="")
if audit.stderr:
    print(audit.stderr, end="", file=sys.stderr)
audit.check_returncode()
checked = set(re.findall(r"LEAN_MUON_AUDITED\s+([\w.]+)", audit.stdout))
if checked != set(modules):
    raise SystemExit(f"Incomplete audit coverage: {sorted(checked ^ set(modules))}")
print("All LeanMuonDerivation modules passed the axiom audit.")
