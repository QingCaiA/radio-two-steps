"""Rebuild, check all public signatures, audit all local declarations and replay."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
proofs = [Path("Radio.lean"), *sorted(p.relative_to(root) for p in (root / "Radio").glob("*.lean"))]
inputs = proofs + list(map(Path, [
    "Statements.lean", "Audit.lean", "lakefile.toml", "lean-toolchain",
    "lake-manifest.json", "verify.py", "tables.py"]))
if json.loads((root / "lake-manifest.json").read_text())["packages"]:
    sys.exit("Unexpected external dependency")
claims = []
for f in proofs:
    src = (root / f).read_text(encoding="utf8")
    forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|ofReduceBool|"
                 r"ofReduceNat|run_tac|implemented_by|extern|skipKernelTC|trustCompiler)\b")
    if re.search(forbidden, src):
        sys.exit(f"Prohibited token in {f}")
    claims.extend(re.findall(r"^theorem (\w+)", src, re.M))
statements = (root / "Statements.lean").read_text(encoding="utf8")
checks = re.findall(r"^#print axioms (\S+)", statements, re.M)
if (not checks or sorted(claims) != sorted(n.split(".")[-1] for n in checks)
        or checks != re.findall(r"^#check (\S+)", statements, re.M)):
    sys.exit("Theorem list mismatch")
logs = {}
with tempfile.TemporaryDirectory(prefix=".check-", dir=root) as tmp:
    for f in inputs:
        dest = Path(tmp) / f
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes((root / f).read_bytes().replace(b"\r\n", b"\n"))

    def run(cmd, *required):
        print("+", cmd, flush=True)
        args = cmd.split()
        if args[0] == "python":
            args[0] = sys.executable
        proc = subprocess.run(args, cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf8", errors="replace")
        text = proc.stdout
        if (proc.returncode or any(s not in text for s in required)
                or any(bad in text for bad in ("warning:", "sorryAx", "error:"))):
            sys.exit(text + "\nVerification failed")
        return "$ " + cmd + "\n" + text.rstrip() + "\nexit 0\n"

    logs["build.txt"] = run("lean --version", "4.36.0") + run("lake --version", "4.36.0")
    logs["build.txt"] += run("lake build", "Build completed successfully")
    logs["statements.txt"] = run("lake env lean Statements.lean", *["'" + c + "'" for c in checks])
    logs["axioms.txt"] = run("lake env lean --run Audit.lean", f"PASS {len(proofs)} modules,",
                              *["module " + ".".join(p.with_suffix("").parts) + " (" for p in proofs])
    logs["replay.txt"] = run("lake env leanchecker --fresh --verbose Radio", "replaying Radio with --fresh")
    logs["tables.txt"] = run("python tables.py", "PASS")
    logs["sha256.txt"] = "".join(hashlib.sha256((Path(tmp)/p).read_bytes()).hexdigest()
                                    + "  " + p.as_posix() + "\n" for p in inputs)
if "--record" in sys.argv:
    out = root / "verification"
    out.mkdir(exist_ok=True)
    for name, data in logs.items():
        (out / name).write_bytes(data.encode("utf8"))
print("PASS", len(claims), "public theorems")
print(logs["axioms.txt"].splitlines()[-2])
