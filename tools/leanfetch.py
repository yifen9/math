import subprocess
import sys
import tomllib
from pathlib import Path

root = Path(sys.argv[1])
config = tomllib.loads((root / "lakefile.toml").read_text())
for req in config.get("require", []):
    if "clareLab/math" not in req.get("git", ""):
        continue
    target = root / ".lake" / "packages" / req["name"]
    if not target.exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", req["git"], str(target)], check=True)
    subprocess.run(["git", "-C", str(target), "checkout", "--quiet", req["rev"]], check=True)
