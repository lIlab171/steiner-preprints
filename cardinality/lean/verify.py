"""Compile the project from source, then replay its proofs with the Lean kernel.

Run with `lake env python3 verify.py` after fetching the mathlib cache.
"""
import concurrent.futures as cf
import graphlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    os.chdir(Path(__file__).resolve().parent)
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not re.search(r"\bversion 4\.19\.0\b", version):
        raise SystemExit(f"Expected Lean 4.19.0, found {version.strip()}")
    print(version.strip(), flush=True)
    sources = {
        ".".join(p.with_suffix("").parts): p
        for kind in ("NP", "ST", "CG")
        for p in [Path(f"{kind}.lean"), *Path(kind).glob("*.lean")]
        if p.is_file()
    }
    imports = re.compile(r"^import +((?:NP|ST|CG)(?:\.\w+)*)\b", re.M)
    order = graphlib.TopologicalSorter(
        {name: set(imports.findall(p.read_text(encoding="utf-8")))
         for name, p in sources.items()}
    )
    order.prepare()
    with tempfile.TemporaryDirectory() as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([tmp, env["LEAN_PATH"]])
        env.setdefault("LEAN_NUM_THREADS", "1")

        def build(name):
            source = sources[name]
            dest = Path(tmp) / source.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-o", dest, source], env=env, check=True)
            return name

        jobs = set()
        with cf.ThreadPoolExecutor(max_workers=3) as pool:
            while order.is_active():
                jobs.update(pool.submit(build, name) for name in order.get_ready())
                done, jobs = cf.wait(jobs, return_when=cf.FIRST_COMPLETED)
                for task in done:
                    order.done(task.result())
        print(f"Compiled {len(sources)} modules from source.", flush=True)
        subprocess.run(["lean", "--run", "Kernel.lean"], env=env, check=True)


if __name__ == "__main__":
    main()
