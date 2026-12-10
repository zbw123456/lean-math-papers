"""Build the 264-block K4,4 certificate separately or force a fresh kernel replay."""
import argparse
import ctypes
import hashlib
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "MathPapers.Combinatorics."
MODULE = PACKAGE + "BKWFourScan"
SOURCE = Path(*MODULE.split(".")).with_suffix(".lean")

def process_tree(pid):
    """Sample only this invocation and its descendants. RSS values are bytes."""
    if sys.platform == "darwin":
        lib = ctypes.CDLL("/usr/lib/libproc.dylib")
        def read(current):
            storage = ctypes.create_string_buffer(1024)
            status = lib.proc_pid_rusage(current, 0, ctypes.byref(storage))
            rss = ctypes.c_uint64.from_buffer(storage, 64).value if status == 0 else 0
            children = (ctypes.c_int * 256)()
            count = lib.proc_listchildpids(current, children, ctypes.sizeof(children))
            return rss, children[:max(count, 0)]
    elif sys.platform.startswith("linux"):
        def read(current):
            proc = Path("/proc") / str(current)
            try:
                status = (proc / "status").read_text().splitlines()
                rss = next((int(line.split()[1]) * 1024 for line in status if line.startswith("VmRSS:")), 0)
                children = set()
                for path in (proc / "task").glob("*/children"):
                    children.update(map(int, path.read_text().split()))
                return rss, children
            except (FileNotFoundError, ProcessLookupError):
                return 0, ()
    else:
        raise RuntimeError("The RSS guard supports Linux and macOS")
    stack = [pid]
    seen = set()
    while stack:
        current = stack.pop()
        if current > 0 and current not in seen:
            seen.add(current)
            rss, children = read(current)
            stack.extend(children)
            yield rss

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="recheck the actual source even if Lake already built it")
    parser.add_argument("--rss-limit-mib", type=int, default=os.environ.get("BKW_FOUR_RSS_LIMIT_MIB"),
                        help="optional per-process sampled RSS ceiling in MiB (also BKW_FOUR_RSS_LIMIT_MIB)")
    args = parser.parse_args()
    if args.rss_limit_mib is not None and args.rss_limit_mib <= 0:
        parser.error("--rss-limit-mib must be positive")
    limit = args.rss_limit_mib * 1024**2 if args.rss_limit_mib is not None else None
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    lake = ["bash", "scripts/lake.sh"]
    for dependency in ["BKWScanBlocks", "BKWFourSchedule"]:
        subprocess.run(lake + ["build", PACKAGE + dependency], env=env, cwd=ROOT, check=True)
    command = (lake + ["env", "lean", "-j1", "-DwarningAsError=true", str(SOURCE)] if args.fresh
               else lake + ["build", MODULE])
    start = time.monotonic()
    proc = subprocess.Popen(command, cwd=ROOT, env=env, start_new_session=True)
    peak = 0
    try:
        while proc.poll() is None:
            peak = max(peak, *process_tree(proc.pid))
            if limit is not None and peak > limit:
                raise RuntimeError(f"K4,4 numerical replay exceeded the {args.rss_limit_mib} MiB per-process RSS limit")
            time.sleep(0.10)
        if proc.returncode:
            raise subprocess.CalledProcessError(proc.returncode, command)
    finally:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGTERM)
            proc.wait()
    digest = hashlib.sha256((ROOT / SOURCE).read_bytes()).hexdigest()
    print(f"K4_NUMERIC_OK {digest} mode={'fresh' if args.fresh else 'lake'} "
          f"wall_seconds={time.monotonic()-start:.2f} sampled_peak_MiB={peak/1024**2:.1f}")

if __name__ == "__main__":
    main()
