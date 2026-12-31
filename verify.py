"""Rebuild the covering-sequence argument from source. No prebuilt Lean artifacts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, os, re, shutil, subprocess, time, sys

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
OLD = "Ring Separation Upper Projection Table Conclusion Bridge Narrow First Audit Third Final".split()
FAST = "Sprint Masks Perms Runners".split()
REST = ("Fourth Input EndgameCore Endgame LiftInit ExpandFast Charge Residual "
        "DiveProof Support SpeedSym ParallelEnd Assembly Boundary Closure ReturnBase "
        "ReturnStep VisitReturn InitialTrace ReturnProof SevenReturn").split()
LAST = ["Census", "Optimal", "SixLifts"]
ALL = OLD + FAST + REST + LAST
EXPECTED = {"propext", "Classical.choice", "Quot.sound",
            "Speed.checkedSevens._native.native_decide.ax_1_1",
            "Speed.middle_passes._native.native_decide.ax_1_1"}

def check_axioms(log):
    for name in ["Nine.optimal","Nine.no70","Nine.least_length","Nine.six_lifts_verified",
                 "Nine.full_classification","Nine.by_original_reduction","Nine.earlier_check_verified"]:
        check=re.search(re.escape("'"+name+"' depends on axioms: ")+r"\[([^\]]*)\]",log)
        expected = set(EXPECTED)
        if name in {"Nine.six_lifts_verified","Nine.full_classification","Nine.by_original_reduction","Nine.earlier_check_verified"}:
            expected.add("Speed.closure_ok._native.native_decide.ax_1_1")
        if not check or {s.strip() for s in check.group(1).split(",")} != expected:
            raise RuntimeError("unexpected axiom report "+name)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("-j", type=int, default=min(18,os.cpu_count() or 1), help="Lean worker count for the census")
    ap.add_argument("--replay",action="store_true",help="also run leanchecker on each compiled module")
    ap.add_argument("--base-only",action="store_true",help="stop before the long middle search, leaving a conditional result")
    ap.add_argument("--control",action="store_true",help="run the separate omission test (not imported into Optimal)")
    args = ap.parse_args()
    if args.j < 1: ap.error("-j must be positive")
    lean = shutil.which("lean")
    if not lean: raise SystemExit("Please install elan or Lean 4.35.0.")
    pre = Path(subprocess.check_output([lean,"--print-prefix"],cwd=ROOT,text=True).strip())
    suffix = ".exe" if os.name=="nt" else ""
    binpath = pre / "bin"
    start = time.monotonic()
    with TemporaryDirectory(prefix="lean71-",dir=ROOT) as tmp:
        work = Path(tmp)
        env = {**os.environ,"LEAN_PATH":str(work),"PATH":str(binpath)+os.pathsep+os.environ["PATH"]}
        modules = OLD + FAST + REST + ([] if args.base_only else LAST)
        for name in modules + (["Negative"] if args.control else []):
            source = SRC / (name+".lean")
            text=source.read_text(encoding="utf-8")
            if re.search(r'\b(sorry|admit|implemented_by|unsafe|extern)\b|^\s*axiom\s',text,re.M):
                raise RuntimeError("unexpected source directive: "+name)
            if len(re.findall(r'(?:^\s*|\bby +)native_decide\s*$',text,re.M)) != int(name in ["Census","Endgame","Negative","Closure"]):
                raise RuntimeError("unexpected native computation: "+name)
            shutil.copyfile(source,work/source.name)
        shutil.copyfile(SRC/"hints8.txt",work/"hints8.txt")

        def run(cmd,*arguments):
            t=time.monotonic()
            print(f"[{t-start:.1f}s]",cmd,*arguments,flush=True)
            proc = subprocess.run([str(binpath/(cmd+suffix)),*arguments],cwd=work,env=env,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                  encoding="utf-8",errors="replace")
            print(proc.stdout,end="",flush=True)
            proc.check_returncode()
            if "sorryAx" in proc.stdout or "warning:" in proc.stdout:
                raise RuntimeError("warning or placeholder")
            return proc.stdout

        if "version 4.35.0," not in run("lean","--version"):
            raise RuntimeError("Use Lean 4.35.0")
        n=str(min(args.j,4))
        plugin = "Runners" + (".dll" if os.name=="nt" else ".dylib" if sys.platform=="darwin" else ".so")
        for name in OLD + FAST + REST:
            more = ["-c",name+".c"] if name in FAST else []
            run("lean","-j",n,"-o",name+".olean",*more,"./"+name+".lean")
        if args.control or not args.base_only:
            # Link only C emitted by Lean. No user-written native extension is loaded.
            run("leanc","-O3","-shared","-o",plugin,*(name+".c" for name in FAST))
            flag = "--plugin=./"+plugin
            if args.control:
                run("lean","-j",n,flag,"Negative.lean")
        if not args.base_only:
            print("Running the entire middle search. No partial success is accepted.",flush=True)
            run("lean","-j",str(args.j),flag,"-o","Census.olean","Census.lean")
            final=run("lean","-j",n,"-o","Optimal.olean","Optimal.lean")
            final+=run("lean","-j",n,"-o","SixLifts.olean","SixLifts.lean")
            check_axioms(final)
        if args.replay:
            # Replays axioms as axioms. Native execution is checked by the build above.
            for mod in modules: run("leanchecker","-v",mod)
    msg = "BASE ONLY: no lower bound 71 here." if args.base_only else "Verified least length 71 with two Lean native evaluations. The original six-lift specification uses a third."
    print(msg,"Time %.1f s"%(time.monotonic()-start),flush=True)

if __name__ == "__main__":
    main()
