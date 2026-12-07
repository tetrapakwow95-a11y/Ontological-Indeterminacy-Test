#!/usr/bin/env python3
"""Common-task comparison: published B/C inputs, and a shared object-domain
reduction of C/D used by OIT_Anselm_Description_Scope_Audit.lean.
This is not a certified translator from the full sorted source language.
"""
import itertools
import json
import pathlib
import subprocess
import hashlib
import shutil
import re
import sys

OUT = pathlib.Path("anselm-comparison")
OUT.mkdir(exist_ok=True)
# Predicates stand for the Lean model fields. No new individual constants.
DEFS = [
    "all x (maximal(x) <-> (conceivable(x) & -(exists y (greater(y,x) & conceivable(y)))))",
    "all x (unique_max(x) <-> (maximal(x) & (all y (maximal(y) -> y=x))))",
]
GOAL = "(exists x (unique_max(x) & real_exists(x)))"
DEN = "(exists x unique_max(x))"
GW = "(exists y (greater(y,x) & conceivable(y)))"
PREMISES = {
    "connected": "all x all y (greater(x,y) | greater(y,x) | x=y)",
    "p1": "exists x maximal(x)",
    "weak": f"-{GOAL} -> (all x (unique_max(x) -> {GW}))",
    "strong": f"-{GOAL} -> (exists x (unique_max(x) & {GW}))",
    "old": f"all x ((unique_max(x) & -real_exists(x)) -> {GW})",
    "denotes": DEN,
}
def document(premises, goal=None):
    result = "formulas(assumptions).\n" + "".join(f"({p}).\n" for p in DEFS+premises) + "end_of_list.\n"
    if goal is not None:
        result += f"formulas(goals).\n{goal}.\nend_of_list.\n"
    return result

def execute(name, executable, args, data, expected):
    p = OUT / (name + ".in")
    p.write_bytes(data)
    try:
        run = subprocess.run([executable]+args, input=data, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=90)
        log = run.stdout.decode(errors="replace")
        code = run.returncode
    except subprocess.TimeoutExpired as e:
        log = (e.stdout or b"").decode(errors="replace")
        code = -999
    (OUT / (name + ".out")).write_text(log)
    # Proof/model markers, not absence of output or timeout, are the evidence.
    proof = executable == "prover9" and code == 0 and "THEOREM PROVED" in log.upper()
    model = executable == "mace4" and code == 0 and bool(
        re.search(r"(?m)^\s*interpretation\s*\(", log))
    status = "proof" if proof else "model" if model else "unknown"
    print(f"{name}: {status} (exit={code})", flush=True)
    if expected != status:
        print("INPUT:\n" + data.decode(errors="replace"), flush=True)
        print("OUTPUT:\n" + log[-16000:], flush=True)
        raise RuntimeError(f"{name}: expected {expected}, observed {status}; exit={code}")
    return {"name":name,"engine":executable,"result":status,"exit":code,
            "inputSHA256":hashlib.sha256(data).hexdigest()}

def prove(name, premises, goal=GOAL):
    return execute(name,"prover9",["-t","30"],document(premises,goal).encode(),"proof")
def model(name, premises):
    return execute(name,"mace4",["-c","-N","4","-P","1","-p","0","-m","1","-t","30"],
                   document(premises).encode(),"model")

def main():
    results=[]
    # Execute original published input bytes without rewriting their logic.
    for version, path in [("B",sys.argv[1]),("C",sys.argv[2])]:
        results.append(execute("published_"+version,"prover9",["-t","30"],
                               pathlib.Path(path).read_bytes(),"proof"))
    # All eight subsets of the three corrected non-logical commitments.
    keys=["connected","p1","weak"]
    for mask in range(8):
        chosen=[k for i,k in enumerate(keys) if mask & (1<<i)]
        ps=[PREMISES[k] for k in chosen]
        name=f"C_mask_{mask}"
        # Liveness and positive witness are separate from entailment.
        results.append(model(name+"_positive",ps+[GOAL]))
        if mask==7:
            results.append(prove(name+"_entails",ps))
        else:
            results.append(model(name+"_negative",ps+["-"+GOAL]))
    # D and early-naming mechanism: D is live; its bridge alone entails target.
    results.append(model("D_live",[PREMISES["strong"]]))
    results.append(prove("D_entails",[PREMISES["strong"]]))
    results.append(model("old_without_denotation_negative",[PREMISES["old"],"-"+GOAL]))
    results.append(prove("old_with_denotation_entails",[PREMISES["old"],DEN]))
    # Exact same-target translation diagnostic (no denotation => gap).
    gap=f"(({PREMISES['weak']}) & -({PREMISES['strong']}))"
    results.append(prove("scope_gap_exact",[],f"{gap} <-> -{DEN}"))
    results.append(prove("scope_equivalence_with_denotation",[DEN],
                         f"({PREMISES['weak']}) <-> ({PREMISES['strong']})"))
    results.append(model("scope_gap_witness",[PREMISES["weak"],"-("+PREMISES["strong"]+")"]))
    report={"protocol":"OIT fourth cycle III: published inputs and shared reduced object-domain task",
            "checks":len(results),"allChecksPassed":True,"results":results,
            "limitations":["Published B/C run is reproduction of their inputs, not proof of equivalence to the reduction.",
                "Reduced task uses first-order definitions of the Lean semantic predicates; translation not kernel-certified.",
                "Finite models are existence witnesses, not evidence of completeness of bounded search.",
                "No independent human reproduction, practical superiority or historical validation is claimed."]}
    (OUT/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__":
    main()
