#!/usr/bin/env python3
"""Source-level premise lattice, fifth cycle.
Common baseline = classical monotonic consequence, positive model of full
theory, proof of candidate support and countermodels of full-minus-one
premise. No timeout/negative search is a verdict. Exact classification is
claimed only when the certificates cover every subset. OIT uses the SAME
source inputs/certificates; this is not an OIT advantage demonstration.
"""
import hashlib, itertools, json, pathlib, re, subprocess, sys

OUT = pathlib.Path("anselm-comparison/source-lattice")
OUT.mkdir(parents=True, exist_ok=True)
SPECS = {
    "B": ("73d334c3f95b4f2a7eafdf2559652a375ff12200a05324a9eb59c3e0d0b2bd6d",
          ["desc1","desc2","sortIsThe","defMax","p1","lemma2","p2","nameG"],
          ["desc2","sortIsThe","defMax","p2","nameG"]),
    "C": ("3e28ef2d66ab1706746a1735f78e7ae08c761c32fbda3969d08080a396a53570",
          ["defMax","sortNG","p1","p2","lemma2","uniqueEx","bridge"],
          ["defMax","sortNG","p1","p2","lemma2","uniqueEx","bridge"])
}
CONNECTED = "all x all y ((Object(x) & Object(y)) -> (Ex2(greater_than,x,y) | Ex2(greater_than,y,x) | x=y))"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_source(version, path):
    data = pathlib.Path(path).read_bytes()
    digest, names, support = SPECS[version]
    if sha(data) != digest:
        raise ValueError("Source changed; refuse positional labels: "+version)
    uncommented = re.sub(r"%[^\n]*", "", data.decode("utf-8"))
    blocks = re.findall(r"formulas\((assumptions|goals)\)\s*\.(.*?)end_of_list\s*\.",
                        uncommented, re.S)
    if [name for name, _ in blocks] != ["assumptions","goals"]:
        raise ValueError("Unexpected source blocks")
    formulas = [" ".join(f.split()) for f in blocks[0][1].split(".") if f.strip()]
    goals = [" ".join(f.split()) for f in blocks[1][1].split(".") if f.strip()]
    if len(formulas) != len(names) or len(goals) != 1:
        raise ValueError("Unexpected source formula count")
    return dict(zip(names, formulas)), goals[0], support

def document(premises, goal=None):
    s = "formulas(assumptions).\n" + "".join("("+p+").\n" for p in premises) + "end_of_list.\n"
    if goal is not None:
        s += "formulas(goals).\n("+goal+").\nend_of_list.\n"
    return s.encode("utf-8")

def run(label, tool, premises, goal=None):
    data = document(premises, goal)
    (OUT/(label+".in")).write_bytes(data)
    args = ["-t","30"] if tool=="prover9" else ["-c","-N","4","-P","1","-p","0","-m","1","-t","30"]
    try:
        p = subprocess.run([tool]+args, input=data, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=90)
        code, log = p.returncode, p.stdout
    except subprocess.TimeoutExpired as e:
        code, log = -999, e.stdout or b""
    (OUT/(label+".out")).write_bytes(log)
    text = log.decode(errors="replace")
    status = "unknown"
    if code==0 and tool=="prover9" and "THEOREM PROVED" in text.upper():
        status="proof"
    if code==0 and tool=="mace4" and re.search(r"(?m)^\s*interpretation\s*\(", text):
        status="model"
    result = dict(name=label, engine=tool, status=status, exit=code,
                  inputSHA256=sha(data), outputSHA256=sha(log))
    print(json.dumps(result), flush=True)
    return result

def analyze(version,path):
    formulas,goal,support = read_source(version,path)
    names = list(formulas)
    records = {}
    records["full_positive"] = run(version+"_full_positive","mace4",list(formulas.values())+[goal])
    records["candidate_proof"] = run(version+"_candidate_proof","prover9",[formulas[k] for k in support],goal)
    # Essentiality certificates use FULL source minus one, not merely
    # candidate minus one: this excludes alternative supports too.
    for k in names:
        ps = [f for name,f in formulas.items() if name!=k]
        if k in support:
            records["omit_"+k] = run(version+"_omit_"+k+"_negative","mace4",ps+["-("+goal+")"])
        else:
            # Independent redundant-premise proof, no model finder timeout.
            records["omit_"+k] = run(version+"_omit_"+k+"_proof","prover9",ps,goal)
    if version=="C":
        records["not_connected"] = run("C_full_not_connected","mace4",
                                         list(formulas.values())+["-("+CONNECTED+")",goal])
    proof_support = set(support) if records["candidate_proof"]["status"]=="proof" else None
    essential = {k for k in support if records["omit_"+k]["status"]=="model"}
    live = records["full_positive"]["status"]=="model"
    rows=[]
    for mask in range(1<<len(names)):
        chosen={k for i,k in enumerate(names) if mask & (1<<i)}
        proves = proof_support is not None and proof_support<=chosen
        omitted = sorted(essential-chosen)
        if proves and omitted:
            raise RuntimeError("Inconsistent evidence")
        rows.append(dict(mask=mask, selected=[k for k in names if k in chosen],
                         positiveWitness=live,
                         verdict="entails" if proves else ("open" if live and omitted else "unknown"),
                         positiveCertificate="full_positive" if live else None,
                         entailmentCertificate="candidate_proof" if proves else None,
                         negativeCertificate="omit_"+omitted[0] if omitted else None))
    exact = all(r["verdict"]!="unknown" for r in rows)
    minimal = [support] if exact and live and proof_support is not None and essential==set(support) else None
    return dict(sourceVersion=version,sourceSHA256=SPECS[version][0],
                formulas=formulas,goal=goal,candidate=support,checks=records,
                exactClassification=exact,uniqueMinimalSupport=minimal,
                counts={s:sum(r["verdict"]==s for r in rows) for s in ("entails","open","unknown")},
                rows=rows)

# Same target in BOTH actual source signatures (no Is_the or g).
# Uses the source's existence relation constant e and system equality.
COMMON_GOAL = ("exists x (Object(x) & Ex1(none_greater,x) & Ex1(e,x) & "
               "(all y ((Object(y) & Ex1(none_greater,y)) -> y=x)))")
COMMON_SUPPORT = {
    "B": ["desc2","sortIsThe","defMax","lemma2","p2","nameG"],
    "C": ["defMax","sortNG","p1","p2","lemma2","uniqueEx","bridge"]
}

def analyze_common(version,path):
    formulas,original_goal,_ = read_source(version,path)
    names=list(formulas)
    support=COMMON_SUPPORT[version]
    prefix=version+"_common_"
    records={}
    records["full_positive"]=run(prefix+"full_positive","mace4",list(formulas.values())+[COMMON_GOAL])
    records["candidate_proof"]=run(prefix+"candidate_proof","prover9",[formulas[k] for k in support],COMMON_GOAL)
    for k in names:
        ps=[f for key,f in formulas.items() if key!=k]
        if k in support:
            records["omit_"+k]=run(prefix+"omit_"+k+"_negative","mace4",ps+["-("+COMMON_GOAL+")"])
        else:
            records["omit_"+k]=run(prefix+"omit_"+k+"_proof","prover9",ps,COMMON_GOAL)
    # B's missing name also removes a route to sortNG. Restoring the
    # explicit C sorting statement should restore entailment of Q.
    if version=="B":
        unnamed=[f for key,f in formulas.items() if key!="nameG"]
        records["unnamed_sorted_proof"]=run(prefix+"unnamed_sorted_proof","prover9",
            unnamed+["Relation1(none_greater)"],COMMON_GOAL)
        records["unnamed_sorted_live"]=run(prefix+"unnamed_sorted_live","mace4",
            unnamed+["Relation1(none_greater)",COMMON_GOAL])
        records["unnamed_unsorted_negative"]=run(prefix+"unnamed_unsorted_negative","mace4",
            unnamed+["-Relation1(none_greater)","-("+COMMON_GOAL+")"])
    proof=records["candidate_proof"]["status"]=="proof"
    live=records["full_positive"]["status"]=="model"
    essential={k for k in support if records["omit_"+k]["status"]=="model"}
    rows=[]
    for mask in range(1<<len(names)):
        chosen={k for i,k in enumerate(names) if mask & (1<<i)}
        entails=proof and set(support)<=chosen
        omitted=sorted(essential-chosen)
        if entails and omitted:
            raise RuntimeError("Inconsistent certificates")
        rows.append(dict(mask=mask,selected=[k for k in names if k in chosen],
            verdict="entails" if entails else ("open" if live and omitted else "unknown"),
            positiveCertificate="full_positive" if live else None,
            entailmentCertificate="candidate_proof" if entails else None,
            negativeCertificate="omit_"+omitted[0] if omitted else None))
    exact=all(r["verdict"]!="unknown" for r in rows)
    minimal=[support] if exact and live and proof and essential==set(support) else None
    return dict(sourceVersion=version,sourceSHA256=SPECS[version][0],originalGoal=original_goal,
        commonGoal=COMMON_GOAL,formulas=formulas,checks=records,exactClassification=exact,
        uniqueMinimalSupport=minimal,counts={k:sum(r["verdict"]==k for r in rows)
        for k in ("entails","open","unknown")},rows=rows)

def main():
    results=[analyze(v,p) for v,p in zip(("B","C"),sys.argv[1:])]
    report=dict(protocol="Fifth cycle: exact source-level lattice via monotonic certificates",
                results=results,
                limitations=[
                    "Formula extraction is pinned to source byte hashes, not a certified parser.",
                    "External proof/model success markers and exit codes are trusted; tables not independently checked yet.",
                    "The named B goal and existential C goal are different; do not compare support cardinalities as a philosophical advantage.",
                    "A common context-aware pinpointing baseline can reproduce these classifications.",
                    "No finite search failure is classified as proof or countermodel."
                ])
    (OUT/"source-lattice-report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps([dict(source=r["sourceVersion"],exact=r["exactClassification"],
                         counts=r["counts"],minimal=r["uniqueMinimalSupport"]) for r in results]),flush=True)
    common=[analyze_common(v,p) for v,p in zip(("B","C"),sys.argv[1:])]
    common_report=dict(protocol="Fifth cycle: identical object-language target Q on original B/C sources",
        results=common,limitations=[
            "Same target, not automatically same source grouping or epistemic warrant.",
            "Context-aware pinpointing with proof/model certificates can reproduce these logical verdicts.",
            "The external parser and model tables are not yet independently kernel-checked.",
            "No timeout is a verdict, and no claim of novelty is inferred from minimal support counts."
        ])
    (OUT/"common-target-report.json").write_text(json.dumps(common_report,indent=2)+"\n")
    print("COMMON_TARGET "+json.dumps([dict(source=r["sourceVersion"],exact=r["exactClassification"],
        counts=r["counts"],minimal=r["uniqueMinimalSupport"]) for r in common]),flush=True)
    if not all(r["exactClassification"] and r["uniqueMinimalSupport"] for r in common):
        raise SystemExit("Incomplete common-target certificates")
    b=common[0]["checks"]
    for k,status in [("unnamed_sorted_proof","proof"),("unnamed_sorted_live","model"),
                     ("unnamed_unsorted_negative","model")]:
        if b[k]["status"]!=status:
            raise SystemExit("Incomplete naming/sorting certificate: "+k)
    # CI success means exact lattice classification, not mere script completion.
    if not all(r["exactClassification"] and r["uniqueMinimalSupport"] for r in results):
        raise SystemExit("Incomplete certificates: inspect unknowns; do not claim exact support.")

if __name__=="__main__":
    if len(sys.argv)!=3:
        raise SystemExit("Usage: script source-B.in source-C.in")
    main()
