# OIT — revision VII: targeted prior-art and claim audit
Date: 7 December 2026. Status: internal review candidate, not a systematic review or independent peer review.

## Scope and method
This supplement updates OIT_Originality_Audit_2026-12-07.md after revisions I–VI. Targeted searches covered rough-set approximations, local discernibility/reducts, minimal axiom support, alternative consequence, computational metaphysics, computational hermeneutics, and adequacy of logical formalization. Evidence consists of bibliographic records, abstracts, selected accessible documentation, and the OIT source/CI history. No exhaustive database search, citation screening protocol, or full-text review of every cited work was completed. Absence of an identical system in this search is not priority evidence.

## Claim-to-precedent matrix
| Claim or mechanism | Prior art | Status after revision |
|---|---|---|
| Opposing models relative to a premise set | Classical model theory | Standard; no novelty |
| Local positive, negative, open judgments | Pawlak (1982) | Exact representation and converse encoding checked in Lean revision II; not a new approximation semantics |
| Minimal observation sets | Skowron and Rauszer (1992); relative reduct literature | Discernibility/hitting-set instance; no new optimization algorithm |
| Minimal bridge support | Peñaloza (2020) | Closely related to subset-minimal justifications; OIT additionally records liveness and a declared baseline, without asserting priority for those guards |
| Existential/universal aggregation over alternatives | Rescher and Manor (1970) | Related to weak/inevitable consequence over maximal consistent subsets; OIT alternatives are declared criteria and their cells, not necessarily maximal consistent subsets |
| Proof/model finding in metaphysics | Fitelson and Zalta (2007) | Established practice; no novelty from machine checking |
| Iterative comparison of philosophical formalizations | Fuenmayor and Benzmüller (2017–2019) | Direct methodological precedent, not a consequence-only competitor |
| Adequacy and plurality of formalizations | Brun (2012, 2014, 2023) | Direct philosophical precedent; OIT cross-space coverage is a target-relative semantic certificate, not a replacement for general adequacy criteria |
| Evidence partitions combined with epistemic logic | Knowledge and approximations (2020 publication record) | Related work already combines information/approximation structures and epistemic semantics; no claim to first integration of these fields |
| Integrated audit record | OIT project | Candidate practical contribution only; distinctiveness and usefulness remain hypotheses |

## What the new evidence establishes
- Revision I (Lean CI #49): guarded nonempty admission, live classifications and nonempty uniform families.
- Revision II (CI #51): exact rough-set representation and converse encoding. This strengthens the negative priority finding about cell semantics.
- Revision III (CI #52): model-class restriction and target-polarity coverage. Countermodels transfer upward from a live restriction; affirmative entailment need not. The bounded example is not a completeness theorem.
- Revision IV (CI #53): cross-space target-preserving model correspondence. Existence of such a relation for one target characterizes matching witness polarities, not faithful translation of a natural-language argument or preservation of arbitrary other formulas.
- Revision V: OIT_Reference_Benchmark.js compares two internally authored reference implementations on bounded Aquinas and Hegel proxies.
- Revision VI: GitHub Actions benchmark #1 successfully executed six configurations and twenty local OIT/rough-set comparisons, with an empty-admission regression. No independent competing software was executed. No speed or superiority claim follows.

Pinned evidence: [Lean #49](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47816105470), [#51](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47817788770), [#52](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47818717975), [#53](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47819598336), [benchmark #1](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47821053041). These are project CI results, not independent human reproduction.

## External comparator candidates and next empirical test
1. R package RoughSets: its published manual documents indiscernibility relations, lower/upper approximations, boundary regions and discernibility matrices. Export each admitted (criterion, model) pair as a decision-table row, mark the active observation attributes and target truth, and compare lower/upper membership to OIT. Handle zero active attributes as the one universal block and zero rows as no live verdict; document any adapter logic. This is an actual external software comparator candidate, not a result already obtained.
2. Isabelle Archive of Formal Proofs: Computer-assisted Reconstruction and Assessment of E. J. Lowe's Modal Ontological Argument (2017) provides seven argument variants and a modal embedding. Select a common argument fragment with an explicitly justified first-order translation or report noncomparability. Compare the information delivered by the two workflows on the same source, rather than assuming the existing workflow discards partition information. Do not change OIT into modal logic merely to claim a comparison.
3. Axiom pinpointing: enumerate live sufficient subsets over a declared finite library and compare with a documented justification algorithm on the same entailment oracle. Report inconsistent subsets separately. No runtime comparison is presently available.

## Proposed manuscript language
OIT is a reproducible conditional audit protocol combining existing semantic and combinatorial methods with explicit reconstruction records, admissibility guards, baseline sensitivity, and separate reports of observation refinement and premise restriction. The technical representation results establish relationships to known methods, not mathematical priority. The finite comparison provides a regression test of expected equivalences and differences, not evidence of superiority or historical validity. Whether this integration improves philosophical practice requires a common-task comparison and independent assessment.

## Sources and verification level
- Z. Pawlak (1982), Rough sets, 11:341–356. Publisher record: https://doi.org/10.1007/BF01001956
- A. Skowron and C. Rauszer (1992), The Discernibility Matrices and Functions in Information Systems. DBLP and DOI record: https://dblp.org/rec/books/sp/92/SkowronR92.html ; https://doi.org/10.1007/978-94-015-7975-9_21
- R. Peñaloza (2020), Axiom Pinpointing. Abstract: https://arxiv.org/abs/2003.08298
- N. Rescher and R. Manor (1970), On Inferences from Inconsistent Premises. Bibliographic record and consequence definitions: https://philpapers.org/rec/RESOIF ; https://doi.org/10.1007/BF00154005
- B. Fitelson and E. N. Zalta (2007), Steps Toward a Computational Metaphysics. Author publication page: https://doors.stanford.edu/abstracts/computational.html
- D. Fuenmayor and C. Benzmüller (2017), Computer-assisted Reconstruction and Assessment of E. J. Lowe's Modal Ontological Argument. AFP entry and available implementation: https://isa-afp.org/entries/Lowe_Ontological_Argument.html
- D. Fuenmayor and C. Benzmüller, A Case Study on Computational Hermeneutics: E. J. Lowe's Modal Ontological Argument. Institutional abstract: https://orbilu.uni.lu/handle/10993/37444
- D. Fuenmayor and C. Benzmüller (2019), A Computational-Hermeneutic Approach for Conceptual Explicitation. Abstract: https://arxiv.org/abs/1906.06582
- G. Brun (2012), Adequate formalization and De Morgan's argument. Abstract record: https://philpapers.org/rec/BRUAFA
- G. Brun (2014), Reconstructing Arguments: Formalization and Reflective Equilibrium, 17(1):94–129. Bibliographic record: https://doi.org/10.30965/26664275-01701006
- G. Brun, Logical Forms: Validity and Variety of Formalizations. Abstract search record: https://philpapers.org/rec/BRULFV (direct access failed; verify publication details before submission).
- Knowledge and approximations: A formal study under the perspective of information systems and rough set theory. Publisher search record: https://www.sciencedirect.com/science/article/pii/S0020025520301985 (verify full bibliographic details before submission).
- RoughSets package reference manual: https://mirror.uni-trier.de/R/web/packages/RoughSets/refman/RoughSets.html (documentation inspected; package not executed in this revision).

Conclusion: no basis for claiming established scholarly originality or publication readiness. Preserve the distinction between formal verification, practical benchmarking and philosophical validation. The author should obtain independent human review and verify remaining references. Substantial generative AI assistance is disclosed.
