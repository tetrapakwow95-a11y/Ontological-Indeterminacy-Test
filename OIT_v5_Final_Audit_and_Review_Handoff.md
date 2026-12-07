# OIT v5.0 — final internal audit and review handoff

7 December 2026. Fourth review cycle. Internal audit, not independent peer review.

## Review scope

Read OIT_Comparative_Methodology_Manuscript_v5.md as the principal manuscript. The archived v4 manuscript and OIT_v5_Supplementary_Examples_and_Regressions.md document earlier examples and regressions; they are not competing current manuscripts. The editorial draft is historical, not the review target.

## Frozen evidence

- Lean and external prover CI both succeeded on commit d1b584d08506c8bc30eefc11d11830e8b5257ce9.
- [Lean CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307477): 35 standalone source compilations without reported sorryAx; eleven AnselmFOLExport axiom checks, using only standard Lean axioms or none; nine emitted formulas exactly match the shared input manifest. Mathlib commit 0c200c9b54fe785fbaeea52be8f47c60245788bc, Lean 4.37.0-rc2.
- [External CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307249): 25 checks, seven PROVER9 proofs and eighteen MACE4 model outputs. The original B/C inputs were executed unmodified; the other tests address the declared reduced relational task, not the complete sorted originals.
- [Shared-export report](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/d0a65c619a767fad3d22067dc09a90c6d5762680/OIT_Anselm_Shared_Export_Report_2026-12-07.json); [external input/output artifact](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307249/artifacts/16067114454). The source artifact from the same earlier commit [is here](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307477/artifacts/16066314513); it predates the final v5 manuscript.
- [Lean source](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/d1b584d08506c8bc30eefc11d11830e8b5257ce9/OIT_Anselm_Description_Scope_Audit.lean); [formula manifest](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/d1b584d08506c8bc30eefc11d11830e8b5257ce9/OIT_Anselm_FOL_Export.json); [comparison script](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/d1b584d08506c8bc30eefc11d11830e8b5257ce9/OIT_Anselm_Prover9_Comparison.py).
- Failed setup and output-format attempts preceded successful prover CI; a formula identifier regex initially omitted p1 from the Lean export comparison despite successful compilation. The regex correction is included in the frozen commit. These failures are not hidden or counted as successes.
- The earlier RoughSets comparator checked 10 finite configurations, 32 local verdicts and 62 row comparisons. The primary case is now Anselm, not this regression.

## Response to the previous review

| Objection | Status | Evidence / residual limitation |
|---|---|---|
| Split and duplicated attachments | Addressed in project packaging | CI creates a unique-path ZIP with checksums and commit identifier; it includes all 35 standalone Lean sources. Actual reviewer access is unconfirmed. |
| No reproducible dependency pin | Addressed in project CI | Mathlib revision checked explicitly; Lean version and dependency manifest archived. No independent human replay. |
| No substantive common-task comparison | Substantially addressed, not closed | Published B/C inputs executed and shared reduced premise-lattice task run in PROVER9/MACE4. Not a comparison with the full PVS/Rushby workflow, the 2022 refined reconstruction or every competing methodology. |
| Shallow proxy cases | Partly addressed | Anselm is the principal historical controversy, with explicit scope and deletion analysis; the reduced case still needs historical scrutiny. |
| Unverified external translation | Partly addressed | Lean proves semantics of the reduced AST and its definitional expansion; nine exact export matches in CI. No kernel-certified external parser, full sorted-source translation, model import, R row export or general observation-incidence generator. |
| Artificial evidence and rival constructs | Addressed editorially | Removed from the principal case; previous examples retained as regressions, not evidence of epistemic warrant. |
| Excessive prose and redundant cases | Addressed editorially | Main v5 is approximately one third the length of v4; earlier examples in a supplement. |
| Incomplete bibliography / novelty | Open in part | New central-case references checked, including Rushby 2020 and Oppenheimer–Zalta 2022. Inherited references not all exhaustively revalidated; systematic priority review and demonstrated practical utility remain open. |
| AI provenance | Explicitly disclosed | No claim of independent human review, authorial endorsement or independently reproduced verification. |

## Claims to challenge

In the fixed reduced signature, let D denote existence of a uniquely maximal conceivable object and Q its real existence. W is the weak second-premise scope, S the strong scope. Lean and the external prover agree on W iff (D implies Q), S iff Q (Lean; external checks S entails Q plus liveness), and (W and not S) iff not D (both). The exact identity is relative to the stated definitions. It is not an inference that the original sorted C and D theories are globally equivalent or that Anselm begs the question.

The reduced C theory has three explicit nonlogical premises. All seven proper subsets have both target polarities witnessed; the complete theory entails Q and has a positive witness. The minimal package is unique relative to that three-element library and fixed definitions. No failure-to-find in finite search is interpreted as entailment. The original authors already identified the difference in proof dependencies; Rushby developed mechanized analyses of closely related questions. Do not attribute priority to OIT merely because it packages these facts together.

## Suggested reviewer instructions

Conduct a skeptical review of v5 against the previous Major Revision. Inspect the actual attached source and evidence before assessing claims. Distinguish (1) semantic and Lean correctness, (2) faithful reconstruction and scope of the comparison, (3) methodological originality against existing literature, (4) practical usefulness, and (5) provenance. Identify which objections are resolved, partially resolved, or open. Test the exact description-scope theorem and premise-lattice claim, and distinguish the reduced task from the original sorted encodings. Compare with Rushby 2013/2018/2020, Garbacz 2012 and Oppenheimer–Zalta 2022 rather than treating the 2017 correction as the end of the debate. Report blockers with specific evidence and feasible experiments. State precisely which files you could not inspect. Give a publication recommendation without assuming that successful CI establishes historical fidelity or originality.

## Primary source references

- Oppenheimer & Zalta, corrected computational implementation (2017): https://mally.stanford.edu/cm/ontological-argument/
- Garbacz (2012): https://doi.org/10.1080/00048402.2011.636177
- Rushby (2020), pp. 229–253: https://doi.org/10.1007/978-3-030-43535-6_13 ; updated paper https://arxiv.org/abs/2205.14071
- Oppenheimer & Zalta (2022): https://doi.org/10.30965/26664275-bja10054

The eight internal development phases are complete in content once this handoff and the final package configuration are committed. A fresh package CI check and external review are separate outcomes; neither should be described as completed before confirmation. The project is a transparent working paper, not an accepted publication.
