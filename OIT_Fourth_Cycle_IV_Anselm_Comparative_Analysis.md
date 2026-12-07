# Fourth review cycle IV — Anselm: comparative premise and description-scope audit
7 December 2026. Executed external comparison plus checked semantic reconstruction.

## Source and evidence
Oppenheimer and Zalta's corrected computational edition: https://mally.stanford.edu/cm/ontological-argument/ ; archived original: https://mally.stanford.edu/cm/ontological-argument/old/ . The original published B and corrected C input files were fetched and run without editing their logical contents. Their SHA-256 digests and proof outputs are preserved in the successful project [CI run](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47835084109) and [artifact](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47835084109/artifacts/16067630462). The artifact contains the original and generated inputs, proofs and interpretations. The report is preserved as OIT_Anselm_External_Report_2026-12-07.json. The executed comparison used LADR 2009-11A; the build needed modern GCC compatibility flags. Both original published inputs produced proof markers. The object-domain reduction was checked separately in [Lean CI #61](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47833444177), OIT_Anselm_Description_Scope_Audit.lean. This is not a certified equivalence of the complete sorted published representations and the reduction.

## Shared reduced task
Let M(x) mean conceivable and no conceivable greater object, U(x) mean M(x) and every M-object equals x, D mean exists x U(x), and Q mean exists x (U(x) and real_exists(x)). Let G(x) mean exists y (greater(y,x) and conceivable(y)).
The three nonlogical commitments in the reduced C task are:
- Cn: all x,y (greater(x,y) or greater(y,x) or x=y).
- P1: exists x M(x).
- W: not Q implies all x (U(x) implies G(x)).
The stronger description elimination S is not Q implies exists x (U(x) and G(x)). The specialized earlier local guard O is all x (U(x) and not real_exists(x) implies G(x)). Keep fixed the definitions of M and U in every comparison. These are object-domain semantic predicates; real existence is not quantification over an empty or nonempty domain.

The Lean module proves Cn and P1 entail D; W iff (D implies Q); O iff W; S iff Q; and W and not S iff not D. Thus the difference between the two description scopes has an exact semantic boundary: non-denotation. If D is established, W and S are equivalent. Without D, W is vacuously true while S is false. This does not by itself establish that a historical author reasons circularly or that S lacks independent warrant.

## Executed premise lattice
Every row is live. P means all models satisfy Q; O means opposing models exist. Positive witnesses were found in all eight rows and negative witnesses in all seven proper subsets; Prover9 proved Q for the full set.

| Mask | Cn | P1 | W | Verdict |
|---:|---|---|---|---|
| 0 | no | no | no | O |
| 1 | yes | no | no | O |
| 2 | no | yes | no | O |
| 3 | yes | yes | no | O |
| 4 | no | no | yes | O |
| 5 | yes | no | yes | O |
| 6 | no | yes | yes | O |
| 7 | yes | yes | yes | P |

The full set is the unique inclusion-minimal support in this declared three-element library, also minimum-cardinality. It is not a claim about all possible alternative axiomatizations. The strong S alone is live and entails Q. The old guard alone admits a negative model; adding explicit D gives a proof. Prover9 independently proved both scope_gap_exact and scope_equivalence_with_denotation, and Mace4 supplied a scope-gap witness.

All 25 checks succeeded: 7 proof outputs and 18 model outputs, including the two original source proofs. No bounded failure-to-find was treated as an entailment result.

## What OIT adds, and what it does not
The external proof/model workflow can reproduce every individual logical classification of the shared reduced task, as well as the description-scope equivalence; it is not logically weaker. Exhaustive premise deletion is an elementary support enumeration, not a new pinpointing algorithm. The OIT report integrates liveness, positive/negative witnesses, the description-denotation obligation and minimal support with source provenance. That organization makes explicit why the one-premise simplification and three-premise proof have different commitment profiles. The original authors already discuss the change in proof dependency; no priority claim is made for noticing it.

A further diagnostic for baseline sensitivity follows from the proved equivalences. On the unrestricted class, W and S are not equivalent; under the added denotation premise D they agree. Restricting to D excludes the precise class of scope-gap witnesses, rather than merely distinguishing two criteria observationally. This is a genuine semantic restriction, not extra evidence that D is true. Cn and P1 supply D together; deleting either permits non-denotation. A report that gives only a success marker for both proofs does not express these dependencies, but a richer conventional proof/model report can. No superiority over such an enriched workflow has been shown.

## Remaining work
This is a shared-task executed comparison on a source-derived reduction, plus reproduction of published B/C inputs. It does not verify the translation from the full source syntax, does not establish a common-task comparison against every competing methodology, and does not constitute an independent philosophical review. The next phase must check the semantic interface and model export rather than treat generated input strings as kernel-certified. A substantive historical assessment of the description theory and scope reading is still required. The original paper and correction are the primary sources; the reduced formulas are our explicit modeling decision. No new theorem count, empirical performance advantage, or universal metaphysical conclusion follows.
