# The Ontological Indeterminacy Test (OIT)
## A verified conditional audit of premise dependence and representation in philosophical arguments

**Version 7.0 — working paper, 14 December 2026.** Sixth-cycle research candidate. Not peer reviewed. New formal results verified at af86693e0911a68d9826a43909310a6f531d9948 (CI #92); this editorial revision follows that pin. The v6 results and their separate evidence pins remain intact.

### Abstract

OIT is a conditional protocol for comparing admitted reconstructions, live model classes, semantic consequence and premise-dependence certificates. Its general classification and observation-selection machinery has explicit connections to existing rough-set and hitting-set techniques. The principal case studies the archived B and corrected C computational encodings of Anselm's ontological argument. Using the original input files, we classify all 384 premise subsets for the respective source targets, and repeat the classification for an identical object-language target. The aligned task yields unique minimal supports of six and seven premises, respectively; all remaining subsets have both target polarities witnessed. A separately transcribed guarded first-order semantics establishes exact projections of the full theories and agreement on every formula of a restricted common object language, despite their different auxiliary commitments. Deletion of P2 leaves opposite target polarities; the respective P2 statements are equivalent to the aligned target relative to their corresponding structural bases. A guarded reconstruction of the authors' 2022 revision confirms the three-premise dependency and isolates the content of the weakened second premise. The v6 verification covered 37 standalone Lean sources; finite semantic replay checks 50 transcribed MACE4 interpretations and 324 formula evaluations. Incidence-table correctness is derived from explicit local certificates rather than assumed as a final equivalence. The sixth cycle adds a target-sensitive analysis of semantic commitment, conditional alignment and live-cell preservation. Under a weakened common Anselm background, uniqueness-sensitive and existential targets and the two second-premise formulations form a strict hierarchy. Three further relational case studies separate root existence, coverage, necessity and joint-principle uniqueness. CI #92 compiled 42 standalone sources; 155 new theorem declarations are individually classified by kernel-reported dependencies. These results support a reproducible comparative audit, not a new logic, an established priority claim, a proof of epistemic circularity, or a theological verdict.

## 1. Problem and scope
A valid derivation may obscure a controversial commitment introduced by formalization. Conversely, a countermodel of a weakened premise set does not refute the complete argument. OIT records the exact formal inputs, live model classes, targets, alternatives and scope of each conclusion. Its object language in the principal case is relational first-order logic with identity; quantification over model classes and predicates in Lean is metatheoretical, not an extension of that object language.

For a live theory T and sentence q, positive and negative entailment exclude opposite witnesses; openness requires both a model of T with q and one with not q. A dead theory is reported separately rather than treated as substantive support for every sentence. These are standard semantic notions. The proposed contribution is a common reporting discipline, not an invention of semantic independence.

## 2. Core semantic framework
Let C be criteria, W interpretations, I observations, a(c) admission, g(c,w) membership in the criterion's model class, e(i,c) the observation value, and v(i) the active observations. Every admitted criterion has a model. Define c ~ d iff their active observation values agree. Let Cell(c) contain exactly those w for which some admitted d with c ~ d satisfies g(d,w).

For admitted c, the three exclusive live local verdicts are: q throughout Cell(c), not q throughout Cell(c), or both polarities represented. Possible(q) means some admitted cell entails q. Robust(q) means admission is nonempty and every admitted cell entails q. Both possible polarities can coexist in distinct cells; neither global polarity follows from this. With fixed admission and model classes, robust consequence is invariant under partition refinement: it is consequence on the union of admitted model classes.

The Lean modules CentralMetaTheorem, UnifiedFramework and NonVacuityAudit establish the selection characterization, local trichotomy, decomposition of open cells, envelope invariance and guarded profiles. An open cell can arise from opposing witnesses within one criterion or from disagreement between criteria. Empty admission and dead criteria require explicit handling. These are conditional classification theorems, not a decision procedure for arbitrary FOL.

### 2.1. Sensitivity and certificates
Premise restriction removes models; observation refinement splits equivalence cells without changing constituent model classes; admission restriction changes the declared alternatives. These operations have distinct epistemic interpretations. A sufficient finite bridge package is required to leave a nonempty restricted class and entail the target. For inclusion-minimal support, each proper subset has a negative witness, by liveness and monotonicity. Minimum-cardinality support is a separate notion.

For an admitted center, a bad criterion has a negative target witness. Positive licensing after observation selection holds iff the selected observations distinguish the center from every bad criterion. The finite observation problem is therefore an ordinary hitting-set problem. The private-witness characterization and exhaustive optimizer are checked. The transfer from a finite incidence table to semantic optimality is proved from row completeness and correct distinction bits (§5). These obligations cannot in general be discharged by a decision procedure for arbitrary FOL.

### 2.2. Representation, restriction and fidelity
On the admitted pair universe U = {(c,w): a(c) and g(c,w)}, identify pairs iff their criteria agree on active observations. For X = {(c,w) in U: q(w)}, positive local licensing is lower-approximation membership, negative licensing is lower membership for the complement, and openness is boundary membership. Possible licensing is nonempty lower approximation; robust licensing is nonempty U and full lower approximation. A converse encoding realizes arbitrary equivalence spaces. OIT.RoughSetRepresentation verifies these facts; local classification is not new approximation mathematics.

ModelClassRestriction distinguishes transfer of counterexamples from the additional polarity coverage needed for exact verdict transfer. CrossSpaceFidelity characterizes target-relative correspondence: a covering relation preserving the target is sufficient, and matching witness polarities suffice for such a relation for a single target. This is much weaker than faithful translation of an entire argument. Warrant and adequacy require separate evidence. The reconstruction and warrant companion modules address these boundaries without claiming general epistemological impossibility.


## 3. The source-level Anselm comparison

### 3.1. Source, language and alignment

The 2017 corrected computational edition [24] distinguishes the original description-language formulation A, its earlier implementation B, the corrected implementation C, and the simplified D. The source controversy, including Garbacz [25], Rushby [27–28] and the authors' 2022 response [29], predates OIT. The present work does not attribute the original discovery of dependency changes, naming or vacuity to OIT.

The two executed inputs are pinned by SHA-256 (Appendix A). B contains eight active assumptions: description theorems desc1 and desc2, sortIsThe, defMax, p1, lemma2, p2, and nameG. Its target is existence of the named g. C contains seven: defMax, sortNG, p1, p2, lemma2, uniqueEx, bridge. Its target existentially quantifies a description bearer that exists. In particular, connectedness is not an active separate assumption of this C file. A checked countermodel satisfies C while violating connectedness. Replacing the source lemma by connectedness strengthens the model class; it is not silently done here.

The guarded Lean reconstruction (OIT_Anselm_Published_Inputs_Audit.lean, namespace OIT.AnselmPublishedInputs) uses one ambient type D, predicates Object, Relation1, Ex1, Ex2 and Is_the, and five relation-code constants: none_greater, conceivable, greater_than, e and id. B additionally names g. Equality is actual equality; distinctness of codes and disjointness of sorts are not assumed. This is a manual semantic transcription of the active files, not a verified parser or a reconstruction of the full description/free logic.

For objects x, define M(x) = Object(x) and Ex1(none_greater,x), Cn(x) = Ex1(conceivable,x), E(x) = Ex1(e,x), and H(x) = exists y (Object(y) and Ex2(greater_than,y,x) and Cn(y)). DefMax says, for every object, M(x) iff Cn(x) and not H(x). Define U(x) = M(x) and forall y (M(y) implies y=x). Denotes abbreviates exists x U(x). The common target Q is exists x (U(x) and E(x)). This does not by itself assert that the object satisfies every intended attribute of God.

### 3.2. Exact premise lattices, two tasks

Every source formula is initially an independently selectable item. For each candidate sufficient support we obtain a PROVER9 proof, a positive full-theory MACE4 model, and negative models for full theory minus each essential premise. Monotonicity then establishes the verdict for every subset: a superset of a proved support entails Q; a subset omitting an essential premise inherits a negative witness and a positive witness from the full theory. No failure of finite search is treated as entailment. These are 384 classifications per task, not 384 independent solver calls per task.

| Task | Source | Subsets | Entailing | Open | Unknown | Unique minimal support size |
|---|---|---:|---:|---:|---:|---:|
| Respective original targets | B | 256 | 8 | 248 | 0 | 5 |
| Respective original targets | C | 128 | 1 | 127 | 0 | 7 |
| Identical target Q | B | 256 | 4 | 252 | 0 | 6 |
| Identical target Q | C | 128 | 1 | 127 | 0 | 7 |

The named B support is {desc2, sortIsThe, defMax, p2, nameG}. Aligning the target adds lemma2; the resulting six-element support is {desc2, sortIsThe, defMax, lemma2, p2, nameG}. C requires all seven formulas in both tasks. These supports are inclusion-minimal and minimum-cardinality relative to the declared source library; counting source formulas is not counting independent philosophical assumptions.

The source-level proof/model comparison also confirms that B with nameG deleted entails Q after adding Relation1(none_greater). This amended theory is live. The unnamed theory with the sorting statement false has a negative Q witness. Thus the naming condition bears a sorting burden in this encoding, and its removal is not a simple deletion of an independently isolated ontological premise. These results are reproduced in the guarded Lean semantics by b_no_name_projection_exact: its projection is exactly DefMax and Denotes and (SortNG implies Q). They do not show that the original authors overlooked naming dependence.

### 3.3. Exact projections and the representation boundary

Let K = DefMax and SortNG and Q, and I = forall objects x,y (Ex2(id,x,y) iff x=y). In the following projection, retain the ambient domain, Object, Relation1, Ex1, Ex2 and all five relation-code constants. Forget Is_the and the extra B name g. The checked theorems b_projection_exact and c_projection_exact establish respectively:

    B-expandable iff K.
    C-expandable iff K and I.

These are existential expansions at the metalanguage level, not second-order quantification added to the object language. For the forward implications, the source assumptions yield the respective core. For the reverse implications, choose the canonical description predicate (object x, unary relation code F, F exemplified by x, and every object exemplifying F equal to x); choose g as the unique maximal object for B. The C reconstruction additionally uses I to recover the unique-exemplification conditions.

A two-element countermodel distinguishes the projections when the identity-code slice is retained. The result alone does not establish a substantive ontological difference. With all codes fixed and only the interpretation of the id slice and description predicate adjustable, c_identity_completion_exact proves that C-completion is possible iff K and id differs from greater_than. Necessity follows because co-denotation together with I makes a maximal conceivable object greater than itself. Sufficiency follows by assigning equality to the identity slice, leaving greater_than unchanged. An aliased-code B witness proves the obstruction is real at this level of retention.

The next operation changes the retained signature: FreshLift embeds D into Option D and assigns the identity code to the fresh non-object none. All old Object and Relation1 values, and all old Ex1 and Ex2 tuples, are preserved. The new element is not an object; the object subtypes are bijective. The old interpretation of the identity constant is not preserved, and the full ambient cardinality can change. Theorems fresh_core_iff, fresh_bridge and b_iff_fresh_c establish that the obstruction disappears under this permitted auxiliary change. This is not a full-signature elementary extension or a claim of Morita equivalence.

### 3.4. All-formula consequence equivalence

The inductive syntax ObjectFormula has equality, unary conceivable, maximal and real-existence predicates, binary greater-than, negation, conjunction and universal quantification over the Object subtype. Variables are indexed by natural numbers with assignment update at binders; the other usual connectives and existential quantification are classically definable. The syntax excludes relation-code variables, Is_the, the identity code constant and statements about the size of the whole ambient domain.

Theorem objRealize_fresh proves preservation and reflection of satisfaction for every formula and corresponding assignment by structural induction. The description predicate is irrelevant in this language. Using the canonical B expansion of a C model and the fresh C expansion of a B model, b_c_all_object_consequences establishes:

    For every f in ObjectFormula, BObjEntails(f) iff CObjEntails(f).

Entailment here ranges over the type universe specified in the Lean declaration and all object assignments; every sentence in the declared language is included. This is a stronger statement than agreement on a single target, but weaker than equivalence of the entire original theories. It is a case-specific application of familiar preservation and reduct/expansion reasoning. Barrett and Halvorson's work on definitional and Morita equivalence [30–31] is a relevant comparator; we do not claim to have introduced a new equivalence relation on theories or established those stronger equivalences.

### 3.5. P2 deletion and exact conditional burden

Define structural bases S_B and S_C as the full respective source transcriptions with P2 deleted. Their projections are exactly DefMax and SortNG and Denotes, with I added for C. On these bases the checked results b_p2_exact_on_structure and c_p2_exact_on_structure give:

    S_B entails (P2_B iff Q).
    S_C entails (P2_C iff Q).

In the three-element PolarityModel construction, the object sort contains a single object; maximality, conceivability, greater-than, sorting and the bridge are unchanged, while real existence of that object varies. Both polarities of Q satisfy the projected P2-deleted structural bases. Canonical descriptions realize the corresponding source expansions. Thus the structural bases do not entail Q and do not entail its negation. This is a precise semantic localization of the missing commitment.

The equivalences are relative to the declared bases. They are not a general inference that any premise equivalent to a conclusion under other premises is question-begging. Whether those other premises, P2 itself, or the reconstruction are independently warranted is a further question. Rushby [28] already treats mechanized vacuity and question-begging; the authors' response [29] explicitly engages those issues. We record the dependency rather than decide the historical or epistemological dispute by definition.

### 3.6. The 2022 revision

The authors' refined argument uses a weakened second premise, alongside the first premise, connectedness and the definition associating God with the description [29]. We test an object-guarded relational reconstruction of the three-premise component, not all their free-logic semantics or their theological definition.

P2Prime says every object failing E has an H witness. P2Double restricts that implication to M objects:

    P2Double = forall x (M(x) and not E(x) implies H(x)).

The verified theorem double_exact establishes, under DefMax, P2Double iff forall x (M(x) implies E(x)). Under Denotes this is equivalent to Q (double_with_denotation_exact). Without Denotes the exact gap is AllMaxReal and not Denotes (double_gap_exact). P2Prime implies P2Double; a nonempty object-domain witness establishes strictness. Connectedness and P1 supply Denotes. Three explicit guarded countermodels certify that deletion of P1, connectedness, or P2Double permits failure of Q while the other two and DefMax hold. The examples may co-denote relation codes and are not offered as models of the full historical free logic. The authors already defend premise non-redundancy, so this is a checked reproduction and boundary analysis rather than an original refutation.

### 3.7. Target weakening: a critical extension to §§3.5–3.6

A critical suggestion supplied to the project prompted the following new comparison. Keep CBackground and P1 fixed, removing connectedness and CLemma2. Let U = Denotes (unique maximal object), Q = CommonGoal, R = WeakGoal = exists x (Max(x) and E(x)), D = P2Double, and P = CP2. Under this explicitly weakened background, the Lean results establish Q => D => R => P. Each reverse implication fails. In the common two-object carrier with both objects maximal, varying E to neither, one, or both objects witnesses, respectively, P without R, R without D, and D without Q. These are live finite countermodels with canonical descriptions. In particular CP2 is vacuous without unique denotation, whereas P2Double is equivalent to reality of every maximal object. This corrects any reading of the earlier results as unconditional equivalence; it does not contradict the conditional equivalence in §3.5 or the full revised theory in §3.6.

The precise alignment conditions on the weakened base are: Q iff R exactly when R implies U; D iff R exactly when reality of maximal objects is uniform (all or none); R iff P exactly when non-denotation implies R; Q iff P exactly when U holds. All four align exactly when U holds. These are pointwise equivalences over interpretations, hence global alignment requires them throughout the admitted class. CLemma2 and denotation coincide on this base. The weaker-target extension and follow-up contain 24 newly checked declarations in OIT_Anselm_Published_Inputs_Audit.lean. Attribution of the critical suggestion should be confirmed with its contributor before venue submission.

## 4. What the audit contributes, and what it does not

The preceding results establish a particular pattern: source premise dependence differs even when common-language consequences coincide; a gap in retained auxiliary vocabulary may vanish after a controlled change; and the P2-deleted bases still permit both target polarities. Reporting these facts together is useful for avoiding invalid transitions from a numerical support count or an auxiliary-model difference to a philosophical conclusion.

However, ordinary context-aware axiom pinpointing with liveness and countermodels can reproduce the logical subset classifications. Standard model theory can express the reduct/expansion and satisfaction results. Computational hermeneutics already considers alternatives and inferential roles [11–12,18]; Brun's work already addresses adequacy and plurality of formalizations [19–20,23]. Pawlak [13], Skowron and Rauszer [14] and Peñaloza [4] supply the established mathematical context. The project has not run a head-to-head test against the full strongest competing workflow with equal input information, or measured practical savings. The prior prospective success criterion in OIT_Fifth_Cycle_Originality_Decision.md is therefore not met. A candidate contribution is the integrated, auditable sequence of diagnostics; novelty and added utility remain unestablished. It would be misleading to replace that conclusion with theorem counts.

Earlier Aquinas/Hegel models and rough-set regressions remain supplementary. The executed RoughSets comparison reports 10 configurations, 32 local verdicts and 62 row classifications with no reported discrepancies. Those are finite regression results, not proofs of historical fidelity or comparative superiority.

## 5. Finite incidence certificates and reproducibility

For a live admitted center c, a bad criterion d is admitted and has a negative target witness. A row for d records which observations distinguish c from d. The old transfer theorem assumed Covers(s) iff Positive(s) for every subset of the pool. The new OIT.IncidenceCompleteness.exact_from_rows derives it from three local requirements: c is admitted; membership in rows is equivalent to Bad for every criterion; and each supplied bit is equivalent to the distinction predicate for that row and observation in the pool. The optimizer transfer then follows (optimal_from_rows). Given a finite criterion type and a certified Bad decision procedure, exactRows enumerates precisely the bad criteria. The existing three-criterion example proves row completeness and bit exactness and obtains the semantic optimum without assuming the final equivalence. This closes the logical transfer obligation for that example and gives a conditional certificate interface generally; it does not provide a decision procedure for arbitrary model classes, certify arbitrary external incidence tables, or remove the computational cost of obtaining semantic certificates.

The successful Lean replay (OIT_Mace4_Kernel_Replay.lean) formalizes Boolean-domain FOL satisfaction and proves eval_correct by structural induction. It verifies all 33 earlier transcribed models (192 formula evaluations) and 17 additional aligned-task models (132 evaluations) using ordinary decide, not native_decide. The two batches total 50 model records and 324 evaluations, not necessarily distinct interpretations or distinct formulas. Every verified model has a two-element ambient domain. A separate Python evaluator is supplied (OIT_Validate_Mace4_Models.py). The kernel checks the transcribed ASTs and tables, not an end-to-end parser of LADR input/output, the identity of each external table with the Lean transcription, or PROVER9 proof derivations. Two incorrect existence-code values in the common batch caused the first Lean replay to fail; they were corrected in the frozen commit. These failures illustrate the difference between a checked semantic evaluation and unchecked data ingestion.

The earlier nine-formula reduced export and its external manifest remain a separate verified interface. Its eight subset classifications are not included in the 384+384 source-lattice figures. External LADR downloads initially failed because the origin was unreachable; the successful retry used a mirror with a pinned SHA-256 of the archive. The exact workflow logs, source pin and artifact identifiers are below.

## 5.1. Cycle VI: general target sensitivity and applications

Fix a live class g of interpretations. Define p <= q when q entails p on g (p is weaker); quotient by relative equivalence. A strict comparison is certified by a model of g and p and not q. Incomparable targets require both mismatch directions. The 14 target-transfer and 17 commitment-order declarations separate direction of entailment from the trichotomy of live semantic verdicts: positive, negative, open. Distinct targets can have identical open verdicts. For p weaker than q, the possible ordered verdict pairs (p,q) are (positive,positive), (positive,open), (positive,negative), (open,open), (open,negative), (negative,negative); all six are realizable. This is standard semantic monotonicity organized as an explicit audit.

Conditional alignment: the disagreement set is M(p,q) = (p and not q) or (q and not p). A premise package supports live equivalence exactly when it leaves a live class and excludes all disagreement witnesses. Finite minimal packages admit private mismatch witnesses for each indispensable premise. Mere equivalence can be trivial (both targets uniformly true or uniformly false); nontrivial equivalence additionally requires both target polarities to survive. Two live alternative supports can be incompatible with one another. The 14 conditional-equivalence results and 14 integration results treat these distinctions in the existing criterion/observation framework. Global live equivalence on the admitted envelope need not preserve each local cell. All-cell support is exactly global live equivalence together with survival of every original admitted cell. These are finite-support and semantic results, not an effective general FOL decision procedure.

### 5.1.1. First-source reconstruction (18 declarations)

In the existing transitive irreflexive dependence skeleton, Root(x) means in-sphere and underived. Let E be root existence, U unique root, C coverage of every in-sphere object by some root (including identity), G coverage by one root. G iff U and C; U and C are incomparable even on Basis. A finite fork has two roots and distributed coverage. An isolated root plus an infinite regress has unique root but fails coverage. The two-object pair supplies G. This abstraction separates ontological commitments but does not identify dependence with motion or reproduce all of Aquinas's First Way [32,33].

### 5.1.2. Contingency reconstruction (22 declarations)

The existing VerticalThirdWayCompanion.LocalBase requires an inhabited contingent predicate, a complementary necessary predicate, and dependence of every contingent object. N is an uninterpreted unary predicate, not a modal operator. Write J(x) = N(x) and not Derived(x). The targets are E = exists x N(x), I = exists x J(x), D = forall x(C(x) implies exists y(J(y) and R(y,x))), G = exists y(J(y) and forall x(C(x) implies R(y,x))). The strict chain G => D => I => E is witnessed by a mixed infinite regress, an isolated independent necessary object, and a four-object two-fiber model. A shared-coverage variant has the same domain, contingency and necessity predicates and independent roots as the two-fiber model, yet has common coverage. Common coverage does not entail uniqueness. Under at-most-one independent necessary object, distributed and common coverage coincide; uniform coverage of each contingent object by each independent necessary object is another sufficient alignment bridge. This is not a proof about modal necessity or a further totality object; no claim of refuting the full Third Way [32,33].

### 5.1.3. Filioque reconstruction (32 declarations)

The Catholic formulation distinguishes procession from Father and Son from procession as one principle [34]. Use an ordinary equality signature with distinct father, son and spirit constants, a principle predicate, participation and production relations. Active(p) means p is a principle producing the spirit. B asserts that each of father and son participates in some active principle; J asserts shared participation in one; U asserts shared participation and exactly one active principle. U => J => B, with strict converses on Base (distinct persons and B). On any signature, U iff J and A and F and S, where A is coverage of active principles by father or son, F and S are respective at-most-one participation conditions. A joint token plus a second unparticipated active token shows why local functionality does not suffice without coverage. Two joint tokens show that universal joint participation does not suffice for uniqueness. The five-element models preserve distinct persons; the reification of principle tokens is a modeling choice, not a claim that a principle is a fourth divine person or separate divine substance. The weak participation base is not the full dogma. Historical adequacy and theological warrant require independent assessment.

### 5.1.4. Attribution and evidence

The contribution is the integrated audit and specific case certificates, not novelty of entailment ordering, model independence, hitting sets or finite premise selection. Compare the inherited references to axiom pinpointing, rough sets and logical formalization; logic-based abduction [35] is a further methodological comparator. The targeted literature audit (OIT_v7_Target_Sensitivity_Literature_Audit.md) records source links and limits. No systematic priority search or independent peer review has been performed.

The affected/new source files are OIT_Anselm_Published_Inputs_Audit.lean, OIT_Target_Sensitivity_Audit_Candidate.lean, OIT_Target_Sensitivity_Integration_Candidate.lean, OIT_First_Source_Target_Audit_Candidate.lean, OIT_Contingency_Target_Audit_Candidate.lean and OIT_Filioque_Target_Audit_Candidate.lean (six files, five new). Successful CI #92 compiled all 42 standalone sources. The new declaration count excludes existing declarations and copied standalone snapshots: 24 + 45 + 14 + 18 + 22 + 32 = 155. Kernel dependency classes: 70 none, 19 propext alone, 10 propext and Quot.sound, 56 propext and Classical.choice and Quot.sound; no sorryAx or nonstandard axioms in these reports. These are proof-term dependencies, not minimal axiom independence. See OIT_Target_Sensitivity_Axiom_Audit.md for the breakdown and links. The six files are verified standalone, not a single jointly imported library.

## 6. Conclusion

OIT is offered as a verified conditional methodology note and research artifact, not a completed claim of methodological priority. In the explicitly declared Anselm fragment, the strongest result is equality of all common object-language consequences combined with exact differences in source-level premise dependencies and auxiliary completion requirements. The 2022 extension confirms important limits of the older critique rather than demonstrating that the revised argument is invalid. Mathematical verification does not supply epistemic warrant, philosophical adequacy, or a publication recommendation.

The target-sensitive extension demonstrates that relative equivalence is not invariant under weakening targets or dropping alignment premises. The formal code is frozen at the separate v6 and v7 pins below. Further work should be independent reproduction, historically informed examination of the translations, and evaluation against a competent existing comparative workflow, rather than indiscriminate theorem expansion.

## Appendix A. Frozen evidence and review instructions

- v7 formal pin: https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/af86693e0911a68d9826a43909310a6f531d9948 ; [CI #92](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49319290277), 42 standalone sources, full Filioque dependency output, complete bundle at that pin predates final editorial documents. See the separate v7 review handoff for the publication build.
- The following evidence records refer to v6 and are retained for reproducibility.

- Code: https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/79cbc256ffb8770614b938a62c6b0be035474815
- Lean 4.37.0-rc2; Mathlib revision 0c200c9b54fe785fbaeea52be8f47c60245788bc. [Final Lean CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47856386306): 37 standalone source compilations, no reported sorryAx; replay and incidence checks passed. [Source/log bundle](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47856386306/artifacts/16076767858), artifact digest sha256:e9ab3c6c8830035f767fdc9362d276dc2b1943f803c70f6d96c02461850ea232. Bundle predates this manuscript.
- [Original-target external run](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47843664473), artifact 16071505637; [common-target external run](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47853369321), artifact 16073897583, external source commit 3d4c10864da3776add51091b1214f5c9fc98563e. These are distinct commits; the later Lean pin includes the external script and workflow changes. No independent human rebuild is claimed.
- Exact source B input SHA-256: 73d334c3f95b4f2a7eafdf2559652a375ff12200a05324a9eb59c3e0d0b2bd6d. C: 3e28ef2d66ab1706746a1735f78e7ae08c761c32fbda3969d08080a396a53570.
- Principal files: OIT_Anselm_Published_Inputs_Audit.lean, OIT_Anselm_Description_Scope_Audit.lean, OIT_Anselm_Source_Lattice.py, OIT_Mace4_Kernel_Replay.lean, OIT_Validate_Mace4_Models.py, OIT_Observation_Selection_Candidate.lean, OIT_Fifth_Cycle_Originality_Decision.md.
- Ask reviewers to examine the actual source input, target alignment, b_c_all_object_consequences, the exact P2-deletion results, raw model tables and incidence certificates. Distinguish prior art from new case-specific calculations, and explicitly list inaccessible files. Do not infer novelty or historical fidelity from successful CI.

### References

1. Aquinas, Thomas. De ente et essentia, ch. IV. Leonine critical text, Opera omnia, vol. XLIII (1976). [Aligned text and translation](https://veteranovis.org/works/de-ente-et-essentia?lang=en&sec=9984). See also [English translation](https://laydominicans.ca/aquinas/DeEnte%26Essentia.htm).
2. Hegel, G. W. F. Wissenschaft der Logik, Doctrine of Essence (1813), section on Ground. For historical orientation see [Stanford Encyclopedia of Philosophy: Georg Wilhelm Friedrich Hegel](https://plato.stanford.edu/entries/hegel/). See the supplementary examples; this is not the central case in v5.
3. Simpson, S. G. (2009). Subsystems of Second Order Arithmetic, 2nd ed. Cambridge University Press. https://doi.org/10.1017/CBO9780511581007
4. Peñaloza, R. (2020). Axiom Pinpointing. arXiv:2003.08298. https://arxiv.org/abs/2003.08298
5. Rescher, N., and Manor, R. (1970). On Inferences from Inconsistent Premises. Theory and Decision 1, 179–217. https://doi.org/10.1007/BF00154005
6. Beth, E. W. (1953). On Padoa's Method in the Theory of Definition. Indagationes Mathematicae 15, 330–339.
7. Demopoulos, W., and Friedman, M. (1985). Critical Notice: Bertrand Russell's The Analysis of Matter: Its Historical Context and Contemporary Interest. Philosophy of Science 52, 621–639. https://doi.org/10.1086/289281
8. Fitelson, B., and Zalta, E. N. (2007). Steps Toward a Computational Metaphysics. Journal of Philosophical Logic 36, 227–247. https://doi.org/10.1007/s10992-006-9038-7
9. Oppenheimer, P. E., and Zalta, E. N. (2011). A Computationally-Discovered Simplification of the Ontological Argument. Australasian Journal of Philosophy 89(2), 333–349. https://doi.org/10.1080/00048401003674482
10. Benzmüller, C., and Woltzenlogel Paleo, B. (2014). Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers. ECAI 2014. [Publication record](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Automating-Goedel/index.html).
11. Fuenmayor, D., and Benzmüller, C. (2019). Computational Hermeneutics: An Integrated Approach for the Logical Analysis of Natural-Language Arguments. In Dynamics, Uncertainty and Reasoning, 187–207. https://doi.org/10.1007/978-981-13-7791-4_9
12. Fuenmayor, D., and Benzmüller, C. (2019). A Computational-Hermeneutic Approach for Conceptual Explicitation. In Model-Based Reasoning in Science and Technology, 441–469. https://doi.org/10.1007/978-3-030-32722-4_25

13. Pawlak, Z. (1982). Rough sets. International Journal of Computer & Information Sciences 11, 341–356. https://doi.org/10.1007/BF01001956
14. Skowron, A., and Rauszer, C. (1992). The Discernibility Matrices and Functions in Information Systems. In Intelligent Decision Support, 331–362. https://doi.org/10.1007/978-94-015-7975-9_21
15. Yao, Y. (2010). Three-way decisions with probabilistic rough sets. Information Sciences 180(3), 341–353. https://www.sciencedirect.com/science/article/abs/pii/S0020025509004253
16. Aquinas, Thomas. Summa theologiae I, q. 11, a. 3, respondeo, second argument. English Dominican translation. https://www.newadvent.org/summa/1011.htm
17. Hegel, G. W. F. The Logic of Hegel, §156 and Addition. Trans. William Wallace. https://www.gutenberg.org/files/55108/55108-h/55108-h.htm
18. Fuenmayor, D., and Benzmüller, C. (2017). Computer-assisted Reconstruction and Assessment of E. J. Lowe's Modal Ontological Argument. Archive of Formal Proofs. https://isa-afp.org/entries/Lowe_Ontological_Argument.html ; see also the authors' computational-hermeneutics case study at https://orbilu.uni.lu/handle/10993/37444

Bibliographic records for the new rough-set references and the two added primary passages were checked; older references are inherited from v1.0 and have not all been revalidated in this revision.

19. Brun, G. (2014). Reconstructing Arguments: Formalization and Reflective Equilibrium. History of Philosophy & Logical Analysis 17(1), 94–129. https://doi.org/10.30965/26664275-01701006
20. Brun, G. (2023). Logical Forms: Validity and Variety of Formalizations. Logic and Logical Philosophy 32(3), 341–361. https://doi.org/10.12775/LLP.2023.016
21. Riza, L. S., Janusz, A., Bergmeir, C., Cornelis, C., Herrera, F., Ślęzak, D., and Benítez, J. M. (2014). Implementing algorithms of rough set theory and fuzzy rough set theory in the R package “RoughSets”. Information Sciences 287, 68–89. https://doi.org/10.1016/j.ins.2014.07.029
22. Janusz, A., and Riza, L. S. (2024). RoughSets: Data Analysis Using Rough Set and Fuzzy Rough Set Theories. R package version 1.3-8. CRAN. https://doi.org/10.32614/CRAN.package.RoughSets ; https://cran.r-project.org/web/packages/RoughSets/ ; manual https://cran.r-project.org/web/packages/RoughSets/refman/RoughSets.html
23. Brun, G. (2012). Adequate Formalization and De Morgan’s Argument. Grazer Philosophische Studien 85, 325–335. https://doi.org/10.1163/9789401208338_017

The targeted bibliographic audit linked above records checked metadata and interpretive limitations; inherited references have not been comprehensively revalidated.


24. Oppenheimer, P. E., and Zalta, E. N. (2017, corrected web edition, 28 May). A Computational Implementation of the Ontological Argument (Corrected). https://mally.stanford.edu/cm/ontological-argument/ ; archived earlier implementation https://mally.stanford.edu/cm/ontological-argument/old/
25. Garbacz, P. (2012). PROVER9's Simplification Explained Away. Australasian Journal of Philosophy 90(3), 585–592. https://doi.org/10.1080/00048402.2011.636177 . Publisher metadata verified (online 2011, issue 2012).

26. Oppenheimer, P. E., and Zalta, E. N. (1991). On the Logic of the Ontological Argument. Philosophical Perspectives 5, 509–529. https://doi.org/10.2307/2214107 ; https://mally.stanford.edu/abstracts/ontological.html
27. Rushby, J. (2013). The Ontological Argument in PVS. Invited paper, CAV Workshop Fun With Formal Methods, St. Petersburg, 13 July 2013. https://www.csl.sri.com/users/rushby/abstracts/fwfm13
28. Rushby, J. (2020). A Mechanically Assisted Examination of Vacuity and Question Begging in Anselm’s Ontological Argument. In Beyond Faith and Rationality: Essays on Logic, Religion and Philosophy, Sophia Studies 34, pp. 229–253. Springer. https://doi.org/10.1007/978-3-030-43535-6_13 ; updated version https://arxiv.org/abs/2205.14071 . Close precedent, not executed or fully audited here.
29. Oppenheimer, P. E., and Zalta, E. N. (2022). On Anselm’s Ontological Argument in Proslogion II. History of Philosophy and Logical Analysis 25, 327–351. https://doi.org/10.30965/26664275-bja10054


30. Barrett, T. W., and Halvorson, H. (2016). Morita Equivalence. Review of Symbolic Logic 9(3), 556–582. https://www.cambridge.org/core/journals/review-of-symbolic-logic/article/abs/morita-equivalence/8DAAEFCE09A73F68E72A8E622D79D6A2
31. Barrett, T. W., and Halvorson, H. (2022). Mutual Translatability, Equivalence, and the Structure of Theories. Synthese 200. https://doi.org/10.1007/s11229-022-03733-8

The v5 reference list is retained for continuity; inherited bibliographic entries have not all been independently revalidated. The central 2022 article metadata and the two theoretical-equivalence comparators were checked against accessible publication records.

32. Aquinas, Thomas. Summa theologiae I, q. 2, a. 3, first and third ways. https://www.newadvent.org/summa/1002.htm
33. Cohoe, C. (2013). There Must Be a First: Why Thomas Aquinas Rejects Infinite, Essentially Ordered, Causal Series. British Journal for the History of Philosophy 21(5), 838–856. https://doi.org/10.1080/09608788.2013.816934
34. Catechism of the Catholic Church, §§245–248, 253–255. https://www.vatican.va/content/catechism/en/part_one/section_two/chapter_one/article_1/paragraph_2_the_father.html
35. Eiter, T., and Gottlob, G. (1995). The Complexity of Logic-Based Abduction. Journal of the ACM 42(1), 3–42. https://ora.ox.ac.uk/objects/uuid%3A2e84b813-adcc-409f-893a-ee0dc0384778

### Disclosure

Substantial generative AI assistance was used in code, drafting, review exchanges and experiment orchestration. Project CI verifies the stated formal declarations relative to their definitions and accepted Lean axioms, not the originality of the research. This is not independent peer review. The project owner must confirm authorship, claims, citations, disclosures and reuse licensing before submission.
