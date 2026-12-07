# The Ontological Indeterminacy Test (OIT)
## A Conditional Audit Protocol for Competing Philosophical Reconstructions

**Version 5.0 — integrated review candidate, 7 December 2026.** Working paper, not peer reviewed. Internal verification completed; independent reproduction and philosophical review remain open.

### Abstract
We propose OIT as a conditional audit protocol rather than a new logic. It distinguishes admissible theories and their live model classes from evidence-equivalence partitions, local from global consequence, and semantic from epistemic justification. Machine-checked results relate its cell semantics exactly to rough-set approximations and its minimal support and observation certificates to established combinatorial techniques. The central application compares the published computational representations of Anselm's ontological argument by Oppenheimer and Zalta, including their 2017 correction, with a relational object-domain reduction. We reproduce the published B and C proof inputs using PROVER9 and test all eight premise subsets of the reduced C task using PROVER9 and MACE4. All 25 checks succeeded, with seven proof outputs and eighteen model outputs. The reduced weak and strong description-scope formulations differ exactly in the absence of a denoting description. This supports a precise dependency report, not a claim that the original authors overlooked the distinction or that OIT outperforms existing methods. A shared relational FOL export for the reduced task has machine-checked semantic certificates; all nine emitted formulas match the external input manifest in CI, and both workflows succeed on the same commit. Historical adequacy, full sorted-source translation, and independent human reproduction remain open.

## 1. Problem and scope
A valid derivation may obscure a controversial commitment introduced by formalization. Conversely, a countermodel of a weakened premise set does not refute the complete argument. OIT records the exact formal inputs, live model classes, targets, alternatives and scope of each conclusion. Its object language in the principal case is relational first-order logic with identity; quantification over model classes and predicates in Lean is metatheoretical, not an extension of that object language.

For a live theory T and sentence q, positive and negative entailment exclude opposite witnesses; openness requires both a model of T with q and one with not q. A dead theory is reported separately rather than treated as substantive support for every sentence. These are standard semantic notions. The proposed contribution is a common reporting discipline, not an invention of semantic independence.

## 2. Core semantic framework
Let C be criteria, W interpretations, I observations, a(c) admission, g(c,w) membership in the criterion's model class, e(i,c) the observation value, and v(i) the active observations. Every admitted criterion has a model. Define c ~ d iff their active observation values agree. Let Cell(c) contain exactly those w for which some admitted d with c ~ d satisfies g(d,w).

For admitted c, the three exclusive live local verdicts are: q throughout Cell(c), not q throughout Cell(c), or both polarities represented. Possible(q) means some admitted cell entails q. Robust(q) means admission is nonempty and every admitted cell entails q. Both possible polarities can coexist in distinct cells; neither global polarity follows from this. With fixed admission and model classes, robust consequence is invariant under partition refinement: it is consequence on the union of admitted model classes.

The Lean modules CentralMetaTheorem, UnifiedFramework and NonVacuityAudit establish the selection characterization, local trichotomy, decomposition of open cells, envelope invariance and guarded profiles. An open cell can arise from opposing witnesses within one criterion or from disagreement between criteria. Empty admission and dead criteria require explicit handling. These are conditional classification theorems, not a decision procedure for arbitrary FOL.

### 2.1. Sensitivity and certificates
Premise restriction removes models; observation refinement splits equivalence cells without changing constituent model classes; admission restriction changes the declared alternatives. These operations have distinct epistemic interpretations. A sufficient finite bridge package is required to leave a nonempty restricted class and entail the target. For inclusion-minimal support, each proper subset has a negative witness, by liveness and monotonicity. Minimum-cardinality support is a separate notion.

For an admitted center, a bad criterion has a negative target witness. Positive licensing after observation selection holds iff the selected observations distinguish the center from every bad criterion. The finite observation problem is therefore an ordinary hitting-set problem. The private-witness characterization and exhaustive optimizer are checked. The transfer from a supplied incidence table to semantic optimality requires an exact coverage hypothesis; it cannot automatically solve arbitrary FOL satisfiability.

### 2.2. Representation, restriction and fidelity
On the admitted pair universe U = {(c,w): a(c) and g(c,w)}, identify pairs iff their criteria agree on active observations. For X = {(c,w) in U: q(w)}, positive local licensing is lower-approximation membership, negative licensing is lower membership for the complement, and openness is boundary membership. Possible licensing is nonempty lower approximation; robust licensing is nonempty U and full lower approximation. A converse encoding realizes arbitrary equivalence spaces. OIT.RoughSetRepresentation verifies these facts; local classification is not new approximation mathematics.

ModelClassRestriction distinguishes transfer of counterexamples from the additional polarity coverage needed for exact verdict transfer. CrossSpaceFidelity characterizes target-relative correspondence: a covering relation preserving the target is sufficient, and matching witness polarities suffice for such a relation for a single target. This is much weaker than faithful translation of an entire argument. Warrant and adequacy require separate evidence. The reconstruction and warrant companion modules address these boundaries without claiming general epistemological impossibility.

## 3. Principal case: Anselm, description scope and premise dependence
### 3.1. Source controversy and reconstruction decision
Oppenheimer and Zalta's 2017 corrected computational edition [24] explicitly distinguishes A (their 1991 first-order formulation with definite descriptions [26]), B (their earlier PROVER9 implementation), C (a revised implementation), and D (the single-premise simplification). Their correction discusses the loss of fidelity in B, the early introduction of a naming constant, and the treatment of definite descriptions and identity. Garbacz [25] is a substantive critic. Rushby [27] already studies this problem using mechanized reasoning and explicitly discusses naming and definedness; a later study [28] develops criteria for question-begging. Oppenheimer and Zalta's 2022 paper [29] responds to criticisms and develops a refined representation. Our experiment is limited to the 2017 source edition and is not a comparative audit of the 2022 reconstruction. The authors themselves explain the different proof dependencies. We use their published B/C inputs as reproduction evidence and a separate reduced relational task to examine the dependency. We do not equate B with D or claim a fully certified translation of either entire sorted encoding.

The reduction has predicates conceivable C(x), greater G(x,y) and real existence E(x). The object domain is nonempty. Define:
- M(x) = C(x) and not exists y (G(y,x) and C(y)).
- U(x) = M(x) and forall y (M(y) implies y=x).
- D = exists x U(x) (denotation of the description).
- Q = exists x (U(x) and E(x)).
- H(x) = exists y (G(y,x) and C(y)).

The reduced C commitments are connectedness K = forall x,y (G(x,y) or G(y,x) or x=y); P1 = exists x M(x); and W = not Q implies forall x (U(x) implies H(x)). The strong scope reading S is not Q implies exists x (U(x) and H(x)). The local named guard O is forall x (U(x) and not E(x) implies H(x)). These correspond to the indicated fixed-description readings, not every formula in the authors' full sorted language. Existence as a predicate is distinguished from object-domain membership.

### 3.2. Exact dependency
Because U(x) entails not H(x), the checked Lean module OIT_Anselm_Description_Scope_Audit establishes:

    K and P1 entail D.
    W iff (D implies Q).
    O iff W.
    S iff Q.
    (W and not S) iff not D.

For the gap identity, if W holds and S fails, Q fails; W then excludes every denoting witness. Conversely, without denotation, Q and S fail, while W is vacuous. Under D the two scope formulations agree. This is a semantic relation, not an epistemic circularity diagnosis. The scope interpretation itself needs philosophical defense, and the authors already identify the change in dependencies.

The distinction matters for reconstructing a proof: adding a naming/denotation condition restricts models, rather than merely refining observations. A successful proof after introducing that condition cannot establish that the condition was independently warranted.

### 3.3. Executed common-task comparison
We ran the original published B/C input bytes through PROVER9. Separately, we evaluated the shared reduced task with the definitions of M and U fixed, testing each subset of K, P1, W. Positive witnesses were found with MACE4 for every subset, negative witnesses for every proper subset, and PROVER9 proved Q from the full subset.

| K | P1 | W | Live verdict |
|---|---|---|---|
| no | no | no | open |
| yes | no | no | open |
| no | yes | no | open |
| yes | yes | no | open |
| no | no | yes | open |
| yes | no | yes | open |
| no | yes | yes | open |
| yes | yes | yes | positive |

The unique inclusion-minimal and minimum-cardinality support in the declared three-element library is the full set. S alone is live and sufficient; O alone admits a negative model, whereas O plus D entails Q. The gap identity and equivalence under denotation were separately proved by PROVER9. A gap model was obtained with MACE4. No failure of finite search was counted as entailment.

[Executed run](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47835084109) and [report](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/23d9e8c86aaa1f0c457ab93943efda04b2c4d2e8/OIT_Anselm_External_Report_2026-12-07.json) contain 25 successful checks, seven proof outputs and eighteen model outputs. [Artifact](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47835084109/artifacts/16067630462) contains inputs, outputs and checksums. [Comparative analysis](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/14cf413e0346c1167e41f6a860d94f42f387c66f/OIT_Fourth_Cycle_IV_Anselm_Comparative_Analysis.md) records the full interpretation. The second [external run](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47836235923) succeeded with the shared formula manifest. LADR 2009-11A required GCC compatibility flags; two failed setup/format attempts preceded the successful execution.

### 3.4. Comparison of methods and residual limitations
| Task | Published proof/model workflow | OIT audit |
|---|---|---|
| Establish validity and liveness | Proof and model search | Integrates proof and live witnesses in one report |
| Examine premise dependency | Can inspect proofs and enumerate subsets; authors already discuss dependencies | Explicit full subset table with deletion witnesses |
| Compare description scopes | Can prove equivalences and find gap models | Records exact boundary and model restriction separately |
| Determine premise warrant | Not automatic | Not automatic |
| Establish historical fidelity | Requires interpretation | Requires interpretation |

The external engines reproduce all individually tested logical classifications on the reduced task; OIT is not expressively superior. The full sorted source reproduction and the reduction are distinct tasks. The semantic interface in OIT.AnselmFOLExport uses an explicit formula AST and a canonical definitional expansion, and emits nine formulas for comparison with the external manifest. The Lean CI at commit d1b584d08506c8bc30eefc11d11830e8b5257ce9 passed all 35 standalone compilations and all nine exported formulas matched the manifest exactly; the external comparison on the same commit passed all 25 tests. The semantic interface establishes canonical expansion for the auxiliary predicates and the reduced scope result. PROVER9 parsing, generated query assembly, full sorted translation and model-table import are outside that kernel certificate; no formal certificate for the external R row export or general observation-incidence exactness is claimed.

## 4. Prior art and secondary regressions
Pawlak [13], Skowron and Rauszer [14], and Peñaloza [4] provide the established rough-set, discernibility and minimal-support settings. Computational metaphysics [8–10], computational hermeneutics [11–12,18], and Brun's adequacy work [19,20,23] are direct methodological precedents. Rescher–Manor [5] addresses consequence across alternatives, though OIT's criteria need not be maximal consistent subsets. The project does not claim novelty from theorem count, implementation language or re-expression of these standard mechanisms.

The previous Aquinas and Hegel examples, synthetic symmetry controls and RoughSets results are preserved in [Supplementary examples and regressions](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/main/OIT_v5_Supplementary_Examples_and_Regressions.md). The executed CRAN comparison yielded 10/10 configurations, 32/32 criterion verdicts and 62/62 row classifications; this corroborates the known representation on small finite tables, not historical adequacy or practical superiority. It is secondary regression evidence rather than the principal philosophical case.

## 5. Reporting and reproducibility
An audit should publish the primary source and alternatives, formal signature, admitted premise sets and liveness, target and opposite witnesses, evidence partition when appropriate, sensitivity operations, minimal support and explicit translation boundaries. It should not introduce criterion identity as epistemic evidence. In the principal case the central comparison is premise/description-scope restriction, so we do not artificially introduce a synthetic observation partition.

[Lean CI #61](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47833444177) succeeded for the semantic description-scope module. The repository now checks the exact Mathlib revision 0c200c9b54fe785fbaeea52be8f47c60245788bc against Lean 4.37.0-rc2 and generates a checksummed complete review bundle. [Bundle CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47832465068) succeeded before the later additions. The expanded [Lean CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307477) and [external CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307249) both succeeded at commit d1b584d08506c8bc30eefc11d11830e8b5257ce9. The former records 35 successful standalone compilations without reported sorryAx, 11 new export-interface axiom checks (only standard Lean axioms or none), and nine exact export matches. The latter records 25 checks (7 proofs, 18 models); see the [shared-export report](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/d0a65c619a767fad3d22067dc09a90c6d5762680/OIT_Anselm_Shared_Export_Report_2026-12-07.json). The earlier [checksummed bundle](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307477/artifacts/16066314513) contains the verified sources and logs, not this later manuscript revision; the [external run artifact](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47837307249/artifacts/16067114454) contains inputs and outputs. Independent proof replay outside project CI is not claimed. Refer to the actual pinned source and CI logs, not the number of repeated check directives as a count of discoveries.

## 6. Conclusion and remaining work
The proposed contribution is an explicit, conditional dependency audit integrating established tools. The Anselm comparison supplies a documented philosophical dispute and actual competing proof/model software, beyond the previous rough-set-only comparator. Its results remain largely explicative of already recognized source distinctions. In particular, Rushby's earlier mechanized analyses [27–28] and Oppenheimer and Zalta's later response [29] limit any novelty inference from this case; a direct comparison of those full workflows remains future work. It does not establish that OIT's organization is novel or practically preferable to an enriched conventional workflow, that the reduced signature is fully faithful to the original sorted language, or that any theological conclusion is true or false. Independent human reproduction, historical scrutiny, a more systematic literature review, and assessment of utility remain necessary.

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

### Disclosure
Substantial generative AI assistance was used in code generation, drafting and review exchanges. These are not independent peer review. The project owner must confirm authorship, claims, citations, disclosures and reuse licensing before submission.
