# OIT v5 — supplementary examples and regression record

Extracted from the v4 manuscript at commit 7816af95f6ee51c3ef53ba307ee1fc468c39d568. The original numbering and references are preserved for auditability. These are secondary illustrations and regression tests, not the central historical case in v5. The full v4 manuscript remains available. The phase-V export certification and the Anselm case are reported separately in v5.

## 5. Case study A: a Thomistic individuation reconstruction

Aquinas, De ente et essentia, ch. IV, argues against multiplication of subsistent being by invoking a general account of multiplication through added difference, reception, or the distinction between an absolute and a received instance [1]. We analyze two explicit first-order proxies rather than claim a complete translation of the Thomistic doctrine.

Let Ac(x) denote an act, D(d,x) an added difference and R(x,r) reception. Let A(x) mean exists d D(d,x), T(x) mean exists r R(x,r), and PE(x) abbreviate Ac(x) and not A(x) and not T(x). Define U as at most one PE; existence is separately required.

The weak modes condition M(x,y) is the disjunction of added difference in either act, reception in distinct receivers, or reception in exactly one act. The stronger separation condition S(x,y) requires that the acts differ in their D or R profiles. Let G(S) be the condition that distinct acts satisfy S, and C(S) its restriction to pairs of nonpure acts. Analogous definitions apply to M.

**Proposition 7 (separation).**

    G(S) iff C(S) and U.
    G(M) iff C(M) and U.

The proof separates pure/pure, pure/nonpure, and nonpure/nonpure pairs. Pure acts cannot differ by the indicated profiles, mixed pairs automatically have a separating feature, and nonpure pairs are covered by C. Therefore on the restricted basis the extension of the general principle to pure acts is equivalent to uniqueness. This is a logical decomposition of the proposed principle, not an accusation of circular warrant.

For the unified sensitivity example take all Profile structures on a fixed four-element domain. The base is C(S) and existence of a pure act. Reception is empty in both concrete witnesses:

| Model | Added-difference profile | Pure acts | U |
|---|---|---|---|
| positiveFour | D(d,x) iff d=x and x is not 0 | 0 | true |
| four | D(d,x) iff d=x and x is neither 0 nor 1 | 0, 1 | false |

All four objects are acts. In both structures the nonpure restriction holds, nonvacuously, and a pure act exists. The two witnesses establish bilateral openness of the base. The general S principle yields U, and its singleton bridge package is live and inclusion-minimal relative to the one-element library. The polymorphic separation theorem is not restricted to the four-element domain.

The earlier GeneralIndividuation and JointSatisfiability audits also analyze explanatory bridges and a strong PSR proxy. For example, existence of difference facts and of their grounds does not by itself ensure profile separation. These results motivate a future larger bridge-library comparison, not an exhaustive account of Thomistic individuation.

**Interpretive limitation:** PE is a deliberately limited proxy. Aquinas's common-nature and participation commitments might support a stronger principle independently. The restricted base is not the full historical argument. A specialist must assess the reconstruction and any alleged explanatory gap; the Lean proof establishes only the stated relative consequence.

## 6. Case study B: a Hegel-inspired grounding stress test

Hegel's Doctrine of Essence treats ground and the grounded within a dialectical account [2]. A relational first-order encoding of this discourse is not automatically faithful. The present example is therefore a controlled interpretive stress test, not a historical reconstruction on the same footing as Section 5.

Let S(x,y) represent a proposed developmental step and G(x,y) a separate grounding relation. Assume a distinct pair connected by S. Consider two candidate translations linking these relations:

    F: for all x,y, S(x,y) implies G(x,y).
    B: for all x,y, S(x,y) implies G(y,x).
    R: exists distinct x,y with G(x,y) and G(y,x).

Both F and B together entail R. Neither alone entails R on the unrestricted ground-relation baseline. This is witnessed on a two-element domain with S containing the single edge 0→1, using G=S and G=S reversed. With G the two-edge cycle both bridges hold, so their joint support is satisfiable.

On a second baseline require G to be asymmetric. Then not R is entailed even before either bridge is added, and the joint package F and B is inconsistent. Under OIT's live-support rule, this package is not reported as a successful derivation of R.

| Grounding baseline | No bridge | F only | B only | F and B |
|---|---|---|---|---|
| Unrestricted G | open | open* | open* | positive, live |
| Asymmetric G | negative | negative* | negative* | inconsistent |

*For the unrestricted singleton packages, the checked code explicitly supplies negative witnesses; the cycle is also a positive witness by restriction. For the asymmetric singleton packages, the corresponding one-edge model satisfies each package, and asymmetry excludes R. The table's singleton classifications are direct corollaries of the checked constructions, not separately named Lean declarations.

The contrast with Section 5 is methodological: one library contains a sufficient individuation principle whose application supplies uniqueness; the other contains jointly sufficient but individually insufficient relational commitments whose joint addition can become inconsistent when the baseline changes.

The example does not identify Hegelian dialectical opposition with ordinary predicate negation, does not assert that Hegel endorses F, B or asymmetric G, and does not show that Hegel's philosophy is contradictory. The separate text-anchored §156 reconstruction in Section 6.2 addresses a specific historical passage, but expert validation remains necessary.

### 6.1. A second Thomistic passage: perfection and uniqueness

Source: Summa theologiae I, q. 11, a. 3, respondeo, second argument [16]. Aquinas argues from the unrestricted perfection of God and considers a difference between purported gods as either a perfection or a privation. We isolate this argument, not the independent arguments from simplicity or world order.

Use a two-element world with G(x) marking divine candidates and P(p,x) recording possession of a declared perfection token p. The reduced base Full requires at least one candidate and possession of every token by every candidate. The target Unique is at most one candidate. The separation premise requires any two distinct candidates to differ in possession of some token.

**Proposition 8.** Under Full, Separation iff Unique. If two distinct candidates existed, separation would produce a token on which they differ, contradicting universal possession. Conversely uniqueness entails the separation conditional vacuously.

The verified models one and two have, respectively, one and two candidates and universal possession. They satisfy Full and disagree on Unique. The separation singleton is live and sufficient, whereas the empty bridge package is not. The finite token domain is a deliberately limited proxy, not an exhaustive account of divine perfection. Separation reconstructs part of the argument actually expressed in the source; its equivalence to the target on the reduced base is not a proof of epistemic circularity. The countermodel does not satisfy the full separation premise and therefore does not refute the full historical argument.

### 6.1.1. Relational first-order reconstruction and infinite-domain witnesses (third cycle I–III)

Use unary predicates G(x) (divine candidate) and K(p) (perfection token), and a binary relation H(p,x) (possession). All quantifiers range over the object domain. The following formulas are expressed in the checked relational FOL syntax, with equality and classical connectives:

    E := exists x G(x)
    K+ := exists p K(p)
    F := forall x,p ((G(x) and K(p)) implies H(p,x))
    S := forall x,y ((G(x) and G(y) and x != y) implies
           exists p (K(p) and not (H(p,x) iff H(p,y))))
    U := forall x,y ((G(x) and G(y)) implies x=y)
    P := exists x,y (G(x) and G(y) and x != y)

The weak theory contains E, F and K+. The full reconstructed theory adds S, and the alternative theory adds P to the weak theory. In every model of F, S is equivalent to U; P is equivalent to not U without F. The full theory entails U on every declared ambient type, not just the finite witness domain. The alternative theory entails not U by the explicit plural commitment P; this is a control for symmetry, not an independent derivation from the weak theory. Existence of at least one candidate is stipulated; thus U together with E gives exactly one candidate. These statements do not independently warrant S or P.

Both the finite four-element carrier and the natural-number carrier admit explicit models of the weak theory with one or two candidates, nonempty perfection tokens and universal possession. For the natural-number models the subtype domain contains an injective copy of Nat (indeed every natural number). Therefore openness of the weak theory is not an artifact of a particular four-element bound. The finite and infinite models differ in cardinality but do not represent every possible theological interpretation. The model roles are stipulated, and perfection-token reification remains an interpretive choice.

The OIT application uses three admissible criteria: weak, full and alternative. With observations inactive, every cell is open. With identifying observations active, the full cell licenses U, the alternative cell licenses not U, and the weak cell remains open; neither polarity is robust. The observations record criterion identity, not independent evidence for the criterion. The rival premise P is deliberately equivalent to the negated target and is a symmetry control rather than a substantive defense of polytheism. The earlier two-element proxy remains a distinct finite regression case.

Checked declarations include AquinasPerfectionFOL.relative_equivalence, complete_entails_unique; AquinasFOLAudit.reduced_both_polarities, fine_positive, never_robust; and AquinasFOLExpanded.plural_exact_negation, nat_both_polarities, natOne_domain_infinite_witness, natTwo_domain_infinite_witness, fine_both_possible, coarse_neither_possible, neither_robust. See [Lean CI #59](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47827523877). Semantic equivalence under background premises does not establish petitio principii without a separate account of justification. No countermodel to the full reconstructed theory has been claimed.

### 6.2. Hegel: reciprocity and conceptual mediation

Source: Encyclopedia Logic §156, especially the Addition, in Wallace's translation [17]. Hegel contrasts one-directional causation with reciprocal causation between a people's character and customs and its constitution and laws, then regards reciprocity as insufficient for comprehensive explanation. The proposed conceptual mediation must not be confused with a further causal edge.

The formal proxy designates aspects 0 and 1 and a candidate conceptual ground 2 in a three-element domain. It uses distinct cause and ground relations and a concept predicate. The base stipulates both causal directions between the aspects and marks 2 as a concept. The target Mediated requires a concept distinct from both aspects grounding each of them. On this fixed domain it is equivalent to the two grounding links from 2.

| Ground links from 2 | Base | Mediated |
|---|---|---|
| Both | satisfied | true |
| To 0 only | satisfied | false |
| To 1 only | satisfied | false |

The checked reciprocal_open theorem supplies opposing witnesses. Joint support of both links is live; either singleton fails by a concrete countermodel. The model holding both links also witnesses feasibility of each singleton. These are explicit diagnostic reconstructions of the difference between reciprocity and mediation, not a claim that Hegel identifies his concept with a literal third object or that his account is invalid. Indeed the source already distinguishes reciprocity from fuller comprehension. The two-link condition is a stipulated formal explicitation of the target. The baseline-to-target implication is not asserted by Hegel in the form of the chosen first-order signature; a stronger reconstruction of his notion of the concept may require a different language and different models.

For independent philosophical evaluation the reviewer should assess the translation from concept to a grounding relation, the appropriateness of the finite proxy, and whether alternatives that avoid reifying the concept better respect the text. The case is a sourced illustration, not a complete historical interpretation.

### 6.3. Controlled comparison with a consequence-only report

The checked ComputationalHermeneuticsComparison module compares two baselines with the same admitted reconstructions and individual model classes, but distinct evidence partitions. Direct consequence for every criterion and global robust consequence are identical. The coarse partition has bilateral failure of possible licensing, while the refined partition admits a positive license for the target. Any report factoring solely through those unchanged inputs cannot distinguish this change. A report enriched with the evidence equivalence can reproduce OIT possible licensing exactly (enriched_report_exact).

This is an information-loss result for a restricted report, not an impossibility theorem for computational hermeneutics. Existing computational hermeneutics [11–12,18] already uses iterative interpretation and comparative automated reasoning. The external rough-set comparison below tests a published implementation on identical finite inputs, but a common historical task comparison with a computational-hermeneutics implementation remains absent.

### 6.4. Executable bounded reference comparison (revisions V–VI)

The dependency-free JavaScript benchmark OIT_Reference_Benchmark.js enumerates all states in two specified small proxies, not all historical interpretations. In the Aquinas case the nonempty candidate masks 1, 2, 3 represent candidate subsets of a two-element domain; universal possession is fixed and uniqueness fails at mask 3. In the Hegel case masks 0–3 encode two optional grounding links; mediation holds at mask 3. The underlying criteria are fixed; active observations distinguish membership of proposed bridge commitments.

Three evaluators are compared: direct consequence within each criterion; OIT union-of-models cell evaluation; and a separately written reference evaluator explicitly partitioning admitted criterion/model pairs and computing lower/upper approximations. The latter is not a third-party package. The direct evaluator and the OIT evaluator share the same target and criterion inputs; the reference evaluator does not call either evaluator.

| Proxy | Active observations | Direct possible positive | OIT possible positive | Rough-set possible positive |
|---|---|---|---|---|
| Aquinas | none | yes | no | no |
| Aquinas | separation | yes | yes | yes |
| Hegel | none | yes | no | no |
| Hegel | left only | yes | no | no |
| Hegel | right only | yes | no | no |
| Hegel | both | yes | yes | yes |

Across six configurations and twenty local comparisons OIT and the rough-set reference classifications match. Robust positive and negative results are invariant in these examples (both false); the fully distinguished partition matches the direct criterion-local report. The empty-admission regression rejects both robust and possible licenses. These original six configurations do not cover all verdict profiles and contain no negative-licensing control; the expanded external benchmark in Section 6.5 remedies this specific limitation with a synthetic control. The benchmark is regression evidence, not a statistical test, efficiency comparison, proof of originality or evidence of epistemic warrant. Observation masks encode bridge membership, not independently justified observations.

Reproduce from the benchmark snapshot with Node.js 22:

    node OIT_Reference_Benchmark.js

The separate GitHub Actions workflow archives the JSON report and checks the expected configuration and verdict counts. [Benchmark CI #1](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47821053041) succeeded. Independent human reproduction remains outstanding. The original six-configuration comparison was subsequently extended to a published external implementation, as described below.

### 6.5. Executed external comparator (third cycle IV–V)

The extended benchmark exports admitted criterion/model pairs as rows, active observation values as condition attributes, and target truth as the decision attribute. Criterion and world identifiers are excluded from the condition attributes. With no active observations a constant condition column implements the universal block. A separate R adapter uses the published RoughSets 1.3-8 package [21–22], calling its indiscernibility relation and lower/upper approximation functions, and compares both target polarities with the OIT row classifications. The empty-admission guard is tested by the JavaScript evaluator rather than an empty RoughSets table.

| Input | Active observation mask | Ordered local verdicts (OIT and RoughSets) | Rows |
|---|---:|---|---:|
| Aquinas (base, separation) | 0 | O O | 5 |
| Aquinas | 1 | O P | 5 |
| Hegel (base, left, right, both) | 0 | O O O O | 9 |
| Hegel | 1 | O O O O | 9 |
| Hegel | 2 | O O O O | 9 |
| Hegel | 3 | O O O P | 9 |
| Synthetic control (weak, positive, negative) | 0 | O O O | 4 |
| Synthetic control | 1 | O P O | 4 |
| Synthetic control | 2 | O O N | 4 |
| Synthetic control | 3 | O P N | 4 |

P = positive, N = negative, O = open. All 10 configurations, 32 criterion verdicts and 62 row comparisons matched (4 positive, 2 negative, 26 open criterion verdicts). The successful [external workflow](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47829186531) reports R 4.4.3, RoughSets 1.3-8 and jsonlite 2.0.0. The workflow archived inputs and outputs; the parsed JSON result and detailed comparative analysis are linked at the beginning of this manuscript.

Reproduction at the pinned comparator snapshot, with Node and the indicated R packages installed:

    node OIT_Reference_Benchmark.js --external > oit-external-input.json
    Rscript OIT_External_RoughSets.R oit-external-input.json oit-external-report.json

The earlier internal benchmark and the external benchmark differ in scope; the latter adds a synthetic negative and bilateral licensing control. These are repeated deterministic comparisons, not independent statistical samples. Identical classifications are expected from the proven representation. The experiment tests implementation agreement, not novelty, speed, accuracy on real metaphysics, independent warrant, exhaustive FOL models or historical fidelity. It does not enumerate the infinite models of Section 6.1.1. RoughSets can express the same cell-level classifications; ordinary consequence can also reproduce them by querying the union of compatible model classes. OIT's proposed distinctive value is its explicit audit record, not exclusive expressiveness. See the comparative analysis for the task/output comparison and remaining limitations.

### References

1. Aquinas, Thomas. De ente et essentia, ch. IV. Leonine critical text, Opera omnia, vol. XLIII (1976). [Aligned text and translation](https://veteranovis.org/works/de-ente-et-essentia?lang=en&sec=9984). See also [English translation](https://laydominicans.ca/aquinas/DeEnte%26Essentia.htm).
2. Hegel, G. W. F. Wissenschaft der Logik, Doctrine of Essence (1813), section on Ground. For historical orientation see [Stanford Encyclopedia of Philosophy: Georg Wilhelm Friedrich Hegel](https://plato.stanford.edu/entries/hegel/). The specific relational example in Section 6 is not a claimed textual derivation from this source.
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


