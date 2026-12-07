# The Ontological Indeterminacy Test (OIT)
## A Machine-Verified Framework for Comparative Metaphysical Argument Analysis

**Research manuscript — version 1.0, 7 December 2026**

**Status:** Working paper; not peer reviewed. Prepared with substantial AI assistance. The project owner should confirm authorship, disclosures and the historical interpretations before external submission.

**Formal artifact:** [OIT repository](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test), verified code snapshot [33f7a94](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/33f7a94a1e204ebe925b5524262d61856b7652f9).

### Abstract

The Ontological Indeterminacy Test (OIT) is a conditional semantic audit of metaphysical arguments. It distinguishes an argument's asserted premises, the model classes of admitted criteria, the evidential equivalences used to compare criteria, and the additional principles needed to license a target conclusion. The framework separates local deductive sufficiency, possible licensing under an evidence-neutral selection, robust consequence across all admitted criteria, and sensitivity to a family of explicitly declared baselines. It excludes inconsistent support packages and characterizes inclusion-minimal bridge sets by countermodels for their proper subsets. A further self-application distinguishes semantic assessment from independent epistemic warrant: a perfect warrant classifier based on a description exists exactly when genuine warrant is constant on its fibers. The formal specification and selected applications have been checked in Lean 4. A case study of Thomistic individuation locates the logical contribution of a proposed general multiplication principle; a second, Hegel-inspired relational example illustrates how alternative readings of grounding can change an audit from determinate support to inconsistency. These results are relative to declared interpretations, not refutations of metaphysics or general epistemological impossibility theorems. The proposed contribution is an integrated comparative protocol; mathematical priority and methodological superiority over existing approaches are not established.

**Keywords:** metaphysics; formal philosophy; semantic independence; axiom pinpointing; computational hermeneutics; Lean; reconstruction fidelity.

## 1. Motivation and claim boundaries

A valid argument can depend on a substantive premise that is not independently motivated. Conversely, a countermodel of a weakened reconstruction need not invalidate the author's full argument. An audit must therefore preserve the distinction between the original reconstruction and a selected evidential basis.

For a classical first-order theory Gamma and target sentence phi, the elementary semantic test is:

- positive consequence: Gamma entails phi;
- negative consequence: Gamma entails not phi;
- bilateral openness: Gamma together with phi and Gamma together with not phi both have models;
- inconsistent input: Gamma has no model.

The first two are treated as informative licenses only for satisfiable inputs. This convention prevents vacuous entailment from being reported as support. The test is not a truth predicate for metaphysical reality, a decision algorithm for arbitrary first-order logic, or an account of rational non-deductive belief.

The goal is not to rediscover classical semantic independence. It is to expose the dependencies and choices that enter a comparative audit, with machine-checkable certificates and explicitly conditional claims.

## 2. Semantic architecture

Let C be a type of criteria, W a common type of interpretations, I a type of evidence observations, and q : W → Prop a target satisfaction predicate. A baseline consists of:

- a declared admission predicate a : C → Prop;
- an evidence predicate e : I → C → Prop;
- an active-observation predicate v : I → Prop;
- a model-class assignment g : C → W → Prop;
- the liveness condition: every admitted criterion has at least one model.

The Lean structure is OIT.UnifiedFramework.Baseline. In applications W may contain first-order structures for a fixed language and target translation. The general semantic statements quantify over predicates in the Lean metatheory; this is not an assertion that such quantification is expressible in the first-order object language. Different historical reconstructions require a common semantic setting or an explicitly justified translation before this comparison is appropriate.

Define c ~ d when every active observation i satisfies e(i,c) iff e(i,d). This is an equivalence relation on criteria. A criterion cell is represented by its union of admitted model classes:

    Cell_b(c) = {w | exists d, a(d) and c ~ d and g(d,w)}.

For an admitted c, this set is nonempty and contains every model of c. Equivalent criteria have identical cells.

Define positive local licensing Pos_b(c,q) as admission of c and truth of q throughout Cell_b(c). Define Open_b(c,q) as admission of c together with a q-witness and a not-q-witness in its cell.

**Proposition 1 (local specification).** For an admitted criterion, exactly one of positive licensing, negative licensing, or bilateral openness holds.

The proof is classical case analysis over universal satisfaction. Liveness excludes simultaneous opposite licenses, and explicit opposing witnesses exclude both licenses. An unadmitted criterion is outside this local trichotomy. See local_trichotomy, local_exclusive, open_blocks_positive and open_blocks_negative.

### 2.1. Possible and robust licensing

A selection of criteria is nonempty on admitted criteria and saturated under their evidence equivalence. An acceptance policy is deductively sound on every selected criterion. In the central module, Licensed(q) is existential over such a selection and policy.

**Proposition 2 (selection characterization).** Licensed(q) holds exactly when there is an admitted criterion c whose entire evidence cell satisfies q.

Forward: pick an admitted selected criterion; saturation puts all its admitted equivalent criteria in the selection, and soundness gives q in their models. Reverse: select that cell of criteria and use the policy of accepting exactly its semantic consequences.

Thus bilateral failure of possible licensing is equivalent to every admitted cell being open. A nonempty admission condition is required when interpreting this as nonvacuous indeterminacy. The existing central_oit theorem includes this condition for a particular finite-anchor admission scheme. The unified baseline structure does not require foundationalism: finite anchoring is one optional admission instance, not a universal epistemological axiom.

Existential licensing is weaker than robust licensing. Define:

    Possible_b(q) := exists admitted c, Pos_b(c,q).
    Robust_b(q) := admission is nonempty
                   and every admitted c satisfies Pos_b(c,q).

Different cells may license opposing conclusions. This is not inconsistency within a single live cell.

**Proposition 3 (envelope characterization).** Robust licensing is equivalent to nonempty admission and truth of q on the union of all admitted model classes. Consequently, changing only the evidence partition cannot alter global robust consequence when admission and model classes are fixed. Possible and local licensing may change.

This result is important for interpreting baseline sensitivity: making an evidence partition finer is not the same operation as eliminating countermodels from a criterion. In particular the coarsest partition does not generally reduce consequence to logical validity; the union of admitted classes can retain substantive background constraints.

### 2.2. Intra-criterion versus inter-criterion openness

Define an intra-criterion gap when a single criterion admits both q and not-q models. Define an inter-criterion witness when two admitted criteria in the same cell entail opposing conclusions.

**Proposition 4 (decomposition).** An admitted cell is open iff either some admitted criterion in that cell is itself open, or there are two admitted criteria in that cell with opposing entailments.

Proof: take a positive and a negative witness in the cell. If any constituent criterion is open, the first alternative holds. Otherwise the criterion supplying the positive witness entails q, and the criterion supplying the negative witness entails not q. Conversely either alternative gives opposing witnesses, using liveness in the second case. The alternatives need not be mutually exclusive.

This distinguishes a defect within a reconstruction from disagreement between reconstructions. The terms describe deductive dependencies, not epistemic or metaphysical defects by themselves.

## 3. Sensitivity to baselines and bridge principles

The indexed baseline family f : J → Baseline is declared together with an admissible-index predicate. The framework reports local verdicts per baseline and can additionally form a nonempty robust aggregate. An empty family is not evidence for any conclusion. Family robustness is antitone under restriction to a nonempty subfamily, so the justification for admission of baselines must remain visible. Neither the family nor its restriction acquires epistemic authority by definition.

There are three distinct operations: refinement of evidence equivalence, restriction of admitted criteria, and restriction of model classes. Each can induce inclusion of cells, but their interpretation differs. For an admitted center retained under a change, inclusion of the new cell in the old preserves a positive verdict (and, by taking the negated target, a negative one). It can resolve openness. Pure partition refinement, however, leaves the global envelope unchanged.

Let A index a finite declared library of candidate bridge principles B_a(w). For a finite subset S of A define:

    Restricted_b,c(S) = {w in Cell_b(c) | every a in S satisfies B_a(w)}.

A support package is an admitted center, a nonempty restricted class and entailment of q on that class. A package is inclusion-minimal if no proper subset is a support package. This is not necessarily minimum cardinality and is not a measure of explanatory merit.

**Proposition 5 (finite minimization).** Every finite supporting package has an inclusion-minimal supporting subset. This uses a least-cardinality witness and does not require decidability of the semantic support predicate.

**Proposition 6 (minimality certificate).** A supporting S is minimal iff for every proper subset T there is a model in Restricted(T) falsifying q.

Indeed every model satisfying S satisfies each subset, so a proper subset cannot fail by inconsistency. Its failure of support therefore yields a negative witness, classically. Conversely such a witness rules out support. The analogous family theorem requires a countermodel in at least one active baseline for every proper subset, provided S supports q in every active baseline.

These are specification theorems, not an implemented general automated search for all minimal subsets. An effective extraction algorithm requires effective entailment and satisfiability checks or independently supplied certificates. A finite bridge library is not a completeness claim about the philosophical alternatives.

A simple checked example has two Boolean features P and Q, target P and Q, and bridges P and Q separately. On an unrestricted cell both bridges together suffice and neither alone does. On a stronger baseline already enforcing P, Q alone suffices. The change is a dependency change, not discovery of an independently justified premise.

## 4. Reconstruction fidelity and self-application

An audit record should identify the original passage, asserted premise inventory, target translation, admitted subset and omitted premises. It should distinguish conservative definitions from substantive additions, report a live joint premise package where possible, and state any disagreement about translation.

The existing ReconstructionFidelity module checks record coverage and absence of invented entries relative to a supplied reference, and establishes that if the full reconstruction entails a target while an accepted subset has a countermodel, some omitted premise must fail in that countermodel. This does not establish that the reference is historically correct. Relative equivalence of a bridge to a target is not sufficient to establish petitio principii; even an ordinary modus ponens bridge can be equivalent to its consequent relative to the antecedent. A charge of circularity needs a further claim about justification or basing.

Semantic invariance is likewise conditional: if reconstructed model classes and target satisfaction agree under the stipulated correspondence, consequence is preserved. It does not follow that all reasonable interpretations of an author are semantically equivalent.

### 4.1. The epistemic boundary

Let H denote histories of justification, D : H → Desc a description map, and I : H → Prop genuine independent warrant (an input, not defined by the audit). A perfect classifier R satisfying R(D(h)) iff I(h) exists exactly when I is constant on every D-fiber. Necessity follows by comparing two equal descriptions; sufficiency follows by defining R via a warranted history in the fiber. This is a standard factorization principle.

On a realized fiber, the maximal sound partial assessment is:

- warranted throughout the fiber;
- unwarranted throughout the fiber;
- both statuses occur, so neither categorical verdict is licensed.

An unrealized description is a separate case. The predicates are semantic specifications, not executable tests for actual human warrant.

A public-record impossibility result requires an additional premise: that some genuinely different warrant histories share a public description. That premise is not a theorem of logic. The identity description is trivially adequate. A failure to establish the adequacy of one description does not establish universal skepticism.

The same discipline applies to OIT's own admission rule. Finite directed anchoring excludes unsupported cycles and unanchored infinite chains, but the equivalence between anchoring and absence of an unfounded subset does not independently justify foundationalism. A family of warrant criteria can report differing verdicts; its selection remains an external input. The framework must abstain from claims of universal neutral admissibility.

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

The example does not identify Hegelian dialectical opposition with ordinary predicate negation, does not assert that Hegel endorses F, B or asymmetric G, and does not show that Hegel's philosophy is contradictory. A second fully sourced historical case study remains necessary for a strong comparative-metaphysics paper.

## 7. Related work and proposed contribution

The following comparison is selective. The listed sources are relevant precedents, not a completed systematic review.

| Tradition | Established mechanism | Proposed OIT emphasis |
|---|---|---|
| Reverse mathematics [3] | Dependence of mathematical theorems on axioms | Comparative, explicitly variable baselines |
| Axiom pinpointing [4] | Inclusion-minimal justifications | Live support and baseline-indexed countermodel certificates |
| Rescher–Manor [5] | Consequence across consistent alternatives | Semantic criteria and evidence cells, not necessarily subsets of one inconsistent theory |
| Padoa–Beth [6] | Implicit definability and reduct-preserving variation | Arbitrary target satisfaction relative to criterion cells |
| Ramsey/structuralism debates [7] | Theoretical content and structural underdetermination | Declared evidential observations and bridge dependencies |
| Computational metaphysics [8–10] | Automated reconstruction, premise reduction and proof/model search | A uniform two-tier audit specification and explicit comparison of verdict types |
| Computational hermeneutics [11–12] | Iterative formal interpretation and conceptual explication | A conditional record/model audit and formalized abstention boundary |

In particular computational metaphysics and computational hermeneutics already combine many of the relevant practices. Axiom pinpointing already studies minimal support. OIT does not claim those techniques as inventions. Nor does the use of Lean rather than another prover establish novelty.

The proposed integrative contribution is a single protocol separating criteria from their models, distinguishing cell-local from possible and global consequence, reporting baseline sensitivity with nonvacuous minimal support certificates, and applying the same limits of identification to the methodology's own warrant judgments. Whether this integration is novel or preferable to prior systems needs a deeper literature review and comparative evaluation. No priority claim follows from the absence of an identified identical predecessor.

## 8. Audit protocol and reporting standard

For each application, publish the following together:

1. Source passage and target, with explicit translation choices and alternative interpretations.
2. Full asserted reconstruction, accepted subset and omitted premises; satisfiability of the full package.
3. Criteria, their model classes, evidence relation and active observations.
4. Baseline family and admission conditions, with justification or explicit declaration of their disputed status.
5. Local, possible and robust verdicts for q and its negation; distinguish inadmissible or inconsistent cases.
6. Bridge library, live sufficiency certificates and countermodels for minimality.
7. Reconstruction-invariance conditions, remaining interpretive disagreements, and limits on epistemological claims.

A claim of historical invalidity requires a faithful full reconstruction and a countermodel to that reconstruction. A countermodel of a selected basis only demonstrates non-entailment from the selected basis. A claim of epistemic circularity requires justification-sensitive evidence beyond semantic equivalence.

## 9. Verification and reproduction

Verified snapshot: [commit 33f7a94](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/33f7a94a1e204ebe925b5524262d61856b7652f9); [GitHub Actions run #38](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47743855911), completed successfully. The retrieved job log contains 33 successful compilation messages and no reported error marker. The displayed axiom-check output is not necessarily exhaustive (the workflow reports selected lines). It must not be interpreted as an exhaustive manual inspection of every declaration.

The three final formal phases introduced 21, 17 and 27 new axiom-check directives respectively (65 total, not a count of novel theorems). The cumulative case-study module includes snapshots of earlier declarations. Those copies are not additional independent results.

| Claim | Lean module / declaration |
|---|---|
| Selection characterization | OIT_Central_Meta_Theorem_Candidate.lean / licensed_exact |
| Nonvacuous central theorem | same / central_oit |
| Local trichotomy | OIT_Unified_Framework_Candidate.lean / local_trichotomy |
| Envelope and partition invariance | same / robust_envelope_exact, robust_partition_invariant |
| Intra/inter decomposition | same / open_decomposition |
| Finite minimal support | OIT_Baseline_Sensitivity_Candidate.lean / minimal_exists |
| Family minimality certificates | same / family_minimal_countermodels |
| Reconstruction fidelity | OIT_Reconstruction_Fidelity_Audit_Candidate.lean / valid_full_countermodel_locates_gap |
| Warrant factorization | OIT_Unfounded_Support_and_Warrant_Families_Candidate.lean / classifier_fiber_exact |
| Partial warrant assessment | OIT_Partial_Warrant_Identification_Candidate.lean / live_trichotomy, maximal_sound_yes, maximal_sound_no |
| Thomistic example | OIT_Comparative_Metaphysics_Candidate.lean / thomas_open, thomas_bridge_exact, thomas_minimal |
| Relational example | same / hegel_joint_support, hegel_strict_joint_inconsistent, comparative_signature |

The files use Mathlib and are standalone snapshots for the existing CI workflow. Consult the repository's actual workflow and dependency settings at the pinned commit for reproduction. The reported Lean version is 4.37.0-rc2. This manuscript does not certify an independent rebuild or a separately verified Mathlib dependency pin. The visible selected checks of the comparative module report standard Lean axiom dependencies (propext, Classical.choice, Quot.sound), or none. The current check is proof verification of the encodings, not verification of their philosophical fidelity.

## 10. Conclusion and open work

OIT is a conditional audit methodology. It makes explicit how metaphysical conclusions depend on declared criteria, evidence partitions, interpretation and bridge principles. The central results specify semantic licensing; their elementary character is not concealed. The value of the method must be established by the usefulness of its reports and comparative applications, not by theorem counts.

Remaining work before submission: independent rebuild, full bibliography and priority audit, expert assessment of the Thomistic source reconstruction, a second genuinely historical worked example, comparison against a computational-hermeneutics workflow on the same argument, and human review of all AI-assisted text and code. No formal result in this manuscript establishes universal metaphysical indeterminacy, the impossibility of independent warrant, or the falsity of a historical metaphysical system.

### References

1. Aquinas, Thomas. De ente et essentia, ch. IV. Leonine critical text, Opera omnia, vol. XLIII (1976). [Aligned text and translation](https://veteranovis.org/works/de-ente-et-essentia?lang=en&sec=9984). See also [English translation](https://laydominicans.ca/aquinas/DeEnte%26Essentia.htm).
2. Hegel, G. W. F. Wissenschaft der Logik, Doctrine of Essence (1813), section on Ground. For historical orientation see [Stanford Encyclopedia of Philosophy: Georg Wilhelm Friedrich Hegel](https://plato.stanford.edu/entries/hegel/). The specific relational example in Section 6 is not a claimed textual derivation from this source.
3. Simpson, S. G. (2009). Subsystems of Second Order Arithmetic, 2nd ed. Cambridge University Press. https://doi.org/10.1017/CBO9780511581007
4. Peñaloza, R. (2020). Axiom Pinpointing. arXiv:2003.08298. https://arxiv.org/abs/2003.08298
5. Rescher, N., and Manor, R. (1970). On Inferences from Inconsistent Premises. Theory and Decision 1, 179–217. https://doi.org/10.1007/BF00154005
6. Beth, E. W. (1953). On Padoa's Method in the Theory of Definition. Indagationes Mathematicae 15, 330–339.
7. Demopoulos, W., and Friedman, M. (1985). Critical Notice: Bertrand Russell's The Analysis of Matter: Its Historical Context and Contemporary Interest. Philosophy of Science 52, 621–639. https://doi.org/10.1086/289281
8. Fitelson, B., and Zalta, E. N. (2007). Steps Toward a Computational Metaphysics. Journal of Philosophical Logic 36, 227–247. https://doi.org/10.1007/s10992-006-9038-7
9. Oppenheimer, P. E., and Zalta, E. N. (2011). A Computationally-Discovered Simplification of the Ontological Argument. Australasian Journal of Philosophy 89(2). https://doi.org/10.1080/00048401003674482
10. Benzmüller, C., and Woltzenlogel Paleo, B. (2014). Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers. ECAI 2014. [Publication record](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Automating-Goedel/index.html).
11. Fuenmayor, D., and Benzmüller, C. (2019). Computational Hermeneutics: An Integrated Approach for the Logical Analysis of Natural-Language Arguments. In Dynamics, Uncertainty and Reasoning, 187–207. https://doi.org/10.1007/978-981-13-7791-4_9
12. Fuenmayor, D., and Benzmüller, C. (2019). A Computational-Hermeneutic Approach for Conceptual Explicitation. In Model-Based Reasoning in Science and Technology, 441–469. https://doi.org/10.1007/978-3-030-32722-4_25

### Disclosure

The project was developed with substantial generative AI assistance, including code generation, manuscript drafting, and adversarial exchanges with Claude and Gemini. Those exchanges were not independent human peer review; both external AI systems reported limitations accessing core source files. The project owner must verify the final claims, citations, and authorship information and take responsibility for any submitted version.
