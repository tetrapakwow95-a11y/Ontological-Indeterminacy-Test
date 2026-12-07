# OIT — third review cycle V: comparative analysis of the external benchmark
Date: 7 December 2026. Status: executed project benchmark, not independent peer review.

## Reproducibility and provenance

The external workflow completed successfully at commit [5aef0b4](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/commit/5aef0b4dc621c2e1eecf8b16898b72704c3e3c13), [run 47829186531](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47829186531), job 146663269576. The published CRAN RoughSets version 1.3-8 was installed from source; R 4.4.3 and jsonlite 2.0.0 were reported. The job log at 13:19:33 UTC reports 10 configurations, 32 local criterion verdicts and 62 row comparisons, all passing. The JSON emitted by that job is preserved verbatim in substance (parsed and reserialized) in OIT_External_RoughSets_Report_2026-12-07.json. The workflow archived both its decision-table inputs and output. The internal benchmark also passed at [run 47829067275](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47829067275).

Reproduction commands:
```sh
node OIT_Reference_Benchmark.js --external > oit-external-input.json
Rscript OIT_External_RoughSets.R oit-external-input.json oit-external-report.json
```
Install RoughSets 1.3-8 and jsonlite first; consult the CI workflow for environment setup. Package dependencies other than RoughSets are not fully locked.

## Observed results

P = positive, N = negative, O = open. Criterion order is shown in parentheses. All OIT and RoughSets verdicts matched.

| Case | Active observation mask | Verdicts | Row comparisons |
|---|---:|---|---:|
| Aquinas proxy (base, separation) | 0 | O O | 5 |
| Aquinas proxy | 1 | O P | 5 |
| Hegel proxy (base, left, right, both) | 0 | O O O O | 9 |
| Hegel proxy | 1 | O O O O | 9 |
| Hegel proxy | 2 | O O O O | 9 |
| Hegel proxy | 3 | O O O P | 9 |
| Symmetric control (weak, positive, negative) | 0 | O O O | 4 |
| Symmetric control | 1 | O P O | 4 |
| Symmetric control | 2 | O O N | 4 |
| Symmetric control | 3 | O P N | 4 |

Totals: 32/32 criterion verdicts; 62/62 row classifications; 4 positive, 2 negative, 26 open criterion verdicts; zero observed disagreements. The adapter also checked both lower and upper membership for both truth polarities against the OIT classifications on every row. These are repeated deterministic comparisons, not 62 independent statistical observations. No confidence interval, generalization rate, or speed claim follows.

## Comparison of outputs and roles

| Task | Direct consequence per criterion | Pawlak approximations (RoughSets) | OIT protocol |
|---|---|---|---|
| Classify a fixed live theory's target | Yes | Yes with criterion-separating attributes on the exported table | Yes |
| Classify under observational indistinguishability | Not in the isolated-theory query; can be obtained by querying the union of compatible model classes | Yes | Yes |
| Show positive and negative licensing separately | Yes, by querying the target and its negation | Yes, via lower approximations of both classes | Yes |
| Aggregate across admissible criteria | Can be implemented using ordinary quantification | Can be derived from block outputs | Explicit possible/robust summary |
| Record why a criterion and its observations are admissible | Requires additional metadata or methodology | Requires additional metadata or methodology | Explicit input/guard; actual warrant remains external |
| First-order semantics without a finite table | Defined over model classes, not generally decidable | This comparator uses a finite decision table | Semantic specification and Lean certificates; not a general decision procedure |

The comparison is about the particular interfaces used, not the theoretical limits of competing methods. The identical verdicts are expected from the existing rough-set representation theorem. The experiment is a regression and interoperability check rather than evidence of novel approximation mathematics. OIT's candidate contribution is the explicit conditional audit protocol (including provenance and reconstruction, admissibility, baseline and bridge sensitivity); practical superiority remains untested.

## Concrete sensitivity findings

In the Aquinas proxy, direct per-criterion evaluation licenses uniqueness for the separation criterion. With no active observation both criteria are open, and making the separation attribute active restores the positive verdict for that criterion alone. The Hegel proxy requires both observations to isolate its positive cell; either observation alone leaves every cell open. In the symmetric synthetic control, activating the positive attribute licenses the target, activating the negative attribute licenses its negation, and activating both produces opposite local verdicts while leaving the weak criterion open. No global robust verdict follows in these cases. This is a consequence of the supplied models and observation scheme, not independently established evidence for philosophical premises.

## Scope limits and reviewer response

This test addresses the earlier absence of an executed externally published software comparator. It does not address every possible competing workflow. In particular, no common-task comparison with computational hermeneutics or axiom pinpointing software has been executed here. The Aquinas and Hegel data are finite proxies, not exhaustive first-order model classes; the symmetric control is synthetic, not a third historical case. The separate Lean FOL Aquinas reconstruction and infinite witnesses passed [Lean run 47827523877](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47827523877), but the R benchmark does not enumerate or independently verify these infinite models. Zero active attributes are represented by a constant condition column; the zero-admission case is checked by the JS guard rather than RoughSets. No independent philosophical validation, scholarly priority, or performance advantage is demonstrated.

Recommended manuscript revision: replace claims of an exclusively internal benchmark with this dated external comparison and retain all limitations. Keep separate the proof of general semantic correspondence, the executed finite comparison, and the still-open question of philosophical usefulness. Substantial AI assistance remains disclosed.
