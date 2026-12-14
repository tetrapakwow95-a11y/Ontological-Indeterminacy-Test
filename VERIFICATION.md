# Verification and reproducibility — v7

Formal pin af86693e0911a68d9826a43909310a6f531d9948, successful [CI #92](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49319290277). All 42 standalone OIT Lean files compiled; the workflow checks printed axiom dependencies and rejects sorryAx diagnostics. The 155 new declarations have individually recorded dependency categories in OIT_Target_Sensitivity_Axiom_Audit.md. The separate v6 historical evidence remains in the v6 manuscript and repository history. The complete publication bundle is produced by the current CI, including the v7 editorial files, logs, source checksums and exact commit identifier.

## Reproduce

Use Lean 4.37.0-rc2 and Mathlib commit 0c200c9b54fe785fbaeea52be8f47c60245788bc. Install elan, clone Mathlib, check out this exact revision, verify its lean-toolchain matches the OIT repository, and run lake exe cache get. From the Mathlib root execute, for each OIT*.lean source at the desired OIT commit:

```sh
lake env lean --version
sed 's/^-- #print axioms /#print axioms /' /path/to/OIT/OIT_Contingency_Target_Audit_Candidate.lean > OITVerify.lean
lake env lean OITVerify.lean > verification.log 2>&1
```

Check the compiler exit status and full logs. Repeat independently for every source; these are standalone snapshots with overlapping namespaces, not an importable aggregate library. See .github/workflows/lean-verification.yml for exact setup, export cross-check and packaging. Verify BUNDLE_SHA256SUMS and BUNDLE_COMMIT within the downloadable CI bundle. Record the exact Git revision, Lean version, Mathlib revision, lake manifest and complete output.

The dependency audit describes actual compiled proof terms, not minimal axiom requirements. A successful internal CI run is not independent human reproduction or proof of faithful philosophical interpretation. No repository-level Lake project or external parser/prover proof replay is claimed.
