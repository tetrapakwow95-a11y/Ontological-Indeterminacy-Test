# Verification and reproducibility

## Evidence status

The bundled Lean source was inspected for its size, line count, import and number of `#print axioms` directives. It was not modified. The reported successful verification derives from the user's earlier cumulative Lean output, not a new compiler run. The original complete output is not included. The two PDFs document Phase XXIX, not the six subsequent companion modules.

## Reproduce

1. Install Lean via elan and obtain a Mathlib project compatible with Lean `v4.37.0-rc2`. The exact Mathlib revision used in the original run is not recorded here; obtain it from the original environment if possible. This snapshot does not include a Lake manifest or a guessed Mathlib revision.
2. From that project's root, with Mathlib dependencies installed, place the bundled `.lean` file in the project root and run:

   ```sh
   lake env lean --version
   lake env lean OIT_Final_Cohoe_Companion_Candidate.lean > verification.log 2>&1
   ```

   Check the exit status, the emitted axiom dependencies, and any error messages. The source already includes its axiom-check directives and `#eval Lean.versionString`.
3. Record the exact Mathlib revision, Lean version, complete compiler output and exit status. Check whether the output includes `sorryAx` or unexpected axioms. Do not infer a successful build solely from a text search.

The repository snapshot is not a self-contained pinned Lake project. Independent reproduction remains outstanding.
