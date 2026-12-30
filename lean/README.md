# Lean formalization

Lean 4 proofs for *The generalized Hall–Paige conjecture for groups without sporadic composition factors* (Lean v4.36.0, Mathlib v4.36.0). No proof is left open: the files contain no `sorry`. Theorems that rest on published results take them as hypotheses. The [main README](../README.md#formal-verification) lists the coverage of each numbered result.

- `HPT/Definitions.lean`: designs, fillings and complete mappings. `HPT/Necessity.lean`: the three conditions are necessary.
- `HPT/JointReduction.lean`, `HPT/OddNormal.lean`, `HPT/ManyFactors.lean`, `HPT/Structure.lean`: the reduction of Section 2.
- `HPT/Matching.lean`, `HPT/Preimage.lean`, `HPT/FreeFour.lean`, `HPT/FreeSix.lean`, `HPT/Components.lean`: lemmas of Section 3.
- `HPT/Solvable.lean`, `HPT/Suzuki.lean`: solvable groups and Suzuki groups.
- `HPT/DihedralLine.lean`, `HPT/SplitLine.lean`, `HPT/ProjectiveLine.lean`, `HPT/SpecialLinear.lean`, `HPT/LinearInduction.lean`, `HPT/Unitary.lean`: the linear and unitary groups.

`bash scripts/build.sh HPT` builds the project and fails on any warning. `HPTAudit.lean` prints the axioms used by the listed declarations.
