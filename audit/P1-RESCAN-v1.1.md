# Search for earlier Lean proofs, version 1.1.0

30 December 2026 (UTC). Version 1.1.0 adds formal proofs and makes no new claim of priority. This scan looks for earlier Lean work on the same results.

| Where | Queries | Result |
|---|---|---|
| GitHub code, Lean files | "Bhaskar Rao"; "Hall-Paige"; "HallPaige"; "complete mapping" with "Sylow" | No Lean file on generalized Bhaskar Rao designs was found. The two hits for "Bhaskar Rao" are in a formalization of a paper on connected factors. Three projects treat complete mappings, that is, three points; see below |
| GitHub repositories | "bhaskar rao"; "hall paige"; "complete mapping lean"; "generalized bhaskar rao lean" | Nothing on four or more points except this repository |

Lean work on three points and on results that this paper quotes:

- [AxiomMath/CFSG-applications](https://github.com/AxiomMath/CFSG-applications) states the Hall-Paige theorem for all finite groups (`hall_paige`) and, according to its README, proves it with no assumption beyond Lean's standard axioms. It builds on [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG), whose README describes a complete Lean proof of the classification of finite simple groups, and which has files on the odd order theorem. By their own descriptions, these cover assumptions (a) and (b) in this repository's README. We read the README files and the statement of `hall_paige`. We did not build either project, and nothing here imports them.
- [mbucic4/harmonious-trees](https://github.com/mbucic4/harmonious-trees) has files on approximate and dense forms of the three-point problem.
- [linh-math-proofs/bailey-cameron-diagonal-graphs](https://github.com/linh-math-proofs/bailey-cameron-diagonal-graphs) uses complete mappings for diagonal graphs. Only the search result was read.

GitHub's code search does not index every file. Other hosts were not searched.
