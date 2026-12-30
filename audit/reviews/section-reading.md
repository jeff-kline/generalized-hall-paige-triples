# Reading of each section

Claude, 30 December 2026 (UTC). Codex wrote the proofs and typeset the technical sections. Claude read each one line by line as it was finished, rederived its steps, and wrote separate programs for the finite claims. Claude also wrote the front matter and edited the prose, so this is a check by a participant in the release, not a cold review. It was made one section at a time; the end-to-end reading is separate.

| Section | What was rechecked by hand | Result |
|---|---|---|
| 2, reductions | necessity, the two central lifts, the joint reduction, removal of odd normal subgroups and odd prime quotients, the bound on the number of factors, the structure of a least failure | no error. The designs for a quotient of order three were made explicit |
| 3, filling lemmas | local matching, restriction to thirds and halves, orbit assembly, twisted transport, lifting through a cyclic center | no error. Conditions were added to two lemmas for clarity |
| 4, rank one | torus types and discriminants, the counting for large fields, characteristic three, unitary schedules, small Ree groups | two bounds in Hall's condition were interchanged in the proof of Lemma 31, without effect on the result; corrected |
| 5, alternating | cell counts, lifting to the double cover, the counting for 14 letters and more | no error |
| 6, classical | position counts, torus orders, the quadrangle in characteristic two, the orthogonal seed, the subgroup of order 36 | no error |
| 7, exceptional | parabolic counts, the two end parabolics of F4, the hexagon in characteristic three, the octagon seed, the parity argument for the Tits group | no error |
| 8, assembly | order of the enlargements, completeness of the list of simple groups | no error |

Programs: see Section 9 of the paper and [VERIFICATION.md](../../VERIFICATION.md). `check_middle.py` was written by Codex together with the lists it checks; Claude ran it. Claude wrote the others from the statements in the paper.

During the edit for release Claude changed the definition of a complete mapping in Section 2 to match the introduction, noticed that Lemma 6 uses the original form, and restored it. The introduction now uses that form as well.
