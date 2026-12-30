# Additional source checks on 39c0711

These checks come from the coordinator who helped write the mathematics. They are independent of the reader's initial report and are not part of that reader's isolated assessment.

| Application | Evidence and limits |
| --- | --- |
| Early reductions, parity and scope | [Nelson 2018 preprint](https://secure.maths.usyd.edu.au/u/pubs/publist/preprints/2018/nelson-10.pdf#page=6), Theorem 10(1),(2)(i)–(iv), Definition 12, Theorem 13 directly match the tests and the four required seeds at order divisible by twelve with noncyclic Sylow two. Theorem 31 directly covers A5. Theorem 10(2)(v) leaves A5 out. |
| Normal composition and naming | [Abel, Combe, Nelson and Palmer 2012](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p123.pdf#page=3), Theorem 10, Conjecture 13 and paragraph following. The manuscript also proves the composition step. |
| Alternating automorphisms | R. Wilson, The Finite Simple Groups, §2.4.1, Theorem 2.3 explicitly gives Aut(A_n) = S_n for n ≥ 7. This check does not establish the Schur multiplier. |
| Classical isometry extension | [Taylor, The Geometry of the Classical Groups](https://www.maths.usyd.edu.au/u/don/papers/gcg.pdf#page=65), Theorem 7.4. The radical condition is automatic in the nonsingular polar spaces here. |
| Orthogonal quotient | [Taylor, ch. 11](https://www.maths.usyd.edu.au/u/don/papers/gcg.pdf#page=168), Theorem 11.43 and following paragraph, 11.45, 11.50–11.51 and the subsequent finite-field calculation. Dickson kernel in even characteristic, determinant and spinor in odd. The split four-dimensional binary exception is handled separately inside the ambient group. |
| Graph action | [Nikolov and Segal 2007, p. 242](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n1-p06.pdf#page=4). The root map for B2, G2 and F4 fixes the long input parameter and raises the short input parameter to the characteristic power on going to the dual group. Its square is the generating field map. This supplies the action formula, not a replacement for the commutator relations. |
| Multiplier exceptions | [Chapter 5, Tables 1 and 2](https://www.math.rwth-aachen.de/~Gerhard.Hiss/Preprints/ImIrrMod.pdf#page=41) supplies the exceptional list and low-rank identifications. It does not tabulate all values. No claim of direct verification of every cited book entry. |
| Combined corollary | The previous release's Theorem 1 applies to max(n,v,t) at fixed block size. It does imply finite remaining parameter triples and hence finitely many group isomorphism types there. |

A direct check from the typeset prime quotient tables in the working release, including development of the 8-point rows and the extra zero row at p = 5, found 60, 168, 280 and 392 distinct ordered pair and residue records, each once, at (v,p) = (5,3), (8,3), (8,5), (8,7). This is a check of those rows alone.

Two convention points were sent to the release lead. Earlier lifting already gives A5 direct powers, so claims about priority should be narrower. The two definitions of complete mapping in the opening and technical text of 39c0711 are equivalent by changing the named permutation, and readers should see the change of variable or a consistent convention.

## Exceptional two-parts

[The GAP Character Table Library manual, chapter 2, table on exceptional two-parts](https://docs.gap-system.org/pkg/ctbllib/doc/chap2_mj.html) explicitly attributes the list to ATLAS p. xvi, Table 5. The entries relevant to the binary lifting arguments have 2-parts of order two for L2(4), L3(2), L4(2), U4(2), Sp6(2), G2(4), F4(2), of order four with elementary abelian structure for U6(2), Sz(8), O8+(2), ²E6(2), and structure C4 × C4 for L3(4). This is a corroboration of the exceptional two-parts. Keep the ordinary central factor when reading a table of exceptional parts. The B2(2) derived group is already covered as A6.
