# Cold reading of the integrated proof

**Stage** PROOF-AUDIT  
**Verdict** INCOMPLETE  
**Revision** 39c071116df308d18bf0c648d4139c08b18b4b8e  
**Claim** Theorem 1, all finite groups with no sporadic simple composition factor, v ≥ 4, t ≥ 1, repeated labelled triples allowed.

The coordinator has condensed the sole fresh reader's returned report below. The reader examined the entire paper in order, read all ten verification programs as text and checked selected published inputs. The reader found no counterexample, substantial unsupported inference or circular dependence. The reader did not run the checks or independently discharge every structural citation. This is an incomplete verification, with no disproof. The source and execution work of the other participants does not change this reader's verdict.

## Findings in severity order at this revision

1. **Outstanding assurance.** No critical or major mathematical defect identified. The high-impact limits are independent replay of the finite evidence and exact source checks on the structural inputs, particularly graph actions and twisted root data.
2. **Minor coverage omissions.** At verification/check_alternating.py lines 63–99, require the full multiset of degrees and list counts. At verification/check_templates.py lines 115 and 129 require both datasets to have length two before zipping against five and eight. The supplied files have the expected cases, but a future omission might escape detection.
3. **Minor discrepancy.** In paper/rankone.tex lines 450–454, the first m pairs are kept. The check in verification/check_types.py lines 98–103 permits shifts up to 19. This proves existence if it succeeds but need not certify the stated exact choice.
4. **Terminology.** In paper/main.tex line 44, the permutation f has x f(x) bijective. In paper/reductions.tex lines 27–30 the permutation g has x⁻¹g(x) bijective. Taking g(x) = x f(x) converts conventions. Use one throughout.

## Section findings

| Part | Assessment and evidence |
| --- | --- |
| Statement and early reductions | Statement matches the isolated packet. Incidence counts and regular sign give the tests. The four-point lift uses complementary transversals. For six, the diagonal identifications force S₁ = S₂ and then Sᵢ = S = S⁻¹. Invariance under a,b gives connectedness. The five reversed diagonals and switched side give six copies of the inversion discrepancy. The paired proof reaches a perfect central extension of a two-generated simple group. |
| Removing odd factors | Prime arrays at 3,5,7 checked by hand. At most six forbidden hyperplanes. Both rank-two and rank-three lists project correctly. In the d = 1,2 odd-normal step, transfer and invertibility of [C:A] on A give splitting in the centralizer, hence a characteristic complement. For d ≥ 7 two unrestricted indices determine the third in the r,s,r+s array. The kernel still maps onto S to the power d−3, sufficient for Hall–Paige. |
| red:residual, reductions.tex lines 397–437 | D = O₍₃′₎(G) cannot have noncyclic Sylow two. Its quotient would be smaller even or an impossible nontrivial odd quotient. Its characteristic odd complement vanishes. The chosen E/D centralizes cyclic D. An elementary abelian minimal factor would split off a characteristic Sylow three in E. In the perfect case E = E′D gives L = E′ = L′, Z(L) = L ∩ D, permitting nonsplit central products. The centralizer of E/D in G/D injects into G/E, so its preimage contradicts maximality of D unless that centralizer is trivial. Transitivity gives 3 ∤ d. The product lift leaves 1,2,4,5. A nontrivial odd K gives an odd prime quotient by Feit–Thompson. |
| Toolkit | Simultaneous transversals including distinct dᵢⱼ, full endpoint preimages, orbit sections, frames with central defects and the twist product asa⁻¹ check out. The odd shift is inside L, which permits central adjustment of the product. Both common complement cases checked. Role strings checked manually by cyclic differences and both small-prime exponent tables examined. At j = 1 the frame bit can be assigned between fixed lifts without splitting. |
| Rank one | Conditional on finite checks and stated inputs. Split and nonsplit character tests, sign parity, matching bounds, field thresholds, the characteristic-three line and plane partition and field-invariant signed partition fit. L_I retains its center including a shared sign. Oriented representatives differ by tori. The color sum is invariant. In the unitary case 3 ∤ |K| permits affine averaging and the role pairs use the same physical frames. In the Ree regrouping the predecessor six-cycle and odd modulus give an invertible difference coefficient. The reader checked the 24 colored rows and both four-sets at lines 486–496 manually. |
| Alternating | Conditional on finite lists. A nontrivial common rotation forces a whole matched triple. Inclusion-exclusion and the normal form apply. In the two-copy lift the paired identity matching gives equal bits from the lifted involution square, which cancel. The residual degree-four case uses odd shifts. Ranks, union sizes, reservations and remaining layers agree through 14–17. At n ≥ 18 the projected stabilizer is a graph after removing endpoint A₆. The six-letter marker, forest and C₄ digits support binary then ternary division. The central correction retains equal lifts across Latin copies. |
| Classical | The moving-plane variants have the required orders including the binary direct products. The cyclic orientation in variant 3 makes the transported line annihilators distinct. The even-linear four-block intersection, transport by duality, odd flags, signed D positions and characteristic-three difference coordinates check out. Polar kernels contain both stabilizer projections. Quadrangle restrictions follow from the two simple and two central roots. The split binary four-space uses row and column translations inside the ambient Ω, avoiding the order-18 small derived subgroup. |
| Exceptional | Conditional on structural and finite inputs. Uniqueness carries the four-intersection decomposition through fixed points and only the common Levi loses scalars. Ordinary Weyl lift discrepancies are toral. The F₄ common quotient, single-letter shared coordinates, bound at four and binary top lift were checked. The last uses a quadratic function constant off zero on a binary three-space. The hexagon uses two first-level coordinates at q = 3 and one functional on the two coroot directions. The individual length-five position has a separate U_h refinement. The octagon seed uses the odd torus square root. For Tits, the intermediate radical stabilizer meets the odd coset, length seven retains both equal-bit cells and parity correction uses the actual cocycle. |
| Assembly | No circular enlargement identified. The classes are closed under normal subgroups and quotients, and the other factors at a least failure are cyclic or Suzuki. The simple four- and six-point results precede the paired reduction at each step. The asymptotic result enters only in the separate corollary. |

## Induction table

Cyclic index groups and stabilizers of order prime to three add only cyclic or Suzuki composition factors. In the exceptional rows the letter and rank refer to Lie types.

| Family | Auxiliary groups and local matching groups | Prior result |
| --- | --- | --- |
| Suzuki | U ⋊ C(q−1), exterior free cells | Nelson 10(2)(ii), kit:free, then red:paired, red:prime, red:soluble |
| PSL₂ in characteristic two | B, nonsplit dihedral H, C₃ or S₃ powers extended by K | red:soluble, Nelson 31, r1:linear |
| Odd PSL₂ | Torus normalizers, C₆, P/W, P_I/(P ∩ L_I) with orbit indices | red:soluble, r1:binary, r1:unipotent, r1:signed, r1:cover |
| PSU₃ | B, M/J, P/V, M powers with K, mixed M and B products with K_I modulo J powers | r1:lineextension, kit:schedule, r1:directed |
| Small Ree | B, P, P/V, odd index-two kernel for the trade | red:soluble, previous class r1:unitary |
| A₇ through A₁₃ | Marked-block stabilizers, S₃ wreath S_t, orbit factors and possible central preimages | red:soluble, r1:ree, alt:lists, alt:sign |
| Larger alternating | S_t with cyclic index of size binom(6,t), local A(n−6), A₆ rotations, C₂ × S(n−12) for complete mappings | alt:small, r1:lineextension for A₅,A₆, Hall–Paige |
| Higher linear | Smaller linear blocks, GL₂, diagonal groups, R/E and column radicals | alt:all, cl:linearbase, dimension induction cl:linear |
| Symplectic and unitary | Middle isometries, determinant groups, plane groups, B,T,SL₂ for quadrangle | cl:linear, cl:symbase, cl:unitbase, r1:unitary, dimension induction cl:polar |
| Orthogonal | Middle Ω(n−2), Ω(n−4), embedded rank-one and four-space groups | cl:polar, cl:orthdata, dimension induction cl:orth |
| F₄ | C₃, A₂, B₂, central radical groups for graph positions | cl:orth including symplectic graph step |
| E₆, ²E₆ | A₅, A₂ × A₂, A₃ or ²A₅, A₂(q²), ²A₃ | cl:linear, cl:polar, cl:orth |
| E₇, E₈ | D₆, A₅, D₄ + A₁, then E₇, E₆, D₆ | cl:orth, preceding rows of exc:high |
| G₂, ³D₄ | Rank-one Levis, torus, coroot quotients, endpoint indices | r1:lineextension, red:soluble, exc:high |
| Large Ree | Linear Levi, odd tori, Suzuki root groups | r1:lineextension, red:soluble, exc:hex |
| Tits | SL₂(2), C₃ indices, V* and its kernel | red:soluble, exc:oct |

## Small cases and centers

- PSL₂(4) is A₅. Its possible sign is handled by two Latin copies or a restricted four-point lift. PSL₂(5) gives the same group. No field of order six exists. At seven the exceptional matrices and split normalizer apply. At eight the multiplier's two-part vanishes. At nine only the SL₂(9) double cover matters since Z is a cyclic two-group, and two ternary readings are already available.
- PSL₃(2), PSL₄(2) occur among earlier factors. For PSL₃(4) even a cyclic central quotient of order four is covered through full noncyclic preimages.
- PSU₃(3), PSU₃(4), PSU₃(5) use characteristic three, a torus order divisible by three, and the extra graph construction respectively. Their perfect lifts require no central two-part.
- PSU₄(2) ≅ PSp₄(3) uses Sp₄(3) when K is trivial and a nontrivial central kernel survives. For K even, take the full binary preimages. PSU₄(3) retains any cyclic two-part by odd shifts and has at least two ternary dimensions in the perpendicular position. Ω₇(3) uses the same lift with residual A₄.
- Sp₆(2), PSU₆(2), Ω₈⁺(2), G₂(4), ²E₆(2) use full preimages at matching. At triality the diagram stabilizer of order prime to three fixes a terminal node, and frames carry it to all components. G₂(3) has no surviving central two-part and uses paired orientations. In ³D₄(2) use the solvable identity parabolic and multiplicity two at six points for length five.
- F₄(2) needs the separate argument for the square of a lift when the last group is a single top. The Tits group has trivial multiplier and uses the parity cocycle in ²F₄(2).

## Source and certificate exposure

The reader checked the relevant statements in [Nelson 10, 13, 31 and Definition 12](https://secure.maths.usyd.edu.au/u/pubs/publist/preprints/2018/nelson-10.pdf), [Abel et al. 26–27](https://www.academia.edu/107948735/GBRDs_over_supersolvable_groups_and_solvable_groups_of_order_prime_to_3), [Burness 2.1](https://seis.bristol.ac.uk/~tb13602/docs/burness_article.pdf), [Toborg–Waldecker 3.1](https://www2.mathematik.uni-halle.de/waldecker/Toborg-Waldecker-3%27-groups.pdf), [White pp. 1–2](https://www.math.kent.edu/~white/papers/autpsl2.pdf), [Bäärnhielm 2.1, 2.15–16, (2.36), (2.39)](https://arxiv.org/pdf/0805.3742) and [Wilcox 21](https://arxiv.org/pdf/1010.1323).

Further support came from [Michel 8.9](https://webusers.imj-prg.fr/~jean.michel/papiers/lectures_beijing_2015.pdf) for the parabolic product, [GAP Character Table Library](https://docs.gap-system.org/pkg/ctbllib/doc/chap2_mj.html) for exceptional two-parts, [ATLAS Tits entry](https://brauer.maths.qmul.ac.uk/Atlas/v3/group/TF42/) for its outer and multiplier data, and [Cohen–O’Brien–Shpectorov Example 1.3 and Table 1](https://www.math.auckland.ac.nz/~obrien/research/octagon.pdf) for the parabolic and u₃u₁ = u₁u₂u₃. The web transcription of other exponents was not sufficient to certify all the relations.

The reader used Hall–Paige, Feit–Thompson, classification, the character sum bound, Witt extension and elementary facts at theorem level. The reader did not retrieve all the exact passages in Kleidman–Liebeck, Gorenstein–Lyons–Solomon, Carter, Tits, Schur, Aschbacher, Lidl–Niederreiter or Digne–Michel. Coverage of outer actions, twisted root coordinates and normal forms remains partly dependent on those sources. The separate asymptotic proof and novelty claims were outside this reading.

The reader inspected the ten check programs, including extension-field reduction, canonical permutation decoding, membership, projections, root orbits and F₄ dual actions. The witness headers, sample records and the 21 doubled determinant rows were inspected. The reader did not run the programs, decode the four compressed certificates, regenerate all large matchings or check every field, template and color orbit.

## Isolation and resources

One fresh same-model reader, given only the claim and definitions first. The initial report has SHA-256 33d7a53fb2a284d5c714638649a10f0af4fc9cae5553db0d59b536a3592b621d. The reader then received the revision and inspection brief, read main.tex and the seven inputs in order, and inspected the materials described above. No other project, author notes or prior reviews were supplied. Stage 2 allocation was 1,800 seconds wall, 90 local CPU seconds, one core. Read-only Git and text operations reported fractions of a second each, CPU unmetered. No Python, numerical sweeps, certificate runs, edits or Git state changes by the reader.

## Coordinator disposition after the reviewed revision

The release lead reports all ten programs passed locally and all 29 fields passed after fixing the exact initial choice. I inspected the diff through 6e2c6d3. It asserts the seven degree and list-count pairs, both dataset lengths and the fixed initial pairs with no shift. The complete-mapping convention now agrees across the two sections. Findings 2–4 are addressed. These later changes and checks are distinct from the original review. See COORDINATOR-SOURCES.md for additional source checks. Neither that supplement nor the run by the release lead constitutes a further independent end-to-end verification.
