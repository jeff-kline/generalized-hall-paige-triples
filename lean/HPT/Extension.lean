-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Classes
public import HPT.SplitLine

/-! # Lifting the conjecture from a quotient -/

@[expose] public section

universe u

namespace HPT

/-- **Lifting from a quotient.** Let `N` be a normal subgroup of the finite group `G` with a complete
mapping, for example of odd order or with noncyclic Sylow 2-subgroups. If `G ⧸ N` has order divisible by
twelve and satisfies the conjecture, so does `G`. Quoted results, as hypotheses: those of
`solvable_satisfies` and the odd order theorem. -/
theorem satisfies_of_quotient
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (hN : HasCompleteMapping N)
    (hQ : 12 ∣ Nat.card (G ⧸ N)) (hQs : Satisfies (G ⧸ N)) : Satisfies G := by
  by_cases hc : CyclicSylow2 G
  · exact solvable_satisfies hHP h23 h3' h4568 G (isSolvable_of_cyclicSylow2 hFT hc)
  obtain ⟨q4, q5, q6, q8⟩ := hQs.four_values hQ
  exact h4568 G hc ((Dvd.dvd.trans (by norm_num) hQ).trans N.card_quotient_dvd_card)
    (lift_triples N hN q4) (lift_triples N hN q5) (lift_triples N hN q6) (lift_triples N hN q8)

end HPT

end
