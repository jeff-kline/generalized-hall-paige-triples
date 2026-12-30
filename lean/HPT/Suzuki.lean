-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Binary
public import HPT.Classes

/-! # Suzuki groups and groups of order prime to three (Sections 2.3, 2.5 and 4.1)

The structure of the Suzuki groups is quoted in the paper. It enters here as the definition
`SuzukiData`, and the statement that the relevant simple groups have it is an explicit hypothesis. -/

@[expose] public section

universe u

namespace HPT

/-- The data about a Suzuki group used in Section 4.1: a solvable subgroup `B = U T` with noncyclic
Sylow 2-subgroups, where `T` is abelian of odd order and normalizes `U`; an involution `w` normalizing
`T`; free double cosets `U a w U`, for `a` in `T`, that partition the complement of `B`; an involution
`c` in the center of `U`; and an element `α` of `U` outside `{1, c}` with square in `{1, c}`. -/
def SuzukiData (G : Type u) [Group G] : Prop :=
  ∃ (B U T : Subgroup G) (w c α : G), Group.IsSolvable B ∧ ¬ CyclicSylow2 B ∧ U ≤ B ∧
    (∀ b ∈ B, ∃ v ∈ U, ∃ a ∈ T, b = v * a) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) ∧
    Odd (Nat.card T) ∧ (∀ a ∈ T, ∀ v ∈ U, a * v * a⁻¹ ∈ U) ∧ w * w = 1 ∧
    (∀ a ∈ T, w * a * w ∈ T) ∧ (∀ a ∈ T, FreeCell U U (a * w)) ∧
    (∀ g, g ∉ B ↔ ∃ a ∈ T, g ∈ cell U U (a * w)) ∧
    (∀ a ∈ T, ∀ b ∈ T, ∀ g, g ∈ cell U U (a * w) → g ∈ cell U U (b * w) → a = b) ∧
    c ∈ U ∧ c ≠ 1 ∧ c * c = 1 ∧ (∀ v ∈ U, v * c = c * v) ∧
    α ∈ U ∧ α ≠ 1 ∧ α ≠ c ∧ (α * α = 1 ∨ α * α = c)

/-- **Four and six points for Suzuki groups** (Lemma 26), from the quoted structure and the quoted case
of solvable groups of order prime to three. -/
theorem suzuki_fillings
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (G : Type u) [Group G] [Finite G] (h3 : ¬ 3 ∣ Nat.card G) (h : SuzukiData G) :
    F 4 G ∧ F 6 G := by
  obtain ⟨B, U, T, w, c, α, hBs, hBc, hUB, hB, hTc, hTo, hTU, hw, hwT, hfree, hpart, hdisj, hcU, hc1,
    hc, hcc, hαU, hα1, hαc, hα2⟩ := h
  have hs : Satisfies B := h3' B hBs fun h => h3 (h.trans B.card_subgroup_dvd_card)
  have he := even_of_not_cyclicSylow2 hBc
  have h6 : F 6 B := hs 6 1 (by norm_num) le_rfl ⟨Or.inl (he.mul_right 1), Or.inr (by decide),
    fun h => by
      have := four_dvd_of_not_cyclicSylow2 hBc
      omega⟩
  obtain ⟨g4, g6⟩ := suzuki_type hUB hB hTc hTo hTU hw hwT hfree hpart hdisj hcU hc1 hc hcc hαU hα1 hαc
    hα2
  exact ⟨g4 (hs.four he), g6 h6⟩

/-- **Every group of order prime to three satisfies the conjecture** (Corollary 8). The quoted results
are those of `class_prime_to_three` and `hSz`: the nonabelian simple groups of order prime to three are
Suzuki groups, and these have the structure `SuzukiData`. -/
theorem prime_to_three_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (hSz : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ¬ 3 ∣ Nat.card H → SuzukiData H)
    (G : Type u) [Group G] [Finite G] (h3 : ¬ 3 ∣ Nat.card G) : Satisfies G :=
  class_prime_to_three hHP hFT h2gen h23 h3' h346 (fun H _ => ¬ 3 ∣ Nat.card H)
    (fun _ _ N _ hH h => hH (h.trans N.card_subgroup_dvd_card))
    (fun _ _ N _ hH h => hH (h.trans N.card_quotient_dvd_card))
    (fun H _ _ hH hs hab => suzuki_fillings h3' H hH (hSz H hs hab hH)) G h3 h3

/-- **Classes whose nonabelian simple members are Suzuki groups** (Corollary 14). Let `C` be a class of
finite groups closed under normal subgroups and quotients, whose nonabelian simple members have order
prime to three and the structure `SuzukiData`. Then every member of `C` satisfies the conjecture. -/
theorem suzuki_class_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (C : ∀ (H : Type u) [Group H], Prop)
    (hCn : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C N)
    (hCq : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C (H ⧸ N))
    (hCs : ∀ (H : Type u) [Group H] [Finite H], C H → IsSimpleGroup H →
      (∃ a b : H, a * b ≠ b * a) → ¬ 3 ∣ Nat.card H ∧ SuzukiData H)
    (G : Type u) [Group G] [Finite G] (hG : C G) : Satisfies G :=
  class_satisfies hHP hFT h2gen h23 h3' h346 h4568 C hCn hCq (fun H _ _ hH hs hab =>
    let ⟨h3, h⟩ := hCs H hH hs hab
    ⟨h3, suzuki_fillings h3' H h3 h⟩) G hG

end HPT

end
