-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions

/-! # Designs with blocks of sizes three, four and six over groups of prime order

The paper quotes this statement (Section 2.1) from Abel, Combe, Nelson and Palmer. Here it is proved:
by one full block and its multiples when the prime is at least the number of points, and by a small
table otherwise. -/

@[expose] public section

universe u

namespace HPT

/-- Read a design from a table of point sets and labels. -/
theorem of_table {Q : Type u} [Group Q] {p v n : ℕ} (e : Q ≃* Multiplicative (ZMod p))
    (S : Fin n → Finset (Fin v)) (L : Fin n → Fin v → ZMod p)
    (hS : ∀ r, (S r).card = 3 ∨ (S r).card = 4 ∨ (S r).card = 6)
    (h : ∀ i j, i ≠ j → ∀ x : ZMod p, ∃ r, (i ∈ S r ∧ j ∈ S r ∧ L r i - L r j = x) ∧
      ∀ r', (i ∈ S r' ∧ j ∈ S r' ∧ L r' i - L r' j = x) → r' = r) :
    HasDesign (Fin v) Q {3, 4, 6} 1 := by
  refine ⟨ULift (Fin n), inferInstance, fun r => S r.down,
    fun r i => e.symm (Multiplicative.ofAdd (L r.down i)), fun r => ?_, fun i j hij x => ?_⟩
  · simpa using hS r.down
  · have key : ∀ r i j, e.symm (Multiplicative.ofAdd (L r i)) *
        (e.symm (Multiplicative.ofAdd (L r j)))⁻¹ = x ↔ L r i - L r j = (e x).toAdd := by
      intro r i j
      rw [← map_inv, ← map_mul, MulEquiv.symm_apply_eq, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
      exact Iff.rfl
    obtain ⟨r, ⟨h1, h2, h3⟩, h4⟩ := h i j hij (e x).toAdd
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨⟨r⟩, h1, h2, (key _ _ _).2 h3⟩⟩⟩
    rintro ⟨⟨a⟩, a1, a2, a3⟩ ⟨⟨b⟩, b1, b2, b3⟩
    have ea := h4 a ⟨a1, a2, (key _ _ _).1 a3⟩
    have eb := h4 b ⟨b1, b2, (key _ _ _).1 b3⟩
    subst ea
    subst eb
    rfl

theorem small_4_2 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 2)) :
    HasDesign (Fin 4) Q {3, 4, 6} 1 :=
  of_table e (n := 4)
    ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]
    ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0]]
    (by decide) (by decide +kernel)

theorem small_4_3 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 3)) :
    HasDesign (Fin 4) Q {3, 4, 6} 1 :=
  of_table e (n := 5)
    ![{0, 1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]
    ![![0, 0, 0, 0], ![0, 2, 1, 0], ![0, 1, 0, 2], ![0, 0, 2, 1], ![0, 0, 1, 2]]
    (by decide) (by decide +kernel)

theorem small_6_2 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 2)) :
    HasDesign (Fin 6) Q {3, 4, 6} 1 :=
  of_table e (n := 7)
    ![{0, 1, 2, 3}, {0, 1, 4, 5}, {0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}, {2, 3, 4, 5}]
    ![![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 1], ![0, 0,
      1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0]]
    (by decide) (by decide +kernel)

theorem small_6_3 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 3)) :
    HasDesign (Fin 6) Q {3, 4, 6} 1 :=
  of_table e (n := 12)
    ![{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}, {2, 3, 4}, {2, 3,
      5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}, {2, 4, 5}]
    ![![0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0], ![0, 1, 2, 0, 0, 0], ![0, 0, 0, 2, 1, 0], ![0, 0,
      0, 1, 0, 2], ![0, 0, 0, 0, 2, 1], ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0,
      2, 2, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 2]]
    (by decide) (by decide +kernel)

theorem small_6_5 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 5)) :
    HasDesign (Fin 6) Q {3, 4, 6} 1 :=
  of_table e (n := 17)
    ![{0, 1, 2, 3, 4, 5}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 4, 5}, {0, 2, 4}, {0, 3, 4}, {0, 2,
      5}, {0, 3, 5}, {0, 1, 4, 5}, {2, 3, 4}, {1, 2, 5}, {1, 3, 4}, {3, 4, 5}, {1, 2, 4}, {1,
      3, 5}, {2, 3, 5}, {2, 4, 5}]
    ![![0, 0, 0, 0, 0, 0], ![0, 4, 1, 2, 0, 0], ![0, 2, 3, 1, 0, 0], ![0, 1, 0, 0, 4, 2], ![0, 0,
      4, 0, 3, 0], ![0, 0, 0, 3, 1, 0], ![0, 0, 2, 0, 0, 4], ![0, 0, 0, 4, 0, 3], ![0, 3, 0,
      0, 2, 1], ![0, 0, 0, 4, 1, 0], ![0, 0, 3, 0, 0, 4], ![0, 0, 0, 2, 1, 0], ![0, 0, 0, 0,
      1, 3], ![0, 0, 4, 0, 2, 0], ![0, 0, 0, 1, 0, 2], ![0, 0, 0, 2, 0, 4], ![0, 0, 0, 0, 2,
      3]]
    (by decide) (by decide +kernel)

/-- One full block and its multiples, when the prime is at least the number of points. -/
theorem full_block {Q : Type u} [Group Q] {p v : ℕ} [Fact p.Prime]
    (e : Q ≃* Multiplicative (ZMod p)) {K : Set ℕ} (hv : v ∈ K) (hvp : v ≤ p) :
    HasDesign (Fin v) Q K 1 := by
  have hfin : Finite Q := Finite.of_equiv _ e.symm.toEquiv
  refine ⟨Q, hfin, fun _ => Finset.univ,
    fun r i => e.symm (Multiplicative.ofAdd ((e r).toAdd * (i.val : ZMod p))), fun r => ?_,
    fun i j hij x => ?_⟩
  · rwa [Finset.card_univ, Fintype.card_fin]
  · have hne : ((i.val : ZMod p) - (j.val : ZMod p)) ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
      rw [Nat.mod_eq_of_lt (i.2.trans_le hvp), Nat.mod_eq_of_lt (j.2.trans_le hvp)] at h'
      exact hij (Fin.ext h')
    have key : ∀ r : Q, e.symm (Multiplicative.ofAdd ((e r).toAdd * (i.val : ZMod p))) *
        (e.symm (Multiplicative.ofAdd ((e r).toAdd * (j.val : ZMod p))))⁻¹ = x ↔
          (e r).toAdd = (e x).toAdd / ((i.val : ZMod p) - (j.val : ZMod p)) := by
      intro r
      rw [← map_inv, ← map_mul, MulEquiv.symm_apply_eq, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg,
        ← mul_sub, eq_div_iff hne]
      exact Iff.rfl
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨e.symm (Multiplicative.ofAdd ((e x).toAdd /
      ((i.val : ZMod p) - (j.val : ZMod p)))), Finset.mem_univ _, Finset.mem_univ _,
      (key _).2 (by rw [MulEquiv.apply_symm_apply]; rfl)⟩⟩⟩
    rintro ⟨a, a1, a2, a3⟩ ⟨b, b1, b2, b3⟩
    exact Subtype.ext (e.injective (((key a).1 a3).trans ((key b).1 b3).symm))

/-- **Blocks over prime order.** Over a group of prime order there is a design of multiplicity one on
four and on six points with blocks of sizes three, four and six. -/
theorem prime_blocks {Q : Type u} [Group Q] (hQ : (Nat.card Q).Prime) {v : ℕ}
    (hv : v = 4 ∨ v = 6) : HasDesign (Fin v) Q {3, 4, 6} 1 := by
  obtain ⟨p, hp⟩ : ∃ p, Nat.card Q = p := ⟨_, rfl⟩
  rw [hp] at hQ
  have : Fact p.Prime := ⟨hQ⟩
  have hc : IsCyclic Q := isCyclic_of_prime_card hp
  have e : Q ≃* Multiplicative (ZMod p) := by
    refine mulEquivOfCyclicCardEq ?_
    rw [hp, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  by_cases h : v ≤ p
  · exact full_block e (by rcases hv with rfl | rfl <;> simp) h
  have h2 := hQ.two_le
  rcases hv with rfl | rfl
  · have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl
    · exact small_4_2 e
    · exact small_4_3 e
  · have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact small_6_2 e
    · exact small_6_3 e
    · exact absurd hQ (by decide)
    · exact small_6_5 e

end HPT

end
