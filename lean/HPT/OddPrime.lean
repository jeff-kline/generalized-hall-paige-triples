-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.PrimeBlocks
public import HPT.Composition

/-! # Quotients of odd prime order on five and eight points (Lemma 9, Section 2.4) -/

@[expose] public section

universe u

namespace HPT

/-- Two partial labels are both defined and have difference `x`. -/
def hit {p : ℕ} (a b : Option (ZMod p)) (x : ZMod p) : Bool :=
  match a, b with
  | some a, some b => decide (a - b = x)
  | _, _ => false

/-- Read a design from a family of partial labellings of the points. -/
theorem of_partial {Q : Type u} [Group Q] {p v : ℕ} (e : Q ≃* Multiplicative (ZMod p))
    {ι : Type} [Finite ι] (T : ι → Fin v → Option (ZMod p)) (K : List ℕ)
    (hS : ∀ r, (Finset.univ.filter fun i => (T r i).isSome).card ∈ K)
    (h : ∀ i j, i ≠ j → ∀ x : ZMod p, ∃ r, hit (T r i) (T r j) x = true ∧
      ∀ r', hit (T r' i) (T r' j) x = true → r' = r) :
    HasDesign (Fin v) Q {k | k ∈ K} 1 := by
  refine ⟨ULift ι, inferInstance, fun r => Finset.univ.filter fun i => (T r.down i).isSome,
    fun r i => e.symm (Multiplicative.ofAdd ((T r.down i).getD 0)), fun r => hS r.down,
    fun i j hij x => ?_⟩
  have key : ∀ r, (i ∈ Finset.univ.filter (fun i => (T r i).isSome) ∧
      j ∈ Finset.univ.filter (fun i => (T r i).isSome) ∧
      e.symm (Multiplicative.ofAdd ((T r i).getD 0)) *
        (e.symm (Multiplicative.ofAdd ((T r j).getD 0)))⁻¹ = x) ↔
      hit (T r i) (T r j) (e x).toAdd = true := by
    intro r
    rw [← map_inv, ← map_mul, MulEquiv.symm_apply_eq, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases T r i <;> cases T r j <;> simp [hit]
    exact Iff.rfl
  obtain ⟨r, h1, h2⟩ := h i j hij (e x).toAdd
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨⟨r⟩, (key r).2 h1⟩⟩⟩
  rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩
  have ea := h2 a ((key a).1 ha)
  have eb := h2 b ((key b).1 hb)
  subst ea
  subst eb
  rfl

/-- The five sets of four points out of five, over the group of order three. -/
def five3 : Fin 5 → Fin 5 → Option (ZMod 3) :=
  ![![some 0, some 0, some 0, some 1, none],
    ![some 0, some 2, some 1, none, some 0],
    ![some 0, some 1, none, some 0, some 1],
    ![some 0, none, some 2, some 2, some 2],
    ![none, some 0, some 1, some 0, some 2]]

/-- Translate a partial labelling of `∞, 0, ..., 6` modulo seven. The point `∞` comes first. -/
def shift {α : Type} {m : ℕ} (inf : Fin m → Option α) (B : Fin m → Fin 7 → Option α)
    (r : Fin 7 × Fin m) : Fin 8 → Option α :=
  Fin.cons (inf r.2) fun i => B r.2 (i - r.1)

def eight3 : Fin 7 × Fin 3 → Fin 8 → Option (ZMod 3) :=
  shift ![some 1, none, none]
    ![![some 0, none, none, none, some 1, some 2, none],
      ![none, none, none, some 0, none, some 0, some 0],
      ![some 0, none, some 2, none, none, none, some 1]]

/-- At order five there is one more row, the full set with all labels zero. -/
def eight5 : Option (Fin 7 × Fin 2) → Fin 8 → Option (ZMod 5)
  | none => fun _ => some 0
  | some r => shift ![some 0, none]
    ![![some 1, some 2, some 4, none, some 3, none, none],
      ![some 0, some 4, some 2, none, some 3, none, none]] r

def eight7 : Fin 7 × Fin 6 → Fin 8 → Option (ZMod 7) :=
  shift ![some 0, some 0, none, none, none, none]
    ![![some 0, some 1, some 3, some 2, none, none, none],
      ![some 4, none, some 6, none, some 5, none, none],
      ![some 0, some 0, none, some 4, none, none, none],
      ![some 0, some 5, none, some 5, none, none, none],
      ![some 0, some 4, none, none, some 0, none, none],
      ![some 0, some 3, none, some 1, none, none, none]]

theorem design_five3 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 3)) :
    HasDesign (Fin 5) Q {k | k ∈ [4]} 1 :=
  of_partial e five3 _ (by decide) (by decide +kernel)

theorem design_eight3 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 3)) :
    HasDesign (Fin 8) Q {k | k ∈ [3, 4]} 1 :=
  of_partial e eight3 _ (by decide +kernel) (by decide +kernel)

theorem design_eight5 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 5)) :
    HasDesign (Fin 8) Q {k | k ∈ [4, 5, 8]} 1 :=
  of_partial e eight5 _ (by decide +kernel) (by decide +kernel)

theorem design_eight7 {Q : Type u} [Group Q] (e : Q ≃* Multiplicative (ZMod 7)) :
    HasDesign (Fin 8) Q {k | k ∈ [3, 4, 5]} 1 :=
  of_partial e eight7 _ (by decide +kernel) (by decide +kernel)

/-- **Quotients of odd prime order.** Let `N` be a normal subgroup of odd prime index `p`. If `F_3`
and `F_4` hold for `N`, and for `p ≠ 3` also `F_5` and `F_8`, then `F_5` and `F_8` hold for `G`. -/
theorem odd_prime_quotient {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hp : N.index.Prime) (hodd : N.index ≠ 2) (h3 : F 3 N) (h4 : F 4 N)
    (h58 : N.index ≠ 3 → F 5 N ∧ F 8 N) : F 5 G ∧ F 8 G := by
  obtain ⟨p, hpe⟩ : ∃ p, N.index = p := ⟨_, rfl⟩
  rw [hpe] at hp hodd h58
  have hf : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (G ⧸ N) = p := by rw [← Subgroup.index_eq_card, hpe]
  have hcy : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hc
  have e : (G ⧸ N) ≃* Multiplicative (ZMod p) := by
    refine mulEquivOfCyclicCardEq ?_
    rw [hc, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have full : ∀ v, v ≤ p → F v N → F v G := fun v hv hN =>
    normal_composition N (full_block (K := {v}) e rfl hv) fun k hk => by
      rw [Set.mem_singleton_iff] at hk
      rwa [hk]
  have h2 := hp.two_le
  by_cases h : p = 3
  · subst h
    refine ⟨normal_composition N (design_five3 e) fun k hk => ?_,
      normal_composition N (design_eight3 e) fun k hk => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hk
      rwa [hk]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hk
      rcases hk with rfl | rfl <;> assumption
  obtain ⟨h5, h8⟩ := h58 h
  have h4' : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  have h6' : p ≠ 6 := by
    rintro rfl
    exact absurd hp (by decide)
  refine ⟨full 5 (by omega) h5, ?_⟩
  have : p = 5 ∨ p = 7 ∨ 8 ≤ p := by omega
  rcases this with rfl | rfl | h
  · refine normal_composition N (design_eight5 e) fun k hk => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  · refine normal_composition N (design_eight7 e) fun k hk => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  · exact full 8 h h8

end HPT

end
