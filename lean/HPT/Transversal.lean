-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions

/-! # Simultaneous transversals, from Hall's marriage theorem (used in the local matching lemma) -/

@[expose] public section

namespace HPT

theorem card_eq_mul_of_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) (k : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} = k) : Nat.card α = Nat.card β * k := by
  have := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp [h]

/-- Two partitions of a finite set into parts of the same size `k` have a common transversal. The
partitions are the fibres of `p` and `q`. -/
theorem exists_common_transversal {α A B : Type*} [Finite α] (p : α → A) (q : α → B) (k : ℕ)
    (hk : 0 < k) (hp : ∀ x, Nat.card {x' // p x' = p x} = k)
    (hq : ∀ x, Nat.card {x' // q x' = q x} = k) :
    ∃ T : Set α, (∀ x, ∃ t ∈ T, p t = p x) ∧ Set.InjOn p T ∧
      (∀ x, ∃ t ∈ T, q t = q x) ∧ Set.InjOn q T ∧ Nat.card T * k = Nat.card α := by
  classical
  have := Fintype.ofFinite α
  have hp' : ∀ x, (Finset.univ.filter fun x' => p x' = p x).card = k := fun x => by
    rw [← hp x, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hq' : ∀ x, (Finset.univ.filter fun x' => q x' = q x).card = k := fun x => by
    rw [← hq x, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let t : Set.range p → Finset B := fun a => (Finset.univ.filter fun x => p x = a).image q
  have hall : ∀ s : Finset (Set.range p), s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset α := Finset.univ.filter fun x => (⟨p x, x, rfl⟩ : Set.range p) ∈ s
    have h1 : k * s.card ≤ U.card := by
      have hs : U.image (fun x => (⟨p x, x, rfl⟩ : Set.range p)) = s := by
        ext ⟨a, x, rfl⟩
        simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
      conv_lhs => rw [← hs]
      refine Finset.mul_card_image_le_card _ _ fun a ha => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      rw [← hp' x]
      refine Finset.card_le_card fun y hy => ?_
      have hy' : p y = p x := (Finset.mem_filter.1 hy).2
      have e : (⟨p y, y, rfl⟩ : Set.range p) = ⟨p x, x, rfl⟩ := Subtype.ext hy'
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e⟩
      rw [e]
      exact (Finset.mem_filter.1 hx).2
    have h2 : U.card ≤ k * (s.biUnion t).card := by
      have hs : U.image q ⊆ s.biUnion t := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        exact Finset.mem_biUnion.2 ⟨⟨p x, x, rfl⟩, (Finset.mem_filter.1 hx).2,
          Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)⟩
      refine (Finset.card_le_mul_card_image (f := q) U k fun b hb => ?_).trans
        (Nat.mul_le_mul_left _ (Finset.card_le_card hs))
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      rw [← hq' x]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    exact Nat.le_of_mul_le_mul_left (h1.trans h2) hk
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hr : ∀ a : Set.range p, ∃ x, p x = a ∧ q x = f a := by
    intro a
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (hft a)
    exact ⟨x, (Finset.mem_filter.1 hx).2, e⟩
  choose r hrp hrq using hr
  have hrinj : Function.Injective r := fun a b h => Subtype.ext (by rw [← hrp a, ← hrp b, h])
  have cA : Nat.card α = Nat.card (Set.range p) * k :=
    card_eq_mul_of_fiber (fun x => (⟨p x, x, rfl⟩ : Set.range p)) k (by
      rintro ⟨_, x, rfl⟩
      exact (Nat.card_congr (Equiv.subtypeEquivRight fun y => Subtype.ext_iff)).trans (hp x))
  have cB : Nat.card α = Nat.card (Set.range q) * k :=
    card_eq_mul_of_fiber (fun x => (⟨q x, x, rfl⟩ : Set.range q)) k (by
      rintro ⟨_, x, rfl⟩
      exact (Nat.card_congr (Equiv.subtypeEquivRight fun y => Subtype.ext_iff)).trans (hq x))
  have hc : Nat.card (Set.range q) ≤ Nat.card (Set.range p) :=
    Nat.le_of_mul_le_mul_right (cB.symm.trans cA).le hk
  let f' : Set.range p → Set.range q := fun a => ⟨f a, r a, hrq a⟩
  have hf' : Function.Bijective f' :=
    Function.Injective.bijective_of_nat_card_le (fun a b h => hf (Subtype.ext_iff.1 h)) hc
  refine ⟨Set.range r, fun x => ⟨_, ⟨⟨p x, x, rfl⟩, rfl⟩, hrp _⟩, ?_, fun x => ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [hrp, hrp] at h
    rw [Subtype.ext h]
  · obtain ⟨a, ha⟩ := hf'.2 ⟨q x, x, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (hrq a).trans (Subtype.ext_iff.1 ha)⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [hrq, hrq] at h
    rw [hf h]
  · rw [cA, Nat.card_congr (Equiv.ofInjective r hrinj).symm]

end HPT

end
