-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions

/-! # The central lift on four points (Lemma 4, Section 2.2) -/

@[expose] public section

universe u

namespace HPT

variable {G : Type u} [Group G]

/-- Two lists that together contain every element of `G` once, when both are transversals of the
central subgroup `{1, s}` and equal cosets carry opposite lifts. -/
theorem card_two_lists {Q : Type u} (s : G) (hs2 : s * s = 1) (hs1 : s ≠ 1) (ρ : G → Q)
    (hρ : ∀ x y, ρ x = ρ y ↔ x = y ∨ x = s * y) (α β : Q → G)
    (hα : Function.Bijective (ρ ∘ α)) (hβ : Function.Bijective (ρ ∘ β))
    (hαβ : ∀ p q, ρ (α p) = ρ (β q) → β q = s * α p) (x : G) :
    (∃! q, α q = x) ∧ (¬ ∃ q, β q = x) ∨ (¬ ∃ q, α q = x) ∧ (∃! q, β q = x) := by
  have iα : Function.Injective α := fun a b h => hα.1 (congrArg ρ h)
  have iβ : Function.Injective β := fun a b h => hβ.1 (congrArg ρ h)
  obtain ⟨p, hp⟩ := hα.2 (ρ x)
  obtain ⟨q, hq⟩ := hβ.2 (ρ x)
  have hpq : β q = s * α p := hαβ p q (hp.trans hq.symm)
  have hne : ∀ y : G, y ≠ s * y := fun y h => hs1 (right_eq_mul.1 h)
  have hex : ∀ p' q', α p' = x → β q' = x → False := by
    intro p' q' h h'
    have := hαβ p' q' (by rw [h, h'])
    rw [h, h'] at this
    exact hne x this
  rcases (hρ _ _).1 hp with h | h
  · exact Or.inl ⟨⟨p, h, fun p' h' => iα (h'.trans h.symm)⟩, fun ⟨q', h'⟩ => hex p q' h h'⟩
  · have h' : β q = x := by
      rw [hpq, h, ← mul_assoc, hs2, one_mul]
    exact Or.inr ⟨fun ⟨p', h''⟩ => hex p' q h'' h', ⟨q, h', fun q' h'' => iβ (h''.trans h'.symm)⟩⟩

/-- **Central lift on four points.** Let `s` be a central involution of a finite group `G`. If the
quotient of `G` by `{1, s}` has a complete mapping, then `F_4(G)` holds. -/
theorem central_lift_four [Finite G] (s : G) (hs1 : s ≠ 1) (hs2 : s * s = 1)
    (hsc : ∀ x, s * x = x * s) [(Subgroup.zpowers s).Normal]
    (hcm : HasCompleteMapping (G ⧸ Subgroup.zpowers s)) : F 4 G := by
  classical
  obtain ⟨f, hf, hf'⟩ := hcm
  let Q := G ⧸ Subgroup.zpowers s
  let ρ : G → Q := fun x => (x : Q)
  let σ : Q → G := Quotient.out
  have hσ : ∀ q, ρ (σ q) = q := fun q => QuotientGroup.out_eq' q
  have hmem : ∀ x, x ∈ Subgroup.zpowers s ↔ x = 1 ∨ x = s := by
    intro x
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : s ^ (2 : ℤ) = 1 := by rw [zpow_two, hs2]
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left
        change s ^ (2 * m) = 1
        rw [zpow_mul, h2, one_zpow]
      · right
        change s ^ (2 * m + 1) = s
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hρ : ∀ x y, ρ x = ρ y ↔ x = y ∨ x = s * y := by
    intro x y
    change (x : Q) = (y : Q) ↔ _
    rw [QuotientGroup.eq, hmem]
    refine or_congr ?_ ?_
    · rw [inv_mul_eq_one]
    · rw [inv_mul_eq_iff_eq_mul]
      constructor
      · intro h
        rw [h, ← hsc, ← mul_assoc, hs2, one_mul]
      · intro h
        rw [h, ← hsc, ← mul_assoc, hs2, one_mul]
  have hρs : ∀ x, ρ (s * x) = ρ x := fun x => (hρ _ _).2 (Or.inr rfl)
  have hρm : ∀ x y, ρ (x * y) = ρ x * ρ y := fun x y => rfl
  have hρi : ∀ x, ρ x⁻¹ = (ρ x)⁻¹ := fun x => rfl
  have hs' : ∀ x, x * s⁻¹ = s * x := fun x => by rw [hsinv, hsc]
  -- the lists of the paper: `z y⁻¹` and `u⁻¹ w` are transversals
  let y : Q → G := fun q => σ (q⁻¹ * f q)
  let z : Q → G := fun q => σ (f q)
  let u : Q → G := fun q => s * σ q
  let w : Q → G := fun q => s * σ (f q)
  -- row `(c, q)` is on the three points other than `c`
  let lab : Fin 4 → Q → Fin 4 → G := fun c q =>
    ![![1, 1, (u q)⁻¹, (s * w q)⁻¹], ![1, 1, (u q)⁻¹, (w q)⁻¹], ![z q, s * y q, 1, 1],
      ![z q, y q, 1, 1]] c
  let good : Fin 4 → Fin 4 → Prop := fun i j => ∀ x : G, ∃! r : Fin 4 × Q,
    i ≠ r.1 ∧ j ≠ r.1 ∧ lab r.1 r.2 i * (lab r.1 r.2 j)⁻¹ = x
  have symm : ∀ i j, good i j → good j i := by
    intro i j h x
    obtain ⟨r, ⟨h1, h2, h3⟩, h4⟩ := h x⁻¹
    refine ⟨r, ⟨h2, h1, ?_⟩, fun r' ⟨h1', h2', h3'⟩ => h4 r' ⟨h2', h1', ?_⟩⟩
    · rw [← inv_inv x, ← h3]
      group
    · rw [← h3']
      group
  have mk : ∀ (i j c d : Fin 4) (α β : Q → G) (γ δ : Q → Q), c ≠ d →
      (∀ e, (i ≠ e ∧ j ≠ e) ↔ (e = c ∨ e = d)) →
      (∀ q, lab c q i * (lab c q j)⁻¹ = α q) → (∀ q, lab d q i * (lab d q j)⁻¹ = β q) →
      Function.Bijective γ → Function.Bijective δ →
      (∀ q, ρ (α q) = γ q) → (∀ q, ρ (β q) = δ q) →
      (∀ p q, γ p = δ q → β q = s * α p) → good i j := by
    intro i j c d α β γ δ hcd he hα hβ hγ hδ hαγ hβδ hαβ x
    have key := card_two_lists s hs2 hs1 ρ hρ α β
      (by rwa [show ρ ∘ α = γ from funext hαγ]) (by rwa [show ρ ∘ β = δ from funext hβδ])
      (fun p q h => hαβ p q (by rw [← hαγ, ← hβδ, h])) x
    rcases key with ⟨⟨q, hq, hu⟩, hn⟩ | ⟨hn, ⟨q, hq, hu⟩⟩
    · refine ⟨(c, q), ⟨((he c).2 (Or.inl rfl)).1, ((he c).2 (Or.inl rfl)).2, (hα q).trans hq⟩, ?_⟩
      rintro ⟨e, q'⟩ ⟨h1, h2, h3⟩
      rcases (he e).1 ⟨h1, h2⟩ with h | h
      · change e = c at h
        subst h
        rw [hu q' ((hα q').symm.trans h3)]
      · change e = d at h
        subst h
        exact absurd ⟨q', (hβ q').symm.trans h3⟩ hn
    · refine ⟨(d, q), ⟨((he d).2 (Or.inr rfl)).1, ((he d).2 (Or.inr rfl)).2, (hβ q).trans hq⟩, ?_⟩
      rintro ⟨e, q'⟩ ⟨h1, h2, h3⟩
      rcases (he e).1 ⟨h1, h2⟩ with h | h
      · change e = c at h
        subst h
        exact absurd ⟨q', (hα q').symm.trans h3⟩ hn
      · change e = d at h
        subst h
        rw [hu q' ((hβ q').symm.trans h3)]
  have hid : Function.Bijective (fun q : Q => q) := Function.bijective_id
  have g01 : good 0 1 := by
    refine mk 0 1 3 2 (fun q => z q * (y q)⁻¹) (fun q => s * (z q * (y q)⁻¹)) _ _ (by decide)
      (by decide) (fun q => rfl) (fun q => ?_) hid hid (fun q => ?_) (fun q => ?_) ?_
    · change z q * (s * y q)⁻¹ = _
      rw [mul_inv_rev, ← mul_assoc, hs']
    · rw [hρm, hρi, hσ, hσ]
      group
    · rw [hρs, hρm, hρi, hσ, hσ]
      group
    · rintro p q rfl
      rfl
  have g23 : good 2 3 := by
    refine mk 2 3 1 0 (fun q => (u q)⁻¹ * w q) (fun q => s * ((u q)⁻¹ * w q)) _ _ (by decide)
      (by decide) (fun q => ?_) (fun q => ?_) hf' hf' (fun q => ?_) (fun q => ?_) ?_
    · change (u q)⁻¹ * (w q)⁻¹⁻¹ = _
      rw [inv_inv]
    · change (u q)⁻¹ * (s * w q)⁻¹⁻¹ = _
      rw [inv_inv, ← mul_assoc, ← hsc, mul_assoc]
    · rw [hρm, hρi, hρs, hρs, hσ, hσ]
    · rw [hρs, hρm, hρi, hρs, hρs, hσ, hσ]
    · intro p q h
      rw [hf'.1 h]
  have g02 : good 0 2 := by
    refine mk 0 2 3 1 z u f _ (by decide) (by decide) (fun q => ?_) (fun q => ?_) hf hid
      (fun q => hσ _) (fun q => (hρs _).trans (hσ _)) ?_
    · change z q * 1⁻¹ = _
      rw [inv_one, mul_one]
    · change 1 * (u q)⁻¹⁻¹ = _
      rw [inv_inv, one_mul]
    · rintro p q rfl
      rfl
  have g03 : good 0 3 := by
    refine mk 0 3 2 1 z w f f (by decide) (by decide) (fun q => ?_) (fun q => ?_) hf hf
      (fun q => hσ _) (fun q => (hρs _).trans (hσ _)) ?_
    · change z q * 1⁻¹ = _
      rw [inv_one, mul_one]
    · change 1 * (w q)⁻¹⁻¹ = _
      rw [inv_inv, one_mul]
    · intro p q h
      rw [hf.1 h]
  have g12 : good 1 2 := by
    refine mk 1 2 3 0 y u _ _ (by decide) (by decide) (fun q => ?_) (fun q => ?_) hf' hid
      (fun q => hσ _) (fun q => (hρs _).trans (hσ _)) ?_
    · change y q * 1⁻¹ = _
      rw [inv_one, mul_one]
    · change 1 * (u q)⁻¹⁻¹ = _
      rw [inv_inv, one_mul]
    · rintro p q rfl
      rfl
  have g13 : good 1 3 := by
    refine mk 1 3 2 0 (fun q => s * y q) (fun q => s * w q) _ f (by decide) (by decide)
      (fun q => ?_) (fun q => ?_) hf' hf (fun q => (hρs _).trans (hσ _))
      (fun q => (hρs _).trans ((hρs _).trans (hσ _))) ?_
    · change s * y q * 1⁻¹ = _
      rw [inv_one, mul_one]
    · change 1 * (s * w q)⁻¹⁻¹ = _
      rw [inv_inv, one_mul]
    · intro p q h
      change s * (s * σ (f q)) = s * (s * σ (p⁻¹ * f p))
      rw [← h]
  have all : ∀ i j : Fin 4, i ≠ j → good i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact g01
      | exact g02
      | exact g03
      | exact g12
      | exact g13
      | exact g23
      | exact symm _ _ g01
      | exact symm _ _ g02
      | exact symm _ _ g03
      | exact symm _ _ g12
      | exact symm _ _ g13
      | exact symm _ _ g23
  refine ⟨ULift (Fin 4) × Q, inferInstance, fun r => Finset.univ.erase r.1.down,
    fun r => lab r.1.down r.2, fun r => ?_, fun i j hij x => ?_⟩
  · rw [Set.mem_singleton_iff, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  · obtain ⟨⟨c, q⟩, ⟨h1, h2, h3⟩, h4⟩ := all i j hij x
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨(⟨c⟩, q), Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩,
      Finset.mem_erase.2 ⟨h2, Finset.mem_univ _⟩, h3⟩⟩⟩
    have hu : ∀ r : ULift (Fin 4) × Q, i ∈ Finset.univ.erase r.1.down →
        j ∈ Finset.univ.erase r.1.down →
        lab r.1.down r.2 i * (lab r.1.down r.2 j)⁻¹ = x → r = (⟨c⟩, q) := by
      rintro ⟨⟨c'⟩, q'⟩ h1' h2' h3'
      have := h4 (c', q') ⟨(Finset.mem_erase.1 h1').1, (Finset.mem_erase.1 h2').1, h3'⟩
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
    rintro ⟨r, hr1, hr2, hr3⟩ ⟨r', hr1', hr2', hr3'⟩
    exact Subtype.ext ((hu r hr1 hr2 hr3).trans (hu r' hr1' hr2' hr3').symm)

end HPT

end
