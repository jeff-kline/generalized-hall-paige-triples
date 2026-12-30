-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Structure

/-! # The components of a perfect central extension of a power (Lemma 19) -/

@[expose] public section

universe u

open scoped commutatorElement

namespace HPT

/-- Commutators do not see central factors. -/
theorem commutator_mul_central {L : Type*} [Group L] {l m c b : L} (hc : c ∈ Subgroup.center L)
    (hb : b ∈ Subgroup.center L) : ⁅l * c, m * b⁆ = ⁅l, m⁆ := by
  have hc' := Subgroup.mem_center_iff.1 hc
  have hb' := Subgroup.mem_center_iff.1 hb
  have h1 : l * c * (m * b) = l * m * (c * b) := by
    rw [mul_assoc l c, ← mul_assoc c m, ← hc' m]
    group
  have h2 : m * b * (l * c) = m * l * (c * b) := by
    rw [mul_assoc m b, ← mul_assoc b l, ← hb' l, mul_assoc l b, hc' b]
    group
  rw [commutatorElement_def, commutatorElement_def, mul_assoc _ (l * c)⁻¹, ← mul_inv_rev, h1, h2]
  group

/-- If the elements of `B` are products of elements of `C ≤ B` and central elements, the two derived
subgroups agree. -/
theorem commutator_eq_of_central {L : Type*} [Group L] {B C : Subgroup L} (hCB : C ≤ B)
    (h : ∀ x ∈ B, ∃ c ∈ C, c⁻¹ * x ∈ Subgroup.center L) : ⁅B, B⁆ = ⁅C, C⁆ := by
  refine le_antisymm (Subgroup.commutator_le.2 fun x hx y hy => ?_) (Subgroup.commutator_mono hCB hCB)
  obtain ⟨c, hc, hcx⟩ := h x hx
  obtain ⟨b, hb, hby⟩ := h y hy
  have h1 := commutator_mul_central (l := c) (m := b) hcx hby
  rw [mul_inv_cancel_left, mul_inv_cancel_left] at h1
  rw [h1]
  exact Subgroup.commutator_mem_commutator hc hb

/-- **Components (Lemma 19).** Let `L` be a perfect group with a homomorphism onto `S ^ d`, with central
kernel, where `S` is a nonabelian simple group. The preimages of the simple factors have derived groups
`C i` that are perfect, commute with each other, generate `L`, and are mapped onto the factors. -/
theorem exists_components {L S : Type*} [Group L] [Group S] {d : ℕ} (hS : IsSimpleGroup S)
    (hna : ∃ a b : S, a * b ≠ b * a) (π : L →* (Fin d → S)) (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 1 → x ∈ Subgroup.center L) (hperf : commutator L = ⊤) :
    ∃ C : Fin d → Subgroup L, (∀ i, ⁅C i, C i⁆ = C i) ∧
      (∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x * y = y * x) ∧ (⨆ i, C i) = ⊤ ∧
      ∀ i, (C i).map π = (MonoidHom.mulSingle (fun _ : Fin d => S) i).range := by
  classical
  let j : Fin d → S →* (Fin d → S) := fun i => MonoidHom.mulSingle (fun _ => S) i
  have hSp : commutator S = ⊤ := by
    refine ((inferInstance : (commutator S).Normal).eq_bot_or_eq_top).resolve_left fun h => ?_
    obtain ⟨a, b, hab⟩ := hna
    have h1 : ⁅a, b⁆ ∈ commutator S := Subgroup.commutator_mem_commutator trivial trivial
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact hab h1
  have hAp : ∀ i, ⁅(j i).range, (j i).range⁆ = (j i).range := by
    intro i
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hSp]
  let B : Fin d → Subgroup L := fun i => (j i).range.comap π
  let C : Fin d → Subgroup L := fun i => ⁅B i, B i⁆
  have hCB : ∀ i, C i ≤ B i := fun i => Subgroup.commutator_le.2 fun x hx y hy => by
    rw [commutatorElement_def]
    exact (B i).mul_mem ((B i).mul_mem ((B i).mul_mem hx hy) ((B i).inv_mem hx)) ((B i).inv_mem hy)
  have hCm : ∀ i, (C i).map π = (j i).range := by
    intro i
    rw [Subgroup.map_commutator, Subgroup.map_comap_eq_self_of_surjective hπ, hAp]
  have hcen : ∀ (M : Subgroup L) x, π x ∈ M.map π → ∃ c ∈ M, c⁻¹ * x ∈ Subgroup.center L := by
    rintro M x ⟨c, hc, h⟩
    exact ⟨c, hc, hker _ (by rw [map_mul, map_inv, h, inv_mul_cancel])⟩
  have hCp : ∀ i, ⁅C i, C i⁆ = C i := fun i =>
    (commutator_eq_of_central (hCB i) fun x hx => hcen _ x (by rw [hCm]; exact hx)).symm
  refine ⟨C, hCp, fun i i' hii x hx y hy => ?_, ?_, hCm⟩
  · have h1 : ⁅B i, B i'⁆ ≤ Subgroup.center L := by
      refine Subgroup.commutator_le.2 fun x hx y hy => hker _ ?_
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      rw [map_commutatorElement, ← hs, ← ht, commutatorElement_eq_one_iff_mul_comm]
      exact Pi.mulSingle_commute (f := fun _ => S) hii s t
    have h2 : ∀ M N K : Subgroup L, ⁅M, N⁆ ≤ Subgroup.center L → ⁅⁅M, N⁆, K⁆ = ⊥ := by
      intro M N K h
      refine le_bot_iff.1 (Subgroup.commutator_le.2 fun x hx y _ => ?_)
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.1 (h hx) y).symm
    have h3 : ⁅⁅B i, B i⁆, B i'⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate
      (h2 _ _ _ h1) (h2 _ _ _ (by rw [Subgroup.commutator_comm]; exact h1))
    have h4 : ⁅x, y⁆ ∈ ⁅⁅B i, B i⁆, B i'⁆ := Subgroup.commutator_mem_commutator hx (hCB i' hy)
    rw [h3, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h4
    exact h4
  · have h1 : (⨆ i, C i).map π = ⊤ := by
      rw [Subgroup.map_iSup, eq_top_iff]
      intro y _
      refine Subgroup.pi_mem_of_mulSingle_mem y fun i => ?_
      refine le_iSup (fun i => (C i).map π) i ?_
      rw [hCm]
      exact ⟨y i, rfl⟩
    have h2 := commutator_eq_of_central (B := ⊤) (C := ⨆ i, C i) le_top fun x _ =>
      hcen _ x (h1 ▸ Subgroup.mem_top _)
    rw [← commutator_def, hperf] at h2
    refine top_le_iff.1 (h2.le.trans (Subgroup.commutator_le.2 fun x hx y hy => ?_))
    rw [commutatorElement_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hy) (Subgroup.inv_mem _ hx))
      (Subgroup.inv_mem _ hy)

/-- **The action on the components (Lemma 19).** In the setting of Proposition 13, two elements of `G`
have the same image in `G ⧸ L` and act in the same way on `L` modulo `D` exactly when they agree modulo
`L ⊓ D`. So `G ⧸ (L ⊓ D)` embeds in the product of `G ⧸ L` and the automorphism group of
`L ⧸ (L ⊓ D)`. -/
theorem Shape.injective {G : Type u} [Group G] {D L : Subgroup G} (h : Shape G D L) {x y : G} :
    (x⁻¹ * y ∈ L ∧ ∀ l ∈ L, (x * l * x⁻¹)⁻¹ * (y * l * y⁻¹) ∈ D) ↔ x⁻¹ * y ∈ L ⊓ D := by
  have := h.normal_D
  constructor
  · rintro ⟨hxy, hc⟩
    refine ⟨hxy, h.faithful _ fun l hl => ?_⟩
    have h1 := this.conj_mem _ (hc l hl) (l * x⁻¹)
    have h2 : l * x⁻¹ * ((x * l * x⁻¹)⁻¹ * (y * l * y⁻¹)) * (l * x⁻¹)⁻¹ =
        x⁻¹ * y * l * (x⁻¹ * y)⁻¹ * l⁻¹ := by group
    rwa [h2] at h1
  · rintro ⟨hL, hD⟩
    refine ⟨hL, fun l hl => ?_⟩
    have h1 := h.centralizes l hl _ hD
    have h2 : (x * l * x⁻¹)⁻¹ * (y * l * y⁻¹) = x * l⁻¹ * (x⁻¹ * y * l) * y⁻¹ := by group
    have h3 : x * l⁻¹ * (l * (x⁻¹ * y)) * y⁻¹ = 1 := by group
    rw [h2, ← h1, h3]
    exact D.one_mem

end HPT

end
