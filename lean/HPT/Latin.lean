-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Preimage

/-! # Filling cells with free coordinates by a Latin square (Section 3.1) -/

@[expose] public section

universe u

open scoped Pointwise

namespace HPT

variable {G : Type u} [Group G]

/-- The two coordinates of the double coset `H x K` are free: `h x k` determines `h` and `k`. -/
def FreeCell (H K : Subgroup G) (x : G) : Prop := ∀ h ∈ H, x⁻¹ * h * x ∈ K → h = 1

/-- Every bijective list of coordinate pairs lists a free cell once. -/
theorem FreeCell.bijOn {H K : Subgroup G} {x : G} (hx : FreeCell H K x) {ι : Type u}
    (σ : ι → H × K) (hσ : Function.Bijective σ) :
    Set.BijOn (fun i => ((σ i).1 : G) * x * ((σ i).2 : G)⁻¹) Set.univ (cell H K x) := by
  refine ⟨fun i _ => ⟨_, (σ i).1.2, _, K.inv_mem (σ i).2.2, rfl⟩, fun i _ i' _ h => ?_, ?_⟩
  · have h : ((σ i).1 : G) * x * ((σ i).2 : G)⁻¹ = ((σ i').1 : G) * x * ((σ i').2 : G)⁻¹ := h
    have h1 : x⁻¹ * (((σ i').1 : G)⁻¹ * ((σ i).1 : G)) * x = ((σ i').2 : G)⁻¹ * ((σ i).2 : G) := by
      have : ((σ i).1 : G) = ((σ i').1 : G) * x * ((σ i').2 : G)⁻¹ * ((σ i).2 : G) * x⁻¹ := by
        rw [← h]
        group
      rw [this]
      group
    have h2 := hx _ (H.mul_mem (H.inv_mem (σ i').1.2) (σ i).1.2)
      (h1 ▸ K.mul_mem (K.inv_mem (σ i').2.2) (σ i).2.2)
    rw [h2, mul_one, inv_mul_cancel] at h1
    exact hσ.1 (Prod.ext (Subtype.ext (inv_mul_eq_one.1 h2).symm)
      (Subtype.ext (inv_mul_eq_one.1 h1.symm).symm))
  · rintro _ ⟨h, hh, k, hk, rfl⟩
    obtain ⟨i, hi⟩ := hσ.2 (⟨h, hh⟩, ⟨k⁻¹, K.inv_mem hk⟩)
    refine ⟨i, trivial, ?_⟩
    change ((σ i).1 : G) * x * ((σ i).2 : G)⁻¹ = _
    rw [hi, inv_inv]

/-- **Latin squares of vertex shifts.** Three free cells with a seed, for subgroups of equal finite
order at the three vertices, have a filling. -/
theorem latin_filling (H₁ H₂ H₃ : Subgroup G) [Finite H₁] [Finite H₂] [Finite H₃]
    (h12 : Nat.card H₁ = Nat.card H₂) (h13 : Nat.card H₁ = Nat.card H₃) {x y z : G}
    (hx : FreeCell H₁ H₂ x) (hy : FreeCell H₂ H₃ y) (hz : FreeCell H₃ H₁ z)
    (hxyz : x * y * z = 1) :
    Fillable (cell H₁ H₂ x) (cell H₂ H₃ y) (cell H₃ H₁ z) := by
  let e₂ : H₁ ≃ H₂ := (Finite.equivFinOfCardEq h12).trans (Finite.equivFin H₂).symm
  let e₃ : H₁ ≃ H₃ := (Finite.equivFinOfCardEq h13).trans (Finite.equivFin H₃).symm
  refine ⟨H₁ × H₁, _, _, _, hx.bijOn (fun p => (p.1, e₂ p.2)) ?_,
    hy.bijOn (fun p => (e₂ p.2, e₃ (p.1 * p.2))) ?_, hz.bijOn (fun p => (e₃ (p.1 * p.2), p.1)) ?_,
    fun p => ?_⟩
  · refine ⟨fun p q h => ?_, fun ⟨a, b⟩ => ⟨(a, e₂.symm b), by simp⟩⟩
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · refine ⟨fun p q h => ?_, fun ⟨b, c⟩ => ⟨(e₃.symm c * (e₂.symm b)⁻¹, e₂.symm b), by simp⟩⟩
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext (mul_right_cancel (h.1 ▸ h.2)) h.1
  · refine ⟨fun p q h => ?_, fun ⟨c, a⟩ => ⟨(a, a⁻¹ * e₃.symm c), by simp⟩⟩
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.2 (mul_left_cancel (h.2 ▸ h.1))
  · have : ∀ a b c : G, a * x * b⁻¹ * (b * y * c⁻¹) * (c * z * a⁻¹) = a * (x * y * z) * a⁻¹ := by
      intro a b c
      group
    rw [this, hxyz]
    group

/-- A homomorphism that is injective on the three sets carries a filling to a filling. -/
theorem Fillable.map {G' : Type u} [Group G'] (φ : G →* G') {X Y Z : Set G} (h : Fillable X Y Z)
    (hX : Set.InjOn φ X) (hY : Set.InjOn φ Y) (hZ : Set.InjOn φ Z) :
    Fillable (φ '' X) (φ '' Y) (φ '' Z) := by
  obtain ⟨ι, a, b, c, ha, hb, hc, habc⟩ := h
  exact ⟨ι, φ ∘ a, φ ∘ b, φ ∘ c, hX.bijOn_image.comp ha, hY.bijOn_image.comp hb,
    hZ.bijOn_image.comp hc, fun r => by
      change φ (a r) * φ (b r) * φ (c r) = 1
      rw [← map_mul, ← map_mul, habc, map_one]⟩

theorem image_cell {G' : Type u} [Group G'] (φ : G →* G') (H K : Subgroup G) (x : G) :
    φ '' cell H K x = cell (H.map φ) (K.map φ) (φ x) := by
  ext g
  constructor
  · rintro ⟨_, ⟨h, hh, k, hk, rfl⟩, rfl⟩
    exact ⟨φ h, ⟨h, hh, rfl⟩, φ k, ⟨k, hk, rfl⟩, by rw [map_mul, map_mul]⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨h * x * k, ⟨h, hh, k, hk, rfl⟩, by rw [map_mul, map_mul]⟩

end HPT

end
