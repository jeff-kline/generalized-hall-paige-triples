-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Matching

/-! # Passing to full preimages, and twisted transport (Sections 3.1 and 3.4) -/

@[expose] public section

universe u

open scoped Pointwise

namespace HPT

section Preimage

variable {E G : Type u} [Group E] [Group G]

/-- The double cosets of the full preimages are the full preimages of the double cosets. -/
theorem cell_comap (φ : E →* G) (hφ : Function.Surjective φ) (H K : Subgroup G) (x : E) :
    cell (H.comap φ) (K.comap φ) x = φ ⁻¹' cell H K (φ x) := by
  ext g
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨φ h, hh, φ k, hk, by simp only [map_mul]⟩
  · rintro ⟨h, hh, k, hk, hg⟩
    obtain ⟨h', rfl⟩ := hφ h
    refine ⟨h', hh, x⁻¹ * h'⁻¹ * g, ?_, by group⟩
    change φ (x⁻¹ * h'⁻¹ * g) ∈ K
    have : φ (x⁻¹ * h'⁻¹ * g) = k := by
      rw [map_mul, map_mul, map_inv, map_inv, hg]
      group
    rwa [this]

/-- A full preimage has `|ker φ|` times as many elements. -/
theorem card_preimage [Finite E] (φ : E →* G) (hφ : Function.Surjective φ) (X : Set G) :
    Nat.card (φ ⁻¹' X) = Nat.card X * Nat.card φ.ker := by
  have : Finite G := Finite.of_surjective φ hφ
  refine card_eq_mul_of_fiber (fun g : φ ⁻¹' X => (⟨φ g, g.2⟩ : X)) _ ?_
  rintro ⟨x, hx⟩
  obtain ⟨g₀, rfl⟩ := hφ x
  refine Nat.card_congr
    { toFun := fun g => ⟨g₀⁻¹ * g.1.1, ?_⟩
      invFun := fun k => ⟨⟨g₀ * k, ?_⟩, ?_⟩
      left_inv := fun g => Subtype.ext (Subtype.ext (mul_inv_cancel_left g₀ _))
      right_inv := fun k => Subtype.ext (inv_mul_cancel_left g₀ _) }
  · have h : φ g.1.1 = φ g₀ := Subtype.ext_iff.1 g.2
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  · have h : φ k = 1 := k.2
    change φ (g₀ * k) ∈ X
    rwa [map_mul, h, mul_one]
  · have h : φ k = 1 := k.2
    apply Subtype.ext
    change φ (g₀ * k) = φ g₀
    rw [map_mul, h, mul_one]

/-- **Passing to full preimages.** For a surjection `φ` of finite groups, the full preimages of
three cells as in `local_matching` can be filled if the full preimage of `H₃` has a complete
mapping. -/
theorem preimage_matching [Finite E] (φ : E →* G) (hφ : Function.Surjective φ)
    (H₁ H₂ H₃ : Subgroup G)
    (h12 : Nat.card H₁ = Nat.card H₂) (h23 : Nat.card H₂ = Nat.card H₃) (x y : G)
    (hXY : Nat.card (cell H₁ H₂ x) = Nat.card (cell H₂ H₃ y))
    (hXZ : Nat.card (cell H₁ H₂ x) = Nat.card (cell H₁ H₃ (x * y)))
    (hcm : HasCompleteMapping (H₃.comap φ)) :
    Fillable (φ ⁻¹' cell H₁ H₂ x) (φ ⁻¹' cell H₂ H₃ y) (φ ⁻¹' (cell H₁ H₃ (x * y))⁻¹) := by
  obtain ⟨x, rfl⟩ := hφ x
  obtain ⟨y, rfl⟩ := hφ y
  have hs : ∀ H : Subgroup G, Nat.card (H.comap φ) = Nat.card H * Nat.card φ.ker := fun H =>
    card_preimage φ hφ (H : Set G)
  have hinv : φ ⁻¹' (cell H₁ H₃ (φ x * φ y))⁻¹ = (φ ⁻¹' cell H₁ H₃ (φ (x * y)))⁻¹ := by
    ext g
    simp only [Set.mem_preimage, Set.mem_inv, map_inv, map_mul]
  rw [hinv, ← cell_comap φ hφ, ← cell_comap φ hφ, ← cell_comap φ hφ]
  rw [← map_mul] at hXZ
  refine local_matching _ _ _ ?_ ?_ x y ?_ ?_ hcm
  · rw [hs, hs, h12]
  · rw [hs, hs, h23]
  · rw [cell_comap φ hφ, cell_comap φ hφ, card_preimage φ hφ, card_preimage φ hφ, hXY]
  · rw [cell_comap φ hφ, cell_comap φ hφ, card_preimage φ hφ, card_preimage φ hφ, hXZ]

end Preimage

section Twist

variable {G : Type u} [Group G]

/-- If `r₁, r₂` normalize `V`, then `r₁ (V x V) r₂⁻¹ = V (r₁ x r₂⁻¹) V`. -/
theorem mul_mem_cell {V : Subgroup G} {r₁ r₂ x u : G} (h₁ : r₁ ∈ Subgroup.normalizer (V : Set G))
    (h₂ : r₂ ∈ Subgroup.normalizer (V : Set G)) (hu : u ∈ cell V V x) :
    r₁ * u * r₂⁻¹ ∈ cell V V (r₁ * x * r₂⁻¹) := by
  obtain ⟨h, hh, k, hk, rfl⟩ := hu
  exact ⟨r₁ * h * r₁⁻¹, (Subgroup.mem_normalizer_iff.1 h₁ h).1 hh,
    r₂ * k * r₂⁻¹, (Subgroup.mem_normalizer_iff.1 h₂ k).1 hk, by group⟩

/-- **Twisted transport.** Let `R` normalize `V` and let `s` normalize `R`. If `V s V`, `V s V`,
`V s⁻¹ V` have a seed and `a b c = 1` in `R`, then `V a s V`, `V b s V` and `V s⁻¹ c V` have a seed.
The last cell is the inverse of `V c⁻¹ s V`, the cell of the third side read in increasing order. -/
theorem twisted_transport (V R : Subgroup G) (s : G) (hRV : R ≤ Subgroup.normalizer (V : Set G))
    (hs : s ∈ Subgroup.normalizer (R : Set G))
    (hseed : HasSeed (cell V V s) (cell V V s) (cell V V s⁻¹))
    {a b c : G} (ha : a ∈ R) (hb : b ∈ R) (_hc : c ∈ R) (habc : a * b * c = 1) :
    HasSeed (cell V V (a * s)) (cell V V (b * s)) (cell V V (s⁻¹ * c)) := by
  obtain ⟨u, hu, v, hv, w, hw, h⟩ := hseed
  -- the vertex factors are `a`, `1` and `s⁻¹ b⁻¹ s`
  have hr : s⁻¹ * b⁻¹ * s ∈ R := by
    have := (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (R : Set G)).inv_mem hs) b⁻¹).1
      (R.inv_mem hb)
    rwa [inv_inv] at this
  have hc' : c = b⁻¹ * a⁻¹ := by
    rw [← mul_inv_rev]
    exact (inv_eq_of_mul_eq_one_right habc).symm
  refine ⟨a * u * 1⁻¹, ?_, 1 * v * (s⁻¹ * b⁻¹ * s)⁻¹, ?_, s⁻¹ * b⁻¹ * s * w * a⁻¹, ?_, ?_⟩
  · have := mul_mem_cell (hRV ha) (hRV R.one_mem) hu
    simpa only [inv_one, mul_one] using this
  · have := mul_mem_cell (hRV R.one_mem) (hRV hr) hv
    have e : 1 * s * (s⁻¹ * b⁻¹ * s)⁻¹ = b * s := by group
    rwa [e] at this
  · have := mul_mem_cell (hRV hr) (hRV ha) hw
    have e : s⁻¹ * b⁻¹ * s * s⁻¹ * a⁻¹ = s⁻¹ * c := by rw [hc']; group
    rwa [e] at this
  · calc a * u * 1⁻¹ * (1 * v * (s⁻¹ * b⁻¹ * s)⁻¹) * (s⁻¹ * b⁻¹ * s * w * a⁻¹)
        = a * (u * v * w) * a⁻¹ := by group
      _ = 1 := by rw [h]; group

/-- The cells of `twisted_transport` have equal sizes: `V a s V` is a translate of `V s V`. -/
theorem card_cell_twist (V R : Subgroup G) (s : G) (hRV : R ≤ Subgroup.normalizer (V : Set G))
    {a : G} (ha : a ∈ R) : Nat.card (cell V V (a * s)) = Nat.card (cell V V s) := by
  refine (Nat.card_congr ((Equiv.mulLeft a).subtypeEquiv fun u => ?_)).symm
  constructor
  · intro hu
    have := mul_mem_cell (hRV ha) (hRV R.one_mem) hu
    simpa only [inv_one, mul_one, Equiv.coe_mulLeft] using this
  · intro hu
    have := mul_mem_cell (hRV (R.inv_mem ha)) (hRV R.one_mem) hu
    simpa only [inv_one, mul_one, Equiv.coe_mulLeft, inv_mul_cancel_left] using this

/-- The inverse of `H x K` is `K x⁻¹ H`. -/
theorem cell_inv (H K : Subgroup G) (x : G) : (cell H K x)⁻¹ = cell K H x⁻¹ := by
  ext g
  rw [Set.mem_inv]
  constructor
  · rintro ⟨h, hh, k, hk, e⟩
    exact ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, by rw [← inv_inv g, e]; group⟩
  · rintro ⟨k, hk, h, hh, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by group⟩

end Twist

end HPT

end
