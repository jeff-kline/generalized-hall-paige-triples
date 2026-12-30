-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Latin
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! # The exterior cells of the projective line (Lemma 27, Section 4.2) -/

@[expose] public section

universe u

open Matrix

namespace HPT.Line

variable {k : Type u} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k

/-- The matrix with rows `(a, b)` and `(c, d)`. -/
def mk (a b c d : k) (h : a * d - b * c = 1) : SL₂ :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, h]⟩

theorem det_eq (g : SL₂) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem mul00 (g h : SL₂) : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mul01 (g h : SL₂) : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mul10 (g h : SL₂) : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mul11 (g h : SL₂) : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem inv00 (g : SL₂) : (g⁻¹).1 0 0 = g.1 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem inv01 (g : SL₂) : (g⁻¹).1 0 1 = -g.1 0 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem inv10 (g : SL₂) : (g⁻¹).1 1 0 = -g.1 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem inv11 (g : SL₂) : (g⁻¹).1 1 1 = g.1 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem ext4 {g h : SL₂} (h0 : g.1 0 0 = h.1 0 0) (h1 : g.1 0 1 = h.1 0 1)
    (h2 : g.1 1 0 = h.1 1 0) (h3 : g.1 1 1 = h.1 1 1) : g = h := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

variable (k) in
/-- The upper unitriangular group `U`. -/
def U : Subgroup SL₂ where
  carrier := {g | g.1 0 0 = 1 ∧ g.1 1 0 = 0 ∧ g.1 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mul00, a1, b1, b2]
      ring
    · rw [mul10, a2, b2]
      ring
    · rw [mul11, a2, a3, b3]
      ring
  inv_mem' := by
    rintro a ⟨a1, a2, a3⟩
    exact ⟨by rw [inv00, a3], by rw [inv10, a2, neg_zero], by rw [inv11, a1]⟩

def u (s : k) : SL₂ := mk 1 s 0 1 (by ring)

theorem u_mem (s : k) : u s ∈ U k := ⟨rfl, rfl, rfl⟩

theorem u01 (s : k) : (u s).1 0 1 = s := rfl

/-- The normalizer of `U` consists of the upper triangular matrices. -/
theorem mem_normalizer_U (g : SL₂) :
    g ∈ Subgroup.normalizer (U k : Set SL₂) ↔ g.1 1 0 = 0 := by
  constructor
  · intro h
    have h1 := ((Subgroup.mem_normalizer_iff.1 h (u 1)).1 (u_mem 1)).2.1
    rw [mul10, mul10, mul11, inv00, inv10] at h1
    change (g.1 1 0 * 1 + g.1 1 1 * 0) * g.1 1 1 + (g.1 1 0 * 1 + g.1 1 1 * 1) * -g.1 1 0 = 0 at h1
    have h2 : g.1 1 0 * g.1 1 0 = 0 := by linear_combination -h1
    exact mul_self_eq_zero.1 h2
  · intro h
    have key : ∀ g : SL₂, g.1 1 0 = 0 → ∀ v ∈ U k, g * v * g⁻¹ ∈ U k := by
      rintro g h v ⟨v1, v2, v3⟩
      have hd := det_eq g
      rw [h] at hd
      refine ⟨?_, ?_, ?_⟩
      · rw [mul00, mul00, mul01, inv00, inv10, v1, v2, h]
        linear_combination hd
      · rw [mul10, mul10, mul11, inv00, inv10, v1, v2, h]
        ring
      · rw [mul11, mul10, mul11, inv01, inv11, v2, v3, h]
        linear_combination hd
    rw [Subgroup.mem_normalizer_iff]
    intro v
    refine ⟨key g h v, fun hv => ?_⟩
    have := key g⁻¹ (by rw [inv10, h, neg_zero]) _ hv
    have e : g⁻¹ * (g * v * g⁻¹) * g⁻¹⁻¹ = v := by group
    rwa [e] at this

/-- The exterior cells are determined by the lower left entry. -/
theorem exterior_cell {x : SL₂} (hx : x.1 1 0 ≠ 0) (g : SL₂) :
    g ∈ cell (U k) (U k) x ↔ g.1 1 0 = x.1 1 0 := by
  constructor
  · rintro ⟨h, ⟨h1, h2, h3⟩, l, ⟨l1, l2, l3⟩, rfl⟩
    rw [mul10, mul10, mul11, h2, h3, l1, l2]
    ring
  · intro h
    refine ⟨u ((g.1 0 0 - x.1 0 0) / x.1 1 0), u_mem _, u ((g.1 1 1 - x.1 1 1) / x.1 1 0), u_mem _,
      ?_⟩
    have dg := det_eq g
    have dx := det_eq x
    rw [h] at dg
    refine ext4 ?_ ?_ ?_ ?_
    · rw [mul00, mul00, mul01]
      change _ = (1 * _ + _ * _) * 1 + (1 * _ + _ * _) * 0
      rw [u01]
      field_simp
      ring
    · rw [mul01, mul00, mul01]
      change _ = (1 * _ + _ * _) * _ + (1 * _ + _ * _) * 1
      rw [u01, u01]
      field_simp
      linear_combination dx - dg
    · rw [mul10, mul10, mul11, h]
      change _ = (0 * _ + 1 * _) * 1 + (0 * _ + 1 * _) * 0
      ring
    · rw [mul11, mul10, mul11]
      change _ = (0 * _ + 1 * _) * _ + (0 * _ + 1 * _) * 1
      rw [u01]
      field_simp
      ring

/-- Every exterior cell has two free coordinates in `U`. -/
theorem exterior_free {x : SL₂} (hx : x.1 1 0 ≠ 0) : FreeCell (U k) (U k) x := by
  rintro h ⟨h1, h2, h3⟩ ⟨-, l2, -⟩
  rw [mul10, mul10, mul11, inv10, inv11, h1, h2, h3] at l2
  have h4 : x.1 1 0 * x.1 1 0 * h.1 0 1 = 0 := by linear_combination -l2
  have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hx hx)
  exact ext4 h1 h5 h2 h3

/-- **Three exterior cells of `SL₂(q)`.** Any three exterior cells have a filling. -/
theorem linear_filling [Finite k] {x y z : SL₂} (hx : x.1 1 0 ≠ 0) (hy : y.1 1 0 ≠ 0)
    (hz : z.1 1 0 ≠ 0) :
    Fillable (cell (U k) (U k) x) (cell (U k) (U k) y) (cell (U k) (U k) z) := by
  let x' : SL₂ := mk 0 (-(x.1 1 0)⁻¹) (x.1 1 0) 0 (by field_simp; ring)
  let y' : SL₂ := mk (-(z.1 1 0 / x.1 1 0)) (-(y.1 1 0)⁻¹) (y.1 1 0) 0 (by field_simp; ring)
  let z' : SL₂ := (x' * y')⁻¹
  have hz' : z'.1 1 0 = z.1 1 0 := by
    change ((x' * y')⁻¹).1 1 0 = _
    rw [inv10, mul10]
    change -(x.1 1 0 * -(z.1 1 0 / x.1 1 0) + 0 * _) = _
    field_simp
    ring
  have same : ∀ {a b : SL₂}, b.1 1 0 ≠ 0 → a.1 1 0 = b.1 1 0 →
      cell (U k) (U k) b = cell (U k) (U k) a := by
    intro a b hb hab
    ext g
    rw [exterior_cell hb, exterior_cell (hab ▸ hb), hab]
  rw [same (a := x') hx rfl, same (a := y') hy rfl, same (a := z') hz hz']
  exact latin_filling _ _ _ rfl rfl (exterior_free hx) (exterior_free hy)
    (exterior_free (hz' ▸ hz)) (mul_inv_cancel _)

/-- **Three exterior cells of `PSL₂(q)`.** The images of any three exterior cells have a filling. -/
theorem linear_filling_projective [Finite k] {x y z : SL₂} (hx : x.1 1 0 ≠ 0) (hy : y.1 1 0 ≠ 0)
    (hz : z.1 1 0 ≠ 0) :
    let π := QuotientGroup.mk' (Subgroup.center SL₂)
    Fillable (cell ((U k).map π) ((U k).map π) (π x)) (cell ((U k).map π) ((U k).map π) (π y))
      (cell ((U k).map π) ((U k).map π) (π z)) := by
  intro π
  have inj : ∀ {w : SL₂}, w.1 1 0 ≠ 0 → Set.InjOn π (cell (U k) (U k) w) := by
    intro w hw g hg g' hg' h
    rw [exterior_cell hw] at hg hg'
    have h1 : g⁻¹ * g' ∈ Subgroup.center SL₂ := QuotientGroup.eq.1 h
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h1
    have h2 : g' = g * (g⁻¹ * g') := by group
    have r00 : (g⁻¹ * g').1 0 0 = r := by
      rw [← hr]
      simp
    have r10 : (g⁻¹ * g').1 1 0 = 0 := by
      rw [← hr]
      simp
    have r01 : (g⁻¹ * g').1 0 1 = 0 := by
      rw [← hr]
      simp
    have r11 : (g⁻¹ * g').1 1 1 = r := by
      rw [← hr]
      simp
    have h3 : g'.1 1 0 = g.1 1 0 * r := by
      conv_lhs => rw [h2, mul10, r00, r10]
      ring
    have hr1 : r = 1 := by
      rw [hg, hg'] at h3
      exact (mul_eq_left₀ hw).1 h3.symm
    have h4 : g⁻¹ * g' = 1 := ext4 (r00.trans hr1) r01 r10 (r11.trans hr1)
    exact inv_mul_eq_one.1 h4
  have h := (linear_filling hx hy hz).map π (inj hx) (inj hy) (inj hz)
  rwa [image_cell, image_cell, image_cell] at h

end HPT.Line

end
