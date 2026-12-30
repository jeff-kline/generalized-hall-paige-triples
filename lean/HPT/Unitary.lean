-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.SplitLine

/-! # The unitary groups `SU₃(q)` for `q` prime to six (Section 4.12)

The groups are represented by matrices of determinant one that preserve the Hermitian form with matrix
`antidiag(1, 1, 1)`. The theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

open Matrix

namespace HPT.Unitary

variable {E : Type u} [Field E]

variable (E) in
/-- The matrix of the Hermitian form. -/
def J₃ : Matrix (Fin 3) (Fin 3) E := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

theorem J₃_sq : J₃ E * J₃ E = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₃, Matrix.mul_apply, Fin.sum_univ_three]

/-- The special unitary group of the form, for the field automorphism `σ`. -/
def SU (σ : E →+* E) : Subgroup (SpecialLinearGroup (Fin 3) E) where
  carrier := {g | (g.1.map σ)ᵀ * J₃ E * g.1 = J₃ E}
  one_mem' := by
    change ((1 : Matrix (Fin 3) (Fin 3) E).map σ)ᵀ * J₃ E * 1 = J₃ E
    rw [Matrix.map_one σ (map_zero σ) (map_one σ), transpose_one, one_mul, mul_one]
  mul_mem' := by
    intro g h hg hh
    have hg : (g.1.map σ)ᵀ * J₃ E * g.1 = J₃ E := hg
    have hh : (h.1.map σ)ᵀ * J₃ E * h.1 = J₃ E := hh
    change ((g.1 * h.1).map σ)ᵀ * J₃ E * (g.1 * h.1) = J₃ E
    rw [Matrix.map_mul, transpose_mul]
    calc (h.1.map σ)ᵀ * (g.1.map σ)ᵀ * J₃ E * (g.1 * h.1) =
          (h.1.map σ)ᵀ * ((g.1.map σ)ᵀ * J₃ E * g.1) * h.1 := by simp only [Matrix.mul_assoc]
      _ = J₃ E := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    have hg : (g.1.map σ)ᵀ * J₃ E * g.1 = J₃ E := hg
    change ((g⁻¹).1.map σ)ᵀ * J₃ E * (g⁻¹).1 = J₃ E
    have h1 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    have h2 : ((g⁻¹).1.map σ)ᵀ * (g.1.map σ)ᵀ = 1 := by
      rw [← transpose_mul, ← Matrix.map_mul, h1, Matrix.map_one σ (map_zero σ) (map_one σ),
        transpose_one]
    calc ((g⁻¹).1.map σ)ᵀ * J₃ E * (g⁻¹).1 =
          ((g⁻¹).1.map σ)ᵀ * ((g.1.map σ)ᵀ * J₃ E * g.1) * (g⁻¹).1 := by rw [hg]
      _ = (((g⁻¹).1.map σ)ᵀ * (g.1.map σ)ᵀ) * J₃ E * (g.1 * (g⁻¹).1) := by
          simp only [Matrix.mul_assoc]
      _ = J₃ E := by rw [h1, h2, one_mul, mul_one]

variable {σ : E →+* E}

/-- The entry of an element of the group. -/
def en (g : SU σ) (i j : Fin 3) : E := g.1.1 i j

theorem en_mul (g h : SU σ) (i j : Fin 3) :
    en (g * h) i j = en g i 0 * en h 0 j + en g i 1 * en h 1 j + en g i 2 * en h 2 j := by
  change (g.1.1 * h.1.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  rfl

theorem en_one (i j : Fin 3) : en (1 : SU σ) i j = if i = j then 1 else 0 := by
  change (1 : Matrix (Fin 3) (Fin 3) E) i j = _
  rw [Matrix.one_apply]

theorem en_ext {g h : SU σ} (e : ∀ i j, en g i j = en h i j) : g = h :=
  Subtype.ext (Subtype.ext (Matrix.ext e))

theorem en_inv (g : SU σ) (i j : Fin 3) : en g⁻¹ i j = σ (en g (Fin.rev j) (Fin.rev i)) := by
  have hg : (g.1.1.map σ)ᵀ * J₃ E * g.1.1 = J₃ E := g.2
  have h1 : J₃ E * (g.1.1.map σ)ᵀ * J₃ E * g.1.1 = 1 := by
    rw [Matrix.mul_assoc (J₃ E), Matrix.mul_assoc (J₃ E), hg, J₃_sq]
  have h2 : g.1.1 * (g⁻¹).1.1 = 1 := congrArg (fun x : SU σ => x.1.1) (mul_inv_cancel g)
  have h3 : (g⁻¹).1.1 = J₃ E * (g.1.1.map σ)ᵀ * J₃ E := by
    calc (g⁻¹).1.1 = J₃ E * (g.1.1.map σ)ᵀ * J₃ E * g.1.1 * (g⁻¹).1.1 := by rw [h1, one_mul]
      _ = _ := by rw [Matrix.mul_assoc _ g.1.1, h2, mul_one]
  change (g⁻¹).1.1 i j = σ (g.1.1 (Fin.rev j) (Fin.rev i))
  rw [h3]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, map_apply]
  fin_cases i <;> fin_cases j <;> simp [J₃, Fin.rev]

/-- The first column is isotropic. -/
theorem isotropic (g : SU σ) :
    σ (en g 2 0) * en g 0 0 + σ (en g 1 0) * en g 1 0 + σ (en g 0 0) * en g 2 0 = 0 := by
  have h := en_mul g⁻¹ g 2 0
  rw [inv_mul_cancel, en_one, en_inv, en_inv, en_inv] at h
  exact h.symm

variable (σ) in
/-- The stabilizer of the first basis vector. -/
def U : Subgroup (SU σ) where
  carrier := {g | en g 0 0 = 1 ∧ en g 1 0 = 0 ∧ en g 2 0 = 0}
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [en_one] <;> rfl
  mul_mem' := by
    rintro g h ⟨g0, g1, g2⟩ ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> rw [en_mul, h0, h1, h2]
    · rw [g0]; ring
    · rw [g1]; ring
    · rw [g2]; ring
  inv_mem' := by
    rintro g ⟨g0, g1, g2⟩
    have h : ∀ i, en g⁻¹ i 0 = if i = 0 then 1 else 0 := by
      intro i
      rw [← en_one (σ := σ), ← inv_mul_cancel g, en_mul, g0, g1, g2]
      ring
    exact ⟨h 0, h 1, h 2⟩

theorem en10_of_en20 {g : SU σ} (h : en g 2 0 = 0) : en g 1 0 = 0 := by
  have h1 := isotropic g
  rw [h, map_zero, zero_mul, mul_zero, zero_add, add_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (map_eq_zero σ).1 h2
  · exact h2

variable (σ) in
/-- The stabilizer of the line of the first basis vector. -/
def B : Subgroup (SU σ) where
  carrier := {g | en g 2 0 = 0}
  one_mem' := by
    change en 1 2 0 = 0
    rw [en_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    have hg : en g 2 0 = 0 := hg
    have hh : en h 2 0 = 0 := hh
    change en (g * h) 2 0 = 0
    rw [en_mul, hg, hh, en10_of_en20 hh]
    ring
  inv_mem' := by
    intro g hg
    have hg : en g 2 0 = 0 := hg
    change en g⁻¹ 2 0 = 0
    rw [en_inv]
    change σ (en g 2 0) = 0
    rw [hg, map_zero]

theorem U_le_B : U σ ≤ B σ := fun _ hg => hg.2.2

/-- Two elements with the same first column differ by an element of `U` on the right. -/
theorem inv_mul_mem_U {g h : SU σ} (e : ∀ i, en g i 0 = en h i 0) : g⁻¹ * h ∈ U σ := by
  have h1 : ∀ i, en (g⁻¹ * h) i 0 = if i = 0 then 1 else 0 := by
    intro i
    rw [← en_one (σ := σ), ← inv_mul_cancel g, en_mul, en_mul, e, e, e]
  exact ⟨h1 0, h1 1, h1 2⟩

theorem mul_U_col (g : SU σ) {v : SU σ} (hv : v ∈ U σ) (i : Fin 3) : en (g * v) i 0 = en g i 0 := by
  rw [en_mul, hv.1, hv.2.1, hv.2.2]
  ring

/-- The remaining entries of an element of `U`. -/
theorem U_entries {v : SU σ} (hv : v ∈ U σ) :
    en v 2 1 = 0 ∧ en v 2 2 = 1 ∧ en v 1 1 = 1 ∧ en v 0 1 = -σ (en v 1 2) := by
  have hi := (U σ).inv_mem hv
  have h1 : σ (en v 2 2) = 1 := (en_inv v 0 0).symm.trans hi.1
  have h2 : σ (en v 2 1) = 0 := (en_inv v 1 0).symm.trans hi.2.1
  have h22 : en v 2 2 = 1 := σ.injective (h1.trans (map_one σ).symm)
  have h21 : en v 2 1 = 0 := (map_eq_zero σ).1 h2
  have h11 : en v 1 1 = 1 := by
    have hd := v.1.2
    rw [Matrix.det_fin_three] at hd
    have hd : en v 0 0 * en v 1 1 * en v 2 2 - en v 0 0 * en v 1 2 * en v 2 1 -
      en v 0 1 * en v 1 0 * en v 2 2 + en v 0 1 * en v 1 2 * en v 2 0 +
      en v 0 2 * en v 1 0 * en v 2 1 - en v 0 2 * en v 1 1 * en v 2 0 = 1 := hd
    rw [hv.1, hv.2.1, hv.2.2, h22, h21] at hd
    linear_combination hd
  refine ⟨h21, h22, h11, ?_⟩
  have h3 := en_mul v v⁻¹ 0 1
  rw [mul_inv_cancel, en_one, en_inv, en_inv, en_inv, hv.1] at h3
  change (0 : E) = 1 * σ (en v 1 2) + en v 0 1 * σ (en v 1 1) + en v 0 2 * σ (en v 1 0) at h3
  rw [h11, hv.2.1, map_one, map_zero] at h3
  linear_combination -h3

theorem U_ext {v w : SU σ} (hv : v ∈ U σ) (hw : w ∈ U σ) (h1 : en v 1 2 = en w 1 2)
    (h2 : en v 0 2 = en w 0 2) : v = w := by
  obtain ⟨v1, v2, v3, v4⟩ := U_entries hv
  obtain ⟨w1, w2, w3, w4⟩ := U_entries hw
  refine en_ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hv.1.trans hw.1.symm
  · exact v4.trans ((by rw [h1]) : -σ (en v 1 2) = -σ (en w 1 2)) |>.trans w4.symm
  · exact h2
  · exact hv.2.1.trans hw.2.1.symm
  · exact v3.trans w3.symm
  · exact h1
  · exact hv.2.2.trans hw.2.2.symm
  · exact v1.trans w1.symm
  · exact v2.trans w2.symm

/-- An element of `U`. -/
theorem exists_U (hσ : ∀ x, σ (σ x) = x) {s b : E} (h : b + σ b + s * σ s = 0) :
    ∃ v ∈ U σ, en v 0 1 = s ∧ en v 0 2 = b ∧ en v 1 2 = -σ s := by
  let M : Matrix (Fin 3) (Fin 3) E := !![1, s, b; 0, 1, -σ s; 0, 0, 1]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [M]
  have hu : (M.map σ)ᵀ * J₃ E * M = J₃ E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, J₃, Matrix.mul_apply, Fin.sum_univ_three, hσ]
    linear_combination h
  exact ⟨⟨⟨M, hM⟩, hu⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem cell_identity {c c' y y' z z' p p' r r' : E} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h1 : c' * p + y' * y + p' * c = 0) (h2 : c' * r + z' * z + r' * c = 0) :
    (r - p - (y' - z') / c' * y) / c + (r' - p' - (y - z) / c * y') / c' +
      (y' - z') / c' * ((y - z) / c) = 0 := by
  field_simp
  linear_combination h2 - h1

/-- The double cosets of `U` outside `B` are given by the lower left entry. -/
theorem mem_cell_iff (hσ : ∀ x, σ (σ x) = x) {x : SU σ} (hx : x ∉ B σ) (g : SU σ) :
    g ∈ cell (U σ) (U σ) x ↔ en g 2 0 = en x 2 0 := by
  have hx : en x 2 0 ≠ 0 := hx
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨u1, u2, -, -⟩ := U_entries hu
    rw [mul_U_col _ hv, en_mul, hu.2.2, u1, u2]
    ring
  · intro h
    have hc' : σ (en x 2 0) ≠ 0 := (map_ne_zero σ).2 hx
    have i1 := isotropic x
    have i2 := isotropic g
    rw [h] at i2
    let s := (σ (en x 1 0) - σ (en g 1 0)) / σ (en x 2 0)
    let b := (en g 0 0 - en x 0 0 - s * en x 1 0) / en x 2 0
    have hs : σ s = (en x 1 0 - en g 1 0) / en x 2 0 := by
      simp only [s, map_div₀, map_sub, hσ]
    have hb : b + σ b + s * σ s = 0 := by
      have h1 : σ b = (σ (en g 0 0) - σ (en x 0 0) - σ s * σ (en x 1 0)) / σ (en x 2 0) := by
        simp only [b, map_div₀, map_sub, map_mul]
      rw [h1, hs]
      exact cell_identity hx hc' i1 i2
    obtain ⟨u, hu, u01, u02, u12⟩ := exists_U hσ hb
    obtain ⟨u1, u2, u3, -⟩ := U_entries hu
    have hcol : ∀ i, en (u * x) i 0 = en g i 0 := by
      intro i
      fin_cases i
      · change en (u * x) 0 0 = en g 0 0
        rw [en_mul, hu.1, u01, u02]
        have : b * en x 2 0 = en g 0 0 - en x 0 0 - s * en x 1 0 := div_mul_cancel₀ _ hx
        linear_combination this
      · change en (u * x) 1 0 = en g 1 0
        rw [en_mul, hu.2.1, u3, u12, hs]
        have : (en x 1 0 - en g 1 0) / en x 2 0 * en x 2 0 = en x 1 0 - en g 1 0 :=
          div_mul_cancel₀ _ hx
        linear_combination -this
      · change en (u * x) 2 0 = en g 2 0
        rw [en_mul, hu.2.2, u1, u2, h]
        ring
    exact ⟨u, hu, (u * x)⁻¹ * g, inv_mul_mem_U hcol, (mul_inv_cancel_left _ _).symm⟩

theorem free_cell {x : SU σ} (hx : x ∉ B σ) : FreeCell (U σ) (U σ) x := by
  have hx : en x 2 0 ≠ 0 := hx
  intro y hy h
  have hcol : ∀ i, en (y * x) i 0 = en x i 0 := by
    intro i
    rw [show y * x = x * (x⁻¹ * y * x) by group, mul_U_col _ h]
  obtain ⟨-, -, y3, y4⟩ := U_entries hy
  have h1 := hcol 1
  rw [en_mul, hy.2.1, y3] at h1
  have h12 : en y 1 2 = 0 := (mul_eq_zero.1 (by linear_combination h1 :
    en y 1 2 * en x 2 0 = 0)).resolve_right hx
  have h2 := hcol 0
  rw [en_mul, hy.1, y4, h12, map_zero] at h2
  have h02 : en y 0 2 = 0 := (mul_eq_zero.1 (by linear_combination h2 :
    en y 0 2 * en x 2 0 = 0)).resolve_right hx
  exact U_ext hy (U σ).one_mem (h12.trans (en_one 1 2).symm) (h02.trans (en_one 0 2).symm)

/-- An antidiagonal element with given lower left entry. -/
theorem exists_anti (hσ : ∀ x, σ (σ x) = x) {c : E} (hc : c ≠ 0) :
    ∃ w : SU σ, en w 0 0 = 0 ∧ en w 1 0 = 0 ∧ en w 2 0 = c ∧ en w 2 1 = 0 ∧ en w 2 2 = 0 ∧
      en w 0 1 = 0 ∧ en w 0 2 = (σ c)⁻¹ ∧ en w 1 1 = -(σ c / c) ∧ en w 1 2 = 0 := by
  have hc' : σ c ≠ 0 := (map_ne_zero σ).2 hc
  let M : Matrix (Fin 3) (Fin 3) E := !![0, 0, (σ c)⁻¹; 0, -(σ c / c), 0; c, 0, 0]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [M]
    field_simp
  have hu : (M.map σ)ᵀ * J₃ E * M = J₃ E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, J₃, Matrix.mul_apply, Fin.sum_univ_three, hσ, hc, hc']
  exact ⟨⟨⟨M, hM⟩, hu⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The exterior cells** have a filling on `v` points if the multiplicative group of the field has a
design of triples on `v` points. The hypothesis `hN` says that norms are the fixed elements. -/
theorem exterior_fills [Finite E] (hσ : ∀ x, σ (σ x) = x)
    (hN : ∀ y, σ y = y → ∃ s, s * σ s = y) {v : ℕ} (h : F v Eˣ) :
    Fills (Fin v) ((B σ : Set (SU σ))ᶜ) := by
  classical
  let ρ : SU σ → Eˣ := fun g => if hg : en g 2 0 ≠ 0 then Units.mk0 _ hg else 1
  have hρ : ∀ g, ∀ hg : en g 2 0 ≠ 0, ρ g = Units.mk0 _ hg := fun g hg => dite_eq_left hg
  refine rank_one_fills ρ (fun x hx g => ?_) (fun x hx => free_cell hx) (fun r => ?_)
    (fun x hx y hy z hz => ?_) h
  · rw [mem_cell_iff hσ hx]
    have hx : en x 2 0 ≠ 0 := hx
    constructor
    · intro e
      have hg : en g 2 0 ≠ 0 := by rw [e]; exact hx
      exact ⟨hg, by rw [hρ g hg, hρ x hx]; exact Units.ext e⟩
    · rintro ⟨hg, e⟩
      have hg : en g 2 0 ≠ 0 := hg
      rw [hρ g hg, hρ x hx] at e
      exact congrArg Units.val e
  · obtain ⟨w, -, -, hw, -⟩ := exists_anti (σ := σ) hσ r.ne_zero
    have hw0 : en w 2 0 ≠ 0 := by rw [hw]; exact r.ne_zero
    exact ⟨w, hw0, by rw [hρ w hw0]; exact Units.ext hw⟩
  · have hx0 : en x 2 0 ≠ 0 := hx
    have hy0 : en y 2 0 ≠ 0 := hy
    obtain ⟨w, -, -, w20, w21, w22, -⟩ := exists_anti (σ := σ) hσ hx0
    obtain ⟨w', w00', w10', w20', -⟩ := exists_anti (σ := σ) hσ hy0
    let b := σ (en z 2 0) / (en x 2 0 * en y 2 0)
    obtain ⟨s, hs⟩ := hN (-(b + σ b)) (by rw [map_neg, map_add, hσ, add_comm])
    obtain ⟨u, hu, u01, u02, -⟩ := exists_U hσ (s := s) (b := b) (by rw [hs]; ring)
    refine ⟨w, (mem_cell_iff hσ hx w).2 w20, u * w', (mem_cell_iff hσ hy _).2 ?_, ?_⟩
    · obtain ⟨u1, u2, -, -⟩ := U_entries hu
      rw [en_mul, hu.2.2, u1, u2, w20']
      ring
    · rw [mem_cell_iff hσ hz, en_inv]
      change σ (en (w * (u * w')) 2 0) = en z 2 0
      rw [en_mul, w20, w21, w22, en_mul, w00', w10', w20', u02]
      have hb : en x 2 0 * (b * en y 2 0) = σ (en z 2 0) := by
        simp only [b]
        field_simp
      rw [show en x 2 0 * (en u 0 0 * 0 + en u 0 1 * 0 + b * en y 2 0) + 0 * en (u * w') 1 0 +
        0 * en (u * w') 2 0 = en x 2 0 * (b * en y 2 0) by ring, hb, hσ]

/-- The group `U` is solvable. -/
theorem isSolvable_U : Group.IsSolvable (U σ) := by
  let f : U σ →* Multiplicative E :=
    { toFun := fun v => Multiplicative.ofAdd (en v.1 1 2)
      map_one' := congrArg Multiplicative.ofAdd (en_one 1 2)
      map_mul' := fun v w => by
        change Multiplicative.ofAdd (en (v.1 * w.1) 1 2) = _
        rw [← ofAdd_add, en_mul, v.2.2.1, (U_entries v.2).2.2.1, (U_entries w.2).2.1]
        congr 1
        ring }
  have h1 : Group.IsSolvable f.ker := Group.isSolvable_of_comm fun a b => by
    have ha : en a.1.1 1 2 = 0 := congrArg Multiplicative.toAdd a.2
    have hb : en b.1.1 1 2 = 0 := congrArg Multiplicative.toAdd b.2
    refine Subtype.ext (Subtype.ext (U_ext (U σ |>.mul_mem a.1.2 b.1.2)
      (U σ |>.mul_mem b.1.2 a.1.2) ?_ ?_))
    · change en (a.1.1 * b.1.1) 1 2 = en (b.1.1 * a.1.1) 1 2
      rw [en_mul, en_mul, ha, hb, a.1.2.2.1, b.1.2.2.1]
      ring
    · change en (a.1.1 * b.1.1) 0 2 = en (b.1.1 * a.1.1) 0 2
      rw [en_mul, en_mul, ha, hb, a.1.2.1, b.1.2.1, (U_entries a.1.2).2.1, (U_entries b.1.2).2.1]
      ring
  have h2 : Group.IsSolvable (U σ ⧸ f.ker) := Group.isSolvable_of_comm fun a b => by
    refine QuotientGroup.kerLift_injective f ?_
    rw [map_mul, map_mul, mul_comm]
  exact Group.isSolvable_of_subgroup_quotient f.ker

theorem isSolvable_B : Group.IsSolvable (B σ) := by
  let U' : Subgroup (B σ) := (U σ).subgroupOf (B σ)
  have hcol : ∀ g ∈ B σ, ∀ h ∈ B σ, en (g * h) 0 0 = en g 0 0 * en h 0 0 := by
    intro g _ h hh
    have hh : en h 2 0 = 0 := hh
    rw [en_mul, hh, en10_of_en20 hh]
    ring
  have hmem : ∀ g ∈ B σ, ∀ h ∈ B σ, en g 0 0 = en h 0 0 → g⁻¹ * h ∈ U σ := by
    intro g hg h hh e
    have hg : en g 2 0 = 0 := hg
    have hh : en h 2 0 = 0 := hh
    refine inv_mul_mem_U fun i => ?_
    fin_cases i
    · exact e
    · exact (en10_of_en20 hg).trans (en10_of_en20 hh).symm
    · exact hg.trans hh.symm
  have hn : U'.Normal := by
    refine ⟨fun v hv g => ?_⟩
    have hv : v.1 ∈ U σ := hv
    change g.1 * v.1 * g.1⁻¹ ∈ U σ
    have h1 := hmem g.1⁻¹ ((B σ).inv_mem g.2) (v.1 * g.1⁻¹)
      ((B σ).mul_mem v.2 ((B σ).inv_mem g.2)) (by
        rw [hcol _ v.2 _ ((B σ).inv_mem g.2), hv.1, one_mul])
    rwa [inv_inv, ← mul_assoc] at h1
  have h1 : Group.IsSolvable U' := by
    have h0 : Group.IsSolvable (U σ) := isSolvable_U
    let f : U' →* U σ := { toFun := fun v => ⟨v.1.1, v.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact Group.isSolvable_of_isSolvable_injective (f := f) fun a b h => by
      have h' : a.1.1 = b.1.1 := congrArg (fun x : U σ => x.1) h
      exact Subtype.ext (Subtype.ext h')
  have h2 : Group.IsSolvable (B σ ⧸ U') := Group.isSolvable_of_comm fun p q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    change (a.1 * b.1)⁻¹ * (b.1 * a.1) ∈ U σ
    exact hmem _ ((B σ).mul_mem a.2 b.2) _ ((B σ).mul_mem b.2 a.2) (by
      rw [hcol _ a.2 _ b.2, hcol _ b.2 _ a.2, mul_comm])
  exact Group.isSolvable_of_subgroup_quotient U'

/-- The matrix of a torus element. -/
def tm (σ : E →+* E) (a : Eˣ) : Matrix (Fin 3) (Fin 3) E :=
  !![(a : E), 0, 0; 0, σ a / a, 0; 0, 0, (σ a)⁻¹]

theorem tm_mul (a b : Eˣ) : tm σ (a * b) = tm σ a * tm σ b := by
  have ha := a.ne_zero
  have hb := b.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tm, Matrix.mul_apply, Fin.sum_univ_three, div_mul_div_comm, mul_comm]

/-- The torus of diagonal elements. -/
def torus (hσ : ∀ x, σ (σ x) = x) : Eˣ →* B σ where
  toFun := fun a => ⟨⟨⟨tm σ a, by
    have ha := a.ne_zero
    have ha' : σ a ≠ 0 := (map_ne_zero σ).2 ha
    rw [Matrix.det_fin_three]
    simp [tm]
    field_simp⟩, by
      have ha := a.ne_zero
      have ha' : σ a ≠ 0 := (map_ne_zero σ).2 ha
      change ((tm σ a).map σ)ᵀ * J₃ E * tm σ a = J₃ E
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tm, J₃, Matrix.mul_apply, Fin.sum_univ_three, hσ]⟩, rfl⟩
  map_one' := Subtype.ext (Subtype.ext (Subtype.ext (by
    change tm σ 1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tm])))
  map_mul' := fun a b => Subtype.ext (Subtype.ext (Subtype.ext (tm_mul a b)))

theorem torus_injective (hσ : ∀ x, σ (σ x) = x) : Function.Injective (torus hσ) := fun _ _ h =>
  Units.ext (congrArg (fun g : B σ => en g.1 0 0) h)

/-- **The groups `SU₃(q)`, `q` prime to six,** satisfy the conjecture: for `v ≥ 4` and `t ≥ 1` a design
exists exactly when the three conditions hold. Here `E` is a field of order `q ^ 2` and `σ` is the
automorphism `x ↦ x ^ q`. For `q ≡ 1 (mod 6)` this group is the simple group `PSU₃(q)`, which is not
proved here. The quoted results, as hypotheses, are those of `solvable_satisfies`. -/
theorem unitary_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    [Finite E] (σ : E →+* E) {q : ℕ} (hq : Nat.card E = q ^ 2) (hσq : ∀ x, σ x = x ^ q)
    (h6 : Nat.Coprime q 6) : Satisfies (SU σ) := by
  have hE : 1 < Nat.card E := Finite.one_lt_card
  have hq1 : 1 < q := by
    by_contra h
    have h1 : q = 0 ∨ q = 1 := by omega
    rcases h1 with rfl | rfl <;> norm_num at hq <;> omega
  have hu : Nat.card Eˣ = (q + 1) * (q - 1) := by
    rw [Nat.card_units, hq]
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have : (m + 1) ^ 2 = (m + 1 + 1) * m + 1 := by ring
    rw [this]
    simp
  have h24 : 24 ∣ Nat.card Eˣ := by
    have h1 : ∀ r < 24, Nat.Coprime r 6 → r ^ 2 % 24 = 1 := by decide
    have h2 : Nat.Coprime (q % 24) 6 := by
      have h3 : q % 24 % 6 = q % 6 := Nat.mod_mod_of_dvd q (by norm_num)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h3, ← Nat.gcd_rec, Nat.gcd_comm]
      exact h6
    have h3 := h1 _ (Nat.mod_lt q (by norm_num)) h2
    rw [← Nat.pow_mod] at h3
    rw [Nat.card_units, hq]
    omega
  have hσ : ∀ x, σ (σ x) = x := by
    intro x
    rw [hσq, hσq, ← pow_mul]
    by_cases hx : x = 0
    · rw [hx, zero_pow (by positivity)]
    · have h1 : (Units.mk0 x hx) ^ (Nat.card Eˣ) = 1 := pow_card_eq_one'
      have h2 : x ^ (Nat.card Eˣ) = 1 := congrArg Units.val h1
      have h3 : q * q = Nat.card Eˣ + 1 := by
        rw [Nat.card_units, hq, pow_two]
        have : 0 < q * q := by positivity
        omega
      rw [h3, pow_succ, h2, one_mul]
  have hN : ∀ y, σ y = y → ∃ s, s * σ s = y := by
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [hy0, zero_mul]⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    obtain ⟨i, hi⟩ := (Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 y hy0)))
    have ho : orderOf g = (q + 1) * (q - 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hu]
    have h1 : (Units.mk0 y hy0) ^ (q - 1) = 1 := Units.ext (by
      change y ^ (q - 1) = 1
      refine mul_left_cancel₀ hy0 ?_
      rw [← pow_succ', Nat.sub_add_cancel hq1.le, ← hσq, hy, mul_one])
    rw [← hi, ← zpow_natCast, ← _root_.zpow_mul] at h1
    have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
    rw [ho, Nat.cast_mul] at h2
    have h3 : ((q - 1 : ℕ) : ℤ) ≠ 0 := by
      have : 0 < q - 1 := by omega
      exact_mod_cast this.ne'
    obtain ⟨j, rfl⟩ := Int.dvd_of_mul_dvd_mul_right h3 h2
    refine ⟨((g ^ j : Eˣ) : E), ?_⟩
    rw [hσq, ← pow_succ', ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul, mul_comm j, hi]
    rfl
  have hB24 : 24 ∣ Nat.card (B σ) :=
    h24.trans (Subgroup.card_dvd_of_injective _ (torus_injective hσ))
  have hus : Satisfies Eˣ :=
    solvable_satisfies hHP h23 h3' h4568 Eˣ (Group.isSolvable_of_comm mul_comm)
  have hBs : Satisfies (B σ) := solvable_satisfies hHP h23 h3' h4568 _ isSolvable_B
  obtain ⟨u4, u5, u6, u8⟩ := hus.four_values (Dvd.dvd.trans (by norm_num) h24)
  obtain ⟨b4, b5, b6, b8⟩ := hBs.four_values (Dvd.dvd.trans (by norm_num) hB24)
  -- a commutator of order two
  have hc : ¬ CyclicSylow2 (SU σ) := by
    intro hc
    obtain ⟨a, ha⟩ := hN (-1) (by rw [map_neg, map_one])
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at ha
      exact one_ne_zero (α := E) (by linear_combination ha)
    obtain ⟨w, w00, w10, w20, w21, w22, w01, w02, w11, w12⟩ :=
      exists_anti (σ := σ) hσ (one_ne_zero (α := E))
    let t : SU σ := (torus hσ (Units.mk0 a ha0)).1
    let e : SU σ := (torus hσ (-1)).1
    have ha' : σ a ≠ 0 := (map_ne_zero σ).2 ha0
    have hte : t * w = e * w * t := by
      have t0 : ∀ i j, en t i j = tm σ (Units.mk0 a ha0) i j := fun _ _ => rfl
      have e0 : ∀ i j, en e i j = tm σ (-1) i j := fun _ _ => rfl
      have ha1 : σ a = -a⁻¹ := by
        field_simp
        linear_combination ha
      refine en_ext fun i j => ?_
      rw [en_mul, en_mul, en_mul, en_mul, en_mul]
      fin_cases i <;> fin_cases j <;>
        simp [t0, e0, tm, w00, w10, w20, w21, w22, w01, w02, w11, w12, ha1]
    have h1 : t * w * t⁻¹ * w⁻¹ = e := by
      rw [hte]
      group
    have h2 := hc.odd_commutator t w
    rw [h1] at h2
    have h3 : orderOf e = 2 := by
      refine orderOf_eq_prime ?_ ?_
      · change ((torus hσ (-1)).1 : SU σ) ^ 2 = 1
        have h4 : (torus hσ (-1)) ^ 2 = 1 := by
          rw [← map_pow, show (-1 : Eˣ) ^ 2 = 1 by simp, map_one]
        exact congrArg Subtype.val h4
      · intro h4
        have h5 : torus hσ (-1) = torus hσ 1 := by
          rw [map_one]
          exact Subtype.ext h4
        have h6' : (-1 : E) = 1 := congrArg Units.val (torus_injective hσ h5)
        have h7 : addOrderOf (1 : E) = 2 := addOrderOf_eq_prime (by
          rw [two_nsmul]
          linear_combination -h6') one_ne_zero
        have h8 := addOrderOf_dvd_natCard (1 : E)
        rw [h7, hq] at h8
        have h9 := Nat.prime_two.dvd_of_dvd_pow h8
        have h10 := Nat.dvd_gcd h9 (show 2 ∣ 6 by norm_num)
        rw [Nat.coprime_iff_gcd_eq_one.1 h6] at h10
        exact absurd h10 (by decide)
    rw [h3] at h2
    exact absurd h2 (by decide)
  exact h4568 _ hc ((Dvd.dvd.trans (by norm_num) hB24).trans (B σ).card_subgroup_dvd_card)
    (F_of_subgroup_of_fills _ b4 (exterior_fills hσ hN u4))
    (F_of_subgroup_of_fills _ b5 (exterior_fills hσ hN u5))
    (F_of_subgroup_of_fills _ b6 (exterior_fills hσ hN u6))
    (F_of_subgroup_of_fills _ b8 (exterior_fills hσ hN u8))

end HPT.Unitary

end
