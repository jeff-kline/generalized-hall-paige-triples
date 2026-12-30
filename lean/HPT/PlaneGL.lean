-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.SplitLine

/-! # The elements of `GL₂(q)` that move a point (Lemma 55)

The determinant and the lower left entry index the double cosets of the unitriangular group outside the
triangular group. Any three with product-one determinants can be filled. -/

@[expose] public section

universe u

namespace HPT.Line

variable {k : Type u} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k
local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) k

/-- The diagonal matrix with entries `1` and `a`. -/
def dl (a : kˣ) : GL₂ where
  val := !![1, 0; 0, (a : k)]
  inv := !![1, 0; 0, ((a⁻¹ : kˣ) : k)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem gl_mul (g h : GL₂) (i j : Fin 2) :
    (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
  change (g.1 * h.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem gl_det (g : GL₂) : (Matrix.GeneralLinearGroup.det g : k) =
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := Matrix.det_fin_two g.1

theorem dl_det (a : kˣ) : Matrix.GeneralLinearGroup.det (dl a) = a := by
  refine Units.ext ?_
  rw [gl_det]
  change (1 : k) * a - 0 * 0 = a
  ring

/-- The lower left entry after multiplication by diagonal matrices. -/
theorem dl_entry (a b : kˣ) (g : GL₂) : (dl a * g * (dl b)⁻¹).1 1 0 = a * g.1 1 0 := by
  rw [gl_mul, gl_mul, gl_mul]
  change (0 * g.1 0 0 + a * g.1 1 0) * 1 + (0 * g.1 0 1 + a * g.1 1 1) * 0 = a * g.1 1 0
  ring

theorem gl_inv_entry (g : GL₂) : (g⁻¹).1 1 0 * Matrix.GeneralLinearGroup.det g = -g.1 1 0 := by
  have h1 : g * g⁻¹ = 1 := mul_inv_cancel g
  have e0 : (g * g⁻¹).1 0 0 = 1 := by rw [h1]; rfl
  have e1 : (g * g⁻¹).1 1 0 = 0 := by rw [h1]; rfl
  rw [gl_mul] at e0 e1
  rw [gl_det]
  linear_combination g.1 0 0 * e1 - g.1 1 0 * e0

/-- The classes behind `gl_exterior_fills`: on every ordered pair the elements that move the point have
classes in `kˣ × kˣ`, the classes prescribed by three labels can be filled, and a scalar matrix with
eigenvalue `ζ` multiplies the class by `(ζ ^ 2, ζ)`. -/
theorem gl_exterior_classes [Finite k] (v : ℕ) : ∃ ρ : Fin v → Fin v → GL₂ → kˣ × kˣ,
    (∀ i j, i ≠ j → ∀ q ∈ {g : GL₂ | g.1 1 0 ≠ 0}, q⁻¹ ∈ {g : GL₂ | g.1 1 0 ≠ 0} ∧
      ρ j i q⁻¹ = (ρ i j q)⁻¹) ∧
    (∀ p : Fin 3 → Fin v, StrictMono p → ∀ w : Fin 3 → kˣ × kˣ,
      ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → GL₂),
        (∀ i, Set.BijOn (a i) Set.univ {q | q ∈ {g : GL₂ | g.1 1 0 ≠ 0} ∧
          ρ (p i) (p (i + 1)) q = w i * (w (i + 1))⁻¹}) ∧ ∀ r, a 0 r * a 1 r * a 2 r = 1) ∧
    ∀ i j (g s : GL₂) (ζ : kˣ), g.1 1 0 ≠ 0 → s.1 = (ζ : k) • (1 : Matrix (Fin 2) (Fin 2) k) →
      ρ i j (g * s) = ρ i j g * (ζ * ζ, ζ) := by
  classical
  let dt : GL₂ → kˣ := fun g => Matrix.GeneralLinearGroup.det g
  let lo : GL₂ → kˣ := fun g => if hg : g.1 1 0 ≠ 0 then Units.mk0 _ hg else 1
  have hlo : ∀ g : GL₂, g.1 1 0 ≠ 0 → (lo g : k) = g.1 1 0 := fun g hg => by
    simp only [lo, dite_eq_left hg]
    rfl
  have hinv : ∀ g : GL₂, g.1 1 0 ≠ 0 → (g⁻¹).1 1 0 ≠ 0 := fun g hg h0 => by
    have := gl_inv_entry g
    rw [h0, zero_mul] at this
    exact hg (neg_eq_zero.1 this.symm)
  have hli : ∀ g : GL₂, g.1 1 0 ≠ 0 → lo g⁻¹ * dt g = -lo g := fun g hg => Units.ext (by
    rw [Units.val_mul, Units.val_neg, hlo _ (hinv g hg), hlo g hg]
    exact gl_inv_entry g)
  refine ⟨fun i j g => if i < j then (dt g, lo g) else ((dt g⁻¹, lo g⁻¹) : kˣ × kˣ)⁻¹,
    fun i j hij q hq => ⟨hinv q hq, ?_⟩, fun p hp w => ?_, fun i j g s ζ hg hs => ?_⟩
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · simp only [h1, h1.not_gt, ite_true, ite_false, inv_inv]
    · simp only [h1, h1.not_gt, ite_true, ite_false, inv_inv]
  rotate_left
  · -- scalar matrices
    have h1 : (g * s).1 = (ζ : k) • g.1 := by
      change g.1 * s.1 = _
      rw [hs, Matrix.mul_smul, Matrix.mul_one]
    have hgs : (g * s).1 1 0 ≠ 0 := by
      rw [h1]
      exact mul_ne_zero ζ.ne_zero hg
    have hd : dt (g * s) = dt g * (ζ * ζ) := by
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul]
      simp only [dt]
      rw [gl_det, gl_det, h1]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    have hl : lo (g * s) = lo g * ζ := by
      refine Units.ext ?_
      rw [Units.val_mul, hlo _ hgs, hlo _ hg, h1]
      exact mul_comm _ _
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact Prod.ext hd hl
    · simp only [hij, ite_false]
      have e1 := hli g hg
      have e2 := hli (g * s) hgs
      rw [hd, hl] at e2
      have e3 : lo (g * s)⁻¹ * ζ = lo g⁻¹ := by
        refine mul_right_cancel (b := dt g * ζ) ?_
        calc lo (g * s)⁻¹ * ζ * (dt g * ζ) = lo (g * s)⁻¹ * (dt g * (ζ * ζ)) := by
              rw [mul_assoc, mul_left_comm ζ, ← mul_assoc]
          _ = -(lo g * ζ) := e2
          _ = lo g⁻¹ * (dt g * ζ) := by rw [← mul_assoc, e1, neg_mul]
      refine Prod.ext ?_ ?_
      · change (dt (g * s)⁻¹)⁻¹ = (dt g⁻¹)⁻¹ * (ζ * ζ)
        rw [show dt (g * s)⁻¹ = (dt (g * s))⁻¹ from map_inv _ _, show dt g⁻¹ = (dt g)⁻¹ from map_inv _ _,
          inv_inv, inv_inv, hd]
      · change (lo (g * s)⁻¹)⁻¹ = (lo g⁻¹)⁻¹ * ζ
        rw [← e3, mul_inv, inv_mul_cancel_right]
  -- the class is given by the determinant and the lower left entry
  have hcl : ∀ i : Fin 3, ∃ τ : kˣ, ∀ g : GL₂, (g.1 1 0 ≠ 0 ∧
      (if p i < p (i + 1) then (dt g, lo g) else ((dt g⁻¹, lo g⁻¹) : kˣ × kˣ)⁻¹) =
        w i * (w (i + 1))⁻¹) ↔ dt g = (w i).1 * ((w (i + 1)).1)⁻¹ ∧ g.1 1 0 = τ := by
    intro i
    by_cases hi : p i < p (i + 1)
    · refine ⟨(w i).2 * ((w (i + 1)).2)⁻¹, fun g => ?_⟩
      simp only [hi, ite_true]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨congrArg Prod.fst h1, ?_⟩
        rw [← hlo g h0]
        exact congrArg (fun x : kˣ × kˣ => (x.2 : k)) h1
      · rintro ⟨h1, h2⟩
        have h0 : g.1 1 0 ≠ 0 := by rw [h2]; exact Units.ne_zero _
        exact ⟨h0, Prod.ext h1 (Units.ext ((hlo g h0).trans h2))⟩
    · refine ⟨-(((w i).2 * ((w (i + 1)).2)⁻¹)⁻¹ * ((w i).1 * ((w (i + 1)).1)⁻¹)), fun g => ?_⟩
      simp only [hi, ite_false]
      constructor
      · rintro ⟨h0, h1⟩
        have h3 : dt g = (w i).1 * ((w (i + 1)).1)⁻¹ := by
          have : (dt g⁻¹)⁻¹ = _ := congrArg Prod.fst h1
          rwa [show dt g⁻¹ = (dt g)⁻¹ from map_inv _ g, inv_inv] at this
        have h4 : (lo g⁻¹)⁻¹ = (w i).2 * ((w (i + 1)).2)⁻¹ := congrArg Prod.snd h1
        refine ⟨h3, ?_⟩
        rw [← h3, ← h4, inv_inv, hli g h0, neg_neg, hlo g h0]
      · rintro ⟨h1, h2⟩
        have h0 : g.1 1 0 ≠ 0 := by rw [h2]; exact Units.ne_zero _
        refine ⟨h0, Prod.ext ?_ ?_⟩
        · change (dt g⁻¹)⁻¹ = _
          rw [show dt g⁻¹ = (dt g)⁻¹ from map_inv _ g, inv_inv]
          exact h1
        · change (lo g⁻¹)⁻¹ = (w i).2 * ((w (i + 1)).2)⁻¹
          have h3 := hli g h0
          have h4 : lo g = -(((w i).2 * ((w (i + 1)).2)⁻¹)⁻¹ * ((w i).1 * ((w (i + 1)).1)⁻¹)) :=
            Units.ext ((hlo g h0).trans h2)
          rw [h4, neg_neg, ← h1] at h3
          rw [mul_right_cancel h3, inv_inv]
  choose τ hτ using hcl
  let δ : Fin 3 → kˣ := fun i => (w i).1
  obtain ⟨ι, hι, a, ha, hprod⟩ := linear_filling_family (k := k) (M := PUnit.{u + 1})
    (fun i _ => (((δ i)⁻¹ * τ i : kˣ) : k)) (fun _ _ _ _ => rfl) (fun i _ => Units.ne_zero _)
  let c : SL₂ →* GL₂ := Matrix.SpecialLinearGroup.toGL
  have hc : ∀ g : SL₂, ∀ i j, (c g).1 i j = g.1 i j := fun g i j => rfl
  refine ⟨ι, hι, fun i r => dl (δ i) * c (a i r) * (dl (δ (i + 1)))⁻¹, fun i => ?_, fun r => ?_⟩
  · have hset : {q : GL₂ | q ∈ {g : GL₂ | g.1 1 0 ≠ 0} ∧
        (if p i < p (i + 1) then (dt q, lo q) else ((dt q⁻¹, lo q⁻¹) : kˣ × kˣ)⁻¹) =
          w i * (w (i + 1))⁻¹} = {g : GL₂ | dt g = δ i * (δ (i + 1))⁻¹ ∧ g.1 1 0 = τ i} :=
      Set.ext fun g => hτ i g
    rw [hset]
    refine Set.BijOn.comp (g := fun x : SL₂ => dl (δ i) * c x * (dl (δ (i + 1)))⁻¹) ?_ (ha i)
    refine ⟨fun x hx => ?_, fun x _ y _ e => ?_, fun g hg => ?_⟩
    · obtain ⟨-, hx⟩ := hx
      constructor
      · change Matrix.GeneralLinearGroup.det (dl (δ i) * c x * (dl (δ (i + 1)))⁻¹) = _
        rw [map_mul, map_mul, map_inv, dl_det, dl_det, show Matrix.GeneralLinearGroup.det (c x) = 1 from
          Units.ext x.2, mul_one]
      · change (dl (δ i) * c x * (dl (δ (i + 1)))⁻¹).1 1 0 = τ i
        rw [dl_entry, hc, hx, Units.val_mul, Units.mul_inv_cancel_left]
    · have e1 : c x = c y := mul_left_cancel (mul_right_cancel e)
      exact Subtype.ext (congrArg Units.val e1)
    · obtain ⟨h1, h2⟩ := hg
      let y : GL₂ := (dl (δ i))⁻¹ * g * dl (δ (i + 1))
      have hy : g = dl (δ i) * y * (dl (δ (i + 1)))⁻¹ := by
        simp only [y]
        group
      have hyd : Matrix.GeneralLinearGroup.det y = 1 := by
        simp only [y]
        rw [map_mul, map_mul, map_inv, dl_det, dl_det, show Matrix.GeneralLinearGroup.det g = _ from h1]
        group
      let x : SL₂ := ⟨y.1, congrArg Units.val hyd⟩
      have hx : c x = y := Units.ext rfl
      refine ⟨x, ⟨⟨⟩, ?_⟩, ?_⟩
      · have h3 := h2
        rw [hy, dl_entry] at h3
        change y.1 1 0 = _
        rw [show (((δ i)⁻¹ * τ i : kˣ) : k) = ((δ i)⁻¹ : kˣ) * (τ i : k) from Units.val_mul _ _, ← h3,
          Units.inv_mul_cancel_left]
      · change dl (δ i) * c x * (dl (δ (i + 1)))⁻¹ = g
        rw [hx, ← hy]
  · have h1 : c (a 0 r) * c (a 1 r) * c (a 2 r) = 1 := by
      rw [← map_mul, ← map_mul, hprod, map_one]
    calc dl (δ 0) * c (a 0 r) * (dl (δ 1))⁻¹ * (dl (δ 1) * c (a 1 r) * (dl (δ 2))⁻¹) *
          (dl (δ 2) * c (a 2 r) * (dl (δ 0))⁻¹) =
          dl (δ 0) * (c (a 0 r) * c (a 1 r) * c (a 2 r)) * (dl (δ 0))⁻¹ := by group
      _ = 1 := by rw [h1]; group

/-- **The elements moving a point.** The invertible two by two matrices with nonzero lower left entry
have a filling on `v` points if the group `kˣ × kˣ` has a design of triples on `v` points. -/
theorem gl_exterior_fills [Finite k] {v : ℕ} (h : F v (kˣ × kˣ)) :
    Fills (Fin v) {g : GL₂ | g.1 1 0 ≠ 0} := by
  obtain ⟨ρ, h1, h2, -⟩ := gl_exterior_classes (k := k) v
  exact fills_of_directed ρ h1 h2 h

end HPT.Line

end
