-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.FreeCells
public import HPT.SixPoints

/-! # A six-point filling from one list of seeds (Lemma 17, Section 3.2) -/

@[expose] public section

universe u

namespace HPT

section

variable {G : Type u} [Group G] [Finite G] {c : G} {X : Set G} (hX : FourCells c X)
include hX

omit [Finite G] in
/-- Inversion on the cells. -/
theorem FourCells.exists_inv : ∃ J : Cells c X ≃ Cells c X, (∀ q, J (J q) = q) ∧
    ∀ q : Cells c X, ∀ x, q.1 = cls c x → (J q).1 = cls c x⁻¹ := by
  choose r hr hq using fun q : Cells c X => q.2
  let j : Cells c X → Cells c X := fun q => ⟨cls c (r q)⁻¹, _, hX.inv _ (hr q), rfl⟩
  have h1 : ∀ q : Cells c X, ∀ x, q.1 = cls c x → (j q).1 = cls c x⁻¹ := fun q x h =>
    cls_inv hX.sq ((hq q).symm.trans h)
  have h2 : ∀ q, j (j q) = q := fun q => Subtype.ext (by
    rw [h1 (j q) (r q)⁻¹ rfl, inv_inv, ← hq])
  exact ⟨⟨j, j, h2, h2⟩, h2, h1⟩

omit [Finite G] in
theorem FourCells.cls_mul {a : G} (hac : a * c = c * a) (x y : G) :
    cls c x = cls c y ↔ cls c (x * a) = cls c (y * a) := by
  have hsg : ∀ i, a * sg c i = sg c i * a := by
    intro i
    rcases zmod2_cases i with rfl | rfl
    · rw [sg_zero, mul_one, one_mul]
    · rw [sg_one, hac]
  rw [cls_eq_iff hX.sq, cls_eq_iff hX.sq]
  refine exists_congr fun i => exists_congr fun j => ?_
  rw [show sg c i * (x * a) * sg c j = sg c i * x * (a * sg c j) by group, hsg, ← mul_assoc,
    mul_left_inj]

/-- Right multiplication by an element that centralizes `c` permutes the cells. -/
theorem FourCells.exists_mul {a : G} (hac : a * c = c * a) (ha : ∀ x ∈ X, x * a ∈ X) :
    ∃ M : Cells c X ≃ Cells c X, ∀ q : Cells c X, ∀ x, q.1 = cls c x → (M q).1 = cls c (x * a) := by
  choose r hr hq using fun q : Cells c X => q.2
  let m : Cells c X → Cells c X := fun q => ⟨cls c (r q * a), _, ha _ (hr q), rfl⟩
  have hinj : Function.Injective m := by
    intro q q' h
    have := (hX.cls_mul hac _ _).2 (congrArg Subtype.val h)
    exact Subtype.ext ((hq q).trans (this.trans (hq q').symm))
  exact ⟨Equiv.ofBijective m (Finite.injective_iff_bijective.1 hinj), fun q x h =>
    (hX.cls_mul hac _ _).1 ((hq q).symm.trans h)⟩

/-- A function on the cells with values in the field of two elements has sum zero if it is constant on
orbits of even size. -/
theorem FourCells.sum_eq_zero [Fintype (Cells c X)] {a b : G} (hac : a * c = c * a)
    (hbc : b * c = c * b) (haX : ∀ x ∈ X, x * a ∈ X) (hbX : ∀ x ∈ X, x * b ∈ X)
    (heven : ∀ x ∈ X, Even (Nat.card
      {Y : Set G // ∃ w ∈ Subgroup.closure {a, b}, Y = cls c (x * w)}))
    (A : Cells c X → ZMod 2)
    (hA : ∀ q q' : Cells c X, ∀ x, q.1 = cls c x → (q'.1 = cls c (x * a) ∨ q'.1 = cls c (x * b)) →
      A q' = A q) : ∑ q, A q = 0 := by
  classical
  let D := Subgroup.closure ({a, b} : Set G)
  -- `A` is constant along the generated subgroup
  let Pr : G → Prop := fun w => ∀ x ∈ X, x * w ∈ X ∧
    ∀ q q' : Cells c X, q.1 = cls c x → q'.1 = cls c (x * w) → A q' = A q
  have hmul : ∀ v w, Pr v → Pr w → Pr (v * w) := by
    intro v w hv hw x hx
    obtain ⟨h1, h2⟩ := hv x hx
    obtain ⟨h3, h4⟩ := hw _ h1
    rw [← mul_assoc]
    exact ⟨h3, fun q q' h h' => (h4 ⟨_, _, h1, rfl⟩ q' rfl h').trans (h2 q _ h rfl)⟩
  have hone : Pr 1 := by
    intro x hx
    rw [mul_one]
    exact ⟨hx, fun q q' h h' => congrArg A (Subtype.ext (h'.trans h.symm))⟩
  have hP : ∀ w ∈ D, Pr w := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      rcases hw with rfl | rfl
      · exact fun x hx => ⟨haX x hx, fun q q' h h' => hA q q' x h (Or.inl h')⟩
      · exact fun x hx => ⟨hbX x hx, fun q q' h h' => hA q q' x h (Or.inr h')⟩
    | one => exact hone
    | mul v w _ _ h1 h2 => exact hmul v w h1 h2
    | inv w _ h1 =>
      have hpow : ∀ n, Pr (w ^ n) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]
          exact hone
        | succ n ih =>
          rw [pow_succ]
          exact hmul _ _ ih h1
      have : w⁻¹ = w ^ (orderOf w - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos w),
          pow_orderOf_eq_one]
      rw [this]
      exact hpow _
  have hDc : ∀ w ∈ D, w * c = c * w := by
    have : D ≤ Subgroup.centralizer {c} := by
      refine (Subgroup.closure_le _).2 ?_
      rintro w (rfl | rfl)
      · exact Subgroup.mem_centralizer_singleton_iff.2 hac
      · exact Subgroup.mem_centralizer_singleton_iff.2 hbc
    exact fun w hw => Subgroup.mem_centralizer_singleton_iff.1 (this hw)
  -- the orbits
  let O : G → Set (Set G) := fun x => {Y | ∃ w ∈ D, Y = cls c (x * w)}
  have hO1 : ∀ x y, cls c x = cls c y → O x = O y := by
    have : ∀ x y, cls c x = cls c y → O x ⊆ O y := by
      rintro x y h _ ⟨w, hw, rfl⟩
      exact ⟨w, hw, (hX.cls_mul (hDc w hw) x y).1 h⟩
    exact fun x y h => (this x y h).antisymm (this y x h.symm)
  have hO2 : ∀ x, ∀ w ∈ D, O (x * w) = O x := by
    intro x w hw
    ext Y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨w * v, D.mul_mem hw hv, by rw [mul_assoc]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨w⁻¹ * v, D.mul_mem (D.inv_mem hw) hv, by group⟩
  choose r hr hq using fun q : Cells c X => q.2
  let orb : Cells c X → Set (Set G) := fun q => O (r q)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image orb)
    (fun q _ => Finset.mem_image_of_mem orb (Finset.mem_univ q))]
  refine Finset.sum_eq_zero fun o ho => ?_
  obtain ⟨q₀, -, rfl⟩ := Finset.mem_image.1 ho
  have hfib : ∀ q, orb q = orb q₀ ↔ q.1 ∈ O (r q₀) := by
    intro q
    constructor
    · intro h
      change O (r q) = O (r q₀) at h
      rw [← h]
      exact ⟨1, D.one_mem, by rw [mul_one]; exact hq q⟩
    · rintro ⟨w, hw, h⟩
      exact (hO1 _ _ ((hq q).symm.trans h)).trans (hO2 _ w hw)
  have hval : ∀ q ∈ Finset.univ.filter fun q => orb q = orb q₀, A q = A q₀ := by
    intro q hqm
    obtain ⟨w, hw, h⟩ := (hfib q).1 (Finset.mem_filter.1 hqm).2
    exact (hP w hw _ (hr q₀)).2 q₀ q (hq q₀) h
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun q => orb q = orb q₀).card =
      Nat.card {Y : Set G // ∃ w ∈ D, Y = cls c (r q₀ * w)} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨q.1.1, (hfib q.1).1 q.2⟩) ⟨?_, ?_⟩)
    · intro q q' h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
    · rintro ⟨Y, w, hw, rfl⟩
      exact ⟨⟨⟨_, _, (hP w hw _ (hr q₀)).1, rfl⟩, (hfib _).2 ⟨w, hw, rfl⟩⟩, rfl⟩
  rw [hcard, (ZMod.natCast_eq_zero_iff_even).2 (heven _ (hr q₀)), zero_mul]

omit hX [Finite G] in
theorem Fills.of_equiv {P P' : Type} (e : P ≃ P') (h : Fills P X) : Fills P' X := by
  obtain ⟨ι, hι, S, g, hS, hm, hd⟩ := h
  refine ⟨ι, hι, fun r => (S r).map e.toEmbedding, fun r p => g r (e.symm p),
    fun r => by rw [Finset.card_map]; exact hS r, fun i j hij r h1 h2 => ?_, fun i j hij x hx => ?_⟩
  · rw [Finset.mem_map_equiv] at h1 h2
    exact hm _ _ (fun h => hij (e.symm.injective h)) r h1 h2
  · rw [← hd (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h)) x hx]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
    simp only [Finset.mem_map_equiv]

end

namespace Six

/-- The two faces on each of the fifteen pairs. -/
def f₁ : Fin 3 × Fin 5 → Bool × Fin 5
  | (0, i) => (true, i)
  | (1, i) => (false, i)
  | (2, i) => (false, i)

def f₂ : Fin 3 × Fin 5 → Bool × Fin 5
  | (0, i) => (true, i + 4)
  | (1, i) => (true, i)
  | (2, i) => (false, i + 2)

theorem mem_face : ∀ a f, (hd a ∈ face f ∧ tl a ∈ face f) ↔ (f = f₁ a ∨ f = f₂ a) := by
  decide +kernel

theorem three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

theorem faces_ne : ∀ a, f₁ a ≠ f₂ a := by decide

theorem faces_cover : ∀ f, ∃ a, f = f₁ a ∨ f = f₂ a := by decide

end Six

open Six in
/-- **Six points.** Take one list of seeds that exhausts the cells once in each position. Let `α` and
`β` centralize `c` and act on the cells by right multiplication, such that every orbit of the group
they generate has even size. Then the union of the cells has a filling on six points. -/
theorem free_six {G : Type u} [Group G] [Finite G] {c : G} {X : Set G} (hX : FourCells c X)
    {L : Type u} {a b d : L → G} (hL : SeedList c X a b d) {α β : G} (hαc : α * c = c * α)
    (hβc : β * c = c * β) (hαX : ∀ x ∈ X, x * α ∈ X) (hβX : ∀ x ∈ X, x * β ∈ X)
    (heven : ∀ x ∈ X, Even (Nat.card
      {Y : Set G // ∃ w ∈ Subgroup.closure {α, β}, Y = cls c (x * w)})) : Fills (Fin 6) X := by
  classical
  have := Fintype.ofFinite (Cells c X)
  obtain ⟨ea, hea⟩ := exists_cells_equiv a hL.mem_a hL.once_a
  obtain ⟨eb, heb⟩ := exists_cells_equiv b hL.mem_b hL.once_b
  obtain ⟨ed, hed⟩ := hX.exists_cells_equiv_inv d hL.mem_d hL.once_d
  obtain ⟨J, hJJ, hJ⟩ := hX.exists_inv
  obtain ⟨Mα, hMα⟩ := hX.exists_mul hαc hαX
  obtain ⟨Mβ, hMβ⟩ := hX.exists_mul hβc hβX
  obtain ⟨bt, hbt, hbti⟩ := hX.exists_bit
  -- the list in outgoing form, indexed by the cell of the first quotient
  let U : Cells c X → G := fun x => a (ea.symm x)
  let V₀ : Cells c X → G := fun x => (d (ea.symm x))⁻¹
  have hU : ∀ x, x.1 = cls c (U x) := fun x => by rw [← hea, Equiv.apply_symm_apply]
  have hUX : ∀ x, U x ∈ X := fun x => hL.mem_a _
  have hUV : ∀ x, (U x)⁻¹ * V₀ x = b (ea.symm x) := fun x => by
    have := hL.prod (ea.symm x)
    change (a _)⁻¹ * (d _)⁻¹ = _
    rw [← mul_inv_rev, inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one]
    calc d (ea.symm x) * a (ea.symm x) * b (ea.symm x) =
        d (ea.symm x) * (a (ea.symm x) * b (ea.symm x) * d (ea.symm x)) * (d (ea.symm x))⁻¹ := by
          group
      _ = 1 := by rw [this]; group
  let f : Cells c X ≃ Cells c X := ea.symm.trans ed
  have hf : ∀ x, (f x).1 = cls c (V₀ x) := fun x => hed _
  let z : Cells c X ≃ Cells c X := ea.symm.trans eb
  have hz : ∀ x, (z x).1 = cls c ((U x)⁻¹ * V₀ x) := fun x => by
    rw [hUV]
    exact heb _
  have hVX : ∀ x, V₀ x ∈ X := fun x => hX.inv _ (hL.mem_d _)
  have hWX : ∀ x, (U x)⁻¹ * V₀ x ∈ X := fun x => by
    rw [hUV]
    exact hL.mem_b _
  let V : Fin 5 → Cells c X → G :=
    ![fun x => V₀ x * β, V₀, V₀, V₀, fun x => V₀ x * α]
  let fe : Fin 5 → Cells c X ≃ Cells c X := ![f.trans Mβ, f, f, f, f.trans Mα]
  let ze : Fin 5 → Cells c X ≃ Cells c X := ![z.trans Mβ, z, z, z, z.trans Mα]
  have hfe : ∀ i x, (fe i x).1 = cls c (V i x) := by
    intro i x
    fin_cases i
    exacts [hMβ _ _ (hf x), hf x, hf x, hf x, hMα _ _ (hf x)]
  have hze : ∀ i x, (ze i x).1 = cls c ((U x)⁻¹ * V i x) := by
    intro i x
    fin_cases i
    · change _ = cls c ((U x)⁻¹ * (V₀ x * β))
      rw [← mul_assoc]
      exact hMβ _ _ (hz x)
    · exact hz x
    · exact hz x
    · exact hz x
    · change _ = cls c ((U x)⁻¹ * (V₀ x * α))
      rw [← mul_assoc]
      exact hMα _ _ (hz x)
  have hVi : ∀ i x, V i x ∈ X := by
    intro i x
    fin_cases i
    exacts [hβX _ (hVX x), hVX x, hVX x, hVX x, hαX _ (hVX x)]
  have hWi : ∀ i x, (U x)⁻¹ * V i x ∈ X := by
    intro i x
    fin_cases i
    · change (U x)⁻¹ * (V₀ x * β) ∈ X
      rw [← mul_assoc]
      exact hβX _ (hWX x)
    · exact hWX x
    · exact hWX x
    · exact hWX x
    · change (U x)⁻¹ * (V₀ x * α) ∈ X
      rw [← mul_assoc]
      exact hαX _ (hWX x)
  -- the outgoing quotients of a row and their cells
  let rA : Bool × Fin 5 → Cells c X → G
    | (true, i) => ![V 0, U, U, U, U] i
    | (false, _) => U
  let rB : Bool × Fin 5 → Cells c X → G
    | (true, i) => ![U, V 1, V 2, V 3, V 4] i
    | (false, i) => V i
  let pA : Bool × Fin 5 → Cells c X ≃ Cells c X
    | (true, i) => ![fe 0, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _] i
    | (false, _) => Equiv.refl _
  let pB : Bool × Fin 5 → Cells c X ≃ Cells c X
    | (true, i) => ![Equiv.refl _, fe 1, fe 2, fe 3, fe 4] i
    | (false, i) => fe i
  let pZ : Bool × Fin 5 → Cells c X ≃ Cells c X
    | (true, i) => ![(ze 0).trans J, ze 1, ze 2, ze 3, ze 4] i
    | (false, i) => ze i
  have hinv0 : ∀ x, (V 0 x)⁻¹ * U x = ((U x)⁻¹ * V 0 x)⁻¹ := fun x => by group
  have hpA : ∀ t x, (pA t x).1 = cls c (rA t x) := by
    rintro ⟨t, i⟩ x
    cases t
    · exact hU x
    · fin_cases i
      exacts [hfe 0 x, hU x, hU x, hU x, hU x]
  have hpB : ∀ t x, (pB t x).1 = cls c (rB t x) := by
    rintro ⟨t, i⟩ x
    cases t
    · exact hfe i x
    · fin_cases i
      exacts [hU x, hfe 1 x, hfe 2 x, hfe 3 x, hfe 4 x]
  have hpZ : ∀ t x, (pZ t x).1 = cls c ((rA t x)⁻¹ * rB t x) := by
    rintro ⟨t, i⟩ x
    cases t
    · exact hze i x
    · fin_cases i
      · change (J (ze 0 x)).1 = cls c ((V 0 x)⁻¹ * U x)
        rw [hinv0]
        exact hJ _ _ (hze 0 x)
      · exact hze 1 x
      · exact hze 2 x
      · exact hze 3 x
      · exact hze 4 x
  have hrA : ∀ t x, rA t x ∈ X := by
    rintro ⟨t, i⟩ x
    cases t
    · exact hUX x
    · fin_cases i
      exacts [hVi 0 x, hUX x, hUX x, hUX x, hUX x]
  have hrB : ∀ t x, rB t x ∈ X := by
    rintro ⟨t, i⟩ x
    cases t
    · exact hVi i x
    · fin_cases i
      exacts [hUX x, hVi 1 x, hVi 2 x, hVi 3 x, hVi 4 x]
  have hrZ : ∀ t x, (rA t x)⁻¹ * rB t x ∈ X := by
    rintro ⟨t, i⟩ x
    cases t
    · exact hWi i x
    · fin_cases i
      · change (V 0 x)⁻¹ * U x ∈ X
        rw [hinv0]
        exact hX.inv _ (hWi 0 x)
      · exact hWi 1 x
      · exact hWi 2 x
      · exact hWi 3 x
      · exact hWi 4 x
  let g : (Bool × Fin 5) × Cells c X → Pt → G := fun r => lab r.1.2 (rA r.1 r.2) (rB r.1 r.2)
  let W₁ : Fin 3 × Fin 5 → Cells c X → G
    | (0, i) => rA (true, i)
    | (1, i) => fun x => (rA (false, i) x)⁻¹ * rB (false, i) x
    | (2, i) => rA (false, i)
  let W₂ : Fin 3 × Fin 5 → Cells c X → G
    | (0, i) => rB (true, i + 4)
    | (1, i) => fun x => (rA (true, i) x)⁻¹ * rB (true, i) x
    | (2, i) => fun x => (rB (false, i + 2) x)⁻¹
  let e₁ : Fin 3 × Fin 5 → Cells c X ≃ Cells c X
    | (0, i) => pA (true, i)
    | (1, i) => pZ (false, i)
    | (2, i) => pA (false, i)
  let e₂ : Fin 3 × Fin 5 → Cells c X ≃ Cells c X
    | (0, i) => pB (true, i + 4)
    | (1, i) => pZ (true, i)
    | (2, i) => (pB (false, i + 2)).trans J
  have e41 : ∀ i : Fin 5, i + 4 + 1 = i := by decide
  have e21 : ∀ i : Fin 5, i + 2 + 1 = i + 3 := by decide
  have e23 : ∀ i : Fin 5, i + 2 + 3 = i := by decide
  refine Fills.of_equiv (finSuccEquiv 5).symm ?_
  refine cells_scheme hX hd_ne_tl slot slot_unique face_card mem_face faces_ne faces_cover g W₁ W₂
    ?_ ?_ ?_ ?_ e₁ e₂ ?_ ?_ bt hbt fun T hT => ?_
  · rintro ⟨k, i⟩ x
    rcases three k with rfl | rfl | rfl
    exacts [hrA (true, i) x, hrZ (false, i) x, hrA (false, i) x]
  · rintro ⟨k, i⟩ x
    rcases three k with rfl | rfl | rfl
    exacts [hrB (true, i + 4) x, hrZ (true, i) x, hX.inv _ (hrB (false, i + 2) x)]
  · rintro ⟨k, i⟩ x
    rcases three k with rfl | rfl | rfl
    · change lab i _ _ none * (lab i _ _ (some i))⁻¹ = _
      rw [lab_none, lab_fst, inv_inv, one_mul]
      rfl
    · change lab i _ _ (some i) * (lab i _ _ (some (i + 1)))⁻¹ = _
      rw [lab_fst, lab_snd, inv_inv]
      rfl
    · change lab i _ _ (some (i + 3)) * (lab i _ _ (some i))⁻¹ = _
      rw [lab_far, lab_fst, inv_inv, one_mul]
      rfl
  · rintro ⟨k, i⟩ x
    rcases three k with rfl | rfl | rfl
    · have h := lab_snd (i + 4) (rA (true, i + 4) x) (rB (true, i + 4) x)
      rw [e41] at h
      change lab (i + 4) (rA (true, i + 4) x) (rB (true, i + 4) x) none *
        (lab (i + 4) (rA (true, i + 4) x) (rB (true, i + 4) x) (some i))⁻¹ = _
      rw [lab_none, h, inv_inv, one_mul]
    · change lab i _ _ (some i) * (lab i _ _ (some (i + 1)))⁻¹ = _
      rw [lab_fst, lab_snd, inv_inv]
      rfl
    · have h := lab_snd (i + 2) (rA (false, i + 2) x) (rB (false, i + 2) x)
      have h' := lab_far (i + 2) (rA (false, i + 2) x) (rB (false, i + 2) x)
      rw [e21] at h
      rw [e23] at h'
      change lab (i + 2) (rA (false, i + 2) x) (rB (false, i + 2) x) (some (i + 3)) *
        (lab (i + 2) (rA (false, i + 2) x) (rB (false, i + 2) x) (some i))⁻¹ = _
      rw [h, h', inv_one, mul_one]
  · rintro ⟨k, i⟩ x
    rcases three k with rfl | rfl | rfl
    exacts [hpA (true, i) x, hpZ (false, i) x, hpA (false, i) x]
  · rintro ⟨k, i⟩ x
    rcases three k with rfl | rfl | rfl
    exacts [hpB (true, i + 4) x, hpZ (true, i) x, hJ _ _ (hpB (false, i + 2) x)]
  -- all faces carry the same function, and it is constant on orbits
  have spoke : ∀ i q, T (true, i) ((pA (true, i)).symm q) = T (true, i + 4) ((pB (true, i + 4)).symm q) :=
    fun i q => hT (0, i) q
  have side : ∀ i q, T (false, i) ((pZ (false, i)).symm q) = T (true, i) ((pZ (true, i)).symm q) :=
    fun i q => hT (1, i) q
  have diag : ∀ i q, T (false, i) ((pA (false, i)).symm q) =
      T (false, i + 2) (((pB (false, i + 2)).trans J).symm q) := fun i q => hT (2, i) q
  let A : Fin 5 → Cells c X → ZMod 2 := fun i => T (false, i)
  have hO : ∀ i, i ≠ 0 → ∀ x, T (true, i) x = A i x := by
    intro i hi x
    have h1 : pZ (true, i) = pZ (false, i) := by
      fin_cases i
      exacts [absurd rfl hi, rfl, rfl, rfl, rfl]
    have := side i (pZ (false, i) x)
    rw [h1, Equiv.symm_apply_apply] at this
    exact this.symm
  have dg : ∀ i j, j = i + 2 → ∀ x, A i (J (fe j x)) = A j x := by
    rintro i _ rfl x
    have h := diag i (((pB (false, i + 2)).trans J) x)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have sp : ∀ i j, j = i + 1 → i ≠ 0 → j ≠ 0 → ∀ x, A j (fe i x) = A i x := by
    rintro i _ rfl hi hj x
    have e : i + 1 + 4 = i := by
      have : ∀ i : Fin 5, i + 1 + 4 = i := by decide
      exact this i
    have h1 : pA (true, i + 1) = Equiv.refl _ := by
      fin_cases i
      exacts [absurd rfl hi, rfl, rfl, rfl, absurd rfl hj]
    have h2 : pB (true, i) = fe i := by
      fin_cases i
      exacts [absurd rfl hi, rfl, rfl, rfl, rfl]
    have := spoke (i + 1) (fe i x)
    rw [e, h1, h2, Equiv.symm_apply_apply, hO _ hi] at this
    rw [← this]
    exact (hO _ hj _).symm
  have s12 : ∀ x, A 2 (f x) = A 1 x := sp 1 2 (by decide) (by decide) (by decide)
  have s23 : ∀ x, A 3 (f x) = A 2 x := sp 2 3 (by decide) (by decide) (by decide)
  have s34 : ∀ x, A 4 (f x) = A 3 x := sp 3 4 (by decide) (by decide) (by decide)
  have d41 : ∀ x, A 4 (J (f x)) = A 1 x := dg 4 1 (by decide)
  have d13 : ∀ x, A 1 (J (f x)) = A 3 x := dg 1 3 (by decide)
  have d24 : ∀ x, A 2 (J (Mα (f x))) = A 4 x := dg 2 4 (by decide)
  have d30 : ∀ x, A 3 (J (Mβ (f x))) = A 0 x := dg 3 0 (by decide)
  have d02 : ∀ x, A 0 (J (f x)) = A 2 x := dg 0 2 (by decide)
  have u1 : ∀ u, A 1 (J u) = A 4 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [d13, s34]
  have u2 : ∀ u, A 4 (J u) = A 2 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [d41, s12]
  have h12 : ∀ u, A 2 u = A 1 u := fun u => by rw [← u2, ← u1, hJJ]
  have hf1 : ∀ x, A 1 (f x) = A 1 x := fun x => by rw [← h12, s12]
  have h3 : ∀ u, A 3 u = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [s23, h12, hf1]
  have h4 : ∀ u, A 4 u = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [s34, h3, hf1]
  have hinv : ∀ u, A 1 (J u) = A 1 u := fun u => by rw [u1, h4]
  have h0 : ∀ u, A 0 u = A 1 u := by
    intro u
    obtain ⟨x, hx⟩ := f.surjective (J u)
    rw [← hJJ u, ← hx, d02, h12, hinv, hf1]
  have hα : ∀ u, A 1 (Mα u) = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [← hinv, ← h12, d24, h4, hf1]
  have hβ : ∀ u, A 1 (Mβ u) = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [← hinv, ← h3, d30, h0, hf1]
  have five : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have hA : ∀ i u, A i u = A 1 u := by
    intro i u
    rcases five i with rfl | rfl | rfl | rfl | rfl
    exacts [h0 u, rfl, h12 u, h3 u, h4 u]
  have hall : ∀ t x, T t x = A 1 x := by
    rintro ⟨t, i⟩ x
    cases t
    · exact hA i x
    · by_cases hi : i = 0
      · subst hi
        have h := spoke 0 (fe 0 x)
        have h1 : (pA (true, 0)).symm (fe 0 x) = x := (fe 0).symm_apply_apply x
        rw [h1] at h
        obtain ⟨y, hy⟩ : ∃ y, (fe 4).symm (fe 0 x) = y := ⟨_, rfl⟩
        have h2 : (pB (true, 0 + 4)).symm (fe 0 x) = y := hy
        have h3' : Mα (f y) = Mβ (f x) := ((fe 4).symm_apply_eq.1 hy).symm
        rw [h, h2]
        refine (hO _ (by decide) _).trans ((hA _ _).trans ?_)
        rw [← hf1, ← hα, h3', hβ, hf1]
      · exact (hO i hi x).trans (hA i x)
  have hN : ∑ x, A 1 x = 0 := by
    refine hX.sum_eq_zero hαc hβc hαX hβX heven (A 1) ?_
    rintro q q' x hq (h | h)
    · rw [show q' = Mα q from Subtype.ext (h.trans (hMα q x hq).symm), hα]
    · rw [show q' = Mβ q from Subtype.ext (h.trans (hMβ q x hq).symm), hβ]
  simp only [hall, hN, zero_add]
  -- the bits cancel
  let p := ∑ x, A 1 x * bt (U x)
  let q := fun i => ∑ x, A 1 x * bt (V i x)
  let w := fun i => ∑ x, A 1 x * bt ((U x)⁻¹ * V i x)
  have v₁ : ∀ t, ∑ x, A 1 x * bt (W₁ t x) =
      match t with
      | (0, i) => ![q 0, p, p, p, p] i
      | (1, i) => w i
      | (2, _) => p := by
    rintro ⟨k, i⟩
    rcases three k with rfl | rfl | rfl
    · fin_cases i <;> rfl
    · rfl
    · rfl
  have v₂ : ∀ t, ∑ x, A 1 x * bt (W₂ t x) =
      match t with
      | (0, i) => ![q 4, p, q 1, q 2, q 3] i
      | (1, i) => w i
      | (2, i) => ![q 2, q 3, q 4, q 0, q 1] i := by
    rintro ⟨k, i⟩
    rcases three k with rfl | rfl | rfl
    · fin_cases i <;> rfl
    · fin_cases i
      · refine Finset.sum_congr rfl fun x _ => ?_
        change A 1 x * bt ((V 0 x)⁻¹ * U x) = A 1 x * bt ((U x)⁻¹ * V 0 x)
        rw [hinv0, hbti _ (hWi 0 x)]
      · rfl
      · rfl
      · rfl
      · rfl
    · have : ∀ j, ∑ x, A 1 x * bt (V j x)⁻¹ = q j := fun j =>
        Finset.sum_congr rfl fun x _ => by rw [hbti _ (hVi j x)]
      fin_cases i
      exacts [this 2, this 3, this 4, this 0, this 1]
  rw [Finset.sum_congr rfl fun t _ => congrArg₂ (· + ·) (v₁ t) (v₂ t), Fintype.sum_prod_type,
    Fin.sum_univ_three]
  simp only [Fin.sum_univ_five]
  change q 0 + q 4 + (p + p) + (p + q 1) + (p + q 2) + (p + q 3) +
    (w 0 + w 0 + (w 1 + w 1) + (w 2 + w 2) + (w 3 + w 3) + (w 4 + w 4)) +
    (p + q 2 + (p + q 3) + (p + q 4) + (p + q 0) + (p + q 1)) = 0
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (5 * p + q 0 + q 1 + q 2 + q 3 + q 4 + w 0 + w 1 + w 2 + w 3 + w 4) * two

end HPT

end
