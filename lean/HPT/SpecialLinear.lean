-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Expand
public import HPT.PlaneGL
public import HPT.Extension

/-! # The groups `SLₙ(q)`, `n ≥ 3`, for `q ≡ 1 (mod 12)` (part of Lemma 56)

The rows and columns are indexed by `Fin 2 ⊕ κ` with `κ` finite and nonempty. The stabilizer of the first
coordinate line maps onto the multiplicative group of the field. The elements that move this line are
assembled from the stabilizers of the planes through it. The theorems quoted from the literature enter
as explicit hypotheses. -/

@[expose] public section

universe u

open Matrix

namespace HPT.Linear

variable {k : Type u} [Field k]

section Stab

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrices of determinant one that map a subspace into itself. -/
def stab [Finite k] (M : Submodule k (ι → k)) : Subgroup (SpecialLinearGroup ι k) where
  carrier := {g | ∀ w ∈ M, g.1 *ᵥ w ∈ M}
  one_mem' := fun w hw => by
    change (1 : Matrix ι ι k) *ᵥ w ∈ M
    rwa [one_mulVec]
  mul_mem' := fun {g h} hg hh w hw => by
    change (g.1 * h.1) *ᵥ w ∈ M
    rw [← mulVec_mulVec]
    exact hg _ (hh w hw)
  inv_mem' := fun {g} hg w hw => by
    have h1 : ∀ n : ℕ, ∀ w ∈ M, (g ^ n).1 *ᵥ w ∈ M := by
      intro n
      induction n with
      | zero =>
        intro w hw
        rw [pow_zero]
        change (1 : Matrix ι ι k) *ᵥ w ∈ M
        rwa [one_mulVec]
      | succ n ih =>
        intro w hw
        rw [pow_succ]
        change ((g ^ n).1 * g.1) *ᵥ w ∈ M
        rw [← mulVec_mulVec]
        exact ih _ (hg w hw)
    have h2 : g⁻¹ = g ^ (Nat.card (SpecialLinearGroup ι k) - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel Nat.card_pos]
      exact pow_card_eq_one'
    rw [h2]
    exact h1 _ w hw

theorem act_mul (g h : SpecialLinearGroup ι k) (w : ι → k) :
    (g * h).1 *ᵥ w = g.1 *ᵥ (h.1 *ᵥ w) := (mulVec_mulVec w g.1 h.1).symm

theorem act_inv (g : SpecialLinearGroup ι k) (w : ι → k) : g⁻¹.1 *ᵥ (g.1 *ᵥ w) = w := by
  rw [← act_mul, inv_mul_cancel]
  exact one_mulVec w

theorem act_inv' (g : SpecialLinearGroup ι k) (w : ι → k) : g.1 *ᵥ (g⁻¹.1 *ᵥ w) = w := by
  rw [← act_mul, mul_inv_cancel]
  exact one_mulVec w

/-- Two coordinates `i ≠ j` carry a copy of `SL₂` that fixes the other basis vectors. -/
theorem exists_embedding {κ : Type} [Fintype κ] [DecidableEq κ] {i j : Fin 2 ⊕ κ} (hij : i ≠ j) :
    ∃ ε : SpecialLinearGroup (Fin 2) k →* SpecialLinearGroup (Fin 2 ⊕ κ) k, Function.Injective ε ∧
      ∀ g x, x ≠ i → x ≠ j → ∀ y, (ε g).1 y x = if y = x then 1 else 0 := by
  obtain ⟨σ, hi, hj⟩ : ∃ σ : Equiv.Perm (Fin 2 ⊕ κ), σ i = Sum.inl 0 ∧ σ j = Sum.inl 1 := by
    let s := Equiv.swap i (Sum.inl 0)
    have hs : s i = Sum.inl 0 := Equiv.swap_apply_left _ _
    have h1 : (Sum.inl 0 : Fin 2 ⊕ κ) ≠ s j := by
      rw [← hs]
      exact fun h => hij (s.injective h)
    refine ⟨s.trans (Equiv.swap (s j) (Sum.inl 1)), ?_, ?_⟩
    · rw [Equiv.trans_apply, hs]
      exact Equiv.swap_apply_of_ne_of_ne h1 (by simp)
    · rw [Equiv.trans_apply]
      exact Equiv.swap_apply_left _ _
  let m : SpecialLinearGroup (Fin 2) k → Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) k := fun g =>
    (fromBlocks g.1 0 0 (1 : Matrix κ κ k)).submatrix σ σ
  have hm : ∀ g h, m (g * h) = m g * m h := by
    intro g h
    change (fromBlocks (g.1 * h.1) 0 0 1).submatrix σ σ = _
    simp only [m]
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp
  have hd : ∀ g, (m g).det = 1 := by
    intro g
    simp only [m]
    rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, g.2, det_one, one_mul]
  refine ⟨MonoidHom.mk' (fun g => ⟨m g, hd g⟩) fun g h => Subtype.ext (hm g h), fun g h e => ?_,
    fun g x hxi hxj y => ?_⟩
  · refine Subtype.ext (Matrix.ext fun a b => ?_)
    have h1 : m g (σ.symm (Sum.inl a)) (σ.symm (Sum.inl b)) =
        m h (σ.symm (Sum.inl a)) (σ.symm (Sum.inl b)) := by
      rw [show m g = m h from congrArg Subtype.val e]
    simpa [m] using h1
  · change fromBlocks g.1 0 0 (1 : Matrix κ κ k) (σ y) (σ x) = _
    have h1 : ∃ c, σ x = Sum.inr c := by
      rcases h : σ x with a | c
      · have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        rcases h2 a with rfl | rfl
        · exact absurd (σ.injective (h.trans hi.symm)) hxi
        · exact absurd (σ.injective (h.trans hj.symm)) hxj
      · exact ⟨c, rfl⟩
    obtain ⟨c, hc⟩ := h1
    have h3 : y = x ↔ σ y = Sum.inr c := by rw [← hc, σ.injective.eq_iff]
    rw [hc]
    simp only [h3]
    rcases σ y with a | b
    · simp
    · simp [Matrix.one_apply]

end Stab

/-- A group that contains `SL₂(q)`, `q ≡ 1 (mod 4)`, has no cyclic Sylow 2-subgroup. -/
theorem not_cyclicSylow2 [Finite k] (h4 : 4 ∣ Nat.card k - 1) {H : Type u} [Group H] [Finite H]
    (ε : SpecialLinearGroup (Fin 2) k →* H) (hε : Function.Injective ε) : ¬ CyclicSylow2 H := by
  intro hc
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
  have hu : 4 ∣ Nat.card kˣ := by rwa [Nat.card_units]
  have h1 := hc.odd_commutator (ε (Line.dg a)) (ε Line.wl)
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, Line.dg_commutator,
    orderOf_injective ε hε] at h1
  have h2 : orderOf (Line.dg (a * a)) = orderOf (a * a) := by
    rw [← orderOf_injective (Line.dgHom k) Line.dgHom_injective, ← Subgroup.orderOf_coe]
    rfl
  have h4 : orderOf (a * a) = Nat.card kˣ / 2 := by
    rw [← pow_two, orderOf_pow' a two_ne_zero, ha, Nat.gcd_eq_right (Dvd.dvd.trans (by norm_num) hu)]
  rw [h2, h4] at h1
  obtain ⟨m, hm⟩ := hu
  rw [hm, show 4 * m / 2 = 2 * m by omega] at h1
  exact absurd h1 (Nat.not_odd_iff_even.2 (even_two_mul _))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "SLₙ" => SpecialLinearGroup (Fin 2 ⊕ κ) k

variable (k κ) in
/-- The first coordinate line. -/
def pt : Submodule k (Fin 2 ⊕ κ → k) where
  carrier := {w | ∀ i, i ≠ Sum.inl 0 → w i = 0}
  add_mem' := fun ha hb i hi => by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hw i hi => by rw [Pi.smul_apply, hw i hi, smul_zero]

variable (k κ) in
/-- The plane of the first two coordinates. -/
def pl : Submodule k (Fin 2 ⊕ κ → k) where
  carrier := {w | ∀ i, w (Sum.inr i) = 0}
  add_mem' := fun ha hb i => by rw [Pi.add_apply, ha i, hb i, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c _ hw i => by rw [Pi.smul_apply, hw i, smul_zero]

omit [Fintype κ] [DecidableEq κ] in
theorem pt_le_pl : pt k κ ≤ pl k κ := fun _ hw i => hw (Sum.inr i) (by simp)

variable (k κ) in
/-- The first basis vector. -/
def e₀ : Fin 2 ⊕ κ → k := Pi.single (Sum.inl 0) 1

omit [Fintype κ] in
theorem e₀_mem : e₀ k κ ∈ pt k κ := fun _ hi => Pi.single_eq_of_ne hi _

omit [Fintype κ] in
theorem mem_pt {w : Fin 2 ⊕ κ → k} (hw : w ∈ pt k κ) : w = w (Sum.inl 0) • e₀ k κ := by
  funext i
  by_cases hi : i = Sum.inl 0
  · subst hi
    simp [e₀]
  · rw [hw i hi, Pi.smul_apply, show e₀ k κ i = 0 from Pi.single_eq_of_ne hi _, smul_zero]

omit [Fintype κ] [DecidableEq κ] in
/-- A vector of the plane is a multiple of a vector outside the line, up to the line. -/
theorem exists_sub {y w : Fin 2 ⊕ κ → k} (hy : y ∈ pl k κ) (hyp : y ∉ pt k κ) (hw : w ∈ pl k κ) :
    ∃ c : k, w - c • y ∈ pt k κ := by
  have h1 : y (Sum.inl 1) ≠ 0 := by
    intro h
    refine hyp fun i hi => ?_
    rcases i with a | b
    · have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases h2 a with rfl | rfl
      · exact absurd rfl hi
      · exact h
    · exact hy b
  refine ⟨w (Sum.inl 1) / y (Sum.inl 1), fun i hi => ?_⟩
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases i with a | b
  · have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h2 a with rfl | rfl
    · exact absurd rfl hi
    · rw [div_mul_cancel₀ _ h1, sub_self]
  · rw [hw b, hy b, mul_zero, sub_zero]

theorem mulVec_e₀ (A : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) k) (i) : (A *ᵥ e₀ k κ) i = A i (Sum.inl 0) := by
  simp [e₀]

section

variable [Finite k]

theorem mem_stab_pt {g : SLₙ} : g ∈ stab (pt k κ) ↔ g.1 *ᵥ e₀ k κ ∈ pt k κ := by
  refine ⟨fun h => h _ e₀_mem, fun h w hw => ?_⟩
  rw [mem_pt hw, mulVec_smul]
  exact (pt k κ).smul_mem _ h

theorem of_moves {x : SLₙ} (hx : x ∈ stab (pl k κ)) (hxp : x ∉ stab (pt k κ)) {a b x' : SLₙ}
    (ha : a ∈ stab (pt k κ)) (hb : b ∈ stab (pt k κ)) (hx' : x' ∈ stab (pl k κ))
    (h : a * x = x' * b) : a ∈ stab (pl k κ) := by
  intro w hw
  have h1 : x.1 *ᵥ e₀ k κ ∉ pt k κ := fun h => hxp (mem_stab_pt.2 h)
  obtain ⟨c, hc⟩ := exists_sub (hx _ (pt_le_pl e₀_mem)) h1 hw
  have h2 : w = (w - c • x.1 *ᵥ e₀ k κ) + c • x.1 *ᵥ e₀ k κ := (sub_add_cancel _ _).symm
  rw [h2, mulVec_add, mulVec_smul, ← act_mul, h, act_mul]
  exact (pl k κ).add_mem (pt_le_pl (ha _ hc))
    ((pl k κ).smul_mem _ (hx' _ (pt_le_pl (hb _ e₀_mem))))

/-- Every vector is moved into the plane by an element that fixes the line. -/
theorem exists_to_plane (v : Fin 2 ⊕ κ → k) : ∃ A : SLₙ, A ∈ stab (pt k κ) ∧ A.1 *ᵥ v ∈ pl k κ := by
  classical
  -- the case of a nonzero second coordinate
  have main : ∀ v : Fin 2 ⊕ κ → k, v (Sum.inl 1) ≠ 0 →
      ∃ A : SLₙ, A ∈ stab (pt k κ) ∧ A.1 *ᵥ v ∈ pl k κ := by
    intro v hv
    let C : Matrix κ (Fin 2) k := Matrix.of fun i j => if j = 1 then -(v (Sum.inr i) / v (Sum.inl 1)) else 0
    refine ⟨⟨fromBlocks 1 0 C 1, by rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]⟩,
      mem_stab_pt.2 fun i hi => ?_, fun i => ?_⟩
    · rw [mulVec_e₀]
      rcases i with a | b
      · have : a ≠ 0 := fun h => hi (by rw [h])
        simp [this]
      · simp [C]
    · change (fromBlocks 1 0 C 1 *ᵥ v) (Sum.inr i) = 0
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp [C, Matrix.one_apply, hv]
  by_cases hv : v (Sum.inl 1) = 0
  swap
  · exact main v hv
  by_cases hv' : v ∈ pl k κ
  · exact ⟨1, (stab _).one_mem, by
      change (1 : Matrix _ _ k) *ᵥ v ∈ _
      rwa [one_mulVec]⟩
  obtain ⟨i, hi⟩ : ∃ i, v (Sum.inr i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hv' h
  let E : Matrix (Fin 2) κ k := Matrix.of fun a j => if a = 1 ∧ j = i then 1 else 0
  let A₀ : SLₙ := ⟨fromBlocks 1 E 0 1, by rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]⟩
  have h0 : A₀ ∈ stab (pt k κ) := mem_stab_pt.2 fun j hj => by
    rw [mulVec_e₀]
    rcases j with a | b
    · have : a ≠ 0 := fun h => hj (by rw [h])
      simp [A₀, this]
    · simp [A₀]
  have h1 : (A₀.1 *ᵥ v) (Sum.inl 1) = v (Sum.inr i) := by
    change (fromBlocks 1 E 0 1 *ᵥ v) (Sum.inl 1) = _
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    simp [E, Matrix.one_apply, hv]
  obtain ⟨A, hA, hAv⟩ := main (A₀.1 *ᵥ v) (by rwa [h1])
  exact ⟨A * A₀, (stab _).mul_mem hA h0, by rwa [act_mul]⟩

theorem exists_move {g : SLₙ} (hg : g ∉ stab (pt k κ)) :
    ∃ a ∈ stab (pt k κ), ∃ b ∈ stab (pt k κ), a⁻¹ * g * b ∈ stab (pl k κ) := by
  obtain ⟨A, hA, hAv⟩ := exists_to_plane (g.1 *ᵥ e₀ k κ)
  obtain ⟨C, hC, hCv⟩ := exists_to_plane (g⁻¹.1 *ᵥ e₀ k κ)
  refine ⟨A⁻¹, (stab _).inv_mem hA, C⁻¹, (stab _).inv_mem hC, ?_⟩
  rw [inv_inv]
  have key : ∀ (M : SLₙ), M ∈ stab (pt k κ) → ∀ (N g : SLₙ), N.1 *ᵥ (g.1 *ᵥ e₀ k κ) ∈ pl k κ →
      (N * g * M).1 *ᵥ e₀ k κ ∈ pl k κ := by
    intro M hM N g h
    rw [act_mul, act_mul, mem_pt (hM _ e₀_mem), mulVec_smul, mulVec_smul]
    exact (pl k κ).smul_mem _ h
  let x : SLₙ := A * g * C⁻¹
  have hx : x.1 *ᵥ e₀ k κ ∈ pl k κ := key _ ((stab _).inv_mem hC) A g hAv
  have hy : x⁻¹.1 *ᵥ e₀ k κ ∈ pl k κ := by
    have h1 : x⁻¹ = C * g⁻¹ * A⁻¹ := by
      simp only [x]
      group
    rw [h1]
    exact key _ ((stab _).inv_mem hA) C g⁻¹ hCv
  have hyp : x⁻¹.1 *ᵥ e₀ k κ ∉ pt k κ := by
    intro h
    have h1 : x ∈ stab (pt k κ) := (stab _).inv_mem_iff.1 (mem_stab_pt.2 h)
    refine hg ?_
    have h2 := (stab (pt k κ)).mul_mem ((stab _).mul_mem ((stab _).inv_mem hA) h1) hC
    have h3 : A⁻¹ * x * C = g := by
      simp only [x]
      group
    rwa [h3] at h2
  intro w hw
  obtain ⟨c, hc⟩ := exists_sub hy hyp hw
  have h2 : w = (w - c • x⁻¹.1 *ᵥ e₀ k κ) + c • x⁻¹.1 *ᵥ e₀ k κ := (sub_add_cancel _ _).symm
  change x.1 *ᵥ w ∈ pl k κ
  rw [h2, mulVec_add, mulVec_smul, act_inv', mem_pt hc, mulVec_smul]
  exact (pl k κ).add_mem ((pl k κ).smul_mem _ hx) ((pl k κ).smul_mem _ (pt_le_pl e₀_mem))

theorem column_pl {g : SLₙ} (hg : g ∈ stab (pl k κ)) (i : κ) (a : Fin 2) :
    g.1 (Sum.inr i) (Sum.inl a) = 0 := by
  have h1 := hg (Pi.single (Sum.inl a) 1) (fun i => by simp) i
  simpa using h1

variable (k κ) in
/-- The action of the plane stabilizer on the plane. -/
def onPlane : stab (pl k κ) →* GeneralLinearGroup (Fin 2) k :=
  MonoidHom.toHomUnits
    { toFun := fun g => g.1.1.submatrix Sum.inl Sum.inl
      map_one' := by
        ext a b
        change (1 : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) k) (Sum.inl a) (Sum.inl b) = _
        simp [Matrix.one_apply]
      map_mul' := fun g h => by
        ext a b
        change (g.1.1 * h.1.1) (Sum.inl a) (Sum.inl b) = _
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp [column_pl h.2] }

theorem onPlane_apply (g : stab (pl k κ)) (a b : Fin 2) :
    (onPlane k κ g).1 a b = g.1.1 (Sum.inl a) (Sum.inl b) := rfl

theorem onPlane_surjective [Nonempty κ] : Function.Surjective (onPlane k κ) := by
  intro A
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  let D : Matrix κ κ k := Matrix.diagonal fun i => if i = i₀ then ((GeneralLinearGroup.det A)⁻¹ : kˣ) else 1
  have hD : D.det = ((GeneralLinearGroup.det A)⁻¹ : kˣ) := by
    rw [det_diagonal, Finset.prod_ite_eq' Finset.univ i₀]
    simp
  have hdet : (fromBlocks A.1 0 0 D).det = 1 := by
    rw [det_fromBlocks_zero₂₁, hD]
    exact Units.mul_inv (GeneralLinearGroup.det A)
  refine ⟨⟨⟨fromBlocks A.1 0 0 D, hdet⟩, fun w hw i => ?_⟩, Units.ext (Matrix.ext fun a b => rfl)⟩
  change (fromBlocks A.1 0 0 D *ᵥ w) (Sum.inr i) = 0
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp [hw _]

/-- The kernel on the plane has a complete mapping. -/
theorem onPlane_ker
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h4 : 4 ∣ Nat.card k - 1) : HasCompleteMapping (onPlane k κ).ker := by
  have hcol : ∀ g : (onPlane k κ).ker, ∀ a b, g.1.1.1 (Sum.inl a) (Sum.inl b) = if a = b then 1 else 0 := by
    intro g a b
    rw [← onPlane_apply, show onPlane k κ g.1 = 1 from g.2]
    exact Matrix.one_apply
  by_cases hκ : ∃ i j : κ, i ≠ j
  · obtain ⟨i, j, hij⟩ := hκ
    obtain ⟨ε, hε, hεc⟩ := exists_embedding (k := k) (i := Sum.inr i) (j := Sum.inr j)
      (fun h => hij (Sum.inr.inj h))
    have h1 : ∀ g, ε g ∈ stab (pl k κ) := by
      intro g w hw i'
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp [hw _, hεc g (Sum.inl _) (by simp) (by simp)]
    let f : SpecialLinearGroup (Fin 2) k →* (onPlane k κ).ker :=
      (ε.codRestrict _ h1).codRestrict _ fun g => by
        rw [MonoidHom.mem_ker]
        refine Units.ext (Matrix.ext fun a b => ?_)
        rw [onPlane_apply]
        change (ε g).1 (Sum.inl a) (Sum.inl b) = _
        rw [hεc g (Sum.inl b) (by simp) (by simp)]
        change _ = (1 : Matrix (Fin 2) (Fin 2) k) a b
        simp [Matrix.one_apply]
    exact hHP _ (not_cyclicSylow2 h4 f fun g h e =>
      hε (congrArg (fun x : (onPlane k κ).ker => x.1.1) e))
  · push Not at hκ
    refine hasCompleteMapping_of_odd ?_
    -- the kernel embeds in a vector space
    have hlast : ∀ g : (onPlane k κ).ker, ∀ i j, g.1.1.1 (Sum.inr i) (Sum.inr j) = 1 := by
      intro g i j
      have hu : Unique κ := ⟨⟨i⟩, fun x => hκ x i⟩
      have hd := g.1.1.2
      rw [← fromBlocks_toBlocks g.1.1.1, show g.1.1.1.toBlocks₂₁ = 0 from
        Matrix.ext fun i a => column_pl g.1.2 i a, det_fromBlocks_zero₂₁,
        show g.1.1.1.toBlocks₁₁ = 1 from Matrix.ext fun a b => (hcol g a b).trans Matrix.one_apply.symm,
        det_one, one_mul, det_unique] at hd
      rw [hκ i default, hκ j default]
      exact hd
    let f : (onPlane k κ).ker →* Multiplicative (Fin 2 → κ → k) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd fun a j => g.1.1.1 (Sum.inl a) (Sum.inr j))
        fun g h => by
          rw [← ofAdd_add]
          refine congrArg Multiplicative.ofAdd (funext fun a => funext fun j => ?_)
          change (g.1.1.1 * h.1.1.1) (Sum.inl a) (Sum.inr j) = _
          have h5 : ∑ x : κ, g.1.1.1 (Sum.inl a) (Sum.inr x) * 1 = g.1.1.1 (Sum.inl a) (Sum.inr j) := by
            rw [Finset.sum_eq_single j (fun b _ hb => absurd (hκ b j) hb)
              (fun h => absurd (Finset.mem_univ j) h), mul_one]
          rw [Matrix.mul_apply, Fintype.sum_sum_type]
          simp only [hcol, hlast, Pi.add_apply]
          rw [h5]
          simp [add_comm]
    have hf : Function.Injective f := by
      intro g h e
      have e1 : ∀ a j, g.1.1.1 (Sum.inl a) (Sum.inr j) = h.1.1.1 (Sum.inl a) (Sum.inr j) := fun a j =>
        congrFun (congrFun (congrArg Multiplicative.toAdd e) a) j
      refine Subtype.ext (Subtype.ext (Subtype.ext (Matrix.ext fun x y => ?_)))
      rcases x with a | i <;> rcases y with b | j
      · rw [hcol, hcol]
      · exact e1 a j
      · rw [column_pl g.1.2, column_pl h.1.2]
      · rw [hlast, hlast]
    refine Odd.of_dvd_nat ?_ (Subgroup.card_dvd_of_injective f hf)
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fun]
    refine (Odd.pow ?_).pow
    have h1 : 0 < Nat.card k := Nat.card_pos
    rw [Nat.odd_iff]
    omega

variable (k κ) in
/-- The eigenvalue on the line. -/
def onLine : stab (pt k κ) →* kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => g.1.1 (Sum.inl 0) (Sum.inl 0)
      map_one' := by
        change (1 : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) k) _ _ = 1
        exact Matrix.one_apply_eq _
      map_mul' := fun g h => by
        change (g.1.1 * h.1.1) _ _ = _
        rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl 0)]
        · intro b _ hb
          rw [← mulVec_e₀ h.1.1 b, (mem_stab_pt.1 h.2) b hb, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h }

theorem onLine_apply (g : stab (pt k κ)) : (onLine k κ g : k) = g.1.1 (Sum.inl 0) (Sum.inl 0) := rfl

theorem onLine_surjective : Function.Surjective (onLine k κ) := by
  intro a
  refine ⟨⟨⟨fromBlocks (Line.dg a).1 0 0 1, by
    rw [det_fromBlocks_zero₂₁, det_one, (Line.dg a).2, one_mul]⟩, mem_stab_pt.2 fun i hi => ?_⟩,
    Units.ext rfl⟩
  rw [mulVec_e₀]
  rcases i with b | c
  · have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases h2 b with rfl | rfl
    · exact absurd rfl hi
    · rfl
  · rfl

theorem onLine_ker [Nonempty κ] (h4 : 4 ∣ Nat.card k - 1) : ¬ CyclicSylow2 (onLine k κ).ker := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  obtain ⟨ε, hε, hεc⟩ := exists_embedding (k := k) (i := Sum.inl 1) (j := Sum.inr i₀) (by simp)
  have h1 : ∀ g, ε g ∈ stab (pt k κ) := fun g => mem_stab_pt.2 fun i hi => by
    rw [mulVec_e₀, hεc g _ (by simp) (by simp), ite_eq_right hi]
  let f : SpecialLinearGroup (Fin 2) k →* (onLine k κ).ker :=
    (ε.codRestrict _ h1).codRestrict _ fun g => by
      rw [MonoidHom.mem_ker]
      refine Units.ext ?_
      rw [onLine_apply]
      change (ε g).1 (Sum.inl 0) (Sum.inl 0) = 1
      rw [hεc g _ (by simp) (by simp), ite_eq_left rfl]
  exact not_cyclicSylow2 h4 f fun g h e => hε (congrArg (fun x : (onLine k κ).ker => x.1.1) e)

/-- **The groups `SLₙ(q)`, `n ≥ 3` and `q ≡ 1 (mod 12)`,** satisfy the conjecture: for `v ≥ 4` and
`t ≥ 1` a design exists exactly when the three conditions hold. Here `n = 2 + |κ|`. When `n` is prime to
`q - 1` this group is the simple group `PSLₙ(q)`, which is not proved here. The quoted results, as
hypotheses, are those of `solvable_satisfies`. -/
theorem special_linear_satisfies [Nonempty κ]
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (hk : 12 ∣ Nat.card k - 1) : Satisfies SLₙ := by
  have h4 : 4 ∣ Nat.card k - 1 := Dvd.dvd.trans (by norm_num) hk
  have hu : 12 ∣ Nat.card kˣ := by rwa [Nat.card_units]
  have hcom : ∀ (A : Type u) [CommGroup A] [Finite A], Satisfies A := fun A _ _ =>
    solvable_satisfies hHP h23 h3' h4568 A (Group.isSolvable_of_comm mul_comm)
  obtain ⟨p4, p5, p6, p8⟩ := (hcom (kˣ × kˣ)).four_values (by
    rw [Nat.card_prod]
    exact hu.mul_right _)
  -- the point stabilizer
  let P := stab (pt k κ)
  have hin : ∀ {v}, F v kˣ → F v P := by
    intro v h
    refine lift_triples (onLine k κ).ker (hHP _ (onLine_ker h4)) ?_
    exact HasDesign.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective _ onLine_surjective).symm h
  obtain ⟨u4, u5, u6, u8⟩ := (hcom kˣ).four_values hu
  -- the elements that move the point
  have hout : ∀ {v}, F v (kˣ × kˣ) → Fills (Fin v) ((P : Set SLₙ)ᶜ) := by
    intro v h
    refine fills_of_planes P (stab (pl k κ))
      (fun a ha b hb x hx hxp x' hx' _ e => of_moves hx hxp ha hb hx' e) (fun g hg => exists_move hg) ?_
    have h1 := (Line.gl_exterior_fills h).lift (onPlane k κ) onPlane_surjective (onPlane_ker hHP h4)
    have h2 : (onPlane k κ) ⁻¹' {g | g.1 1 0 ≠ 0} = {x : stab (pl k κ) | (x : SLₙ) ∉ P} := by
      ext x
      refine not_congr ⟨fun h => mem_stab_pt.2 fun i hi => ?_, fun h => ?_⟩
      · rw [mulVec_e₀]
        rcases i with a | b
        · have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
          rcases h2 a with rfl | rfl
          · exact absurd rfl hi
          · exact h
        · exact column_pl x.2 b 0
      · have := (mem_stab_pt.1 h) (Sum.inl 1) (by simp)
        rwa [mulVec_e₀] at this
    rwa [h2] at h1
  have hc : ¬ CyclicSylow2 SLₙ := by
    obtain ⟨ε, hε, -⟩ := exists_embedding (k := k) (κ := κ) (i := Sum.inl 0) (j := Sum.inl 1) (by simp)
    exact not_cyclicSylow2 h4 ε hε
  have h3 : 3 ∣ Nat.card SLₙ := (Dvd.dvd.trans (by norm_num) hu).trans
    ((Subgroup.card_dvd_of_surjective (onLine_surjective (κ := κ))).trans P.card_subgroup_dvd_card)
  exact h4568 _ hc h3 (F_of_subgroup_of_fills P (hin u4) (hout p4))
    (F_of_subgroup_of_fills P (hin u5) (hout p5)) (F_of_subgroup_of_fills P (hin u6) (hout p6))
    (F_of_subgroup_of_fills P (hin u8) (hout p8))

/-- Indexing the rows and columns by an equivalent set gives an isomorphic group. -/
def reindex {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    SpecialLinearGroup ι k ≃* SpecialLinearGroup ι' k where
  toFun := fun g => ⟨g.1.submatrix e.symm e.symm, by rw [det_submatrix_equiv_self, g.2]⟩
  invFun := fun g => ⟨g.1.submatrix e e, by rw [det_submatrix_equiv_self, g.2]⟩
  left_inv := fun g => Subtype.ext (by simp)
  right_inv := fun g => Subtype.ext (by simp)
  map_mul' := fun g h => Subtype.ext (submatrix_mul_equiv g.1 h.1 _ e.symm _).symm

/-- **The groups `SLₙ(q)`, `n ≥ 2` and `q ≡ 1 (mod 12)`,** satisfy the conjecture. The quoted results, as
hypotheses, are those of `solvable_satisfies`. -/
theorem special_linear
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    {n : ℕ} (hn : 2 ≤ n) (hk : 12 ∣ Nat.card k - 1) : Satisfies (SpecialLinearGroup (Fin n) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases m with _ | m
  · exact Line.split_line_satisfies hHP h23 h3' h4568 hk
  · exact (special_linear_satisfies (κ := Fin (m + 1)) hHP h23 h3' h4568 hk).of_mulEquiv
      (reindex finSumFinEquiv)

end

end HPT.Linear

end
