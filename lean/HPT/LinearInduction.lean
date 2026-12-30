-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.CentralQuotient

/-! # Central quotients of linear groups by induction on the dimension (part of Lemma 56)

For `q ≡ 1 (mod 12)` and a finite abelian group `A`, every quotient of `GLₘ(q) × A`, `m ≥ 2`, by a group of
scalars has designs of triples on four, five, six and eight points. It follows that every central quotient
of `SLₙ(q)`, `n ≥ 3`, satisfies the conjecture. The theorems quoted from the literature enter as explicit
hypotheses. -/

@[expose] public section

universe u

open Matrix

namespace HPT.Linear

variable {k : Type u} [Field k]

local notation "GL₂" => GeneralLinearGroup (Fin 2) k

/-- The classes of `gl_exterior_classes` with an additional abelian factor. -/
theorem gl_prod_classes [Finite k] (B : Type u) [CommGroup B] (v : ℕ) :
    ∃ ρ : Fin v → Fin v → GL₂ × B → (kˣ × kˣ) × B,
    (∀ i j, i ≠ j → ∀ q ∈ {g : GL₂ × B | g.1.1 1 0 ≠ 0}, q⁻¹ ∈ {g : GL₂ × B | g.1.1 1 0 ≠ 0} ∧
      ρ j i q⁻¹ = (ρ i j q)⁻¹) ∧
    (∀ p : Fin 3 → Fin v, StrictMono p → ∀ w : Fin 3 → (kˣ × kˣ) × B,
      ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → GL₂ × B),
        (∀ i, Set.BijOn (a i) Set.univ {q | q ∈ {g : GL₂ × B | g.1.1 1 0 ≠ 0} ∧
          ρ (p i) (p (i + 1)) q = w i * (w (i + 1))⁻¹}) ∧ ∀ r, a 0 r * a 1 r * a 2 r = 1) ∧
    ∀ i j (g s : GL₂ × B) (ζ : kˣ), g.1.1 1 0 ≠ 0 → s.1.1 = (ζ : k) • (1 : Matrix (Fin 2) (Fin 2) k) →
      ρ i j (g * s) = ρ i j g * ((ζ * ζ, ζ), s.2) := by
  obtain ⟨ρ, h1, h2, h3⟩ := Line.gl_exterior_classes (k := k) v
  refine ⟨fun i j g => (ρ i j g.1, g.2), fun i j hij q hq => ?_, fun p hp w => ?_, fun i j g s ζ hg hs => ?_⟩
  · obtain ⟨h4, h5⟩ := h1 i j hij q.1 hq
    exact ⟨h4, Prod.ext h5 rfl⟩
  · obtain ⟨ι, hι, a, ha, hprod⟩ := h2 p hp fun i => (w i).1
    refine ⟨ι, hι, fun i r => (a i r, (w i).2 * ((w (i + 1)).2)⁻¹), fun i => ⟨fun r _ => ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨h4, h5⟩ := (ha i).mapsTo (Set.mem_univ r)
      exact ⟨h4, Prod.ext h5 rfl⟩
    · exact fun r hr r' hr' e => (ha i).injOn hr hr' (congrArg Prod.fst e)
    · rintro q ⟨hq, e⟩
      obtain ⟨r, hr, e1⟩ := (ha i).surjOn (show q.1 ∈ _ from ⟨hq, congrArg Prod.fst e⟩)
      exact ⟨r, hr, Prod.ext e1 (congrArg Prod.snd e).symm⟩
    · intro r
      refine Prod.ext (hprod r) ?_
      change (w 0).2 * ((w 1).2)⁻¹ * ((w 1).2 * ((w 2).2)⁻¹) * ((w 2).2 * ((w 0).2)⁻¹) = 1
      group
  · exact Prod.ext (h3 i j g.1 s.1 ζ hg hs) rfl

theorem normal_of_central {G : Type u} [Group G] {S : Subgroup G} (h : S ≤ Subgroup.center G) :
    S.Normal := ⟨fun s hs g => by
  rw [Subgroup.mem_center_iff.1 (h hs) g, mul_inv_cancel_right]
  exact hs⟩

theorem scalars_central {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type u} [CommGroup A]
    {S : Subgroup (GeneralLinearGroup ι k × A)}
    (hS : ∀ s ∈ S, ∃ r : k, s.1.1 = r • (1 : Matrix ι ι k)) : S ≤ Subgroup.center _ := by
  intro s hs
  obtain ⟨r, hr⟩ := hS s hs
  refine Subgroup.mem_center_iff.2 fun g => Prod.ext (Units.ext ?_) (mul_comm _ _)
  change g.1.1 * s.1.1 = s.1.1 * g.1.1
  rw [hr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- An invertible block diagonal matrix. -/
def blockGL {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
    [DecidableEq ι] (σ : α ⊕ β ≃ ι) (a : GeneralLinearGroup α k) (b : GeneralLinearGroup β k) :
    GeneralLinearGroup ι k where
  val := (fromBlocks a.1 0 0 b.1).submatrix σ.symm σ.symm
  inv := (fromBlocks (a⁻¹).1 0 0 (b⁻¹).1).submatrix σ.symm σ.symm
  val_inv := by
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.mul_inv, fromBlocks_one,
      submatrix_one_equiv]
  inv_val := by
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.inv_mul, fromBlocks_one,
      submatrix_one_equiv]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "SLₙ" => SpecialLinearGroup (Fin 2 ⊕ κ) k
local notation "Mₙ" => Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) k

section Generic

variable [Finite k] {G : Type u} [Group G] [Finite G] (τ : G →* Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) k)

/-- The elements that map a subspace into itself. -/
def gst (M : Submodule k (Fin 2 ⊕ κ → k)) : Subgroup G where
  carrier := {g : G | ∀ w ∈ M, τ g *ᵥ w ∈ M}
  one_mem' := fun w hw => by
    rw [map_one]
    rwa [one_mulVec]
  mul_mem' := fun {g h : G} hg hh w hw => by
    rw [map_mul, ← mulVec_mulVec]
    exact hg _ (hh w hw)
  inv_mem' := fun {g : G} hg w hw => by
    have h1 : ∀ n : ℕ, ∀ w ∈ M, τ (g ^ n) *ᵥ w ∈ M := by
      intro n
      induction n with
      | zero =>
        intro w hw
        rw [pow_zero g, map_one τ]
        rwa [one_mulVec]
      | succ n ih =>
        intro w hw
        rw [pow_succ g n, map_mul τ, ← mulVec_mulVec]
        exact ih _ (hg w hw)
    have h2 : g⁻¹ = g ^ (Nat.card G - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel (Nat.card_pos (α := G))]
      exact pow_card_eq_one'
    rw [h2]
    exact h1 _ w hw

variable {τ}

omit [Finite k] [Finite G] in
theorem gact_mul (g h : G) (w) : τ (g * h) *ᵥ w = τ g *ᵥ (τ h *ᵥ w) := by
  rw [map_mul, mulVec_mulVec]

omit [Finite k] [Finite G] in
theorem gact_inv (g : G) (w) : τ g *ᵥ (τ g⁻¹ *ᵥ w) = w := by
  rw [← gact_mul, mul_inv_cancel, map_one, one_mulVec]

omit [Finite k] in
theorem mem_gst_pt {g : G} : g ∈ gst τ (pt k κ) ↔ τ g *ᵥ e₀ k κ ∈ pt k κ := by
  refine ⟨fun h => h _ e₀_mem, fun h w hw => ?_⟩
  rw [mem_pt hw, mulVec_smul]
  exact (pt k κ).smul_mem _ h

omit [Finite k] in
theorem gcol {g : G} (hg : g ∈ gst τ (pt k κ)) {i} (hi : i ≠ Sum.inl 0) : τ g i (Sum.inl 0) = 0 :=
  (mulVec_e₀ (τ g) i).symm.trans (mem_gst_pt.1 hg i hi)

omit [Finite k] in
theorem gof_moves {x : G} (hx : x ∈ gst τ (pl k κ)) (hxp : x ∉ gst τ (pt k κ)) {a b x' : G}
    (ha : a ∈ gst τ (pt k κ)) (hb : b ∈ gst τ (pt k κ)) (hx' : x' ∈ gst τ (pl k κ))
    (h : a * x = x' * b) : a ∈ gst τ (pl k κ) := by
  intro w hw
  have h1 : τ x *ᵥ e₀ k κ ∉ pt k κ := fun h => hxp (mem_gst_pt.2 h)
  obtain ⟨c, hc⟩ := exists_sub (hx _ (pt_le_pl e₀_mem)) h1 hw
  have h2 : w = (w - c • τ x *ᵥ e₀ k κ) + c • τ x *ᵥ e₀ k κ := (sub_add_cancel _ _).symm
  rw [h2, mulVec_add, mulVec_smul, ← gact_mul, h, gact_mul]
  exact (pl k κ).add_mem (pt_le_pl (ha _ hc))
    ((pl k κ).smul_mem _ (hx' _ (pt_le_pl (hb _ e₀_mem))))

theorem gexists_move (hτ : ∀ s : SLₙ, ∃ g, τ g = s.1) {g : G} (hg : g ∉ gst τ (pt k κ)) :
    ∃ a ∈ gst τ (pt k κ), ∃ b ∈ gst τ (pt k κ), a⁻¹ * g * b ∈ gst τ (pl k κ) := by
  obtain ⟨A', hA', hAv'⟩ := exists_to_plane (τ g *ᵥ e₀ k κ)
  obtain ⟨C', hC', hCv'⟩ := exists_to_plane (τ g⁻¹ *ᵥ e₀ k κ)
  obtain ⟨A, eA⟩ := hτ A'
  obtain ⟨C, eC⟩ := hτ C'
  have hA : A ∈ gst τ (pt k κ) := fun w hw => by rw [eA]; exact hA' w hw
  have hC : C ∈ gst τ (pt k κ) := fun w hw => by rw [eC]; exact hC' w hw
  rw [← eA] at hAv'
  rw [← eC] at hCv'
  refine ⟨A⁻¹, (gst τ _).inv_mem hA, C⁻¹, (gst τ _).inv_mem hC, ?_⟩
  rw [inv_inv]
  have key : ∀ (M : G), M ∈ gst τ (pt k κ) → ∀ (N g : G), τ N *ᵥ (τ g *ᵥ e₀ k κ) ∈ pl k κ →
      τ (N * g * M) *ᵥ e₀ k κ ∈ pl k κ := by
    intro M hM N g h
    rw [gact_mul, gact_mul, mem_pt (hM _ e₀_mem), mulVec_smul, mulVec_smul]
    exact (pl k κ).smul_mem _ h
  let x : G := A * g * C⁻¹
  have hx : τ x *ᵥ e₀ k κ ∈ pl k κ := key _ ((gst τ _).inv_mem hC) A g hAv'
  have hy : τ x⁻¹ *ᵥ e₀ k κ ∈ pl k κ := by
    have h1 : x⁻¹ = C * g⁻¹ * A⁻¹ := by
      simp only [x]
      group
    rw [h1]
    exact key _ ((gst τ _).inv_mem hA) C g⁻¹ hCv'
  have hyp : τ x⁻¹ *ᵥ e₀ k κ ∉ pt k κ := by
    intro h
    have h1 : x ∈ gst τ (pt k κ) := (gst τ _).inv_mem_iff.1 (mem_gst_pt.2 h)
    refine hg ?_
    have h2 := (gst τ (pt k κ)).mul_mem ((gst τ _).mul_mem ((gst τ _).inv_mem hA) h1) hC
    have h3 : A⁻¹ * x * C = g := by
      simp only [x]
      group
    rwa [h3] at h2
  intro w hw
  obtain ⟨c, hc⟩ := exists_sub hy hyp hw
  have h2 : w = (w - c • τ x⁻¹ *ᵥ e₀ k κ) + c • τ x⁻¹ *ᵥ e₀ k κ := (sub_add_cancel _ _).symm
  change τ x *ᵥ w ∈ pl k κ
  rw [h2, mulVec_add, mulVec_smul, gact_inv, mem_pt hc, mulVec_smul]
  exact (pl k κ).add_mem ((pl k κ).smul_mem _ hx) ((pl k κ).smul_mem _ (pt_le_pl e₀_mem))

omit [Finite k] in
theorem gcolumn_pl {g : G} (hg : g ∈ gst τ (pl k κ)) (i : κ) (a : Fin 2) :
    τ g (Sum.inr i) (Sum.inl a) = 0 := by
  have h1 := hg (Pi.single (Sum.inl a) 1) (fun i => by simp) i
  simpa using h1

variable (τ) in
/-- The action on the plane. -/
def gPlane : gst τ (pl k κ) →* GL₂ :=
  MonoidHom.toHomUnits
    { toFun := fun g => (τ g).submatrix Sum.inl Sum.inl
      map_one' := by
        ext a b
        simp [Matrix.one_apply]
      map_mul' := fun g h => by
        ext a b
        change τ (g.1 * h.1) (Sum.inl a) (Sum.inl b) = _
        rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp [gcolumn_pl h.2] }

omit [Finite k] in
theorem gPlane_apply (g : gst τ (pl k κ)) (a b : Fin 2) :
    (gPlane τ g).1 a b = τ g (Sum.inl a) (Sum.inl b) := rfl

omit [Finite k] [Finite G] in
/-- The number of scalars. -/
theorem card_scalars {B : Type u} [CommGroup B] [Finite B] {Z : Subgroup G}
    (hZs : ∀ z ∈ Z, ∃ r : k, τ z = r • (1 : Mₙ)) (β : G →* B) (hβ : ∀ z ∈ Z, τ z = 1 → β z = 1 → z = 1) :
    Nat.card Z ∣ (Nat.card k - 1) * Nat.card B := by
  let ev : Z →* kˣ := MonoidHom.toHomUnits
    { toFun := fun z => τ z (Sum.inl 0) (Sum.inl 0)
      map_one' := by simp
      map_mul' := fun z w => by
        obtain ⟨r, hr⟩ := hZs z z.2
        obtain ⟨s, hs⟩ := hZs w w.2
        rw [Subgroup.coe_mul, map_mul, hr, hs, Matrix.smul_mul, Matrix.one_mul]
        simp }
  rw [← Nat.card_units, ← Nat.card_prod]
  refine Subgroup.card_dvd_of_injective (ev.prod (β.comp Z.subtype)) ((injective_iff_map_eq_one _).2 ?_)
  intro z hz
  obtain ⟨r, hr⟩ := hZs z z.2
  have h1 : τ z (Sum.inl 0) (Sum.inl 0) = 1 := congrArg (fun x : kˣ × B => (x.1 : k)) hz
  rw [hr] at h1
  have h2 : r = 1 := by simpa using h1
  exact Subtype.ext (hβ z z.2 (by rw [hr, h2, one_smul]) (congrArg Prod.snd hz))

/-- The kernel of the action on the plane, together with an abelian invariant, has a complete mapping. -/
theorem gPlane_ker {B : Type u} [CommGroup B]
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h4 : 4 ∣ Nat.card k - 1) (β : G →* B) (hβ : ∀ z, τ z = 1 → β z = 1 → z = 1)
    (hdet : Nonempty κ → ∀ g, β g = 1 → (τ g).det = 1) (j : SLₙ →* G) (hj : ∀ s, τ (j s) = s.1)
    (hjβ : ∀ s, β (j s) = 1) :
    HasCompleteMapping ((gPlane τ).prod (β.comp (gst τ (pl k κ)).subtype)).ker := by
  let φ := (gPlane τ).prod (β.comp (gst τ (pl k κ)).subtype)
  change HasCompleteMapping φ.ker
  have h1 : ∀ g : φ.ker, gPlane τ g.1 = 1 ∧ β g.1 = 1 := fun g =>
    ⟨congrArg Prod.fst (show φ g.1 = 1 from g.2), congrArg Prod.snd (show φ g.1 = 1 from g.2)⟩
  have hcol : ∀ g : φ.ker, ∀ a b, τ g.1 (Sum.inl a) (Sum.inl b) = if a = b then 1 else 0 := by
    intro g a b
    rw [← gPlane_apply, (h1 g).1]
    exact Matrix.one_apply
  by_cases hκ : ∃ i j : κ, i ≠ j
  · obtain ⟨i, i', hij⟩ := hκ
    obtain ⟨ε, hε, hεc⟩ := exists_embedding (k := k) (i := Sum.inr i) (j := Sum.inr i')
      (fun h => hij (Sum.inr.inj h))
    have h2 : ∀ g, (j.comp ε) g ∈ gst τ (pl k κ) := by
      intro g w hw i'
      rw [MonoidHom.comp_apply, hj, mulVec, dotProduct, Fintype.sum_sum_type]
      simp [hw _, hεc g (Sum.inl _) (by simp) (by simp)]
    let f : SpecialLinearGroup (Fin 2) k →* φ.ker :=
      ((j.comp ε).codRestrict _ h2).codRestrict _ fun g => by
        rw [MonoidHom.mem_ker]
        refine Prod.ext (Units.ext (Matrix.ext fun a b => ?_)) (hjβ _)
        change τ (j (ε g)) (Sum.inl a) (Sum.inl b) = (1 : Matrix (Fin 2) (Fin 2) k) a b
        rw [hj, hεc g (Sum.inl b) (by simp) (by simp)]
        simp [Matrix.one_apply]
    refine hHP _ (not_cyclicSylow2 h4 f fun g h e => hε (Subtype.ext ?_))
    have e1 : j (ε g) = j (ε h) := congrArg (fun x : φ.ker => (x.1 : G)) e
    rw [← hj, ← hj, e1]
  · push Not at hκ
    refine hasCompleteMapping_of_odd ?_
    have hlast : ∀ g : φ.ker, ∀ i i', τ g.1 (Sum.inr i) (Sum.inr i') = 1 := by
      intro g i i'
      have hu : Unique κ := ⟨⟨i⟩, fun x => hκ x i⟩
      have hd := hdet ⟨i⟩ g.1 (h1 g).2
      rw [← fromBlocks_toBlocks (τ g.1), show (τ g.1).toBlocks₂₁ = 0 from
        Matrix.ext fun i a => gcolumn_pl g.1.2 i a, det_fromBlocks_zero₂₁,
        show (τ g.1).toBlocks₁₁ = 1 from Matrix.ext fun a b => (hcol g a b).trans Matrix.one_apply.symm,
        det_one, one_mul, det_unique] at hd
      rw [hκ i default, hκ i' default]
      exact hd
    let f : φ.ker →* Multiplicative (Fin 2 → κ → k) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd fun a i => τ g.1 (Sum.inl a) (Sum.inr i))
        fun g h => by
          rw [← ofAdd_add]
          refine congrArg Multiplicative.ofAdd (funext fun a => funext fun i => ?_)
          change τ (g.1.1 * h.1.1) (Sum.inl a) (Sum.inr i) = _
          have h5 : ∑ x : κ, τ g.1 (Sum.inl a) (Sum.inr x) * 1 = τ g.1 (Sum.inl a) (Sum.inr i) := by
            rw [Finset.sum_eq_single i (fun b _ hb => absurd (hκ b i) hb)
              (fun h => absurd (Finset.mem_univ i) h), mul_one]
          rw [map_mul, Matrix.mul_apply, Fintype.sum_sum_type]
          simp only [hcol, hlast, Pi.add_apply]
          rw [h5]
          simp [add_comm]
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro g e
      have e1 : ∀ a i, τ g.1 (Sum.inl a) (Sum.inr i) = 0 := fun a i =>
        congrFun (congrFun (congrArg Multiplicative.toAdd e) a) i
      refine Subtype.ext (Subtype.ext (hβ _ (Matrix.ext fun x y => ?_) (h1 g).2))
      rcases x with a | i <;> rcases y with b | i'
      · rw [hcol]
        simp [Matrix.one_apply]
      · rw [e1]
        simp
      · rw [gcolumn_pl g.1.2]
        simp
      · rw [hlast, hκ i i']
        simp
    refine Odd.of_dvd_nat ?_ (Subgroup.card_dvd_of_injective f hf)
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fun]
    refine (Odd.pow ?_).pow
    have h1 : 0 < Nat.card k := Nat.card_pos
    rw [Nat.odd_iff]
    omega

/-- **The elements that move the point, modulo scalars.** -/
theorem exterior_quotient {B : Type u} [CommGroup B] [Finite B] {v : ℕ}
    (hτ : ∀ s : SLₙ, ∃ g, τ g = s.1) (Z : Subgroup G) [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (hZs : ∀ z ∈ Z, ∃ r : k, τ z = r • (1 : Mₙ)) (β : G →* B) (hβ : ∀ z, τ z = 1 → β z = 1 → z = 1)
    (hφ : Function.Surjective ((gPlane τ).prod (β.comp (gst τ (pl k κ)).subtype)))
    (hk : HasCompleteMapping ((gPlane τ).prod (β.comp (gst τ (pl k κ)).subtype)).ker)
    (h : ∀ S : Subgroup ((kˣ × kˣ) × B), Nat.card S ∣ Nat.card Z → F v (((kˣ × kˣ) × B) ⧸ S)) :
    Fills (Fin v) (((gst τ (pt k κ)).map (QuotientGroup.mk' Z) : Set (G ⧸ Z))ᶜ) := by
  let P := gst τ (pt k κ)
  let Q := gst τ (pl k κ)
  let φ := (gPlane τ).prod (β.comp Q.subtype)
  have hmemZ : ∀ M : Submodule k (Fin 2 ⊕ κ → k), Z ≤ gst τ M := fun M z hz w hw => by
    obtain ⟨r, hr⟩ := hZs z hz
    rw [hr, smul_mulVec, one_mulVec]
    exact M.smul_mem _ hw
  have hZP : Z ≤ P := hmemZ _
  let π := QuotientGroup.mk' Z
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hmem : ∀ g, π g ∈ P.map π ↔ g ∈ P := by
    intro g
    refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
    rintro ⟨m, hm, e⟩
    have h1 := P.mul_mem hm (hZP (QuotientGroup.eq.1 e))
    rwa [mul_inv_cancel_left] at h1
  let S₂ : Subgroup (GL₂ × B) := (Z.subgroupOf Q).map φ
  have hS₂ : ∀ s ∈ S₂, ∃ ζ : kˣ, s.1.1 = (ζ : k) • (1 : Matrix (Fin 2) (Fin 2) k) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr⟩ := hZs z.1 hz
    have h1 : (gPlane τ z).1 = r • (1 : Matrix (Fin 2) (Fin 2) k) := by
      ext a b
      rw [gPlane_apply, hr]
      simp [Matrix.one_apply]
    have hr0 : r ≠ 0 := by
      rintro rfl
      have h2 := (GeneralLinearGroup.det (gPlane τ z)).ne_zero
      rw [Line.gl_det, h1] at h2
      simp at h2
    exact ⟨Units.mk0 r hr0, h1⟩
  have hS₂n : S₂.Normal := normal_of_central (scalars_central fun s hs => by
    obtain ⟨ζ, hζ⟩ := hS₂ s hs
    exact ⟨ζ, hζ⟩)
  obtain ⟨ψ₂, hψ₂, hψ₂k, hψ₂m⟩ := exists_induced Z Q φ hφ (fun z hz h => by
    obtain ⟨r, hr⟩ := hZs z.1 hz
    have h1 : gPlane τ z = 1 := congrArg Prod.fst h
    have h2 : τ z (Sum.inl 0) (Sum.inl 0) = 1 := by
      rw [← gPlane_apply, h1]
      exact Matrix.one_apply_eq (0 : Fin 2)
    rw [hr] at h2
    have h3 : r = 1 := by simpa using h2
    exact Subtype.ext (hβ z (by rw [hr, h3, one_smul]) (congrArg Prod.snd h))) S₂ rfl hk
  let ev : S₂ →* kˣ := MonoidHom.toHomUnits
    { toFun := fun s => s.1.1.1 0 0
      map_one' := by simp
      map_mul' := fun s t => by
        obtain ⟨ζ, hζ⟩ := hS₂ s s.2
        obtain ⟨ξ, hξ⟩ := hS₂ t t.2
        change (s.1.1 * t.1.1).1 0 0 = _
        rw [Line.gl_mul, hζ, hξ]
        simp }
  have hev : ∀ (s : S₂) (ζ : kˣ), s.1.1.1 = (ζ : k) • (1 : Matrix (Fin 2) (Fin 2) k) → ev s = ζ := by
    intro s ζ h
    refine Units.ext ?_
    change s.1.1.1 0 0 = _
    rw [h]
    simp
  let θ : S₂ →* (kˣ × kˣ) × B := ((ev * ev).prod ev).prod ((MonoidHom.snd _ _).comp S₂.subtype)
  have hθ : Function.Injective θ := by
    intro s t h
    have h1 : ev s = ev t := congrArg (fun x : (kˣ × kˣ) × B => x.1.2) h
    obtain ⟨ζ, hζ⟩ := hS₂ s s.2
    obtain ⟨ξ, hξ⟩ := hS₂ t t.2
    rw [hev s ζ hζ, hev t ξ hξ] at h1
    exact Subtype.ext (Prod.ext (Units.ext (by rw [hζ, hξ, h1]))
      (congrArg (fun x : (kˣ × kˣ) × B => x.2) h))
  have hsub : Nat.card (Z.subgroupOf Q) ∣ Nat.card Z :=
    Subgroup.card_dvd_of_injective (Q.subtype.subgroupComap Z) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Z => (z : G)) h))
  have hF := h θ.range ((Subgroup.card_range_dvd θ).trans ((Subgroup.card_map_dvd _ _).trans hsub))
  refine fills_of_planes (P.map π) (Q.map π) ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ hxp _ ⟨x', hx', rfl⟩ _ e
    rw [← map_mul, ← map_mul] at e
    have h1 : (a * x)⁻¹ * (x' * b) ∈ Z := QuotientGroup.eq.1 e
    refine ⟨a, gof_moves hx (fun h => hxp ⟨x, h, rfl⟩) ha
      (P.mul_mem hb (P.inv_mem (hZP h1))) hx' ?_, rfl⟩
    have h2 := Subgroup.mem_center_iff.1 (hZ h1) (a * x)
    have h3 : (a * x) * ((a * x)⁻¹ * (x' * b)) = x' * b := mul_inv_cancel_left _ _
    rw [h2] at h3
    calc a * x = ((a * x)⁻¹ * (x' * b))⁻¹ * (x' * b) := (inv_mul_eq_iff_eq_mul.2 h3.symm).symm
      _ = x' * (b * ((a * x)⁻¹ * (x' * b))⁻¹) :=
        (Subgroup.mem_center_iff.1 ((Subgroup.center _).inv_mem (hZ h1)) (x' * b)).symm.trans
          (mul_assoc _ _ _)
  · intro q hq
    obtain ⟨g, rfl⟩ := hπ q
    obtain ⟨a, ha, b, hb, hab⟩ := gexists_move hτ (fun h => hq ⟨g, h, rfl⟩)
    exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, ⟨_, hab, by rw [map_mul, map_mul, map_inv]⟩⟩
  · obtain ⟨ρ, r1, r2, r3⟩ := gl_prod_classes (k := k) B v
    have h1 := fills_of_directed_quotient ρ r1 r2 S₂ (fun g hg s => by
      obtain ⟨ζ, hζ⟩ := hS₂ s s.2
      change (g.1 * s.1.1).1 1 0 ≠ 0
      rw [Line.gl_mul, hζ]
      simpa using hg) θ hθ (fun i j g hg s => by
      obtain ⟨ζ, hζ⟩ := hS₂ s s.2
      rw [r3 i j g s ζ hg hζ]
      change _ = _ * ((ev s * ev s, ev s), s.1.2)
      rw [hev s ζ hζ]) hF
    have h2 := h1.lift ψ₂ hψ₂ hψ₂k
    have h3 : ψ₂ ⁻¹' (QuotientGroup.mk' S₂ '' {g | g.1.1 1 0 ≠ 0}) =
        {x : Q.map π | (x : G ⧸ Z) ∉ P.map π} := by
      ext ⟨_, x, hx, rfl⟩
      have e1 : (x ∈ P) ↔ (φ ⟨x, hx⟩).1.1 1 0 = 0 := by
        change x ∈ gst τ (pt k κ) ↔ τ x (Sum.inl 1) (Sum.inl 0) = 0
        constructor
        · exact fun h => gcol h (by simp)
        · intro h
          rw [mem_gst_pt]
          intro i hi
          rw [mulVec_e₀]
          rcases i with a | b
          · have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
            rcases h2 a with rfl | rfl
            · exact absurd rfl hi
            · exact h
          · exact gcolumn_pl hx b 0
      have e2 := hψ₂m ⟨x, hx⟩
      rw [Set.mem_preimage, Set.mem_ofPred_eq, e2]
      change _ ↔ ¬ π x ∈ P.map π
      rw [hmem, e1]
      constructor
      · rintro ⟨g, hg, e⟩ h0
        have h5 : g⁻¹ * φ ⟨x, hx⟩ ∈ S₂ := QuotientGroup.eq.1 e
        obtain ⟨ζ, hζ⟩ := hS₂ _ h5
        have h6 : (φ ⟨x, hx⟩).1 = g.1 * (g⁻¹ * φ ⟨x, hx⟩).1 := (mul_inv_cancel_left _ _).symm
        rw [h6, Line.gl_mul, hζ] at h0
        simp at h0
        exact hg h0
      · intro h0
        exact ⟨_, h0, rfl⟩
    rwa [h3] at h2

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] (σ : Unit ⊕ ι' ≃ Fin 2 ⊕ κ) (hσ : σ (Sum.inl ()) = Sum.inl 0)

omit [Finite k] [DecidableEq κ] [DecidableEq ι'] in
include hσ in
theorem sum_split (f : Fin 2 ⊕ κ → k) : ∑ x, f x = f (Sum.inl 0) + ∑ i, f (σ (Sum.inr i)) := by
  rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
  simp [hσ]

omit [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] in
include hσ in
theorem inr_ne (i : ι') : σ (Sum.inr i) ≠ Sum.inl 0 := by
  rw [← hσ]
  exact fun h => by simpa using σ.injective h

variable (τ) in
/-- The action of the stabilizer of the point on the quotient space. -/
def gRest : gst τ (pt k κ) →* GeneralLinearGroup ι' k :=
  MonoidHom.toHomUnits
    { toFun := fun g => Matrix.of fun i j => τ g (σ (Sum.inr i)) (σ (Sum.inr j))
      map_one' := by
        ext a b
        simp [Matrix.one_apply]
      map_mul' := fun g h => by
        ext a b
        change τ (g.1 * h.1) _ _ = _
        rw [map_mul, Matrix.mul_apply, sum_split σ hσ, gcol g.2 (inr_ne σ hσ a), zero_mul,
          zero_add, Matrix.mul_apply]
        rfl }

omit [Finite k] in
theorem gRest_apply (g : gst τ (pt k κ)) (i j : ι') :
    (gRest τ σ hσ g).1 i j = τ g (σ (Sum.inr i)) (σ (Sum.inr j)) := rfl

omit [Finite k] in
/-- **The stabilizer of the point, modulo scalars.** -/
theorem interior_quotient {B : Type u} [CommGroup B] [Finite B] {v : ℕ} (hodd : Odd (Nat.card k))
    (Z : Subgroup G) [Z.Normal] (hZs : ∀ z ∈ Z, ∃ r : k, τ z = r • (1 : Mₙ)) (β : gst τ (pt k κ) →* B)
    (hs : Function.Surjective ((gRest τ σ hσ).prod β))
    (h1 : ∀ g, gRest τ σ hσ g = 1 → β g = 1 → τ g (Sum.inl 0) (Sum.inl 0) = 1)
    (h2 : ∀ g : gst τ (pt k κ), τ g = 1 → β g = 1 → g = 1)
    (h : ∀ (S : Subgroup (GeneralLinearGroup ι' k × B)) (_ : S.Normal),
      (∀ s ∈ S, ∃ r : k, s.1.1 = r • (1 : Matrix ι' ι' k)) → Nat.card S ∣ Nat.card Z →
        F v ((GeneralLinearGroup ι' k × B) ⧸ S)) :
    F v ((gst τ (pt k κ)).map (QuotientGroup.mk' Z)) := by
  let P := gst τ (pt k κ)
  let ρ := (gRest τ σ hσ).prod β
  let S : Subgroup (GeneralLinearGroup ι' k × B) := (Z.subgroupOf P).map ρ
  have hS : ∀ s ∈ S, ∃ r : k, s.1.1 = r • (1 : Matrix ι' ι' k) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr⟩ := hZs z.1 hz
    refine ⟨r, Matrix.ext fun a b => ?_⟩
    change τ z _ _ = _
    rw [hr]
    simp [Matrix.one_apply]
  have hSn : S.Normal := normal_of_central (scalars_central hS)
  have hker : ∀ g : ρ.ker, gRest τ σ hσ g.1 = 1 ∧ β g.1 = 1 := fun g =>
    ⟨congrArg Prod.fst (show ρ g.1 = 1 from g.2), congrArg Prod.snd (show ρ g.1 = 1 from g.2)⟩
  have hblock : ∀ (g : ρ.ker) (i j : ι'), τ g.1 (σ (Sum.inr i)) (σ (Sum.inr j)) = if i = j then 1 else 0 := by
    intro g i j
    rw [← gRest_apply σ hσ, (hker g).1]
    exact Matrix.one_apply
  have hk : HasCompleteMapping ρ.ker := by
    refine hasCompleteMapping_of_odd ?_
    let f : ρ.ker →* Multiplicative (ι' → k) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd fun j => τ g.1 (Sum.inl 0) (σ (Sum.inr j)))
        fun g h => by
          rw [← ofAdd_add]
          refine congrArg Multiplicative.ofAdd (funext fun j => ?_)
          change τ (g.1.1 * h.1.1) _ _ = _
          rw [map_mul, Matrix.mul_apply, sum_split σ hσ, h1 g.1 (hker g).1 (hker g).2]
          simp only [hblock, Pi.add_apply]
          simp [add_comm]
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro g e
      have e1 : ∀ j, τ g.1 (Sum.inl 0) (σ (Sum.inr j)) = 0 := fun j =>
        congrFun (congrArg Multiplicative.toAdd e) j
      refine Subtype.ext (h2 _ (Matrix.ext fun x y => ?_) (hker g).2)
      obtain ⟨x, rfl⟩ := σ.surjective x
      obtain ⟨y, rfl⟩ := σ.surjective y
      rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
      · rw [hσ, h1 g.1 (hker g).1 (hker g).2]
        simp
      · rw [Matrix.one_apply, ite_eq_right (by simp), hσ]
        exact e1 j
      · rw [Matrix.one_apply, ite_eq_right (by simp), hσ]
        exact gcol g.1.2 (inr_ne σ hσ i)
      · rw [hblock]
        simp [Matrix.one_apply]
    refine Odd.of_dvd_nat ?_ (Subgroup.card_dvd_of_injective f hf)
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun]
    exact hodd.pow
  obtain ⟨ψ, hψ, hψk, -⟩ := exists_induced Z P ρ hs (fun z hz e => by
    obtain ⟨r, hr⟩ := hZs z.1 hz
    have e1 := h1 z (congrArg Prod.fst e) (congrArg Prod.snd e)
    have e2 := e1
    rw [hr] at e2
    have e3 : r = 1 := by simpa using e2
    exact h2 z (by rw [hr, e3, one_smul]) (congrArg Prod.snd e)) S rfl hk
  refine lift_triples ψ.ker hψk
    (HasDesign.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective _ hψ).symm (h S hSn hS ?_))
  exact (Subgroup.card_map_dvd _ _).trans
    (Subgroup.card_dvd_of_injective (P.subtype.subgroupComap Z) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Z => (z : G)) h)))

end Generic

/-- Quotients of finite groups with commuting elements. -/
theorem abelian_quotient
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    {q : ℕ} (hq : 12 ∣ q) (R : Type u) [Group R] [Finite R] (hc : ∀ a b : R, a * b = b * a)
    (S : Subgroup R) [S.Normal] {N : ℕ} (h1 : Nat.card S ∣ N) (h2 : q * N ∣ Nat.card R)
    {v : ℕ} (hv : v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 8) : F v (R ⧸ S) := by
  have h3 : 12 ∣ Nat.card (R ⧸ S) := by
    refine Nat.dvd_of_mul_dvd_mul_right (k := Nat.card S) Nat.card_pos ?_
    rw [← S.card_eq_card_quotient_mul_card_subgroup]
    exact (Nat.mul_dvd_mul hq h1).trans h2
  have h4 : ∀ a b : R ⧸ S, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hc]
  obtain ⟨p4, p5, p6, p8⟩ :=
    (solvable_satisfies hHP h23 h3' h4568 (R ⧸ S) (Group.isSolvable_of_comm h4)).four_values h3
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- Split off the first coordinate. -/
theorem exists_split {ι' : Type} [Fintype ι'] (h : Fintype.card ι' + 1 = 2 + Fintype.card κ) :
    ∃ σ : Unit ⊕ ι' ≃ Fin 2 ⊕ κ, σ (Sum.inl ()) = Sum.inl 0 := by
  classical
  have e : Unit ⊕ ι' ≃ Fin 2 ⊕ κ := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega)
  exact ⟨e.trans (Equiv.swap (e (Sum.inl ())) (Sum.inl 0)), Equiv.swap_apply_left _ _⟩

/-- One by one invertible matrices. -/
def oneGL : kˣ →* GeneralLinearGroup Unit k := Units.map (Matrix.scalar Unit).toMonoidHom

theorem oneGL_apply (d : kˣ) (i j : Unit) : (oneGL d).1 i j = d := by
  change (Matrix.scalar Unit (d : k)) i j = d
  simp

theorem blockGL_apply {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
    [DecidableEq ι] (σ : α ⊕ β ≃ ι) (a : GeneralLinearGroup α k) (b : GeneralLinearGroup β k) (x y) :
    (blockGL σ a b).1 (σ x) (σ y) = fromBlocks a.1 0 0 b.1 x y := by
  change fromBlocks a.1 0 0 b.1 (σ.symm (σ x)) (σ.symm (σ y)) = _
  rw [σ.symm_apply_apply, σ.symm_apply_apply]

theorem blockGL_det {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
    [DecidableEq ι] (σ : α ⊕ β ≃ ι) (a : GeneralLinearGroup α k) (b : GeneralLinearGroup β k) :
    (blockGL σ a b).1.det = a.1.det * b.1.det := by
  change ((fromBlocks a.1 0 0 b.1).submatrix σ.symm σ.symm).det = _
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

/-- An invertible matrix with prescribed determinant. -/
theorem exists_det {r : ℕ} (d : kˣ) : ∃ D : GeneralLinearGroup (Fin (r + 1)) k, D.1.det = d := by
  have h1 : (Matrix.diagonal fun i : Fin (r + 1) => ((if i = 0 then d else 1 : kˣ) : k)).det = d := by
    rw [det_diagonal, ← Units.coe_prod, Finset.prod_ite_eq' Finset.univ (0 : Fin (r + 1))]
    simp
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ (fun h => d.ne_zero (h1.symm.trans h)), h1⟩

/-- **Quotients of `GLₘ(q) × A` by scalars.** Here `m = r + 2`, `q ≡ 1 (mod 12)` and `A` is a finite abelian
group. -/
theorem gl_quotient [Finite k]
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (hk : 12 ∣ Nat.card k - 1) (r : ℕ) : ∀ (A : Type u) [CommGroup A] [Finite A]
      (S : Subgroup (GeneralLinearGroup (Fin 2 ⊕ Fin r) k × A)) [S.Normal],
      (∀ s ∈ S, ∃ c : k, s.1.1 = c • (1 : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) k)) →
      ∀ v, (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 8) → F v ((GeneralLinearGroup (Fin 2 ⊕ Fin r) k × A) ⧸ S) := by
  have h4 : 4 ∣ Nat.card k - 1 := Dvd.dvd.trans (by norm_num) hk
  have hodd : Odd (Nat.card k) := by
    have h1 : 0 < Nat.card k := Nat.card_pos
    rw [Nat.odd_iff]
    omega
  have hab := @abelian_quotient.{u} hHP h23 h3' h4568 _ hk
  -- the part of the argument that does not depend on `r`
  have main : ∀ (r : ℕ) (ι' : Type) [Fintype ι'] [DecidableEq ι'], Fintype.card ι' + 1 = 2 + r →
      ∀ (A : Type u) [CommGroup A] [Finite A] (S : Subgroup (GeneralLinearGroup (Fin 2 ⊕ Fin r) k × A))
        [S.Normal], (∀ s ∈ S, ∃ c : k, s.1.1 = c • (1 : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) k)) →
      ∀ v, (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 8) →
      (∀ (S₁ : Subgroup (GeneralLinearGroup ι' k × (kˣ × A))) (_ : S₁.Normal),
        (∀ s ∈ S₁, ∃ c : k, s.1.1 = c • (1 : Matrix ι' ι' k)) →
          Nat.card S₁ ∣ (Nat.card k - 1) * Nat.card A → F v ((GeneralLinearGroup ι' k × (kˣ × A)) ⧸ S₁)) →
      F v ((GeneralLinearGroup (Fin 2 ⊕ Fin r) k × A) ⧸ S) := by
    intro r ι' _ _ hι A _ _ S _ hS v hv hrec
    let G := GeneralLinearGroup (Fin 2 ⊕ Fin r) k × A
    let τ : G →* Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) k :=
      (Units.coeHom _).comp (MonoidHom.fst (GeneralLinearGroup (Fin 2 ⊕ Fin r) k) A)
    let α : G →* A := MonoidHom.snd _ _
    have hα : ∀ g : G, τ g = 1 → α g = 1 → g = 1 := fun g h1 h2 => Prod.ext (Units.ext h1) h2
    have hcard := card_scalars (τ := τ) hS α fun z _ => hα z
    obtain ⟨σ, hσ⟩ := exists_split (κ := Fin r) (ι' := ι') (by rw [hι, Fintype.card_fin])
    let j : SpecialLinearGroup (Fin 2 ⊕ Fin r) k →* G := Matrix.SpecialLinearGroup.toGL.prod 1
    have hj : ∀ s, τ (j s) = s.1 := fun s => rfl
    refine F_of_subgroup_of_fills ((gst τ (pt k (Fin r))).map (QuotientGroup.mk' S)) ?_ ?_
    · -- the stabilizer of the point
      let ln : gst τ (pt k (Fin r)) →* kˣ := MonoidHom.toHomUnits
        { toFun := fun g => τ g (Sum.inl 0) (Sum.inl 0)
          map_one' := by simp
          map_mul' := fun g h => by
            rw [Subgroup.coe_mul, map_mul, Matrix.mul_apply, Finset.sum_eq_single (Sum.inl 0)]
            · intro b _ hb
              rw [gcol h.2 hb, mul_zero]
            · intro h
              exact absurd (Finset.mem_univ _) h }
      refine interior_quotient (τ := τ) σ hσ hodd S hS (ln.prod (α.comp (Subgroup.subtype _))) ?_ ?_ ?_
        fun S₁ hn h1 h2 => hrec S₁ hn h1 (h2.trans hcard)
      · rintro ⟨D, d, a⟩
        let g : G := (blockGL σ (oneGL d) D, a)
        have hg : ∀ x y, τ g (σ x) (σ y) = fromBlocks (oneGL d).1 0 0 D.1 x y :=
          fun x y => blockGL_apply σ (oneGL d) D x y
        have hgP : g ∈ gst τ (pt k (Fin r)) := by
          rw [mem_gst_pt]
          intro i hi
          rw [mulVec_e₀]
          obtain ⟨x, rfl⟩ := σ.surjective i
          rcases x with ⟨⟩ | x
          · exact absurd hσ hi
          · rw [← hσ, hg]
            rfl
        refine ⟨⟨g, hgP⟩, Prod.ext (Units.ext (Matrix.ext fun x y => ?_))
          (Prod.ext (Units.ext ?_) rfl)⟩
        · exact hg (Sum.inr x) (Sum.inr y)
        · change τ g (Sum.inl 0) (Sum.inl 0) = d
          rw [← hσ, hg]
          exact oneGL_apply d () ()
      · intro g _ h1
        exact congrArg (fun x : kˣ × A => (x.1 : k)) h1
      · intro g h1 h2
        exact Subtype.ext (hα _ h1 (congrArg Prod.snd h2))
    · -- the elements that move the point
      have hpl : ∀ (X : GL₂) (D : GeneralLinearGroup (Fin r) k) (a : A),
          ((blockGL (Equiv.refl _) X D, a) : G) ∈ gst τ (pl k (Fin r)) := by
        intro X D a w hw i
        change (fromBlocks X.1 0 0 D.1 *ᵥ w) (Sum.inr i) = 0
        rw [mulVec, dotProduct, Fintype.sum_sum_type]
        simp [hw _]
      rcases r with _ | r
      · refine exterior_quotient (τ := τ) (fun s => ⟨j s, hj s⟩) S (scalars_central hS) hS α hα ?_
          (gPlane_ker hHP h4 α hα (fun h => h.some.elim0) j hj fun _ => rfl)
          (fun S₁ h1 => hab _ mul_comm S₁ (h1.trans hcard) ?_ hv)
        · rintro ⟨X, a⟩
          exact ⟨⟨_, hpl X 1 a⟩, Prod.ext (Units.ext (Matrix.ext fun x y => rfl)) rfl⟩
        · rw [Nat.card_prod, Nat.card_prod, Nat.card_units, mul_assoc]
      · let β : G →* kˣ × A := (GeneralLinearGroup.det.comp (MonoidHom.fst _ _)).prod α
        have hβ : ∀ g : G, τ g = 1 → β g = 1 → g = 1 := fun g h1 h2 => hα g h1 (congrArg Prod.snd h2)
        refine exterior_quotient (τ := τ) (fun s => ⟨j s, hj s⟩) S (scalars_central hS) hS β hβ ?_
          (gPlane_ker hHP h4 β hβ (fun _ g hg => congrArg (fun x : kˣ × A => (x.1 : k)) hg) j hj
            fun s => Prod.ext (Units.ext s.2) rfl)
          (fun S₁ h1 => hab _ mul_comm S₁ (h1.trans hcard) ?_ hv)
        · rintro ⟨X, d, a⟩
          obtain ⟨D, hD⟩ := exists_det (k := k) (r := r) ((GeneralLinearGroup.det X)⁻¹ * d)
          refine ⟨⟨_, hpl X D a⟩, Prod.ext (Units.ext (Matrix.ext fun x y => rfl))
            (Prod.ext (Units.ext ?_) rfl)⟩
          change (blockGL (Equiv.refl _) X D).1.det = d
          rw [blockGL_det, hD]
          change ((GeneralLinearGroup.det X : kˣ) : k) * _ = d
          rw [← Units.val_mul, mul_inv_cancel_left]
        · rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_units, mul_assoc]
          exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  induction r with
  | zero =>
    intro A _ _ S _ hS v hv
    refine main 0 (Fin 1) rfl A S hS v hv fun S₁ _ _ h1 => hab _ (fun a b => ?_) S₁ h1 ?_ hv
    · refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (mul_comm _ _)
      change (a.1.1 * b.1.1) i j = (b.1.1 * a.1.1) i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
    · rw [Nat.card_prod, Nat.card_prod, Nat.card_units]
      refine Nat.mul_dvd_mul_right ?_ _
      rw [← Nat.card_units]
      exact Subgroup.card_dvd_of_surjective (f := GeneralLinearGroup.det (n := Fin 1) (R := k)) fun d =>
        (exists_det (r := 0) d).imp fun D h => Units.ext h
  | succ r ih =>
    intro A _ _ S _ hS v hv
    exact main (r + 1) (Fin 2 ⊕ Fin r) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega) A S hS v hv fun S₁ _ h1 _ => ih (kˣ × A) S₁ h1 v hv

/-- **Central quotients of `SLₙ(q)`, `n ≥ 3` and `q ≡ 1 (mod 12)`,** satisfy the conjecture. Here
`n = r + 3`. The quoted results, as hypotheses, are those of `solvable_satisfies`. -/
theorem central_quotient_satisfies [Finite k]
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (hk : 12 ∣ Nat.card k - 1) (r : ℕ) (Z : Subgroup (SpecialLinearGroup (Fin 2 ⊕ Fin (r + 1)) k))
    [Z.Normal] (hZ : Z ≤ Subgroup.center _) :
    Satisfies (SpecialLinearGroup (Fin 2 ⊕ Fin (r + 1)) k ⧸ Z) := by
  have h4 : 4 ∣ Nat.card k - 1 := Dvd.dvd.trans (by norm_num) hk
  have hodd : Odd (Nat.card k) := by
    have h1 : 0 < Nat.card k := Nat.card_pos
    rw [Nat.odd_iff]
    omega
  let G := SpecialLinearGroup (Fin 2 ⊕ Fin (r + 1)) k
  let τ : G →* Matrix (Fin 2 ⊕ Fin (r + 1)) (Fin 2 ⊕ Fin (r + 1)) k :=
    { toFun := fun g => g.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let β : G →* PUnit.{u + 1} := 1
  have hβ : ∀ g : G, τ g = 1 → β g = 1 → g = 1 := fun g h1 _ => Subtype.ext h1
  have hZs : ∀ z ∈ Z, ∃ c : k, τ z = c • (1 : Matrix _ _ k) := fun z hz => central_scalar (hZ hz)
  have hcard := card_scalars (τ := τ) hZs β fun z _ => hβ z
  obtain ⟨σ, hσ⟩ := exists_split (κ := Fin (r + 1)) (ι' := Fin 2 ⊕ Fin r) (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega)
  have hF : ∀ v, (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 8) → F v (G ⧸ Z) := by
    intro v hv
    refine F_of_subgroup_of_fills ((gst τ (pt k (Fin (r + 1)))).map (QuotientGroup.mk' Z)) ?_ ?_
    · refine interior_quotient (τ := τ) σ hσ hodd Z hZs (1 : _ →* PUnit.{u + 1}) ?_ ?_ ?_
        fun S₁ _ h1 _ => gl_quotient hHP h23 h3' h4568 hk r PUnit.{u + 1} S₁ h1 v hv
      · rintro ⟨D, ⟨⟩⟩
        let d := (GeneralLinearGroup.det D)⁻¹
        let g : G := ⟨(blockGL σ (oneGL d) D).1, by
          rw [blockGL_det, det_unique, oneGL_apply]
          exact Units.inv_mul (GeneralLinearGroup.det D)⟩
        have hg : ∀ x y, τ g (σ x) (σ y) = fromBlocks (oneGL d).1 0 0 D.1 x y :=
          fun x y => blockGL_apply σ (oneGL d) D x y
        have hgP : g ∈ gst τ (pt k (Fin (r + 1))) := by
          rw [mem_gst_pt]
          intro i hi
          rw [mulVec_e₀]
          obtain ⟨x, rfl⟩ := σ.surjective i
          rcases x with ⟨⟩ | x
          · exact absurd hσ hi
          · rw [← hσ, hg]
            rfl
        exact ⟨⟨g, hgP⟩, Prod.ext (Units.ext (Matrix.ext fun x y => hg (Sum.inr x) (Sum.inr y))) rfl⟩
      · intro g h1 _
        have hd : (τ g).det = 1 := g.1.2
        rw [← det_submatrix_equiv_self σ, ← fromBlocks_toBlocks ((τ g).submatrix σ σ),
          show ((τ g).submatrix σ σ).toBlocks₂₁ = 0 from Matrix.ext fun i a => by
            change τ g (σ (Sum.inr i)) (σ (Sum.inl ())) = 0
            rw [hσ]
            exact gcol g.2 (inr_ne σ hσ i),
          det_fromBlocks_zero₂₁, show ((τ g).submatrix σ σ).toBlocks₂₂ = 1 from
            congrArg Units.val h1, det_one, mul_one, det_unique] at hd
        rw [← hσ]
        exact hd
      · exact fun g h1 _ => Subtype.ext (hβ _ h1 rfl)
    · refine exterior_quotient (τ := τ) (fun s => ⟨s, rfl⟩) Z hZ hZs β hβ ?_
        (gPlane_ker hHP h4 β hβ (fun _ g _ => g.2) (MonoidHom.id _) (fun _ => rfl) fun _ => rfl)
        (fun S₁ h1 => abelian_quotient hHP h23 h3' h4568 hk _ mul_comm S₁ (h1.trans hcard) ?_ hv)
      · rintro ⟨X, ⟨⟩⟩
        obtain ⟨g, hg⟩ := onPlane_surjective (κ := Fin (r + 1)) X
        refine ⟨⟨g.1, g.2⟩, Prod.ext (Units.ext (Matrix.ext fun x y => ?_)) rfl⟩
        rw [← hg]
        rfl
      · rw [Nat.card_prod, Nat.card_prod, Nat.card_units, mul_assoc]
  obtain ⟨ε, hε, hεc⟩ :=
    exists_embedding (k := k) (κ := Fin (r + 1)) (i := Sum.inl 0) (j := Sum.inl 1) (by simp)
  let f := (QuotientGroup.mk' Z).comp ε
  have hf : Function.Injective f := (injective_iff_map_eq_one _).2 fun g hg => hε (by
    rw [map_one]
    have h1 : ε g ∈ Z := (QuotientGroup.eq_one_iff _).1 hg
    obtain ⟨c, hc⟩ := central_scalar (hZ h1)
    have h2 := hεc g (Sum.inr 0) (by simp) (by simp) (Sum.inr 0)
    rw [hc] at h2
    have h3 : c = 1 := by simpa using h2
    exact Subtype.ext (by rw [hc, h3, one_smul]; rfl))
  have h3 : 3 ∣ Nat.card (G ⧸ Z) := by
    refine Dvd.dvd.trans ?_ (Subgroup.card_dvd_of_injective f hf)
    have h1 : 3 ∣ Nat.card kˣ := by
      rw [Nat.card_units]
      exact Dvd.dvd.trans (by norm_num) hk
    exact h1.trans ((Subgroup.card_dvd_of_injective _ Line.dgHom_injective).trans
      (Subgroup.card_subgroup_dvd_card _))
  exact h4568 _ (not_cyclicSylow2 h4 f hf) h3 (hF 4 (by simp)) (hF 5 (by simp)) (hF 6 (by simp))
    (hF 8 (by simp))

/-- **The groups `PSLₙ(q)`, `n ≥ 3` and `q ≡ 1 (mod 12)`,** satisfy the conjecture: for `v ≥ 4` and
`t ≥ 1` a design exists exactly when the three conditions hold. The quoted results, as hypotheses, are
those of `solvable_satisfies`. That these groups are simple is not proved here. -/
theorem projective_special_linear [Finite k]
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (hk : 12 ∣ Nat.card k - 1) {n : ℕ} (hn : 3 ≤ n) :
    Satisfies (ProjectiveSpecialLinearGroup (Fin n) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let r : SpecialLinearGroup (Fin 2 ⊕ Fin (m + 1)) k ≃* SpecialLinearGroup (Fin (3 + m)) k :=
    reindex (finSumFinEquiv.trans (finCongr (by omega)))
  refine (central_quotient_satisfies hHP h23 h3' h4568 hk m (Subgroup.center _) le_rfl).of_mulEquiv
    (QuotientGroup.congr _ _ r (map_center r))

end HPT.Linear

end
