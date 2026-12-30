-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.SpecialLinear

/-! # The central quotients of `SLₙ(q)`, among them `PSLₙ(q)` (part of Lemma 56)

The argument for `SLₙ(q)` passes to the quotient by a group `Z` of scalar matrices if the order of `Z`
times twelve divides `q - 1`. The theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

open Matrix

namespace HPT

theorem HasCompleteMapping.of_mulEquiv {A B : Type u} [Group A] [Group B] (e : A ≃* B)
    (h : HasCompleteMapping A) : HasCompleteMapping B := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨fun x => e (f (e.symm x)), e.bijective.comp (hf.comp e.symm.bijective), ?_⟩
  have h1 : (fun x => x⁻¹ * e (f (e.symm x))) = e ∘ (fun x => x⁻¹ * f x) ∘ e.symm := by
    funext x
    simp
  rw [h1]
  exact e.bijective.comp (hf'.comp e.symm.bijective)

/-- **Classes modulo a central subgroup.** In the situation of `fills_of_directed`, let `S` be a normal
subgroup of `G` that multiplies the classes by the values of an injective homomorphism `θ : S → R`, with
`R` abelian. Then a design over `R` modulo the image of `θ` fills the image of `X` in `G ⧸ S`. -/
theorem fills_of_directed_quotient {G R : Type u} [Group G] [CommGroup R] {v : ℕ} {X : Set G}
    (ρ : Fin v → Fin v → G → R)
    (hinv : ∀ i j, i ≠ j → ∀ q ∈ X, q⁻¹ ∈ X ∧ ρ j i q⁻¹ = (ρ i j q)⁻¹)
    (hf : ∀ p : Fin 3 → Fin v, StrictMono p → ∀ w : Fin 3 → R,
      ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → G),
        (∀ i, Set.BijOn (a i) Set.univ
          {q | q ∈ X ∧ ρ (p i) (p (i + 1)) q = w i * (w (i + 1))⁻¹}) ∧
        ∀ r, a 0 r * a 1 r * a 2 r = 1)
    (S : Subgroup G) [S.Normal] (hX : ∀ g ∈ X, ∀ s : S, g * s ∈ X) (θ : S →* R)
    (hθ : Function.Injective θ) (hρ : ∀ i j, ∀ g ∈ X, ∀ s : S, ρ i j (g * s) = ρ i j g * θ s)
    (h : F v (R ⧸ θ.range)) : Fills (Fin v) (QuotientGroup.mk' S '' X) := by
  let π := QuotientGroup.mk' S
  have hout : ∀ g ∈ X, ∃ s : S, (π g).out = g * s := fun g _ => by
    have h1 : g⁻¹ * (π g).out ∈ S := QuotientGroup.eq.1 (QuotientGroup.out_eq' (π g)).symm
    exact ⟨⟨_, h1⟩, (mul_inv_cancel_left _ _).symm⟩
  have hcl : ∀ i j, ∀ g ∈ X, ((ρ i j (π g).out : R) : R ⧸ θ.range) = ρ i j g := by
    intro i j g hg
    obtain ⟨s, hs⟩ := hout g hg
    have h1 : ((θ s : R) : R ⧸ θ.range) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨s, rfl⟩
    rw [hs, hρ i j g hg, QuotientGroup.mk_mul, h1, mul_one]
  have hXπ : ∀ g, π g ∈ π '' X → g ∈ X := by
    rintro g ⟨x, hx, e⟩
    have h1 : x⁻¹ * g ∈ S := QuotientGroup.eq.1 e
    have h2 := hX x hx ⟨_, h1⟩
    rwa [mul_inv_cancel_left] at h2
  refine fills_of_directed (fun i j q => ((ρ i j q.out : R) : R ⧸ θ.range)) ?_ (fun p hp w => ?_) h
  · rintro i j hij _ ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := hinv i j hij g hg
    have h3 : (π g)⁻¹ = π g⁻¹ := (map_inv π g).symm
    change (π g)⁻¹ ∈ π '' X ∧ ((ρ j i ((π g)⁻¹).out : R) : R ⧸ θ.range) = ((ρ i j (π g).out : R) : R ⧸ θ.range)⁻¹
    rw [h3]
    refine ⟨⟨_, h1, rfl⟩, ?_⟩
    rw [hcl _ _ _ h1, hcl _ _ _ hg, h2, QuotientGroup.mk_inv]
  · choose ω hω using fun i => QuotientGroup.mk_surjective (w i)
    obtain ⟨ι, hι, a, ha, hprod⟩ := hf p hp ω
    refine ⟨ι, hι, fun i r => π (a i r), fun i => ?_, fun r => by
      rw [← map_mul, ← map_mul, hprod, map_one]⟩
    refine Set.BijOn.comp (g := π) ?_ (ha i)
    refine ⟨fun g hg => ⟨⟨g, hg.1, rfl⟩, ?_⟩, fun g hg g' hg' e => ?_, ?_⟩
    · rw [hcl _ _ _ hg.1, hg.2, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hω, hω]
    · have h1 : g⁻¹ * g' ∈ S := QuotientGroup.eq.1 e
      have h2 := hρ (p i) (p (i + 1)) g hg.1 ⟨_, h1⟩
      change ρ _ _ (g * (g⁻¹ * g')) = _ at h2
      rw [mul_inv_cancel_left, hg'.2, hg.2] at h2
      have h3 : (⟨_, h1⟩ : S) = 1 := hθ (by rw [map_one]; exact (mul_eq_left.1 h2.symm))
      exact inv_mul_eq_one.1 (congrArg Subtype.val h3)
    · rintro q ⟨⟨g, hg, rfl⟩, h1⟩
      have h1 : ((ρ (p i) (p (i + 1)) (π g).out : R) : R ⧸ θ.range) = w i * (w (i + 1))⁻¹ := h1
      rw [hcl _ _ _ hg, ← hω, ← hω, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h1
      obtain ⟨s, hs⟩ := h1
      refine ⟨g * s, ⟨hX g hg s, ?_⟩, ?_⟩
      · rw [hρ _ _ g hg, hs, mul_inv_cancel_left]
      · rw [map_mul]
        change π g * π s = π g
        rw [show π (s : G) = 1 from (QuotientGroup.eq_one_iff _).2 s.2, mul_one]

/-- Let `Z` be normal in `G` and contained in `M`, and let `φ` be a homomorphism from `M` onto `H` that is
injective on `Z`. It induces a homomorphism from the image of `M` in `G ⧸ Z` onto `H` modulo the image of
`Z`, whose kernel has a complete mapping if that of `φ` has. -/
theorem exists_induced {G H : Type u} [Group G] [Group H] (Z M : Subgroup G) [Z.Normal]
    (φ : M →* H) (hφ : Function.Surjective φ) (hZ : ∀ z : M, (z : G) ∈ Z → φ z = 1 → z = 1)
    (S : Subgroup H) [S.Normal] (hS : S = (Z.subgroupOf M).map φ) (hk : HasCompleteMapping φ.ker) :
    ∃ ψ : M.map (QuotientGroup.mk' Z) →* H ⧸ S, Function.Surjective ψ ∧ HasCompleteMapping ψ.ker ∧
      ∀ m : M, ψ ⟨QuotientGroup.mk' Z m, m, m.2, rfl⟩ = (φ m : H ⧸ S) := by
  let π := QuotientGroup.mk' Z
  let r : M →* M.map π := π.subgroupMap M
  have hr : Function.Surjective r := π.subgroupMap_surjective M
  have hr1 : ∀ m, r m = 1 → (m : G) ∈ Z := fun m h =>
    (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val h)
  let g₀ : M →* H ⧸ S := (QuotientGroup.mk' S).comp φ
  have hg₀ : r.ker ≤ g₀.ker := fun m hm => by
    rw [MonoidHom.mem_ker]
    refine (QuotientGroup.eq_one_iff _).2 ?_
    rw [hS]
    exact ⟨m, hr1 m hm, rfl⟩
  let ψ := r.liftOfRightInverse _ (Function.rightInverse_surjInv hr) ⟨g₀, hg₀⟩
  have hψ : ∀ m, ψ (r m) = (φ m : H ⧸ S) := fun m =>
    r.liftOfRightInverse_comp_apply _ _ ⟨g₀, hg₀⟩ m
  refine ⟨ψ, fun q => ?_, ?_, hψ⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m, rfl⟩ := hφ x
    exact ⟨r m, hψ m⟩
  · let f : φ.ker →* ψ.ker := (r.comp φ.ker.subtype).codRestrict _ fun x => by
      rw [MonoidHom.mem_ker]
      change ψ (r x) = 1
      rw [hψ, show φ x = 1 from x.2, QuotientGroup.mk_one]
    refine hk.of_mulEquiv (MulEquiv.ofBijective f ⟨?_, ?_⟩)
    · rw [injective_iff_map_eq_one]
      intro x hx
      exact Subtype.ext (hZ x (hr1 x (congrArg Subtype.val hx)) x.2)
    · rintro ⟨y, hy⟩
      obtain ⟨m, rfl⟩ := hr y
      rw [MonoidHom.mem_ker, hψ, QuotientGroup.eq_one_iff, hS] at hy
      obtain ⟨z, hz, e⟩ := hy
      have hz : (z : G) ∈ Z := hz
      refine ⟨⟨m * z⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]⟩, Subtype.ext ?_⟩
      change r (m * z⁻¹) = r m
      have h1 : r z = 1 := Subtype.ext ((QuotientGroup.eq_one_iff _).2 hz)
      rw [map_mul, map_inv, h1, inv_one, mul_one]

namespace Linear

variable {k : Type u} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "SLₙ" => SpecialLinearGroup (Fin 2 ⊕ κ) k

theorem central_scalar {z : SLₙ} (hz : z ∈ Subgroup.center SLₙ) :
    ∃ r : k, z.1 = r • (1 : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) k) := by
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  refine ⟨r, ?_⟩
  rw [← hr]
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

theorem central_mem [Finite k] {z : SLₙ} (hz : z ∈ Subgroup.center SLₙ)
    (M : Submodule k (Fin 2 ⊕ κ → k)) : z ∈ stab M := by
  obtain ⟨r, hr⟩ := central_scalar hz
  intro w hw
  rw [hr, smul_mulVec, one_mulVec]
  exact M.smul_mem _ hw

/-- **Central quotients of `SLₙ(q)`, `n ≥ 3`.** Let `Z` be a group of scalar matrices such that `12 |Z|`
divides `q - 1`. Then `SLₙ(q) ⧸ Z` satisfies the conjecture. Here `n = 2 + |κ|`. The quoted results, as
hypotheses, are those of `solvable_satisfies`. -/
theorem central_quotient_satisfies [Finite k] [Nonempty κ]
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (Z : Subgroup SLₙ) [Z.Normal] (hZ : Z ≤ Subgroup.center SLₙ)
    (hk : 12 * Nat.card Z ∣ Nat.card k - 1) : Satisfies (SLₙ ⧸ Z) := by
  have hk12 : 12 ∣ Nat.card k - 1 := (Nat.dvd_mul_right _ _).trans hk
  have h4 : 4 ∣ Nat.card k - 1 := Dvd.dvd.trans (by norm_num) hk12
  have hu : 12 * Nat.card Z ∣ Nat.card kˣ := by rwa [Nat.card_units]
  have hcom : ∀ (A : Type u) [CommGroup A] [Finite A], Satisfies A := fun A _ _ =>
    solvable_satisfies hHP h23 h3' h4568 A (Group.isSolvable_of_comm mul_comm)
  -- quotients of abelian groups by an image of `Z`
  have hdiv : ∀ (A : Type u) [CommGroup A] [Finite A] (S : Subgroup A), Nat.card S ∣ Nat.card Z →
      12 * Nat.card Z ∣ Nat.card A → 12 ∣ Nat.card (A ⧸ S) := by
    intro A _ _ S h1 h2
    refine Nat.dvd_of_mul_dvd_mul_right (k := Nat.card S) Nat.card_pos ?_
    rw [← S.card_eq_card_quotient_mul_card_subgroup]
    exact (Nat.mul_dvd_mul_left 12 h1).trans h2
  have hsub : ∀ M : Subgroup SLₙ, Nat.card (Z.subgroupOf M) ∣ Nat.card Z := fun M =>
    Subgroup.card_dvd_of_injective (M.subtype.subgroupComap Z) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Z => (z : SLₙ)) h))
  have hone : ∀ z : SLₙ, z ∈ Z → ∀ i, z.1 i i = 1 → z = 1 := by
    intro z hz i hi
    obtain ⟨r, hr⟩ := central_scalar (hZ hz)
    have h1 : r = 1 := by
      rw [hr] at hi
      simpa using hi
    exact Subtype.ext (by rw [hr, h1, one_smul]; rfl)
  let P := stab (pt k κ)
  let Q := stab (pl k κ)
  have hZP : Z ≤ P := fun z hz => central_mem (hZ hz) _
  have hZQ : Z ≤ Q := fun z hz => central_mem (hZ hz) _
  let π := QuotientGroup.mk' Z
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hmem : ∀ M : Subgroup SLₙ, Z ≤ M → ∀ g, π g ∈ M.map π ↔ g ∈ M := by
    intro M hM g
    refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
    rintro ⟨m, hm, e⟩
    have h1 := M.mul_mem hm (hM (QuotientGroup.eq.1 e))
    rwa [mul_inv_cancel_left] at h1
  -- the point stabilizer
  let S₁ : Subgroup kˣ := (Z.subgroupOf P).map (onLine k κ)
  obtain ⟨ψ₁, hψ₁, hψ₁k, -⟩ := exists_induced Z P (onLine k κ) onLine_surjective
    (fun z hz h => Subtype.ext (hone z hz (Sum.inl 0) (congrArg Units.val h))) S₁ rfl
    (hHP _ (onLine_ker h4))
  have hS₁ : 12 ∣ Nat.card (kˣ ⧸ S₁) :=
    hdiv kˣ S₁ ((Subgroup.card_map_dvd _ _).trans (hsub P)) hu
  have hin : ∀ {v}, F v (kˣ ⧸ S₁) → F v (P.map π) := fun h => lift_triples ψ₁.ker hψ₁k
    (HasDesign.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective _ hψ₁).symm h)
  obtain ⟨u4, u5, u6, u8⟩ := (hcom (kˣ ⧸ S₁)).four_values hS₁
  -- the plane stabilizer
  let S₂ : Subgroup (GeneralLinearGroup (Fin 2) k) := (Z.subgroupOf Q).map (onPlane k κ)
  have hS₂ : ∀ s ∈ S₂, ∃ ζ : kˣ, s.1 = (ζ : k) • (1 : Matrix (Fin 2) (Fin 2) k) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr⟩ := central_scalar (z := z.1) (hZ hz)
    have h1 : (onPlane k κ z).1 = r • (1 : Matrix (Fin 2) (Fin 2) k) := by
      ext a b
      rw [onPlane_apply]
      rw [hr]
      simp [Matrix.one_apply]
    have hr0 : r ≠ 0 := by
      rintro rfl
      have h2 := (GeneralLinearGroup.det (onPlane k κ z)).ne_zero
      rw [Line.gl_det, h1] at h2
      simp at h2
    exact ⟨Units.mk0 r hr0, h1⟩
  have hS₂n : S₂.Normal := by
    refine ⟨fun s hs g => ?_⟩
    obtain ⟨ζ, hζ⟩ := hS₂ s hs
    have h1 : g * s = s * g := Units.ext (by
      change g.1 * s.1 = s.1 * g.1
      rw [hζ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
    rwa [h1, mul_inv_cancel_right]
  obtain ⟨ψ₂, hψ₂, hψ₂k, hψ₂m⟩ := exists_induced Z Q (onPlane k κ) onPlane_surjective
    (fun z hz h => Subtype.ext (hone z hz (Sum.inl 0) (by
      have := congrArg (fun A : GeneralLinearGroup (Fin 2) k => A.1 0 0) h
      exact this.trans (Matrix.one_apply_eq (0 : Fin 2))))) S₂ rfl (onPlane_ker hHP h4)
  let ev : S₂ →* kˣ := MonoidHom.toHomUnits
    { toFun := fun s => s.1.1 0 0
      map_one' := by simp
      map_mul' := fun s t => by
        obtain ⟨ζ, hζ⟩ := hS₂ s s.2
        obtain ⟨ξ, hξ⟩ := hS₂ t t.2
        change (s.1 * t.1).1 0 0 = _
        rw [Line.gl_mul, hζ, hξ]
        simp }
  have hev : ∀ (s : S₂) (ζ : kˣ), s.1.1 = (ζ : k) • (1 : Matrix (Fin 2) (Fin 2) k) → ev s = ζ := by
    intro s ζ h
    refine Units.ext ?_
    change s.1.1 0 0 = _
    rw [h]
    simp
  let θ : S₂ →* kˣ × kˣ := (ev * ev).prod ev
  have hθ : Function.Injective θ := by
    intro s t h
    have h1 : ev s = ev t := congrArg Prod.snd h
    obtain ⟨ζ, hζ⟩ := hS₂ s s.2
    obtain ⟨ξ, hξ⟩ := hS₂ t t.2
    rw [hev s ζ hζ, hev t ξ hξ] at h1
    exact Subtype.ext (Units.ext (by rw [hζ, hξ, h1]))
  have hθc : 12 ∣ Nat.card ((kˣ × kˣ) ⧸ θ.range) := by
    refine hdiv _ _ ((Subgroup.card_range_dvd θ).trans
      ((Subgroup.card_map_dvd _ _).trans (hsub Q))) ?_
    rw [Nat.card_prod]
    exact hu.mul_right _
  obtain ⟨p4, p5, p6, p8⟩ := (hcom ((kˣ × kˣ) ⧸ θ.range)).four_values hθc
  have hout : ∀ {v}, F v ((kˣ × kˣ) ⧸ θ.range) → Fills (Fin v) ((P.map π : Set (SLₙ ⧸ Z))ᶜ) := by
    intro v h
    refine fills_of_planes (P.map π) (Q.map π) ?_ ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ hxp _ ⟨x', hx', rfl⟩ _ e
      rw [← map_mul, ← map_mul] at e
      have h1 : (a * x)⁻¹ * (x' * b) ∈ Z := QuotientGroup.eq.1 e
      refine ⟨a, of_moves hx (fun h => hxp ⟨x, h, rfl⟩) ha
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
      obtain ⟨a, ha, b, hb, hab⟩ := exists_move (fun h => hq ⟨g, h, rfl⟩)
      exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, ⟨_, hab, by rw [map_mul, map_mul, map_inv]⟩⟩
    · obtain ⟨ρ, r1, r2, r3⟩ := Line.gl_exterior_classes (k := k) v
      have h1 := fills_of_directed_quotient ρ r1 r2 S₂ (fun g hg s => by
        obtain ⟨ζ, hζ⟩ := hS₂ s s.2
        change (g * s.1).1 1 0 ≠ 0
        rw [Line.gl_mul, hζ]
        simpa using hg) θ hθ (fun i j g hg s => by
        obtain ⟨ζ, hζ⟩ := hS₂ s s.2
        rw [r3 i j g s ζ hg hζ]
        change _ = _ * (ev s * ev s, ev s)
        rw [hev s ζ hζ]) h
      have h2 := h1.lift ψ₂ hψ₂ hψ₂k
      have h3 : ψ₂ ⁻¹' (QuotientGroup.mk' S₂ '' {g | g.1 1 0 ≠ 0}) =
          {x : Q.map π | (x : SLₙ ⧸ Z) ∉ P.map π} := by
        ext ⟨_, x, hx, rfl⟩
        have e1 : ((x : SLₙ) ∈ P) ↔ (onPlane k κ ⟨x, hx⟩).1 1 0 = 0 := by
          rw [mem_stab_pt, onPlane_apply]
          constructor
          · intro h
            have := h (Sum.inl 1) (by simp)
            rwa [mulVec_e₀] at this
          · intro h i hi
            rw [mulVec_e₀]
            rcases i with a | b
            · have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
              rcases h2 a with rfl | rfl
              · exact absurd rfl hi
              · exact h
            · exact column_pl hx b 0
        have e2 := hψ₂m ⟨x, hx⟩
        rw [Set.mem_preimage, Set.mem_ofPred_eq, e2]
        change _ ↔ ¬ π x ∈ P.map π
        rw [hmem P hZP, e1]
        constructor
        · rintro ⟨g, hg, e⟩ h0
          have h5 : g⁻¹ * onPlane k κ ⟨x, hx⟩ ∈ S₂ := QuotientGroup.eq.1 e
          obtain ⟨ζ, hζ⟩ := hS₂ _ h5
          have h6 : onPlane k κ ⟨x, hx⟩ = g * (g⁻¹ * onPlane k κ ⟨x, hx⟩) :=
            (mul_inv_cancel_left _ _).symm
          rw [h6, Line.gl_mul, hζ] at h0
          simp at h0
          exact hg h0
        · intro h0
          exact ⟨_, h0, rfl⟩
      rwa [h3] at h2
  have hc : ¬ CyclicSylow2 (SLₙ ⧸ Z) := by
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    obtain ⟨ε, hε, hεc⟩ :=
      exists_embedding (k := k) (κ := κ) (i := Sum.inl 0) (j := Sum.inl 1) (by simp)
    refine not_cyclicSylow2 h4 (π.comp ε) ((injective_iff_map_eq_one _).2 fun g hg => hε ?_)
    rw [map_one]
    refine hone _ ((QuotientGroup.eq_one_iff _).1 hg) (Sum.inr i₀) ?_
    rw [hεc g _ (by simp) (by simp), ite_eq_left rfl]
  have h3 : 3 ∣ Nat.card (SLₙ ⧸ Z) := (Dvd.dvd.trans (by norm_num) hS₁).trans
    ((Subgroup.card_dvd_of_surjective hψ₁).trans (P.map π).card_subgroup_dvd_card)
  exact h4568 _ hc h3 (F_of_subgroup_of_fills _ (hin u4) (hout p4))
    (F_of_subgroup_of_fills _ (hin u5) (hout p5)) (F_of_subgroup_of_fills _ (hin u6) (hout p6))
    (F_of_subgroup_of_fills _ (hin u8) (hout p8))

/-- The center of `SLₙ(q)` has order `gcd (q - 1, n)`. -/
theorem card_center [Finite k] {n : ℕ} [NeZero n] :
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin n) k)) = (Nat.card k - 1).gcd n := by
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin n)).toEquiv,
    Fintype.card_fin, ← Nat.card_units, ← IsCyclic.card_powMonoidHom_ker]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [mem_rootsOfUnity, MonoidHom.mem_ker]
  rfl

/-- **The groups `PSLₙ(q)`, `n ≥ 3`,** satisfy the conjecture if `12 gcd (q - 1, n)` divides `q - 1`. The
quoted results, as hypotheses, are those of `solvable_satisfies`. -/
theorem projective_special_linear [Finite k]
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    {n : ℕ} (hn : 3 ≤ n) (hk : 12 * (Nat.card k - 1).gcd n ∣ Nat.card k - 1) :
    Satisfies (ProjectiveSpecialLinearGroup (Fin n) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hn0 : NeZero (3 + m) := ⟨by omega⟩
  let e : Fin 2 ⊕ Fin (m + 1) ≃ Fin (3 + m) := finSumFinEquiv.trans (finCongr (by omega))
  let r : SpecialLinearGroup (Fin 2 ⊕ Fin (m + 1)) k ≃* SpecialLinearGroup (Fin (3 + m)) k := reindex e
  have h1 := central_quotient_satisfies (k := k) (κ := Fin (m + 1)) hHP h23 h3' h4568
    (Subgroup.center _) le_rfl (by
      rwa [Nat.card_congr (Subgroup.centerCongr r).toEquiv, card_center])
  refine h1.of_mulEquiv (QuotientGroup.congr _ _ r ?_)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine Subgroup.mem_center_iff.2 fun g => ?_
    have h2 := congrArg r (Subgroup.mem_center_iff.1 hy (r.symm g))
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply] at h2
  · intro hx
    refine ⟨r.symm x, Subgroup.mem_center_iff.2 fun g => r.injective ?_, r.apply_symm_apply x⟩
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact Subgroup.mem_center_iff.1 hx (r g)

end Linear

end HPT

end
