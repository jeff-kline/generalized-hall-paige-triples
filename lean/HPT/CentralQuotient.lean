-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.SpecialLinear

/-! # Fillings modulo a central subgroup

Tools for passing from a group of matrices to its quotient by a group of scalars (used for Lemma 56 in
`HPT.LinearInduction`). -/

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

/-- An isomorphism maps the center onto the center. -/
theorem map_center {G H : Type*} [Group G] [Group H] (r : G ≃* H) :
    (Subgroup.center G).map (r : G →* H) = Subgroup.center H := by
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
