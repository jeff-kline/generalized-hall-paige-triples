-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Sector
public import HPT.Structure

/-! # Expanding a filling: lifts through a normal subgroup, and planes through a point

The second result is the assembly over the planes through a point in Section 6.1 (Lemma 56), stated for
two subgroups `P` and `Q` of a finite group. -/

@[expose] public section

universe u

namespace HPT

variable {G H : Type u} [Group G] [Group H]

/-- Designs pass to isomorphic groups. -/
theorem HasDesign.of_mulEquiv {P : Type} {K : Set ℕ} {t : ℕ} (e : G ≃* H) (h : HasDesign P G K t) :
    HasDesign P H K t := by
  obtain ⟨ι, hι, S, g, hS, hd⟩ := h
  refine ⟨ι, hι, S, fun r i => e (g r i), hS, fun i j hij x => ?_⟩
  rw [← hd i j hij (e.symm x)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
  rw [← map_inv, ← map_mul, ← MulEquiv.eq_symm_apply]

/-- The conclusion passes to isomorphic groups. -/
theorem Satisfies.of_mulEquiv (e : G ≃* H) (h : Satisfies G) : Satisfies H := fun v t hv ht ha =>
  HasDesign.of_mulEquiv e (h v t hv ht (by rwa [Nat.card_congr e.toEquiv]))

/-- **Expansion.** Replace each quotient `x` of a filling by the fiber of `ρ` over `x`, using new vertex
labels that depend on the old label, on the position in the triangle and on an index `t`. -/
theorem fills_expand {v : ℕ} {X : Set H} {Y : Set G} (ρ : G → H) (hρ : ∀ y ∈ Y, ρ y ∈ X) {T : Type u}
    [Finite T] (l : H → Fin 3 → T → G)
    (hl : ∀ a b, a * b⁻¹ ∈ X → ∀ i j, i ≠ j →
      Set.BijOn (fun t => l a i t * (l b j t)⁻¹) Set.univ {y | y ∈ Y ∧ ρ y = a * b⁻¹})
    (h : Fills (Fin v) X) : Fills (Fin v) Y := by
  classical
  obtain ⟨ι, hι, S, g, hS, hm, ho⟩ := h
  let pos : ι → Fin v → Fin 3 := fun r i =>
    if h : i ∈ S r then (S r).equivFinOfCardEq (hS r) ⟨i, h⟩ else 0
  have hpos : ∀ r i j, i ∈ S r → j ∈ S r → i ≠ j → pos r i ≠ pos r j := by
    intro r i j hi hj hij h
    have h1 : pos r i = (S r).equivFinOfCardEq (hS r) ⟨i, hi⟩ := dite_eq_left hi
    have h2 : pos r j = (S r).equivFinOfCardEq (hS r) ⟨j, hj⟩ := dite_eq_left hj
    rw [h1, h2] at h
    exact hij (congrArg Subtype.val ((Equiv.injective _) h))
  refine ⟨ι × T, inferInstance, fun r => S r.1, fun r i => l (g r.1 i) (pos r.1 i) r.2,
    fun r => hS r.1, fun i j hij r hi hj => ?_, fun i j hij y hy => card_one_of_existsUnique ?_⟩
  · exact ((hl _ _ (hm i j hij r.1 hi hj) _ _ (hpos r.1 i j hi hj hij)).mapsTo (Set.mem_univ r.2)).1
  · obtain ⟨r, ⟨hi, hj, hr⟩, hu⟩ := existsUnique_of_card_one (ho i j hij _ (hρ y hy))
    have hb := hl _ _ (hm i j hij r hi hj) _ _ (hpos r i j hi hj hij)
    obtain ⟨t, -, ht⟩ := hb.surjOn (show y ∈ _ from ⟨hy, hr.symm⟩)
    refine ⟨(r, t), ⟨hi, hj, ht⟩, ?_⟩
    rintro ⟨r', t'⟩ ⟨hi', hj', ht'⟩
    have ht' : l (g r' i) (pos r' i) t' * (l (g r' j) (pos r' j) t')⁻¹ = y := ht'
    have h1 := (hl _ _ (hm i j hij r' hi' hj') _ _ (hpos r' i j hi' hj' hij)).mapsTo (Set.mem_univ t')
    have h2 : ρ y = g r' i * (g r' j)⁻¹ := ht' ▸ h1.2
    have h3 : r' = r := hu r' ⟨hi', hj', h2.symm⟩
    subst h3
    exact Prod.ext rfl (hb.injOn (Set.mem_univ _) (Set.mem_univ _) (ht'.trans ht.symm))

/-- A complete mapping gives labels on three points whose quotients on each pair run once through the
group. -/
theorem exists_family {N : Type u} [Group N] [Finite N] (h : HasCompleteMapping N) :
    ∃ (T : Type u) (_ : Finite T) (κ : T → Fin 3 → N),
      ∀ i j, i ≠ j → Function.Bijective fun t => κ t i * (κ t j)⁻¹ := by
  obtain ⟨T, hT, S, κ, hS, hd⟩ := F_three h
  have hu : ∀ t i, i ∈ S t := fun t i => by
    have h1 : S t = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (hS t)
    rw [h1]
    exact Finset.mem_univ i
  refine ⟨T, hT, κ, fun i j hij => ?_⟩
  rw [Function.bijective_iff_existsUnique]
  intro x
  obtain ⟨t, ⟨-, -, ht⟩, hu'⟩ := existsUnique_of_card_one (hd i j hij x)
  exact ⟨t, ht, fun t' h' => hu' t' ⟨hu t' i, hu t' j, h'⟩⟩

/-- **Lifting a filling** through a normal subgroup with a complete mapping. -/
theorem Fills.lift [Finite G] {v : ℕ} (φ : G →* H) (hφ : Function.Surjective φ)
    (hk : HasCompleteMapping φ.ker) {X : Set H} (h : Fills (Fin v) X) : Fills (Fin v) (φ ⁻¹' X) := by
  obtain ⟨T, hT, κ, hκ⟩ := exists_family hk
  let s := Function.surjInv hφ
  have hs : ∀ a, φ (s a) = a := Function.surjInv_eq hφ
  have hk1 : ∀ x : φ.ker, φ x = 1 := fun x => x.2
  refine fills_expand φ (fun y hy => hy) (fun a i t => s a * κ t i) (fun a b hab i j hij => ?_) h
  have hform : ∀ t, s a * κ t i * (s b * κ t j)⁻¹ = s a * (κ t i * (κ t j)⁻¹ : φ.ker) * (s b)⁻¹ := by
    intro t
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  simp only [hform]
  have hv : ∀ x : φ.ker, φ (s a * x * (s b)⁻¹) = a * b⁻¹ := fun x => by
    rw [map_mul, map_mul, map_inv, hk1, hs, hs, mul_one]
  refine ⟨fun t _ => ⟨?_, hv _⟩, fun t _ t' _ e => (hκ i j hij).1 ?_, fun y hy => ?_⟩
  · change φ _ ∈ X
    rw [hv]
    exact hab
  · exact Subtype.ext (mul_left_cancel (mul_right_cancel e))
  · obtain ⟨t, ht⟩ := (hκ i j hij).2 ⟨(s a)⁻¹ * y * s b, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, hy.2]
      group⟩
    have ht : κ t i * (κ t j)⁻¹ = _ := ht
    refine ⟨t, trivial, ?_⟩
    change s a * (κ t i * (κ t j)⁻¹ : φ.ker) * (s b)⁻¹ = y
    rw [ht]
    change s a * ((s a)⁻¹ * y * s b) * (s b)⁻¹ = y
    group

/-- Three indices whose pairs run once through all ordered pairs. -/
theorem exists_latin (Λ : Type u) [Finite Λ] [Nonempty Λ] :
    ∃ I : Λ × Λ → Fin 3 → Λ, ∀ i j, i ≠ j → Function.Bijective fun t => (I t i, I t j) := by
  have hn : NeZero (Nat.card Λ) := ⟨Nat.card_pos.ne'⟩
  let e : Λ ≃ ZMod (Nat.card Λ) := (Finite.card_eq.1 (Nat.card_zmod _).symm).some
  refine ⟨fun t => ![t.1, t.2, e.symm (e t.1 + e t.2)], fun i j hij => ?_⟩
  refine Finite.injective_iff_bijective.1 fun t t' h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have key : ∀ {a b c d : Λ}, e.symm (e a + e b) = e.symm (e c + e d) → e a + e b = e c + e d :=
    fun h => e.symm.injective h
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact Prod.ext h1 h2
  · have h1 : t.1 = t'.1 := h1
    have h3 := key h2
    rw [h1] at h3
    exact Prod.ext h1 (e.injective (add_left_cancel h3))
  · exact Prod.ext h2 h1
  · exact absurd rfl hij
  · have h1 : t.2 = t'.2 := h1
    have h3 := key h2
    rw [h1] at h3
    exact Prod.ext (e.injective (add_right_cancel h3)) h1
  · have h2 : t.1 = t'.1 := h2
    have h3 := key h1
    rw [h2] at h3
    exact Prod.ext h2 (e.injective (add_left_cancel h3))
  · have h2 : t.2 = t'.2 := h2
    have h3 := key h1
    rw [h2] at h3
    exact Prod.ext (e.injective (add_right_cancel h3)) h2
  · exact absurd rfl hij

/-- **Planes through a point.** Let `P` and `Q` be subgroups of the finite group `G`, thought of as the
stabilizers of a point and of a plane through it. Suppose that every `g` outside `P` is moved into `Q` by
elements of `P` on both sides, and that `a x = x' b` with `a, b` in `P` and `x, x'` in `Q` but not in `P`
forces `a` into `Q`. Then a filling of `Q` outside `P` gives a filling of `G` outside `P`. -/
theorem fills_of_planes [Finite G] {v : ℕ} (P Q : Subgroup G)
    (h1 : ∀ a ∈ P, ∀ b ∈ P, ∀ x ∈ Q, x ∉ P → ∀ x' ∈ Q, x' ∉ P → a * x = x' * b → a ∈ Q)
    (h2 : ∀ g ∉ P, ∃ a ∈ P, ∃ b ∈ P, a⁻¹ * g * b ∈ Q)
    (h : Fills (Fin v) {x : Q | (x : G) ∉ P}) : Fills (Fin v) ((P : Set G)ᶜ) := by
  classical
  let Λ := P ⧸ Q.subgroupOf P
  let p : Λ → G := fun I => ((I.out : P) : G)
  have hpP : ∀ I, p I ∈ P := fun I => I.out.2
  have hpe : ∀ I J, (p I)⁻¹ * p J ∈ Q → I = J := by
    intro I J hIJ
    rw [← QuotientGroup.out_eq' I, ← QuotientGroup.out_eq' J, QuotientGroup.eq]
    exact hIJ
  have hpx : ∀ a ∈ P, ∃ I, (p I)⁻¹ * a ∈ Q := by
    intro a ha
    refine ⟨((⟨a, ha⟩ : P) : Λ), ?_⟩
    have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨a, ha⟩ : P) : Λ))
    exact this
  have hmem : ∀ a ∈ P, ∀ b ∈ P, ∀ g, a * g * b ∈ P ↔ g ∈ P := fun a ha b hb g => by
    rw [P.mul_mem_cancel_right hb, P.mul_mem_cancel_left ha]
  -- the index of an element
  have hex : ∀ g ∉ P, ∃ (I J : Λ) (x : Q), (x : G) ∉ P ∧ g = p I * x * (p J)⁻¹ := by
    intro g hg
    obtain ⟨a, ha, b, hb, hab⟩ := h2 g hg
    obtain ⟨I, hI⟩ := hpx a ha
    obtain ⟨J, hJ⟩ := hpx b hb
    have h3 : (p I)⁻¹ * g * p J ∈ Q := by
      have h4 := Q.mul_mem (Q.mul_mem hI hab) (Q.inv_mem hJ)
      have h5 : (p I)⁻¹ * a * (a⁻¹ * g * b) * ((p J)⁻¹ * b)⁻¹ = (p I)⁻¹ * g * p J := by group
      rwa [h5] at h4
    refine ⟨I, J, ⟨_, h3⟩, ?_, ?_⟩
    · exact fun h => hg ((hmem _ (P.inv_mem (hpP I)) _ (hpP J) g).1 h)
    · change g = p I * ((p I)⁻¹ * g * p J) * (p J)⁻¹
      group
  have huniq : ∀ (I J I' J' : Λ) (x x' : Q), (x : G) ∉ P → (x' : G) ∉ P →
      p I * x * (p J)⁻¹ = p I' * x' * (p J')⁻¹ → I = I' ∧ J = J' ∧ x = x' := by
    intro I J I' J' x x' hx hx' h
    have e1 : (p I')⁻¹ * p I * x = x' * ((p J')⁻¹ * p J) := by
      have : (p I')⁻¹ * p I * x = (p I')⁻¹ * (p I * x * (p J)⁻¹) * p J := by group
      rw [this, h]
      group
    have e2 := h1 _ (P.mul_mem (P.inv_mem (hpP I')) (hpP I)) _
      (P.mul_mem (P.inv_mem (hpP J')) (hpP J)) x x.2 hx x' x'.2 hx' e1
    have e3 : (p J')⁻¹ * p J ∈ Q := by
      have := Q.mul_mem (Q.inv_mem x'.2) (Q.mul_mem e2 x.2)
      rwa [e1, inv_mul_cancel_left] at this
    have hI := (hpe _ _ e2).symm
    have hJ := (hpe _ _ e3).symm
    subst hI
    subst hJ
    exact ⟨rfl, rfl, Subtype.ext (mul_left_cancel (mul_right_cancel h))⟩
  choose! i₁ i₂ ρ hρP hρ using hex
  obtain ⟨I, hI⟩ := exists_latin Λ
  refine fills_expand ρ (fun y hy => hρP y hy) (fun a i t => p (I t i) * a) (fun a b hab i j hij => ?_) h
  have hform : ∀ t, p (I t i) * (a : G) * (p (I t j) * (b : G))⁻¹ =
      p (I t i) * ((a * b⁻¹ : Q) : G) * (p (I t j))⁻¹ := by
    intro t
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  simp only [hform]
  have hout : ∀ K J, p K * ((a * b⁻¹ : Q) : G) * (p J)⁻¹ ∉ P := fun K J h =>
    hab ((hmem _ (hpP K) _ (P.inv_mem (hpP J)) _).1 h)
  refine ⟨fun t _ => ⟨hout _ _, ?_⟩, fun t _ t' _ e => (hI i j hij).1 ?_, fun y hy => ?_⟩
  · exact (huniq _ _ _ _ _ _ hab (hρP _ (hout _ _)) (hρ _ (hout _ _))).2.2.symm
  · obtain ⟨e1, e2, -⟩ := huniq _ _ _ _ _ _ hab hab e
    exact Prod.ext e1 e2
  · obtain ⟨t, ht⟩ := (hI i j hij).2 (i₁ y, i₂ y)
    refine ⟨t, trivial, ?_⟩
    have e1 : I t i = i₁ y := congrArg Prod.fst ht
    have e2 : I t j = i₂ y := congrArg Prod.snd ht
    change p (I t i) * ((a * b⁻¹ : Q) : G) * (p (I t j))⁻¹ = y
    rw [e1, e2, ← hy.2]
    exact (hρ y hy.1).symm

end HPT

end
