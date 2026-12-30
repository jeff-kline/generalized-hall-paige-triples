-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions

/-! # Normal composition (Lemma 3, Section 2.1) -/

@[expose] public section

universe u

namespace HPT

/-- Move a design of triples of multiplicity one from `Fin k` to a finite set of `k` points. -/
theorem F.on_finset {P : Type} {N : Type u} [Group N] {k : ℕ} (h : F k N) (B : Finset P)
    (hB : B.card = k) :
    ∃ (κ : Type u) (_ : Finite κ) (S : κ → Finset P) (g : κ → P → N),
      (∀ ρ, (S ρ).card = 3 ∧ S ρ ⊆ B) ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ x : N,
        Nat.card {ρ : κ // i ∈ S ρ ∧ j ∈ S ρ ∧ g ρ i * (g ρ j)⁻¹ = x} = 1 := by
  classical
  obtain ⟨κ, hκ, S, g, hS, hd⟩ := h
  let e : Fin k ≃ B := (Finset.equivFinOfCardEq hB).symm
  let e' : Fin k ↪ P := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨κ, hκ, fun ρ => (S ρ).map e', fun ρ p => if hp : p ∈ B then g ρ (e.symm ⟨p, hp⟩) else 1,
    fun ρ => ⟨(Finset.card_map _).trans (hS ρ), ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    exact (e i).2
  · intro i hi j hj hij x
    have hm : ∀ (p) (hp : p ∈ B) (ρ), p ∈ (S ρ).map e' ↔ e.symm ⟨p, hp⟩ ∈ S ρ := by
      intro p hp ρ
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have : e.symm ⟨e' a, hp⟩ = a := e.symm_apply_apply a
        rwa [this]
      · exact fun h => ⟨_, h, congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩
    rw [← hd (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
      (fun h => hij (Subtype.ext_iff.1 (e.symm.injective h))) x]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ => ?_)
    simp only [hm i hi, hm j hj, hi, hj, dite_true]

/-- **Normal composition.** Let `N` be normal in `G`. Given a design over `G ⧸ N` of multiplicity
`t` with block sizes in `K`, suppose that `F_k(N)` holds for each `k ∈ K`. Then there is a design of
triples over `G` of the same multiplicity on the same points. -/
theorem normal_composition {P : Type} {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    [Finite G] {K : Set ℕ} {t : ℕ} (hQ : HasDesign P (G ⧸ N) K t) (hN : ∀ k ∈ K, F k N) :
    HasDesign P G {3} t := by
  classical
  obtain ⟨ι, hι, S, g, hS, hd⟩ := hQ
  choose κ hκ T f hT hf using fun r => (hN _ (hS r)).on_finset (S r) rfl
  -- lift the labels
  let l : ι → P → G := fun r p => (g r p).out
  have hl : ∀ r p, ((l r p : G) : G ⧸ N) = g r p := fun r p => QuotientGroup.out_eq' _
  refine ⟨Σ r, κ r, inferInstance, fun ρ => T ρ.1 ρ.2, fun ρ p => l ρ.1 p * f ρ.1 ρ.2 p,
    fun ρ => (hT ρ.1 ρ.2).1, ?_⟩
  intro i j hij x
  rw [← hd i j hij (x : G ⧸ N)]
  -- each block that sends `ij` to the class of `x` contributes one row
  have hone : ∀ r, i ∈ S r → j ∈ S r → g r i * (g r j)⁻¹ = (x : G ⧸ N) →
      Nat.card {ρ : κ r // i ∈ T r ρ ∧ j ∈ T r ρ ∧
        (l r i * f r ρ i) * (l r j * f r ρ j)⁻¹ = x} = 1 := by
    intro r hi hj hx
    have hn : (l r i)⁻¹ * x * l r j ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hl, hl, ← hx]
      group
    rw [← hf r i hi j hj hij ⟨_, hn⟩]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_)
    rw [Subtype.ext_iff]
    push_cast
    constructor
    · rintro rfl
      group
    · intro h
      calc (l r i * f r ρ i) * (l r j * f r ρ j)⁻¹
          = l r i * ((f r ρ i : G) * (f r ρ j : G)⁻¹) * (l r j)⁻¹ := by group
        _ = x := by rw [h]; group
  have hback : ∀ (r) (ρ : κ r), i ∈ T r ρ → j ∈ T r ρ →
      (l r i * f r ρ i) * (l r j * f r ρ j)⁻¹ = x →
      i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = (x : G ⧸ N) := by
    intro r ρ hi hj hx
    refine ⟨(hT r ρ).2 hi, (hT r ρ).2 hj, ?_⟩
    have h1 : ∀ n : N, ((n : G) : G ⧸ N) = 1 := fun n => (QuotientGroup.eq_one_iff _).2 n.2
    rw [← hx, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, hl, hl, h1, h1, mul_one, mul_one]
  let F' : {ρ : Σ r, κ r // i ∈ T ρ.1 ρ.2 ∧ j ∈ T ρ.1 ρ.2 ∧
      (l ρ.1 i * f ρ.1 ρ.2 i) * (l ρ.1 j * f ρ.1 ρ.2 j)⁻¹ = x} →
      {r : ι // i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = (x : G ⧸ N)} :=
    fun ρ => ⟨ρ.1.1, hback _ _ ρ.2.1 ρ.2.2.1 ρ.2.2.2⟩
  refine Nat.card_congr (Equiv.ofBijective F' ⟨?_, ?_⟩)
  · rintro ⟨⟨r, ρ⟩, h⟩ ⟨⟨r', ρ'⟩, h'⟩ e
    have e' : r = r' := Subtype.ext_iff.1 e
    subst e'
    obtain ⟨hi, hj, hx⟩ := hback _ _ h.1 h.2.1 h.2.2
    have := (Nat.card_eq_one_iff_unique.1 (hone r hi hj hx)).1
    have e2 := Subsingleton.elim (⟨ρ, h⟩ : {ρ : κ r // i ∈ T r ρ ∧ j ∈ T r ρ ∧
        (l r i * f r ρ i) * (l r j * f r ρ j)⁻¹ = x}) ⟨ρ', h'⟩
    have e3 : ρ = ρ' := Subtype.ext_iff.1 e2
    subst e3
    rfl
  · rintro ⟨r, hi, hj, hx⟩
    obtain ⟨ρ⟩ := (Nat.card_eq_one_iff_unique.1 (hone r hi hj hx)).2
    exact ⟨⟨⟨r, ρ.1⟩, ρ.2⟩, rfl⟩

end HPT

end
