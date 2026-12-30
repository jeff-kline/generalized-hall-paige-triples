-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

/-! # Three affine hyperplanes over the field of three elements, and a greedy choice -/

@[expose] public section

universe u

namespace HPT

/-- Choose values one after another, each time avoiding the conflicts with the values present. -/
theorem greedy {Γ D : Type*} [Inhabited D] (R : Γ → D → Γ → D → Prop) (Z : D → Prop)
    (symm : ∀ a d b d', R a d b d' → R b d' a d)
    (h : ∀ a (F : Γ → D), ∃ d, ¬ Z d ∧ ∀ b, ¬ R a d b (F b)) (s : Finset Γ) :
    ∃ F : Γ → D, (∀ a ∈ s, ¬ Z (F a)) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ R a (F a) b (F b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => default, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨F, h1, h2⟩ := ih
    obtain ⟨d, hd, hd'⟩ := h a F
    have hne : ∀ b ∈ s, b ≠ a := fun b hb e => ha (e ▸ hb)
    refine ⟨Function.update F a d, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (hne b hb)]
        exact h1 b hb
    · intro b hb c hc hbc
      rcases Finset.mem_insert.1 hb with hb' | hb'
      · rcases Finset.mem_insert.1 hc with hc' | hc'
        · exact absurd (hb'.trans hc'.symm) hbc
        · rw [hb', Function.update_self, Function.update_of_ne (hne c hc')]
          exact hd' c
      · rcases Finset.mem_insert.1 hc with hc' | hc'
        · rw [hc', Function.update_self, Function.update_of_ne (hne b hb')]
          exact fun e => hd' b (symm _ _ _ _ e)
        · rw [Function.update_of_ne (hne b hb'), Function.update_of_ne (hne c hc')]
          exact h2 b hb' c hc' hbc

variable {V : Type u} [AddCommGroup V] [Module (ZMod 3) V]

/-- Two linear forms that are not proportional. -/
structure Indep (f g : V →ₗ[ZMod 3] ZMod 3) : Prop where
  left : f ≠ 0
  right : g ≠ 0
  ne : f ≠ g
  ne_neg : f ≠ -g

theorem Indep.symm {f g : V →ₗ[ZMod 3] ZMod 3} (h : Indep f g) : Indep g f :=
  ⟨h.right, h.left, h.ne.symm, fun e => h.ne_neg (by rw [e, neg_neg])⟩

theorem Indep.exists_dual {f g : V →ₗ[ZMod 3] ZMod 3} (hfg : Indep f g) :
    ∃ u, f u = 1 ∧ g u = 0 := by
  by_contra h
  have hk : ∀ u, g u = 0 → f u = 0 := by
    intro u hu
    by_contra hne
    refine h ⟨(f u)⁻¹ • u, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
    · rw [map_smul, hu, smul_zero]
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hfg.left (LinearMap.ext h')
  have hgw : g w ≠ 0 := fun e => hw (hk w e)
  have key : ∀ v, f v = (f w * (g w)⁻¹) * g v := by
    intro v
    have h1 := hk (v - (g v * (g w)⁻¹) • w)
      (by rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hgw, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
    rw [h1]
    ring
  have hc : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ c = -1 := by decide
  rcases hc _ (mul_ne_zero hw (inv_ne_zero hgw)) with e | e
  · exact hfg.ne (LinearMap.ext fun v => by rw [key, e, one_mul])
  · exact hfg.ne_neg (LinearMap.ext fun v => by rw [key, e, neg_one_mul]; rfl)

/-- A linear map carrying the kernel of the first form to the kernel of the second, whose sum with
the identity carries it to the kernel of the third. -/
theorem exists_shear {f₁ f₂ f₃ : V →ₗ[ZMod 3] ZMod 3} (h12 : Indep f₁ f₂) (h13 : Indep f₁ f₃)
    (h23 : Indep f₂ f₃) : ∃ φ : V →ₗ[ZMod 3] V, ∀ v, f₁ v = 0 → f₂ (φ v) = 0 ∧
      f₃ (v + φ v) = 0 ∧ (φ v = 0 → v = 0) ∧ (v + φ v = 0 → v = 0) := by
  obtain ⟨u₁, h11, h21⟩ := h12.exists_dual
  obtain ⟨u₂, h22, h12'⟩ := h12.symm.exists_dual
  have two : ∀ v : V, v + v = 0 → v = 0 := by
    intro v hv
    have h3 : (3 : ZMod 3) • v = 0 := by
      rw [show (3 : ZMod 3) = 0 from rfl, zero_smul]
    have h4 : (3 : ZMod 3) • v = v + v + v := by
      rw [show (3 : ZMod 3) = 1 + 1 + 1 from by decide, add_smul, add_smul, one_smul]
    rw [h4, hv, zero_add] at h3
    exact h3
  let mk : V → V → V →ₗ[ZMod 3] V := fun p q =>
    LinearMap.id + f₂.smulRight p + f₃.smulRight q
  have hmk : ∀ p q v, mk p q v = v + f₂ v • p + f₃ v • q := fun p q v => rfl
  by_cases hdep : ∃ e, f₁ e = 0 ∧ f₂ e = 0 ∧ f₃ e = 1
  · obtain ⟨e, e1, e2, e3⟩ := hdep
    let p := u₁ - f₃ u₁ • e
    let q := u₂ - f₃ u₂ • e
    have p1 : f₁ p = 1 := by simp [p, h11, e1]
    have p2 : f₂ p = 0 := by simp [p, h21, e2]
    have p3 : f₃ p = 0 := by simp [p, e3]
    have q1 : f₁ q = 0 := by simp [q, h12', e1]
    have q2 : f₂ q = 1 := by simp [q, h22, e2]
    have q3 : f₃ q = 0 := by simp [q, e3]
    refine ⟨mk (p - q) (p + e), fun v hv => ?_⟩
    have a1 : f₁ (mk (p - q) (p + e) v) = f₂ v + f₃ v := by
      rw [hmk]
      simp [p1, q1, e1, hv]
    have a2 : f₂ (mk (p - q) (p + e) v) = 0 := by
      rw [hmk]
      simp [p2, q2, e2]
    have a3 : f₃ (mk (p - q) (p + e) v) = f₃ v + f₃ v := by
      rw [hmk]
      simp [p3, q3, e3]
    have t3 : ∀ x : ZMod 3, x + (x + x) = 0 := by decide
    have t2 : ∀ x : ZMod 3, x + x = 0 → x = 0 := by decide
    refine ⟨a2, by rw [map_add, a3, t3], fun h0 => ?_, fun h0 => ?_⟩
    · have b3 : f₃ v = 0 := t2 _ (by rw [← a3, h0, map_zero])
      have b2 : f₂ v = 0 := by
        have := a1
        rw [h0, map_zero, b3, add_zero] at this
        exact this.symm
      rw [hmk, b2, b3, zero_smul, zero_smul, add_zero, add_zero] at h0
      exact h0
    · have b2 : f₂ v = 0 := by
        have := congrArg f₂ h0
        rwa [map_add, a2, map_zero, add_zero] at this
      have b3 : f₃ v = 0 := by
        have := congrArg f₁ h0
        rwa [map_add, a1, map_zero, hv, b2, zero_add, zero_add] at this
      rw [hmk, b2, b3, zero_smul, zero_smul, add_zero, add_zero] at h0
      exact two v h0
  · have hz : ∀ w, f₁ w = 0 → f₂ w = 0 → f₃ w = 0 := by
      intro w w1 w2
      by_contra w3
      refine hdep ⟨(f₃ w)⁻¹ • w, ?_, ?_, ?_⟩
      · rw [map_smul, w1, smul_zero]
      · rw [map_smul, w2, smul_zero]
      · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ w3]
    have h3 : ∀ w, f₃ w = f₁ w * f₃ u₁ + f₂ w * f₃ u₂ := by
      intro w
      have := hz (w - f₁ w • u₁ - f₂ w • u₂) (by simp [h11, h12']) (by simp [h21, h22])
      simp only [map_sub, map_smul, smul_eq_mul] at this
      linear_combination this
    have hc : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := by decide
    have hα : f₃ u₁ ≠ 0 := by
      intro h0
      rcases hc (f₃ u₂) with e | e | e
      · exact h13.right (LinearMap.ext fun w => by rw [h3, h0, e]; simp)
      · exact h23.ne (LinearMap.ext fun w => by rw [h3 w, h0, e]; simp)
      · exact h23.ne_neg (LinearMap.ext fun w => by
          rw [LinearMap.neg_apply, h3 w, h0, e]; simp)
    have hβ : f₃ u₂ ≠ 0 := by
      intro h0
      rcases hc (f₃ u₁) with e | e | e
      · exact hα e
      · exact h13.ne (LinearMap.ext fun w => by rw [h3 w, h0, e]; simp)
      · exact h13.ne_neg (LinearMap.ext fun w => by
          rw [LinearMap.neg_apply, h3 w, h0, e]; simp)
    refine ⟨mk (-u₂ - (f₃ u₁ * f₃ u₂) • u₁) 0, fun v hv => ?_⟩
    have a1 : f₁ (mk (-u₂ - (f₃ u₁ * f₃ u₂) • u₁) 0 v) = -(f₂ v * (f₃ u₁ * f₃ u₂)) := by
      rw [hmk]
      simp [h11, h12', hv]
    have a2 : f₂ (mk (-u₂ - (f₃ u₁ * f₃ u₂) • u₁) 0 v) = 0 := by
      rw [hmk]
      simp [h21, h22]
    have a3 : f₃ (v + mk (-u₂ - (f₃ u₁ * f₃ u₂) • u₁) 0 v) = 0 := by
      rw [h3, map_add, map_add, a1, a2, hv]
      have : ∀ x a b : ZMod 3, a ≠ 0 → (0 + -(x * (a * b))) * a + (x + 0) * b = 0 := by decide
      exact this _ _ _ hα
    have fin : f₂ v * (f₃ u₁ * f₃ u₂) = 0 → f₂ v = 0 := fun h =>
      (mul_eq_zero.1 h).resolve_right (mul_ne_zero hα hβ)
    refine ⟨a2, a3, fun h0 => ?_, fun h0 => ?_⟩
    · have b2 : f₂ v = 0 := fin (by
        have := a1
        rw [h0, map_zero] at this
        exact neg_eq_zero.1 this.symm)
      rw [hmk, b2, zero_smul, smul_zero, add_zero, add_zero] at h0
      exact h0
    · have b2 : f₂ v = 0 := fin (by
        have := congrArg f₁ h0
        rw [map_add, a1, map_zero, hv, zero_add] at this
        exact neg_eq_zero.1 this)
      rw [hmk, b2, zero_smul, smul_zero, add_zero, add_zero] at h0
      exact two v h0

theorem Indep.card_le [Finite V] {f g : V →ₗ[ZMod 3] ZMod 3} (h : Indep f g) (c d : ZMod 3) :
    Nat.card {v // g v = d} ≤ Nat.card {v // f v = c} := by
  obtain ⟨u, u1, u2⟩ := h.exists_dual
  obtain ⟨w, w1, w2⟩ := h.symm.exists_dual
  let ψ : V → V := fun v => v + f v • (w - u) + g v • (u - w)
  have hf : ∀ v, f (ψ v) = g v := by
    intro v
    simp [ψ, u1, w2]
  have hg : ∀ v, g (ψ v) = f v := by
    intro v
    simp [ψ, u2, w1]
  refine Nat.card_le_card_of_injective
    (fun v => ⟨ψ v.1 + (c - d) • u, by rw [map_add, hf, v.2, map_smul, u1]; simp⟩) ?_
  intro a b hab
  have h1 : ψ a.1 = ψ b.1 := add_right_cancel (congrArg Subtype.val hab)
  have h2 : g a.1 = g b.1 := by rw [← hf, h1, hf]
  have h3 : f a.1 = f b.1 := by rw [← hg, h1, hg]
  apply Subtype.ext
  simp only [ψ, h2, h3] at h1
  exact add_right_cancel (add_right_cancel h1)

/-- **Three lists.** For three pairwise independent linear forms, three affine hyperplanes in the
three directions have bijective lists in which the third vector is the sum of the first two. -/
theorem three_lists [Finite V] {f₁ f₂ f₃ : V →ₗ[ZMod 3] ZMod 3} (h12 : Indep f₁ f₂)
    (h13 : Indep f₁ f₃) (h23 : Indep f₂ f₃) (c₁ c₂ c₃ : ZMod 3) :
    ∃ y : {v // f₁ v = c₁} → V, (∀ w, f₂ (y w) = c₂ ∧ f₃ (w.1 + y w) = c₃) ∧
      (∀ v, f₂ v = c₂ → ∃! w, y w = v) ∧ ∀ v, f₃ v = c₃ → ∃! w, w.1 + y w = v := by
  obtain ⟨φ, hφ⟩ := exists_shear h12 h13 h23
  obtain ⟨u, u1, -⟩ := h12.exists_dual
  obtain ⟨p, p1, p2⟩ := h23.exists_dual
  obtain ⟨q, q1, q2⟩ := h23.symm.exists_dual
  let v₀ := c₁ • u
  have hv₀ : f₁ v₀ = c₁ := by simp [v₀, u1]
  let b₀ := c₂ • p + (c₃ - f₃ v₀) • q
  have hb2 : f₂ b₀ = c₂ := by simp [b₀, p1, q2]
  have hb3 : f₃ b₀ = c₃ - f₃ v₀ := by simp [b₀, p2, q1]
  let y : {v // f₁ v = c₁} → V := fun w => φ (w.1 - v₀) + b₀
  have hd : ∀ w : {v // f₁ v = c₁}, f₁ (w.1 - v₀) = 0 := fun w => by
    rw [map_sub, w.2, hv₀, sub_self]
  have hd' : ∀ w w' : {v // f₁ v = c₁}, f₁ (w.1 - w'.1) = 0 := fun w w' => by
    rw [map_sub, w.2, w'.2, sub_self]
  have hy2 : ∀ w, f₂ (y w) = c₂ := fun w => by
    change f₂ (φ (w.1 - v₀) + b₀) = _
    rw [map_add, (hφ _ (hd w)).1, hb2, zero_add]
  have hy3 : ∀ w, f₃ (w.1 + y w) = c₃ := fun w => by
    have h1 := (hφ _ (hd w)).2.1
    have h2 : w.1 + y w = (w.1 - v₀ + φ (w.1 - v₀)) + (v₀ + b₀) := by
      simp only [y]
      abel
    rw [h2, map_add, h1, map_add, hb3]
    ring
  have hyd : ∀ w w', y w - y w' = φ (w.1 - w'.1) := fun w w' => by
    simp only [y]
    rw [add_sub_add_right_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  have i2 : Function.Injective fun w => (⟨y w, hy2 w⟩ : {v // f₂ v = c₂}) := by
    intro w w' h
    have h1 : y w = y w' := congrArg Subtype.val h
    have h2 := hyd w w'
    rw [h1, sub_self] at h2
    exact Subtype.ext (sub_eq_zero.1 ((hφ _ (hd' w w')).2.2.1 h2.symm))
  have i3 : Function.Injective fun w => (⟨w.1 + y w, hy3 w⟩ : {v // f₃ v = c₃}) := by
    intro w w' h
    have h1 : w.1 + y w = w'.1 + y w' := congrArg Subtype.val h
    have h2 : (w.1 - w'.1) + φ (w.1 - w'.1) = 0 := by
      rw [← hyd, sub_add_sub_comm, h1, sub_self]
    exact Subtype.ext (sub_eq_zero.1 ((hφ _ (hd' w w')).2.2.2 h2))
  have b2 := i2.bijective_of_nat_card_le (h12.card_le c₁ c₂)
  have b3 := i3.bijective_of_nat_card_le (h13.card_le c₁ c₃)
  refine ⟨y, fun w => ⟨hy2 w, hy3 w⟩, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨w, hw, hu⟩ := b2.existsUnique ⟨v, hv⟩
    exact ⟨w, congrArg Subtype.val hw, fun w' h => hu w' (Subtype.ext h)⟩
  · obtain ⟨w, hw, hu⟩ := b3.existsUnique ⟨v, hv⟩
    exact ⟨w, congrArg Subtype.val hw, fun w' h => hu w' (Subtype.ext h)⟩

/-- Number the occurrences of each quotient by a group below `t` and a residue modulo three. -/
theorem exists_numbering {P κ : Type*} {Q : Type*} [Group Q] [Finite κ] {S : κ → Finset P}
    {g : κ → P → Q} {t : ℕ}
    (hd : ∀ i j, i ≠ j → ∀ x, Nat.card {r // i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = x} = 3 * t) :
    ∃ num : κ → P → P → ℕ × ZMod 3, ∀ i j, i ≠ j →
      (∀ r, i ∈ S r → j ∈ S r → (num r i j).1 < t) ∧
      (∀ r r', i ∈ S r → j ∈ S r → i ∈ S r' → j ∈ S r' →
        g r i * (g r j)⁻¹ = g r' i * (g r' j)⁻¹ → num r i j = num r' i j → r = r') ∧
      ∀ q s c, s < t → ∃ r, i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = q ∧ num r i j = (s, c) := by
  classical
  have h : ∀ i j, i ≠ j → ∀ x,
      Nonempty ({r // i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = x} ≃ Fin t × ZMod 3) := by
    intro i j hij x
    have h1 : Nat.card (Fin t × ZMod 3) = 3 * t := by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod, mul_comm]
    exact ⟨(Finite.equivFinOfCardEq (hd i j hij x)).trans (Finite.equivFinOfCardEq h1).symm⟩
  let ε := fun i j hij x => (h i j hij x).some
  let num : κ → P → P → ℕ × ZMod 3 := fun r i j =>
    if h : i ∈ S r ∧ j ∈ S r ∧ i ≠ j then
      (((ε i j h.2.2 _ ⟨r, h.1, h.2.1, rfl⟩).1 : ℕ), (ε i j h.2.2 _ ⟨r, h.1, h.2.1, rfl⟩).2)
    else (0, 0)
  have hnum : ∀ i j (hij : i ≠ j) q r (h : i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = q),
      num r i j = (((ε i j hij q ⟨r, h⟩).1 : ℕ), (ε i j hij q ⟨r, h⟩).2) := by
    rintro i j hij q r ⟨h1, h2, rfl⟩
    exact dite_eq_left (⟨h1, h2, hij⟩ : i ∈ S r ∧ j ∈ S r ∧ i ≠ j)
  refine ⟨num, fun i j hij => ⟨fun r h1 h2 => ?_, fun r r' h1 h2 h1' h2' hq hn => ?_,
    fun q s c hs => ?_⟩⟩
  · rw [hnum i j hij _ r ⟨h1, h2, rfl⟩]
    exact Fin.is_lt _
  · rw [hnum i j hij _ r ⟨h1, h2, hq⟩, hnum i j hij _ r' ⟨h1', h2', rfl⟩, Prod.mk.injEq] at hn
    have h3 := (ε i j hij _).injective (Prod.ext (Fin.ext hn.1) hn.2)
    exact congrArg Subtype.val h3
  · obtain ⟨⟨r, hr⟩, he⟩ := (ε i j hij q).surjective (⟨s, hs⟩, c)
    refine ⟨r, hr.1, hr.2.1, hr.2.2, ?_⟩
    rw [hnum i j hij q r hr, he]

end HPT

end
