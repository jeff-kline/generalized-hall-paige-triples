-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Thirds
public import HPT.Classes

/-! # Many simple factors (Lemma 12, Section 2.5) -/

@[expose] public section

universe u

namespace HPT

section

variable {S : Type u} [Group S]

/-- A part `A` of a group that can be restricted on the side `e` of a triangle: there are three lists of
triples `(a, b, a b)`, each running once through `A` in position `e`, that together run once through the
group in each of the other two positions. -/
def Part (e : Fin 3) (A : Set S) : Prop :=
  ∃ τ : ZMod 3 × A → Fin 3 → S, (∀ w, τ w 0 * τ w 1 = τ w 2) ∧ (∀ w, τ w e = w.2) ∧
    ∀ e', e' ≠ e → Function.Bijective fun w => τ w e'

theorem three_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  revert e
  decide

/-- A part for the first side serves on every side. -/
theorem Part.rot {A : Set S} (h : Part 0 A) (e : Fin 3) : Part e A := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  have b1 := h3 1 (by decide)
  have b2 := h3 2 (by decide)
  have inv : Function.Bijective fun x : S => x⁻¹ := (Equiv.inv S).bijective
  rcases three_cases e with rfl | rfl | rfl
  · exact ⟨τ, h1, h2, h3⟩
  · refine ⟨fun w => ![(τ w 2)⁻¹, τ w 0, (τ w 1)⁻¹], fun w => ?_, h2, fun e' he => ?_⟩
    · change (τ w 2)⁻¹ * τ w 0 = (τ w 1)⁻¹
      rw [← h1]
      group
    · rcases three_cases e' with rfl | rfl | rfl
      · exact inv.comp b2
      · exact absurd rfl he
      · exact inv.comp b1
  · refine ⟨fun w => ![τ w 2, (τ w 1)⁻¹, τ w 0], fun w => ?_, h2, fun e' he => ?_⟩
    · change τ w 2 * (τ w 1)⁻¹ = τ w 0
      rw [← h1]
      group
    · rcases three_cases e' with rfl | rfl | rfl
      · exact b2
      · exact inv.comp b1
      · exact absurd rfl he

/-- Parts are preserved by automorphisms and translations. -/
theorem Part.twist {A : Set S} (h : Part 0 A) (α : S ≃* S) (c : S) : Part 0 {s | α s * c ∈ A} := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  let θ : ZMod 3 × {s | α s * c ∈ A} → ZMod 3 × A := fun w => (w.1, ⟨α w.2 * c, w.2.2⟩)
  have hθ : Function.Bijective θ := by
    constructor
    · rintro ⟨u, s, hs⟩ ⟨u', s', hs'⟩ e
      have e1 : u = u' := congrArg Prod.fst e
      have e2 : α s * c = α s' * c := congrArg (fun x => (x.2 : S)) e
      have e3 := α.injective (mul_right_cancel e2)
      subst e1
      subst e3
      rfl
    · rintro ⟨u, a, ha⟩
      have h4 : α (α.symm (a * c⁻¹)) * c = a := by
        rw [MulEquiv.apply_symm_apply, inv_mul_cancel_right]
      exact ⟨(u, ⟨α.symm (a * c⁻¹), show α _ * c ∈ A by rwa [h4]⟩), Prod.ext rfl (Subtype.ext h4)⟩
  refine ⟨fun w => ![w.2, α.symm (c * τ (θ w) 1), α.symm (τ (θ w) 2)], fun w => ?_, fun w => rfl,
    fun e' he => ?_⟩
  · change (w.2 : S) * α.symm (c * τ (θ w) 1) = α.symm (τ (θ w) 2)
    apply α.injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, ← h1, h2, ← mul_assoc]
  · rcases three_cases e' with rfl | rfl | rfl
    · exact absurd rfl he
    · exact α.symm.bijective.comp ((Group.mulLeft_bijective c).comp ((h3 1 (by decide)).comp hθ))
    · exact α.symm.bijective.comp ((h3 2 (by decide)).comp hθ)

/-- A finite group of order divisible by three with a complete mapping is divided into three parts. -/
theorem exists_parts [Finite S] (h3 : 3 ∣ Nat.card S) (hcm : HasCompleteMapping S) :
    ∃ χ : S → ZMod 3, ∀ k, Part 0 {s | χ s = k} := by
  obtain ⟨f, hf, hf'⟩ := hcm
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 h3
  let P := Subgroup.zpowers g
  have hP : Nat.card P = 3 := by rw [Nat.card_zpowers, hg]
  let ε : ZMod 3 ≃ P := (Finite.card_eq.1 (by rw [Nat.card_zmod, hP])).some
  have hfib : ∀ y : S → S, Function.Bijective y → ∀ x,
      Nat.card {x' // (y x' : S ⧸ P) = y x} = 3 := by
    intro y hy x
    rw [← hP]
    refine Nat.card_congr (Equiv.ofBijective (fun x' : {x' // (y x' : S ⧸ P) = y x} =>
      (⟨(y x)⁻¹ * y x', QuotientGroup.eq.1 x'.2.symm⟩ : P)) ⟨?_, ?_⟩)
    · intro a b h
      exact Subtype.ext (hy.1 (mul_left_cancel (congrArg Subtype.val h)))
    · rintro ⟨z, hz⟩
      obtain ⟨x', hx'⟩ := hy.2 (y x * z)
      refine ⟨⟨x', ?_⟩, Subtype.ext ?_⟩
      · rw [hx', eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
        exact hz
      · change (y x)⁻¹ * y x' = z
        rw [hx', inv_mul_cancel_left]
  obtain ⟨c, hc, hcj⟩ := exists_transversals 3 (fun x => ((x⁻¹ * f x : S) : S ⧸ P))
    (fun x => ((f x : S) : S ⧸ P)) (hfib _ hf') (hfib _ hf)
  refine ⟨fun s => (c s : ZMod 3), fun k => ?_⟩
  have hck : ∀ s, (c s : ZMod 3) = k ↔ c s = k.val := by
    intro s
    constructor
    · rintro rfl
      exact (ZMod.val_natCast_of_lt (hc s)).symm
    · intro h
      rw [h, ZMod.natCast_zmod_val]
  have hbij : ∀ y : S → S, Function.Bijective y →
      (∀ x, ∃! z, c z = k.val ∧ (y z : S ⧸ P) = y x) →
      Function.Bijective fun w : ZMod 3 × {s | (c s : ZMod 3) = k} => y w.2 * ε w.1 := by
    intro y hy hu
    constructor
    · rintro ⟨u, s, hs⟩ ⟨u', s', hs'⟩ e
      have e : y s * ε u = y s' * ε u' := e
      have e1 : (y s : S ⧸ P) = y s' := by
        rw [QuotientGroup.eq]
        have : (y s)⁻¹ * y s' = ε u * (ε u' : S)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
        rw [this]
        exact P.mul_mem (ε u).2 (P.inv_mem (ε u').2)
      have e2 : s = s' := (hu s').unique ⟨(hck s).1 hs, e1⟩ ⟨(hck s').1 hs', rfl⟩
      subst e2
      have e3 : u = u' := ε.injective (Subtype.ext (mul_left_cancel e))
      subst e3
      rfl
    · intro z
      obtain ⟨x, rfl⟩ := hy.2 z
      obtain ⟨s, ⟨hs, hsx⟩, -⟩ := hu x
      refine ⟨(ε.symm ⟨(y s)⁻¹ * y x, QuotientGroup.eq.1 hsx⟩, ⟨s, (hck s).2 hs⟩), ?_⟩
      change y s * (ε (ε.symm _) : S) = y x
      rw [Equiv.apply_symm_apply, mul_inv_cancel_left]
  refine ⟨fun w => ![w.2, (w.2 : S)⁻¹ * f w.2 * ε w.1, f w.2 * ε w.1], fun w => ?_, fun w => rfl,
    fun e' he => ?_⟩
  · change (w.2 : S) * ((w.2 : S)⁻¹ * f w.2 * ε w.1) = f w.2 * ε w.1
    group
  · rcases three_cases e' with rfl | rfl | rfl
    · exact absurd rfl he
    · exact hbij (fun x => x⁻¹ * f x) hf' fun x => (hcj k.val (ZMod.val_lt k) x).1
    · exact hbij f hf fun x => (hcj k.val (ZMod.val_lt k) x).2

/-- The three list indices are `r`, `s` and `r + s`: any two determine the third. -/
theorem index_eq : ∀ (e : Fin 3) (J : Fin 3 → ZMod 3), ∃ q : ZMod 3 × ZMod 3,
    (∀ c, c ≠ e → (![q.1, q.2, q.1 + q.2] : Fin 3 → ZMod 3) c = J c) ∧
    ∀ q' : ZMod 3 × ZMod 3, (∀ c, c ≠ e → (![q'.1, q'.2, q'.1 + q'.2] : Fin 3 → ZMod 3) c = J c) →
      q' = q := by
  decide +kernel

/-- **Three restricted coordinates.** Let `Θ : L → S ^ 3` be surjective with a complete mapping of its
kernel. If the coordinate `e` is restricted to a part on the side `e`, for `e = 0, 1, 2`, the restricted
sets can be filled. -/
theorem fill_coordinates {L : Type u} [Group L] [Finite S] (Θ : L →* (Fin 3 → S))
    (hΘ : Function.Surjective Θ) (hW : HasCompleteMapping Θ.ker) [Finite L] (A : Fin 3 → Set S)
    (hA : ∀ e, Part e (A e)) :
    ∃ (W : Type u) (_ : Finite W) (m : W → Fin 3 → L), (∀ w, m w 0 * m w 1 = m w 2) ∧
      ∀ e, Set.BijOn (fun w => m w e) Set.univ {x | Θ x e ∈ A e} := by
  classical
  choose τ h1 h2 h3 using hA
  obtain ⟨f, hf, hf'⟩ := hW
  let R : Type u := (ZMod 3 × ZMod 3) × (∀ c, A c)
  let ix : R → Fin 3 → ZMod 3 := fun ρ => ![ρ.1.1, ρ.1.2, ρ.1.1 + ρ.1.2]
  let vec : R → Fin 3 → Fin 3 → S := fun ρ e c => τ c (ix ρ c, ρ.2 c) e
  have hvec : ∀ ρ, vec ρ 0 * vec ρ 1 = vec ρ 2 := fun ρ => funext fun c => h1 c _
  have key : ∀ e (v : Fin 3 → S), v e ∈ A e → ∃ ρ, vec ρ e = v ∧ ∀ ρ', vec ρ' e = v → ρ' = ρ := by
    intro e v hv
    have hex : ∀ c, ∃ (j : ZMod 3) (s : A c), (∀ j', c = e → τ c (j', s) e = v c) ∧
        (c ≠ e → τ c (j, s) e = v c) ∧
        ∀ j' s', τ c (j', s') e = v c → s' = s ∧ (c ≠ e → j' = j) := by
      intro c
      by_cases hc : c = e
      · subst hc
        refine ⟨0, ⟨v c, hv⟩, fun j' _ => h2 c _, fun h => absurd rfl h, fun j' s' h => ⟨?_, fun h =>
          absurd rfl h⟩⟩
        exact Subtype.ext ((h2 c (j', s')).symm.trans h)
      · obtain ⟨⟨j, s⟩, hjs⟩ := (h3 c e (Ne.symm hc)).2 (v c)
        refine ⟨j, s, fun _ h => absurd h hc, fun _ => hjs, fun j' s' h => ?_⟩
        have h4 := (h3 c e (Ne.symm hc)).1 (h.trans hjs.symm)
        exact ⟨congrArg Prod.snd h4, fun _ => congrArg Prod.fst h4⟩
    choose J s e1 e2 e3 using hex
    obtain ⟨q, hq, hqu⟩ := index_eq e J
    refine ⟨(q, s), funext fun c => ?_, fun ρ' h => ?_⟩
    · by_cases hc : c = e
      · exact e1 c _ hc
      · change τ c (ix (q, s) c, s c) e = v c
        rw [show ix (q, s) c = J c from hq c hc]
        exact e2 c hc
    · have h4 := fun c => e3 c _ _ (congrFun h c)
      exact Prod.ext (hqu ρ'.1 fun c hc => (h4 c).2 hc) (funext fun c => (h4 c).1)
  let a : R → Fin 3 → L := fun ρ e => Function.surjInv hΘ (vec ρ e)
  have ha : ∀ ρ e, Θ (a ρ e) = vec ρ e := fun ρ e => Function.surjInv_eq hΘ _
  have hk : ∀ x : Θ.ker, Θ x = 1 := fun x => x.2
  let m : R × Θ.ker → Fin 3 → L := fun w =>
    ![a w.1 0 * (a w.1 1 * w.2 * (a w.1 1)⁻¹), a w.1 1 * ((w.2 : L)⁻¹ * f w.2),
      a w.1 0 * a w.1 1 * f w.2]
  have hm : ∀ w e, Θ (m w e) = vec w.1 e := by
    intro w e
    rcases three_cases e with rfl | rfl | rfl
    · change Θ (a w.1 0 * (a w.1 1 * w.2 * (a w.1 1)⁻¹)) = _
      rw [map_mul, map_mul, map_mul, map_inv, hk, mul_one, mul_inv_cancel, mul_one, ha]
    · change Θ (a w.1 1 * ((w.2 : L)⁻¹ * f w.2)) = _
      rw [map_mul, map_mul, map_inv, hk, hk, inv_one, mul_one, mul_one, ha]
    · change Θ (a w.1 0 * a w.1 1 * f w.2) = _
      rw [map_mul, map_mul, hk, mul_one, ha, ha, hvec]
  have hx : ∀ ρ e z, Θ z = vec ρ e → ∃ x, m (ρ, x) e = z ∧ ∀ x', m (ρ, x') e = z → x' = x := by
    intro ρ e z hz
    rcases three_cases e with rfl | rfl | rfl
    · refine ⟨⟨(a ρ 1)⁻¹ * ((a ρ 0)⁻¹ * z) * a ρ 1, ?_⟩, ?_, fun x' h => Subtype.ext ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hz, ha, ha,
          inv_mul_cancel, mul_one, inv_mul_cancel]
      · change a ρ 0 * (a ρ 1 * ((a ρ 1)⁻¹ * ((a ρ 0)⁻¹ * z) * a ρ 1) * (a ρ 1)⁻¹) = z
        group
      · have h : a ρ 0 * (a ρ 1 * x' * (a ρ 1)⁻¹) = z := h
        change (x' : L) = (a ρ 1)⁻¹ * ((a ρ 0)⁻¹ * z) * a ρ 1
        rw [← h]
        group
    · obtain ⟨x, hx, hu⟩ := hf'.existsUnique (⟨(a ρ 1)⁻¹ * z, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hz, ha, inv_mul_cancel]⟩ : Θ.ker)
      refine ⟨x, ?_, fun x' h => hu x' (Subtype.ext ?_)⟩
      · change a ρ 1 * ((x : L)⁻¹ * f x) = z
        rw [show (x : L)⁻¹ * f x = (a ρ 1)⁻¹ * z from congrArg Subtype.val hx, mul_inv_cancel_left]
      · have h : a ρ 1 * ((x' : L)⁻¹ * f x') = z := h
        change (x' : L)⁻¹ * f x' = (a ρ 1)⁻¹ * z
        rw [← h, inv_mul_cancel_left]
    · obtain ⟨x, hx, hu⟩ := hf.existsUnique (⟨(a ρ 0 * a ρ 1)⁻¹ * z, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hz, ha, ha, hvec, inv_mul_cancel]⟩ : Θ.ker)
      refine ⟨x, ?_, fun x' h => hu x' (Subtype.ext ?_)⟩
      · change a ρ 0 * a ρ 1 * f x = z
        rw [show (f x : L) = (a ρ 0 * a ρ 1)⁻¹ * z from congrArg Subtype.val hx, mul_inv_cancel_left]
      · have h : a ρ 0 * a ρ 1 * f x' = z := h
        change (f x' : L) = (a ρ 0 * a ρ 1)⁻¹ * z
        rw [← h, inv_mul_cancel_left]
  refine ⟨R × Θ.ker, inferInstance, m, fun w => ?_, fun e => ⟨fun w _ => ?_, fun w _ w' _ h => ?_,
    fun z hz => ?_⟩⟩
  · change a w.1 0 * (a w.1 1 * w.2 * (a w.1 1)⁻¹) * (a w.1 1 * ((w.2 : L)⁻¹ * f w.2)) =
      a w.1 0 * a w.1 1 * f w.2
    group
  · change Θ (m w e) e ∈ A e
    rw [hm]
    change τ e _ e ∈ A e
    rw [h2]
    exact (w.1.2 e).2
  · have h : m w e = m w' e := h
    have hv : vec w.1 e = vec w'.1 e := by rw [← hm, ← hm, h]
    have hmem : vec w'.1 e e ∈ A e := by
      change τ e _ e ∈ A e
      rw [h2]
      exact (w'.1.2 e).2
    obtain ⟨ρ, -, hu⟩ := key e _ hmem
    have h4 : w.1 = w'.1 := (hu _ hv).trans (hu _ rfl).symm
    obtain ⟨ρ₁, x⟩ := w
    obtain ⟨ρ₂, x'⟩ := w'
    change ρ₁ = ρ₂ at h4
    subst h4
    obtain ⟨y, -, hy⟩ := hx ρ₁ e _ (hm (ρ₁, x') e)
    rw [hy x h, hy x' rfl]
  · obtain ⟨ρ, hρ, -⟩ := key e (Θ z) hz
    obtain ⟨x, hx, -⟩ := hx ρ e z hρ.symm
    exact ⟨(ρ, x), trivial, hx⟩

/-- A homomorphism from a power of a nonabelian simple group `S` onto `S` is a coordinate followed by an
automorphism. -/
theorem coordinate_of_surjective {d : ℕ} (hS : IsSimpleGroup S) (hna : ∃ a b : S, a * b ≠ b * a)
    (f : (Fin d → S) →* S) (hf : Function.Surjective f) :
    ∃ (k : Fin d) (α : S ≃* S), ∀ y, f y = α (y k) := by
  classical
  let j : Fin d → S →* (Fin d → S) := fun k => MonoidHom.mulSingle (fun _ => S) k
  have hj : ∀ k s, j k s = Pi.mulSingle k s := fun k s => rfl
  have hn : ∀ k, (f.comp (j k)).range.Normal := by
    refine fun k => ⟨?_⟩
    rintro _ ⟨s, rfl⟩ g
    obtain ⟨y, rfl⟩ := hf g
    refine ⟨y k * s * (y k)⁻¹, ?_⟩
    change f (j k _) = f y * f (j k s) * (f y)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi
      simp [hj]
    · simp [hj, Pi.mulSingle_eq_of_ne hi]
  have hex : ∃ k, (f.comp (j k)).range = ⊤ := by
    by_contra h
    push Not at h
    have h1 : f = 1 := MonoidHom.pi_ext fun k s => by
      have h2 := ((hn k).eq_bot_or_eq_top).resolve_right (h k)
      have h3 : f (j k s) ∈ (f.comp (j k)).range := ⟨s, rfl⟩
      rw [h2, Subgroup.mem_bot] at h3
      exact h3
    obtain ⟨a, b, hab⟩ := hna
    obtain ⟨y, hy⟩ := hf a
    obtain ⟨z, hz⟩ := hf b
    rw [h1, MonoidHom.one_apply] at hy hz
    exact hab (by rw [← hy, ← hz])
  obtain ⟨k, hk⟩ := hex
  have hoff : ∀ i, i ≠ k → ∀ s, f (j i s) = 1 := by
    intro i hi s
    have h1 : f (j i s) ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨t, rfl⟩ : g ∈ (f.comp (j k)).range := hk ▸ Subgroup.mem_top g
      change f (j k t) * f (j i s) = f (j i s) * f (j k t)
      rw [← map_mul, ← map_mul]
      congr 1
      exact (Pi.mulSingle_commute (f := fun _ => S) hi.symm t s)
    have h2 : Subgroup.center S = ⊥ := by
      refine ((inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top).resolve_right fun h => ?_
      obtain ⟨a, b, hab⟩ := hna
      exact hab (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a)
    rwa [h2, Subgroup.mem_bot] at h1
  have hbij : Function.Bijective (f.comp (j k)) := by
    refine ⟨?_, MonoidHom.range_eq_top.1 hk⟩
    rw [← MonoidHom.ker_eq_bot_iff]
    refine ((inferInstance : (f.comp (j k)).ker.Normal).eq_bot_or_eq_top).resolve_right fun h => ?_
    have h1 : ∀ s, (f.comp (j k)) s = 1 := fun s => MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top s)
    obtain ⟨a, b, hab⟩ := hna
    obtain ⟨y, hy⟩ := MonoidHom.range_eq_top.1 hk a
    obtain ⟨z, hz⟩ := MonoidHom.range_eq_top.1 hk b
    rw [h1] at hy hz
    exact hab (by rw [← hy, ← hz])
  refine ⟨k, MulEquiv.ofBijective _ hbij, fun y => ?_⟩
  have h1 : f = (f.comp (j k)).comp (Pi.evalMonoidHom (fun _ => S) k) := MonoidHom.pi_ext fun i s => by
    change f (j i s) = f (j k ((Pi.mulSingle i s : Fin d → S) k))
    by_cases hi : i = k
    · subst hi
      rw [Pi.mulSingle_eq_same]
    · rw [hoff i hi, Pi.mulSingle_eq_of_ne (Ne.symm hi), map_one, map_one]
  exact congrArg (fun φ : (Fin d → S) →* S => φ y) h1

end

/-- **Many simple factors (Lemma 12).** Let `L` be a normal subgroup of the finite group `H` with a
homomorphism onto `S ^ d` whose kernel is normal in `H`, where `S` is a nonabelian finite simple group of
order divisible by three and `d ≥ 7`. A design at multiplicity `3 t` over `H ⧸ L` gives one at
multiplicity `t` over `H`. Quoted results, as hypotheses: the Hall--Paige theorem and the odd order
theorem. -/
theorem many_factors
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    {v t d : ℕ} {H S : Type u} [Group H] [Finite H] [Group S] [Finite S] (L : Subgroup H) [L.Normal]
    (hS : IsSimpleGroup S) (hna : ∃ a b : S, a * b ≠ b * a) (h3 : 3 ∣ Nat.card S) (hd : 7 ≤ d)
    (ψ : L →* (Fin d → S)) (hψ : Function.Surjective ψ)
    (hker : ∀ (h : H) (x : L), ψ x = 1 → ψ (MulAut.conjNormal h x) = 1)
    (hdes : HasDesign (Fin v) (H ⧸ L) {3} (3 * t)) : HasDesign (Fin v) H {3} t := by
  classical
  have hSns : ¬ Group.IsSolvable S := fun h => by
    obtain ⟨a, b, hab⟩ := hna
    exact hab (IsSimpleGroup.comm_iff_isSolvable.2 h a b)
  obtain ⟨χ, hχ⟩ := exists_parts h3 (hHP S fun h => hSns (isSolvable_of_cyclicSylow2 hFT h))
  -- conjugation permutes the coordinates
  have hcoord : ∀ (h : H) (k : Fin d), ∃ (l : Fin d) (α : S ≃* S), ∀ x : L,
      ψ (MulAut.conjNormal h x) k = α (ψ x l) := by
    intro h k
    let g₀ : L →* S := (Pi.evalMonoidHom (fun _ => S) k).comp
      (ψ.comp (MulAut.conjNormal h : L ≃* L).toMonoidHom)
    have hg₀ : ψ.ker ≤ g₀.ker := fun x hx => by
      rw [MonoidHom.mem_ker] at hx ⊢
      change ψ (MulAut.conjNormal h x) k = 1
      rw [hker h x hx]
      rfl
    let f := ψ.liftOfRightInverse _ (Function.rightInverse_surjInv hψ) ⟨g₀, hg₀⟩
    have hf : ∀ x, f (ψ x) = ψ (MulAut.conjNormal h x) k := fun x =>
      ψ.liftOfRightInverse_comp_apply _ _ ⟨g₀, hg₀⟩ x
    have hfs : Function.Surjective f := by
      intro s
      obtain ⟨x, hx⟩ := hψ (Pi.mulSingle k s)
      obtain ⟨y, rfl⟩ := (MulAut.conjNormal h : L ≃* L).surjective x
      exact ⟨ψ y, by rw [hf, hx, Pi.mulSingle_eq_same]⟩
    obtain ⟨l, α, hα⟩ := coordinate_of_surjective hS hna f hfs
    exact ⟨l, α, fun x => by rw [← hf, hα]⟩
  choose σ α hσ using hcoord
  have hσi : ∀ h, Function.Injective (σ h) := by
    intro h k k' hkk
    by_contra hne
    obtain ⟨s, hs⟩ := exists_ne (1 : S)
    obtain ⟨x, hx⟩ := hψ (Pi.mulSingle k s)
    obtain ⟨y, rfl⟩ := (MulAut.conjNormal h : L ≃* L).surjective x
    have h1 := hσ h k y
    have h2 := hσ h k' y
    rw [hx, Pi.mulSingle_eq_same] at h1
    rw [hx, Pi.mulSingle_eq_of_ne (Ne.symm hne), eq_comm, map_eq_one_iff _ (α h k').injective,
      ← hkk] at h2
    rw [h2, map_one] at h1
    exact hs h1
  let q := QuotientGroup.mk' L
  let o : H → H := fun z => (q z).out
  have ho : ∀ z, z * (o z)⁻¹ ∈ L := fun z => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
    exact (QuotientGroup.out_eq' (q z)).symm
  refine lift_by_thirds (D := Fin d) (by rwa [Nat.card_fin]) q (QuotientGroup.mk'_surjective L)
    (fun k z => χ (ψ ⟨z * (o z)⁻¹, ho z⟩ k)) (fun k p e => σ (p (src e)) k)
    (fun p e => hσi _) (fun p k hk c => ?_) hdes
  let l : Fin 3 → Fin d := fun e => σ (p (src e)) (k e)
  have hl : Function.Injective l := fun e e' h => by
    by_contra hne
    exact hk e e' hne h
  let Θ : L →* (Fin 3 → S) := (MonoidHom.pi fun e => Pi.evalMonoidHom (fun _ => S) (l e)).comp ψ
  have hΘe : ∀ x e, Θ x e = ψ x (l e) := fun _ _ => rfl
  have hΘ : Function.Surjective Θ := by
    intro y
    obtain ⟨x, hx⟩ := hψ (Function.extend l y 1)
    refine ⟨x, funext fun e => ?_⟩
    rw [hΘe, hx, hl.extend_apply]
  have hW : HasCompleteMapping Θ.ker := by
    refine hHP _ fun h => hSns ?_
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range l := by
      by_contra h
      push Not at h
      have h1 := Nat.card_le_card_of_surjective l h
      rw [Nat.card_fin, Nat.card_fin] at h1
      omega
    have h1 := isSolvable_of_cyclicSylow2 hFT h
    refine Group.isSolvable_of_surjective
      (f := (Pi.evalMonoidHom (fun _ => S) i).comp (ψ.comp Θ.ker.subtype)) fun s => ?_
    obtain ⟨x, hx⟩ := hψ (Pi.mulSingle i s)
    refine ⟨⟨x, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker]
      funext e
      rw [hΘe, hx, Pi.mulSingle_eq_of_ne fun h => hi ⟨e, h⟩]
      rfl
    · change ψ x i = s
      rw [hx, Pi.mulSingle_eq_same]
  -- the restricted sets
  let pp : Fin 3 → H := fun e => p (src e) * (p (tgt e))⁻¹
  let b : Fin 3 → S := fun e => ψ ⟨pp e * (o (pp e))⁻¹, ho _⟩ (k e)
  obtain ⟨W, hWf, m, hm, hmb⟩ := fill_coordinates Θ hΘ hW
    (fun e => {s | α (p (src e)) (k e) s * b e ∈ {s | χ s = c e}})
    fun e => ((hχ (c e)).twist (α (p (src e)) (k e)) (b e)).rot e
  refine ⟨W, hWf, fun w => ![p 0 * m w 2, p 1 * m w 1, p 2], fun w i => ?_, fun e => ?_⟩
  · have h1 : ∀ x : L, q x = 1 := fun x => (QuotientGroup.eq_one_iff _).2 x.2
    rcases three_cases i with rfl | rfl | rfl
    · change q (p 0 * m w 2) = q (p 0)
      rw [map_mul, h1, mul_one]
    · change q (p 1 * m w 1) = q (p 1)
      rw [map_mul, h1, mul_one]
    · rfl
  have hform : ∀ w, (![p 0 * m w 2, p 1 * m w 1, p 2] : Fin 3 → H) (src e) *
      ((![p 0 * m w 2, p 1 * m w 1, p 2] : Fin 3 → H) (tgt e))⁻¹ =
      p (src e) * m w e * (p (tgt e))⁻¹ := by
    intro w
    rcases three_cases e with rfl | rfl | rfl
    · change p 0 * m w 2 * (p 1 * m w 1)⁻¹ = p 0 * m w 0 * (p 1)⁻¹
      rw [← hm, Subgroup.coe_mul]
      group
    · rfl
    · rfl
  simp only [hform]
  have hval : ∀ x : L, q (p (src e) * x * (p (tgt e))⁻¹) = q (pp e) := by
    intro x
    rw [map_mul, map_mul, show q (x : H) = 1 from (QuotientGroup.eq_one_iff _).2 x.2, mul_one,
      ← map_mul]
  have hchi : ∀ x : L, ψ ⟨p (src e) * x * (p (tgt e))⁻¹ * (o (p (src e) * x * (p (tgt e))⁻¹))⁻¹, ho _⟩
      (k e) = α (p (src e)) (k e) (Θ x e) * b e := by
    intro x
    rw [hΘe, ← hσ]
    change _ = (ψ (MulAut.conjNormal (p (src e)) x) * ψ ⟨pp e * (o (pp e))⁻¹, ho _⟩) (k e)
    rw [← map_mul]
    refine congrArg (fun y : L => ψ y (k e)) (Subtype.ext ?_)
    rw [Subgroup.coe_mul, MulAut.conjNormal_apply]
    change p (src e) * x * (p (tgt e))⁻¹ * ((q _).out)⁻¹ =
      p (src e) * x * (p (src e))⁻¹ * (p (src e) * (p (tgt e))⁻¹ * ((q (pp e)).out)⁻¹)
    rw [hval]
    group
  refine Set.BijOn.comp (g := fun x : L => p (src e) * (x : H) * (p (tgt e))⁻¹) ?_ (hmb e)
  refine ⟨fun x hx => ⟨by rw [← map_inv, ← map_mul]; exact hval x, ?_⟩, fun x _ y _ h => ?_,
    fun z hz => ?_⟩
  · rw [hchi]
    exact hx
  · exact Subtype.ext (mul_left_cancel (mul_right_cancel h))
  · obtain ⟨h1, h2⟩ := hz
    have h4 : (p (src e))⁻¹ * z * p (tgt e) ∈ L := by
      rw [← QuotientGroup.eq_one_iff]
      change q ((p (src e))⁻¹ * z * p (tgt e)) = 1
      rw [map_mul, map_mul, map_inv, h1]
      group
    have h5 : p (src e) * ((p (src e))⁻¹ * z * p (tgt e)) * (p (tgt e))⁻¹ = z := by group
    refine ⟨⟨_, h4⟩, ?_, h5⟩
    have h6 := hchi ⟨_, h4⟩
    simp only [h5] at h6
    change χ (α (p (src e)) (k e) (Θ ⟨_, h4⟩ e) * b e) = c e
    rw [← h6]
    exact h2

end HPT

end
