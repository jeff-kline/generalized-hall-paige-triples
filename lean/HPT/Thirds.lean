-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Hyperplane
public import HPT.Transversal

/-! # Restriction to thirds (the counting behind Lemmas 10 and 12)

In a design of multiplicity `3 t` over a quotient `Q` of `H`, the three occurrences in a group receive the
three parts of the elements over their quotient, for a partition chosen for that group. If the partitions
on the three sides of every triangle can be chosen compatibly, the design lifts to `H` at multiplicity
`t`. -/

@[expose] public section

universe u w

namespace HPT

/-- **Lifting by thirds.** The partitions of the fibers of `π` into three parts are given by
`χ d : H → ZMod 3`, for `d` in a set `D` of at least seven elements. On the side `e` of a triangle with
labels `p`, the partition `d` has the coordinate `tr d p e`. If a triangle can be lifted whenever its three
coordinates are distinct, a design at multiplicity `3 t` over `Q` gives one at `t` over `H`. -/
theorem lift_by_thirds {v t : ℕ} {H Q : Type u} {D : Type w} [Group H] [Group Q] [Finite Q] [Finite D]
    (hD : 7 ≤ Nat.card D) (π : H →* Q) (hπ : Function.Surjective π) (χ : D → H → ZMod 3)
    (tr : D → (Fin 3 → H) → Fin 3 → D) (trinj : ∀ p e, Function.Injective fun d => tr d p e)
    (hgood : ∀ (p : Fin 3 → H) (d : Fin 3 → D), (∀ e e', e ≠ e' → tr (d e) p e ≠ tr (d e') p e') →
      ∀ k : Fin 3 → ZMod 3, ∃ (W : Type u) (_ : Finite W) (x : W → Fin 3 → H),
        (∀ w i, π (x w i) = π (p i)) ∧
        ∀ e, Set.BijOn (fun w => x w (src e) * (x w (tgt e))⁻¹) Set.univ
          {z | π z = π (p (src e)) * (π (p (tgt e)))⁻¹ ∧ χ (d e) z = k e})
    (h : HasDesign (Fin v) Q {3} (3 * t)) : HasDesign (Fin v) H {3} t := by
  classical
  obtain ⟨κ, hκ, S, g, hS, hd⟩ := h
  have hS3 : ∀ r, (S r).card = 3 := hS
  obtain ⟨num, hnum⟩ := exists_numbering (S := S) (g := g) (t := t) fun i j hij x => hd i j hij x
  let pt : κ → Fin 3 → Fin v := fun r => (S r).orderEmbOfFin (hS3 r)
  have ptm : ∀ r, StrictMono (pt r) := fun r => ((S r).orderEmbOfFin (hS3 r)).strictMono
  have ptS : ∀ r k, pt r k ∈ S r := fun r k => Finset.orderEmbOfFin_mem _ _ _
  have ptr : ∀ r i, i ∈ S r → ∃ k, pt r k = i := fun r i hi => by
    have := Finset.range_orderEmbOfFin (S r) (hS3 r)
    have h2 : i ∈ Set.range ((S r).orderEmbOfFin (hS3 r)) := by
      rw [this]
      exact hi
    exact h2
  have ptne : ∀ r e, pt r (src e) ≠ pt r (tgt e) := fun r e => (ptm r (src_lt_tgt e)).ne
  let p : κ → Fin 3 → H := fun r k => Function.surjInv hπ (g r (pt r k))
  have hp : ∀ r k, π (p r k) = g r (pt r k) := fun r k => Function.surjInv_eq hπ _
  let γ : κ → Fin 3 → Fin v × Fin v × Q × ℕ := fun r e =>
    (pt r (src e), pt r (tgt e), g r (pt r (src e)) * (g r (pt r (tgt e)))⁻¹,
      (num r (pt r (src e)) (pt r (tgt e))).1)
  let cc : κ → Fin 3 → ZMod 3 := fun r e => (num r (pt r (src e)) (pt r (tgt e))).2
  have hinj : ∀ r e r' e', γ r e = γ r' e' → cc r e = cc r' e' → r = r' ∧ e = e' := by
    intro r e r' e' h1 h2
    simp only [γ, Prod.mk.injEq] at h1
    obtain ⟨a1, a2, a3, a4⟩ := h1
    have hrr : r = r' := by
      refine (hnum _ _ (ptne r e)).2.1 r r' (ptS _ _) (ptS _ _) (a1 ▸ ptS _ _) (a2 ▸ ptS _ _) ?_ ?_
      · rw [a3, a1, a2]
      · refine Prod.ext ?_ ?_
        · rw [a4, a1, a2]
        · change cc r e = _
          rw [h2, a1, a2]
    subst hrr
    exact ⟨rfl, slot_eq e e' ((ptm r).injective a1) ((ptm r).injective a2)⟩
  -- choose the partitions
  let R : Fin v × Fin v × Q × ℕ → D → Fin v × Fin v × Q × ℕ → D → Prop := fun a d b d' =>
    ∃ r e e', e ≠ e' ∧ γ r e = a ∧ γ r e' = b ∧ tr d (p r) e = tr d' (p r) e'
  have hDi : Inhabited D := ⟨(Nat.card_pos_iff.1 (by omega)).1.some⟩
  have hR : ∀ a (F : Fin v × Fin v × Q × ℕ → D), ∃ d, ¬ False ∧ ∀ b, ¬ R a d b (F b) := by
    intro a F
    by_contra hcon
    push Not at hcon
    let Ψ : ZMod 3 × Bool → D := fun o =>
      if h : ∃ x : (κ × Fin 3) × D, γ x.1.1 x.1.2 = a ∧ cc x.1.1 x.1.2 = o.1 ∧
        tr x.2 (p x.1.1) x.1.2 = tr (F (γ x.1.1 (x.1.2 + if o.2 then 1 else 2))) (p x.1.1)
          (x.1.2 + if o.2 then 1 else 2) then h.choose.2 else default
    have hΨ : Function.Surjective Ψ := by
      intro d
      obtain ⟨b, r, e, e', hee, h1, rfl, h3⟩ := hcon d trivial
      have hb : ∀ e e' : Fin 3, e ≠ e' → ∃ b : Bool, e' = e + if b then 1 else 2 := by decide
      obtain ⟨b, hb⟩ := hb e e' hee
      have hx : ∃ x : (κ × Fin 3) × D, γ x.1.1 x.1.2 = a ∧ cc x.1.1 x.1.2 = cc r e ∧
          tr x.2 (p x.1.1) x.1.2 = tr (F (γ x.1.1 (x.1.2 + if b then 1 else 2))) (p x.1.1)
            (x.1.2 + if b then 1 else 2) := ⟨((r, e), d), h1, rfl, by rw [← hb]; exact h3⟩
      refine ⟨(cc r e, b), (dite_eq_left hx).trans ?_⟩
      obtain ⟨s1, s2, s3⟩ := hx.choose_spec
      obtain ⟨hr, he⟩ := hinj _ _ r e (s1.trans h1.symm) s2
      rw [hr, he, ← hb, ← h3] at s3
      exact trinj _ _ s3
    have h1 := Nat.card_le_card_of_surjective Ψ hΨ
    have hB : Nat.card Bool = 2 := by simp
    rw [Nat.card_prod, Nat.card_zmod, hB] at h1
    omega
  have := Fintype.ofFinite (κ × Fin 3)
  obtain ⟨F, -, hFR⟩ := greedy R (fun _ => False) (by
    rintro a d b d' ⟨r, e, e', h0, h1, h2, h3⟩
    exact ⟨r, e', e, h0.symm, h2, h1, h3.symm⟩) hR (Finset.univ.image fun x : κ × Fin 3 => γ x.1 x.2)
  have hmem : ∀ r e, γ r e ∈ Finset.univ.image fun x : κ × Fin 3 => γ x.1 x.2 := fun r e =>
    Finset.mem_image.2 ⟨(r, e), Finset.mem_univ _, rfl⟩
  have hdis : ∀ r e e', e ≠ e' → tr (F (γ r e)) (p r) e ≠ tr (F (γ r e')) (p r) e' := by
    intro r e e' hee h
    have hγ : γ r e ≠ γ r e' := by
      intro h
      simp only [γ, Prod.mk.injEq] at h
      exact hee (slot_eq e e' ((ptm r).injective h.1) ((ptm r).injective h.2.1))
    exact hFR _ (hmem r e) _ (hmem r e') hγ ⟨r, e, e', hee, rfl, rfl, h⟩
  choose W hW x hx1 hx2 using fun r => hgood (p r) (fun e => F (γ r e)) (hdis r) (cc r)
  let K : Type u := Σ r, W r
  let idx : κ → Fin v → Fin 3 := fun r => Function.invFun (pt r)
  have hidx : ∀ r k, idx r (pt r k) = k := fun r => Function.leftInverse_invFun (ptm r).injective
  let lab : K → Fin v → H := fun r i => x r.1 r.2 (idx r.1 i)
  have hlab : ∀ (r : K) e, lab r (pt r.1 (src e)) * (lab r (pt r.1 (tgt e)))⁻¹ =
      x r.1 r.2 (src e) * (x r.1 r.2 (tgt e))⁻¹ := by
    intro r e
    simp only [lab, hidx]
  have hset : ∀ (r : K) e, π (lab r (pt r.1 (src e)) * (lab r (pt r.1 (tgt e)))⁻¹) =
        g r.1 (pt r.1 (src e)) * (g r.1 (pt r.1 (tgt e)))⁻¹ ∧
      χ (F (γ r.1 e)) (lab r (pt r.1 (src e)) * (lab r (pt r.1 (tgt e)))⁻¹) = cc r.1 e := by
    intro r e
    rw [hlab]
    have h1 := (hx2 r.1 e).mapsTo (Set.mem_univ r.2)
    exact ⟨by rw [h1.1, hp, hp], h1.2⟩
  refine ⟨K, inferInstance, fun r => S r.1, lab, fun r => hS r.1,
    isDesign_of_lt fun i i' hii z => ?_⟩
  have hne := hii.ne
  have hslot : ∀ r, i ∈ S r → i' ∈ S r → ∃ e, pt r (src e) = i ∧ pt r (tgt e) = i' := by
    intro r h1 h2
    obtain ⟨a, rfl⟩ := ptr r i h1
    obtain ⟨b, rfl⟩ := ptr r i' h2
    obtain ⟨e, rfl, rfl⟩ := exists_slot a b ((ptm r).lt_iff_lt.1 hii)
    exact ⟨e, rfl, rfl⟩
  have hγ : ∀ (r : K) e, pt r.1 (src e) = i → pt r.1 (tgt e) = i' → lab r i * (lab r i')⁻¹ = z →
      γ r.1 e = (i, i', π z, (num r.1 i i').1) ∧
        cc r.1 e = χ (F (i, i', π z, (num r.1 i i').1)) z := by
    intro r e h1 h2 h3
    obtain ⟨a1, a2⟩ := hset r e
    rw [h1, h2, h3] at a1 a2
    have a3 : γ r.1 e = (i, i', π z, (num r.1 i i').1) := by
      simp only [γ]
      rw [h1, h2, a1]
    exact ⟨a3, by rw [← a2, a3]⟩
  rw [← Nat.card_fin t]
  refine Nat.card_congr (Equiv.ofBijective (fun r : {r : K // i ∈ S r.1 ∧ i' ∈ S r.1 ∧
    lab r i * (lab r i')⁻¹ = z} => (⟨(num r.1.1 i i').1, (hnum i i' hne).1 _ r.2.1 r.2.2.1⟩ : Fin t))
    ⟨?_, ?_⟩)
  · rintro ⟨r, r1, r2, r3⟩ ⟨r', r1', r2', r3'⟩ hrr
    have hs : (num r.1 i i').1 = (num r'.1 i i').1 := congrArg Fin.val hrr
    obtain ⟨e, e1, e2⟩ := hslot _ r1 r2
    obtain ⟨e', e1', e2'⟩ := hslot _ r1' r2'
    obtain ⟨g1, g2⟩ := hγ r e e1 e2 r3
    obtain ⟨g1', g2'⟩ := hγ r' e' e1' e2' r3'
    rw [hs] at g1 g2
    obtain ⟨hr, he⟩ := hinj _ _ _ _ (g1.trans g1'.symm) (g2.trans g2'.symm)
    obtain ⟨r, w⟩ := r
    obtain ⟨r', w'⟩ := r'
    change r = r' at hr
    subst hr
    subst he
    have h1 := hlab ⟨r, w⟩ e
    have h2 := hlab ⟨r, w'⟩ e
    rw [show pt r (src e) = i from e1, show pt r (tgt e) = i' from e2] at h1 h2
    have h3 := (hx2 r e).injOn (Set.mem_univ w) (Set.mem_univ w')
      ((h1.symm.trans (r3.trans r3'.symm)).trans h2)
    subst h3
    rfl
  · rintro ⟨s, hs⟩
    obtain ⟨r, r1, r2, r3, r4⟩ := (hnum i i' hne).2.2 (π z) s (χ (F (i, i', π z, s)) z) hs
    obtain ⟨e, e1, e2⟩ := hslot r r1 r2
    have hγr : γ r e = (i, i', π z, s) := by
      simp only [γ]
      rw [e1, e2, r3, r4]
    have hcr : cc r e = χ (F (i, i', π z, s)) z := by
      simp only [cc]
      rw [e1, e2, r4]
    obtain ⟨w, -, hw⟩ := (hx2 r e).surjOn (show z ∈ _ from
      ⟨by rw [hp, hp, e1, e2, r3], by rw [hγr, hcr]⟩)
    refine ⟨⟨⟨r, w⟩, r1, r2, ?_⟩, ?_⟩
    · have h1 := hlab ⟨r, w⟩ e
      rw [show pt r (src e) = i from e1, show pt r (tgt e) = i' from e2] at h1
      exact h1.trans hw
    · apply Fin.ext
      change (num r i i').1 = s
      rw [r4]

/-- Two partitions of a finite set into parts of the same size `k` have `k` disjoint common transversals
that cover the set. -/
theorem exists_transversals {A B : Type u} (k : ℕ) : ∀ {α : Type u} [Finite α] (p : α → A) (q : α → B),
    (∀ x, Nat.card {x' // p x' = p x} = k) → (∀ x, Nat.card {x' // q x' = q x} = k) →
    ∃ c : α → ℕ, (∀ x, c x < k) ∧ ∀ j < k, ∀ x,
      (∃! y, c y = j ∧ p y = p x) ∧ ∃! y, c y = j ∧ q y = q x := by
  classical
  induction k with
  | zero =>
    intro α _ p q hp _
    have h1 : ∀ _ : α, False := fun x => by
      rcases Nat.card_eq_zero.1 (hp x) with h | h
      · exact h.false ⟨x, rfl⟩
      · exact h.not_finite inferInstance
    exact ⟨fun _ => 0, fun x => (h1 x).elim, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro α _ p q hp hq
    obtain ⟨T, hT1, hT2, hT3, hT4, -⟩ := exists_common_transversal p q (k + 1) k.succ_pos hp hq
    have count : ∀ {C : Type _} (f : α → C), (∀ x, Nat.card {x' // f x' = f x} = k + 1) →
        (∀ x, ∃ t ∈ T, f t = f x) → Set.InjOn f T →
        ∀ x, Nat.card {x' : {x // x ∉ T} // f x' = f x} = k := by
      intro C f hf h1 h2 x
      obtain ⟨t, ht, htx⟩ := h1 x
      have h3 : ({x' | f x' = f x} \ {t}).ncard = k := by
        rw [Set.ncard_sdiff_singleton_of_mem htx]
        have h4 : ({x' | f x' = f x} : Set α).ncard = k + 1 := hf x
        rw [h4, Nat.add_sub_cancel]
      rw [← h3, ← Nat.card_coe_set_eq]
      refine Nat.card_congr
        { toFun := fun y => ⟨y.1.1, y.2, fun h => y.1.2 (h ▸ ht)⟩
          invFun := fun y => ⟨⟨y.1, fun h => y.2.2 (h2 h ht (y.2.1.trans htx.symm))⟩, y.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have cp := count p hp hT1 hT2
    have cq := count q hq hT3 hT4
    obtain ⟨c, hc, hcj⟩ := ih (fun x : {x // x ∉ T} => p x) (fun x => q x) (fun x => cp x)
      fun x => cq x
    let c' : α → ℕ := fun x => if h : x ∈ T then k else c ⟨x, h⟩
    have c1 : ∀ x ∈ T, c' x = k := fun x h => dite_eq_left h
    have c2 : ∀ x, ∀ h : x ∉ T, c' x = c ⟨x, h⟩ := fun x h => dite_eq_right h
    have fin : ∀ {C : Type _} (f : α → C), (∀ x, ∃ t ∈ T, f t = f x) → Set.InjOn f T →
        (∀ x, Nat.card {x' : {x // x ∉ T} // f x' = f x} = k) →
        (∀ j < k, ∀ x : {x // x ∉ T}, ∃! y : {x // x ∉ T}, c y = j ∧ f y = f x) →
        ∀ j < k + 1, ∀ x, ∃! y, c' y = j ∧ f y = f x := by
      intro C f h1 h2 h3 h4 j hj x
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨t, ht, htx⟩ := h1 x
        refine ⟨t, ⟨c1 t ht, htx⟩, fun y hy => h2 ?_ ht (hy.2.trans htx.symm)⟩
        by_contra hyT
        have := hc ⟨y, hyT⟩
        rw [← c2 y hyT, hy.1] at this
        exact lt_irrefl _ this
      · have hj' : j < k := by omega
        obtain ⟨x', hx'⟩ : Nonempty {x' : {x // x ∉ T} // f x' = f x} :=
          (Nat.card_pos_iff.1 (by rw [h3]; omega)).1
        obtain ⟨y, hy, hu⟩ := h4 j hj' x'
        refine ⟨y, ⟨(c2 y y.2).trans hy.1, hy.2.trans hx'⟩, fun z hz => ?_⟩
        have hzT : z ∉ T := fun h => hjk (hz.1.symm.trans (c1 z h))
        exact congrArg Subtype.val (hu ⟨z, hzT⟩ ⟨(c2 z hzT).symm.trans hz.1, hz.2.trans hx'.symm⟩)
    refine ⟨c', fun x => ?_, fun j hj x => ⟨fin p hT1 hT2 cp (fun j hj x => (hcj j hj x).1) j hj x,
      fin q hT3 hT4 cq (fun j hj x => (hcj j hj x).2) j hj x⟩⟩
    by_cases h : x ∈ T
    · rw [c1 x h]
      exact k.lt_succ_self
    · rw [c2 x h]
      exact (hc _).trans k.lt_succ_self

end HPT

end
