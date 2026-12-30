-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.ThreeLists

/-! # The hyperplane lemma (Lemma 10, Section 2.4) -/

@[expose] public section

universe u

namespace HPT

/-- The slots of a triple `0 < 1 < 2` in the order `01`, `12`, `02`. -/
def src : Fin 3 → Fin 3 := ![0, 1, 0]

def tgt : Fin 3 → Fin 3 := ![1, 2, 2]

theorem src_lt_tgt : ∀ e, src e < tgt e := by decide

theorem slot_eq : ∀ e e', src e = src e' → tgt e = tgt e' → e = e' := by decide

theorem exists_slot : ∀ a b : Fin 3, a < b → ∃ e, src e = a ∧ tgt e = b := by decide

/-- It is enough to count the quotients on increasing pairs. -/
theorem isDesign_of_lt {v t : ℕ} {G κ : Type*} [Group G] {S : κ → Finset (Fin v)}
    {g : κ → Fin v → G}
    (h : ∀ i j, i < j → ∀ x, Nat.card {r // i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = x} = t) :
    IsDesign S g t := by
  intro i j hij x
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h i j hlt x
  · rw [← h j i hlt x⁻¹]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
    rw [← inv_inj (a := g r i * (g r j)⁻¹), mul_inv_rev, inv_inv]
    tauto

/-- The hyperplane lemma for an extension `V → H → Q` with `V` a vector space over the field of
three elements. -/
theorem hyperplane_core {v t : ℕ} {H Q V : Type u} [Group H] [Group Q] [Finite Q] [AddCommGroup V]
    [Module (ZMod 3) V] [Finite V] (hV : 27 ≤ Nat.card V) (π : H →* Q)
    (hπ : Function.Surjective π) (j : V → H) (hj : Function.Injective j)
    (hja : ∀ a b, j (a + b) = j a * j b) (hker : ∀ h, π h = 1 ↔ ∃ a, j a = h)
    (h : HasDesign (Fin v) Q {3} (3 * t)) : HasDesign (Fin v) H {3} t := by
  classical
  obtain ⟨κ, hκ, S, g, hS, hd⟩ := h
  have hS3 : ∀ r, (S r).card = 3 := hS
  have hj0 : j 0 = 1 := by
    have := hja 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  have hjn : ∀ a, j (-a) = (j a)⁻¹ := fun a => by
    rw [eq_inv_iff_mul_eq_one, ← hja, neg_add_cancel, hj0]
  have hπj : ∀ a, π (j a) = 1 := fun a => (hker _).2 ⟨a, rfl⟩
  -- the action on `V`
  have hex : ∀ (h : H) (a : V), ∃ b, j b = h * j a * h⁻¹ := fun h a =>
    (hker _).1 (by rw [map_mul, map_mul, hπj, mul_one, ← map_mul, mul_inv_cancel, map_one])
  choose c hc using hex
  have cadd : ∀ h a b, c h (a + b) = c h a + c h b := fun h a b => hj (by
    rw [hja, hc, hc, hc, hja]
    group)
  have cinv : ∀ h a, c h (c h⁻¹ a) = a := fun h a => hj (by
    rw [hc, hc]
    group)
  let L : H → V →ₗ[ZMod 3] V := fun h => (AddMonoidHom.mk' (c h) (cadd h)).toZModLinearMap 3
  have hL : ∀ h a, L h a = c h a := fun h a => rfl
  -- coordinates in the fibers of `π`
  have hout : ∀ h : H, ∃ a, j a = h * (Function.surjInv hπ (π h))⁻¹ := fun h =>
    (hker _).1 (by rw [map_mul, map_inv, Function.surjInv_eq hπ, mul_inv_cancel])
  choose β hβ using hout
  have hβa : ∀ a h, β (j a * h) = a + β h := fun a h => hj (by
    rw [hβ, hja, hβ, map_mul, hπj, one_mul, mul_assoc])
  -- the rows downstairs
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
  -- choose the forms
  let D := V →ₗ[ZMod 3] ZMod 3
  have hDcard : Nat.card D = Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := D),
      Module.natCard_eq_pow_finrank (K := ZMod 3) (V := V)]
    congr 1
    exact Subspace.dual_finrank_eq
  have hDfin : Finite D := Nat.finite_of_card_ne_zero (by omega)
  let tr : D → κ → Fin 3 → D := fun d r e => d ∘ₗ L (p r (src e))
  have trinj : ∀ d d' r e, tr d r e = tr d' r e → d = d' := by
    intro d d' r e h
    refine LinearMap.ext fun a => ?_
    have := LinearMap.congr_fun h (c (p r (src e))⁻¹ a)
    change d (c _ _) = d' (c _ _) at this
    rwa [cinv] at this
  have trsurj : ∀ (d : D) r e, tr (d ∘ₗ L (p r (src e))⁻¹) r e = d := by
    intro d r e
    refine LinearMap.ext fun a => ?_
    change d (c _ (c _ a)) = d a
    have := cinv (p r (src e))⁻¹ a
    rw [inv_inv] at this
    rw [this]
  let R : Fin v × Fin v × Q × ℕ → D → Fin v × Fin v × Q × ℕ → D → Prop := fun a d b d' =>
    ∃ r e e', γ r e = a ∧ γ r e' = b ∧ (tr d r e = tr d' r e' ∨ tr d r e = -tr d' r e')
  have hR : ∀ a (F : Fin v × Fin v × Q × ℕ → D), ∃ d, ¬ d = 0 ∧ ∀ b, ¬ R a d b (F b) := by
    intro a F
    by_contra hcon
    push Not at hcon
    let Ψ : Option (ZMod 3 × Fin 3 × Bool) → D := fun o => match o with
      | none => 0
      | some (z, e', b) =>
        if h : ∃ x : κ × Fin 3, γ x.1 x.2 = a ∧ cc x.1 x.2 = z then
          (if b then tr (F (γ h.choose.1 e')) h.choose.1 e'
            else -tr (F (γ h.choose.1 e')) h.choose.1 e') ∘ₗ L (p h.choose.1 (src h.choose.2))⁻¹
        else 0
    have hΨ : Function.Surjective Ψ := by
      intro d
      by_cases hd0 : d = 0
      · exact ⟨none, hd0.symm⟩
      obtain ⟨b, r, e, e', h1, rfl, h3⟩ := hcon d hd0
      have hx : ∃ x : κ × Fin 3, γ x.1 x.2 = a ∧ cc x.1 x.2 = cc r e := ⟨(r, e), h1, rfl⟩
      have hs := hx.choose_spec
      obtain ⟨hr, he⟩ := hinj _ _ r e (hs.1.trans h1.symm) hs.2
      have hval : ∀ b : Bool, Ψ (some (cc r e, e', b)) =
          (if b then tr (F (γ r e')) r e' else -tr (F (γ r e')) r e') ∘ₗ L (p r (src e))⁻¹ := by
        intro b
        change (if h : ∃ x : κ × Fin 3, γ x.1 x.2 = a ∧ cc x.1 x.2 = cc r e then _ else _) = _
        rw [dite_eq_left hx, hr, he]
      rcases h3 with h3 | h3
      · refine ⟨some (cc r e, e', true), trinj _ _ r e ?_⟩
        rw [hval, h3, trsurj]
        rfl
      · refine ⟨some (cc r e, e', false), trinj _ _ r e ?_⟩
        rw [hval, h3, trsurj]
        rfl
    have h1 := Nat.card_le_card_of_surjective Ψ hΨ
    have hB : Nat.card Bool = 2 := by simp
    rw [hDcard, Finite.card_option, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_fin,
      hB] at h1
    omega
  have hfin : Finite (κ × Fin 3) := inferInstance
  have := Fintype.ofFinite (κ × Fin 3)
  obtain ⟨F, hF0, hFR⟩ := greedy R (fun d => d = 0) (by
    rintro a d b d' ⟨r, e, e', h1, h2, h3⟩
    refine ⟨r, e', e, h2, h1, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3.symm
    · exact Or.inr (by rw [h3, neg_neg])) hR (Finset.univ.image fun x : κ × Fin 3 => γ x.1 x.2)
  have hmem : ∀ r e, γ r e ∈ Finset.univ.image fun x : κ × Fin 3 => γ x.1 x.2 := fun r e =>
    Finset.mem_image.2 ⟨(r, e), Finset.mem_univ _, rfl⟩
  let f : κ → Fin 3 → D := fun r e => tr (F (γ r e)) r e
  have hf0 : ∀ r e, f r e ≠ 0 := by
    intro r e h0
    refine hF0 _ (hmem r e) (trinj _ _ r e ?_)
    rw [show tr 0 r e = 0 from LinearMap.zero_comp _]
    exact h0
  have hind : ∀ r e e', e ≠ e' → Indep (f r e) (f r e') := by
    intro r e e' hee
    have hγ : γ r e ≠ γ r e' := by
      intro h
      simp only [γ, Prod.mk.injEq] at h
      exact hee (slot_eq e e' ((ptm r).injective h.1) ((ptm r).injective h.2.1))
    have hn := hFR _ (hmem r e) _ (hmem r e') hγ
    exact ⟨hf0 r e, hf0 r e', fun h => hn ⟨r, e, e', rfl, rfl, Or.inl h⟩,
      fun h => hn ⟨r, e, e', rfl, rfl, Or.inr h⟩⟩
  let k : κ → Fin 3 → ZMod 3 := fun r e =>
    cc r e - F (γ r e) (β (p r (src e) * (p r (tgt e))⁻¹))
  have hlists := fun r => three_lists (hind r 0 1 (by decide)) (hind r 0 2 (by decide))
    (hind r 1 2 (by decide)) (k r 0) (k r 1) (k r 2)
  choose y hy1 hy2 hy3 using hlists
  let K : Type u := Σ r, {a // f r 0 a = k r 0}
  let x : K → Fin 3 → V := fun r => ![r.2.1 + y r.1 r.2, y r.1 r.2, 0]
  let dif : K → Fin 3 → V := fun r e => x r (src e) - x r (tgt e)
  have d0 : ∀ r, dif r 0 = r.2.1 := fun r => by
    change r.2.1 + y r.1 r.2 - y r.1 r.2 = _
    rw [add_sub_cancel_right]
  have d1 : ∀ r, dif r 1 = y r.1 r.2 := fun r => sub_zero _
  have d2 : ∀ r, dif r 2 = r.2.1 + y r.1 r.2 := fun r => sub_zero _
  have three : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2 := by decide
  have hdif : ∀ (r : K) e, f r.1 e (dif r e) = k r.1 e := by
    intro r e
    rcases three e with rfl | rfl | rfl
    · rw [d0]
      exact r.2.2
    · rw [d1]
      exact (hy1 r.1 r.2).1
    · rw [d2]
      exact (hy1 r.1 r.2).2
  have huniq : ∀ r e a, f r e a = k r e → ∃! w : {a // f r 0 a = k r 0}, dif ⟨r, w⟩ e = a := by
    intro r e a ha
    rcases three e with rfl | rfl | rfl
    · refine ⟨⟨a, ha⟩, d0 _, fun w hw => Subtype.ext ?_⟩
      exact (d0 ⟨r, w⟩).symm.trans hw
    · obtain ⟨w, hw, hu⟩ := hy2 r a ha
      exact ⟨w, (d1 _).trans hw, fun w' h => hu w' ((d1 ⟨r, w'⟩).symm.trans h)⟩
    · obtain ⟨w, hw, hu⟩ := hy3 r a ha
      exact ⟨w, (d2 _).trans hw, fun w' h => hu w' ((d2 ⟨r, w'⟩).symm.trans h)⟩
  let idx : κ → Fin v → Fin 3 := fun r => Function.invFun (pt r)
  have hidx : ∀ r k, idx r (pt r k) = k := fun r =>
    Function.leftInverse_invFun (ptm r).injective
  let lab : K → Fin v → H := fun r i => p r.1 (idx r.1 i) * j (x r (idx r.1 i))
  have hlab : ∀ (r : K) e, lab r (pt r.1 (src e)) * (lab r (pt r.1 (tgt e)))⁻¹ =
      j (c (p r.1 (src e)) (dif r e)) * (p r.1 (src e) * (p r.1 (tgt e))⁻¹) := by
    intro r e
    simp only [lab, dif]
    rw [hidx, hidx, hc, sub_eq_add_neg, hja, hjn]
    group
  have hπlab : ∀ (r : K) e, π (lab r (pt r.1 (src e)) * (lab r (pt r.1 (tgt e)))⁻¹) =
      g r.1 (pt r.1 (src e)) * (g r.1 (pt r.1 (tgt e)))⁻¹ := by
    intro r e
    rw [hlab, map_mul, hπj, one_mul, map_mul, map_inv, hp, hp]
  have hFlab : ∀ (r : K) e, F (γ r.1 e) (β (lab r (pt r.1 (src e)) *
      (lab r (pt r.1 (tgt e)))⁻¹)) = cc r.1 e := by
    intro r e
    have h1 : F (γ r.1 e) (c (p r.1 (src e)) (dif r e)) = k r.1 e := hdif r e
    rw [hlab, hβa, map_add, h1]
    simp only [k]
    ring
  have hKfin : Finite K := inferInstance
  refine ⟨K, hKfin, fun r => S r.1, lab, fun r => hS r.1, isDesign_of_lt fun i i' hii z => ?_⟩
  have hne := hii.ne
  have hslot : ∀ r, i ∈ S r → i' ∈ S r → ∃ e, pt r (src e) = i ∧ pt r (tgt e) = i' := by
    intro r h1 h2
    obtain ⟨a, rfl⟩ := ptr r i h1
    obtain ⟨b, rfl⟩ := ptr r i' h2
    obtain ⟨e, rfl, rfl⟩ := exists_slot a b ((ptm r).lt_iff_lt.1 hii)
    exact ⟨e, rfl, rfl⟩
  have hγ : ∀ (r : K) e, pt r.1 (src e) = i → pt r.1 (tgt e) = i' → lab r i * (lab r i')⁻¹ = z →
      γ r.1 e = (i, i', π z, (num r.1 i i').1) ∧
        cc r.1 e = F (i, i', π z, (num r.1 i i').1) (β z) := by
    intro r e h1 h2 h3
    have a1 := hπlab r e
    have a2 := hFlab r e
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
    have h3 := mul_right_cancel ((h1.symm.trans (r3.trans r3'.symm)).trans h2)
    have h4 := congrArg (c (p r (src e))⁻¹) (hj h3)
    have h5 : ∀ a, c (p r (src e))⁻¹ (c (p r (src e)) a) = a := fun a => by
      have := cinv (p r (src e))⁻¹ a
      rwa [inv_inv] at this
    rw [h5, h5] at h4
    have h6 := (huniq r e _ (hdif ⟨r, w⟩ e)).unique rfl h4.symm
    subst h6
    rfl
  · rintro ⟨s, hs⟩
    obtain ⟨r, r1, r2, r3, r4⟩ := (hnum i i' hne).2.2 (π z) s (F (i, i', π z, s) (β z)) hs
    obtain ⟨e, e1, e2⟩ := hslot r r1 r2
    have hγr : γ r e = (i, i', π z, s) := by
      simp only [γ]
      rw [e1, e2, r3, r4]
    have hcr : cc r e = F (i, i', π z, s) (β z) := by
      simp only [cc]
      rw [e1, e2, r4]
    obtain ⟨a, ha⟩ := (hker (z * (p r (src e) * (p r (tgt e))⁻¹)⁻¹)).1 (by
      rw [map_mul, map_inv, map_mul, map_inv, hp, hp, e1, e2, r3, mul_inv_cancel])
    have hz : z = j a * (p r (src e) * (p r (tgt e))⁻¹) := by
      rw [ha, inv_mul_cancel_right]
    have hb : f r e (c (p r (src e))⁻¹ a) = k r e := by
      change F (γ r e) (c (p r (src e)) (c (p r (src e))⁻¹ a)) = k r e
      simp only [k]
      rw [cinv, hcr, hγr, hz, hβa, map_add, add_sub_cancel_right]
    obtain ⟨w, hw, -⟩ := huniq r e _ hb
    refine ⟨⟨⟨r, w⟩, r1, r2, ?_⟩, ?_⟩
    · have h1 := hlab ⟨r, w⟩ e
      rw [show pt r (src e) = i from e1, show pt r (tgt e) = i' from e2] at h1
      rw [h1, hw, cinv, ← hz]
    · apply Fin.ext
      change (num r i i').1 = s
      rw [r4]

/-- **Hyperplanes.** Let `A` be a normal elementary abelian subgroup of order `3 ^ d` in a finite
group `H`, with `d ≥ 3`. A design at multiplicity `3 t` over `H ⧸ A` gives one at multiplicity `t`
over `H` on the same points. -/
theorem hyperplane {v t d : ℕ} {H : Type u} [Group H] [Finite H] (A : Subgroup H) [A.Normal]
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hexp : ∀ a ∈ A, a ^ 3 = 1)
    (hcard : Nat.card A = 3 ^ d) (hd : 3 ≤ d) (h : HasDesign (Fin v) (H ⧸ A) {3} (3 * t)) :
    HasDesign (Fin v) H {3} t := by
  let _ : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  let _ : Module (ZMod 3) (Additive A) := AddCommGroup.zmodModule fun a =>
    Additive.toMul.injective (Subtype.ext (hexp _ (Additive.toMul a).2))
  have hV : 27 ≤ Nat.card (Additive A) := by
    rw [Nat.card_congr Additive.toMul, hcard]
    exact Nat.pow_le_pow_right (n := 3) (by norm_num) hd
  refine hyperplane_core (V := Additive A) hV (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A)
    (fun a => ((Additive.toMul a : A) : H)) (fun a b hab => ?_) (fun a b => rfl) (fun z => ?_) h
  · exact Additive.toMul.injective (Subtype.ext hab)
  · change ((z : H) : H ⧸ A) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun hz => ⟨Additive.ofMul ⟨z, hz⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ (Additive.toMul a).2⟩

end HPT

end
