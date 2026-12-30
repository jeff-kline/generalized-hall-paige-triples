-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions

/-! # Lifting a design of multiplicity two through a central involution

The parity argument of Section 2.2 in the form used for six points: a design of multiplicity two
over the quotient lifts to a design of multiplicity one over the group when a parity condition
holds for every function on the pairs of a point pair and a quotient that is constant on rows. -/

@[expose] public section

universe u

namespace HPT

variable {G : Type u} [Group G]

/-- The bit `0` or `1` as the element `1` or `s`. -/
def sg (s : G) (b : ZMod 2) : G := if b = 0 then 1 else s

open Classical in
/-- `0` if `x = y` and `1` otherwise. -/
noncomputable def bit (x y : G) : ZMod 2 := if x = y then 0 else 1

theorem sg_add {s : G} (hs2 : s * s = 1) (a b : ZMod 2) : sg s (a + b) = sg s a * sg s b := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sg, h1, h2, hs2]

theorem sg_inj {s : G} (hs1 : s ≠ 1) {a b : ZMod 2} (h : sg s a = sg s b) : a = b := by
  have h' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h' a with rfl | rfl <;> rcases h' b with rfl | rfl
  · rfl
  · simp [sg, h1] at h
    exact absurd h.symm hs1
  · simp [sg, h1] at h
    exact absurd h hs1
  · rfl

theorem sg_comm {s : G} (hsc : ∀ x, s * x = x * s) (a : ZMod 2) (x : G) :
    sg s a * x = x * sg s a := by
  unfold sg
  split_ifs
  · rw [one_mul, mul_one]
  · exact hsc x

/-- `Q` is the quotient of `G` by the central involution `s`. -/
structure CentralQuotient (s : G) {Q : Type u} [Group Q] (π : G →* Q) : Prop where
  ne_one : s ≠ 1
  sq : s * s = 1
  comm : ∀ x, s * x = x * s
  surj : Function.Surjective π
  fib : ∀ x y, π x = π y ↔ x = y ∨ x = s * y

namespace CentralQuotient

variable {s : G} {Q : Type u} [Group Q] {π : G →* Q} (hπ : CentralQuotient s π)
include hπ

theorem map_s : π s = 1 := by
  have := (hπ.fib s 1).2 (Or.inr (mul_one s).symm)
  rwa [map_one] at this

theorem map_sg (a : ZMod 2) : π (sg s a) = 1 := by
  unfold sg
  split_ifs
  · exact map_one π
  · exact hπ.map_s

theorem eq_bit {x y : G} (h : π x = π y) : x = sg s (bit x y) * y := by
  unfold bit sg
  by_cases e : x = y
  · simp [e]
  · have h1 : (1 : ZMod 2) ≠ 0 := by decide
    simpa [e, h1] using ((hπ.fib x y).1 h).resolve_left e

theorem bit_unique {x y : G} {a : ZMod 2} (h : x = sg s a * y) : bit x y = a := by
  have h1 : π x = π y := by rw [h, map_mul, hπ.map_sg, one_mul]
  exact sg_inj hπ.ne_one (mul_right_cancel ((hπ.eq_bit h1).symm.trans h))

theorem bit_add {x y z : G} (h : π x = π y) (h' : π y = π z) : bit x z = bit x y + bit y z :=
  hπ.bit_unique (by rw [sg_add hπ.sq, mul_assoc, ← hπ.eq_bit h', ← hπ.eq_bit h])

theorem bit_inv {x y : G} (h : π x = π y) : bit x⁻¹ y⁻¹ = bit x y := by
  refine hπ.bit_unique ?_
  have h2 : (sg s (bit x y))⁻¹ = sg s (bit x y) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [← sg_add hπ.sq, this]
    simp [sg]
  conv_lhs => rw [hπ.eq_bit h]
  rw [mul_inv_rev, h2, sg_comm hπ.comm]

omit [Group G] hπ in
theorem bit_comm (x y : G) : bit x y = bit y x := by
  unfold bit
  by_cases h : x = y
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right fun e => h e.symm]

/-- The sum of the bits that compare `σ q` with `(σ q⁻¹)⁻¹` is the same for every section `σ`. -/
theorem sum_bit_section [Fintype Q] {σ τ : Q → G} (hσ : ∀ q, π (σ q) = q) (hτ : ∀ q, π (τ q) = q) :
    ∑ q, bit (σ q) (σ q⁻¹)⁻¹ = ∑ q, bit (τ q) (τ q⁻¹)⁻¹ := by
  have h : ∀ q, bit (σ q) (σ q⁻¹)⁻¹ = bit (σ q) (τ q) + bit (τ q) (τ q⁻¹)⁻¹ +
      bit (σ q⁻¹) (τ q⁻¹) := by
    intro q
    have h1 : π (σ q) = π (τ q) := by rw [hσ, hτ]
    have h2 : π (τ q) = π (τ q⁻¹)⁻¹ := by rw [map_inv, hτ, hτ, inv_inv]
    have h3 : π (τ q⁻¹) = π (σ q⁻¹) := by rw [hσ, hτ]
    have h4 : π (τ q⁻¹)⁻¹ = π (σ q⁻¹)⁻¹ := by rw [map_inv, map_inv, h3]
    rw [hπ.bit_add h1 (h2.trans h4), hπ.bit_add h2 h4, hπ.bit_inv h3, bit_comm (τ q⁻¹), add_assoc]
  simp only [h, Finset.sum_add_distrib]
  rw [show ∑ q, bit (σ q⁻¹) (τ q⁻¹) = ∑ q, bit (σ q) (τ q) from
    Equiv.sum_comp (Equiv.inv Q) fun q => bit (σ q) (τ q)]
  have : ∀ a b : ZMod 2, a + b + a = b := by decide
  exact this _ _

end CentralQuotient

/-- Two different pairs in a set of three points share a point. -/
theorem common_point {P : Type*} [DecidableEq P] {T : Finset P} (hT : T.card = 3) {i j i' j' : P}
    (hi : i ∈ T) (hj : j ∈ T) (hi' : i' ∈ T) (hj' : j' ∈ T) (n1 : i ≠ j) (n2 : i' ≠ j')
    (n3 : ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) :
    ∃ p x x', x ≠ x' ∧ p ≠ x ∧ p ≠ x' ∧ T = {p, x, x'} ∧
      ((i = p ∧ j = x) ∨ (i = x ∧ j = p)) ∧ ((i' = p ∧ j' = x') ∨ (i' = x' ∧ j' = p)) := by
  have three : ∀ p x x', p ∈ T → x ∈ T → x' ∈ T → p ≠ x → p ≠ x' → x ≠ x' → T = {p, x, x'} := by
    intro p x x' h1 h2 h3 h4 h5 h6
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · rw [hT, Finset.card_eq_three.2 ⟨p, x, x', h4, h5, h6, rfl⟩]
  by_cases c1 : i = i'
  · subst c1
    have h : j ≠ j' := fun e => n3 (Or.inl ⟨rfl, e⟩)
    exact ⟨i, j, j', h, n1, n2, three _ _ _ hi hj hj' n1 n2 h, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  by_cases c2 : i = j'
  · subst c2
    have h : j ≠ i' := fun e => n3 (Or.inr ⟨rfl, e⟩)
    exact ⟨i, j, i', h, n1, n2.symm, three _ _ _ hi hj hi' n1 n2.symm h, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨rfl, rfl⟩⟩
  by_cases c3 : j = i'
  · subst c3
    exact ⟨j, i, j', c2, n1.symm, n2, three _ _ _ hj hi hj' n1.symm n2 c2, Or.inr ⟨rfl, rfl⟩,
      Or.inl ⟨rfl, rfl⟩⟩
  by_cases c4 : j = j'
  · subst c4
    exact ⟨j, i, i', c1, n1.symm, n2.symm, three _ _ _ hj hi hi' n1.symm n2.symm c1,
      Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  exfalso
  have h4 : ({i, j, i', j'} : Finset P).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n2]
    · simp [c3, c4]
    · simp [n1, c1, c2]
  have : ({i, j, i', j'} : Finset P) ⊆ T := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card this
  omega

theorem sum_four_ite (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    [Decidable e] (h1 : ¬ (a ∧ b)) (h2 : ¬ (c ∧ d)) (h : (a ∨ b) ∧ (c ∨ d) ↔ e) :
    ((if a ∧ c then (1 : ZMod 2) else 0) + if a ∧ d then 1 else 0) +
      ((if b ∧ c then 1 else 0) + if b ∧ d then 1 else 0) = if e then 1 else 0 := by
  have he : (if e then (1 : ZMod 2) else 0) = if (a ∨ b) ∧ (c ∨ d) then 1 else 0 := by
    by_cases h' : e
    · rw [ite_eq_left h', ite_eq_left (h.2 h')]
    · rw [ite_eq_right h', ite_eq_right fun x => h' (h.1 x)]
  rw [he]
  clear he h
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> simp_all

/-- **Solving for the changes at the vertices.** The rows `r` have three points `S r`, and `γ r a` is
the cell of the row `r` on the slot `a`. Every slot and cell occurs in exactly two rows. If every
function `φ` that is constant on the slots and cells of each row satisfies the parity condition `h`,
there are bits at the vertices of the rows whose sum over the two occurrences is `1 + δ`. -/
theorem exists_changes {C E κ : Type u} [Fintype C] [Fintype κ] {P A : Type} [Fintype P]
    [DecidableEq P] [Fintype A] (hd tl : A → P) (hne : ∀ a, hd a ≠ tl a)
    (hslot' : ∀ a a', (hd a = hd a' ∧ tl a = tl a') ∨ (hd a = tl a' ∧ tl a = hd a') → a = a')
    (S : κ → Finset P) (hS : ∀ r, (S r).card = 3) (γ : κ → A → E)
    (j : C → E) (hj : Function.Injective j)
    (r₁ r₂ : A → C → κ) (hr : ∀ a q, r₁ a q ≠ r₂ a q)
    (hrow : ∀ a q r, (hd a ∈ S r ∧ tl a ∈ S r ∧ γ r a = j q) ↔ (r = r₁ a q ∨ r = r₂ a q))
    (δ : A × C → ZMod 2)
    (h : ∀ φ : A → C → ZMod 2,
      (∀ r a q a' q', (r = r₁ a q ∨ r = r₂ a q) → (r = r₁ a' q' ∨ r = r₂ a' q') →
        φ a q = φ a' q') → ∑ a, ∑ q, φ a q * (1 + δ (a, q)) = 0) :
    ∃ c : κ × P → ZMod 2, ∀ a q, c (r₁ a q, hd a) + c (r₁ a q, tl a) +
      (c (r₂ a q, hd a) + c (r₂ a q, tl a)) = 1 + δ (a, q) := by
  classical
  -- the changes solve a linear system
  let D : (κ × P → ZMod 2) →ₗ[ZMod 2] (A × C → ZMod 2) :=
    { toFun := fun c e => c (r₁ e.1 e.2, hd e.1) + c (r₁ e.1 e.2, tl e.1) +
        (c (r₂ e.1 e.2, hd e.1) + c (r₂ e.1 e.2, tl e.1))
      map_add' := fun x y => by
        funext e
        simp only [Pi.add_apply]
        ring
      map_smul' := fun a x => by
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hsol : (fun e => 1 + δ e) ∈ LinearMap.range D := by
    by_contra hn
    obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_notMem hn
    let φ : A × C → ZMod 2 := fun e => F (Pi.single e 1)
    have hFφ : ∀ y : A × C → ZMod 2, F y = ∑ e, φ e * y e := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : (Pi.single v (y v) : A × C → ZMod 2) = y v • Pi.single v 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    apply hF
    rw [hFφ, Fintype.sum_prod_type]
    refine h (fun a q => φ (a, q)) ?_
    -- `φ` is constant on the three pairs of a row
    intro r a q a' q' h1 h2
    by_cases hee : (a, q) = (a', q')
    · rw [hee]
    obtain ⟨ha, hb, hq⟩ := (hrow a q r).2 h1
    obtain ⟨ha', hb', hq'⟩ := (hrow a' q' r).2 h2
    have haa : a ≠ a' := by
      rintro rfl
      exact hee (by rw [hj (hq.symm.trans hq')])
    -- a common point `p`, and the two other points
    have hcommon : ∃ p x x', x ≠ x' ∧ p ≠ x ∧ p ≠ x' ∧ S r = {p, x, x'} ∧
        ((hd a = p ∧ tl a = x) ∨ (hd a = x ∧ tl a = p)) ∧
        ((hd a' = p ∧ tl a' = x') ∨ (hd a' = x' ∧ tl a' = p)) := by
      exact common_point (hS r) ha hb ha' hb' (hne a) (hne a')
        fun h => haa (hslot' _ _ h)
    obtain ⟨p, x, x', hxx, hpx, hpx', hSr, hax, hax'⟩ := hcommon
    have h0 : F (D (Pi.single (r, p) 1)) = 0 := hle ⟨_, rfl⟩
    rw [hFφ] at h0
    have hD : ∀ e, D (Pi.single (r, p) 1) e = if e = (a, q) ∨ e = (a', q') then 1 else 0 := by
      rintro ⟨b, t⟩
      change (Pi.single (r, p) 1 : κ × P → ZMod 2) (r₁ b t, hd b) +
        (Pi.single (r, p) 1 : κ × P → ZMod 2) (r₁ b t, tl b) +
        ((Pi.single (r, p) 1 : κ × P → ZMod 2) (r₂ b t, hd b) +
          (Pi.single (r, p) 1 : κ × P → ZMod 2) (r₂ b t, tl b)) = _
      simp only [Pi.single_apply, Prod.mk.injEq]
      have hiff : ((r₁ b t = r ∨ r₂ b t = r) ∧ (hd b = p ∨ tl b = p)) ↔
          ((b = a ∧ t = q) ∨ (b = a' ∧ t = q')) := by
        constructor
        · rintro ⟨hrr, hpp⟩
          obtain ⟨m1, m2, m3⟩ := (hrow b t r).2 (hrr.imp Eq.symm Eq.symm)
          have key : ∀ c w y, ((hd c = p ∧ tl c = y) ∨ (hd c = y ∧ tl c = p)) →
              γ r c = j w →
              ((hd b = p ∧ tl b = y) ∨ (hd b = y ∧ tl b = p)) → b = c ∧ t = w := by
            intro c w y hc hw hb'
            have : b = c := by
              refine hslot' _ _ ?_
              rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases hb' with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
                rw [c1, c2, d1, d2] <;> simp
            subst this
            exact ⟨rfl, hj (m3.symm.trans hw)⟩
          have hbS : ((hd b = p ∧ (tl b = x ∨ tl b = x')) ∨ (tl b = p ∧ (hd b = x ∨ hd b = x'))) := by
            have n := hne b
            rw [hSr] at m1 m2
            simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
            rcases hpp with e | e
            · exact Or.inl ⟨e, m2.resolve_left fun e' => n (e.trans e'.symm)⟩
            · exact Or.inr ⟨e, m1.resolve_left fun e' => n (e'.trans e.symm)⟩
          rcases hbS with ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩
          · exact Or.inl (key a q x hax hq (Or.inl ⟨e, e'⟩))
          · exact Or.inr (key a' q' x' hax' hq' (Or.inl ⟨e, e'⟩))
          · exact Or.inl (key a q x hax hq (Or.inr ⟨e', e⟩))
          · exact Or.inr (key a' q' x' hax' hq' (Or.inr ⟨e', e⟩))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨h1.imp Eq.symm Eq.symm, hax.imp And.left And.right⟩
          · exact ⟨h2.imp Eq.symm Eq.symm, hax'.imp And.left And.right⟩
      exact sum_four_ite _ _ _ _ _ (fun ⟨e, e'⟩ => hr b t (e.trans e'.symm))
        (fun ⟨e, e'⟩ => hne b (e.trans e'.symm)) hiff
    simp only [hD, mul_ite, mul_one, mul_zero] at h0
    rw [← Finset.sum_filter] at h0
    have hfil : (Finset.univ.filter fun e : A × C => e = (a, q) ∨ e = (a', q')) =
        {(a, q), (a', q')} := by
      ext e
      simp
    rw [hfil, Finset.sum_pair hee] at h0
    have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact this _ _ h0
  obtain ⟨c, hc⟩ := hsol
  exact ⟨c, fun a q => congrFun hc (a, q)⟩

/-- **Lifting multiplicity two to one.** The rows `r` have three points `S r` and labels `g r` in
`G`. The slots `a` list the pairs of points with a direction from `hd a` to `tl a`. For every slot
`a` and every `q` in the quotient `Q`, exactly the two rows `r₁ a q` and `r₂ a q` have quotient `q`
on `a`. If every function `φ` that is constant on the pairs `(a, q)` of each row satisfies the parity
condition `h`, then the labels can be changed by powers of `s` to give a design over `G`. -/
theorem double_lift {s : G} {Q : Type u} [Group Q] [Fintype Q] {π : G →* Q}
    (hπ : CentralQuotient s π) {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (hd tl : A → P) (hne : ∀ a, hd a ≠ tl a)
    (hslot : ∀ i j, i ≠ j → ∃ a, (hd a = i ∧ tl a = j) ∨ (hd a = j ∧ tl a = i))
    (hslot' : ∀ a a', (hd a = hd a' ∧ tl a = tl a') ∨ (hd a = tl a' ∧ tl a = hd a') → a = a')
    {κ : Type u} [Finite κ] (S : κ → Finset P) (hS : ∀ r, (S r).card = 3) (g : κ → P → G)
    (r₁ r₂ : A → Q → κ) (hr : ∀ a q, r₁ a q ≠ r₂ a q)
    (hrow : ∀ a q r, (hd a ∈ S r ∧ tl a ∈ S r ∧ π (g r (hd a) * (g r (tl a))⁻¹) = q) ↔
      (r = r₁ a q ∨ r = r₂ a q))
    (h : ∀ φ : A → Q → ZMod 2,
      (∀ r a q a' q', (r = r₁ a q ∨ r = r₂ a q) → (r = r₁ a' q' ∨ r = r₂ a' q') →
        φ a q = φ a' q') →
      ∑ a, ∑ q, φ a q * (1 + bit (g (r₁ a q) (hd a) * (g (r₁ a q) (tl a))⁻¹)
        (g (r₂ a q) (hd a) * (g (r₂ a q) (tl a))⁻¹)) = 0) :
    HasDesign P G {3} 1 := by
  classical
  have := Fintype.ofFinite κ
  let v : κ → A → G := fun r a => g r (hd a) * (g r (tl a))⁻¹
  let δ : A × Q → ZMod 2 := fun e => bit (v (r₁ e.1 e.2) e.1) (v (r₂ e.1 e.2) e.1)
  obtain ⟨c, hc⟩ := exists_changes hd tl hne hslot' S hS (fun r a => π (v r a)) id
    Function.injective_id r₁ r₂ hr hrow δ h
  let g' : κ → P → G := fun r p => sg s (c (r, p)) * g r p
  let v' : κ → A → G := fun r a => g' r (hd a) * (g' r (tl a))⁻¹
  have hinv : ∀ a : ZMod 2, (sg s a)⁻¹ = sg s a := by
    intro a
    refine inv_eq_of_mul_eq_one_right ?_
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [← sg_add hπ.sq, this]
    simp [sg]
  have hv' : ∀ r a, v' r a = sg s (c (r, hd a) + c (r, tl a)) * v r a := by
    intro r a
    simp only [v', g', v]
    rw [mul_inv_rev, hinv, sg_add hπ.sq, ← sg_comm hπ.comm]
    rw [show sg s (c (r, hd a)) * g r (hd a) * (sg s (c (r, tl a)) * (g r (tl a))⁻¹) =
      sg s (c (r, hd a)) * (g r (hd a) * sg s (c (r, tl a))) * (g r (tl a))⁻¹ by group]
    rw [← sg_comm hπ.comm]
    group
  have hπv : ∀ r a, π (v' r a) = π (v r a) := fun r a => by
    rw [hv', map_mul, hπ.map_sg, one_mul]
  -- one row for each slot and each element of `G`
  have hone : ∀ a (x : G), ∃! r, hd a ∈ S r ∧ tl a ∈ S r ∧ v' r a = x := by
    intro a x
    have m1 := (hrow a (π x) (r₁ a (π x))).2 (Or.inl rfl)
    have m2 := (hrow a (π x) (r₂ a (π x))).2 (Or.inr rfl)
    have p1 : π (v' (r₁ a (π x)) a) = π x := (hπv _ _).trans m1.2.2
    have p2 : π (v' (r₂ a (π x)) a) = π x := (hπv _ _).trans m2.2.2
    have hneq : v' (r₁ a (π x)) a = s * v' (r₂ a (π x)) a := by
      have e := hc a (π x)
      change c (r₁ a (π x), hd a) + c (r₁ a (π x), tl a) +
        (c (r₂ a (π x), hd a) + c (r₂ a (π x), tl a)) =
          1 + bit (v (r₁ a (π x)) a) (v (r₂ a (π x)) a) at e
      have hb := hπ.eq_bit (m1.2.2.trans m2.2.2.symm)
      change v (r₁ a (π x)) a = sg s (bit (v (r₁ a (π x)) a) (v (r₂ a (π x)) a)) *
        v (r₂ a (π x)) a at hb
      have fin : ∀ (A B C : ZMod 2) (w w' : G), A + B = 1 + C → w' = sg s C * w →
          sg s A * w' = s * (sg s B * w) := by
        intro A B C w w' h1 h2
        have h3 : ∀ A B C : ZMod 2, A + B = 1 + C → A + C = 1 + B := by decide
        have h4 : sg s 1 = s := by simp [sg]
        rw [h2, ← mul_assoc, ← sg_add hπ.sq, h3 _ _ _ h1, sg_add hπ.sq, h4, mul_assoc]
      rw [hv', hv']
      exact fin _ _ _ _ _ e hb
    have hex : ∀ r, hd a ∈ S r → tl a ∈ S r → v' r a = x → r = r₁ a (π x) ∨ r = r₂ a (π x) :=
      fun r h1 h2 h3 => (hrow a (π x) r).1 ⟨h1, h2, by rw [← h3]; exact (hπv _ _).symm⟩
    have hsx : ∀ y : G, y ≠ s * y := fun y e => hπ.ne_one (right_eq_mul.1 e)
    rcases (hπ.fib _ _).1 p1 with e | e
    · refine ⟨_, ⟨m1.1, m1.2.1, e⟩, fun r ⟨h1, h2, h3⟩ => ?_⟩
      rcases hex r h1 h2 h3 with rfl | rfl
      · rfl
      · exact absurd (e.symm.trans (hneq.trans (by rw [h3]))) (hsx x)
    · refine ⟨_, ⟨m2.1, m2.2.1, mul_left_cancel (hneq.symm.trans e)⟩, fun r ⟨h1, h2, h3⟩ => ?_⟩
      rcases hex r h1 h2 h3 with rfl | rfl
      · exact absurd (h3.symm.trans e) (hsx x)
      · rfl
  have hgood : ∀ i j, i ≠ j → ∀ x : G, ∃! r, i ∈ S r ∧ j ∈ S r ∧ g' r i * (g' r j)⁻¹ = x := by
    intro i j hij x
    obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hslot i j hij
    · exact hone a x
    · obtain ⟨r, ⟨h1, h2, h3⟩, h4⟩ := hone a x⁻¹
      refine ⟨r, ⟨h2, h1, ?_⟩, fun r' ⟨h1', h2', h3'⟩ => h4 r' ⟨h2', h1', ?_⟩⟩
      · rw [← inv_inv x, ← h3]
        simp only [v']
        group
      · rw [← h3']
        simp only [v']
        group
  refine ⟨κ, inferInstance, S, g', fun r => hS r, fun i j hij x => ?_⟩
  obtain ⟨r, h1, h2⟩ := hgood i j hij x
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((h2 _ a.2).trans (h2 _ b.2).symm)⟩, ⟨⟨r, h1⟩⟩⟩

end HPT

end
