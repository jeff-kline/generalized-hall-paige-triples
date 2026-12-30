-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.DoubleLift

/-! # Cells of four elements (Section 3.2) -/

@[expose] public section

universe u

namespace HPT

variable {G : Type u} [Group G]

/-- `X` is an inverse-closed union of double cosets of size four of the group `{1, c}`, where `c` is
an involution. -/
structure FourCells (c : G) (X : Set G) : Prop where
  ne_one : c ≠ 1
  sq : c * c = 1
  left : ∀ x ∈ X, c * x ∈ X
  right : ∀ x ∈ X, x * c ∈ X
  inv : ∀ x ∈ X, x⁻¹ ∈ X
  free : ∀ x ∈ X, c * x * c ≠ x

/-- The double coset of `x` for the group `{1, c}`. -/
def cls (c x : G) : Set G := {y | ∃ i j, y = sg c i * x * sg c j}

theorem sg_zero (c : G) : sg c 0 = 1 := by simp [sg]

theorem sg_one (c : G) : sg c 1 = c := by simp [sg]

theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem zmod2_self : ∀ a : ZMod 2, a + a = 0 := by decide

section

variable {c : G} (hc : c * c = 1)
include hc

theorem sg_self (a : ZMod 2) : sg c a * sg c a = 1 := by
  rw [← sg_add hc, zmod2_self, sg_zero]

theorem sg_inv (a : ZMod 2) : (sg c a)⁻¹ = sg c a := inv_eq_of_mul_eq_one_right (sg_self hc a)

theorem sg_sg (i j k l : ZMod 2) (x : G) :
    sg c i * (sg c j * x * sg c k) * sg c l = sg c (i + j) * x * sg c (k + l) := by
  rw [sg_add hc, sg_add hc]
  group

theorem sg_move {i j i' j' : ZMod 2} {x y : G} (h : sg c i * x * sg c j = sg c i' * y * sg c j') :
    x = sg c (i + i') * y * sg c (j' + j) := by
  rw [← sg_sg hc, ← h, sg_sg hc, zmod2_self, zmod2_self, sg_zero, one_mul, mul_one]

theorem inv_sg (i j : ZMod 2) (x : G) : (sg c i * x * sg c j)⁻¹ = sg c j * x⁻¹ * sg c i := by
  rw [mul_inv_rev, mul_inv_rev, sg_inv hc, sg_inv hc, mul_assoc]

omit hc in
theorem mem_cls_self (x : G) : x ∈ cls c x := ⟨0, 0, by rw [sg_zero, one_mul, mul_one]⟩

theorem cls_eq_iff {x y : G} : cls c x = cls c y ↔ ∃ i j, y = sg c i * x * sg c j := by
  constructor
  · intro h
    have : y ∈ cls c x := h ▸ mem_cls_self y
    exact this
  · rintro ⟨i, j, rfl⟩
    ext z
    constructor
    · rintro ⟨k, l, rfl⟩
      refine ⟨k + i, j + l, ?_⟩
      rw [sg_sg hc]
      congr 2
      · have : ∀ k i : ZMod 2, k = k + i + i := by decide
        rw [← this]
      · have : ∀ j l : ZMod 2, l = j + (j + l) := by decide
        rw [← this]
    · rintro ⟨k, l, rfl⟩
      exact ⟨k + i, j + l, sg_sg hc _ _ _ _ _⟩

theorem cls_inv {x y : G} (h : cls c x = cls c y) : cls c x⁻¹ = cls c y⁻¹ := by
  obtain ⟨i, j, rfl⟩ := (cls_eq_iff hc).1 h
  exact (cls_eq_iff hc).2 ⟨j, i, inv_sg hc _ _ _⟩

end

namespace FourCells

variable {c : G} {X : Set G} (hX : FourCells c X)
include hX

theorem sg_mem {x : G} (hx : x ∈ X) (i j : ZMod 2) : sg c i * x * sg c j ∈ X := by
  have h1 : sg c i * x ∈ X := by
    rcases zmod2_cases i with rfl | rfl
    · rwa [sg_zero, one_mul]
    · rw [sg_one]
      exact hX.left x hx
  rcases zmod2_cases j with rfl | rfl
  · rwa [sg_zero, mul_one]
  · rw [sg_one]
    exact hX.right _ h1

theorem fix {x : G} (hx : x ∈ X) {i j : ZMod 2} (h : x = sg c i * x * sg c j) : i = 0 ∧ j = 0 := by
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [sg_zero, sg_one, one_mul] at h
    exact absurd (left_eq_mul.1 h) hX.ne_one
  · rw [sg_zero, sg_one, mul_one] at h
    exact absurd (right_eq_mul.1 h) hX.ne_one
  · rw [sg_one] at h
    exact absurd h.symm (hX.free x hx)

theorem fix_inv {x : G} (hx : x ∈ X) {i j : ZMod 2} (h : x⁻¹ = sg c i * x * sg c j) : i = j := by
  have h1 : x = sg c (j + i) * x * sg c (j + i) := by
    conv_lhs => rw [← inv_inv x, h, inv_sg hX.sq, h, sg_sg hX.sq]
  have h2 := (hX.fix hx h1).1
  have : ∀ i j : ZMod 2, j + i = 0 → i = j := by decide
  exact this i j h2

/-- **The bits.** The elements of the cells carry bits. Multiplication by `c` on either side changes
the bit, and inversion preserves it. -/
theorem exists_bit : ∃ b : G → ZMod 2,
    (∀ x ∈ X, ∀ i j, b (sg c i * x * sg c j) = b x + i + j) ∧ ∀ x ∈ X, b x⁻¹ = b x := by
  classical
  have hc := hX.sq
  let N : G → G → ZMod 2 → Prop := fun r x n =>
    ∃ i j, i + j = n ∧ (x = sg c i * r * sg c j ∨ x = sg c i * r⁻¹ * sg c j)
  have huniq : ∀ r ∈ X, ∀ x n m, N r x n → N r x m → n = m := by
    rintro r hr x n m ⟨i, j, rfl, h⟩ ⟨i', j', rfl, h'⟩
    have fin1 : ∀ i j i' j' : ZMod 2, i + i' = 0 ∧ j' + j = 0 → i + j = i' + j' := by decide
    have fin2 : ∀ i j i' j' : ZMod 2, i + i' = j' + j → i + j = i' + j' := by decide
    rcases h with h | h <;> rcases h' with h' | h'
    · exact fin1 _ _ _ _ (hX.fix hr (sg_move hc (h.symm.trans h')))
    · refine fin2 _ _ _ _ (hX.fix_inv (hX.inv r hr) ?_)
      rw [inv_inv]
      exact sg_move hc (h.symm.trans h')
    · exact fin2 _ _ _ _ (hX.fix_inv hr (sg_move hc (h.symm.trans h')))
    · exact fin1 _ _ _ _ (hX.fix (hX.inv r hr) (sg_move hc (h.symm.trans h')))
  have hstep : ∀ r x n i j, N r x n → N r (sg c i * x * sg c j) (n + i + j) := by
    rintro r x _ i j ⟨k, l, rfl, h⟩
    refine ⟨i + k, l + j, by ring, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl (sg_sg hc _ _ _ _ _)
    · exact Or.inr (sg_sg hc _ _ _ _ _)
  have hinv : ∀ r x n, N r x n → N r x⁻¹ n := by
    rintro r x _ ⟨k, l, rfl, h⟩
    refine ⟨l, k, add_comm _ _, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inr (inv_sg hc _ _ _)
    · refine Or.inl ?_
      rw [inv_sg hc, inv_inv]
  have hrefl : ∀ x, N x x 0 := fun x => ⟨0, 0, rfl, Or.inl (by rw [sg_zero, one_mul, mul_one])⟩
  have hsymm : ∀ r x n, N r x n → N x r n := by
    rintro r x _ ⟨i, j, rfl, h⟩
    have e : ∀ y, sg c i * (sg c i * y * sg c j) * sg c j = y := fun y => by
      rw [sg_sg hc, zmod2_self, zmod2_self, sg_zero, one_mul, mul_one]
    rcases h with rfl | rfl
    · exact ⟨i, j, rfl, Or.inl (e r).symm⟩
    · refine ⟨j, i, add_comm _ _, Or.inr ?_⟩
      rw [inv_sg hc, inv_inv, sg_sg hc, zmod2_self, zmod2_self, sg_zero, one_mul, mul_one]
  have htrans : ∀ r x y n m, N r x n → N x y m → N r y (n + m) := by
    rintro r x y n _ h ⟨i, j, rfl, h'⟩
    rw [← add_assoc]
    rcases h' with rfl | rfl
    · exact hstep _ _ _ _ _ h
    · exact hstep _ _ _ _ _ (hinv _ _ _ h)
  let st : Setoid G :=
    { r := fun x y => ∃ n, N x y n
      iseqv := ⟨fun x => ⟨0, hrefl x⟩, fun ⟨n, h⟩ => ⟨n, hsymm _ _ _ h⟩,
        fun ⟨n, h⟩ ⟨m, h'⟩ => ⟨n + m, htrans _ _ _ _ _ h h'⟩⟩ }
  let rep : G → G := fun x => (Quotient.mk st x).out
  have hrep : ∀ x, ∃ n, N (rep x) x n := fun x => Quotient.exact (Quotient.out_eq (Quotient.mk st x))
  have hrepX : ∀ x ∈ X, rep x ∈ X := by
    intro x hx
    obtain ⟨n, h⟩ := hrep x
    obtain ⟨i, j, -, h⟩ := hsymm _ _ _ h
    rcases h with h | h
    · rw [h]
      exact hX.sg_mem hx _ _
    · rw [h]
      exact hX.sg_mem (hX.inv x hx) _ _
  have hrepeq : ∀ x y n, N x y n → rep x = rep y := fun x y n h =>
    congrArg Quotient.out (Quotient.sound (s := st) ⟨n, h⟩)
  choose b hb using hrep
  refine ⟨b, fun x hx i j => ?_, fun x hx => ?_⟩
  · have h1 := hstep _ _ _ i j (hb x)
    have h2 := hb (sg c i * x * sg c j)
    rw [← hrepeq x _ _ (hstep _ _ _ i j (hrefl x))] at h2
    exact huniq _ (hrepX x hx) _ _ _ h2 h1
  · have h2 := hb x⁻¹
    rw [← hrepeq x _ _ (hinv _ _ _ (hrefl x))] at h2
    exact huniq _ (hrepX x hx) _ _ _ h2 (hinv _ _ _ (hb x))

end FourCells

/-- `F_v(X)`: a filling of the set `X` of quotients on the points `P`. All quotients of the rows lie in
`X`, and every ordered pair of points receives every element of `X` once (Section 2.1). -/
def Fills (P : Type) (X : Set G) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (S : ι → Finset P) (g : ι → P → G), (∀ r, (S r).card = 3) ∧
    (∀ i j, i ≠ j → ∀ r, i ∈ S r → j ∈ S r → g r i * (g r j)⁻¹ ∈ X) ∧
    ∀ i j, i ≠ j → ∀ x ∈ X, Nat.card {r // i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = x} = 1

/-- The cells in `X`. -/
abbrev Cells (c : G) (X : Set G) : Type u := {Y : Set G // ∃ x ∈ X, Y = cls c x}

/-- One list of seeds that exhausts the cells in `X` once in each of its three positions. -/
structure SeedList (c : G) (X : Set G) {L : Type u} (a b d : L → G) : Prop where
  prod : ∀ l, a l * b l * d l = 1
  mem_a : ∀ l, a l ∈ X
  mem_b : ∀ l, b l ∈ X
  mem_d : ∀ l, d l ∈ X
  once_a : ∀ x ∈ X, ∃! l, cls c (a l) = cls c x
  once_b : ∀ x ∈ X, ∃! l, cls c (b l) = cls c x
  once_d : ∀ x ∈ X, ∃! l, cls c (d l) = cls c x

/-- A list that meets every cell once is a bijection onto the cells. -/
theorem exists_cells_equiv {c : G} {X : Set G} {L : Type u} (a : L → G) (ha : ∀ l, a l ∈ X)
    (h : ∀ x ∈ X, ∃! l, cls c (a l) = cls c x) :
    ∃ e : L ≃ Cells c X, ∀ l, (e l).1 = cls c (a l) := by
  refine ⟨Equiv.ofBijective (fun l => ⟨cls c (a l), a l, ha l, rfl⟩) ⟨fun l l' hl => ?_, ?_⟩,
    fun l => rfl⟩
  · exact (h _ (ha l')).unique (congrArg Subtype.val hl) rfl
  · rintro ⟨_, x, hx, rfl⟩
    obtain ⟨l, hl, -⟩ := h x hx
    exact ⟨l, Subtype.ext hl⟩

theorem FourCells.exists_cells_equiv_inv {c : G} {X : Set G} (hX : FourCells c X) {L : Type u}
    (a : L → G) (ha : ∀ l, a l ∈ X) (h : ∀ x ∈ X, ∃! l, cls c (a l) = cls c x) :
    ∃ e : L ≃ Cells c X, ∀ l, (e l).1 = cls c (a l)⁻¹ := by
  refine exists_cells_equiv (fun l => (a l)⁻¹) (fun l => hX.inv _ (ha l)) fun x hx => ?_
  obtain ⟨l, h1, h2⟩ := h x⁻¹ (hX.inv x hx)
  refine ⟨l, ?_, fun l' h' => h2 l' ?_⟩
  · have := cls_inv hX.sq h1
    rwa [inv_inv] at this
  · have := cls_inv hX.sq h'
    rwa [inv_inv] at this

/-- The contribution of one slot to the parity condition. -/
theorem slot_sum {L C : Type*} [Fintype L] [Fintype C] (e e' : L ≃ C) (φ : C → ZMod 2)
    (T T' β β' : L → ZMod 2) (h : ∀ l, φ (e l) = T l) (h' : ∀ l, φ (e' l) = T' l) :
    ∑ q, φ q * (1 + (β (e.symm q) + β' (e'.symm q))) =
      ∑ l, T l + (∑ l, T l * β l + ∑ l, T' l * β' l) := by
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  congr 1
  · rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun l _ => h l
  · congr 1
    · rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun l _ => by rw [h, Equiv.symm_apply_apply]
    · rw [← Equiv.sum_comp e']
      exact Finset.sum_congr rfl fun l _ => by rw [h', Equiv.symm_apply_apply]

/-- **Lifting from cells to elements.** The rows `r` have quotients in `X`, and on each slot every
cell in `X` occurs in the two rows `r₁` and `r₂`. Under the parity condition `h` the labels can be
changed by powers of `c`, in two complementary ways for each row, to give a filling of `X`. -/
theorem cells_lift [Finite G] {c : G} {X : Set G} (hX : FourCells c X) {P A : Type} [Fintype P]
    [DecidableEq P] [Fintype A] [Fintype (Cells c X)]
    (hd tl : A → P) (hne : ∀ a, hd a ≠ tl a)
    (hslot : ∀ i j, i ≠ j → ∃ a, (hd a = i ∧ tl a = j) ∨ (hd a = j ∧ tl a = i))
    (hslot' : ∀ a a', (hd a = hd a' ∧ tl a = tl a') ∨ (hd a = tl a' ∧ tl a = hd a') → a = a')
    {κ : Type u} [Finite κ] (S : κ → Finset P) (hS : ∀ r, (S r).card = 3) (g : κ → P → G)
    (hgX : ∀ r a, hd a ∈ S r → tl a ∈ S r → g r (hd a) * (g r (tl a))⁻¹ ∈ X)
    (r₁ r₂ : A → Cells c X → κ) (hr : ∀ a q, r₁ a q ≠ r₂ a q)
    (hrow : ∀ a q r, (hd a ∈ S r ∧ tl a ∈ S r ∧ cls c (g r (hd a) * (g r (tl a))⁻¹) = q.1) ↔
      (r = r₁ a q ∨ r = r₂ a q))
    (b : G → ZMod 2) (hb : ∀ x ∈ X, ∀ i j, b (sg c i * x * sg c j) = b x + i + j)
    (h : ∀ φ : A → Cells c X → ZMod 2,
      (∀ r a q a' q', (r = r₁ a q ∨ r = r₂ a q) → (r = r₁ a' q' ∨ r = r₂ a' q') →
        φ a q = φ a' q') →
      ∑ a, ∑ q, φ a q * (1 + (b (g (r₁ a q) (hd a) * (g (r₁ a q) (tl a))⁻¹) +
        b (g (r₂ a q) (hd a) * (g (r₂ a q) (tl a))⁻¹))) = 0) :
    Fills P X := by
  classical
  have := Fintype.ofFinite κ
  have hc := hX.sq
  let v : κ → A → G := fun r a => g r (hd a) * (g r (tl a))⁻¹
  obtain ⟨m, hm⟩ := exists_changes hd tl hne hslot' S hS (fun r a => cls c (v r a))
    (fun q : Cells c X => q.1) Subtype.val_injective r₁ r₂ hr hrow
    (fun e => b (v (r₁ e.1 e.2) e.1) + b (v (r₂ e.1 e.2) e.1)) h
  let g' : κ × ZMod 2 → P → G := fun r p => sg c (m (r.1, p) + r.2) * g r.1 p
  let v' : κ × ZMod 2 → A → G := fun r a => g' r (hd a) * (g' r (tl a))⁻¹
  have hv' : ∀ r a, v' r a = sg c (m (r.1, hd a) + r.2) * v r.1 a * sg c (m (r.1, tl a) + r.2) := by
    intro r a
    simp only [v', g', v]
    rw [mul_inv_rev, sg_inv hc]
    group
  have hone : ∀ a, ∀ x ∈ X, ∃! r : κ × ZMod 2, hd a ∈ S r.1 ∧ tl a ∈ S r.1 ∧ v' r a = x := by
    intro a x hx
    let q : Cells c X := ⟨cls c x, x, hx, rfl⟩
    have e := hm a q
    -- the row with the right bit
    have hbit : ∀ r, hd a ∈ S r → tl a ∈ S r → ∀ w, v' (r, w) a = x →
        b x = b (v r a) + (m (r, hd a) + m (r, tl a)) := by
      intro r h1 h2 w h3
      rw [← h3, hv', hb _ (hgX r a h1 h2)]
      have : ∀ x y z w : ZMod 2, x + (y + w) + (z + w) = x + (y + z) := by decide
      exact this _ _ _ _
    have hcell : ∀ r, hd a ∈ S r → tl a ∈ S r → ∀ w, v' (r, w) a = x → r = r₁ a q ∨ r = r₂ a q := by
      intro r h1 h2 w h3
      refine (hrow a q r).1 ⟨h1, h2, ?_⟩
      exact (cls_eq_iff hc).2 ⟨_, _, h3.symm.trans (hv' _ _)⟩
    have hex : ∃ r, (r = r₁ a q ∨ r = r₂ a q) ∧ b x = b (v r a) + (m (r, hd a) + m (r, tl a)) ∧
        ∀ r', (r' = r₁ a q ∨ r' = r₂ a q) →
          b x = b (v r' a) + (m (r', hd a) + m (r', tl a)) → r' = r := by
      have key : ∀ x p q s t : ZMod 2, s + t = 1 + (p + q) →
          (x = p + s ∧ x ≠ q + t) ∨ (x ≠ p + s ∧ x = q + t) := by decide
      rcases key (b x) _ _ _ _ e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨_, Or.inl rfl, h1, ?_⟩
        rintro r' (rfl | rfl) h'
        · rfl
        · exact absurd h' h2
      · refine ⟨_, Or.inr rfl, h2, ?_⟩
        rintro r' (rfl | rfl) h'
        · exact absurd h' h1
        · rfl
    obtain ⟨r, hr0, hrb, hru⟩ := hex
    obtain ⟨m1, m2, m3⟩ := (hrow a q r).2 hr0
    obtain ⟨i, j, hij⟩ := (cls_eq_iff hc).1 m3
    change x = sg c i * v r a * sg c j at hij
    have hvX := hgX r a m1 m2
    have hbij : b x = b (v r a) + i + j := by
      conv_lhs => rw [hij]
      exact hb _ hvX i j
    have hx' : v' (r, i + m (r, hd a)) a = x := by
      rw [hv', hij]
      have e1 : ∀ x y : ZMod 2, x + (y + x) = y := by decide
      have e2 : ∀ p s t i j : ZMod 2, p + (s + t) = p + i + j → t + (i + s) = j := by decide
      rw [e1, e2 _ _ _ _ _ (hrb.symm.trans hbij)]
    refine ⟨(r, i + m (r, hd a)), ⟨m1, m2, hx'⟩, ?_⟩
    rintro ⟨r', w⟩ ⟨h1, h2, h3⟩
    have hrr : r' = r := hru r' (hcell r' h1 h2 w h3) (hbit r' h1 h2 w h3)
    subst hrr
    have h4 := h3.trans hx'.symm
    rw [hv', hv'] at h4
    have h5 := (hX.fix hvX (sg_move hc h4)).1
    have e3 : ∀ s w w' : ZMod 2, s + w + (s + w') = 0 → w = w' := by decide
    exact Prod.ext rfl (e3 _ _ _ h5)
  have hmem : ∀ r a, hd a ∈ S r → tl a ∈ S r → ∀ w, v' (r, w) a ∈ X := by
    intro r a h1 h2 w
    rw [hv']
    exact hX.sg_mem (hgX r a h1 h2) _ _
  have hinv : ∀ r i j, g' r i * (g' r j)⁻¹ = (g' r j * (g' r i)⁻¹)⁻¹ := by
    intro r i j
    group
  refine ⟨κ × ZMod 2, inferInstance, fun r => S r.1, g', fun r => hS r.1, ?_, ?_⟩
  · intro i j hij r h1 h2
    obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hslot i j hij
    · exact hmem r.1 a h1 h2 r.2
    · rw [hinv]
      exact hX.inv _ (hmem r.1 a h2 h1 r.2)
  · intro i j hij x hx
    have hgood : ∃! r : κ × ZMod 2, i ∈ S r.1 ∧ j ∈ S r.1 ∧ g' r i * (g' r j)⁻¹ = x := by
      obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hslot i j hij
      · exact hone a x hx
      · obtain ⟨r, ⟨h1, h2, h3⟩, h4⟩ := hone a x⁻¹ (hX.inv x hx)
        refine ⟨r, ⟨h2, h1, ?_⟩, fun r' ⟨h1', h2', h3'⟩ => h4 r' ⟨h2', h1', ?_⟩⟩
        · rw [hinv, inv_eq_iff_eq_inv]
          exact h3
        · rw [hinv, inv_eq_iff_eq_inv] at h3'
          exact h3'
    obtain ⟨r, h1, h2⟩ := hgood
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((h2 _ a.2).trans (h2 _ b.2).symm)⟩, ⟨⟨r, h1⟩⟩⟩

/-- **Lifting a scheme of faces.** Every slot `a` lies on the two faces `f₁ a` and `f₂ a`. Every face
carries the same index set `L` of rows, and on each slot the quotients of the two faces list the cells
by `e₁ a` and `e₂ a`. -/
theorem cells_scheme [Finite G] {c : G} {X : Set G} (hX : FourCells c X) {P A F : Type} [Fintype P]
    [DecidableEq P] [Fintype A] [Finite F] [Fintype (Cells c X)] {hd tl : A → P}
    (hne : ∀ a, hd a ≠ tl a)
    (hslot : ∀ i j, i ≠ j → ∃ a, (hd a = i ∧ tl a = j) ∨ (hd a = j ∧ tl a = i))
    (hslot' : ∀ a a', (hd a = hd a' ∧ tl a = tl a') ∨ (hd a = tl a' ∧ tl a = hd a') → a = a')
    {face : F → Finset P} (hface : ∀ f, (face f).card = 3) {f₁ f₂ : A → F}
    (hmem : ∀ a f, (hd a ∈ face f ∧ tl a ∈ face f) ↔ (f = f₁ a ∨ f = f₂ a))
    (hf : ∀ a, f₁ a ≠ f₂ a) (hcov : ∀ f, ∃ a, f = f₁ a ∨ f = f₂ a) {L : Type u} [Fintype L]
    (g : F × L → P → G) (W₁ W₂ : A → L → G) (hW₁ : ∀ a l, W₁ a l ∈ X) (hW₂ : ∀ a l, W₂ a l ∈ X)
    (hq₁ : ∀ a l, g (f₁ a, l) (hd a) * (g (f₁ a, l) (tl a))⁻¹ = W₁ a l)
    (hq₂ : ∀ a l, g (f₂ a, l) (hd a) * (g (f₂ a, l) (tl a))⁻¹ = W₂ a l)
    (e₁ e₂ : A → L ≃ Cells c X) (hE₁ : ∀ a l, (e₁ a l).1 = cls c (W₁ a l))
    (hE₂ : ∀ a l, (e₂ a l).1 = cls c (W₂ a l))
    (b : G → ZMod 2) (hb : ∀ x ∈ X, ∀ i j, b (sg c i * x * sg c j) = b x + i + j)
    (h : ∀ T : F → L → ZMod 2,
      (∀ a q, T (f₁ a) ((e₁ a).symm q) = T (f₂ a) ((e₂ a).symm q)) →
      ∑ a, (∑ l, T (f₁ a) l + (∑ l, T (f₁ a) l * b (W₁ a l) + ∑ l, T (f₂ a) l * b (W₂ a l))) = 0) :
    Fills P X := by
  classical
  let r₁ : A → Cells c X → F × L := fun s q => (f₁ s, (e₁ s).symm q)
  let r₂ : A → Cells c X → F × L := fun s q => (f₂ s, (e₂ s).symm q)
  refine cells_lift hX hd tl hne hslot hslot' (fun r : F × L => face r.1)
    (fun r => hface _) g ?_ r₁ r₂ (fun s q h => hf s (congrArg Prod.fst h)) ?_ b hb ?_
  · rintro ⟨f, l⟩ s h1 h2
    rcases (hmem s f).1 ⟨h1, h2⟩ with rfl | rfl
    · rw [hq₁]
      exact hW₁ s l
    · rw [hq₂]
      exact hW₂ s l
  · rintro s q ⟨f, l⟩
    rw [← and_assoc]
    change (hd s ∈ face f ∧ tl s ∈ face f) ∧ _ ↔ _
    rw [hmem, or_and_right]
    refine or_congr ?_ ?_
    · change _ ↔ (f, l) = (f₁ s, (e₁ s).symm q)
      rw [Prod.mk.injEq]
      refine and_congr_right ?_
      rintro rfl
      rw [hq₁, ← hE₁, Subtype.val_inj, Equiv.eq_symm_apply]
    · change _ ↔ (f, l) = (f₂ s, (e₂ s).symm q)
      rw [Prod.mk.injEq]
      refine and_congr_right ?_
      rintro rfl
      rw [hq₂, ← hE₂, Subtype.val_inj, Equiv.eq_symm_apply]
  · intro φ hφ
    have hT : ∀ f l, ∃ t, ∀ s q, ((f, l) = r₁ s q ∨ (f, l) = r₂ s q) → φ s q = t := by
      intro f l
      obtain ⟨a, ha | ha⟩ := hcov f
      · exact ⟨φ a (e₁ a l), fun s q h => hφ (f, l) s q a _ h
          (Or.inl (Prod.ext ha ((e₁ a).symm_apply_apply l).symm))⟩
      · exact ⟨φ a (e₂ a l), fun s q h => hφ (f, l) s q a _ h
          (Or.inr (Prod.ext ha ((e₂ a).symm_apply_apply l).symm))⟩
    choose T hT using hT
    have hT₁ : ∀ s l, φ s (e₁ s l) = T (f₁ s) l := fun s l =>
      hT _ _ _ _ (Or.inl (Prod.ext rfl ((e₁ s).symm_apply_apply l).symm))
    have hT₂ : ∀ s l, φ s (e₂ s l) = T (f₂ s) l := fun s l =>
      hT _ _ _ _ (Or.inr (Prod.ext rfl ((e₂ s).symm_apply_apply l).symm))
    rw [← h T fun a q => by rw [← hT₁, ← hT₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← slot_sum (e₁ s) (e₂ s) (φ s) (T (f₁ s)) (T (f₂ s)) (fun l => b (W₁ s l))
      (fun l => b (W₂ s l)) (hT₁ s) (hT₂ s)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hq₁, hq₂]

end HPT

end
