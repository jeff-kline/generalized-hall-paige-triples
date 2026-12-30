-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.FreeCells

/-! # A four-point filling from one list of seeds (Lemma 17, Section 3.2) -/

@[expose] public section

universe u

namespace HPT

namespace Four

/-- The faces of the tetrahedron, and the six directed pairs. -/
def face : Fin 4 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 3}, {2, 3, 0}, {2, 3, 1}]

def hd : Fin 6 → Fin 4 := ![0, 2, 1, 3, 2, 1]

def tl : Fin 6 → Fin 4 := ![1, 3, 2, 0, 0, 3]

/-- The two faces on each pair. -/
def f₁ : Fin 6 → Fin 4 := ![0, 2, 0, 1, 0, 1]

def f₂ : Fin 6 → Fin 4 := ![1, 3, 3, 2, 2, 3]

theorem hd_ne_tl : ∀ a, hd a ≠ tl a := by decide

theorem slot : ∀ i j, i ≠ j → ∃ a, (hd a = i ∧ tl a = j) ∨ (hd a = j ∧ tl a = i) := by decide

theorem slot_unique : ∀ a a', (hd a = hd a' ∧ tl a = tl a') ∨ (hd a = tl a' ∧ tl a = hd a') →
    a = a' := by decide

theorem face_card : ∀ f, (face f).card = 3 := by decide

theorem mem_face : ∀ a f, (hd a ∈ face f ∧ tl a ∈ face f) ↔ (f = f₁ a ∨ f = f₂ a) := by decide

theorem faces_ne : ∀ a, f₁ a ≠ f₂ a := by decide

theorem faces_cover : ∀ f, ∃ a, f = f₁ a ∨ f = f₂ a := by decide

end Four

open Four in
/-- **Four points.** One list of seeds that exhausts the cells once in each position gives a filling
of their union on four points. -/
theorem free_four {G : Type u} [Group G] [Finite G] {c : G} {X : Set G} (hX : FourCells c X)
    {L : Type u} {a b d : L → G} (hL : SeedList c X a b d) : Fills (Fin 4) X := by
  classical
  have := Fintype.ofFinite (Cells c X)
  obtain ⟨ea, hea⟩ := exists_cells_equiv a hL.mem_a hL.once_a
  obtain ⟨eb, heb⟩ := exists_cells_equiv b hL.mem_b hL.once_b
  obtain ⟨ed, hed⟩ := exists_cells_equiv d hL.mem_d hL.once_d
  obtain ⟨eb', heb'⟩ := hX.exists_cells_equiv_inv b hL.mem_b hL.once_b
  obtain ⟨ed', hed'⟩ := hX.exists_cells_equiv_inv d hL.mem_d hL.once_d
  have hLfin : Finite L := Finite.of_equiv _ ea.symm
  have := Fintype.ofFinite L
  obtain ⟨β, hβ, hβi⟩ := hX.exists_bit
  let g : Fin 4 × L → Fin 4 → G := fun r =>
    ![![1, (a r.2)⁻¹, d r.2, 1], ![1, (a r.2)⁻¹, 1, d r.2], ![d r.2, 1, 1, (a r.2)⁻¹],
      ![1, d r.2, 1, (a r.2)⁻¹]] r.1
  let W₁ : Fin 6 → L → G := ![a, a, b, d, d, b]
  let W₂ : Fin 6 → L → G := ![a, a, d, b, fun l => (d l)⁻¹, fun l => (b l)⁻¹]
  let E₁ : Fin 6 → L ≃ Cells c X := ![ea, ea, eb, ed, ed, eb]
  let E₂ : Fin 6 → L ≃ Cells c X := ![ea, ea, ed, eb, ed', eb']
  have hE₁ : ∀ s l, (E₁ s l).1 = cls c (W₁ s l) := by
    intro s l
    fin_cases s
    exacts [hea l, hea l, heb l, hed l, hed l, heb l]
  have hE₂ : ∀ s l, (E₂ s l).1 = cls c (W₂ s l) := by
    intro s l
    fin_cases s
    exacts [hea l, hea l, hed l, heb l, hed' l, heb' l]
  have habd : ∀ l, (a l)⁻¹ * (d l)⁻¹ = b l := by
    intro l
    have := hL.prod l
    rw [← mul_inv_rev, inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one]
    calc d l * a l * b l = d l * (a l * b l * d l) * (d l)⁻¹ := by group
      _ = 1 := by rw [this]; group
  have hda : ∀ l, d l * (a l)⁻¹⁻¹ = (b l)⁻¹ := by
    intro l
    rw [← habd]
    group
  have hq₁ : ∀ s l, g (f₁ s, l) (hd s) * (g (f₁ s, l) (tl s))⁻¹ = W₁ s l := by
    intro s l
    fin_cases s
    · change 1 * (a l)⁻¹⁻¹ = a l
      group
    · change 1 * (a l)⁻¹⁻¹ = a l
      group
    · exact habd l
    · change d l * 1⁻¹ = d l
      group
    · change d l * 1⁻¹ = d l
      group
    · exact habd l
  have hq₂ : ∀ s l, g (f₂ s, l) (hd s) * (g (f₂ s, l) (tl s))⁻¹ = W₂ s l := by
    intro s l
    fin_cases s
    · change 1 * (a l)⁻¹⁻¹ = a l
      group
    · change 1 * (a l)⁻¹⁻¹ = a l
      group
    · change d l * 1⁻¹ = d l
      group
    · exact habd l
    · change 1 * (d l)⁻¹ = (d l)⁻¹
      group
    · exact hda l
  have hW₁ : ∀ s l, W₁ s l ∈ X := by
    intro s l
    fin_cases s
    exacts [hL.mem_a l, hL.mem_a l, hL.mem_b l, hL.mem_d l, hL.mem_d l, hL.mem_b l]
  have hW₂ : ∀ s l, W₂ s l ∈ X := by
    intro s l
    fin_cases s
    exacts [hL.mem_a l, hL.mem_a l, hL.mem_d l, hL.mem_b l, hX.inv _ (hL.mem_d l),
      hX.inv _ (hL.mem_b l)]
  refine cells_scheme hX hd_ne_tl slot slot_unique face_card mem_face faces_ne faces_cover g W₁ W₂
    hW₁ hW₂ hq₁ hq₂ E₁ E₂ hE₁ hE₂ β hβ fun U hU => ?_
  -- the rows of the first two faces are copies, and so are those of the last two
  have h01 : ∀ l, U 1 l = U 0 l := fun l => by
    have := hU 0 (ea l)
    change U 0 (ea.symm (ea l)) = U 1 (ea.symm (ea l)) at this
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have h23 : ∀ l, U 3 l = U 2 l := fun l => by
    have := hU 1 (ea l)
    change U 2 (ea.symm (ea l)) = U 3 (ea.symm (ea l)) at this
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  let T := U 0
  let R := U 2
  have hN : ∑ l, T l = ∑ l, R l := by
    have h1 : ∑ q, U 1 (ed.symm q) = ∑ l, U 1 l := Equiv.sum_comp ed.symm (U 1)
    have h2 : ∑ q, U 2 (eb.symm q) = ∑ l, U 2 l := Equiv.sum_comp eb.symm (U 2)
    have h3 : ∑ q, U 1 (ed.symm q) = ∑ q, U 2 (eb.symm q) := Finset.sum_congr rfl fun q _ => hU 3 q
    change ∑ l, U 0 l = ∑ l, U 2 l
    rw [← h2, ← h3, h1]
    exact Finset.sum_congr rfl fun l _ => (h01 l).symm
  rw [Fin.sum_univ_six]
  change ∑ l, U 0 l + (∑ l, U 0 l * β (a l) + ∑ l, U 1 l * β (a l)) +
    (∑ l, U 2 l + (∑ l, U 2 l * β (a l) + ∑ l, U 3 l * β (a l))) +
    (∑ l, U 0 l + (∑ l, U 0 l * β (b l) + ∑ l, U 3 l * β (d l))) +
    (∑ l, U 1 l + (∑ l, U 1 l * β (d l) + ∑ l, U 2 l * β (b l))) +
    (∑ l, U 0 l + (∑ l, U 0 l * β (d l) + ∑ l, U 2 l * β (d l)⁻¹)) +
    (∑ l, U 1 l + (∑ l, U 1 l * β (b l) + ∑ l, U 3 l * β (b l)⁻¹)) = 0
  simp only [h01, h23]
  change ∑ l, T l + (∑ l, T l * β (a l) + ∑ l, T l * β (a l)) +
    (∑ l, R l + (∑ l, R l * β (a l) + ∑ l, R l * β (a l))) +
    (∑ l, T l + (∑ l, T l * β (b l) + ∑ l, R l * β (d l))) +
    (∑ l, T l + (∑ l, T l * β (d l) + ∑ l, R l * β (b l))) +
    (∑ l, T l + (∑ l, T l * β (d l) + ∑ l, R l * β (d l)⁻¹)) +
    (∑ l, T l + (∑ l, T l * β (b l) + ∑ l, R l * β (b l)⁻¹)) = 0
  simp only [hβi _ (hL.mem_b _), hβi _ (hL.mem_d _), hN]
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (3 * ∑ l, R l + ∑ l, T l * β (a l) + ∑ l, R l * β (a l) +
    ∑ l, T l * β (b l) + ∑ l, R l * β (d l) + ∑ l, T l * β (d l) + ∑ l, R l * β (b l)) * two

end HPT

end
