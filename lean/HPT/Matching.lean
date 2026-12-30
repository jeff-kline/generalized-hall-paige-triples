-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Transversal

/-! # Local matching (Lemma "Local matching" and "Passing to full preimages", Section 3.1) -/

@[expose] public section

universe u

open scoped Pointwise

namespace HPT

variable {G : Type u} [Group G]

theorem mem_cell_self (H K : Subgroup G) (x : G) : x ∈ cell H K x :=
  ⟨1, H.one_mem, 1, K.one_mem, by group⟩

instance finite_cell (H K : Subgroup G) [Finite H] [Finite K] (x : G) : Finite (cell H K x) := by
  refine Finite.of_surjective (fun p : H × K => (⟨p.1 * x * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩ :
    cell H K x)) ?_
  rintro ⟨_, h, hh, k, hk, rfl⟩
  exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩

/-- The size of a double coset: `|H x K| * |H ∩ x K x⁻¹| = |H| * |K|`. -/
theorem card_cell (H K : Subgroup G) [Finite H] [Finite K] (x : G) :
    Nat.card H * Nat.card K = Nat.card (cell H K x) * Nat.card {h : H // x⁻¹ * h * x ∈ K} := by
  rw [← Nat.card_prod]
  refine card_eq_mul_of_fiber (fun p : H × K => (⟨p.1 * x * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩ :
    cell H K x)) _ ?_
  rintro ⟨_, h₀, hh₀, k₀, hk₀, rfl⟩
  refine Nat.card_congr
    { toFun := fun p => ⟨⟨h₀⁻¹ * p.1.1, H.mul_mem (H.inv_mem hh₀) p.1.1.2⟩, ?_⟩
      invFun := fun d => ⟨(⟨h₀ * d.1, H.mul_mem hh₀ d.1.2⟩,
        ⟨(x⁻¹ * d.1 * x)⁻¹ * k₀, K.mul_mem (K.inv_mem d.2) hk₀⟩), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨⟨h, k⟩, e⟩ := p
    have e' : (h : G) * x * k = h₀ * x * k₀ := Subtype.ext_iff.1 e
    have : x⁻¹ * (h₀⁻¹ * h) * x = k₀ * (k : G)⁻¹ := by
      calc x⁻¹ * (h₀⁻¹ * h) * x = x⁻¹ * h₀⁻¹ * (h * x * k) * (k : G)⁻¹ := by group
        _ = _ := by rw [e']; group
    change x⁻¹ * (h₀⁻¹ * h) * x ∈ K
    rw [this]
    exact K.mul_mem hk₀ (K.inv_mem k.2)
  · apply Subtype.ext
    change h₀ * (d.1 : G) * x * ((x⁻¹ * d.1 * x)⁻¹ * k₀) = h₀ * x * k₀
    group
  · rintro ⟨⟨h, k⟩, e⟩
    have e' : (h : G) * x * k = h₀ * x * k₀ := Subtype.ext_iff.1 e
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change h₀ * (h₀⁻¹ * (h : G)) = h
      group
    · change (x⁻¹ * (h₀⁻¹ * (h : G)) * x)⁻¹ * k₀ = k
      calc (x⁻¹ * (h₀⁻¹ * (h : G)) * x)⁻¹ * k₀ = x⁻¹ * (h : G)⁻¹ * (h₀ * x * k₀) := by group
        _ = k := by rw [← e']; group
  · rintro ⟨⟨d, hd⟩, hd'⟩
    refine Subtype.ext (Subtype.ext ?_)
    change h₀⁻¹ * (h₀ * d) = d
    group

/-- The fibre of `h ↦ h x K` through any `h₀ ∈ H` has as many elements as `H ∩ x K x⁻¹`. -/
theorem card_fiber_mk (H K : Subgroup G) (x : G) (h₀ : H) :
    Nat.card {h : H // ((h * x : G) : G ⧸ K) = ((h₀ * x : G) : G ⧸ K)} =
      Nat.card {h : H // x⁻¹ * h * x ∈ K} := by
  refine Nat.card_congr ((Equiv.mulLeft h₀⁻¹).subtypeEquiv fun h => ?_)
  rw [eq_comm, QuotientGroup.eq]
  have : (h₀ * x : G)⁻¹ * (h * x) = x⁻¹ * ((h₀⁻¹ * h : H) : G) * x := by
    push_cast
    group
  rw [this]
  rfl

/-- **Local matching.** Let `H₁, H₂, H₃` be subgroups of equal finite order. Suppose that
`H₁ x H₂`, `H₂ y H₃` and `H₁ x y H₃` have equal cardinality, and that `H₃` has a complete mapping.
Then `H₁ x H₂`, `H₂ y H₃` and the inverse of `H₁ x y H₃` can be filled. -/
theorem local_matching (H₁ H₂ H₃ : Subgroup G) [Finite H₁] [Finite H₂] [Finite H₃]
    (h12 : Nat.card H₁ = Nat.card H₂) (h23 : Nat.card H₂ = Nat.card H₃) (x y : G)
    (hXY : Nat.card (cell H₁ H₂ x) = Nat.card (cell H₂ H₃ y))
    (hXZ : Nat.card (cell H₁ H₂ x) = Nat.card (cell H₁ H₃ (x * y)))
    (hcm : HasCompleteMapping H₃) :
    Fillable (cell H₁ H₂ x) (cell H₂ H₃ y) (cell H₁ H₃ (x * y))⁻¹ := by
  classical
  obtain ⟨f, hf, hf'⟩ := hcm
  have pos₁ : 0 < Nat.card H₁ := Nat.card_pos
  have pos₃ : 0 < Nat.card H₃ := Nat.card_pos
  -- representatives of the left and right cosets in the middle cell
  obtain ⟨T, -, hTL, hTR, hTI, hTc⟩ := exists_common_transversal
    (α := cell H₂ H₃ y) (fun w => ((w : G) : G ⧸ H₃)) (fun w => (((w : G)⁻¹ : G) : G ⧸ H₂))
    (Nat.card H₃) pos₃
    (by
      rintro ⟨w, hw⟩
      refine Nat.card_congr
        { toFun := fun w' => ⟨w⁻¹ * w'.1, QuotientGroup.eq.1 w'.2.symm⟩
          invFun := fun k => ⟨⟨w * k, ?_⟩, ?_⟩
          left_inv := fun w' => Subtype.ext (Subtype.ext (mul_inv_cancel_left w _))
          right_inv := fun k => Subtype.ext (inv_mul_cancel_left w _) }
      · obtain ⟨h, hh, k', hk', rfl⟩ := hw
        exact ⟨h, hh, k' * k, H₃.mul_mem hk' k.2, by group⟩
      · refine (QuotientGroup.eq.2 ?_).symm
        change w⁻¹ * (w * k) ∈ H₃
        rw [inv_mul_cancel_left]
        exact k.2)
    (by
      rintro ⟨w, hw⟩
      rw [← h23]
      refine Nat.card_congr
        { toFun := fun w' => ⟨w'.1 * w⁻¹, ?_⟩
          invFun := fun k => ⟨⟨k * w, ?_⟩, ?_⟩
          left_inv := fun w' => Subtype.ext (Subtype.ext (inv_mul_cancel_right _ w))
          right_inv := fun k => Subtype.ext (mul_inv_cancel_right _ w) }
      · have := QuotientGroup.eq.1 w'.2
        rwa [inv_inv] at this
      · obtain ⟨h, hh, k', hk', rfl⟩ := hw
        exact ⟨k * h, H₂.mul_mem k.2 hh, k', hk', by group⟩
      · refine QuotientGroup.eq.2 ?_
        change ((k : G) * w)⁻¹⁻¹ * w⁻¹ ∈ H₂
        rw [inv_inv, mul_inv_cancel_right]
        exact k.2)
  -- representatives in `H₁` for the left cosets in the other two cells
  have cX := card_cell H₁ H₂ x
  have cZ := card_cell H₁ H₃ (x * y)
  have posS : 0 < Nat.card {h : H₁ // x⁻¹ * h * x ∈ H₂} := by
    have : 0 < Nat.card H₁ * Nat.card H₂ := Nat.mul_pos pos₁ (h12 ▸ pos₁)
    rw [cX] at this
    exact Nat.pos_of_mul_pos_left this
  have posX : 0 < Nat.card (cell H₁ H₂ x) := by
    have : Nonempty (cell H₁ H₂ x) := ⟨⟨x, mem_cell_self _ _ _⟩⟩
    exact Nat.card_pos
  have hstab : Nat.card {h : H₁ // (x * y)⁻¹ * h * (x * y) ∈ H₃} =
      Nat.card {h : H₁ // x⁻¹ * h * x ∈ H₂} := by
    rw [← hXZ, ← h23, cX] at cZ
    exact (Nat.eq_of_mul_eq_mul_left posX cZ).symm
  obtain ⟨S, -, hSL, -, hSR, hSc⟩ := exists_common_transversal
    (fun h : H₁ => ((h * x : G) : G ⧸ H₂)) (fun h : H₁ => ((h * (x * y) : G) : G ⧸ H₃))
    _ posS (card_fiber_mk H₁ H₂ x) (fun h => (card_fiber_mk H₁ H₃ (x * y) h).trans hstab)
  have hTS : Nat.card T = Nat.card S := by
    have e : Nat.card S * Nat.card H₃ = Nat.card T * Nat.card H₃ := by
      rw [hTc, ← hXY]
      refine Nat.eq_of_mul_eq_mul_right posS ?_
      rw [← cX, ← hSc, ← h23]
      ring
    exact (Nat.eq_of_mul_eq_mul_right pos₃ e).symm
  let e : T ≃ S := (Finite.equivFinOfCardEq hTS).trans (Finite.equivFin S).symm
  -- write `yᵢ = pᵢ y qᵢ`
  have hdec : ∀ i : T, ∃ p ∈ H₂, ∃ q ∈ H₃, ((i : cell H₂ H₃ y) : G) = p * y * q := fun i => i.1.2
  choose p hp q hq hpq using hdec
  -- the representative of the right coset `H₂ w`
  have hrep : ∀ w ∈ cell H₂ H₃ y, ∃ i : T, w * ((i : cell H₂ H₃ y) : G)⁻¹ ∈ H₂ := by
    intro w hw
    obtain ⟨t, ht, e⟩ := hTR ⟨w, hw⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    have := QuotientGroup.eq.1 e.symm
    rwa [inv_inv] at this
  have hmul : ∀ (i : T) (j : H₃), ((i : cell H₂ H₃ y) : G) * j ∈ cell H₂ H₃ y := by
    intro i j
    rw [hpq i]
    exact ⟨p i, hp i, q i * j, H₃.mul_mem (hq i) j.2, by group⟩
  let r : T → H₃ → T := fun i j => (hrep _ (hmul i j)).choose
  have hr : ∀ (i : T) (j : H₃), ((i : cell H₂ H₃ y) : G) * j * ((r i j : cell H₂ H₃ y) : G)⁻¹ ∈ H₂ :=
    fun i j => (hrep _ (hmul i j)).choose_spec
  let Y : T → G := fun i => ((i : cell H₂ H₃ y) : G)
  let X : T → G := fun i => ((e i : H₁) : G) * x * (p i)⁻¹
  have hYL : ∀ i i', (Y i)⁻¹ * Y i' ∈ H₃ → i = i' := fun i i' h =>
    Subtype.ext (hTL i.2 i'.2 (QuotientGroup.eq.2 h))
  have hYR : ∀ i i', Y i * (Y i')⁻¹ ∈ H₂ → i = i' := by
    intro i i' h
    refine Subtype.ext (hTI i.2 i'.2 (QuotientGroup.eq.2 ?_))
    change (Y i)⁻¹⁻¹ * (Y i')⁻¹ ∈ H₂
    rwa [inv_inv]
  have hXL : ∀ i i', (X i)⁻¹ * X i' ∈ H₂ → i = i' := by
    intro i i' h
    refine e.injective (Subtype.ext (hSL (e i).2 (e i').2 (QuotientGroup.eq.2 ?_)))
    have : (((e i : H₁) : G) * x)⁻¹ * (((e i' : H₁) : G) * x) =
        (p i)⁻¹ * ((X i)⁻¹ * X i') * p i' := by
      simp only [X]
      group
    rw [this]
    exact H₂.mul_mem (H₂.mul_mem (H₂.inv_mem (hp i)) h) (hp i')
  have hXY' : ∀ i, X i * Y i = ((e i : H₁) : G) * (x * y) * q i := by
    intro i
    simp only [X, Y]
    rw [hpq i]
    group
  have hZL : ∀ i i', (X i * Y i)⁻¹ * (X i' * Y i') ∈ H₃ → i = i' := by
    intro i i' h
    refine e.injective (Subtype.ext (hSR (e i).2 (e i').2 (QuotientGroup.eq.2 ?_)))
    have : (((e i : H₁) : G) * (x * y))⁻¹ * (((e i' : H₁) : G) * (x * y)) =
        q i * ((X i * Y i)⁻¹ * (X i' * Y i')) * (q i')⁻¹ := by
      rw [hXY', hXY']
      group
    rw [this]
    exact H₃.mul_mem (H₃.mul_mem (hq i) h) (H₃.inv_mem (hq i'))
  -- the three lists
  let a : T × H₃ → G := fun ij => X ij.1 * (Y ij.1 * ij.2 * (Y (r ij.1 ij.2))⁻¹)
  let b : T × H₃ → G := fun ij => Y (r ij.1 ij.2) * ((ij.2)⁻¹ * f ij.2 : H₃)
  let c : T × H₃ → G := fun ij => (X ij.1 * Y ij.1 * f ij.2)⁻¹
  have hcard : Nat.card (T × H₃) = Nat.card (cell H₂ H₃ y) := by rw [Nat.card_prod, hTc]
  have ha : ∀ ij, a ij ∈ cell H₁ H₂ x := fun ij =>
    ⟨(e ij.1 : H₁), (e ij.1 : H₁).2, (p ij.1)⁻¹ * (Y ij.1 * ij.2 * (Y (r ij.1 ij.2))⁻¹),
      H₂.mul_mem (H₂.inv_mem (hp _)) (hr _ _), by simp only [a, X]; group⟩
  have hb : ∀ ij, b ij ∈ cell H₂ H₃ y := fun ij => hmul _ _
  have hc : ∀ ij, c ij ∈ (cell H₁ H₃ (x * y))⁻¹ := by
    intro ij
    rw [Set.mem_inv]
    refine ⟨(e ij.1 : H₁), (e ij.1 : H₁).2, q ij.1 * f ij.2, H₃.mul_mem (hq _) (f ij.2).2, ?_⟩
    simp only [c]
    rw [inv_inv, hXY']
    group
  have ia : Function.Injective a := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [a] at h
    have h1 : i = i' := by
      refine hXL i i' ?_
      have : (X i)⁻¹ * X i' = (Y i * j * (Y (r i j))⁻¹) * (Y i' * j' * (Y (r i' j'))⁻¹)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h]
        group
      rw [this]
      exact H₂.mul_mem (hr _ _) (H₂.inv_mem (hr _ _))
    subst h1
    have h2 : (j : G) * (Y (r i j))⁻¹ = j' * (Y (r i j'))⁻¹ := by
      have := mul_left_cancel h
      rw [mul_assoc, mul_assoc] at this
      exact mul_left_cancel this
    have h3 : r i j = r i j' := by
      refine hYL _ _ ?_
      have : (Y (r i j))⁻¹ * Y (r i j') = (j : G)⁻¹ * j' := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h2]
        group
      rw [this]
      exact H₃.mul_mem (H₃.inv_mem j.2) j'.2
    rw [h3] at h2
    rw [Subtype.ext (mul_right_cancel h2)]
  have ib : Function.Injective b := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [b] at h
    have h1 : r i j = r i' j' := by
      refine hYL _ _ ?_
      have : (Y (r i j))⁻¹ * Y (r i' j') = ((j⁻¹ * f j : H₃) : G) * ((j'⁻¹ * f j' : H₃) : G)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h]
        group
      rw [this]
      exact H₃.mul_mem (Subtype.property _) (H₃.inv_mem (Subtype.property _))
    rw [h1] at h
    have h2 : j = j' := hf'.1 (Subtype.ext (mul_left_cancel h))
    subst h2
    have h3 : i = i' := by
      refine hYR _ _ ?_
      have h4 := hr i j
      rw [h1] at h4
      have : Y i * (Y i')⁻¹ = (Y i * j * (Y (r i' j))⁻¹) * (Y i' * j * (Y (r i' j))⁻¹)⁻¹ := by group
      rw [this]
      exact H₂.mul_mem h4 (H₂.inv_mem (hr i' j))
    rw [h3]
  have ic : Function.Injective c := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h' : X i * Y i * f j = X i' * Y i' * f j' := inv_injective h
    have h1 : i = i' := by
      refine hZL _ _ ?_
      have : (X i * Y i)⁻¹ * (X i' * Y i') = (f j : G) * (f j' : G)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h']
        group
      rw [this]
      exact H₃.mul_mem (f j).2 (H₃.inv_mem (f j').2)
    subst h1
    rw [hf.1 (Subtype.ext (mul_left_cancel h'))]
  have key : ∀ (W : Set G) [Finite W] (g : T × H₃ → G), (∀ ij, g ij ∈ W) → Function.Injective g →
      Nat.card W = Nat.card (T × H₃) → Set.BijOn g Set.univ W := by
    intro W _ g hg hi hn
    have hb : Function.Bijective (fun ij => (⟨g ij, hg ij⟩ : W)) :=
      Function.Injective.bijective_of_nat_card_le (fun _ _ h => hi (Subtype.ext_iff.1 h)) hn.le
    refine ⟨fun ij _ => hg ij, hi.injOn, fun w hw => ?_⟩
    obtain ⟨ij, h⟩ := hb.2 ⟨w, hw⟩
    exact ⟨ij, trivial, Subtype.ext_iff.1 h⟩
  have hZinv : Nat.card ((cell H₁ H₃ (x * y))⁻¹ : Set G) = Nat.card (cell H₁ H₃ (x * y)) :=
    Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => Iff.rfl)
  have : Finite ((cell H₁ H₃ (x * y))⁻¹ : Set G) :=
    Finite.of_equiv (cell H₁ H₃ (x * y)) ((Equiv.inv G).subtypeEquiv fun g => Iff.rfl).symm
  refine ⟨T × H₃, a, b, c, key _ a ha ia (hXY.trans hcard.symm), key _ b hb ib hcard.symm,
    key _ c hc ic (by rw [hZinv, ← hXZ, hXY, hcard]), ?_⟩
  rintro ⟨i, j⟩
  simp only [a, b, c]
  push_cast
  group

end HPT

end
