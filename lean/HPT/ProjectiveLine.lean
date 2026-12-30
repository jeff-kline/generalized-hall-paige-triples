-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.SplitLine
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-! # The simple groups `PSL₂(q)` for `q ≡ 1 (mod 12)`

The projective form of the argument in `HPT.SplitLine`. For `q ≡ 1 (mod 24)` it proves the conjecture for
these groups; for `q ≡ 13 (mod 24)` the six-point design is missing. The theorems quoted from the
literature enter as explicit hypotheses. -/

@[expose] public section

universe u

namespace HPT.Line

variable {k : Type u} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k
local notation "Z₂" => Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) k)

/-- The entries of a central matrix. -/
theorem center_entries {z : SL₂} (hz : z ∈ Z₂) :
    z.1 1 0 = 0 ∧ z.1 0 1 = 0 ∧ z.1 1 1 = z.1 0 0 ∧ z.1 0 0 * z.1 0 0 = 1 := by
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  have h00 : z.1 0 0 = r := by rw [← hr]; simp
  have h10 : z.1 1 0 = 0 := by rw [← hr]; simp
  have h01 : z.1 0 1 = 0 := by rw [← hr]; simp
  have h11 : z.1 1 1 = r := by rw [← hr]; simp
  refine ⟨h10, h01, h11.trans h00.symm, ?_⟩
  have hd := det_eq z
  rw [h00, h10, h01, h11] at hd
  rw [h00]
  linear_combination hd

theorem dg_neg_one_mem : dg (-1 : kˣ) ∈ Z₂ := by
  rw [Subgroup.mem_center_iff]
  intro g
  refine ext4 ?_ ?_ ?_ ?_ <;> simp only [mul00, mul01, mul10, mul11] <;> simp [dg, mk]

theorem mul_dg_neg_one (g : SL₂) : (g * dg (-1 : kˣ)).1 1 0 = -g.1 1 0 := by
  rw [mul10]
  simp [dg, mk]

variable (k) in
/-- The nonzero scalars modulo sign, which index the exterior cells. -/
abbrev Sg : Type u := kˣ ⧸ Subgroup.zpowers (-1 : kˣ)

theorem sg_eq_iff {a b : kˣ} : (a : Sg k) = b ↔ b = a ∨ b = -a := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨i, hi⟩
    have hi : (-1 : kˣ) ^ i = a⁻¹ * b := hi
    have h2 : (-1 : kˣ) ^ (2 : ℤ) = 1 := by rw [zpow_two]; simp
    rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow] at hi
      exact Or.inl (inv_mul_eq_one.1 hi.symm).symm
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hi
      right
      rw [← mul_inv_cancel_left a b, ← hi]
      simp
  · rintro (rfl | rfl)
    · rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    · rw [show a⁻¹ * -a = -1 by simp]
      exact Subgroup.mem_zpowers _

variable (k) in
/-- The projection to `PSL₂(k)`. -/
abbrev pr : SL₂ →* SL₂ ⧸ Z₂ := QuotientGroup.mk' Z₂

variable (k) in
/-- The image of the normalizer of `U` in `PSL₂(k)`. -/
abbrev PB : Subgroup (SL₂ ⧸ Z₂) := (Subgroup.normalizer (U k : Set SL₂)).map (pr k)

theorem pr_mem_PB (g : SL₂) : pr k g ∈ PB k ↔ g.1 1 0 = 0 := by
  constructor
  · rintro ⟨b, hb, h⟩
    have hb : b.1 1 0 = 0 := (mem_normalizer_U b).1 hb
    obtain ⟨h1, -, h3, -⟩ := center_entries (QuotientGroup.eq.1 h)
    have h4 : g = b * (b⁻¹ * g) := by group
    rw [h4, mul10, h1, hb]
    ring
  · exact fun h => ⟨g, (mem_normalizer_U g).2 h, rfl⟩

/-- **The exterior cells of `PSL₂(q)`** have a filling on `v` points if the nonzero scalars modulo sign
have a design of triples on `v` points. -/
theorem projective_exterior_fills [Finite k] {v : ℕ} (h : F v (Sg k)) :
    Fills (Fin v) ((PB k : Set (SL₂ ⧸ Z₂))ᶜ) := by
  classical
  have hX : ∀ g : SL₂, pr k g ∈ ((PB k : Set (SL₂ ⧸ Z₂))ᶜ) ↔ g.1 1 0 ≠ 0 :=
    fun g => not_congr (pr_mem_PB g)
  let ρ₀ : SL₂ → Sg k := fun g => if hg : g.1 1 0 ≠ 0 then (Units.mk0 _ hg : kˣ) else 1
  have hρ₀ : ∀ g : SL₂, ∀ hg : g.1 1 0 ≠ 0, ρ₀ g = (Units.mk0 _ hg : kˣ) := fun g hg => dite_eq_left hg
  let ρ : SL₂ ⧸ Z₂ → Sg k := fun q => ρ₀ q.out
  have hρ : ∀ g : SL₂, ∀ hg : g.1 1 0 ≠ 0, ρ (pr k g) = (Units.mk0 _ hg : kˣ) := by
    intro g hg
    have h1 : g⁻¹ * (pr k g).out ∈ Z₂ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (pr k g)).symm
    obtain ⟨h10, -, -, h00⟩ := center_entries h1
    generalize hz : g⁻¹ * (pr k g).out = z at *
    have h2 : (pr k g).out.1 1 0 = g.1 1 0 * z.1 0 0 := by
      rw [← mul_inv_cancel_left g (pr k g).out, hz, mul10, h10]
      ring
    have h3 : z.1 0 0 = 1 ∨ z.1 0 0 = -1 := mul_self_eq_one_iff.1 h00
    have h4 : (pr k g).out.1 1 0 ≠ 0 := by
      rw [h2]
      refine mul_ne_zero hg fun h5 => ?_
      rw [h5, mul_zero] at h00
      exact zero_ne_one h00
    change ρ₀ (pr k g).out = _
    rw [hρ₀ _ h4, eq_comm, sg_eq_iff]
    rcases h3 with h3 | h3 <;> rw [h3] at h2
    · exact Or.inl (Units.ext (h2.trans (mul_one _)))
    · exact Or.inr (Units.ext (by
        rw [Units.val_neg]
        exact h2.trans (mul_neg_one _)))
  let x : kˣ → SL₂ := fun e => mk 0 (-(e⁻¹ : kˣ)) e 0 (by
    have := e.inv_mul
    linear_combination this)
  have hx : ∀ e, (x e).1 1 0 = e := fun e => rfl
  have hx0 : ∀ e, (x e).1 1 0 ≠ 0 := fun e => e.ne_zero
  have hset : ∀ e : kˣ, {q : SL₂ ⧸ Z₂ | q ∈ ((PB k : Set (SL₂ ⧸ Z₂))ᶜ) ∧ ρ q = (e : Sg k)} =
      cell ((U k).map (pr k)) ((U k).map (pr k)) (pr k (x e)) := by
    intro e
    rw [← image_cell]
    ext q
    constructor
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z₂ q
      rintro ⟨h1, h2⟩
      rw [hX] at h1
      rw [hρ g h1, sg_eq_iff] at h2
      rcases h2 with h2 | h2
      · exact ⟨g, (exterior_cell (hx0 e) g).2 (congrArg Units.val h2).symm, rfl⟩
      · refine ⟨g * dg (-1), (exterior_cell (hx0 e) _).2 ?_, ?_⟩
        · rw [mul_dg_neg_one, hx, h2]
          rfl
        · rw [map_mul, show pr k (dg (-1)) = 1 from (QuotientGroup.eq_one_iff _).2 dg_neg_one_mem,
            mul_one]
    · rintro ⟨g, hg, rfl⟩
      rw [exterior_cell (hx0 e), hx] at hg
      have h1 : g.1 1 0 ≠ 0 := by rw [hg]; exact e.ne_zero
      refine ⟨(hX g).2 h1, ?_⟩
      rw [hρ g h1]
      exact congrArg _ (Units.ext hg)
  have hinv : ∀ q ∈ ((PB k : Set (SL₂ ⧸ Z₂))ᶜ), q⁻¹ ∈ ((PB k : Set (SL₂ ⧸ Z₂))ᶜ) ∧
      ρ q⁻¹ = ρ q := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z₂ q
    intro h1
    rw [hX] at h1
    have h2 : (g⁻¹).1 1 0 ≠ 0 := by rw [inv10]; exact neg_ne_zero.2 h1
    have h3 : ((pr k) g)⁻¹ = pr k g⁻¹ := (map_inv _ _).symm
    change ((pr k) g)⁻¹ ∈ _ ∧ ρ ((pr k) g)⁻¹ = ρ ((pr k) g)
    rw [h3]
    refine ⟨(hX _).2 h2, ?_⟩
    rw [hρ _ h2, hρ g h1, sg_eq_iff]
    right
    refine Units.ext ?_
    rw [Units.val_neg]
    change g.1 1 0 = -(g⁻¹).1 1 0
    rw [inv10, neg_neg]
  refine fills_of_cells ρ (fun q hq => (hinv q hq).1) (fun r₀ r₁ r₂ => ?_) h
  obtain ⟨e₀, rfl⟩ := QuotientGroup.mk_surjective r₀
  obtain ⟨e₁, rfl⟩ := QuotientGroup.mk_surjective r₁
  obtain ⟨e₂, rfl⟩ := QuotientGroup.mk_surjective r₂
  obtain ⟨ι, a, b, c, ha, hb, hc, habc⟩ := linear_filling_projective (hx0 e₀) (hx0 e₁) (hx0 e₂)
  have hι : Finite ι := Finite.of_injective a (Set.injOn_univ.1 ha.injOn)
  refine ⟨ι, hι, ![a, b, c], ?_, ?_, ?_, habc⟩
  · rw [hset]
    exact ha
  · rw [hset]
    exact hb
  · have h1 : {q : SL₂ ⧸ Z₂ | q ∈ ((PB k : Set (SL₂ ⧸ Z₂))ᶜ) ∧ ρ q⁻¹ = (e₂ : Sg k)} =
        {q | q ∈ ((PB k : Set (SL₂ ⧸ Z₂))ᶜ) ∧ ρ q = (e₂ : Sg k)} := by
      ext q
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨h2, by rw [← (hinv q h2).2]; exact h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨h2, by rw [(hinv q h2).2]; exact h3⟩
    rw [h1, hset]
    exact hc

theorem unit_sq {a : kˣ} (ha : a * a = 1) : a = 1 ∨ a = -1 := by
  rcases mul_self_eq_one_iff.1 (show (a : k) * a = 1 from congrArg Units.val ha) with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [Units.val_neg]; exact h))

theorem sq_of_dg_mem {a : kˣ} (ha : dg a ∈ Z₂) : a * a = 1 := Units.ext (center_entries ha).2.2.2

/-- If `2 n` divides `q - 1`, then `n` divides the orders of the scalars modulo sign and of the
image of the triangular group. -/
theorem dvd_card_projective [Finite k] {n : ℕ} (hk : 2 * n ∣ Nat.card k - 1) :
    n ∣ Nat.card (Sg k) ∧ n ∣ Nat.card (PB k) := by
  have hu : 2 * n ∣ Nat.card kˣ := by rwa [Nat.card_units]
  have hz : Nat.card (Subgroup.zpowers (-1 : kˣ)) ∣ 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one (by simp)
  have half : ∀ a b : ℕ, 0 < a → a ∣ 2 → a * b = Nat.card kˣ → n ∣ b := by
    intro a b ha ha2 hab
    obtain ⟨c, hc⟩ := ha2
    refine Nat.dvd_of_mul_dvd_mul_left (k := a) ha ?_
    rw [hab]
    refine Dvd.dvd.trans ⟨c, ?_⟩ hu
    rw [hc]
    ring
  constructor
  · refine half _ _ Nat.card_pos hz ?_
    rw [mul_comm]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm
  · let f : kˣ →* SL₂ ⧸ Z₂ := (pr k).comp ((Subgroup.normalizer (U k : Set SL₂)).subtype.comp (dgHom k))
    have hf : f.range ≤ PB k := by
      rintro _ ⟨a, rfl⟩
      exact ⟨dg a, (dgHom k a).2, rfl⟩
    have hker : f.ker ≤ Subgroup.zpowers (-1 : kˣ) := by
      intro a ha
      have h1 : dg a ∈ Z₂ := (QuotientGroup.eq_one_iff _).1 ha
      rcases unit_sq (sq_of_dg_mem h1) with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    have h1 := f.ker.card_mul_index
    rw [Subgroup.index_ker] at h1
    exact (half _ _ Nat.card_pos ((Subgroup.card_dvd_of_le hker).trans hz) h1).trans
      (Subgroup.card_dvd_of_le hf)

/-- The solvable groups used for the interior and for the template. -/
theorem projective_solvable_satisfy
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H) [Finite k] :
    Satisfies (Sg k) ∧ Satisfies (PB k) := by
  have hsB : Group.IsSolvable (Subgroup.normalizer (U k : Set SL₂)) := isSolvable_normalizer
  have hsB' : Group.IsSolvable (PB k) :=
    Group.isSolvable_of_surjective ((pr k).subgroupMap_surjective _)
  refine ⟨solvable_satisfies hHP h23 h3' h4568 _ (Group.isSolvable_of_comm fun p q => ?_),
    solvable_satisfies hHP h23 h3' h4568 _ hsB'⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_mul, mul_comm a b, QuotientGroup.mk_mul]

/-- **Four, five and eight points for `PSL₂(q)`, `q ≡ 1 (mod 12)`** (Section 4.5 for five and eight).
The quoted results, as hypotheses, are those of `solvable_satisfies`. -/
theorem projective_line_values
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    [Finite k] (hk : 12 ∣ Nat.card k - 1) : F 4 (SL₂ ⧸ Z₂) ∧ F 5 (SL₂ ⧸ Z₂) ∧ F 8 (SL₂ ⧸ Z₂) := by
  obtain ⟨hR, hB⟩ := dvd_card_projective (n := 6) hk
  obtain ⟨hRs, hBs⟩ := projective_solvable_satisfy hHP h23 h3' h4568 (k := k)
  have h2 : ∀ {n : ℕ}, 6 ∣ n → Even n := fun h => even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h)
  have h3 : ∀ {n : ℕ}, 6 ∣ n → 3 ∣ n := fun h => Dvd.dvd.trans (by norm_num) h
  obtain ⟨u5, u8⟩ := hRs.five_eight (h2 hR) (h3 hR)
  obtain ⟨b5, b8⟩ := hBs.five_eight (h2 hB) (h3 hB)
  exact ⟨F_of_subgroup_of_fills _ (hBs.four (h2 hB)) (projective_exterior_fills (hRs.four (h2 hR))),
    F_of_subgroup_of_fills _ b5 (projective_exterior_fills u5),
    F_of_subgroup_of_fills _ b8 (projective_exterior_fills u8)⟩

/-- The groups `PSL₂(q)` are simple for `q ≡ 1 (mod 12)`, by the theorem in Mathlib. -/
theorem projective_line_simple [Finite k] (hk : 12 ∣ Nat.card k - 1) : IsSimpleGroup (SL₂ ⧸ Z₂) := by
  refine Matrix.ProjectiveSpecialLinearGroup.rank_two_simple ?_
  have h1 : 1 < Nat.card k := Finite.one_lt_card
  obtain ⟨m, hm⟩ := hk
  omega

/-- **The groups `PSL₂(q)`, `q ≡ 1 (mod 24)`,** satisfy the conjecture: for `v ≥ 4` and `t ≥ 1` a design
exists exactly when the three conditions hold. These groups are simple (`projective_line_simple`). The
quoted results, as hypotheses, are those of `solvable_satisfies`. -/
theorem projective_line_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    [Finite k] (hk : 24 ∣ Nat.card k - 1) : Satisfies (SL₂ ⧸ Z₂) := by
  obtain ⟨hR, hB⟩ := dvd_card_projective (n := 12) hk
  obtain ⟨hRs, hBs⟩ := projective_solvable_satisfy hHP h23 h3' h4568 (k := k)
  obtain ⟨m, hm⟩ : 24 ∣ Nat.card kˣ := by rwa [Nat.card_units]
  obtain ⟨u4, u5, u6, u8⟩ := hRs.four_values hR
  obtain ⟨b4, b5, b6, b8⟩ := hBs.four_values hB
  -- a commutator of even order
  have hc : ¬ CyclicSylow2 (SL₂ ⧸ Z₂) := by
    intro hc
    obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
    have h1 := hc.odd_commutator (pr k (dg a)) (pr k wl)
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, dg_commutator] at h1
    obtain ⟨j, hj⟩ := h1
    have h2 := pow_orderOf_eq_one (pr k (dg (a * a)))
    rw [hj, ← map_pow] at h2
    have h3 : dg (a * a) ^ (2 * j + 1) = dg ((a * a) ^ (2 * j + 1)) := by
      have h4 := congrArg Subtype.val (map_pow (dgHom k) (a * a) (2 * j + 1))
      exact h4.symm
    have h4 := sq_of_dg_mem (h3 ▸ (QuotientGroup.eq_one_iff _).1 h2)
    have h5 : a ^ (4 * (2 * j + 1)) = 1 := by
      rw [← h4, ← pow_two, ← pow_two, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have h6 := orderOf_dvd_of_pow_eq_one h5
    rw [ha, hm] at h6
    obtain ⟨n, hn⟩ := h6
    have : 24 * m * n = 24 * (m * n) := by ring
    omega
  exact h4568 _ hc ((Dvd.dvd.trans (by norm_num) hB).trans (PB k).card_subgroup_dvd_card)
    (F_of_subgroup_of_fills _ b4 (projective_exterior_fills u4))
    (F_of_subgroup_of_fills _ b5 (projective_exterior_fills u5))
    (F_of_subgroup_of_fills _ b6 (projective_exterior_fills u6))
    (F_of_subgroup_of_fills _ b8 (projective_exterior_fills u8))

end HPT.Line

end
