-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.SylowTwo

/-! # Necessity of the three conditions (Theorem 1 and Section 2.1) -/

@[expose] public section

universe u

namespace HPT

/-- The three conditions of Theorem 1 for a group of order `n`. -/
def Admissible (n v t : ℕ) : Prop :=
  (Even (n * t) ∨ Odd v) ∧ (3 ∣ n * t ∨ v % 3 ≠ 2) ∧
    (n % 4 = 2 → Even t ∨ v % 4 = 0 ∨ v % 4 = 1)

section

variable {P : Type} [Fintype P] [DecidableEq P] {G : Type u} [Group G] [Fintype G] {κ : Type u}
  [Fintype κ] {S : κ → Finset P} {g : κ → P → G} {t : ℕ}

/-- Count the weights of the quotients leaving one point. -/
theorem count_at (hd : IsDesign S g t) (w : G → ℕ) (i : P) :
    ∑ r, (if i ∈ S r then ∑ j ∈ (S r).erase i, w (g r i * (g r j)⁻¹) else 0) =
      (Fintype.card P - 1) * (t * ∑ x, w x) := by
  classical
  have h1 : ∀ j ∈ Finset.univ.erase i, ∑ r, (if i ∈ S r ∧ j ∈ S r then
      w (g r i * (g r j)⁻¹) else 0) = t * ∑ x, w x := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h2 : ∀ r, (if i ∈ S r ∧ j ∈ S r then w (g r i * (g r j)⁻¹) else 0) =
        ∑ x, if i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = x then w x else 0 := by
      intro r
      by_cases h : i ∈ S r ∧ j ∈ S r
      · simp [h.1, h.2]
      · rw [ite_eq_right h, Finset.sum_eq_zero]
        intro x _
        exact ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩
    rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← hd i j hij x, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have h3 : ∀ r, (if i ∈ S r then ∑ j ∈ (S r).erase i, w (g r i * (g r j)⁻¹) else 0) =
      ∑ j ∈ Finset.univ.erase i, if i ∈ S r ∧ j ∈ S r then w (g r i * (g r j)⁻¹) else 0 := by
    intro r
    by_cases h : i ∈ S r
    · rw [ite_eq_left h]
      simp only [h, true_and]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp [and_comm]
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro j _
      exact ite_eq_right fun h' => h h'.1
  rw [Finset.sum_congr rfl fun r _ => h3 r, Finset.sum_comm, Finset.sum_congr rfl h1,
    Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- Count the weights of all quotients, row by row. -/
theorem count_all (hd : IsDesign S g t) (w : G → ℕ) :
    ∑ r, ∑ i ∈ S r, ∑ j ∈ (S r).erase i, w (g r i * (g r j)⁻¹) =
      Fintype.card P * ((Fintype.card P - 1) * (t * ∑ x, w x)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset P)) => count_at hd w i
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_comm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp

omit [Fintype P] [Fintype G] in
/-- In a row of three points an even number of pairs has its quotient outside a subgroup of index
two. -/
theorem four_dvd_row (O : Subgroup G) (hO : O.index = 2) [DecidablePred (· ∈ O)] {T : Finset P}
    (hT : T.card = 3) (l : P → G) :
    4 ∣ ∑ i ∈ T, ∑ j ∈ T.erase i, if l i * (l j)⁻¹ ∈ O then 0 else 1 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT
  have hm : ∀ x y, l x * (l y)⁻¹ ∈ O ↔ (l x ∈ O ↔ l y ∈ O) := by
    intro x y
    rw [Subgroup.mul_mem_iff_of_index_two hO, Subgroup.inv_mem_iff]
  have ea : ({a, b, c} : Finset P).erase a = {b, c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨hab.symm, by tauto⟩
      · exact ⟨hac.symm, by tauto⟩
  have eb : ({a, b, c} : Finset P).erase b = {a, c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨hab, by tauto⟩
      · exact ⟨hbc.symm, by tauto⟩
  have ec : ({a, b, c} : Finset P).erase c = {a, b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨hac, by tauto⟩
      · exact ⟨hbc, by tauto⟩
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ea, eb, ec,
    Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab]
  simp only [hm]
  by_cases h1 : l a ∈ O <;> by_cases h2 : l b ∈ O <;> by_cases h3 : l c ∈ O <;> simp [h1, h2, h3]

end

/-- **Necessity.** The parameters of a design of labelled triples satisfy the three conditions of
Theorem 1. This holds for every finite group and every number `v ≥ 1` of points. -/
theorem admissible_of_design {G : Type u} [Group G] [Finite G] {v t : ℕ} (hv : 1 ≤ v)
    (h : HasDesign (Fin v) G {3} t) : Admissible (Nat.card G) v t := by
  classical
  obtain ⟨κ, hκ, S, g, hS, hd⟩ := h
  have := Fintype.ofFinite G
  have := Fintype.ofFinite κ
  have hS3 : ∀ r, (S r).card = 3 := hS
  have hone : ∑ _x : G, 1 = Nat.card G := by simp
  obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
  -- rows through one point
  have h2 : 2 ∣ m * (t * Nat.card G) := by
    have h := count_at hd (fun _ => 1) 0
    rw [hone, Fintype.card_fin, Nat.add_sub_cancel] at h
    rw [← h]
    refine Finset.dvd_sum fun r _ => ?_
    by_cases hr : (0 : Fin (m + 1)) ∈ S r
    · rw [ite_eq_left hr, Finset.sum_const, Finset.card_erase_of_mem hr, hS3]
      exact ⟨1, rfl⟩
    · rw [ite_eq_right hr]
      exact dvd_zero 2
  -- all rows
  have h3 : 3 ∣ (m + 1) * (m * (t * Nat.card G)) := by
    have h := count_all hd fun _ => 1
    rw [hone, Fintype.card_fin, Nat.add_sub_cancel] at h
    rw [← h]
    refine Finset.dvd_sum fun r _ => ?_
    have h' : ∀ i ∈ S r, ∑ _j ∈ (S r).erase i, 1 = 2 := by
      intro i hi
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hS3]
      rfl
    rw [Finset.sum_congr rfl h', Finset.sum_const, hS3]
    exact ⟨2, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases (Nat.prime_two.dvd_mul).1 h2 with h | h
    · right
      obtain ⟨k, rfl⟩ := h
      exact ⟨k, rfl⟩
    · left
      rw [mul_comm]
      exact even_iff_two_dvd.2 h
  · rcases (Nat.prime_three.dvd_mul).1 h3 with h | h
    · right
      omega
    · rcases (Nat.prime_three.dvd_mul).1 h with h | h
      · right
        omega
      · left
        rwa [mul_comm]
  · intro hn
    -- the subgroup of index two
    have hcyc : CyclicSylow2 G := by
      let Q : Sylow 2 G := default
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 Q.isPGroup
      have hdv : 2 ^ k ∣ Nat.card G := hk ▸ Q.toSubgroup.card_subgroup_dvd_card
      have hk1 : k ≤ 1 := by
        by_contra hk1
        have : 2 ^ 2 ∣ Nat.card G := (pow_dvd_pow 2 (by omega)).trans hdv
        omega
      refine ⟨Q, ?_⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · have hs : Subsingleton Q := (Nat.card_eq_one_iff_unique.1 hk).1
        infer_instance
      · exact isCyclic_of_prime_card hk
    obtain ⟨O, hOn, -, hO, hpow⟩ := hcyc.oddCore
    have hp : IsPGroup 2 (G ⧸ O) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := hpow x
      exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hp
    have hc := O.card_eq_card_quotient_mul_card_subgroup
    obtain ⟨l, hl⟩ := hO
    have hk1 : k = 1 := by
      rw [hk, hl] at hc
      rcases k with _ | _ | k
      · rw [pow_zero] at hc
        omega
      · rfl
      · rw [pow_add, pow_add] at hc
        have : 4 ∣ Nat.card G := ⟨2 ^ k * (2 * l + 1), by rw [hc]; ring⟩
        omega
    have hi : O.index = 2 := by rw [Subgroup.index_eq_card, hk, hk1, pow_one]
    have hw : ∑ x : G, (if x ∈ O then 0 else 1) = 2 * l + 1 := by
      have e1 : ∑ x : G, (if x ∈ O then 1 else 0) = 2 * l + 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← hl,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
      have e2 : ∑ x : G, (if x ∈ O then 0 else 1) + ∑ x : G, (if x ∈ O then 1 else 0) =
          Nat.card G := by
        rw [← Finset.sum_add_distrib, ← hone]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ O <;> simp [hx]
      rw [hk, hk1, hl] at hc
      omega
    have h4 : 4 ∣ (m + 1) * (m * (t * (2 * l + 1))) := by
      have h := count_all hd fun x => if x ∈ O then 0 else 1
      rw [hw, Fintype.card_fin, Nat.add_sub_cancel] at h
      rw [← h]
      exact Finset.dvd_sum fun r _ => four_dvd_row O hi (hS3 r) (g r)
    by_cases ht : Even t
    · exact Or.inl ht
    right
    rw [Nat.not_even_iff_odd] at ht
    have hco : Nat.Coprime 4 (t * (2 * l + 1)) := by
      have : Odd (t * (2 * l + 1)) := ht.mul ⟨l, rfl⟩
      exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 this)
    rw [← mul_assoc] at h4
    have h5 := hco.dvd_of_dvd_mul_right h4
    have h6 : (m + 1) * m % 4 = 0 := Nat.mod_eq_zero_of_dvd h5
    rw [Nat.mul_mod, Nat.add_mod] at h6
    have h7 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h8 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    generalize m % 4 = c at *
    interval_cases c <;> simp_all

end HPT

end
