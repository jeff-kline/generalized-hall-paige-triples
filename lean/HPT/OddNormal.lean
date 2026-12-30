-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Necessity
public import HPT.Hyperplane
public import HPT.OddPrime
public import HPT.JointReduction
public import Mathlib.GroupTheory.SchurZassenhaus

/-! # A least failure has no odd normal subgroup (Lemma 11, Section 2.4)

The theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

namespace HPT

/-- `G` satisfies the conjecture: every admissible pair `(v, t)` with `v ≥ 4` and `t ≥ 1` has a design
of labelled triples (Section 2.1). -/
def Satisfies (G : Type u) [Group G] : Prop :=
  ∀ v t, 4 ≤ v → 1 ≤ t → Admissible (Nat.card G) v t → HasDesign (Fin v) G {3} t

/-- Under the conclusion for `G`, the three conditions are necessary and sufficient. -/
theorem Satisfies.iff {G : Type u} [Group G] [Finite G] (h : Satisfies G) {v t : ℕ} (hv : 4 ≤ v)
    (ht : 1 ≤ t) : HasDesign (Fin v) G {3} t ↔ Admissible (Nat.card G) v t :=
  ⟨admissible_of_design (by omega), h v t hv ht⟩

theorem admissible_odd_mul {n m v t : ℕ} (hm : Odd m) (h : Admissible (n * m) v t) (h3 : 3 ∣ n) :
    Admissible n v t := by
  obtain ⟨h1, -, h4⟩ := h
  refine ⟨?_, Or.inl (h3.mul_right t), fun hn => h4 ?_⟩
  · refine h1.imp_left fun h => ?_
    rw [mul_right_comm, Nat.even_mul] at h
    exact h.resolve_right (Nat.not_even_iff_odd.2 hm)
  · obtain ⟨k, rfl⟩ := hm
    have : n * (2 * k + 1) = 2 * (n * k) + n := by ring
    obtain ⟨l, rfl⟩ : 2 ∣ n := by omega
    have : 2 * l * (2 * k + 1) = 4 * (l * k) + 2 * l := by ring
    omega

theorem admissible_three_mul {n m v t : ℕ} (hm : Odd m) (h : Admissible (n * m) v t) :
    Admissible n v (3 * t) := by
  obtain ⟨h1, -, h4⟩ := h
  refine ⟨?_, Or.inl ⟨n * t, by ring⟩, fun hn => ?_⟩
  · refine h1.imp_left fun h => ?_
    rw [mul_right_comm, Nat.even_mul] at h
    have := h.resolve_right (Nat.not_even_iff_odd.2 hm)
    rw [show n * (3 * t) = 3 * (n * t) by ring]
    exact this.mul_left 3
  · refine (h4 ?_).imp_left fun h => h.mul_left 3
    obtain ⟨k, rfl⟩ := hm
    obtain ⟨l, rfl⟩ : 2 ∣ n := by omega
    have : 2 * l * (2 * k + 1) = 4 * (l * k) + 2 * l := by ring
    omega

section

variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
/-- The values used below: `F_5` and `F_8` at order divisible by six. -/
theorem Satisfies.five_eight (h : Satisfies G) (h2 : Even (Nat.card G)) (h3 : 3 ∣ Nat.card G) :
    F 5 G ∧ F 8 G :=
  ⟨h 5 1 (by norm_num) le_rfl ⟨Or.inr (by decide), Or.inl (h3.mul_right 1), fun _ => by simp⟩,
    h 8 1 (by norm_num) le_rfl ⟨Or.inl (h2.mul_right 1), Or.inl (h3.mul_right 1), fun _ => by simp⟩⟩

omit [Finite G] in
theorem Satisfies.four (h : Satisfies G) (h2 : Even (Nat.card G)) : F 4 G :=
  h 4 1 le_rfl le_rfl ⟨Or.inl (h2.mul_right 1), Or.inr (by decide), fun _ => by simp⟩

/-- A nontrivial normal subgroup of odd order contains a nontrivial normal subgroup of the whole
group that is abelian of exponent three, if every such subgroup has order divisible by three. -/
theorem exists_elementary (N : Subgroup G) (hN : N.Normal) (hb : N ≠ ⊥)
    (hsol : Group.IsSolvable N) (hq : ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → 3 ∣ Nat.card M) :
    ∃ A : Subgroup G, A.Normal ∧ A ≤ N ∧ A ≠ ⊥ ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∀ a ∈ A, a ^ 3 = 1 := by
  have hex : ∃ n, ∃ A : Subgroup G, (A.Normal ∧ A ≤ N ∧ A ≠ ⊥) ∧ Nat.card A = n :=
    ⟨_, N, ⟨hN, le_rfl, hb⟩, rfl⟩
  classical
  obtain ⟨A, ⟨hA, hAN, hAb⟩, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ M : Subgroup G, M.Normal → M ≤ A → M ≠ ⊥ → M = A := by
    intro M hM hMA hMb
    refine Subgroup.eq_of_le_of_card_ge hMA ?_
    rw [hcard]
    exact Nat.find_min' hex ⟨M, ⟨hM, hMA.trans hAN, hMb⟩, rfl⟩
  have hAs : Group.IsSolvable A :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hAN)
  have hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    have hAn : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).2 hAb
    have hlt : ⁅A, A⁆ ≠ A := by
      intro h
      have h1 : commutator A < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial _
      refine h1.ne ?_
      have h2 : (commutator A).map A.subtype = ⁅A, A⁆ := by
        rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, A.range_subtype]
      apply Subgroup.map_injective A.subtype_injective
      rw [h2, h, ← MonoidHom.range_eq_map, A.range_subtype]
    have h0 : ⁅A, A⁆ = ⊥ := by
      by_contra h
      exact hlt (hmin _ inferInstance (Subgroup.commutator_le_left A A) h)
    intro a ha b hb
    have h1 := Subgroup.commutator_mem_commutator ha hb
    rw [h0, Subgroup.mem_bot, commutatorElement_def] at h1
    calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
      _ = b * a := by rw [h1, one_mul]
  refine ⟨A, hA, hAN, hAb, hcomm, ?_⟩
  let E : Subgroup G :=
    { carrier := {a | a ∈ A ∧ a ^ 3 = 1}
      one_mem' := ⟨A.one_mem, one_pow 3⟩
      mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hcomm a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hE : E.Normal := ⟨fun a ha g => ⟨hA.conj_mem a ha.1 g, by rw [conj_pow, ha.2]; group⟩⟩
  have hEb : E ≠ ⊥ := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 3 (hq A hA hAN hAb)
    intro h
    have h1 : (a : G) ∈ E := ⟨a.2, by
      have := pow_orderOf_eq_one a
      rw [ha] at this
      exact congrArg Subtype.val this⟩
    rw [h, Subgroup.mem_bot] at h1
    rw [show a = 1 from Subtype.ext h1, orderOf_one] at ha
    exact absurd ha (by decide)
  have hEA := hmin E hE (fun a ha => ha.1) hEb
  intro a ha
  rw [← hEA] at ha
  exact ha.2

/-- A group of automorphisms of order prime to three of an elementary abelian group of order three or
nine is a 2-group. -/
theorem two_group_of_aut {A : Type u} [Group A] {d : ℕ} (hd : d ≤ 2) (hA : Nat.card A = 3 ^ d)
    (Γ : Subgroup (MulAut A)) [Finite Γ] (h3 : ¬ 3 ∣ Nat.card Γ) : ∃ a, Nat.card Γ = 2 ^ a := by
  have hAfin : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; positivity)
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {p} hp hpd => ?_⟩
  by_contra hp2
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact h3 hpd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p hpd
  let P : Subgroup (MulAut A) := Subgroup.zpowers σ.1
  have hσ' : orderOf σ.1 = p := by rw [Subgroup.orderOf_coe, hσ]
  have hP : IsPGroup p P := IsPGroup.of_card (n := 1) (by
    rw [pow_one, Nat.card_zpowers, hσ'])
  let Fx : Subgroup A :=
    { carrier := {a | σ.1 a = a}
      one_mem' := map_one _
      mul_mem' := fun {a b} ha hb => by
        change σ.1 (a * b) = a * b
        rw [map_mul, show σ.1 a = a from ha, show σ.1 b = b from hb]
      inv_mem' := fun {a} ha => by
        change σ.1 a⁻¹ = a⁻¹
        rw [map_inv, show σ.1 a = a from ha] }
  have hfix : Nat.card (MulAction.fixedPoints P A) = Nat.card Fx := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    constructor
    · intro h
      exact h ⟨σ.1, Subgroup.mem_zpowers _⟩
    · rintro h ⟨τ, k, rfl⟩
      have h1 : σ.1 ∈ MulAction.stabilizer (MulAut A) a := h
      exact (MulAction.stabilizer (MulAut A) a).zpow_mem h1 k
  have hmod := hP.card_modEq_card_fixedPoints A
  rw [hfix, hA] at hmod
  obtain ⟨j, hj, hjc⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (hA ▸ Fx.card_subgroup_dvd_card)
  rw [hjc] at hmod
  have hdvd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by norm_num) hj)).1 hmod.symm
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by decide)
    omega
  have hjd : j = d := by
    by_contra hne
    have hcase : (3 ^ d - 3 ^ j = 2 ∨ 3 ^ d - 3 ^ j = 6) ∨ 3 ^ d - 3 ^ j = 8 := by
      interval_cases d <;> interval_cases j <;> simp_all
    rcases hcase with (h | h) | h <;> rw [h] at hdvd
    · have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · have h1 := (hp.dvd_mul (m := 2) (n := 3)).1 hdvd
      rcases h1 with h1 | h1 <;> have := Nat.le_of_dvd (by norm_num) h1 <;> omega
    · have h1 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hdvd)
      have := Nat.le_of_dvd (by norm_num) h1
      omega
  have htop : Fx = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hjc, hjd, hA])
  have h1 : σ.1 = 1 := by
    ext a
    have : a ∈ Fx := htop ▸ trivial
    exact this
  rw [h1, orderOf_one] at hσ'
  exact hp.one_lt.ne hσ'

/-- Quotients of odd prime order do not occur in a least failure: the numerical form. -/
theorem five_eight_of_index_three
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hG : ¬ CyclicSylow2 G) (M : Subgroup G) [M.Normal] (hM : M.index = 3) (h : Satisfies M) :
    F 5 G ∧ F 8 G := by
  have hc : ¬ CyclicSylow2 M := fun h => hG (cyclicSylow2_of_index M (by rw [hM]; decide) h)
  exact odd_prime_quotient M (by rw [hM]; exact Nat.prime_three) (by rw [hM]; decide)
    (F_three (hHP M hc)) (h.four (even_of_not_cyclicSylow2 hc)) fun h => absurd hM h

end

/-- **No odd normal subgroup.** Let `G` be a finite group of order divisible by three that does not
satisfy the conjecture, while its proper quotients and proper normal subgroups do, and suppose `G` has
its four- and six-point designs. Then `G` has no nontrivial normal subgroup of odd order, its Sylow
2-subgroups are not cyclic, and `F_5(G)` or `F_8(G)` fails.

Quoted results, as hypotheses: `hHP` is the Hall--Paige theorem, `hFT` the odd order theorem for
normal subgroups of `G`, `h23` the
known case of groups of order `2 ^ a * 3 ^ b`, and `h4568` the reduction to `v = 4, 5, 6, 8`. -/
theorem no_odd_normal
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (G : Type u) [Group G] [Finite G]
    (hFT : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → Group.IsSolvable N)
    (h3 : 3 ∣ Nat.card G) (h46 : FourSix G)
    (hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N))
    (hn : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N) (hG : ¬ Satisfies G) :
    (∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥) ∧ ¬ CyclicSylow2 G ∧
      ¬ (F 5 G ∧ F 8 G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfin : ¬ CyclicSylow2 G → ¬ (F 5 G ∧ F 8 G) := fun hc h =>
    hG (h4568 G hc h3 (h46.1 (even_of_not_cyclicSylow2 hc)) h.1 (h46.2 hc) h.2)
  -- an odd normal subgroup leaves a quotient of order prime to three
  have hstep : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N ≠ ⊥ → ¬ 3 ∣ N.index := by
    intro N hN ho hb h
    refine hG fun v t hv ht hadm => ?_
    have hc := N.card_eq_card_quotient_mul_card_subgroup
    rw [hc] at hadm
    rw [Subgroup.index_eq_card] at h
    exact lift_triples N (hasCompleteMapping_of_odd ho)
      (hq N hN hb v t hv ht (admissible_odd_mul ho hadm h))
  have hodd : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥ := by
    intro N hN ho
    by_contra hb
    obtain ⟨A, hA, hAN, hAb, hAc, hA3⟩ := exists_elementary N hN hb (hFT N hN ho)
      fun M hM hMN hMb => by
        have h := h3
        rw [← M.card_mul_index] at h
        exact (Nat.prime_three.dvd_mul.1 h).resolve_right
          (hstep M hM (ho.of_dvd_nat (Subgroup.card_dvd_of_le hMN)) hMb)
    have hAo : Odd (Nat.card A) := ho.of_dvd_nat (Subgroup.card_dvd_of_le hAN)
    have hAi : ¬ 3 ∣ A.index := hstep A hA hAo hAb
    obtain ⟨d, hd⟩ : ∃ d, Nat.card A = 3 ^ d := by
      have : IsPGroup 3 A := fun a => ⟨1, Subtype.ext (by
        rw [pow_one]
        exact hA3 a a.2)⟩
      exact IsPGroup.iff_card.1 this
    by_cases hd3 : 3 ≤ d
    · refine hG fun v t hv ht hadm => ?_
      have hc := A.card_eq_card_quotient_mul_card_subgroup
      rw [hc] at hadm
      exact hyperplane A hAc hA3 hd hd3
        (hq A hA hAb v (3 * t) hv (by omega) (admissible_three_mul hAo hadm))
    -- the centralizer of `A`
    let φ : G →* MulAut A := MulAut.conjNormal
    have hAut : Finite (MulAut A) := inferInstance
    have hker : ∀ x, x ∈ φ.ker ↔ ∀ a ∈ A, x * a = a * x := by
      intro x
      rw [MonoidHom.mem_ker]
      constructor
      · intro h a ha
        have h1 : ((φ x ⟨a, ha⟩ : A) : G) = x * a * x⁻¹ := MulAut.conjNormal_apply x ⟨a, ha⟩
        rw [h, MulAut.one_apply] at h1
        exact (eq_mul_inv_iff_mul_eq.1 h1).symm
      · intro h
        ext a
        have h1 : ((φ x a : A) : G) = x * a * x⁻¹ := MulAut.conjNormal_apply x a
        rw [h1, h a a.2, mul_inv_cancel_right, MulAut.one_apply]
    have hAk : A ≤ φ.ker := fun a ha => (hker a).2 fun b hb => hAc a ha b hb
    have hki : ¬ 3 ∣ φ.ker.index := fun h => hAi (h.trans (Subgroup.index_dvd_of_le hAk))
    obtain ⟨a, ha⟩ := two_group_of_aut (by omega) hd φ.range (by rwa [← Subgroup.index_ker])
    rw [← Subgroup.index_ker] at ha
    -- the complement of `A` in its centralizer
    let A' : Subgroup φ.ker := A.subgroupOf φ.ker
    have hA'c : Nat.card A' = 3 ^ d := by
      rw [← hd]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAk).toEquiv
    have hA'i : ¬ 3 ∣ A'.index := fun h => hAi (h.trans ⟨_, (Subgroup.relIndex_mul_index hAk).symm⟩)
    have hco : Nat.Coprime (Nat.card A') A'.index := by
      rw [hA'c]
      exact Nat.Coprime.pow_left d ((Nat.prime_three.coprime_iff_not_dvd).2 hA'i)
    obtain ⟨K', hK'⟩ := Subgroup.exists_right_complement'_of_coprime hco
    have hK'c : Nat.card K' = A'.index := (hK'.symm.index_eq_card).symm
    let K : Subgroup G := K'.map φ.ker.subtype
    have hKc : Nat.card K = A'.index := by
      rw [← hK'c]
      exact (Nat.card_congr (K'.equivMapOfInjective _ φ.ker.subtype_injective).toEquiv).symm
    have hKmem : ∀ x, x ∈ K ↔ x ∈ φ.ker ∧ x ^ A'.index = 1 := by
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.2, ?_⟩
        have h1 : (⟨y, hy⟩ : K') ^ Nat.card K' = 1 := pow_card_eq_one'
        rw [hK'c] at h1
        have h2 : y ^ A'.index = 1 := congrArg Subtype.val h1
        exact congrArg Subtype.val h2
      · rintro ⟨hx, hx1⟩
        obtain ⟨⟨b, k⟩, hbk⟩ := hK'.2 ⟨x, hx⟩
        have hbk : (b : φ.ker) * (k : φ.ker) = ⟨x, hx⟩ := hbk
        have hbA : ((b : φ.ker) : G) ∈ A := b.2
        have hcomm : Commute (b : φ.ker) (k : φ.ker) :=
          Subtype.ext ((hker _).1 (k : φ.ker).2 _ hbA).symm
        have h1 : (b : φ.ker) ^ A'.index = 1 := by
          have h2 : ((b : φ.ker) * (k : φ.ker)) ^ A'.index = 1 := by
            rw [hbk]
            exact Subtype.ext hx1
          rw [hcomm.mul_pow] at h2
          have h3 : (k : K') ^ Nat.card K' = 1 := pow_card_eq_one'
          rw [hK'c] at h3
          rwa [show (k : φ.ker) ^ A'.index = 1 from congrArg Subtype.val h3, mul_one] at h2
        have h2 : (b : φ.ker) ^ 3 = 1 := Subtype.ext (hA3 _ hbA)
        have h4 : (b : φ.ker) = 1 := by
          rw [← orderOf_eq_one_iff]
          exact Nat.eq_one_of_dvd_coprimes ((Nat.prime_three.coprime_iff_not_dvd).2 hA'i)
            (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1)
        rw [h4, one_mul] at hbk
        exact ⟨k, k.2, congrArg Subtype.val hbk⟩
    have hKn : K.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rw [hKmem] at hx ⊢
      refine ⟨(inferInstance : φ.ker.Normal).conj_mem x hx.1 g, ?_⟩
      rw [conj_pow, hx.2]
      group
    have hcardG : Nat.card G = 2 ^ a * 3 ^ d * Nat.card K := by
      rw [← φ.ker.index_mul_card, ha, ← A'.card_mul_index, hA'c, hKc, mul_assoc]
    have hK3 : ¬ 3 ∣ Nat.card K := by rwa [hKc]
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hd
      exact hAb ((Subgroup.card_eq_one).1 hd)
    have hKi : K.index = 2 ^ a * 3 ^ d := by
      have h1 := K.index_mul_card
      rw [hcardG] at h1
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
    have h3i : 3 ∣ K.index := by
      rw [hKi]
      exact (dvd_pow_self 3 hd0).mul_left _
    by_cases hKcyc : CyclicSylow2 K
    · -- then `G` has order `2 ^ a * 3 ^ b`
      obtain ⟨O, hOn, hOK, hO, hpow⟩ := hKcyc.oddCore_map
      have hOb : O = ⊥ := by
        by_contra hOb
        refine hstep O hOn hO hOb (h3i.trans (Subgroup.index_dvd_of_le hOK))
      have hK2 : IsPGroup 2 K := by
        intro x
        obtain ⟨k, hk⟩ := hpow x x.2
        rw [hOb, Subgroup.mem_bot] at hk
        exact ⟨k, Subtype.ext hk⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hK2
      exact hG (h23 G ⟨a + b, d, by rw [hcardG, hb, pow_add]; ring⟩)
    have hGc : ¬ CyclicSylow2 G := fun h => hKcyc (by
      let P : Sylow 2 K := default
      exact ⟨P, h.isCyclic P.isPGroup (K.subtype.comp P.toSubgroup.subtype)
        (K.subtype_injective.comp P.toSubgroup.subtype_injective)⟩)
    have hKb : K ≠ ⊥ := by
      intro h
      have h1 := even_of_not_cyclicSylow2 hKcyc
      rw [h, Subgroup.card_bot] at h1
      exact absurd h1 (by decide)
    refine hfin hGc ?_
    by_cases ha0 : a = 0
    · -- a quotient of order three
      have hi : K.index = 3 ^ d := by rw [hKi, ha0, pow_zero, one_mul]
      have hp3 : IsPGroup 3 (G ⧸ K) := IsPGroup.of_card (n := d) (by
        rw [← Subgroup.index_eq_card, hi])
      have hnil : Group.IsNilpotent (G ⧸ K) := hp3.isNilpotent
      have hKt : K ≠ ⊤ := by
        intro h
        rw [h, Subgroup.index_top] at h3i
        exact absurd h3i (by decide)
      obtain ⟨M, hM, hMp, hKM⟩ := exists_prime_index_le K hKt
      have hM3 : M.index = 3 := by
        have h1 := Subgroup.index_dvd_of_le hKM
        rw [hi] at h1
        exact (Nat.prime_dvd_prime_iff_eq hMp Nat.prime_three).1 (hMp.dvd_of_dvd_pow h1)
      refine five_eight_of_index_three hHP hGc M hM3 (hn M hM fun h => ?_)
      rw [h, Subgroup.index_top] at hM3
      exact absurd hM3 (by decide)
    · have hs := hq K hKn hKb
      have h2 : Even (Nat.card (G ⧸ K)) := by
        rw [← Subgroup.index_eq_card, hKi, even_iff_two_dvd]
        exact (dvd_pow_self 2 ha0).mul_right _
      obtain ⟨h5, h8⟩ := hs.five_eight h2 (by rwa [← Subgroup.index_eq_card])
      exact ⟨lift_triples K (hHP K hKcyc) h5, lift_triples K (hHP K hKcyc) h8⟩
  have hcyc : ¬ CyclicSylow2 G := by
    intro hc
    obtain ⟨O, hOn, -, hO, hpow⟩ := hc.oddCore
    have hOb := hodd O hOn hO
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    obtain ⟨k, hk⟩ := hpow x
    rw [hOb, Subgroup.mem_bot] at hk
    have h1 := orderOf_dvd_of_pow_eq_one hk
    rw [hx] at h1
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
      (Nat.prime_three.dvd_of_dvd_pow h1)
    exact absurd this (by decide)
  exact ⟨hodd, hcyc, hfin hcyc⟩

end HPT

end
