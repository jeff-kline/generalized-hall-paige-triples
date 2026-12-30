-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.OddNormal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Every finite solvable group satisfies the conjecture (Corollary 14, Section 2.5)

The theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

namespace HPT

/-- The four- and six-point designs for solvable groups, by induction on a quotient of prime order. -/
theorem fourSix_of_solvable
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h2 : ∀ (H : Type u) [Group H] [Finite H], IsPGroup 2 H → FourSix H)
    (G : Type u) [Group G] [Finite G] (hG : Group.IsSolvable G) : FourSix G := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  by_cases hc : CyclicSylow2 G
  · obtain ⟨O, hOn, -, hO, hpow⟩ := hc.oddCore
    exact lift_two_group h2 O hO hpow
  have hbt : (⊥ : Subgroup G) ≠ ⊤ := by
    intro h
    have h1 := even_of_not_cyclicSylow2 hc
    rw [← Subgroup.card_top, ← h, Subgroup.card_bot] at h1
    exact absurd h1 (by decide)
  obtain ⟨N, hN, hi⟩ := exists_prime_index (⊥ : Subgroup G) hbt
  refine fourSix_of_prime_index hHP h2 hc N hi (ih _ ?_ N inferInstance rfl)
  rw [← N.card_mul_index]
  exact lt_mul_of_one_lt_right Nat.card_pos hi.one_lt

/-- A group whose order is not divisible by four has cyclic Sylow 2-subgroups. -/
theorem four_dvd_of_not_cyclicSylow2 {G : Type u} [Group G] [Finite G] (h : ¬ CyclicSylow2 G) :
    4 ∣ Nat.card G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup
  have hd : 2 ^ k ∣ Nat.card G := hk ▸ P.toSubgroup.card_subgroup_dvd_card
  by_contra h4
  refine h ⟨P, ?_⟩
  have hk2 : k < 2 := by
    by_contra hk2
    exact h4 ((pow_dvd_pow 2 (not_lt.1 hk2)).trans hd)
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.1 (by rw [hk, pow_zero])).1
    infer_instance
  · exact isCyclic_of_prime_card (p := 2) (by rw [hk, pow_one])

/-- The known case of groups of order `2 ^ a * 3 ^ b` contains that of 2-groups. -/
theorem fourSix_of_two_group
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (H : Type u) [Group H] [Finite H] (hH : IsPGroup 2 H) : FourSix H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hH
  have hs := h23 H ⟨a, 0, by rw [ha, pow_zero, mul_one]⟩
  refine ⟨fun he => hs.four he, fun hc => ?_⟩
  refine hs 6 1 (by norm_num) le_rfl ⟨Or.inl ((even_of_not_cyclicSylow2 hc).mul_right 1),
    Or.inr (by decide), fun h => ?_⟩
  have := four_dvd_of_not_cyclicSylow2 hc
  omega

/-- Let `D` be a cyclic normal 2-subgroup and let `A` be a nontrivial normal subgroup of `G ⧸ D`,
abelian of exponent three. Then `G` has a nontrivial normal subgroup of odd order. -/
theorem exists_odd_normal {G : Type u} [Group G] [Finite G] (D : Subgroup G) [D.Normal]
    [IsCyclic D] (hD : IsPGroup 2 D) (A : Subgroup (G ⧸ D)) (hA : A.Normal) (hAb : A ≠ ⊥)
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA3 : ∀ a ∈ A, a ^ 3 = 1) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ N ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hD
  let E : Subgroup G := A.comap (QuotientGroup.mk' D)
  have hEm : ∀ x, x ∈ E ↔ (x : G ⧸ D) ∈ A := fun x => Iff.rfl
  have hcube : ∀ x ∈ E, x ^ 3 ∈ D := by
    intro x hx
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact hA3 _ hx
  have hDab : ∀ c ∈ D, ∀ d ∈ D, c * d = d * c := by
    intro c hc d hd
    let _ : CommGroup D := IsCyclic.commGroup
    exact congrArg Subtype.val (mul_comm (⟨c, hc⟩ : D) ⟨d, hd⟩)
  have h32 : ∀ j, Nat.Coprime 3 (2 ^ j) := fun j => Nat.Coprime.pow_right j (by decide)
  -- `D` is central in `E`
  have hcen : ∀ x ∈ E, ∀ d ∈ D, x * d = d * x := by
    intro x hx d hd
    let σ : MulAut D := MulAut.conjNormal x
    have h1 : σ ^ 3 = 1 := by
      change (MulAut.conjNormal x : MulAut D) ^ 3 = 1
      rw [← map_pow]
      ext e
      rw [MulAut.conjNormal_apply, MulAut.one_apply, hDab _ (hcube x hx) e e.2, mul_inv_cancel_right]
    have h2 : orderOf σ ∣ Nat.totient (2 ^ k) := by
      rw [← hk, ← IsCyclic.card_mulAut]
      exact orderOf_dvd_natCard σ
    have h3 : Nat.Coprime 3 (Nat.totient (2 ^ k)) := by
      rcases k with _ | k
      · decide
      · rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 from rfl, mul_one]
        exact h32 k
    have h4 : σ = 1 := orderOf_eq_one_iff.1
      (Nat.eq_one_of_dvd_coprimes h3 (orderOf_dvd_of_pow_eq_one h1) h2)
    have h5 : ((σ ⟨d, hd⟩ : D) : G) = x * d * x⁻¹ := MulAut.conjNormal_apply x ⟨d, hd⟩
    rw [h4, MulAut.one_apply] at h5
    exact (eq_mul_inv_iff_mul_eq.1 h5).symm
  -- `E` is abelian
  have hEab : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := by
    intro x hx y hy
    let c := x * y * x⁻¹ * y⁻¹
    have hc : c ∈ D := by
      rw [← QuotientGroup.eq_one_iff]
      change (x : G ⧸ D) * y * (x : G ⧸ D)⁻¹ * (y : G ⧸ D)⁻¹ = 1
      have h : (x : G ⧸ D) * y = y * x := hAc _ hx _ hy
      rw [h]
      group
    have h1 : x * y * x⁻¹ = c * y := by
      change _ = x * y * x⁻¹ * y⁻¹ * y
      group
    have h2 : c ^ 3 = 1 := by
      have h3 : (x * y * x⁻¹) ^ 3 = y ^ 3 := by
        rw [conj_pow, hcen x hx _ (hcube y hy), mul_inv_cancel_right]
      rw [h1, (show Commute c y from (hcen y hy c hc).symm).mul_pow] at h3
      exact mul_eq_right.1 h3
    have h4 : c ^ 2 ^ k = 1 := by
      have : (⟨c, hc⟩ : D) ^ Nat.card D = 1 := pow_card_eq_one'
      rw [hk] at this
      exact congrArg Subtype.val this
    have h5 : c = 1 := orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (h32 k)
      (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h4))
    rw [h5, one_mul] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  let T : Subgroup G :=
    { carrier := {a | a ∈ E ∧ a ^ 3 = 1}
      one_mem' := ⟨E.one_mem, one_pow 3⟩
      mul_mem' := fun {a b} ha hb => ⟨E.mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hEab a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨E.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hEn : E.Normal := inferInstance
  refine ⟨T, ⟨fun a ha g => ⟨hEn.conj_mem a ha.1 g, by rw [conj_pow, ha.2]; group⟩⟩, ?_, ?_⟩
  · have hT : IsPGroup 3 T := fun a => ⟨1, Subtype.ext (by
      rw [pow_one]
      exact a.2.2)⟩
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hT
    rw [hj]
    exact Odd.pow (by decide)
  · intro hTb
    obtain ⟨a, ha, ha1⟩ := A.ne_bot_iff_exists_ne_one.1 hAb |>.elim fun a h =>
      (⟨a, a.2, fun h' => h (Subtype.ext h')⟩ : ∃ a, a ∈ A ∧ a ≠ 1)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    have h1 : x ^ 2 ^ k ∈ T := by
      refine ⟨E.pow_mem ha _, ?_⟩
      have : (⟨x ^ 3, hcube x ha⟩ : D) ^ Nat.card D = 1 := pow_card_eq_one'
      rw [hk] at this
      rw [← pow_mul, mul_comm, pow_mul]
      exact congrArg Subtype.val this
    rw [hTb, Subgroup.mem_bot] at h1
    have h2 : (x : G ⧸ D) ^ 2 ^ k = 1 := by
      rw [← QuotientGroup.mk_pow, h1, QuotientGroup.mk_one]
    exact ha1 (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (h32 k)
      (orderOf_dvd_of_pow_eq_one (hA3 _ ha)) (orderOf_dvd_of_pow_eq_one h2)))

/-- **A least failure.** Let `G` be a finite group of order divisible by three that does not satisfy the
conjecture, while its proper quotients and proper normal subgroups do, and suppose `G` has its four- and
six-point designs. Then `G` has no nontrivial normal subgroup of odd order and no cyclic Sylow
2-subgroup; a normal subgroup whose Sylow 2-subgroups are not cyclic has index prime to three; a proper
normal subgroup has even index; and there is a normal cyclic 2-subgroup `D` such that every nontrivial
normal subgroup of `G ⧸ D` has order divisible by three and is not solvable. These are the first
steps of Proposition 13. The quoted results are those of `no_odd_normal`. -/
theorem least_failure
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (G : Type u) [Group G] [Finite G] (h3 : 3 ∣ Nat.card G) (h46 : FourSix G)
    (hsol : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → Group.IsSolvable N)
    (hsol' : ∀ N : Subgroup G, ∀ _ : N.Normal, Odd (Nat.card (G ⧸ N)) → Group.IsSolvable (G ⧸ N))
    (hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N))
    (hn : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N) (hS : ¬ Satisfies G) :
    (∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥) ∧ ¬ CyclicSylow2 G ∧ ¬ (F 5 G ∧ F 8 G) ∧
      (∀ M : Subgroup G, M.Normal → ¬ CyclicSylow2 M → ¬ 3 ∣ M.index) ∧
      (∀ M : Subgroup G, M.Normal → M ≠ ⊤ → Even M.index) ∧
      ∃ (D : Subgroup G) (_ : D.Normal), IsCyclic D ∧ IsPGroup 2 D ∧ 3 ∣ D.index ∧
        (∀ M : Subgroup (G ⧸ D), M.Normal → M ≠ ⊥ → 3 ∣ Nat.card M) ∧
        ∀ M : Subgroup (G ⧸ D), M.Normal → M ≠ ⊥ → ¬ Group.IsSolvable M := by
  obtain ⟨hodd, hcyc, h58⟩ := no_odd_normal hHP h23 h4568 G hsol h3 h46 hq hn hS
  -- there is no quotient of odd prime order
  have hno : ∀ M : Subgroup G, M.Normal → M.index.Prime → M.index = 2 := by
    intro M hM hp
    by_contra hne
    have hc : ¬ CyclicSylow2 M := fun h => hcyc (cyclicSylow2_of_index M (hp.odd_of_ne_two hne) h)
    have hMt : M ≠ ⊤ := by
      intro h
      rw [h, Subgroup.index_top] at hp
      exact Nat.not_prime_one hp
    have hMs := hn M hM hMt
    have hev := even_of_not_cyclicSylow2 hc
    refine h58 (odd_prime_quotient M hp hne (F_three (hHP M hc)) (hMs.four hev) fun h =>
      hMs.five_eight hev ?_)
    have h1 := h3
    rw [← M.card_mul_index] at h1
    exact (Nat.prime_three.dvd_mul.1 h1).resolve_right fun h' =>
      h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h').symm
  -- a proper normal subgroup has even index
  have hev : ∀ M : Subgroup G, M.Normal → M ≠ ⊤ → Even M.index := by
    intro M hM hMt
    by_contra ho
    have hMs := hsol' M hM (by rw [← Subgroup.index_eq_card]; exact Nat.not_even_iff_odd.1 ho)
    obtain ⟨N, hN, hp, hMN⟩ := exists_prime_index_le M hMt
    refine ho ?_
    rw [even_iff_two_dvd, ← hno N hN hp]
    exact Subgroup.index_dvd_of_le hMN
  -- the designs lift from a quotient of order divisible by three
  have hlift : ∀ M : Subgroup G, M.Normal → ¬ CyclicSylow2 M → ¬ 3 ∣ M.index := by
    intro M hM hc hMi
    have hMt : M ≠ ⊤ := by
      intro h
      rw [h, Subgroup.index_top] at hMi
      exact absurd hMi (by decide)
    have hMb : M ≠ ⊥ := by
      intro h
      have h1 := even_of_not_cyclicSylow2 hc
      rw [h, Subgroup.card_bot] at h1
      exact absurd h1 (by decide)
    have h1 := hev M hM hMt
    rw [Subgroup.index_eq_card] at h1 hMi
    obtain ⟨h5, h8⟩ := (hq M hM hMb).five_eight h1 hMi
    exact h58 ⟨lift_triples M (hHP M hc) h5, lift_triples M (hHP M hc) h8⟩
  -- the largest normal subgroup of order prime to three is a cyclic 2-group
  obtain ⟨D, ⟨hDn, hD3⟩, hmax⟩ := Set.exists_max_image
    {D : Subgroup G | D.Normal ∧ ¬ 3 ∣ Nat.card D} (fun D => Nat.card D) (Set.toFinite _)
    ⟨⊥, inferInstance, by rw [Subgroup.card_bot]; decide⟩
  have hDi : 3 ∣ D.index := by
    have h1 := h3
    rw [← D.card_mul_index] at h1
    exact (Nat.prime_three.dvd_mul.1 h1).resolve_left hD3
  have hDc : CyclicSylow2 D := by
    by_contra hc
    exact hlift D hDn hc hDi
  obtain ⟨O, hOn, -, hO, hpow⟩ := hDc.oddCore_map
  have hD2 : IsPGroup 2 D := by
    intro x
    obtain ⟨k, hk⟩ := hpow x x.2
    rw [hodd O hOn hO, Subgroup.mem_bot] at hk
    exact ⟨k, Subtype.ext hk⟩
  have hDcy : IsCyclic D := hDc.isCyclic hD2 (MonoidHom.id D) Function.injective_id
  -- a smallest normal subgroup above it
  have hD' : ∀ M : Subgroup (G ⧸ D), M.Normal → M ≠ ⊥ → 3 ∣ Nat.card M := by
    intro M hM hMb
    by_contra h
    let M' : Subgroup G := M.comap (QuotientGroup.mk' D)
    have hM' : Nat.card M' = Nat.card D * Nat.card M := by
      have h1 : M'.index = M.index :=
        Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)
      have h2 := M'.card_mul_index
      have h4 := M.card_mul_index
      have h5 := D.card_eq_card_quotient_mul_card_subgroup
      rw [h1, h5, ← h4] at h2
      refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero M.index_ne_zero_of_finite) ?_
      rw [h2]
      ring
    have h1 : Nat.card M' ≤ Nat.card D := hmax M' ⟨inferInstance, by
      rw [hM', Nat.prime_three.dvd_mul]
      exact not_or.2 ⟨hD3, h⟩⟩
    rw [hM'] at h1
    exact absurd h1 (not_le.2 (lt_mul_of_one_lt_right Nat.card_pos
      ((Subgroup.one_lt_card_iff_ne_bot M).2 hMb)))
  refine ⟨hodd, hcyc, h58, hlift, hev, D, hDn, hDcy, hD2, hDi, hD', fun E hE hEb hEs => ?_⟩
  obtain ⟨A, hA, -, hAb, hAc, hA3⟩ := exists_elementary E hE hEb hEs fun M hM _ hMb => hD' M hM hMb
  obtain ⟨N, hN, hNo, hNb⟩ := exists_odd_normal D hD2 A hA hAb hAc hA3
  exact hNb (hodd N hN hNo)

/-- **The induction step.** Let `G` have order divisible by three, with its proper quotients and proper
normal subgroups satisfying the conjecture. Suppose `G` has its four- and six-point designs, its normal
subgroups and quotients of odd order are solvable, and every nontrivial quotient of `G` whose nontrivial
normal subgroups all have order divisible by three has a nontrivial solvable normal subgroup. Then `G`
satisfies the conjecture. -/
theorem satisfies_step
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (G : Type u) [Group G] [Finite G] (h3 : 3 ∣ Nat.card G) (h46 : FourSix G)
    (hsol : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → Group.IsSolvable N)
    (hsol' : ∀ N : Subgroup G, ∀ _ : N.Normal, Odd (Nat.card (G ⧸ N)) → Group.IsSolvable (G ⧸ N))
    (hmin : ∀ D : Subgroup G, ∀ _ : D.Normal, D ≠ ⊤ →
      (∀ M : Subgroup (G ⧸ D), M.Normal → M ≠ ⊥ → 3 ∣ Nat.card M) →
      ∃ N : Subgroup (G ⧸ D), N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N)
    (hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N))
    (hn : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N) : Satisfies G := by
  by_contra hS
  obtain ⟨-, -, -, -, -, D, hDn, -, -, hDi, hD', hns⟩ :=
    least_failure hHP h23 h4568 G h3 h46 hsol hsol' hq hn hS
  obtain ⟨E, hE, hEb, hEs⟩ := hmin D hDn (fun h => by
    rw [h, Subgroup.index_top] at hDi
    exact absurd hDi (by decide)) hD'
  exact hns E hE hEb hEs

/-- **Every finite solvable group satisfies the conjecture.** For `v ≥ 4` and `t ≥ 1` the three
conditions of Theorem 1 are sufficient; `Satisfies.iff` adds that they are necessary.

Quoted results, as hypotheses: `hHP` is the Hall--Paige theorem, `h23` the known case of groups of
order `2 ^ a * 3 ^ b`, `h3'` the known case of solvable groups of order prime to three, and `h4568`
the reduction to `v = 4, 5, 6, 8`. -/
theorem solvable_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (G : Type u) [Group G] [Finite G] (hG : Group.IsSolvable G) : Satisfies G := by
  obtain ⟨n, hcard⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hcard
  by_cases h3 : 3 ∣ Nat.card G
  swap
  · exact h3' G hG h3
  have hn : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N := by
    intro N hN hne
    refine ih _ ?_ N inferInstance rfl
    exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card)
      fun h => hne (Subgroup.eq_top_of_card_eq N h)
  have hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N) := by
    intro N hN hne
    refine ih _ ?_ (G ⧸ N) inferInstance rfl
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hne)
  refine satisfies_step hHP h23 h4568 G h3 (fourSix_of_solvable hHP (fourSix_of_two_group h23) G hG)
    (fun N _ _ => inferInstance) (fun N _ _ => inferInstance) (fun D _ hDt _ => ?_) hq hn
  have hnt : Nontrivial (G ⧸ D) := QuotientGroup.nontrivial_iff.2 hDt
  exact ⟨⊤, inferInstance, top_ne_bot, inferInstance⟩

end HPT

end
