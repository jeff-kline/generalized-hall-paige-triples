-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.SylowTwo
public import HPT.PrimeBlocks
public import HPT.FourPoints
public import HPT.SixPoints

/-! # The joint reduction on four and six points (Proposition 7, Section 2.3)

The theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

open scoped commutatorElement

namespace HPT

/-- The conclusion for one group: `F_4` at even order, and `F_6` as well when the Sylow
2-subgroups are not cyclic. -/
def FourSix (G : Type u) [Group G] : Prop :=
  (Even (Nat.card G) → F 4 G) ∧ (¬ CyclicSylow2 G → F 6 G)

section

variable {G : Type u} [Group G] [Finite G]

/-- Lift both conclusions through a normal subgroup of odd order. -/
theorem lift_two_group (h2 : ∀ (H : Type u) [Group H] [Finite H], IsPGroup 2 H → FourSix H)
    (O : Subgroup G) [O.Normal] (hO : Odd (Nat.card O)) (hq : ∀ x : G, ∃ k, x ^ 2 ^ k ∈ O) :
    FourSix G := by
  have hp : IsPGroup 2 (G ⧸ O) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := hq x
    exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
  have hc := hasCompleteMapping_of_odd hO
  refine ⟨fun he => lift_triples O hc ((h2 _ hp).1 ?_), fun hn => lift_triples O hc ((h2 _ hp).2
    fun h => hn (cyclicSylow2_of_quotient O hO h))⟩
  have h := O.card_eq_card_quotient_mul_card_subgroup
  rw [h, Nat.even_mul] at he
  exact he.resolve_right (Nat.not_even_iff_odd.2 hO)

/-- The case of a normal subgroup of prime index. -/
theorem fourSix_of_prime_index
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h2 : ∀ (H : Type u) [Group H] [Finite H], IsPGroup 2 H → FourSix H)
    (hG : ¬ CyclicSylow2 G) (N : Subgroup G) [N.Normal] (hN : N.index.Prime) (hNs : FourSix N) :
    FourSix G := by
  by_cases hc : CyclicSylow2 N
  · have hi : N.index = 2 := hN.eq_two_or_odd'.resolve_right fun h =>
      hG (cyclicSylow2_of_index N h hc)
    obtain ⟨O, hOn, -, hO, hpow⟩ := hc.oddCore_map
    refine lift_two_group h2 O hO fun x => ?_
    obtain ⟨k, hk⟩ := hpow (x ^ 2) (hi ▸ Subgroup.pow_index_mem N x)
    exact ⟨k + 1, by rwa [pow_succ', pow_mul]⟩
  · have hK : ∀ k ∈ ({3, 4, 6} : Set ℕ), F k N := by
      intro k hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl | rfl
      · exact F_three (hHP N hc)
      · exact hNs.1 (even_of_not_cyclicSylow2 hc)
      · exact hNs.2 hc
    rw [Subgroup.index_eq_card] at hN
    exact ⟨fun _ => normal_composition N (prime_blocks hN (Or.inl rfl)) hK,
      fun _ => normal_composition N (prime_blocks hN (Or.inr rfl)) hK⟩

/-- A cyclic normal subgroup is central when no normal subgroup has prime index. -/
theorem le_center_of_isCyclic (hno : ∀ M : Subgroup G, M.Normal → ¬ M.index.Prime)
    (N : Subgroup G) [N.Normal] [hc : IsCyclic N] : N ≤ Subgroup.center G := by
  let φ : G →* MulAut N := MulAut.conjNormal
  have hk : φ.ker = ⊤ := by
    by_contra hne
    have : Group.IsSolvable (G ⧸ φ.ker) := by
      refine Group.isSolvable_of_comm fun a b => ?_
      apply QuotientGroup.kerLift_injective φ
      rw [map_mul, map_mul]
      apply (hc.mulAutMulEquiv N).injective
      rw [map_mul, map_mul, mul_comm]
    obtain ⟨M, hM, hp⟩ := exists_prime_index φ.ker hne
    exact hno M hM hp
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  have h1 : φ g = 1 := by
    rw [← MonoidHom.mem_ker, hk]
    trivial
  have h2 : ((φ g ⟨n, hn⟩ : N) : G) = g * n * g⁻¹ := MulAut.conjNormal_apply g ⟨n, hn⟩
  rw [h1, MulAut.one_apply] at h2
  exact (eq_mul_inv_iff_mul_eq.1 h2).symm

/-- The case of a central subgroup with nonabelian simple quotient. -/
theorem fourSix_of_center
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (hno : ∀ M : Subgroup G, M.Normal → ¬ M.index.Prime)
    (hnc : ∀ M : Subgroup G, ∀ _ : M.Normal, M ≠ ⊤ → ¬ CyclicSylow2 (G ⧸ M))
    (hs : IsSimpleGroup (G ⧸ Subgroup.center G))
    (hna : ∃ a b : G ⧸ Subgroup.center G, a * b ≠ b * a)
    (s : G) (hsZ : s ∈ Subgroup.center G) (hs1 : s ≠ 1) (hs2 : s * s = 1) : FourSix G := by
  have hsc : ∀ x, s * x = x * s := fun x => (Subgroup.mem_center_iff.1 hsZ x).symm
  have hle : Subgroup.zpowers s ≤ Subgroup.center G := by
    rwa [Subgroup.zpowers_le]
  have hN : (Subgroup.zpowers s).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have : g * n * g⁻¹ = n := by
      rw [Subgroup.mem_center_iff.1 (hle hn) g, mul_inv_cancel_right]
    rwa [this]
  have hZ : Subgroup.center G ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := hna
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    have : ((x : G) : G ⧸ Subgroup.center G) = 1 := (QuotientGroup.eq_one_iff _).2 (h ▸ trivial)
    exact hab (by rw [this, one_mul, mul_one])
  have hNt : Subgroup.zpowers s ≠ ⊤ := fun h => hZ (top_le_iff.1 (h ▸ hle))
  have hQc := hnc _ hN hNt
  have hcm := hHP _ hQc
  -- generators
  obtain ⟨a', b', hgen⟩ := h2gen _ hs hna
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a'
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b'
  let D : Subgroup G := Subgroup.closure {a, b}
  have hD : ∀ g : G, ∃ d ∈ D, ∃ z ∈ Subgroup.center G, g = d * z := by
    intro g
    have h1 : D.map (QuotientGroup.mk' (Subgroup.center G)) = ⊤ := by
      rw [← hgen, MonoidHom.map_closure, Set.image_pair]
      rfl
    have h2 : (g : G ⧸ Subgroup.center G) ∈ D.map (QuotientGroup.mk' (Subgroup.center G)) := by
      rw [h1]
      trivial
    obtain ⟨d, hd, hdg⟩ := h2
    exact ⟨d, hd, d⁻¹ * g, QuotientGroup.eq.1 hdg, (mul_inv_cancel_left _ _).symm⟩
  have hDn : D.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨d, hd, z, hz, rfl⟩ := hD g
    have : d * z * n * (d * z)⁻¹ = d * n * d⁻¹ := by
      rw [mul_assoc d z n, ← Subgroup.mem_center_iff.1 hz n]
      group
    rw [this]
    exact D.mul_mem (D.mul_mem hd hn) (D.inv_mem hd)
  have hDt : D = ⊤ := by
    by_contra hne
    have : Group.IsSolvable (G ⧸ D) := by
      refine Group.isSolvable_of_comm fun p q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨d, hd, z, hz, rfl⟩ := hD x
      have h1 : ((d * z : G) : G ⧸ D) = (z : G ⧸ D) := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff d).2 hd, one_mul]
      rw [h1, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.1 hz y]
    obtain ⟨M, hM, hp⟩ := exists_prime_index D hne
    exact hno M hM hp
  have hπ : CentralQuotient s (QuotientGroup.mk' (Subgroup.zpowers s)) := by
    refine ⟨hs1, hs2, hsc, QuotientGroup.mk'_surjective _, fun x y => ?_⟩
    have hmem : ∀ z, z ∈ Subgroup.zpowers s ↔ z = 1 ∨ z = s := by
      intro z
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : s ^ (2 : ℤ) = 1 := by rw [zpow_two, hs2]
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left
          change s ^ (2 * m) = 1
          rw [zpow_mul, h2, one_zpow]
        · right
          change s ^ (2 * m + 1) = s
          rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact Subgroup.one_mem _
        · exact Subgroup.mem_zpowers _
    rw [eq_comm]
    change ((y : G ⧸ Subgroup.zpowers s) = (x : G ⧸ Subgroup.zpowers s)) ↔ _
    rw [QuotientGroup.eq, hmem, inv_mul_eq_one, inv_mul_eq_iff_eq_mul, hsc y]
    exact or_congr eq_comm Iff.rfl
  refine ⟨fun _ => central_lift_four s hs1 hs2 hsc hcm, fun _ =>
    central_lift_six hπ (even_of_not_cyclicSylow2 hQc) hcm (a : G ⧸ Subgroup.zpowers s)
      (b : G ⧸ Subgroup.zpowers s) ?_⟩
  have h1 := MonoidHom.map_closure (QuotientGroup.mk' (Subgroup.zpowers s)) {a, b}
  rw [Set.image_pair] at h1
  change _ = Subgroup.closure {(a : G ⧸ Subgroup.zpowers s), (b : G ⧸ Subgroup.zpowers s)} at h1
  rw [← h1]
  change D.map _ = ⊤
  rw [hDt]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

end

/-- **The joint reduction.** Let `C` be a class of finite groups closed under normal subgroups and
quotients in which every nonabelian simple member of even order has `F_4` and `F_6`. Then every
member of even order has `F_4`, and every member with noncyclic Sylow 2-subgroups has `F_6`.

Quoted results, as hypotheses: `hHP` is the Hall--Paige theorem, `h2` the known case of 2-groups,
`hFT` the odd order theorem and `h2gen` the generation of finite simple groups by two elements. -/
theorem joint_reduction
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h2 : ∀ (H : Type u) [Group H] [Finite H], IsPGroup 2 H → FourSix H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (C : ∀ (H : Type u) [Group H], Prop)
    (hCn : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C N)
    (hCq : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C (H ⧸ N))
    (hCs : ∀ (H : Type u) [Group H] [Finite H], C H → IsSimpleGroup H →
      (∃ a b : H, a * b ≠ b * a) → Even (Nat.card H) → F 4 H ∧ F 6 H)
    (G : Type u) [Group G] [Finite G] (hG : C G) : FourSix G := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  by_cases hc : CyclicSylow2 G
  · obtain ⟨O, hOn, -, hO, hpow⟩ := hc.oddCore
    exact lift_two_group h2 O hO hpow
  have hsub : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → FourSix N := by
    intro N hN hne
    refine ih _ ?_ N (hCn G N hG) rfl
    exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card)
      fun h => hne (Subgroup.eq_top_of_card_eq N h)
  have hquo : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → FourSix (G ⧸ N) := by
    intro N hN hne
    refine ih _ ?_ (G ⧸ N) (hCq G N hG) rfl
    have h1 := N.card_eq_card_quotient_mul_card_subgroup
    have h2 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).2 hne
    have h3 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    rw [h1]
    exact lt_mul_of_one_lt_right h3 h2
  by_cases hp : ∃ N : Subgroup G, N.Normal ∧ N.index.Prime
  · obtain ⟨N, hN, hi⟩ := hp
    refine fourSix_of_prime_index hHP h2 hc N hi (hsub N hN fun h => ?_)
    rw [h, Subgroup.index_top] at hi
    exact Nat.not_prime_one hi
  have hno : ∀ M : Subgroup G, M.Normal → ¬ M.index.Prime := fun M h h' => hp ⟨M, h, h'⟩
  have hns : ∀ M : Subgroup G, ∀ _ : M.Normal, M ≠ ⊤ → ¬ Group.IsSolvable (G ⧸ M) := by
    intro M hM hne hsol
    obtain ⟨M', hM', h'⟩ := exists_prime_index M hne
    exact hno M' hM' h'
  have hnc : ∀ M : Subgroup G, ∀ _ : M.Normal, M ≠ ⊤ → ¬ CyclicSylow2 (G ⧸ M) := by
    intro M hM hne h
    refine hns M hM hne ?_
    obtain ⟨O, hOn, -, hO, hpow⟩ := h.oddCore
    have h1 : Group.IsSolvable O := hFT O hO
    have h3 : IsPGroup 2 ((G ⧸ M) ⧸ O) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := hpow x
      exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h4 : Group.IsNilpotent ((G ⧸ M) ⧸ O) := h3.isNilpotent
    exact Group.isSolvable_of_subgroup_quotient O
  have hnt : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hc (cyclicSylow2_of_isCyclic inferInstance)
  have hbt : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
  have hncomm : ∀ M : Subgroup G, ∀ _ : M.Normal, M ≠ ⊤ → ∃ a b : G ⧸ M, a * b ≠ b * a := by
    intro M hM hne
    by_contra h
    push Not at h
    exact hns M hM hne (Group.isSolvable_of_comm h)
  by_cases hs : IsSimpleGroup G
  · have hna : ∃ a b : G, a * b ≠ b * a := by
      by_contra h
      push Not at h
      refine hns ⊥ inferInstance hbt (Group.isSolvable_of_comm fun a b => ?_)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, h, QuotientGroup.mk_mul]
    obtain ⟨h4, h6⟩ := hCs G hG hs hna (even_of_not_cyclicSylow2 hc)
    exact ⟨fun _ => h4, fun _ => h6⟩
  -- a proper nontrivial normal subgroup with a complete mapping finishes the proof
  by_cases hcm : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ HasCompleteMapping N
  · obtain ⟨N, hN, hb, ht, h⟩ := hcm
    have hq := hquo N hN hb
    have hq' := hnc N hN ht
    exact ⟨fun _ => lift_triples N h (hq.1 (even_of_not_cyclicSylow2 hq')),
      fun _ => lift_triples N h (hq.2 hq')⟩
  -- otherwise every proper nontrivial normal subgroup is a central 2-group
  have hcen : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      IsPGroup 2 N ∧ N ≤ Subgroup.center G := by
    intro N hN hb ht
    have hNc : CyclicSylow2 N := by
      by_contra h
      exact hcm ⟨N, hN, hb, ht, hHP N h⟩
    obtain ⟨O, hOn, hON, hO, hpow⟩ := hNc.oddCore_map
    have hOb : O = ⊥ := by
      by_contra h
      exact hcm ⟨O, hOn, h, fun h' => ht (top_le_iff.1 (h' ▸ hON)), hasCompleteMapping_of_odd hO⟩
    have hNp : IsPGroup 2 N := by
      intro x
      obtain ⟨k, hk⟩ := hpow x x.2
      rw [hOb, Subgroup.mem_bot] at hk
      exact ⟨k, Subtype.ext hk⟩
    have : IsCyclic N := hNc.isCyclic hNp (MonoidHom.id N) Function.injective_id
    exact ⟨hNp, le_center_of_isCyclic hno N⟩
  obtain ⟨N, hN, hb, ht⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra h
    push Not at h
    refine hs ⟨fun N hN => ?_⟩
    by_cases hb : N = ⊥
    · exact Or.inl hb
    · exact Or.inr (h N hN hb)
  have hZb : Subgroup.center G ≠ ⊥ := fun h => hb (le_bot_iff.1 (h ▸ (hcen N hN hb ht).2))
  have hZt : Subgroup.center G ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := hncomm ⊥ inferInstance hbt
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine hab ?_
    have hy : y ∈ Subgroup.center G := h ▸ trivial
    rw [← QuotientGroup.mk_mul, Subgroup.mem_center_iff.1 hy x, QuotientGroup.mk_mul]
  have hZs : IsSimpleGroup (G ⧸ Subgroup.center G) := by
    have : Nontrivial (G ⧸ Subgroup.center G) := QuotientGroup.nontrivial_iff.2 hZt
    refine ⟨fun K hK => ?_⟩
    let K' := K.comap (QuotientGroup.mk' (Subgroup.center G))
    have hKK : K = K'.map (QuotientGroup.mk' (Subgroup.center G)) :=
      (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) K).symm
    by_cases hKt : K' = ⊤
    · right
      rw [hKK, hKt]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
    left
    have hKc : K' ≤ Subgroup.center G := by
      by_cases hKb : K' = ⊥
      · rw [hKb]
        exact bot_le
      · exact (hcen K' inferInstance hKb hKt).2
    rw [hKK, eq_bot_iff, Subgroup.map_le_iff_le_comap]
    intro x hx
    rw [Subgroup.mem_comap, Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff x).2 (hKc hx)
  -- a central involution
  obtain ⟨z, hz⟩ : ∃ z : Subgroup.center G, orderOf z = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine exists_prime_orderOf_dvd_card' 2 ?_
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 (hcen _ inferInstance hZb hZt).1
    have h1 : 1 < Nat.card (Subgroup.center G) := (Subgroup.one_lt_card_iff_ne_bot _).2 hZb
    rw [hm] at h1 ⊢
    refine dvd_pow_self 2 fun h => ?_
    rw [h, pow_zero] at h1
    exact lt_irrefl _ h1
  refine fourSix_of_center hHP h2gen hno hnc hZs (hncomm _ inferInstance hZt) z z.2 ?_ ?_
  · intro h
    have : z = 1 := Subtype.ext h
    rw [this, orderOf_one] at hz
    exact absurd hz (by decide)
  · have := pow_orderOf_eq_one z
    rw [hz, pow_two] at this
    exact congrArg Subtype.val this

end HPT

end
