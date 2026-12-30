-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Solvable

/-! # Classes whose nonabelian simple members have order prime to three (Sections 2.3 and 2.5)

This is the general statement behind Corollary 14. The theorems quoted from the literature enter as
explicit hypotheses. -/

@[expose] public section

universe u

namespace HPT

/-- By the odd order theorem, a group with cyclic Sylow 2-subgroups is solvable. -/
theorem isSolvable_of_cyclicSylow2
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    {G : Type u} [Group G] [Finite G] (h : CyclicSylow2 G) : Group.IsSolvable G := by
  obtain ⟨O, hOn, -, hO, hpow⟩ := h.oddCore
  have h1 : Group.IsSolvable O := hFT O hO
  have h3 : IsPGroup 2 (G ⧸ O) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := hpow x
    exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : Group.IsNilpotent (G ⧸ O) := h3.isNilpotent
  exact Group.isSolvable_of_subgroup_quotient O

/-- Let `A` be a finite group of order divisible by three without proper nontrivial characteristic
subgroups. If its nonabelian simple quotients have order prime to three, then `A` is abelian. -/
theorem comm_of_characteristically_simple {A : Type u} [Group A] [Finite A] (h3 : 3 ∣ Nat.card A)
    (hch : ∀ K : Subgroup A, K.Characteristic → K = ⊥ ∨ K = ⊤)
    (hs : ∀ M : Subgroup A, ∀ _ : M.Normal, IsSimpleGroup (A ⧸ M) →
      (∃ a b : A ⧸ M, a * b ≠ b * a) → ¬ 3 ∣ Nat.card (A ⧸ M)) : ∀ a b : A, a * b = b * a := by
  -- the smallest normal subgroup of index prime to three is characteristic
  obtain ⟨N, ⟨hN, hN3⟩, hmin⟩ := Set.exists_min_image
    {N : Subgroup A | N.Normal ∧ ¬ 3 ∣ N.index} (fun N => Nat.card N) (Set.toFinite _)
    ⟨⊤, inferInstance, by rw [Subgroup.index_top]; decide⟩
  have hle : ∀ M : Subgroup A, M.Normal → ¬ 3 ∣ M.index → N ≤ M := by
    intro M hM hM3
    let f : A →* (A ⧸ N) × (A ⧸ M) := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
    have hf : f.ker = N ⊓ M := by
      rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    have h1 : ¬ 3 ∣ (N ⊓ M).index := by
      intro h
      rw [← hf, Subgroup.index_ker] at h
      have h2 := h.trans f.range.card_subgroup_dvd_card
      rw [Nat.card_prod, Nat.prime_three.dvd_mul, ← Subgroup.index_eq_card,
        ← Subgroup.index_eq_card] at h2
      exact h2.elim hN3 hM3
    have h2 : N ⊓ M = N :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (hmin _ ⟨inferInstance, h1⟩)
    exact inf_eq_left.1 h2
  have hNc : N.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ
    refine hle _ inferInstance ?_
    rwa [Subgroup.index_comap_of_surjective _ φ.surjective]
  have hNt : N = ⊤ := by
    refine (hch N hNc).resolve_left fun h => hN3 ?_
    rwa [h, Subgroup.index_bot]
  have h3t : ∀ M : Subgroup A, M.Normal → ¬ 3 ∣ M.index → M = ⊤ := fun M hM h =>
    top_le_iff.1 (hNt ▸ hle M hM h)
  have hcomm : commutator A = ⊥ := by
    refine (hch _ inferInstance).resolve_right fun ht => ?_
    have hnt : (⊥ : Subgroup A) ≠ ⊤ := by
      intro h
      rw [← Subgroup.card_top, ← h, Subgroup.card_bot] at h3
      exact absurd h3 (by decide)
    obtain ⟨M, ⟨hM, hMt⟩, hmax⟩ := Set.exists_max_image
      {M : Subgroup A | M.Normal ∧ M ≠ ⊤} (fun M => Nat.card M) (Set.toFinite _)
      ⟨⊥, inferInstance, hnt⟩
    have hsi : IsSimpleGroup (A ⧸ M) := by
      have : Nontrivial (A ⧸ M) := QuotientGroup.nontrivial_iff.2 hMt
      refine ⟨fun K hK => ?_⟩
      let K' := K.comap (QuotientGroup.mk' M)
      have hKK : K = K'.map (QuotientGroup.mk' M) :=
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) K).symm
      by_cases hKt : K' = ⊤
      · right
        rw [hKK, hKt]
        exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
      · left
        have hMK : M ≤ K' := fun x hx => by
          rw [Subgroup.mem_comap, show QuotientGroup.mk' M x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
          exact K.one_mem
        have h1 : M = K' := Subgroup.eq_of_le_of_card_ge hMK (hmax K' ⟨inferInstance, hKt⟩)
        rw [hKK, ← h1, QuotientGroup.map_mk'_self]
    by_cases hab : ∃ a b : A ⧸ M, a * b ≠ b * a
    · exact hMt (h3t M hM (by rw [Subgroup.index_eq_card]; exact hs M hM hsi hab))
    · push Not at hab
      refine hMt (top_le_iff.1 (ht ▸ ?_))
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [← QuotientGroup.eq_one_iff]
      change (a : A ⧸ M) * b * (a : A ⧸ M)⁻¹ * (b : A ⧸ M)⁻¹ = 1
      rw [hab (a : A ⧸ M) (b : A ⧸ M)]
      group
  intro a b
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ commutator A := by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  rw [hcomm, Subgroup.mem_bot] at h1
  calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
    _ = b * a := by rw [h1, one_mul]

/-- **Order prime to three.** Let `C` be a class of finite groups closed under normal subgroups and
quotients, in which every nonabelian simple member has `F_4` and `F_6`. Then every member of `C` of order
prime to three satisfies the conjecture. The quoted results are those of `class_satisfies`. -/
theorem class_prime_to_three
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (C : ∀ (H : Type u) [Group H], Prop)
    (hCn : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C N)
    (hCq : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C (H ⧸ N))
    (hCs : ∀ (H : Type u) [Group H] [Finite H], C H → IsSimpleGroup H →
      (∃ a b : H, a * b ≠ b * a) → F 4 H ∧ F 6 H)
    (G : Type u) [Group G] [Finite G] (hG : C G) (h3 : ¬ 3 ∣ Nat.card G) : Satisfies G := by
  have h46 : FourSix G := joint_reduction hHP (fourSix_of_two_group h23) hFT h2gen C hCn hCq
    (fun K _ _ hK hs hab _ => hCs K hK hs hab) G hG
  by_cases hc : CyclicSylow2 G
  · exact h3' G (isSolvable_of_cyclicSylow2 hFT hc) h3
  · exact h346 G hc h3 (F_three (hHP G hc)) (h46.1 (even_of_not_cyclicSylow2 hc)) (h46.2 hc)

/-- **Classes whose nonabelian simple members have order prime to three.** Let `C` be a class of finite
groups closed under normal subgroups and quotients, in which every nonabelian simple member has order
prime to three and has `F_4` and `F_6`. Then every member of `C` satisfies the conjecture.

Corollary 14 is the case where the nonabelian composition factors are Suzuki groups. Quoted results, as
hypotheses: `hHP` is the Hall--Paige theorem, `hFT` the odd order theorem, `h2gen` the generation of
finite simple groups by two elements, `h23` the known case of groups of order `2 ^ a * 3 ^ b`, `h3'` the
known case of solvable groups of order prime to three, `h346` the reduction to `v = 3, 4, 6` at order
prime to three, and `h4568` the reduction to `v = 4, 5, 6, 8` at order divisible by three. -/
theorem class_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h2gen : ∀ (H : Type u) [Group H] [Finite H], IsSimpleGroup H → (∃ a b : H, a * b ≠ b * a) →
      ∃ a b : H, Subgroup.closure {a, b} = ⊤)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h346 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → ¬ 3 ∣ Nat.card H →
      F 3 H → F 4 H → F 6 H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (C : ∀ (H : Type u) [Group H], Prop)
    (hCn : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C N)
    (hCq : ∀ (H : Type u) [Group H] (N : Subgroup H) [N.Normal], C H → C (H ⧸ N))
    (hCs : ∀ (H : Type u) [Group H] [Finite H], C H → IsSimpleGroup H →
      (∃ a b : H, a * b ≠ b * a) → ¬ 3 ∣ Nat.card H ∧ F 4 H ∧ F 6 H)
    (G : Type u) [Group G] [Finite G] (hG : C G) : Satisfies G := by
  have h46 : ∀ (H : Type u) [Group H] [Finite H], C H → FourSix H := fun H _ _ hH =>
    joint_reduction hHP (fourSix_of_two_group h23) hFT h2gen C hCn hCq
      (fun K _ _ hK hs hab _ => (hCs K hK hs hab).2) H hH
  -- order prime to three
  have hthree : ∀ (H : Type u) [Group H] [Finite H], C H → ¬ 3 ∣ Nat.card H → Satisfies H :=
    fun H _ _ hH => class_prime_to_three hHP hFT h2gen h23 h3' h346 C hCn hCq
      (fun K _ _ hK hs hab => (hCs K hK hs hab).2) H hH
  obtain ⟨n, hcard⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hcard
  by_cases h3 : 3 ∣ Nat.card G
  swap
  · exact hthree G hG h3
  have hn : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N := by
    intro N hN hne
    refine ih _ ?_ N (hCn G N hG) rfl
    exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card)
      fun h => hne (Subgroup.eq_top_of_card_eq N h)
  have hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N) := by
    intro N hN hne
    refine ih _ ?_ (G ⧸ N) (hCq G N hG) rfl
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hne)
  refine satisfies_step hHP h23 h4568 G h3 (h46 G hG) (fun N _ h => hFT N h) (fun N _ h => hFT _ h)
    (fun D _ hDt hD => ?_) hq hn
  have hCD : C (G ⧸ D) := hCq G D hG
  have hnt : Nontrivial (G ⧸ D) := QuotientGroup.nontrivial_iff.2 hDt
  obtain ⟨A, ⟨hA, hAb⟩, hAmin⟩ := Set.exists_min_image
    {A : Subgroup (G ⧸ D) | A.Normal ∧ A ≠ ⊥} (fun A => Nat.card A) (Set.toFinite _)
    ⟨⊤, inferInstance, top_ne_bot⟩
  refine ⟨A, hA, hAb, Group.isSolvable_of_comm (comm_of_characteristically_simple (hD A hA hAb)
    (fun K hK => ?_) fun M hM hs hab => (hCs _ (hCq A M (hCn _ A hCD)) hs hab).1)⟩
  by_cases hKb : K = ⊥
  · exact Or.inl hKb
  right
  have h1 : K.map A.subtype ≠ ⊥ := fun h =>
    hKb ((Subgroup.map_eq_bot_iff_of_injective K A.subtype_injective).1 h)
  have h2 := hAmin (K.map A.subtype) ⟨inferInstance, h1⟩
  rw [Nat.card_congr (K.equivMapOfInjective _ A.subtype_injective).toEquiv.symm] at h2
  exact Subgroup.eq_top_of_le_card K h2

end HPT

end
