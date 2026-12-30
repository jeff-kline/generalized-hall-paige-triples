-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Composition

/-! # Groups with cyclic Sylow 2-subgroups, and quotients of prime order (Section 2.3) -/

@[expose] public section

universe u

open scoped commutatorElement

namespace HPT

/-- The Sylow 2-subgroups of `G` are cyclic (possibly trivial). -/
def CyclicSylow2 (G : Type u) [Group G] : Prop := ∃ P : Sylow 2 G, IsCyclic P

theorem hasCompleteMapping_of_odd {G : Type u} [Group G] [Finite G] (h : Odd (Nat.card G)) :
    HasCompleteMapping G := by
  refine ⟨fun x => x ^ 2, (powCoprime (Nat.coprime_two_right.2 h)).bijective, ?_⟩
  have : (fun x : G => x⁻¹ * x ^ 2) = id := by
    funext x
    rw [pow_two, inv_mul_cancel_left]
    rfl
  rw [this]
  exact Function.bijective_id

/-- A complete mapping gives a design of triples on three points. -/
theorem F_three {N : Type u} [Group N] [Finite N] (h : HasCompleteMapping N) : F 3 N := by
  obtain ⟨f, hf, hf'⟩ := h
  let g : N → Fin 3 → N := fun x => ![1, x⁻¹, (f x)⁻¹]
  refine ⟨N, inferInstance, fun _ => Finset.univ, g, fun _ => by simp, ?_⟩
  have key : ∀ i j, i ≠ j → Function.Bijective fun x => g x i * (g x j)⁻¹ := by
    have h01 : Function.Bijective fun x : N => g x 0 * (g x 1)⁻¹ := by
      have : (fun x : N => g x 0 * (g x 1)⁻¹) = id := by
        funext x
        change 1 * x⁻¹⁻¹ = x
        group
      rw [this]
      exact Function.bijective_id
    have h02 : Function.Bijective fun x : N => g x 0 * (g x 2)⁻¹ := by
      have : (fun x : N => g x 0 * (g x 2)⁻¹) = f := by
        funext x
        change 1 * (f x)⁻¹⁻¹ = f x
        group
      rwa [this]
    have h12 : Function.Bijective fun x : N => g x 1 * (g x 2)⁻¹ := by
      have : (fun x : N => g x 1 * (g x 2)⁻¹) = fun x => x⁻¹ * f x := by
        funext x
        change x⁻¹ * (f x)⁻¹⁻¹ = _
        rw [inv_inv]
      rwa [this]
    have symm : ∀ i j, (Function.Bijective fun x : N => g x i * (g x j)⁻¹) →
        Function.Bijective fun x : N => g x j * (g x i)⁻¹ := by
      intro i j h
      have : (fun x : N => g x j * (g x i)⁻¹) = Equiv.inv N ∘ fun x => g x i * (g x j)⁻¹ := by
        funext x
        change _ = (g x i * (g x j)⁻¹)⁻¹
        rw [mul_inv_rev, inv_inv]
      rw [this]
      exact (Equiv.inv N).bijective.comp h
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact symm _ _ h01
      | exact symm _ _ h02
      | exact symm _ _ h12
  intro i j hij x
  obtain ⟨y, hy, hu⟩ := (key i j hij).existsUnique x
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((hu _ a.2.2.2).trans (hu _ b.2.2.2).symm)⟩,
    ⟨⟨y, Finset.mem_univ _, Finset.mem_univ _, hy⟩⟩⟩

/-- Lift a design of triples through a normal subgroup with a complete mapping. -/
theorem lift_triples {P : Type} {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {t : ℕ}
    (hN : HasCompleteMapping N) (h : HasDesign P (G ⧸ N) {3} t) : HasDesign P G {3} t := by
  refine normal_composition N h fun k hk => ?_
  rw [Set.mem_singleton_iff] at hk
  subst hk
  exact F_three hN

section

variable {G : Type u} [Group G] [Finite G]

/-- A 2-group that embeds in a group with cyclic Sylow 2-subgroups is cyclic. -/
theorem CyclicSylow2.isCyclic {A : Type u} [Group A] (h : CyclicSylow2 G) (hA : IsPGroup 2 A)
    (φ : A →* G) (hφ : Function.Injective φ) : IsCyclic A := by
  obtain ⟨P, hP⟩ := h
  have hr : IsPGroup 2 φ.range := hA.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨P', hP'⟩ := hr.exists_le_sylow
  have : IsCyclic P' := isCyclic_of_surjective (P.equiv P') (P.equiv P').surjective
  refine isCyclic_of_injective ((Subgroup.inclusion hP').comp φ.rangeRestrict) ?_
  exact (Subgroup.inclusion_injective hP').comp (φ.rangeRestrict_injective_iff.2 hφ)

omit [Finite G] in
theorem eq_one_of_two_pow_odd {x : G} {k n : ℕ} (h : orderOf x = 2 ^ k) (hn : Odd n)
    (hd : orderOf x ∣ n) : x = 1 := by
  rw [← orderOf_eq_one_iff]
  rw [h] at hd ⊢
  exact Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hn)) dvd_rfl hd

omit [Finite G] in
theorem cyclicSylow2_of_isCyclic (h : IsCyclic G) : CyclicSylow2 G :=
  ⟨default, inferInstance⟩

theorem even_of_not_cyclicSylow2 (h : ¬ CyclicSylow2 G) : Even (Nat.card G) := by
  by_contra ho
  rw [Nat.not_even_iff_odd] at ho
  refine h ⟨default, ?_⟩
  have : Subsingleton (default : Sylow 2 G) := by
    refine ⟨fun a b => ?_⟩
    have h1 : ∀ a : (default : Sylow 2 G), a = 1 := by
      intro a
      obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 (default : Sylow 2 G).isPGroup) a
      refine Subtype.ext (eq_one_of_two_pow_odd (k := k) ?_ ho (orderOf_dvd_natCard _))
      rw [Subgroup.orderOf_coe]
      exact hk
    rw [h1 a, h1 b]
  infer_instance

theorem cyclicSylow2_of_quotient (N : Subgroup G) [N.Normal] (hN : Odd (Nat.card N))
    (h : CyclicSylow2 (G ⧸ N)) : CyclicSylow2 G := by
  let P : Sylow 2 G := default
  refine ⟨P, h.isCyclic P.isPGroup ((QuotientGroup.mk' N).comp P.toSubgroup.subtype) ?_⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  have hxN : (x : G) ∈ N := (QuotientGroup.eq_one_iff _).1 hx
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 P.isPGroup) x
  refine Subtype.ext (eq_one_of_two_pow_odd (k := k) ?_ hN ?_)
  · rw [Subgroup.orderOf_coe]
    exact hk
  · have := orderOf_dvd_natCard (⟨x, hxN⟩ : N)
    rwa [← Subgroup.orderOf_coe] at this

theorem cyclicSylow2_of_index (N : Subgroup G) [N.Normal] (hN : Odd N.index) (h : CyclicSylow2 N) :
    CyclicSylow2 G := by
  let P : Sylow 2 G := default
  have hPN : ∀ x : P, (x : G) ∈ N := by
    intro x
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 P.isPGroup) x
    rw [← Subgroup.orderOf_coe] at hk
    have h1 : orderOf ((x : G) : G ⧸ N) ∣ 2 ^ k := hk ▸ orderOf_map_dvd (QuotientGroup.mk' N) (x : G)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    exact (QuotientGroup.eq_one_iff _).1 (eq_one_of_two_pow_odd hj hN (orderOf_dvd_natCard _))
  refine ⟨P, h.isCyclic P.isPGroup (P.toSubgroup.subtype.codRestrict N hPN) ?_⟩
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : N => (z : G)) hxy)

/-- A group with cyclic Sylow 2-subgroups has a normal odd complement. It consists of the elements of
odd order. -/
theorem CyclicSylow2.oddCore (h : CyclicSylow2 G) :
    ∃ O : Subgroup G, O.Normal ∧ (∀ x, x ∈ O ↔ Odd (orderOf x)) ∧ Odd (Nat.card O) ∧
      ∀ x : G, ∃ k, x ^ 2 ^ k ∈ O := by
  by_cases he : Odd (Nat.card G)
  · refine ⟨⊤, inferInstance, fun x => ⟨fun _ => he.of_dvd_nat (orderOf_dvd_natCard x),
      fun _ => trivial⟩, ?_, fun x => ⟨0, trivial⟩⟩
    rwa [Nat.card_congr Subgroup.topEquiv.toEquiv]
  rw [Nat.not_odd_iff_even] at he
  obtain ⟨P, hP⟩ := h
  have hm : (Nat.card G).minFac = 2 := (Nat.minFac_eq_two_iff _).2 he.two_dvd
  have hc := IsCyclic.isComplement' hm hP
  set K := (MonoidHom.transferSylow P (IsCyclic.normalizer_le_centralizer hm hP)).ker
  have hK : Odd (Nat.card K) := by
    rw [← hc.index_eq_card, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact P.not_dvd_index
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup
  have hi : K.index = 2 ^ n := hc.symm.index_eq_card.trans hn
  have hpow : ∀ x : G, x ^ 2 ^ n ∈ K := fun x => by
    rw [← hi]
    exact Subgroup.pow_index_mem K x
  refine ⟨K, inferInstance, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, hK, fun x => ⟨n, hpow x⟩⟩
  · have := orderOf_dvd_natCard (⟨x, hx⟩ : K)
    rw [← Subgroup.orderOf_coe] at this
    exact hK.of_dvd_nat this
  · have hq : ((x : G) : G ⧸ K) = 1 := by
      have h1 : orderOf ((x : G) : G ⧸ K) ∣ 2 ^ n := by
        rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow]
        exact (QuotientGroup.eq_one_iff _).2 (hpow x)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
      exact eq_one_of_two_pow_odd hj hx (orderOf_map_dvd (QuotientGroup.mk' K) x)
    exact (QuotientGroup.eq_one_iff _).1 hq

/-- The odd complement of a normal subgroup is normal in the whole group. -/
theorem CyclicSylow2.oddCore_map (N : Subgroup G) [N.Normal] (h : CyclicSylow2 N) :
    ∃ O : Subgroup G, O.Normal ∧ O ≤ N ∧ Odd (Nat.card O) ∧ ∀ x ∈ N, ∃ k, x ^ 2 ^ k ∈ O := by
  obtain ⟨O, -, hO, hodd, hpow⟩ := h.oddCore
  refine ⟨O.map N.subtype, ⟨?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ g
    have hg : g * x * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem _ x.2 g
    refine ⟨⟨_, hg⟩, (hO _).2 ?_, rfl⟩
    rw [← Subgroup.orderOf_coe]
    have h1 : orderOf (g * (x : G) * g⁻¹) = orderOf (x : G) :=
      orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (x : G)
    change Odd (orderOf (g * (x : G) * g⁻¹))
    rw [h1, Subgroup.orderOf_coe]
    exact (hO x).1 hx
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rwa [← Nat.card_congr (O.equivMapOfInjective N.subtype N.subtype_injective).toEquiv]
  · intro x hx
    obtain ⟨k, hk⟩ := hpow ⟨x, hx⟩
    exact ⟨k, _, hk, rfl⟩

/-- A nontrivial solvable quotient gives a normal subgroup of prime index. -/
theorem exists_prime_index_le (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤) [Group.IsSolvable (G ⧸ N)] :
    ∃ M : Subgroup G, M.Normal ∧ M.index.Prime ∧ N ≤ M := by
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.2 hN
  have hlt : commutator (G ⧸ N) < ⊤ :=
    Group.IsSolvable.commutator_lt_top_of_nontrivial _
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (commutator (G ⧸ N))).resolve_left hlt.ne
  have hMn : M.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have h1 : ⁅g, n⁆ ∈ M := hle (Subgroup.commutator_mem_commutator trivial trivial)
    have h2 : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
    rw [h2]
    exact M.mul_mem h1 hn
  have hs : IsSimpleGroup ((G ⧸ N) ⧸ M) := Group.isSimpleGroup_of_isCoatom hM
  have hcomm := Subgroup.Normal.quotient_commutative_iff_commutator_le.2 hle
  have hp : M.index.Prime := by
    rw [Subgroup.index_eq_card]
    exact Group.is_simple_iff_prime_card.1 hs
  refine ⟨M.comap (QuotientGroup.mk' N), inferInstance, ?_, fun x hx => ?_⟩
  · rwa [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
  · rw [Subgroup.mem_comap, show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact M.one_mem

theorem exists_prime_index (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤) [Group.IsSolvable (G ⧸ N)] :
    ∃ M : Subgroup G, M.Normal ∧ M.index.Prime :=
  let ⟨M, h1, h2, _⟩ := exists_prime_index_le N hN
  ⟨M, h1, h2⟩

end

end HPT

end
