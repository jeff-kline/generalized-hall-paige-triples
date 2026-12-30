-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.ManyFactors

/-! # The structure of a least failure (Proposition 13)

A finite nonabelian group without proper nontrivial normal subgroups invariant under a group `Q` of
automorphisms is a power of a simple group, and `Q` permutes the factors transitively. With Lemma 12 this
gives Proposition 13. The theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

open scoped commutatorElement

namespace HPT

/-- **Powers of simple groups.** Let `Q` act on a nonabelian finite group `E` that has no proper
nontrivial normal subgroup invariant under `Q`. Then `E` is a power `S ^ d` of a nonabelian simple group,
and `d` is the index of a subgroup of `Q` that contains every element fixing all normal subgroups. -/
theorem power_of_simple {E : Type u} {Q : Type*} [Group E] [Finite E] [Group Q] (a : Q →* MulAut E)
    (hch : ∀ K : Subgroup E, K.Normal → (∀ q, K.map (a q : E ≃* E).toMonoidHom ≤ K) → K = ⊥ ∨ K = ⊤)
    (hna : ∃ a b : E, a * b ≠ b * a) :
    ∃ S : Subgroup E, IsSimpleGroup S ∧ (∃ a b : S, a * b ≠ b * a) ∧
      ∃ d : ℕ, Nonempty (E ≃* (Fin d → S)) ∧ ∃ N : Subgroup Q, N.index = d ∧
        ∀ q, (∀ T : Subgroup E, T.Normal → T.map (a q : E ≃* E).toMonoidHom ≤ T) → q ∈ N := by
  classical
  obtain ⟨a₀, b₀, hab⟩ := hna
  have hcen : Subgroup.center E = ⊥ := by
    refine (hch _ inferInstance fun q => Subgroup.characteristic_iff_map_le.1 inferInstance _).resolve_right
      fun h => hab ?_
    exact (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b₀) a₀)
  have hbt : (⊤ : Subgroup E) ≠ ⊥ := by
    intro h
    have h1 : ∀ x : E, x = 1 := fun x => Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top x)
    exact hab (by rw [h1 a₀, h1 b₀])
  obtain ⟨S, ⟨hS, hSb⟩, hmin⟩ := Set.exists_min_image
    {S : Subgroup E | S.Normal ∧ S ≠ ⊥} (fun S => Nat.card S) (Set.toFinite _) ⟨⊤, inferInstance, hbt⟩
  let 𝓕 : Set (Subgroup E) := {T | ∃ q : Q, T = S.map (a q : E ≃* E).toMonoidHom}
  have hone : S.map (a 1 : E ≃* E).toMonoidHom = S := by
    rw [map_one]
    exact Subgroup.map_id S
  have hSF : S ∈ 𝓕 := ⟨1, hone.symm⟩
  have hn : ∀ T ∈ 𝓕, T.Normal := by
    rintro _ ⟨q, rfl⟩
    exact hS.map _ (a q : E ≃* E).surjective
  have hmin' : ∀ T ∈ 𝓕, ∀ K : Subgroup E, K.Normal → K ≤ T → K ≠ ⊥ → K = T := by
    rintro _ ⟨q, rfl⟩ K hK hKT hKb
    refine Subgroup.eq_of_le_of_card_ge hKT ?_
    rw [Nat.card_congr (S.equivMapOfInjective _ (a q : E ≃* E).injective).toEquiv.symm]
    exact hmin K ⟨hK, hKb⟩
  have hsup : (⨆ T : 𝓕, T.1) = ⊤ := by
    refine (hch _ ⟨fun x hx g => ?_⟩ fun q => ?_).resolve_left fun h => ?_
    · have h1 : (⨆ T : 𝓕, T.1).map (MulAut.conj g : E ≃* E).toMonoidHom ≤ ⨆ T : 𝓕, T.1 := by
        rw [Subgroup.map_iSup]
        refine iSup_le fun T => le_iSup_of_le T ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (hn T.1 T.2).conj_mem y hy g
      exact h1 ⟨x, hx, rfl⟩
    · rw [Subgroup.map_iSup]
      refine iSup_le fun T => ?_
      obtain ⟨T, r, rfl⟩ := T
      refine le_iSup_of_le (⟨S.map (a (q * r) : E ≃* E).toMonoidHom, q * r, rfl⟩ : 𝓕) ?_
      change _ ≤ S.map (a (q * r) : E ≃* E).toMonoidHom
      rw [Subgroup.map_map, map_mul]
      exact le_rfl
    · exact hSb (le_bot_iff.1 (h ▸ le_iSup (fun T : 𝓕 => T.1) ⟨S, hSF⟩))
  have hcomm : ∀ T ∈ 𝓕, ∀ T' ∈ 𝓕, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T', Commute x y := by
    intro T hT T' hT' hne x hx y hy
    refine Subgroup.commute_of_normal_of_disjoint T T' (hn T hT) (hn T' hT') ?_ x y hx hy
    rw [disjoint_iff]
    by_contra hb
    have := hn T hT
    have := hn T' hT'
    exact hne ((hmin' T hT _ inferInstance inf_le_left hb).symm.trans
      (hmin' T' hT' _ inferInstance inf_le_right hb))
  have hself : ∀ T ∈ 𝓕, ∀ x ∈ T, (∀ y ∈ T, x * y = y * x) → x = 1 := by
    intro T hT x hx h
    have h1 : (⨆ T : 𝓕, T.1) ≤ Subgroup.centralizer {x} := by
      refine iSup_le fun T' y hy => ?_
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      by_cases he : T = T'.1
      · exact h y (he ▸ hy)
      · exact hcomm T hT T'.1 T'.2 he x hx y hy
    have h2 : x ∈ Subgroup.center E := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact ((Subgroup.mem_centralizer_iff.1 (h1 (hsup ▸ Subgroup.mem_top g))) x rfl).symm
    rwa [hcen, Subgroup.mem_bot] at h2
  have hind : iSupIndep fun T : 𝓕 => T.1 := by
    intro T
    rw [disjoint_iff_inf_le]
    rintro x ⟨hx, hx'⟩
    refine Subgroup.mem_bot.2 (hself T.1 T.2 x hx fun y hy => ?_)
    have h1 : (⨆ T', ⨆ (_ : T' ≠ T), T'.1) ≤ Subgroup.centralizer (T.1 : Set E) := by
      refine iSup_le fun T' => iSup_le fun hne z hz => ?_
      rw [Subgroup.mem_centralizer_iff]
      intro w hw
      exact hcomm T.1 T.2 T'.1 T'.2 (fun h => hne (Subtype.ext h.symm)) w hw z hz
    exact ((Subgroup.mem_centralizer_iff.1 (h1 hx')) y hy).symm
  -- the isomorphism
  let _ : Fintype 𝓕 := Fintype.ofFinite 𝓕
  have hpair : Pairwise fun T T' : 𝓕 => ∀ x y : E, x ∈ T.1 → y ∈ T'.1 → Commute x y :=
    fun T T' hne x y hx hy => hcomm T.1 T.2 T'.1 T'.2 (fun h => hne (Subtype.ext h)) x hx y hy
  let f := Subgroup.noncommPiCoprod hpair
  have hf : Function.Bijective f := by
    refine ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep hind, ?_⟩
    rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range, hsup]
  have hiso : ∀ T : 𝓕, Nonempty (T.1 ≃* S) := by
    rintro ⟨_, q, rfl⟩
    exact ⟨(S.equivMapOfInjective _ (a q : E ≃* E).injective).symm⟩
  let e₁ : E ≃* ((T : 𝓕) → T.1) := (MulEquiv.ofBijective f hf).symm
  let e₂ : ((T : 𝓕) → T.1) ≃* (𝓕 → S) := MulEquiv.piCongrRight fun T => (hiso T).some
  let e₃ : (𝓕 → S) ≃* (Fin (Nat.card 𝓕) → S) :=
    MulEquiv.arrowCongr (Finite.equivFin 𝓕) (MulEquiv.refl S)
  -- the action on the factors
  let act : MulAction Q (Subgroup E) :=
    { smul := fun q T => T.map (a q : E ≃* E).toMonoidHom
      one_smul := fun T => by
        change T.map (a 1 : E ≃* E).toMonoidHom = T
        rw [map_one]
        exact Subgroup.map_id T
      mul_smul := fun q r T => by
        change T.map (a (q * r) : E ≃* E).toMonoidHom =
          (T.map (a r : E ≃* E).toMonoidHom).map (a q : E ≃* E).toMonoidHom
        rw [Subgroup.map_map, map_mul]
        rfl }
  have horb : (MulAction.stabilizer Q S).index = Nat.card 𝓕 := by
    rw [MulAction.index_stabilizer]
    refine congrArg Set.ncard (Set.ext fun T => ?_)
    exact ⟨fun ⟨q, hq⟩ => ⟨q, hq.symm⟩, fun ⟨q, hq⟩ => ⟨q, hq.symm⟩⟩
  refine ⟨S, ?_, ?_, Nat.card 𝓕, ⟨(e₁.trans e₂).trans e₃⟩, MulAction.stabilizer Q S, horb,
    fun q hq => ?_⟩
  · -- `S` is simple
    have : Nontrivial S := (Subgroup.nontrivial_iff_ne_bot S).2 hSb
    refine ⟨fun K hK => ?_⟩
    by_cases hKb : K = ⊥
    · exact Or.inl hKb
    right
    have hdec : ∀ g : E, ∃ s ∈ S, ∃ c ∈ Subgroup.centralizer (S : Set E), s * c = g := by
      intro g
      have h1 : (⨆ T : 𝓕, T.1) ≤ S ⊔ Subgroup.centralizer (S : Set E) := by
        refine iSup_le fun T => ?_
        by_cases he : S = T.1
        · rw [← he]
          exact le_sup_left
        · refine le_sup_of_le_right fun y hy => ?_
          rw [Subgroup.mem_centralizer_iff]
          exact fun x hx => hcomm S hSF T.1 T.2 he x hx y hy
      have h2 := h1 (hsup ▸ Subgroup.mem_top g)
      exact Subgroup.mem_sup_of_normal_left.1 h2
    have hKn : (K.map S.subtype).Normal := by
      refine ⟨?_⟩
      rintro _ ⟨x, hx, rfl⟩ g
      obtain ⟨s, hs, c, hc, rfl⟩ := hdec g
      have h1 : (x : E) * c = c * x := (Subgroup.mem_centralizer_iff.1 hc) x x.2
      refine ⟨⟨s, hs⟩ * x * ⟨s, hs⟩⁻¹, hK.conj_mem x hx _, ?_⟩
      change s * x * s⁻¹ = s * c * x * (s * c)⁻¹
      rw [mul_assoc s c, ← h1]
      group
    have h1 := hmin' S hSF _ hKn (Subgroup.map_subtype_le K) fun h =>
      hKb ((Subgroup.map_eq_bot_iff_of_injective K S.subtype_injective).1 h)
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hyx⟩ := h1.ge x.2
    rwa [← Subtype.ext hyx]
  · by_contra h
    push Not at h
    refine hSb ((Subgroup.eq_bot_iff_forall S).2 fun x hx => hself S hSF x hx fun y hy => ?_)
    exact congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩)
  · refine Subgroup.eq_of_le_of_card_ge (hq S hS) ?_
    exact (Nat.card_congr (S.equivMapOfInjective _ (a q : E ≃* E).injective).toEquiv).le

/-- **The shape of a least failure.** Here `D` is the largest normal subgroup of order prime to three,
a cyclic 2-group, and `L` is a perfect normal subgroup that centralizes `D`, with center `L ⊓ D` and
`L ⧸ (L ⊓ D)` a power `S ^ d` of a nonabelian simple group of order divisible by three, where `d` is 1, 2,
4 or 5, and `d = 1` if `L = G`. The image of `L`
in `G ⧸ D` is the unique minimal normal subgroup, on which `G ⧸ D` acts faithfully by conjugation, and
`G ⧸ L` has order prime to three and is even or trivial. -/
structure Shape (G : Type u) [Group G] (D L : Subgroup G) : Prop where
  normal_D : D.Normal
  normal_L : L.Normal
  cyclic : IsCyclic D
  two_group : IsPGroup 2 D
  largest : ∀ N : Subgroup G, N.Normal → ¬ 3 ∣ Nat.card N → N ≤ D
  perfect : ⁅L, L⁆ = L
  centralizes : ∀ x ∈ L, ∀ y ∈ D, x * y = y * x
  center : ∀ x ∈ L, (∀ y ∈ L, x * y = y * x) ↔ x ∈ D
  power : ∃ (S : Type u) (_ : Group S), IsSimpleGroup S ∧ (∃ a b : S, a * b ≠ b * a) ∧
    3 ∣ Nat.card S ∧ ∃ (d : ℕ) (π : L →* (Fin d → S)), Function.Surjective π ∧
      (∀ x, π x = 1 ↔ x.1 ∈ D) ∧ (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5) ∧ (L = ⊤ → d = 1)
  faithful : ∀ x : G, (∀ y ∈ L, x * y * x⁻¹ * y⁻¹ ∈ D) → x ∈ D
  unique_minimal : ∀ M : Subgroup G, M.Normal → ¬ M ≤ D → L ≤ M ⊔ D
  index_three : ¬ 3 ∣ L.index
  index_even : L = ⊤ ∨ Even L.index

/-- **The structure of a least failure (Proposition 13).** The
hypotheses are those of `least_failure`, with the odd order theorem for all finite groups. -/
theorem shape_of_least_failure
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (hFT : ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    (G : Type u) [Group G] [Finite G] (h3 : 3 ∣ Nat.card G) (h46 : FourSix G)
    (hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Satisfies (G ⧸ N))
    (hn : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊤ → Satisfies N) (hS : ¬ Satisfies G) :
    ∃ D L : Subgroup G, Shape G D L := by
  obtain ⟨-, -, h58, hlift, hev, D, hDn, hDcy, hD2, hDi, hD3, hDs⟩ := least_failure hHP h23 h4568 G h3 h46
    (fun N _ h => hFT N h) (fun N _ h => hFT _ h) hq hn hS
  let q := QuotientGroup.mk' D
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective D
  have hq1 : ∀ x, q x = 1 ↔ x ∈ D := fun x => QuotientGroup.eq_one_iff x
  have hqq : ∀ x y, q x = q y → x⁻¹ * y ∈ D := fun x y h => QuotientGroup.eq.1 h
  have hnt : (⊤ : Subgroup (G ⧸ D)) ≠ ⊥ := by
    intro h
    have h1 : Nat.card (⊤ : Subgroup (G ⧸ D)) = 1 := by rw [h, Subgroup.card_bot]
    rw [Subgroup.card_top, ← Subgroup.index_eq_card] at h1
    rw [h1] at hDi
    exact absurd hDi (by decide)
  obtain ⟨E, ⟨hE, hEb⟩, hEmin⟩ := Set.exists_min_image
    {A : Subgroup (G ⧸ D) | A.Normal ∧ A ≠ ⊥} (fun A => Nat.card A) (Set.toFinite _)
    ⟨⊤, inferInstance, hnt⟩
  have hEmin' : ∀ M : Subgroup (G ⧸ D), M.Normal → M ≠ ⊥ → M ≤ E → M = E := fun M hM hMb hME =>
    Subgroup.eq_of_le_of_card_ge hME (hEmin M ⟨hM, hMb⟩)
  have hEs := hDs E hE hEb
  have hEna : ¬ ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := fun h =>
    hEs (Group.isSolvable_of_comm fun a b => Subtype.ext (h a a.2 b b.2))
  -- the power of a simple group
  obtain ⟨S, hSs, hSna, d, ⟨e⟩, N, hNd, hN⟩ := power_of_simple
    (MulAut.conjNormal : G ⧸ D →* MulAut E) (fun K hK hKq => by
      by_cases hKb : K = ⊥
      · exact Or.inl hKb
      right
      have hKn : (K.map E.subtype).Normal := by
        refine ⟨?_⟩
        rintro _ ⟨x, hx, rfl⟩ r
        exact ⟨MulAut.conjNormal r x, hKq r ⟨x, hx, rfl⟩, MulAut.conjNormal_apply r x⟩
      have h2 := hEmin (K.map E.subtype) ⟨hKn, fun h =>
        hKb ((Subgroup.map_eq_bot_iff_of_injective K E.subtype_injective).1 h)⟩
      rw [Nat.card_congr (K.equivMapOfInjective _ E.subtype_injective).toEquiv.symm] at h2
      exact Subgroup.eq_top_of_le_card K h2) (by
    by_contra h
    push Not at h
    exact hEna fun a ha b hb => congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩))
  have hEN : E ≤ N := by
    intro r hr
    refine hN r fun T hT => ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : (MulAut.conjNormal r x : E) = ⟨r, hr⟩ * x * ⟨r, hr⟩⁻¹ :=
      Subtype.ext (MulAut.conjNormal_apply r x)
    change (MulAut.conjNormal r x : E) ∈ T
    rw [h1]
    exact hT.conj_mem x hx _
  have hS3 : 3 ∣ Nat.card S := by
    have h1 := hD3 E hE hEb
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin] at h1
    exact Nat.prime_three.dvd_of_dvd_pow h1
  -- the derived subgroup of the preimage
  let E' : Subgroup G := E.comap q
  let L : Subgroup G := ⁅E', E'⁆
  have hL : L.Normal := Subgroup.commutator_normal E' E'
  have hEE : ⁅E, E⁆ = E := by
    refine hEmin' _ inferInstance (fun h => hEna fun a ha b hb => ?_) (Subgroup.commutator_le_left E E)
    have h1 : ⁅a, b⁆ ∈ ⁅E, E⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  have hLE : L.map q = E := by
    rw [Subgroup.map_commutator, Subgroup.map_comap_eq_self_of_surjective hqs, hEE]
  have hLq : ∀ x ∈ L, q x ∈ E := fun x hx => hLE ▸ Subgroup.mem_map_of_mem q hx
  have hLs : ∀ y ∈ E, ∃ x ∈ L, q x = y := fun y hy => by
    rw [← hLE] at hy
    exact hy
  -- it centralizes `D`
  have hLD : ∀ x ∈ L, ∀ y ∈ D, x * y = y * x := by
    let φ : G →* MulAut D := MulAut.conjNormal
    have h1 : L ≤ φ.ker := by
      refine Subgroup.commutator_le.2 fun x _ y _ => ?_
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      apply (hDcy.mulAutMulEquiv D).injective
      rw [map_mul, map_mul, mul_comm]
    intro x hx y hy
    have h2 : φ x = 1 := h1 hx
    have h3 : ((φ x ⟨y, hy⟩ : D) : G) = x * y * x⁻¹ := MulAut.conjNormal_apply x ⟨y, hy⟩
    rw [h2, MulAut.one_apply] at h3
    exact (eq_mul_inv_iff_mul_eq.1 h3).symm
  have hDab : ∀ c ∈ D, ∀ d ∈ D, c * d = d * c := by
    intro c hc d hd
    let _ : CommGroup D := IsCyclic.commGroup
    exact congrArg Subtype.val (mul_comm (⟨c, hc⟩ : D) ⟨d, hd⟩)
  have hdec : ∀ x ∈ E', ∃ l ∈ L, ∃ c ∈ D, x = l * c := by
    intro x hx
    obtain ⟨l, hl, hlx⟩ := hLs (q x) hx
    exact ⟨l, hl, l⁻¹ * x, hqq l x hlx, (mul_inv_cancel_left l x).symm⟩
  have hperf : ⁅L, L⁆ = L := by
    refine le_antisymm (Subgroup.commutator_le_left L L) (Subgroup.commutator_le.2 fun x hx y hy => ?_)
    obtain ⟨l, hl, c, hc, rfl⟩ := hdec x hx
    obtain ⟨m, hm, b, hb, rfl⟩ := hdec y hy
    have h1 : l * c * (m * b) = l * m * (c * b) := by
      rw [mul_assoc l c, ← mul_assoc c m, ← hLD m hm c hc]
      group
    have h2 : m * b * (l * c) = m * l * (c * b) := by
      rw [mul_assoc m b, ← mul_assoc b l, ← hLD l hl b hb, mul_assoc l b, hDab b hb c hc]
      group
    have h4 : ⁅l * c, m * b⁆ = ⁅l, m⁆ := by
      rw [commutatorElement_def, commutatorElement_def, mul_assoc _ (l * c)⁻¹, ← mul_inv_rev, h1, h2]
      group
    rw [h4]
    exact Subgroup.commutator_mem_commutator hl hm
  have hLns : ¬ Group.IsSolvable L := by
    intro h
    refine hDs (L.map q) (hL.map q hqs) (by rwa [hLE]) ?_
    exact Group.isSolvable_of_surjective (q.subgroupMap_surjective L)
  have hL3 : ¬ 3 ∣ L.index := hlift L hL fun h => hLns (isSolvable_of_cyclicSylow2 hFT h)
  have hE3 : ¬ 3 ∣ E.index := fun h => hL3 (h.trans (by
    rw [← Subgroup.index_comap_of_surjective E hqs]
    exact Subgroup.index_dvd_of_le (Subgroup.commutator_le_left E' E')))
  -- the centralizer of the minimal normal subgroup
  have hcent : ∀ x : G ⧸ D, (∀ y ∈ E, y * x = x * y) → x = 1 := by
    let Z : Subgroup (G ⧸ D) := Subgroup.centralizer (E : Set (G ⧸ D))
    have hZE : ∀ x ∈ Z, x ∈ E → x = 1 := by
      have hZ : Z.Normal := inferInstance
      have h1 : Z ⊓ E = ⊥ := by
        by_contra hb
        have h2 := hEmin' (Z ⊓ E) inferInstance hb inf_le_right
        refine hEna fun a ha b hb' => ?_
        have h3 : b ∈ Z := (h2.ge hb').1
        exact Subgroup.mem_centralizer_iff.1 h3 a ha
      intro x hx hxE
      exact Subgroup.mem_bot.1 (h1 ▸ ⟨hx, hxE⟩)
    have hZb : Z = ⊥ := by
      by_contra hb
      refine hE3 ((hD3 Z inferInstance hb).trans ?_)
      rw [Subgroup.index_eq_card]
      refine Subgroup.card_dvd_of_injective ((QuotientGroup.mk' E).comp Z.subtype) ?_
      rw [injective_iff_map_eq_one]
      intro x hx
      exact Subtype.ext (hZE x x.2 ((QuotientGroup.eq_one_iff _).1 hx))
    intro x hx
    exact Subgroup.mem_bot.1 (hZb ▸ (Subgroup.mem_centralizer_iff.2 hx))
  -- the homomorphism onto the power
  let ψ : L →* (Fin d → S) :=
    e.toMonoidHom.comp ((q.comp L.subtype).codRestrict E fun x => hLq x x.2)
  have hψ : Function.Surjective ψ := by
    refine e.surjective.comp fun y => ?_
    obtain ⟨l, hl, h⟩ := hLs y y.2
    exact ⟨⟨l, hl⟩, Subtype.ext h⟩
  have hψk : ∀ x, ψ x = 1 ↔ x.1 ∈ D := by
    intro x
    rw [← hq1]
    constructor
    · intro h
      exact congrArg Subtype.val ((map_eq_one_iff e e.injective).1 h)
    · intro h
      exact (map_eq_one_iff e e.injective).2 (Subtype.ext h)
  -- the number of factors
  have hd1 : L = ⊤ → d = 1 := by
    intro h
    have h1 : E = ⊤ := by rw [← hLE, h, Subgroup.map_top_of_surjective q hqs]
    rw [← hNd, Subgroup.index_eq_one, ← top_le_iff, ← h1]
    exact hEN
  have hd3 : ¬ 3 ∣ d := fun h => hE3 (h.trans (hNd ▸ Subgroup.index_dvd_of_le hEN))
  have hd7 : d < 7 := by
    by_contra hd
    have hLt : L ≠ ⊤ := fun h => by
      have := hd1 h
      omega
    have hLb : L ≠ ⊥ := by
      intro h
      rw [h, Subgroup.map_bot] at hLE
      exact hEb hLE.symm
    have hev' := hev L hL hLt
    rw [Subgroup.index_eq_card] at hev'
    have hKs := hq L hL hLb
    have hup := fun v (h : HasDesign (Fin v) (G ⧸ L) {3} (3 * 1)) =>
      many_factors hHP hFT L hSs hSna hS3 (not_lt.1 hd) ψ hψ (fun h x hx => (hψk _).2 (by
        rw [MulAut.conjNormal_apply]
        exact hDn.conj_mem _ ((hψk x).1 hx) h)) h
    exact h58 ⟨hup 5 (hKs 5 3 (by norm_num) (by norm_num)
        ⟨Or.inl (hev'.mul_right 3), Or.inl (dvd_mul_left 3 _), fun _ => by simp⟩),
      hup 8 (hKs 8 3 (by norm_num) (by norm_num)
        ⟨Or.inl (hev'.mul_right 3), Or.inl (dvd_mul_left 3 _), fun _ => by simp⟩)⟩
  refine ⟨D, L, hDn, hL, hDcy, hD2, ?_, hperf, hLD, ?_, ?_, ?_, ?_, hL3, ?_⟩
  · intro N hN hN3 x hx
    by_contra hxD
    refine hN3 ((hD3 (N.map q) (hN.map q hqs) fun h => hxD ?_).trans
      (Subgroup.card_dvd_of_surjective (q.subgroupMap_surjective N)))
    exact (hq1 x).1 (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_map_of_mem q hx))
  · intro x hx
    refine ⟨fun h => (hq1 x).1 (hcent _ fun y hy => ?_), fun h y hy => (hLD y hy x h).symm⟩
    obtain ⟨l, hl, rfl⟩ := hLs y hy
    rw [← map_mul, ← map_mul, h l hl]
  · exact ⟨S, inferInstance, hSs, hSna, hS3, d, ψ, hψ, hψk, by omega, hd1⟩
  · intro x hx
    refine (hq1 x).1 (hcent _ fun y hy => ?_)
    obtain ⟨l, hl, rfl⟩ := hLs y hy
    have h1 := (hq1 _).2 (hx l hl)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1.symm
  · intro M hM hMD x hx
    have hM' : (M.map q).Normal := hM.map q hqs
    have h1 : M.map q ⊓ E = E := by
      refine hEmin' _ inferInstance (fun hb => hMD fun m hm => (hq1 m).1 (hcent _ fun y hy => ?_))
        inf_le_right
      exact (Subgroup.commute_of_normal_of_disjoint _ _ hM' hE (disjoint_iff.2 hb) _ y
        (Subgroup.mem_map_of_mem q hm) hy).symm
    obtain ⟨m, hm, hmx⟩ := (h1.ge (hLq x hx)).1
    rw [← mul_inv_cancel_left m x]
    exact Subgroup.mul_mem_sup hm (hqq m x hmx)
  · by_cases h : L = ⊤
    · exact Or.inl h
    · exact Or.inr (hev L hL h)

/-- **Existence of a least failure.** Let `C` be a class of finite groups closed under normal subgroups
and quotients, whose nonabelian simple members have `F_4` and `F_6`. If some finite member of `C` does
not satisfy the conjecture, there is a member `G` that does not, all of whose smaller members do, of order
divisible by three, with the shape of Proposition 13. Quoted results, as hypotheses: those of
`class_satisfies`. -/
theorem exists_least_failure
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
      (∃ a b : H, a * b ≠ b * a) → F 4 H ∧ F 6 H)
    (G₀ : Type u) [Group G₀] [Finite G₀] (hG₀ : C G₀) (hS₀ : ¬ Satisfies G₀) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G), C G ∧ ¬ Satisfies G ∧ 3 ∣ Nat.card G ∧
      (∀ (H : Type u) [Group H] [Finite H], C H → Nat.card H < Nat.card G → Satisfies H) ∧
      ∃ D L : Subgroup G, Shape G D L := by
  obtain ⟨n, hcard⟩ : ∃ n, Nat.card G₀ = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G₀ with
  | _ n ih =>
  subst hcard
  by_cases hsm : ∀ (H : Type u) [Group H] [Finite H], C H → Nat.card H < Nat.card G₀ → Satisfies H
  swap
  · push Not at hsm
    obtain ⟨H, _, _, hH, hlt, hHs⟩ := hsm
    exact ih _ hlt H hH hHs rfl
  have h3 : 3 ∣ Nat.card G₀ := by
    by_contra h
    exact hS₀ (class_prime_to_three hHP hFT h2gen h23 h3' h346 C hCn hCq hCs G₀ hG₀ h)
  have h46 : FourSix G₀ := joint_reduction hHP (fourSix_of_two_group h23) hFT h2gen C hCn hCq
    (fun K _ _ hK hs hab _ => hCs K hK hs hab) G₀ hG₀
  refine ⟨G₀, inferInstance, inferInstance, hG₀, hS₀, h3, hsm, shape_of_least_failure hHP hFT h23 h4568
    G₀ h3 h46 (fun N hN hne => hsm _ (hCq G₀ N hG₀) ?_) (fun N hN hne => hsm _ (hCn G₀ N hG₀) ?_) hS₀⟩
  · rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hne)
  · exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card)
      fun h => hne (Subgroup.eq_top_of_card_eq N h)

end HPT

end
