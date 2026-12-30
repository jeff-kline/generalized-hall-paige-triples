-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Binary
public import HPT.Solvable
public import HPT.Template

/-! # The groups `SL₂(q)` for `q` a power of four (Section 4.3)

The theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

namespace HPT

/-- A union of free exterior cells of `U`, closed under inversion, has a filling on four points. -/
theorem ExteriorSeeds.fills_four {G : Type u} [Group G] [Finite G] {U : Subgroup G} {X : Set G}
    {I : Type u} {x y z : I → G} (hE : ExteriorSeeds U X x y z) (hinv : ∀ g ∈ X, g⁻¹ ∈ X) {c : G}
    (hcU : c ∈ U) (hc1 : c ≠ 1) (hc : c * c = 1) (hcc : ∀ u ∈ U, u * c = c * u) :
    Fills (Fin 4) X := by
  have hmul : ∀ g ∈ X, ∀ u ∈ U, ∀ v ∈ U, u * g * v ∈ X := by
    intro g hg u hu v hv
    obtain ⟨i, hi, -⟩ := hE.once_x g hg
    have hi : g ∈ cell U U (x i) := hi
    refine hE.sub_x i ?_
    rw [← cell_eq_of_mem hi]
    exact ⟨u, hu, v, hv, rfl⟩
  have hX : FourCells c X := by
    refine ⟨hc1, hc, fun g hg => ?_, fun g hg => ?_, hinv, fun g hg h => ?_⟩
    · have := hmul g hg c hcU 1 U.one_mem
      rwa [mul_one] at this
    · have := hmul g hg 1 U.one_mem c hcU
      rwa [one_mul] at this
    · obtain ⟨i, ⟨h', hh, k, hk, rfl⟩, -⟩ := hE.once_x g hg
      have e : c * h' * x i * (k * c) = h' * x i * k := by
        rw [← h]
        group
      exact hc1 (mul_eq_right.1
        ((hE.free_x i).unique (U.mul_mem hcU hh) hh (U.mul_mem hk hcU) hk e).1)
  obtain ⟨L, a, b, d, hL⟩ := hE.refine hcU hc hcc
  exact free_four hX hL

namespace Line

variable {k : Type u} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k

/-- The matrices whose lower left entry satisfies `P`. -/
def ext (P : k → Prop) : Set SL₂ := {g | P (g.1 1 0)}

/-- Seeds for a union of exterior cells, each cell used in all three positions. -/
theorem exterior_seeds_on (P : k → Prop) (hP : ∀ e, P e → e ≠ 0) :
    ∃ x y z : {e : k // P e} → SL₂, ExteriorSeeds (U k) (ext P) x y z := by
  have hinv : ∀ e : {e : k // P e}, e.1 * e.1⁻¹ = 1 := fun e => mul_inv_cancel₀ (hP _ e.2)
  let x : {e : k // P e} → SL₂ := fun e => mk 0 (-e.1⁻¹) e.1 0 (by linear_combination hinv e)
  let y : {e : k // P e} → SL₂ := fun e => mk (-1) (-e.1⁻¹) e.1 0 (by linear_combination hinv e)
  let z : {e : k // P e} → SL₂ := fun e => (x e * y e)⁻¹
  have hx : ∀ e, (x e).1 1 0 = e.1 := fun e => rfl
  have hy : ∀ e, (y e).1 1 0 = e.1 := fun e => rfl
  have hz : ∀ e, (z e).1 1 0 = e.1 := fun e => by
    change ((x e * y e)⁻¹).1 1 0 = _
    rw [inv10, mul10]
    change -(e.1 * -1 + 0 * _) = _
    ring
  have hfree : ∀ w : {e : k // P e} → SL₂, (∀ e, (w e).1 1 0 = e.1) →
      ∀ e, FreeCell (U k) (U k) (w e) := fun w hw e => exterior_free (by rw [hw]; exact hP _ e.2)
  have hcell : ∀ w : {e : k // P e} → SL₂, (∀ e, (w e).1 1 0 = e.1) → ∀ e g,
      g ∈ cell (U k) (U k) (w e) ↔ g.1 1 0 = e.1 := fun w hw e g => by
    rw [exterior_cell (by rw [hw]; exact hP _ e.2), hw]
  have hsub : ∀ w : {e : k // P e} → SL₂, (∀ e, (w e).1 1 0 = e.1) →
      ∀ e, cell (U k) (U k) (w e) ⊆ ext P := by
    intro w hw e g hg
    rw [hcell w hw] at hg
    change P (g.1 1 0)
    rw [hg]
    exact e.2
  have honce : ∀ w : {e : k // P e} → SL₂, (∀ e, (w e).1 1 0 = e.1) →
      ∀ g ∈ ext P, ∃! e, g ∈ cell (U k) (U k) (w e) := by
    intro w hw g hg
    refine ⟨⟨g.1 1 0, hg⟩, (hcell w hw _ g).2 rfl, fun e he => ?_⟩
    exact Subtype.ext ((hcell w hw e g).1 he).symm
  exact ⟨x, y, z, fun e => mul_inv_cancel _, hfree x hx, hfree y hy, hfree z hz, hsub x hx, hsub y hy,
    hsub z hz, honce x hx, honce y hy, honce z hz⟩

/-- Fill three equal families of exterior cells, matching the cells in any way. -/
theorem linear_filling_family [Finite k] {M : Type u} [Finite M] (e : Fin 3 → M → k)
    (he : ∀ a, Function.Injective (e a)) (h0 : ∀ a m, e a m ≠ 0) :
    ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → SL₂),
      (∀ i, Set.BijOn (a i) Set.univ {g : SL₂ | ∃ m, g.1 1 0 = e i m}) ∧
        ∀ r, a 0 r * a 1 r * a 2 r = 1 := by
  have h1 : ∀ m, Fillable {g : SL₂ | g.1 1 0 = e 0 m} {g : SL₂ | g.1 1 0 = e 1 m}
      {g : SL₂ | g.1 1 0 = e 2 m} := by
    intro m
    let w : Fin 3 → SL₂ := fun i => mk 0 (-(e i m)⁻¹) (e i m) 0
      (by linear_combination mul_inv_cancel₀ (h0 i m))
    have hw : ∀ i, (w i).1 1 0 ≠ 0 := fun i => h0 i m
    have hc : ∀ i, cell (U k) (U k) (w i) = {g : SL₂ | g.1 1 0 = e i m} := fun i =>
      Set.ext fun g => exterior_cell (hw i) g
    rw [← hc, ← hc, ← hc]
    exact linear_filling (hw 0) (hw 1) (hw 2)
  choose ι a b c ha hb hc habc using h1
  have hfin : ∀ m, Finite (ι m) := fun m =>
    Finite.of_injective (a m) (Set.injOn_univ.1 (ha m).injOn)
  have key : ∀ (i : Fin 3) (f : ∀ m, ι m → SL₂),
      (∀ m, Set.BijOn (f m) Set.univ {g : SL₂ | g.1 1 0 = e i m}) →
      Set.BijOn (fun r : Σ m, ι m => f r.1 r.2) Set.univ {g : SL₂ | ∃ m, g.1 1 0 = e i m} := by
    intro i f hf
    have h2 : ∀ m s, (f m s).1 1 0 = e i m := fun m s => (hf m).mapsTo (Set.mem_univ s)
    refine ⟨fun r _ => ⟨r.1, h2 _ _⟩, ?_, ?_⟩
    · rintro ⟨m, s⟩ - ⟨m', s'⟩ - h
      have h : f m s = f m' s' := h
      obtain rfl : m = m' := he i (by rw [← h2 m s, ← h2 m' s', h])
      rw [(hf m).injOn (Set.mem_univ s) (Set.mem_univ s') h]
    · rintro g ⟨m, hm⟩
      obtain ⟨s, -, hs⟩ := (hf m).surjOn hm
      exact ⟨⟨m, s⟩, Set.mem_univ _, hs⟩
  refine ⟨Σ m, ι m, inferInstance, ![fun r => a r.1 r.2, fun r => b r.1 r.2, fun r => c r.1 r.2],
    fun i => ?_, fun r => habc r.1 r.2⟩
  have three : i = 0 ∨ i = 1 ∨ i = 2 := by
    revert i
    decide
  rcases three with rfl | rfl | rfl
  · exact key 0 a ha
  · exact key 1 b hb
  · exact key 2 c hc

/-- The exterior cells of `SL₂(q)`, `q` a power of four, have fillings on five and eight points. -/
theorem exterior_fills [Finite k] [CharP k 2] (h3 : 3 ∣ Nat.card k - 1) :
    Fills (Fin 5) ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) ∧
      Fills (Fin 8) ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) := by
  obtain ⟨n, hn⟩ := h3
  have hcard : Nat.card {e : k // e ≠ 0} = Nat.card (Fin 3 × ULift.{u} (Fin n)) := by
    rw [Nat.card_prod, Nat.card_congr Equiv.ulift, Nat.card_fin, Nat.card_fin, ← hn,
      ← Nat.card_units, Nat.card_congr unitsEquivNeZero]
  let ε : {e : k // e ≠ 0} ≃ Fin 3 × ULift.{u} (Fin n) :=
    (Finite.equivFinOfCardEq hcard).trans (Finite.equivFin _).symm
  let X : Fin 3 → Set SL₂ := fun a => {g | ∃ m, g.1 1 0 = (ε.symm (a, m)).1}
  have hXu : {g : SL₂ | ∃ a, g ∈ X a} = (Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ := by
    ext g
    constructor
    · rintro ⟨a, m, h⟩ hg
      exact (ε.symm (a, m)).2 (h.symm.trans ((mem_normalizer_U g).1 hg))
    · intro hg
      have hg0 : g.1 1 0 ≠ 0 := fun h => hg ((mem_normalizer_U g).2 h)
      refine ⟨(ε ⟨_, hg0⟩).1, (ε ⟨_, hg0⟩).2, ?_⟩
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
  have hinv : ∀ a, ∀ g ∈ X a, g⁻¹ ∈ X a := by
    rintro a g ⟨m, hm⟩
    exact ⟨m, by rw [inv10, CharTwo.neg_eq, hm]⟩
  have h := fills_of_three_classes (X := X) (fun g a a' ⟨m, hm⟩ ⟨m', hm'⟩ => by
      have h1 := ε.symm.injective (Subtype.ext (hm.symm.trans hm'))
      exact congrArg Prod.fst h1) hinv fun c =>
    linear_filling_family (fun i m => (ε.symm (c i, m)).1) (fun i m m' h => by
      have h1 := ε.symm.injective (Subtype.ext h)
      exact congrArg Prod.snd h1) fun i m => (ε.symm (c i, m)).2
  rw [hXu] at h
  refine ⟨h.1, h.2 ?_⟩
  obtain ⟨x, y, z, hE⟩ := exterior_seeds_on (fun e : k => ∃ m, e = (ε.symm (0, m)).1)
    (by rintro _ ⟨m, rfl⟩; exact (ε.symm (0, m)).2)
  refine ExteriorSeeds.fills_four (c := u 1) hE (hinv 0) (u_mem 1) (fun h => ?_) ?_ fun g hg => ?_
  · exact one_ne_zero (u_inj (h.trans u_zero.symm))
  · rw [u_mul, CharTwo.add_self_eq_zero, u_zero]
  · rw [eq_u hg, u_mul, u_mul, add_comm]

/-- The normalizer of `U` is solvable. -/
theorem isSolvable_normalizer : Group.IsSolvable (Subgroup.normalizer (U k : Set SL₂)) := by
  let B := Subgroup.normalizer (U k : Set SL₂)
  let U' : Subgroup B := (U k).subgroupOf B
  have hU' : U'.Normal := Subgroup.normal_in_normalizer
  have h1 : Group.IsSolvable U' := Group.isSolvable_of_comm fun a b => by
    have ha : (a : B).1 ∈ U k := a.2
    have hb : (b : B).1 ∈ U k := b.2
    refine Subtype.ext (Subtype.ext ?_)
    change (a : B).1 * (b : B).1 = (b : B).1 * (a : B).1
    rw [eq_u ha, eq_u hb, u_mul, u_mul, add_comm]
  have h2 : Group.IsSolvable (B ⧸ U') := Group.isSolvable_of_comm fun p q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    change (a.1 * b.1)⁻¹ * (b.1 * a.1) ∈ U k
    have ha := (mem_normalizer_U a.1).1 a.2
    have hb := (mem_normalizer_U b.1).1 b.2
    have da := det_eq a.1
    have db := det_eq b.1
    rw [ha] at da
    rw [hb] at db
    refine ⟨?_, ?_, ?_⟩
    · rw [mul00, inv00, inv01, mul11, mul01, mul00, mul10, ha, hb]
      linear_combination (b.1.1 0 0 * b.1.1 1 1) * da + db
    · rw [mul10, inv10, inv11, mul10, mul00, mul10, mul00, ha, hb]
      ring
    · rw [mul11, inv10, inv11, mul10, mul00, mul11, mul01, ha, hb]
      linear_combination (b.1.1 0 0 * b.1.1 1 1) * da + db
  exact Group.isSolvable_of_subgroup_quotient U'

/-- The Sylow 2-subgroups of `SL₂(q)` and of the normalizer of `U`, for even `q > 2`, are not cyclic. -/
theorem not_cyclicSylow2 [Finite k] [CharP k 2] (hk2 : 2 < Nat.card k) :
    ¬ CyclicSylow2 SL₂ ∧ ¬ CyclicSylow2 (Subgroup.normalizer (U k : Set SL₂)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := Subgroup.normalizer (U k : Set SL₂)
  have hU2 : ∀ g : U k, g ^ 2 = 1 := fun g => Subtype.ext (by
    change (g : SL₂) ^ 2 = 1
    rw [pow_two, eq_u g.2, u_mul, CharTwo.add_self_eq_zero, u_zero])
  have hUp : IsPGroup 2 (U k) := fun g => ⟨1, by rw [pow_one]; exact hU2 g⟩
  have hUc : Nat.card (U k) = Nat.card k := (Nat.card_congr (Equiv.ofBijective
    (fun s : k => (⟨u s, u_mem s⟩ : U k)) ⟨fun s t h => u_inj (congrArg Subtype.val h),
      fun g => ⟨_, Subtype.ext (eq_u g.2).symm⟩⟩)).symm
  have hUn : ¬ IsCyclic (U k) := by
    intro h
    have h1 := Monoid.exponent_dvd_of_forall_pow_eq_one hU2
    rw [IsCyclic.exponent_eq_card, hUc] at h1
    exact absurd (Nat.le_of_dvd (by norm_num) h1) (not_le.2 hk2)
  have hcG : ¬ CyclicSylow2 SL₂ := fun h => hUn (h.isCyclic hUp (U k).subtype (U k).subtype_injective)
  have hUB : U k ≤ B := Subgroup.le_normalizer
  have hcB : ¬ CyclicSylow2 B := fun h => hUn (h.isCyclic hUp (Subgroup.inclusion hUB)
    (Subgroup.inclusion_injective hUB))
  exact ⟨hcG, hcB⟩

/-- **`SL₂(q)` for `q` a power of four.** Let `k` be a finite field of characteristic two whose
order `q` is one more than a multiple of three, that is, a power of four. Then `SL₂(k)` satisfies the
conjecture: for `v ≥ 4` and `t ≥ 1` a design exists exactly when the three conditions hold.

Quoted results, as hypotheses: `hHP` is the Hall--Paige theorem, `h23` the known case of groups of
order `2 ^ a * 3 ^ b`, `h3'` the known case of solvable groups of order prime to three, and `h4568`
the reduction to `v = 4, 5, 6, 8`. -/
theorem binary_line_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    [Finite k] [CharP k 2] (h3 : 3 ∣ Nat.card k - 1) : Satisfies SL₂ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let B := Subgroup.normalizer (U k : Set SL₂)
  have hk2 : 2 < Nat.card k := by
    have h1 : 1 < Nat.card k := Finite.one_lt_card
    obtain ⟨n, hn⟩ := h3
    omega
  obtain ⟨hcG, hcB⟩ := not_cyclicSylow2 (k := k) hk2
  have hcB : ¬ CyclicSylow2 B := hcB
  -- an element of order three
  have hB3 : 3 ∣ Nat.card B := by
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := kˣ) 3 (by rwa [Nat.card_units])
    let d : kˣ → SL₂ := fun w => mk w 0 0 (w⁻¹ : kˣ) (by rw [Units.mul_inv]; ring)
    let D : kˣ →* B :=
      { toFun := fun w => ⟨d w, (mem_normalizer_U _).2 rfl⟩
        map_one' := Subtype.ext (ext4 rfl rfl rfl (by change ((1⁻¹ : kˣ) : k) = 1; simp))
        map_mul' := fun a b => Subtype.ext (by
          change d (a * b) = d a * d b
          refine ext4 ?_ ?_ ?_ ?_
          · rw [mul00]
            change ((a * b : kˣ) : k) = a * b + 0 * 0
            rw [Units.val_mul]
            ring
          · rw [mul01]
            change (0 : k) = a * 0 + 0 * (b⁻¹ : kˣ)
            ring
          · rw [mul10]
            change (0 : k) = 0 * b + (a⁻¹ : kˣ) * 0
            ring
          · rw [mul11]
            change (((a * b)⁻¹ : kˣ) : k) = 0 * 0 + (a⁻¹ : kˣ) * (b⁻¹ : kˣ)
            rw [mul_inv, Units.val_mul]
            ring) }
    have hD : Function.Injective D := fun a b h => Units.ext (by
      have h1 : d a = d b := congrArg Subtype.val h
      have h2 : (d a).1 0 0 = (d b).1 0 0 := by rw [h1]
      exact h2)
    rw [← hw, ← orderOf_injective D hD w]
    exact orderOf_dvd_natCard _
  have hG3 : 3 ∣ Nat.card SL₂ := hB3.trans B.card_subgroup_dvd_card
  have hBs : Satisfies B := solvable_satisfies hHP h23 h3' h4568 B isSolvable_normalizer
  have hBe := even_of_not_cyclicSylow2 hcB
  obtain ⟨h5, h8⟩ := hBs.five_eight hBe hB3
  have h6 : F 6 B := hBs 6 1 (by norm_num) le_rfl ⟨Or.inl (hBe.mul_right 1), Or.inr (by decide),
    fun h => by
      have := four_dvd_of_not_cyclicSylow2 hcB
      omega⟩
  obtain ⟨g4, g6⟩ := binary_line (k := k) hk2
  obtain ⟨e5, e8⟩ := exterior_fills h3
  exact h4568 _ hcG hG3 (g4 (hBs.four hBe)) (F_of_subgroup_of_fills B h5 e5) (g6 h6)
    (F_of_subgroup_of_fills B h8 e8)

end Line

end HPT

end
