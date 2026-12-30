-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.BinaryLine
public import HPT.Sector

/-! # `SL₂(q)` for `q ≡ 1 (mod 12)` and `PSL₂(q)` for `q ≡ 1 (mod 24)`

A design over the diagonal torus fills the exterior cells of the unitriangular group on any number of
points, since any three exterior cells can be filled (Lemma 27). The paper uses such a template for these
groups on five and eight points (Section 4.5). For `q ≡ 1 (mod 24)` it serves on four and six points as
well, in place of the torus double cosets of Section 4.4. The theorems quoted from the
literature enter as explicit hypotheses. -/

@[expose] public section

universe u

namespace HPT

/-- In a group with cyclic Sylow 2-subgroups every commutator has odd order. -/
theorem CyclicSylow2.odd_commutator {G : Type u} [Group G] [Finite G] (h : CyclicSylow2 G) (x y : G) :
    Odd (orderOf (x * y * x⁻¹ * y⁻¹)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨O, hOn, hOmem, hO, hpow⟩ := h.oddCore
  rw [← hOmem]
  obtain ⟨P, hP⟩ := h
  let f : P →* G ⧸ O := (QuotientGroup.mk' O).comp P.toSubgroup.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have h1 : (a : G) ∈ O := (QuotientGroup.eq_one_iff _).1 ha
    obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.1 P.isPGroup a
    have h2 : orderOf (a : G) = 2 ^ m := by rw [Subgroup.orderOf_coe]; exact hm
    exact Subtype.ext (eq_one_of_two_pow_odd h2 ((hOmem _).1 h1) dvd_rfl)
  have hQ : IsPGroup 2 (G ⧸ O) := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m, hm⟩ := hpow z
    exact ⟨m, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hm⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hQ
  have hdvd : Nat.card (G ⧸ O) ∣ Nat.card P := by
    rw [hm, P.card_eq_multiplicity]
    refine pow_dvd_pow 2 ((Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 ?_)
    rw [← hm]
    exact O.card_quotient_dvd_card
  have hbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2
    ⟨hf, le_antisymm (Nat.card_le_card_of_injective f hf) (Nat.le_of_dvd Nat.card_pos hdvd)⟩
  have hcomm : ∀ a b : G ⧸ O, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := hbij.2 a
    obtain ⟨b, rfl⟩ := hbij.2 b
    let _ : CommGroup P := IsCyclic.commGroup
    rw [← map_mul, ← map_mul, mul_comm a b]
  rw [← QuotientGroup.eq_one_iff]
  have h1 := hcomm x y
  change (x : G ⧸ O) * y * (x : G ⧸ O)⁻¹ * (y : G ⧸ O)⁻¹ = 1
  rw [h1]
  group

/-- The four values needed below, at order divisible by twelve. -/
theorem Satisfies.four_values {H : Type u} [Group H] (hs : Satisfies H) (h12 : 12 ∣ Nat.card H) :
    F 4 H ∧ F 5 H ∧ F 6 H ∧ F 8 H := by
  have h2 : Even (Nat.card H) := even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h12)
  have h3 : 3 ∣ Nat.card H := Dvd.dvd.trans (by norm_num) h12
  refine ⟨hs.four h2, (hs.five_eight h2 h3).1, ?_, (hs.five_eight h2 h3).2⟩
  exact hs 6 1 (by norm_num) le_rfl ⟨Or.inl (h2.mul_right 1), Or.inl (h3.mul_right 1), fun h => by
    omega⟩

namespace Line

variable {k : Type u} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k

/-- The diagonal matrix with entries `a` and `a⁻¹`. -/
def dg (a : kˣ) : SL₂ := mk a 0 0 (a⁻¹ : kˣ) (by rw [Units.mul_inv]; ring)

theorem dg_mul (a b : kˣ) : dg (a * b) = dg a * dg b := by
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
    ring

variable (k) in
/-- The diagonal torus, as a homomorphism into the normalizer of `U`. -/
def dgHom : kˣ →* Subgroup.normalizer (U k : Set SL₂) where
  toFun := fun a => ⟨dg a, (mem_normalizer_U _).2 rfl⟩
  map_one' := Subtype.ext (ext4 rfl rfl rfl (by change ((1⁻¹ : kˣ) : k) = 1; simp))
  map_mul' := fun a b => Subtype.ext (dg_mul a b)

theorem dgHom_injective : Function.Injective (dgHom k) := fun a b h => Units.ext (by
  have h1 : dg a = dg b := congrArg Subtype.val h
  have h2 : (dg a).1 0 0 = (dg b).1 0 0 := by rw [h1]
  exact h2)

/-- The matrix with rows `(0, -1)` and `(1, 0)`. -/
def wl : SL₂ := mk 0 (-1) 1 0 (by ring)

theorem dg_commutator (a : kˣ) : dg a * wl * (dg a)⁻¹ * wl⁻¹ = dg (a * a) := by
  have h : dg a * wl * (dg a)⁻¹ = dg (a * a) * wl := by
    rw [mul_inv_eq_iff_eq_mul]
    refine ext4 ?_ ?_ ?_ ?_ <;>
      simp only [mul00, mul01, mul10, mul11] <;>
      simp [dg, wl, mk]
  rw [h, mul_inv_cancel_right]

/-- **The exterior cells of `SL₂(q)`** have a filling on `v` points if the multiplicative group of the
field has a design of triples on `v` points. -/
theorem exterior_fills_of_units [Finite k] {v : ℕ} (h : F v kˣ) :
    Fills (Fin v) ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) := by
  classical
  have hX : ∀ g : SL₂, g ∈ ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) ↔ g.1 1 0 ≠ 0 :=
    fun g => not_congr (mem_normalizer_U g)
  let ρ : SL₂ → kˣ := fun g => if hg : g.1 1 0 ≠ 0 then Units.mk0 _ hg else 1
  have hρ : ∀ g : SL₂, ∀ hg : g.1 1 0 ≠ 0, ρ g = Units.mk0 _ hg := fun g hg => dite_eq_left hg
  have hset : ∀ r : kˣ, {q : SL₂ | q ∈ ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) ∧ ρ q = r} =
      {g : SL₂ | ∃ _ : PUnit.{u + 1}, g.1 1 0 = r} := by
    intro r
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      rw [hX] at h1
      rw [hρ g h1] at h2
      exact ⟨⟨⟩, congrArg Units.val h2⟩
    · rintro ⟨-, h1⟩
      have h2 : g.1 1 0 ≠ 0 := by rw [h1]; exact r.ne_zero
      exact ⟨(hX g).2 h2, by rw [hρ g h2]; exact Units.ext h1⟩
  refine fills_of_cells ρ (fun g hg => ?_) (fun r₀ r₁ r₂ => ?_) h
  · rw [hX] at hg ⊢
    rw [inv10]
    exact neg_ne_zero.2 hg
  · obtain ⟨ι, hι, a, ha, hprod⟩ := linear_filling_family (k := k) (M := PUnit.{u + 1})
      (fun i _ => ((![r₀, r₁, -r₂] i : kˣ) : k)) (fun _ _ _ _ => rfl) (fun i _ => Units.ne_zero _)
    refine ⟨ι, hι, a, ?_, ?_, ?_, hprod⟩
    · rw [hset]
      exact ha 0
    · rw [hset]
      exact ha 1
    · have h1 : {q : SL₂ | q ∈ ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) ∧ ρ q⁻¹ = r₂} =
          {g : SL₂ | ∃ _ : PUnit.{u + 1}, g.1 1 0 = ((-r₂ : kˣ) : k)} := by
        ext g
        have h2 := Set.ext_iff.1 (hset r₂) g⁻¹
        constructor
        · rintro ⟨h3, h4⟩
          have h5 : g⁻¹ ∈ ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) := by
            rw [hX] at h3 ⊢
            rw [inv10]
            exact neg_ne_zero.2 h3
          obtain ⟨-, h6⟩ := h2.1 ⟨h5, h4⟩
          rw [inv10] at h6
          exact ⟨⟨⟩, by rw [Units.val_neg, ← h6, neg_neg]⟩
        · rintro ⟨-, h3⟩
          obtain ⟨h5, h6⟩ := h2.2 ⟨⟨⟩, by rw [inv10, h3, Units.val_neg, neg_neg]⟩
          refine ⟨?_, h6⟩
          rw [hX, h3]
          exact Units.ne_zero _
      rw [h1]
      exact ha 2

/-- **The groups `SL₂(q)`, `q ≡ 1 (mod 12)`,** satisfy the conjecture. The quoted results, as
hypotheses, are those of `solvable_satisfies`. -/
theorem split_line_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    [Finite k] (hk : 12 ∣ Nat.card k - 1) : Satisfies SL₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := Subgroup.normalizer (U k : Set SL₂)
  have hu : 12 ∣ Nat.card kˣ := by rwa [Nat.card_units]
  have hB : 12 ∣ Nat.card B := hu.trans (Subgroup.card_dvd_of_injective _ dgHom_injective)
  have hus : Satisfies kˣ :=
    solvable_satisfies hHP h23 h3' h4568 kˣ (Group.isSolvable_of_comm mul_comm)
  have hBs : Satisfies B := solvable_satisfies hHP h23 h3' h4568 B isSolvable_normalizer
  obtain ⟨u4, u5, u6, u8⟩ := hus.four_values hu
  obtain ⟨b4, b5, b6, b8⟩ := hBs.four_values hB
  -- a commutator of even order
  have hc : ¬ CyclicSylow2 SL₂ := by
    intro hc
    obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
    have h1 := hc.odd_commutator (dg a) wl
    rw [dg_commutator] at h1
    have h2 : orderOf (dg (a * a)) = orderOf (a * a) := by
      rw [← orderOf_injective (dgHom k) dgHom_injective, ← Subgroup.orderOf_coe]
      rfl
    have h4 : orderOf (a * a) = Nat.card kˣ / 2 := by
      rw [← pow_two, orderOf_pow' a two_ne_zero, ha,
        Nat.gcd_eq_right (Dvd.dvd.trans (by norm_num) hu)]
    rw [h2, h4] at h1
    obtain ⟨m, hm⟩ := hu
    rw [hm, show 12 * m / 2 = 2 * (3 * m) by omega] at h1
    exact absurd h1 (Nat.not_odd_iff_even.2 (even_two_mul _))
  exact h4568 _ hc ((Dvd.dvd.trans (by norm_num) hB).trans B.card_subgroup_dvd_card)
    (F_of_subgroup_of_fills B b4 (exterior_fills_of_units u4))
    (F_of_subgroup_of_fills B b5 (exterior_fills_of_units u5))
    (F_of_subgroup_of_fills B b6 (exterior_fills_of_units u6))
    (F_of_subgroup_of_fills B b8 (exterior_fills_of_units u8))

end Line

end HPT

end
