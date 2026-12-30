-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Exterior
public import HPT.RankOne

/-! # Four and six points for `SL₂(2^m)` and for groups of Suzuki type (Sections 4.1 and 4.3) -/

@[expose] public section

universe u

namespace HPT

namespace Line

variable {k : Type u} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k

theorem u_mul (s t : k) : u s * u t = u (s + t) := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [mul00]
    change (1 : k) * 1 + s * 0 = 1
    ring
  · rw [mul01]
    change (1 : k) * t + s * 1 = s + t
    ring
  · rw [mul10]
    change (0 : k) * 1 + 1 * 0 = 0
    ring
  · rw [mul11]
    change (0 : k) * t + 1 * 1 = 1
    ring

theorem u_zero : u (0 : k) = 1 := ext4 rfl rfl rfl rfl

theorem u_inj {s t : k} (h : u s = u t) : s = t := by
  rw [← u01 s, h, u01]

theorem eq_u {g : SL₂} (h : g ∈ U k) : g = u (g.1 0 1) := ext4 h.1 rfl h.2.1 h.2.2

/-- Every exterior cell has a seed that uses it in all three positions. -/
theorem exterior_seeds : ∃ x y z : {e : k // e ≠ 0} → SL₂,
    ExteriorSeeds (U k) ((Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ) x y z := by
  have hinv : ∀ e : {e : k // e ≠ 0}, e.1 * e.1⁻¹ = 1 := fun e => mul_inv_cancel₀ e.2
  let x : {e : k // e ≠ 0} → SL₂ := fun e => mk 0 (-e.1⁻¹) e.1 0 (by linear_combination hinv e)
  let y : {e : k // e ≠ 0} → SL₂ := fun e => mk (-1) (-e.1⁻¹) e.1 0 (by linear_combination hinv e)
  let z : {e : k // e ≠ 0} → SL₂ := fun e => (x e * y e)⁻¹
  have hx : ∀ e, (x e).1 1 0 = e.1 := fun e => rfl
  have hy : ∀ e, (y e).1 1 0 = e.1 := fun e => rfl
  have hz : ∀ e, (z e).1 1 0 = e.1 := fun e => by
    change ((x e * y e)⁻¹).1 1 0 = _
    rw [inv10, mul10]
    change -(e.1 * -1 + 0 * _) = _
    ring
  have hfree : ∀ w : {e : k // e ≠ 0} → SL₂, (∀ e, (w e).1 1 0 = e.1) →
      ∀ e, FreeCell (U k) (U k) (w e) := fun w hw e => exterior_free (by rw [hw]; exact e.2)
  have hsub : ∀ w : {e : k // e ≠ 0} → SL₂, (∀ e, (w e).1 1 0 = e.1) →
      ∀ e, cell (U k) (U k) (w e) ⊆ (Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ := by
    intro w hw e g hg h
    rw [exterior_cell (by rw [hw]; exact e.2), hw] at hg
    exact e.2 (hg.symm.trans ((mem_normalizer_U g).1 h))
  have honce : ∀ w : {e : k // e ≠ 0} → SL₂, (∀ e, (w e).1 1 0 = e.1) →
      ∀ g ∈ (Subgroup.normalizer (U k : Set SL₂) : Set SL₂)ᶜ, ∃! e, g ∈ cell (U k) (U k) (w e) := by
    intro w hw g hg
    have hg0 : g.1 1 0 ≠ 0 := fun h => hg ((mem_normalizer_U g).2 h)
    refine ⟨⟨g.1 1 0, hg0⟩, (exterior_cell (by rw [hw]; exact hg0) g).2 (hw ⟨g.1 1 0, hg0⟩).symm,
      fun e he => ?_⟩
    have he : g ∈ cell (U k) (U k) (w e) := he
    rw [exterior_cell (by rw [hw]; exact e.2), hw] at he
    exact Subtype.ext he.symm
  exact ⟨x, y, z, fun e => mul_inv_cancel _, hfree x hx, hfree y hy, hfree z hz, hsub x hx, hsub y hy,
    hsub z hz, honce x hx, honce y hy, honce z hz⟩

/-- **The groups `SL₂(2^m)`.** Let `k` be a finite field of characteristic two with more than two
elements, and let `B` be the normalizer of the unitriangular group. Then `F_4` and `F_6` pass from
the solvable group `B` to `SL₂(k)`. -/
theorem binary_line [Finite k] [CharP k 2] (hk : 2 < Nat.card k) :
    (F 4 (Subgroup.normalizer (U k : Set SL₂)) → F 4 SL₂) ∧
      (F 6 (Subgroup.normalizer (U k : Set SL₂)) → F 6 SL₂) := by
  obtain ⟨s, hs0, hs1⟩ : ∃ s : k, s ≠ 0 ∧ s ≠ 1 := by
    by_contra h
    push Not at h
    have : Function.Surjective fun b : Bool => if b then (1 : k) else 0 := by
      intro s
      by_cases hs : s = 0
      · exact ⟨false, hs.symm⟩
      · exact ⟨true, (h s hs).symm⟩
    have h1 := Nat.card_le_card_of_surjective _ this
    have hB : Nat.card Bool = 2 := by simp
    omega
  have htwo : ∀ t : k, u t * u t = 1 := fun t => by
    rw [u_mul, CharTwo.add_self_eq_zero, u_zero]
  obtain ⟨x, y, z, hE⟩ := exterior_seeds (k := k)
  refine exterior_lift (U := U k) (c := u 1) (α := u s) Subgroup.le_normalizer (u_mem 1) ?_ (htwo 1) ?_
    (u_mem s) ?_ ?_ (Or.inl (htwo s)) hE
  · intro h
    exact one_ne_zero (u_inj (h.trans u_zero.symm))
  · intro g hg
    rw [eq_u hg, u_mul, u_mul, add_comm]
  · intro h
    exact hs0 (u_inj (h.trans u_zero.symm))
  · intro h
    exact hs1 (u_inj h)

end Line

/-- **Groups of Suzuki type.** Let `U` and `T` be subgroups of a finite group `G`, where `T` is
abelian of odd order and normalizes `U`, put `B = U T`, and let `w` be an involution that normalizes
`T`. Suppose the double cosets `U a w U`, for `a` in `T`, are free and partition the complement of `B`. Then `F_4` and `F_6` pass from `B` to `G`. The Suzuki groups satisfy the hypotheses by
the quoted Lemma on their action. -/
theorem suzuki_type {G : Type u} [Group G] [Finite G] {B U T : Subgroup G} (hUB : U ≤ B)
    (hB : ∀ b ∈ B, ∃ v ∈ U, ∃ a ∈ T, b = v * a)
    (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hTo : Odd (Nat.card T))
    (hTU : ∀ a ∈ T, ∀ v ∈ U, a * v * a⁻¹ ∈ U) {w : G} (hw : w * w = 1)
    (hwT : ∀ a ∈ T, w * a * w ∈ T) (hfree : ∀ a ∈ T, FreeCell U U (a * w))
    (hpart : ∀ g, g ∉ B ↔ ∃ a ∈ T, g ∈ cell U U (a * w))
    (hdisj : ∀ a ∈ T, ∀ b ∈ T, ∀ g, g ∈ cell U U (a * w) → g ∈ cell U U (b * w) → a = b)
    {c α : G} (hcU : c ∈ U) (hc1 : c ≠ 1) (hc : c * c = 1) (hcc : ∀ v ∈ U, v * c = c * v)
    (hαU : α ∈ U) (hα1 : α ≠ 1) (hαc : α ≠ c) (hα2 : α * α = 1 ∨ α * α = c) :
    (F 4 B → F 4 G) ∧ (F 6 B → F 6 G) := by
  have hsq : ∀ a : T, ∃ m : ℕ, ((a * a) ^ m : T) = a := by
    intro a
    obtain ⟨m, hm⟩ := hTo.of_dvd_nat (orderOf_dvd_natCard a)
    refine ⟨m + 1, ?_⟩
    rw [← pow_two, ← pow_mul, show 2 * (m + 1) = orderOf a + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  -- the conjugate of `c` by `w` is outside `B`
  have hcw : w * c * w ∉ B := by
    intro h
    obtain ⟨v, hv, a, ha, hva⟩ := hB _ h
    have h1 : v * a * (v * a) = 1 := by
      rw [← hva]
      calc w * c * w * (w * c * w) = w * c * (w * w) * c * w := by group
        _ = w * (c * c) * w := by rw [hw]; group
        _ = 1 := by rw [hc, mul_one, hw]
    have h2 : a * a ∈ U := by
      have : a * a = (v * (a * v * a⁻¹))⁻¹ := by
        have h3 : v * (a * v * a⁻¹) * (a * a) = 1 := by
          rw [← h1]
          group
        exact (inv_eq_of_mul_eq_one_right h3).symm
      rw [this]
      exact U.inv_mem (U.mul_mem hv (hTU a ha v hv))
    obtain ⟨m, hm⟩ := hsq ⟨a, ha⟩
    have h3 : a ∈ U := by
      have : (a * a) ^ m = a := congrArg Subtype.val hm
      rw [← this]
      exact U.pow_mem h2 m
    refine hc1 (hfree 1 T.one_mem c hcU ?_)
    have h4 : (1 * w)⁻¹ * c * (1 * w) = w * c * w := by
      rw [one_mul, inv_eq_of_mul_eq_one_right hw]
    rw [h4, hva]
    exact U.mul_mem hv h3
  obtain ⟨d, hd, u₁, hu₁, u₂, hu₂, hcd⟩ := (hpart _).1 hcw
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  -- lists that meet every cell once
  have key : ∀ (r : T → G) (τ : T → T), Function.Bijective τ →
      (∀ a, r a ∈ cell U U ((τ a : G) * w)) → (∀ a, FreeCell U U (r a)) ∧
        (∀ a, cell U U (r a) ⊆ (B : Set G)ᶜ) ∧ ∀ g ∈ (B : Set G)ᶜ, ∃! a, g ∈ cell U U (r a) := by
    intro r τ hτ hr
    refine ⟨fun a => (hfree _ (τ a).2).of_mem (hr a), fun a g hg => ?_, fun g hg => ?_⟩
    · rw [cell_eq_of_mem (hr a)] at hg
      exact (hpart g).2 ⟨_, (τ a).2, hg⟩
    · obtain ⟨t, ht, hgt⟩ := (hpart g).1 hg
      obtain ⟨a, ha⟩ := hτ.2 ⟨t, ht⟩
      refine ⟨a, ?_, fun a' ha' => ?_⟩
      · change g ∈ cell U U (r a)
        rw [cell_eq_of_mem (hr a), ha]
        exact hgt
      · have ha' : g ∈ cell U U (r a') := ha'
        rw [cell_eq_of_mem (hr a')] at ha'
        exact hτ.1 (Subtype.ext ((hdisj _ (τ a').2 _ ht g ha' hgt).trans
          (congrArg Subtype.val ha).symm))
  let x : T → G := fun a => a * w
  let y : T → G := fun a => c * (a * w)
  let z : T → G := fun a => (x a * y a)⁻¹
  let τ : T → T := fun a => ⟨w * ((a : G) * a * d)⁻¹ * w,
    hwT _ (T.inv_mem (T.mul_mem (T.mul_mem a.2 a.2) hd))⟩
  have hτ : Function.Bijective τ := by
    refine Finite.injective_iff_bijective.1 fun a b h => ?_
    have h1 : w * ((a : G) * a * d)⁻¹ * w = w * ((b : G) * b * d)⁻¹ * w := congrArg Subtype.val h
    have h2 : (a : G) * a = b * b :=
      mul_right_cancel (inv_injective (mul_left_cancel (mul_right_cancel h1)))
    have h3 : a ^ 2 = b ^ 2 := by
      rw [pow_two, pow_two]
      exact Subtype.ext h2
    exact (powCoprime (Nat.coprime_two_right.2 hTo)).injective h3
  have hz : ∀ a, z a ∈ cell U U ((τ a : G) * w) := by
    intro a
    have ha' := hwT a a.2
    have hv := hTU a a.2 u₁ hu₁
    have hu := hTU _ (T.inv_mem ha') u₂ hu₂
    rw [inv_inv] at hu
    have h1 : x a * y a = (a * u₁ * (a : G)⁻¹) * (a * a * d * w) *
        ((w * a * w)⁻¹ * u₂ * (w * a * w)) := by
      have e1 : x a * y a = a * (w * c * w) * (w * a * w) := by
        calc (a : G) * w * (c * (a * w)) = a * (w * c * 1 * (a * w)) := by group
          _ = a * (w * c * (w * w) * (a * w)) := by rw [hw]
          _ = _ := by group
      have e2 : (a : G) * a * d * w * (w * a * w)⁻¹ = a * (d * w) := by
        calc (a : G) * a * d * w * (w * a * w)⁻¹ = a * (a * d) * (w * w⁻¹) * (a : G)⁻¹ * w⁻¹ := by
              group
          _ = a * (d * a) * (w * w⁻¹) * (a : G)⁻¹ * w := by rw [hTc a a.2 d hd, hwi]
          _ = _ := by group
      rw [e1, hcd]
      calc (a : G) * (u₁ * (d * w) * u₂) * (w * a * w) =
            a * u₁ * (a : G)⁻¹ * (a * (d * w)) * u₂ * (w * a * w) := by group
        _ = _ := by rw [← e2]; group
    refine ⟨_, U.inv_mem hu, _, U.inv_mem hv, ?_⟩
    change (x a * y a)⁻¹ = _ * (w * ((a : G) * a * d)⁻¹ * w * w) * _
    have h5 : w * ((a : G) * a * d)⁻¹ * w * w = w⁻¹ * ((a : G) * a * d)⁻¹ := by
      rw [mul_assoc (w * _), hw, mul_one, hwi]
    rw [h5, h1]
    group
  obtain ⟨x1, x2, x3⟩ := key x id Function.bijective_id fun a => ⟨1, U.one_mem, 1, U.one_mem, by
    change (a : G) * w = 1 * (a * w) * 1
    group⟩
  obtain ⟨y1, y2, y3⟩ := key y id Function.bijective_id fun a => ⟨c, hcU, 1, U.one_mem, by
    change c * ((a : G) * w) = c * (a * w) * 1
    group⟩
  obtain ⟨z1, z2, z3⟩ := key z τ hτ hz
  exact exterior_lift hUB hcU hc1 hc hcc hαU hα1 hαc hα2
    (⟨fun a => mul_inv_cancel _, x1, y1, z1, x2, y2, z2, x3, y3, z3⟩ :
      ExteriorSeeds U ((B : Set G)ᶜ) x y z)

end HPT

end
