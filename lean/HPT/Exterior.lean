-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Latin
public import HPT.FreeFour
public import HPT.FreeSix

/-! # From a subgroup to the whole group through free exterior cells (Sections 3.2 and 4.1) -/

@[expose] public section

universe u

namespace HPT

variable {G : Type u} [Group G]

/-- Fill a subgroup and its complement separately. -/
theorem F_of_subgroup_of_fills {v : ℕ} (B : Subgroup G) (h : F v B)
    (h' : Fills (Fin v) ((B : Set G)ᶜ)) : F v G := by
  obtain ⟨ι, hι, S, g, hS, hd⟩ := h
  obtain ⟨κ, hκ, T, l, hT, hm, hl⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim S T, Sum.elim (fun r i => (g r i : G)) l, ?_, ?_⟩
  · rintro (r | r)
    · exact hS r
    · exact hT r
  intro i j hij x
  by_cases hx : x ∈ B
  · rw [← hd i j hij ⟨x, hx⟩]
    refine (Nat.card_congr (Equiv.ofBijective (fun r : {r : ι // i ∈ S r ∧ j ∈ S r ∧
      g r i * (g r j)⁻¹ = ⟨x, hx⟩} => (⟨Sum.inl r.1, r.2.1, r.2.2.1,
        congrArg Subtype.val r.2.2.2⟩ : {r : ι ⊕ κ // i ∈ Sum.elim S T r ∧ j ∈ Sum.elim S T r ∧
          Sum.elim (fun r i => (g r i : G)) l r i *
            (Sum.elim (fun r i => (g r i : G)) l r j)⁻¹ = x})) ⟨?_, ?_⟩)).symm
    · intro r r' h
      exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
    · rintro ⟨r | r, h1, h2, h3⟩
      · exact ⟨⟨r, h1, h2, Subtype.ext h3⟩, rfl⟩
      · have h3 : l r i * (l r j)⁻¹ = x := h3
        exact absurd hx (h3 ▸ hm i j hij r h1 h2)
  · rw [← hl i j hij x hx]
    refine (Nat.card_congr (Equiv.ofBijective (fun r : {r : κ // i ∈ T r ∧ j ∈ T r ∧
      l r i * (l r j)⁻¹ = x} => (⟨Sum.inr r.1, r.2⟩ : {r : ι ⊕ κ // i ∈ Sum.elim S T r ∧
        j ∈ Sum.elim S T r ∧ Sum.elim (fun r i => (g r i : G)) l r i *
            (Sum.elim (fun r i => (g r i : G)) l r j)⁻¹ = x})) ⟨?_, ?_⟩)).symm
    · intro r r' h
      exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
    · rintro ⟨r | r, h1, h2, h3⟩
      · have h3 : (g r i : G) * (g r j : G)⁻¹ = x := h3
        exact absurd (h3 ▸ (g r i * (g r j)⁻¹).2) hx
      · exact ⟨⟨r, h1, h2, h3⟩, rfl⟩

theorem FreeCell.unique {H K : Subgroup G} {x : G} (hx : FreeCell H K x) {h h' k k' : G}
    (hh : h ∈ H) (hh' : h' ∈ H) (hk : k ∈ K) (hk' : k' ∈ K) (e : h * x * k = h' * x * k') :
    h = h' ∧ k = k' := by
  have h1 : x⁻¹ * (h'⁻¹ * h) * x = k' * k⁻¹ := by
    have : h = h' * x * k' * k⁻¹ * x⁻¹ := by
      rw [← e]
      group
    rw [this]
    group
  have h2 := hx _ (H.mul_mem (H.inv_mem hh') hh) (h1 ▸ K.mul_mem hk' (K.inv_mem hk))
  rw [h2, mul_one, inv_mul_cancel] at h1
  exact ⟨(inv_mul_eq_one.1 h2).symm, (mul_inv_eq_one.1 h1.symm).symm⟩

theorem cell_eq_of_mem {U : Subgroup G} {x g : G} (hg : g ∈ cell U U x) :
    cell U U g = cell U U x := by
  obtain ⟨h, hh, k, hk, rfl⟩ := hg
  ext y
  constructor
  · rintro ⟨h', hh', k', hk', rfl⟩
    exact ⟨h' * h, U.mul_mem hh' hh, k * k', U.mul_mem hk hk', by group⟩
  · rintro ⟨h', hh', k', hk', rfl⟩
    exact ⟨h' * h⁻¹, U.mul_mem hh' (U.inv_mem hh), k⁻¹ * k', U.mul_mem (U.inv_mem hk) hk', by group⟩

theorem FreeCell.of_mem {U : Subgroup G} {x g : G} (hx : FreeCell U U x) (hg : g ∈ cell U U x) :
    FreeCell U U g := by
  obtain ⟨h, hh, k, hk, rfl⟩ := hg
  intro y hy h1
  have h2 : x⁻¹ * (h⁻¹ * y * h) * x ∈ U := by
    have : x⁻¹ * (h⁻¹ * y * h) * x = k * ((h * x * k)⁻¹ * y * (h * x * k)) * k⁻¹ := by group
    rw [this]
    exact U.mul_mem (U.mul_mem hk h1) (U.inv_mem hk)
  have h3 := hx _ (U.mul_mem (U.mul_mem (U.inv_mem hh) hy) hh) h2
  calc y = h * (h⁻¹ * y * h) * h⁻¹ := by group
    _ = 1 := by rw [h3]; group

/-- A list of seeds on the double cosets of `U` in `X`. The cells are free, and the list exhausts
them once in each position. -/
structure ExteriorSeeds (U : Subgroup G) (X : Set G) {I : Type u} (x y z : I → G) : Prop where
  prod : ∀ i, x i * y i * z i = 1
  free_x : ∀ i, FreeCell U U (x i)
  free_y : ∀ i, FreeCell U U (y i)
  free_z : ∀ i, FreeCell U U (z i)
  sub_x : ∀ i, cell U U (x i) ⊆ X
  sub_y : ∀ i, cell U U (y i) ⊆ X
  sub_z : ∀ i, cell U U (z i) ⊆ X
  once_x : ∀ g ∈ X, ∃! i, g ∈ cell U U (x i)
  once_y : ∀ g ∈ X, ∃! i, g ∈ cell U U (y i)
  once_z : ∀ g ∈ X, ∃! i, g ∈ cell U U (z i)

/-- Refine seeds on the double cosets of `U` to seeds on the double cosets of a central subgroup of
order two, by a Latin square on the quotient. -/
theorem ExteriorSeeds.refine {U : Subgroup G} {X : Set G} {I : Type u} {x y z : I → G}
    (hE : ExteriorSeeds U X x y z) {c : G} (hcU : c ∈ U) (hc : c * c = 1)
    (hcc : ∀ u ∈ U, u * c = c * u) : ∃ (L : Type u) (a b d : L → G), SeedList c X a b d := by
  let c' : U := ⟨c, hcU⟩
  let V : Subgroup U := Subgroup.zpowers c'
  have hcom : ∀ u : U, u * c' = c' * u := fun u => Subtype.ext (hcc u u.2)
  have hV : ∀ v : U, v ∈ V ↔ ∃ i, (v : G) = sg c i := by
    intro v
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : c' ^ (2 : ℤ) = 1 := by
        rw [zpow_two]
        exact Subtype.ext hc
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · refine ⟨0, ?_⟩
        change ((c' ^ (2 * m) : U) : G) = _
        rw [zpow_mul, h2, one_zpow, sg_zero]
        rfl
      · refine ⟨1, ?_⟩
        change ((c' ^ (2 * m + 1) : U) : G) = _
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one, sg_one]
    · rintro ⟨i, h⟩
      rcases zmod2_cases i with rfl | rfl
      · rw [sg_zero] at h
        rw [show v = 1 from Subtype.ext h]
        exact V.one_mem
      · rw [sg_one] at h
        rw [show v = c' from Subtype.ext h]
        exact Subgroup.mem_zpowers _
  have hVn : V.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := hn
    have : g * c' ^ k * g⁻¹ = c' ^ k := by
      rw [((Commute.zpow_right (hcom g) k) : g * c' ^ k = c' ^ k * g), mul_inv_cancel_right]
    change g * c' ^ k * g⁻¹ ∈ V
    rw [this]
    exact ⟨k, rfl⟩
  let R := U ⧸ V
  let ρ : R → U := Quotient.out
  have hρ : ∀ q : R, ((ρ q : U) : R) = q := fun q => QuotientGroup.out_eq' q
  have hsgU : ∀ i, sg c i ∈ U := by
    intro i
    rcases zmod2_cases i with rfl | rfl
    · rw [sg_zero]
      exact U.one_mem
    · rwa [sg_one]
  have hmk : ∀ u u' : U, (u : R) = (u' : R) ↔ ∃ i, (u' : G) = u * sg c i := by
    intro u u'
    rw [QuotientGroup.eq, hV]
    refine exists_congr fun i => ?_
    change (u : G)⁻¹ * u' = _ ↔ _
    exact inv_mul_eq_iff_eq_mul
  have hsgc : ∀ i, ∀ u ∈ U, u * sg c i = sg c i * u := by
    intro i u hu
    rcases zmod2_cases i with rfl | rfl
    · rw [sg_zero, mul_one, one_mul]
    · rw [sg_one, hcc u hu]
  -- a list of all pairs of cosets lists the cells once
  have key : ∀ w : I → G, (∀ i, FreeCell U U (w i)) → (∀ g ∈ X, ∃! i, g ∈ cell U U (w i)) →
      ∀ σ : R × R → R × R, Function.Bijective σ → ∀ g ∈ X, ∃! l : I × R × R,
        cls c ((ρ (σ l.2).1 : G) * w l.1 * (ρ (σ l.2).2 : G)⁻¹) = cls c g := by
    intro w hw honce σ hσ g hg
    obtain ⟨i, ⟨h, hh, k, hk, hgi⟩, hi⟩ := honce g hg
    obtain ⟨s, hs⟩ := hσ.2 (((⟨h, hh⟩ : U) : R), ((⟨k⁻¹, U.inv_mem hk⟩ : U) : R))
    have huse : ∀ (p q : R) (j : I), cls c ((ρ p : G) * w j * (ρ q : G)⁻¹) = cls c g →
        g ∈ cell U U (w j) ∧ (j = i → p = ((⟨h, hh⟩ : U) : R) ∧
          q = ((⟨k⁻¹, U.inv_mem hk⟩ : U) : R)) := by
      intro p q j hj
      obtain ⟨m, n, hmn⟩ := (cls_eq_iff hc).1 hj
      have hg' : g = (sg c m * ρ p) * w j * ((ρ q : G)⁻¹ * sg c n) := by
        rw [hmn]
        group
      have m1 : sg c m * (ρ p : G) ∈ U := U.mul_mem (hsgU m) (ρ p).2
      have m2 : (ρ q : G)⁻¹ * sg c n ∈ U := U.mul_mem (U.inv_mem (ρ q).2) (hsgU n)
      refine ⟨⟨_, m1, _, m2, hg'⟩, ?_⟩
      rintro rfl
      obtain ⟨e1, e2⟩ := (hw j).unique hh m1 hk m2 (hgi.symm.trans hg')
      constructor
      · rw [← hρ p, hmk]
        exact ⟨m, by rw [hsgc m _ (ρ p).2]; exact e1⟩
      · rw [← hρ q, hmk]
        refine ⟨n, ?_⟩
        change k⁻¹ = _
        rw [e2, mul_inv_rev, inv_inv, sg_inv hc, hsgc n _ (ρ q).2]
    refine ⟨(i, s), ?_, ?_⟩
    · obtain ⟨m, hm⟩ := (hmk _ _).1 (hρ ((⟨h, hh⟩ : U) : R))
      obtain ⟨n, hn⟩ := (hmk _ _).1 (hρ ((⟨k⁻¹, U.inv_mem hk⟩ : U) : R))
      change h = _ at hm
      change k⁻¹ = _ at hn
      change cls c ((ρ (σ s).1 : G) * w i * (ρ (σ s).2 : G)⁻¹) = cls c g
      rw [hs]
      refine (cls_eq_iff hc).2 ⟨m, n, ?_⟩
      have hk' : k = sg c n * (ρ ((⟨k⁻¹, U.inv_mem hk⟩ : U) : R) : G)⁻¹ :=
        inv_injective (by rw [mul_inv_rev, inv_inv, sg_inv hc]; exact hn)
      rw [hgi]
      conv_lhs => rw [hm, hk']
      rw [hsgc m _ (ρ _).2, ← hsgc n _ (U.inv_mem (ρ _).2)]
      group
    · rintro ⟨j, s'⟩ h'
      have h' : cls c ((ρ (σ s').1 : G) * w j * (ρ (σ s').2 : G)⁻¹) = cls c g := h'
      obtain ⟨h1, h2⟩ := huse _ _ j h'
      have hji : j = i := hi j h1
      obtain ⟨e1, e2⟩ := h2 hji
      have : σ s' = σ s := by
        rw [hs]
        exact Prod.ext e1 e2
      rw [hji, hσ.1 this]
  have hin : ∀ (w : G) (p q : R), (ρ p : G) * w * (ρ q : G)⁻¹ ∈ cell U U w := fun w p q =>
    ⟨_, (ρ p).2, _, U.inv_mem (ρ q).2, rfl⟩
  refine ⟨I × R × R, fun l => ρ l.2.1 * x l.1 * (ρ l.2.2 : G)⁻¹,
    fun l => ρ l.2.2 * y l.1 * (ρ (l.2.1 * l.2.2) : G)⁻¹,
    fun l => ρ (l.2.1 * l.2.2) * z l.1 * (ρ l.2.1 : G)⁻¹, ?_, fun l => hE.sub_x _ (hin _ _ _),
    fun l => hE.sub_y _ (hin _ _ _), fun l => hE.sub_z _ (hin _ _ _),
    key x hE.free_x hE.once_x id Function.bijective_id,
    key y hE.free_y hE.once_y (fun s => (s.2, s.1 * s.2)) ⟨?_, ?_⟩,
    key z hE.free_z hE.once_z (fun s => (s.1 * s.2, s.1)) ⟨?_, ?_⟩⟩
  · intro l
    calc (ρ l.2.1 : G) * x l.1 * (ρ l.2.2 : G)⁻¹ * (ρ l.2.2 * y l.1 * (ρ (l.2.1 * l.2.2) : G)⁻¹) *
          (ρ (l.2.1 * l.2.2) * z l.1 * (ρ l.2.1 : G)⁻¹) =
        ρ l.2.1 * (x l.1 * y l.1 * z l.1) * (ρ l.2.1 : G)⁻¹ := by group
      _ = 1 := by rw [hE.prod]; group
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [mul_right_cancel h]
  · rintro ⟨q, s⟩
    exact ⟨(s * q⁻¹, q), by simp⟩
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    rw [mul_left_cancel h]
  · rintro ⟨s, p⟩
    exact ⟨(p, p⁻¹ * s), by simp⟩

/-- **From a subgroup to the group.** Let `U ≤ B` be subgroups of a finite group `G` such that all
double cosets of `U` outside `B` are free, with one list of seeds that exhausts them once in each
position. Let `c` be an involution in the center of `U`, and let `α` in `U` be outside `{1, c}` with
square in `{1, c}`. Then `F_4` and `F_6` pass from `B` to `G`. -/
theorem exterior_lift [Finite G] {B U : Subgroup G} (hUB : U ≤ B) {c α : G} (hcU : c ∈ U)
    (hc1 : c ≠ 1) (hc : c * c = 1) (hcc : ∀ u ∈ U, u * c = c * u) (hαU : α ∈ U) (hα1 : α ≠ 1)
    (hαc : α ≠ c) (hα2 : α * α = 1 ∨ α * α = c) {I : Type u} {x y z : I → G}
    (hE : ExteriorSeeds U ((B : Set G)ᶜ) x y z) : (F 4 B → F 4 G) ∧ (F 6 B → F 6 G) := by
  have hmulr : ∀ g ∈ (B : Set G)ᶜ, ∀ u ∈ U, g * u ∈ (B : Set G)ᶜ := fun g hg u hu h =>
    hg ((B.mul_mem_cancel_right (hUB hu)).1 h)
  have hX : FourCells c ((B : Set G)ᶜ) := by
    refine ⟨hc1, hc, fun g hg h => hg ((B.mul_mem_cancel_left (hUB hcU)).1 h),
      fun g hg => hmulr g hg c hcU, fun g hg h => hg (B.inv_mem_iff.1 h), fun g hg h => ?_⟩
    obtain ⟨i, ⟨h', hh, k, hk, rfl⟩, -⟩ := hE.once_x g hg
    have e : c * h' * x i * (k * c) = h' * x i * k := by
      rw [← h]
      group
    exact hc1 (mul_eq_right.1 ((hE.free_x i).unique (U.mul_mem hcU hh) hh (U.mul_mem hk hcU) hk e).1)
  obtain ⟨L, a, b, d, hL⟩ := hE.refine hcU hc hcc
  refine ⟨fun h => F_of_subgroup_of_fills B h (free_four hX hL), fun h =>
    F_of_subgroup_of_fills B h (free_six hX hL (hcc α hαU) (hcc α hαU) (fun g hg => hmulr g hg α hαU)
      (fun g hg => hmulr g hg α hαU) fun g hg => ?_)⟩
  -- the orbits have two elements
  have hsgα : ∀ i, sg c i * α = α * sg c i := by
    intro i
    rcases zmod2_cases i with rfl | rfl
    · rw [sg_zero, mul_one, one_mul]
    · rw [sg_one, hcc α hαU]
  obtain ⟨m, hm⟩ : ∃ m, α * α = sg c m := by
    rcases hα2 with h | h
    · exact ⟨0, by rw [h, sg_zero]⟩
    · exact ⟨1, by rw [h, sg_one]⟩
  have hD : ∀ w ∈ Subgroup.closure ({α, α} : Set G), ∃ i, w = sg c i ∨ w = α * sg c i := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      have : w = α := by
        rcases hw with h | h <;> exact h
      exact ⟨0, Or.inr (by rw [this, sg_zero, mul_one])⟩
    | one => exact ⟨0, Or.inl (sg_zero c).symm⟩
    | mul v w _ _ h1 h2 =>
      obtain ⟨i, rfl | rfl⟩ := h1 <;> obtain ⟨j, rfl | rfl⟩ := h2
      · exact ⟨i + j, Or.inl (sg_add hc _ _).symm⟩
      · exact ⟨i + j, Or.inr (by rw [sg_add hc, ← mul_assoc, hsgα, mul_assoc])⟩
      · exact ⟨i + j, Or.inr (by rw [sg_add hc, mul_assoc])⟩
      · refine ⟨m + (i + j), Or.inl ?_⟩
        rw [sg_add hc, sg_add hc, ← hm, mul_assoc α, ← mul_assoc (sg c i), hsgα]
        group
    | inv w _ h1 =>
      obtain ⟨i, rfl | rfl⟩ := h1
      · exact ⟨i, Or.inl (sg_inv hc i)⟩
      · refine ⟨m + i, Or.inr ?_⟩
        rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc (sg c i), hsgα, mul_assoc, ← mul_assoc α, hm,
          ← sg_add hc, ← sg_add hc]
        have : ∀ m i : ZMod 2, m + (i + (m + i)) = 0 := by decide
        rw [this, sg_zero]
  have hset : {Y : Set G | ∃ w ∈ Subgroup.closure ({α, α} : Set G), Y = cls c (g * w)} =
      {cls c g, cls c (g * α)} := by
    ext Y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, rfl | rfl⟩ := hD w hw
      · exact Or.inl ((cls_eq_iff hc).2 ⟨0, i, by rw [sg_zero, one_mul]⟩).symm
      · exact Or.inr ((cls_eq_iff hc).2 ⟨0, i, by rw [sg_zero, one_mul, mul_assoc]⟩).symm
    · rintro (rfl | rfl)
      · exact ⟨1, Subgroup.one_mem _, by rw [mul_one]⟩
      · exact ⟨α, Subgroup.subset_closure (Or.inl rfl), rfl⟩
  have hne : cls c g ≠ cls c (g * α) := by
    intro h
    obtain ⟨i, j, hij⟩ := (cls_eq_iff hc).1 h
    obtain ⟨n, ⟨h', hh, k, hk, rfl⟩, -⟩ := hE.once_x g hg
    have hsgU : ∀ i, sg c i ∈ U := by
      intro i
      rcases zmod2_cases i with rfl | rfl
      · rw [sg_zero]
        exact U.one_mem
      · rwa [sg_one]
    have e : h' * x n * (k * α) = sg c i * h' * x n * (k * sg c j) := by
      rw [← mul_assoc, hij]
      group
    have h1 := mul_left_cancel ((hE.free_x n).unique hh (U.mul_mem (hsgU i) hh) (U.mul_mem hk hαU)
      (U.mul_mem hk (hsgU j)) e).2
    rcases zmod2_cases j with rfl | rfl
    · exact hα1 (h1.trans (sg_zero c))
    · exact hαc (h1.trans (sg_one c))
  have hcard : Nat.card {Y : Set G // ∃ w ∈ Subgroup.closure ({α, α} : Set G), Y = cls c (g * w)} =
      2 := by
    rw [← Set.ncard_pair hne, ← hset]
    exact Nat.card_coe_set_eq {Y : Set G | ∃ w ∈ Subgroup.closure ({α, α} : Set G),
      Y = cls c (g * w)}
  rw [hcard]
  exact even_two

end HPT

end
