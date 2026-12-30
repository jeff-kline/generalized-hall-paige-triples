-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Template
public import HPT.Latin
public import HPT.SylowTwo
public import HPT.Exterior

/-! # Double cosets of a group of dihedral type (Section 4.3)

Let `T` be an abelian group inverted by an involution `j`, and `H = T ∪ T j`. A double coset `H h H` is
filled from a design over a quotient of `H` of order six. -/

@[expose] public section

universe u

namespace HPT

variable {G : Type u} [Group G]

/-- Fill disjoint sets separately. -/
theorem fills_iUnion {P : Type} {I : Type u} [Finite I] {X : I → Set G}
    (hX : ∀ x i i', x ∈ X i → x ∈ X i' → i = i') (h : ∀ i, Fills P (X i)) :
    Fills P {x | ∃ i, x ∈ X i} := by
  choose ι hι S g h3 hm ho using h
  refine ⟨Σ i, ι i, inferInstance, fun r => S r.1 r.2, fun r => g r.1 r.2, fun r => h3 r.1 r.2,
    fun i j hij r hi hj => ⟨r.1, hm r.1 i j hij r.2 hi hj⟩, fun i j hij x hx =>
      card_one_of_existsUnique ?_⟩
  obtain ⟨e, he⟩ := hx
  obtain ⟨s, hs, hu⟩ := existsUnique_of_card_one (ho e i j hij x he)
  refine ⟨⟨e, s⟩, hs, ?_⟩
  rintro ⟨e', s'⟩ ⟨h1, h2, h4⟩
  have h4 : g e' s' i * (g e' s' j)⁻¹ = x := h4
  have h5 := hm e' i j hij s' h1 h2
  rw [h4] at h5
  obtain rfl := hX x e' e h5 he
  rw [hu s' ⟨h1, h2, h4⟩]

/-- **Filling from a class map that may depend on the direction.** On the ordered pair `ij` the element
`q` of `X` has class `ρ i j q` in a group `R`, compatibly with inversion. If the classes prescribed by any
three labels in `R` can be filled on a triangle, a design over `R` gives a filling of `X`. -/
theorem fills_of_directed {v : ℕ} {R : Type u} [Group R] {X : Set G} (ρ : Fin v → Fin v → G → R)
    (hinv : ∀ i j, i ≠ j → ∀ q ∈ X, q⁻¹ ∈ X ∧ ρ j i q⁻¹ = (ρ i j q)⁻¹)
    (hf : ∀ p : Fin 3 → Fin v, StrictMono p → ∀ w : Fin 3 → R,
      ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → G),
        (∀ i, Set.BijOn (a i) Set.univ
          {q | q ∈ X ∧ ρ (p i) (p (i + 1)) q = w i * (w (i + 1))⁻¹}) ∧
        ∀ r, a 0 r * a 1 r * a 2 r = 1) (h : F v R) : Fills (Fin v) X := by
  obtain ⟨κ, hκ, S, l, h3, hd⟩ := h
  have h3' : ∀ r, (S r).card = 3 := h3
  let p : κ → Fin 3 → Fin v := fun r => (S r).orderEmbOfFin (h3' r)
  have hp : ∀ r, Function.Injective (p r) := fun r => ((S r).orderEmbOfFin (h3' r)).injective
  have hpS : ∀ r i, i ∈ S r → ∃ a, p r a = i := fun r i hi => by
    have h1 : i ∈ Set.range ((S r).orderEmbOfFin (h3' r)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    exact h1
  choose ι hι a ha hprod using fun r =>
    hf (p r) ((S r).orderEmbOfFin (h3' r)).strictMono fun k => l r (p r k)
  have hne : ∀ k : Fin 3, k ≠ k + 1 := by decide
  choose g hg using fun r => triangle_labels (hp r) (a r) (hprod r)
  have hg' : ∀ r s k, g r s (p r (k + 1)) * (g r s (p r k))⁻¹ = (a r k s)⁻¹ := by
    intro r s k
    rw [← hg, mul_inv_rev, inv_inv]
  have hin : ∀ r s k, a r k s ∈ X ∧
      ρ (p r k) (p r (k + 1)) (a r k s) = l r (p r k) * (l r (p r (k + 1)))⁻¹ :=
    fun r s k => (ha r k).mapsTo (Set.mem_univ s)
  have hstep : ∀ k k' : Fin 3, k ≠ k' → k' = k + 1 ∨ k = k' + 1 := by decide
  have hkey : ∀ r s i j, i ≠ j → i ∈ S r → j ∈ S r → g r s i * (g r s j)⁻¹ ∈ X ∧
      ρ i j (g r s i * (g r s j)⁻¹) = l r i * (l r j)⁻¹ := by
    intro r s i j hij hi hj
    obtain ⟨k, rfl⟩ := hpS r i hi
    obtain ⟨k', rfl⟩ := hpS r j hj
    rcases hstep k k' (fun h => hij (h ▸ rfl)) with rfl | rfl
    · rw [hg]
      exact hin r s k
    · rw [hg']
      obtain ⟨h1, h2⟩ := hinv _ _ ((hp r).ne (hne k')) _ (hin r s k').1
      refine ⟨h1, ?_⟩
      rw [h2, (hin r s k').2, mul_inv_rev, inv_inv]
  refine ⟨Σ r, ι r, inferInstance, fun s => S s.1, fun s => g s.1 s.2, fun s => h3' s.1,
    fun i j hij s hi hj => (hkey s.1 s.2 i j hij hi hj).1, fun i j hij x hx =>
      card_one_of_existsUnique ?_⟩
  obtain ⟨r, ⟨hi, hj, hr⟩, hu⟩ := existsUnique_of_card_one (hd i j hij (ρ i j x))
  have hs : ∃ s, g r s i * (g r s j)⁻¹ = x ∧ ∀ s', g r s' i * (g r s' j)⁻¹ = x → s' = s := by
    obtain ⟨k, rfl⟩ := hpS r i hi
    obtain ⟨k', rfl⟩ := hpS r j hj
    rcases hstep k k' (fun h => hij (h ▸ rfl)) with rfl | rfl
    · obtain ⟨s, -, hs⟩ := (ha r k).surjOn ⟨hx, hr.symm⟩
      refine ⟨s, by rw [hg, hs], fun s' h => ?_⟩
      rw [hg] at h
      exact (ha r k).injOn (Set.mem_univ _) (Set.mem_univ _) (h.trans hs.symm)
    · obtain ⟨h1, h2⟩ := hinv _ _ hij x hx
      obtain ⟨s, -, hs⟩ := (ha r k').surjOn (⟨h1, by rw [h2, ← hr, mul_inv_rev, inv_inv]⟩ :
        x⁻¹ ∈ {q | q ∈ X ∧ ρ (p r k') (p r (k' + 1)) q = l r (p r k') * (l r (p r (k' + 1)))⁻¹})
      refine ⟨s, by rw [hg', hs, inv_inv], fun s' h => ?_⟩
      rw [hg', inv_eq_iff_eq_inv] at h
      exact (ha r k').injOn (Set.mem_univ _) (Set.mem_univ _) (h.trans hs.symm)
  obtain ⟨s, hs, hsu⟩ := hs
  refine ⟨⟨r, s⟩, ⟨hi, hj, hs⟩, ?_⟩
  rintro ⟨r', s'⟩ ⟨h1, h2, h4⟩
  have h4 : g r' s' i * (g r' s' j)⁻¹ = x := h4
  have h5 := (hkey r' s' i j hij h1 h2).2
  rw [h4] at h5
  obtain rfl := hu r' ⟨h1, h2, h5.symm⟩
  rw [hsu s' h4]

/-- **Filling from a quotient map.** Give each element of `X` a class in a group `R`, compatibly with
inversion. If the classes prescribed by any three labels in `R` can be filled on a triangle, a design
over `R` gives a filling of `X`. -/
theorem fills_of_quotient {v : ℕ} {R : Type u} [Group R] {X : Set G} (ρ : G → R)
    (hinv : ∀ q ∈ X, q⁻¹ ∈ X ∧ ρ q⁻¹ = (ρ q)⁻¹)
    (hf : ∀ w : Fin 3 → R, ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → G),
      (∀ i, Set.BijOn (a i) Set.univ {q | q ∈ X ∧ ρ q = w i * (w (i + 1))⁻¹}) ∧
        ∀ r, a 0 r * a 1 r * a 2 r = 1) (h : F v R) : Fills (Fin v) X :=
  fills_of_directed (fun _ _ => ρ) (fun _ _ _ => hinv) (fun _ _ => hf) h

/-- **Cells indexed by a group.** Let `X` be closed under inversion and give each of its elements a class
in a group `R`. If any two classes and the inverse of a third can be filled on a triangle, a design over
`R` gives a filling of `X`. On each pair the class is read in the increasing direction. -/
theorem fills_of_cells {v : ℕ} {R : Type u} [Group R] {X : Set G} (ρ : G → R)
    (hinv : ∀ q ∈ X, q⁻¹ ∈ X) (hf : ∀ r₀ r₁ r₂ : R, ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → G),
      Set.BijOn (a 0) Set.univ {q | q ∈ X ∧ ρ q = r₀} ∧
      Set.BijOn (a 1) Set.univ {q | q ∈ X ∧ ρ q = r₁} ∧
      Set.BijOn (a 2) Set.univ {q | q ∈ X ∧ ρ q⁻¹ = r₂} ∧ ∀ r, a 0 r * a 1 r * a 2 r = 1)
    (h : F v R) : Fills (Fin v) X := by
  refine fills_of_directed (fun i j q => if i < j then ρ q else (ρ q⁻¹)⁻¹)
    (fun i j hij q hq => ⟨hinv q hq, ?_⟩) (fun p hp w => ?_) h
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · simp only [h1, h1.not_gt, ite_true, ite_false, inv_inv]
    · simp only [h1, h1.not_gt, ite_true, ite_false, inv_inv]
  · obtain ⟨ι, hι, a, h0, h1, h2, hprod⟩ := hf (w 0 * (w 1)⁻¹) (w 1 * (w 2)⁻¹) (w 0 * (w 2)⁻¹)
    refine ⟨ι, hι, a, fun i => ?_, hprod⟩
    have three : i = 0 ∨ i = 1 ∨ i = 2 := by
      revert i
      decide
    rcases three with rfl | rfl | rfl
    · have h3 : p 0 < p (0 + 1) := hp (by decide)
      simp only [h3, ite_true]
      exact h0
    · have h3 : p 1 < p (1 + 1) := hp (by decide)
      simp only [h3, ite_true]
      exact h1
    · have h3 : ¬ p 2 < p (2 + 1) := (hp (show (2 + 1 : Fin 3) < 2 by decide)).not_gt
      simp only [h3, ite_false]
      have h4 : {q | q ∈ X ∧ (ρ q⁻¹)⁻¹ = w 2 * (w (2 + 1))⁻¹} =
          {q | q ∈ X ∧ ρ q⁻¹ = w 0 * (w 2)⁻¹} := by
        ext q
        refine and_congr_right' ?_
        rw [inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]
        exact Iff.rfl
      rw [h4]
      exact h2

/-- **Groups of rank one type.** Let the double cosets `U x U` outside `B` be free and be the fibers of a
map `ρ` onto a group `R`, and let any three of them have a seed. Then a design over `R` fills the
complement of `B`. -/
theorem rank_one_fills [Finite G] {v : ℕ} {R : Type u} [Group R] {U B : Subgroup G} (ρ : G → R)
    (hcell : ∀ x ∉ B, ∀ g, g ∈ cell U U x ↔ g ∉ B ∧ ρ g = ρ x) (hfree : ∀ x ∉ B, FreeCell U U x)
    (hsurj : ∀ r, ∃ x ∉ B, ρ x = r) (hseed : ∀ x ∉ B, ∀ y ∉ B, ∀ z ∉ B,
      ∃ x' ∈ cell U U x, ∃ y' ∈ cell U U y, (x' * y')⁻¹ ∈ cell U U z) (h : F v R) :
    Fills (Fin v) ((B : Set G)ᶜ) := by
  have hinv : ∀ g, g ∉ B → g⁻¹ ∉ B := fun g hg h' => hg (B.inv_mem_iff.1 h')
  refine fills_of_cells ρ hinv (fun r₀ r₁ r₂ => ?_) h
  obtain ⟨x, hx, rfl⟩ := hsurj r₀
  obtain ⟨y, hy, rfl⟩ := hsurj r₁
  obtain ⟨z, hz, rfl⟩ := hsurj r₂
  have hz' := hinv z hz
  obtain ⟨x', hx', y', hy', hxy⟩ := hseed x hx y hy z⁻¹ hz'
  have hfil := latin_filling U U U rfl rfl ((hfree x hx).of_mem hx') ((hfree y hy).of_mem hy')
    ((hfree _ hz').of_mem hxy) (mul_inv_cancel (x' * y'))
  rw [cell_eq_of_mem hx', cell_eq_of_mem hy', cell_eq_of_mem hxy] at hfil
  obtain ⟨ι, a, b, c, ha, hb, hc, habc⟩ := hfil
  have hset : ∀ x ∉ B, {q | q ∈ ((B : Set G)ᶜ) ∧ ρ q = ρ x} = cell U U x := fun x hx =>
    Set.ext fun g => ((hcell x hx g).symm)
  have h3 : {q | q ∈ ((B : Set G)ᶜ) ∧ ρ q⁻¹ = ρ z} = cell U U z⁻¹ := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨u, hu, w, hw, e⟩ := (hcell z hz g⁻¹).2 ⟨hinv g h1, h2⟩
      refine ⟨w⁻¹, U.inv_mem hw, u⁻¹, U.inv_mem hu, ?_⟩
      rw [← inv_inv g, e]
      group
    · rintro ⟨u, hu, w, hw, rfl⟩
      have h1 : (u * z⁻¹ * w)⁻¹ ∈ cell U U z :=
        ⟨w⁻¹, U.inv_mem hw, u⁻¹, U.inv_mem hu, by group⟩
      obtain ⟨h2, h4⟩ := (hcell z hz _).1 h1
      exact ⟨fun h5 => h2 (B.inv_mem h5), h4⟩
  refine ⟨ι, Finite.of_injective a (Set.injOn_univ.1 ha.injOn), ![a, b, c], ?_, ?_, ?_, habc⟩
  · rw [hset x hx]
    exact ha
  · rw [hset y hy]
    exact hb
  · rw [h3]
    exact hc

/-- The rows of one triangle of double cosets. The element `g` has order three, `ρ` is the class map,
and the two ends of a quotient are determined by it once the coset of the first end is fixed. -/
theorem sector_rows [Finite G] {H : Subgroup G} {R : Type u} [Group R] (ψ : H →* R)
    (hψ : Function.Surjective ψ) (A : Subgroup R) {γ : R} (hγ : γ ∈ A) (hγ3 : γ * γ * γ = 1) {g : G}
    (hg : g * g * g = 1) (ρ : G → R)
    (hρ : ∀ Y Y' : H, ρ ((Y : G) * g * (Y' : G)⁻¹) = ψ Y * γ * (ψ Y')⁻¹)
    (huniq : ∀ Y₁ Y₁' Y₂ Y₂' : H, (Y₁ : G) * g * (Y₁' : G)⁻¹ = Y₂ * g * (Y₂' : G)⁻¹ →
      (ψ Y₁)⁻¹ * ψ Y₂ ∈ A → Y₁ = Y₂ ∧ Y₁' = Y₂')
    (hrep : ∀ Y Y' : H, ∀ w : R, ∃ Z Z' : H, (Y : G) * g * (Y' : G)⁻¹ = Z * g * (Z' : G)⁻¹ ∧
      w⁻¹ * ψ Z ∈ A) (w : Fin 3 → R) :
    ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → G),
      (∀ i, Set.BijOn (a i) Set.univ {q | (∃ Y Y' : H, q = Y * g * (Y' : G)⁻¹) ∧
        ρ q = w i * (w (i + 1))⁻¹}) ∧ ∀ r, a 0 r * a 1 r * a 2 r = 1 := by
  obtain ⟨s, hs⟩ := hψ.hasRightInverse
  have hR : Finite R := Finite.of_surjective _ hψ
  let Γ : Fin 3 → R := ![1, γ, γ * γ]
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hΓ : ∀ i, Γ (i + 1) = Γ i * γ := by
    intro i
    rcases three i with rfl | rfl | rfl
    · exact (one_mul γ).symm
    · rfl
    · exact hγ3.symm
  have hΓA : ∀ i, Γ i ∈ A := by
    intro i
    rcases three i with rfl | rfl | rfl
    · exact A.one_mem
    · exact hγ
    · exact A.mul_mem hγ hγ
  let κ : Fin 3 → A × ψ.ker × ψ.ker → ψ.ker := ![fun r => r.2.1, fun r => r.2.2, fun r => r.2.1 * r.2.2]
  let Y : Fin 3 → A × ψ.ker × ψ.ker → H := fun i r => s (w i * r.1 * Γ i) * κ i r
  have hY : ∀ i r, ψ (Y i r) = w i * r.1 * Γ i := by
    intro i r
    change ψ (s _ * (κ i r : H)) = _
    rw [map_mul, hs, (κ i r).2, mul_one]
  have hκinj : ∀ i r r', r.1 = r'.1 → κ i r = κ i r' → κ (i + 1) r = κ (i + 1) r' → r = r' := by
    rintro i ⟨a, b, c⟩ ⟨a', b', c'⟩ h0 h1 h2
    obtain rfl : a = a' := h0
    rcases three i with rfl | rfl | rfl
    · obtain rfl : b = b' := h1
      obtain rfl : c = c' := h2
      rfl
    · obtain rfl : c = c' := h1
      have h2 : b * c = b' * c := h2
      rw [mul_right_cancel h2]
    · obtain rfl : b = b' := h2
      have h1 : b * c = b * c' := h1
      rw [mul_left_cancel h1]
  have hκsur : ∀ i (a : A) (m m' : ψ.ker), ∃ r : A × ψ.ker × ψ.ker, r.1 = a ∧ κ i r = m ∧
      κ (i + 1) r = m' := by
    intro i a m m'
    rcases three i with rfl | rfl | rfl
    · exact ⟨(a, m, m'), rfl, rfl, rfl⟩
    · exact ⟨(a, m' * m⁻¹, m), rfl, rfl, inv_mul_cancel_right m' m⟩
    · exact ⟨(a, m', m'⁻¹ * m), rfl, mul_inv_cancel_left m' m, rfl⟩
  refine ⟨A × ψ.ker × ψ.ker, inferInstance,
    fun i r => (Y i r : G) * g * (Y (i + 1) r : G)⁻¹, fun i => ⟨?_, ?_, ?_⟩, fun r => ?_⟩
  · intro r _
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    rw [hρ, hY, hY, hΓ]
    group
  · intro r _ r' _ h
    obtain ⟨h1, h2⟩ := huniq _ _ _ _ h (by
      rw [hY, hY]
      have : (w i * (r.1 : R) * Γ i)⁻¹ * (w i * (r'.1 : R) * Γ i) =
          (Γ i)⁻¹ * ((r.1 : R)⁻¹ * r'.1) * Γ i := by group
      rw [this]
      exact A.mul_mem (A.mul_mem (A.inv_mem (hΓA i)) (A.mul_mem (A.inv_mem r.1.2) r'.1.2)) (hΓA i))
    have h3 : r.1 = r'.1 := by
      have h4 := congrArg ψ h1
      rw [hY, hY] at h4
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h4))
    refine hκinj i r r' h3 ?_ ?_
    · have h4 : s (w i * r.1 * Γ i) * (κ i r : H) = s (w i * r'.1 * Γ i) * κ i r' := h1
      rw [h3] at h4
      exact Subtype.ext (mul_left_cancel h4)
    · have h4 : s (w (i + 1) * r.1 * Γ (i + 1)) * (κ (i + 1) r : H) =
        s (w (i + 1) * r'.1 * Γ (i + 1)) * κ (i + 1) r' := h2
      rw [h3] at h4
      exact Subtype.ext (mul_left_cancel h4)
  · rintro q ⟨⟨V, V', rfl⟩, hq⟩
    obtain ⟨Z, Z', hZ, hZA⟩ := hrep V V' (w i)
    rw [hZ] at hq ⊢
    rw [hρ] at hq
    let a : A := ⟨(w i)⁻¹ * ψ Z * (Γ i)⁻¹, A.mul_mem hZA (A.inv_mem (hΓA i))⟩
    have h1 : ψ Z = w i * a * Γ i := by
      change ψ Z = w i * ((w i)⁻¹ * ψ Z * (Γ i)⁻¹) * Γ i
      group
    have h2 : ψ Z' = w (i + 1) * a * Γ (i + 1) := by
      have h3 : ψ Z' = (ψ Z * γ * (ψ Z')⁻¹)⁻¹ * (ψ Z * γ) := by group
      rw [h3, hq, h1, hΓ]
      group
    obtain ⟨r, hr, hr1, hr2⟩ := hκsur i a
      ⟨(s (w i * a * Γ i))⁻¹ * Z, by rw [MonoidHom.mem_ker, map_mul, map_inv, hs, h1]; group⟩
      ⟨(s (w (i + 1) * a * Γ (i + 1)))⁻¹ * Z', by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hs, h2]; group⟩
    have e1 : Y i r = Z := by
      change s (w i * r.1 * Γ i) * (κ i r : H) = Z
      rw [hr, hr1]
      exact mul_inv_cancel_left _ _
    have e2 : Y (i + 1) r = Z' := by
      change s (w (i + 1) * r.1 * Γ (i + 1)) * (κ (i + 1) r : H) = Z'
      rw [hr, hr2]
      exact mul_inv_cancel_left _ _
    refine ⟨r, Set.mem_univ _, ?_⟩
    change (Y i r : G) * g * (Y (i + 1) r : G)⁻¹ = _
    rw [e1, e2]
  · change (Y 0 r : G) * g * (Y 1 r : G)⁻¹ * ((Y 1 r : G) * g * (Y 2 r : G)⁻¹) *
      ((Y 2 r : G) * g * (Y 0 r : G)⁻¹) = 1
    calc _ = (Y 0 r : G) * (g * g * g) * (Y 0 r : G)⁻¹ := by group
      _ = 1 := by rw [hg]; group

/-- `H` is the union of an abelian group `T` and `T j`, where `j` is an involution outside `T` that
inverts `T`. -/
structure DihedralPair (T H : Subgroup G) (j : G) : Prop where
  comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a
  sq : j * j = 1
  notMem : j ∉ T
  inv : ∀ t ∈ T, j * t * j = t⁻¹
  mem : ∀ x, x ∈ H ↔ x ∈ T ∨ x * j ∈ T

namespace DihedralPair

variable {T H : Subgroup G} {j : G}

theorem le (hP : DihedralPair T H j) : T ≤ H := fun x hx => (hP.mem x).2 (Or.inl hx)

theorem j_mem (hP : DihedralPair T H j) : j ∈ H :=
  (hP.mem j).2 (Or.inr (by rw [hP.sq]; exact T.one_mem))

theorem mul_mem_of_notMem (hP : DihedralPair T H j) {x y : G} (hx : x ∈ H) (hy : y ∈ H) (hx' : x ∉ T)
    (hy' : y ∉ T) : x * y ∈ T := by
  have h1 := ((hP.mem x).1 hx).resolve_left hx'
  have h2 := ((hP.mem y).1 hy).resolve_left hy'
  have h3 : x * y = x * j * (j * (y * j) * j) := by
    calc x * y = x * 1 * (y * 1) := by group
      _ = x * (j * j) * (y * (j * j)) := by rw [hP.sq]
      _ = _ := by group
  rw [h3, hP.inv _ h2]
  exact T.mul_mem h1 (T.inv_mem h2)

theorem relIndex (hP : DihedralPair T H j) : T.relIndex H = 2 := by
  change (T.subgroupOf H).index = 2
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨j, hP.j_mem⟩, fun b => ?_⟩
  by_cases hb : (b : G) ∈ T
  · exact Or.inr ⟨hb, fun h => hP.notMem ((T.mul_mem_cancel_left hb).1 h)⟩
  · exact Or.inl ⟨((hP.mem b).1 b.2).resolve_left hb, hb⟩

/-- The group `H` exists. -/
theorem _root_.HPT.exists_dihedralPair {T : Subgroup G} {j : G}
    (hc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hj : j * j = 1) (hjT : j ∉ T)
    (hinv : ∀ t ∈ T, j * t * j = t⁻¹) : ∃ H : Subgroup G, DihedralPair T H j := by
  have hm : ∀ t ∈ T, j * t * j ∈ T := fun t ht => hinv t ht ▸ T.inv_mem ht
  have hmul : ∀ x y, (x ∈ T ∨ x * j ∈ T) → (y ∈ T ∨ y * j ∈ T) → x * y ∈ T ∨ x * y * j ∈ T := by
    rintro x y (hx | hx) (hy | hy)
    · exact Or.inl (T.mul_mem hx hy)
    · exact Or.inr (by rw [mul_assoc]; exact T.mul_mem hx hy)
    · refine Or.inr ?_
      have : x * y * j = x * j * (j * y * j) := by
        calc x * y * j = x * 1 * y * j := by group
          _ = x * (j * j) * y * j := by rw [hj]
          _ = _ := by group
      rw [this]
      exact T.mul_mem hx (hm y hy)
    · refine Or.inl ?_
      have : x * y = x * j * (j * (y * j) * j) := by
        calc x * y = x * 1 * (y * 1) := by group
          _ = x * (j * j) * (y * (j * j)) := by rw [hj]
          _ = _ := by group
      rw [this]
      exact T.mul_mem hx (hm _ hy)
  have hinv' : ∀ x, (x ∈ T ∨ x * j ∈ T) → x⁻¹ ∈ T ∨ x⁻¹ * j ∈ T := by
    rintro x (hx | hx)
    · exact Or.inl (T.inv_mem hx)
    · refine Or.inr ?_
      have : x⁻¹ * j = j * (x * j)⁻¹ * j := by group
      rw [this]
      exact hm _ (T.inv_mem hx)
  let H : Subgroup G :=
    { carrier := {x | x ∈ T ∨ x * j ∈ T}
      one_mem' := Or.inl T.one_mem
      mul_mem' := fun {x y} hx hy => hmul x y hx hy
      inv_mem' := fun {x} hx => hinv' x hx }
  exact ⟨H, hc, hj, hjT, hinv, fun x => Iff.rfl⟩

theorem isSolvable (hP : DihedralPair T H j) : Group.IsSolvable H := by
  let T' : Subgroup H := T.subgroupOf H
  have hi : T'.index = 2 := hP.relIndex
  have hn : T'.Normal := Subgroup.normal_of_index_eq_two hi
  have h1 : Group.IsSolvable T' := Group.isSolvable_of_comm fun a b =>
    Subtype.ext (Subtype.ext (hP.comm _ a.2 _ b.2))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcy : IsCyclic (H ⧸ T') := isCyclic_of_prime_card (p := 2) (by
    rw [← Subgroup.index_eq_card, hi])
  have h2 : Group.IsSolvable (H ⧸ T') := Group.isSolvable_of_comm fun a b => by
    let _ : CommGroup (H ⧸ T') := IsCyclic.commGroup
    exact mul_comm a b
  exact Group.isSolvable_of_subgroup_quotient T'

/-- An abelian group of order divisible by three has a subgroup of index three. -/
theorem _root_.HPT.exists_index_three {T : Type u} [Group T] [Finite T]
    (hc : ∀ a b : T, a * b = b * a) (h3 : 3 ∣ Nat.card T) : ∃ M : Subgroup T, M.index = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsol : Group.IsSolvable T := Group.isSolvable_of_comm hc
  let N : Subgroup T :=
    { carrier := {x | ∃ y, y ^ 3 = x}
      one_mem' := ⟨1, one_pow 3⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, (show Commute a b from hc a b).mul_pow 3⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, inv_pow a 3⟩ }
  have hN : N.Normal := ⟨fun n hn g => by rwa [hc g n, mul_inv_cancel_right]⟩
  have hNt : N ≠ ⊤ := by
    intro h
    have h1 : Function.Surjective fun x : T => x ^ 3 := fun x => (h ▸ Subgroup.mem_top x : x ∈ N)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have h2 : x = 1 := Finite.injective_iff_surjective.2 h1 (by
      rw [one_pow, ← hx, pow_orderOf_eq_one])
    rw [h2, orderOf_one] at hx
    exact absurd hx (by decide)
  obtain ⟨M, hM, hp, hNM⟩ := exists_prime_index_le N hNt
  refine ⟨M, ?_⟩
  by_contra hne
  have hMt : M = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
    refine Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hne))
      (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_of_pow_eq_one ?_)
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hNM ⟨y, rfl⟩
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact M.pow_index_mem y
  rw [hMt, Subgroup.index_top] at hp
  exact Nat.not_prime_one hp

/-- A quotient of order six. -/
theorem exists_six [Finite G] (hP : DihedralPair T H j) (h3 : 3 ∣ Nat.card T) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R) (ψ : H →* R), Function.Surjective ψ ∧
      Nat.card R = 6 ∧ (∀ x, ψ x = 1 → (x : G) ∈ T) ∧ ∀ x : H, (x : G) ∈ T → ψ x ^ 3 = 1 := by
  obtain ⟨M, hM⟩ := exists_index_three
    (fun a b : T => Subtype.ext (hP.comm a a.2 b b.2)) h3
  let K : Subgroup G := M.map T.subtype
  have hKT : K ≤ T := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hKc : K.subgroupOf T = M := Subgroup.comap_map_eq_self_of_injective T.subtype_injective M
  have hji : j⁻¹ = j := inv_eq_of_mul_eq_one_right hP.sq
  have hKn : (K.subgroupOf H).Normal := by
    refine ⟨fun k hk x => ?_⟩
    have hk : (k : G) ∈ K := hk
    change (x : G) * k * (x : G)⁻¹ ∈ K
    by_cases hx : (x : G) ∈ T
    · rwa [hP.comm x hx k (hKT hk), mul_inv_cancel_right]
    · have h1 := ((hP.mem x).1 x.2).resolve_left hx
      have h2 : (x : G) * k * (x : G)⁻¹ = x * j * (j⁻¹ * k * j) * (x * j : G)⁻¹ := by group
      rw [h2, hji, hP.inv _ (hKT hk), hP.comm _ h1 _ (T.inv_mem (hKT hk)), mul_inv_cancel_right]
      exact K.inv_mem hk
  refine ⟨H ⧸ K.subgroupOf H, inferInstance, inferInstance, QuotientGroup.mk' _,
    QuotientGroup.mk'_surjective _, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← Subgroup.index_eq_card]
    change K.relIndex H = 6
    rw [← Subgroup.relIndex_mul_relIndex K T H hKT hP.le, hP.relIndex]
    change (K.subgroupOf T).index * 2 = 6
    rw [hKc, hM]
  · exact hKT ((QuotientGroup.eq_one_iff x).1 hx)
  · rw [← map_pow]
    refine (QuotientGroup.eq_one_iff _).2 ?_
    change (x : G) ^ 3 ∈ K
    have hMn : M.Normal := ⟨fun n hn g => by
      rwa [show g * n = n * g from Subtype.ext (hP.comm g g.2 n n.2), mul_inv_cancel_right]⟩
    have h1 := M.pow_index_mem ⟨x, hx⟩
    rw [hM] at h1
    exact ⟨_, h1, rfl⟩

/-- **One double coset of a group of dihedral type.** Let `h` be an involution commuting with `j` such
that the elements `l h j ^ e r`, for `l` and `r` in `T`, have unique expressions, and suppose `c h c` has
order three for some `c` in `T`. If `F_v` holds for groups of order six, then `H h H` has a filling on
`v` points. -/
theorem sector_fills [Finite G] (hP : DihedralPair T H j) (h3 : 3 ∣ Nat.card T) {h : G}
    (hh : h * h = 1) (hhj : h * j = j * h) (hfree : FreeCell T T h)
    (hne : ∀ t ∈ T, ∀ t' ∈ T, t * h * t' ≠ h * j) {c : G} (hc : c ∈ T)
    (hc3 : c * h * c * (c * h * c) * (c * h * c) = 1) {v : ℕ}
    (h6 : ∀ (R : Type u) [Group R] [Finite R], Nat.card R = 6 → F v R) :
    Fills (Fin v) {q : G | ∃ Y Y' : H, q = Y * h * (Y' : G)⁻¹} := by
  classical
  obtain ⟨R, _, _, ψ, hψ, hR, hker, hcube⟩ := hP.exists_six h3
  have hji : j⁻¹ = j := inv_eq_of_mul_eq_one_right hP.sq
  have hhi : h⁻¹ = h := inv_eq_of_mul_eq_one_right hh
  have one : ∀ t ∈ T, ∀ t' ∈ T, t * h * t' = h → t = 1 ∧ t' = 1 := by
    intro t ht t' ht' e
    have h1 : h⁻¹ * t * h = t'⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      calc h⁻¹ * t * h * t' = h⁻¹ * (t * h * t') := by group
        _ = 1 := by rw [e, inv_mul_cancel]
    have h2 := hfree t ht (h1 ▸ T.inv_mem ht')
    refine ⟨h2, ?_⟩
    rw [h2, mul_one, inv_mul_cancel] at h1
    exact inv_eq_one.1 h1.symm
  have stab : ∀ y ∈ H, ∀ y' ∈ H, y * h * y' = h → (y = 1 ∧ y' = 1) ∨ (y = j ∧ y' = j) := by
    intro y hy y' hy' e
    have hjj : ∀ x : G, x * j * j = x := fun x => by rw [mul_assoc, hP.sq, mul_one]
    by_cases h1 : y ∈ T <;> by_cases h2 : y' ∈ T
    · exact Or.inl (one y h1 y' h2 e)
    · refine absurd ?_ (hne y h1 _ (((hP.mem y').1 hy').resolve_left h2))
      rw [← mul_assoc, e]
    · refine absurd ?_ (hne _ (((hP.mem y).1 hy).resolve_left h1) _ (T.inv_mem h2))
      calc y * j * h * y'⁻¹ = y * (j * h) * y'⁻¹ := by group
        _ = y * (h * j) * (j * y' * j) := by rw [hhj, hP.inv _ h2]
        _ = y * h * (j * j) * y' * j := by group
        _ = h * j := by rw [hP.sq, mul_one, e]
    · have h1' := ((hP.mem y).1 hy).resolve_left h1
      have h2' := ((hP.mem y').1 hy').resolve_left h2
      obtain ⟨e1, e2⟩ := one _ h1' _ (T.inv_mem h2') (by
        calc y * j * h * (y' * j)⁻¹ = y * (j * h) * (y' * j)⁻¹ := by group
          _ = y * (h * j) * (j * (y' * j) * j) := by rw [hhj, hP.inv _ h2']
          _ = y * h * (j * j) * y' * (j * j) := by group
          _ = h := by rw [hP.sq, mul_one, mul_one, e])
      refine Or.inr ⟨?_, ?_⟩
      · rw [← hjj y, e1, one_mul]
      · rw [← hjj y', inv_eq_one.1 e2, one_mul]
  -- the class map
  let ρ : G → R := fun q => if hq : ∃ Y : H × H, q = (Y.1 : G) * h * (Y.2 : G)⁻¹ then
    ψ hq.choose.1 * (ψ hq.choose.2)⁻¹ else 1
  have hρ : ∀ Y Y' : H, ρ ((Y : G) * h * (Y' : G)⁻¹) = ψ Y * (ψ Y')⁻¹ := by
    intro Y Y'
    have hq : ∃ Z : H × H, (Y : G) * h * (Y' : G)⁻¹ = (Z.1 : G) * h * (Z.2 : G)⁻¹ := ⟨(Y, Y'), rfl⟩
    have e := hq.choose_spec
    have e' : ρ ((Y : G) * h * (Y' : G)⁻¹) = ψ hq.choose.1 * (ψ hq.choose.2)⁻¹ := dite_eq_left hq
    rw [e']
    generalize hq.choose = Z at e
    have h1 : ((Z.1⁻¹ * Y : H) : G) * h * ((Y'⁻¹ * Z.2 : H) : G) = h := by
      change (Z.1 : G)⁻¹ * Y * h * ((Y' : G)⁻¹ * Z.2) = h
      calc (Z.1 : G)⁻¹ * Y * h * ((Y' : G)⁻¹ * Z.2) =
            (Z.1 : G)⁻¹ * (Y * h * (Y' : G)⁻¹) * Z.2 := by group
        _ = h := by rw [e]; group
    have h2 : Z.1⁻¹ * Y * (Y'⁻¹ * Z.2) = 1 := by
      refine Subtype.ext ?_
      change ((Z.1⁻¹ * Y : H) : G) * ((Y'⁻¹ * Z.2 : H) : G) = 1
      rcases stab _ (Z.1⁻¹ * Y).2 _ (Y'⁻¹ * Z.2).2 h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, mul_one]
      · rw [e1, e2, hP.sq]
    have h4 := congrArg ψ h2
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_one] at h4
    calc ψ Z.1 * (ψ Z.2)⁻¹ =
          ψ Z.1 * ((ψ Z.1)⁻¹ * ψ Y * ((ψ Y')⁻¹ * ψ Z.2)) * (ψ Z.2)⁻¹ := by rw [h4, mul_one]
      _ = ψ Y * (ψ Y')⁻¹ := by group
  let C : H := ⟨c, hP.le hc⟩
  let g : G := c * h * c
  have hset : ∀ q : G, (∃ Y Y' : H, q = Y * h * (Y' : G)⁻¹) ↔ ∃ Y Y' : H, q = Y * g * (Y' : G)⁻¹ := by
    intro q
    constructor
    · rintro ⟨Y, Y', rfl⟩
      refine ⟨Y * C⁻¹, Y' * C, ?_⟩
      change (Y : G) * h * (Y' : G)⁻¹ = Y * c⁻¹ * (c * h * c) * (Y' * c : G)⁻¹
      group
    · rintro ⟨Y, Y', rfl⟩
      refine ⟨Y * C, Y' * C⁻¹, ?_⟩
      change (Y : G) * (c * h * c) * (Y' : G)⁻¹ = Y * c * h * (Y' * c⁻¹ : G)⁻¹
      group
  let A : Subgroup R := (T.subgroupOf H).map ψ
  have hA : ∀ x : H, ψ x ∈ A ↔ (x : G) ∈ T := by
    intro x
    constructor
    · rintro ⟨y, hy, e⟩
      have hy : (y : G) ∈ T := hy
      have h1 := hker (y⁻¹ * x) (by rw [map_mul, map_inv, e, inv_mul_cancel])
      exact (T.mul_mem_cancel_left (T.inv_mem hy)).1 h1
    · exact fun hx => ⟨x, hx, rfl⟩
  refine fills_of_quotient ρ ?_ (fun w => ?_) (h6 R hR)
  · rintro _ ⟨Y, Y', rfl⟩
    have e : ((Y : G) * h * (Y' : G)⁻¹)⁻¹ = Y' * h * (Y : G)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, hhi, inv_inv, mul_assoc]
    refine ⟨⟨Y', Y, e⟩, ?_⟩
    rw [e, hρ, hρ, mul_inv_rev, inv_inv]
  have hrows := sector_rows ψ hψ A (γ := ψ C * ψ C)
    (A.mul_mem ((hA C).2 hc) ((hA C).2 hc)) ?_ (g := g) hc3 ρ ?_ ?_ ?_ w
  · obtain ⟨ι, hι, a, ha, hprod⟩ := hrows
    refine ⟨ι, hι, a, fun i => ?_, hprod⟩
    have e : {q : G | q ∈ {q : G | ∃ Y Y' : H, q = Y * h * (Y' : G)⁻¹} ∧
        ρ q = w i * (w (i + 1))⁻¹} = {q : G | (∃ Y Y' : H, q = Y * g * (Y' : G)⁻¹) ∧
          ρ q = w i * (w (i + 1))⁻¹} := Set.ext fun q => and_congr_left' (hset q)
    rw [e]
    exact ha i
  · have h1 := hcube C hc
    calc ψ C * ψ C * (ψ C * ψ C) * (ψ C * ψ C) = ψ C ^ 3 * ψ C ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by rw [h1, one_mul]
  · intro Y Y'
    have e : (Y : G) * g * (Y' : G)⁻¹ = ((Y * C : H) : G) * h * ((Y' * C⁻¹ : H) : G)⁻¹ := by
      change (Y : G) * (c * h * c) * (Y' : G)⁻¹ = Y * c * h * (Y' * c⁻¹ : G)⁻¹
      group
    rw [e, hρ, map_mul, map_mul, map_inv]
    group
  · intro Y₁ Y₁' Y₂ Y₂' e hAA
    have e1 : ((C⁻¹ * (Y₂⁻¹ * Y₁) * C : H) : G) * h * ((C * (Y₁'⁻¹ * Y₂') * C⁻¹ : H) : G) = h := by
      change c⁻¹ * ((Y₂ : G)⁻¹ * Y₁) * c * h * (c * ((Y₁' : G)⁻¹ * Y₂') * c⁻¹) = h
      calc c⁻¹ * ((Y₂ : G)⁻¹ * Y₁) * c * h * (c * ((Y₁' : G)⁻¹ * Y₂') * c⁻¹) =
            c⁻¹ * (Y₂ : G)⁻¹ * (Y₁ * (c * h * c) * (Y₁' : G)⁻¹) * Y₂' * c⁻¹ := by group
        _ = h := by
          rw [show (Y₁ : G) * (c * h * c) * (Y₁' : G)⁻¹ = Y₂ * (c * h * c) * (Y₂' : G)⁻¹ from e]
          group
    rcases stab _ (C⁻¹ * (Y₂⁻¹ * Y₁) * C).2 _ (C * (Y₁'⁻¹ * Y₂') * C⁻¹).2 e1 with ⟨e2, e3⟩ | ⟨e2, -⟩
    · have e2 : C⁻¹ * (Y₂⁻¹ * Y₁) * C = 1 := Subtype.ext e2
      have e3 : C * (Y₁'⁻¹ * Y₂') * C⁻¹ = 1 := Subtype.ext e3
      constructor
      · have : Y₂⁻¹ * Y₁ = C * (C⁻¹ * (Y₂⁻¹ * Y₁) * C) * C⁻¹ := by group
        rw [e2, mul_one, mul_inv_cancel] at this
        exact (inv_mul_eq_one.1 this).symm
      · have : Y₁'⁻¹ * Y₂' = C⁻¹ * (C * (Y₁'⁻¹ * Y₂') * C⁻¹) * C := by group
        rw [e3, mul_one, inv_mul_cancel] at this
        exact inv_mul_eq_one.1 this
    · exfalso
      rw [← map_inv, ← map_mul, hA] at hAA
      refine hP.notMem ?_
      rw [← e2]
      change c⁻¹ * ((Y₂ : G)⁻¹ * Y₁) * c ∈ T
      have h1 : (Y₁ : G)⁻¹ * Y₂ ∈ T := hAA
      have h2 := T.inv_mem h1
      rw [mul_inv_rev, inv_inv] at h2
      exact T.mul_mem (T.mul_mem (T.inv_mem hc) h2) hc
  · intro Y Y' w
    obtain ⟨W, rfl⟩ := hψ w
    by_cases h1 : ((W⁻¹ * Y : H) : G) ∈ T
    · exact ⟨Y, Y', rfl, by rw [← map_inv, ← map_mul, hA]; exact h1⟩
    let J : H := ⟨j, hP.j_mem⟩
    refine ⟨Y * (C * J * C⁻¹), Y' * (C⁻¹ * J * C), ?_, ?_⟩
    · change (Y : G) * (c * h * c) * (Y' : G)⁻¹ =
        Y * (c * j * c⁻¹) * (c * h * c) * (Y' * (c⁻¹ * j * c) : G)⁻¹
      calc (Y : G) * (c * h * c) * (Y' : G)⁻¹ = Y * c * (h * 1) * c * (Y' : G)⁻¹ := by group
        _ = Y * c * (h * (j * j⁻¹)) * c * (Y' : G)⁻¹ := by rw [mul_inv_cancel j]
        _ = Y * c * (h * j) * j⁻¹ * c * (Y' : G)⁻¹ := by group
        _ = Y * c * (j * h) * j⁻¹ * c * (Y' : G)⁻¹ := by rw [hhj]
        _ = _ := by group
    · rw [← map_inv, ← map_mul, hA]
      have h2 : ((C * J * C⁻¹ : H) : G) ∉ T := by
        intro h3
        have h3 : c * j * c⁻¹ ∈ T := h3
        exact hP.notMem ((T.mul_mem_cancel_left hc).1 ((T.mul_mem_cancel_right (T.inv_mem hc)).1 h3))
      have h3 := hP.mul_mem_of_notMem (W⁻¹ * Y).2 (C * J * C⁻¹).2 h1 h2
      have e : ((W⁻¹ * (Y * (C * J * C⁻¹)) : H) : G) =
          ((W⁻¹ * Y : H) : G) * ((C * J * C⁻¹ : H) : G) := by
        rw [← mul_assoc]
        rfl
      rw [e]
      exact h3

end DihedralPair

end HPT

end
