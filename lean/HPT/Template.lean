-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.FreeCells

/-! # Templates with three classes of quotients on five and eight points (Section 3.3) -/

@[expose] public section

universe u

namespace HPT

variable {G : Type u} [Group G]

theorem card_one_of_existsUnique {α : Type*} {P : α → Prop} (h : ∃! a, P a) :
    Nat.card {a // P a} = 1 := by
  obtain ⟨a, ha, hu⟩ := h
  have : Unique {a // P a} := ⟨⟨a, ha⟩, fun b => Subtype.ext (hu b b.2)⟩
  exact Nat.card_unique

theorem existsUnique_of_card_one {α : Type*} {P : α → Prop} (h : Nat.card {a // P a} = 1) :
    ∃! a, P a := by
  obtain ⟨h1, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  exact ⟨a, a.2, fun b hb => congrArg Subtype.val (h1.elim ⟨b, hb⟩ a)⟩

/-- One block of a template is filled. `O i j e` says that the block uses class `e` on the pair `ij`. -/
def BlockFilled {v : ℕ} (X : Fin 3 → Set G) (O : Fin v → Fin v → Fin 3 → Prop) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (S : ι → Finset (Fin v)) (g : ι → Fin v → G),
    (∀ s, (S s).card = 3) ∧
    (∀ i j, i ≠ j → ∀ s, i ∈ S s → j ∈ S s → ∃ e, O i j e ∧ g s i * (g s j)⁻¹ ∈ X e) ∧
    ∀ i j e, i ≠ j → O i j e → ∀ x ∈ X e, ∃! s, i ∈ S s ∧ j ∈ S s ∧ g s i * (g s j)⁻¹ = x

/-- If every pair uses each class in exactly one block and the blocks are filled, then the union of the
classes is filled. -/
theorem fills_of_blocks {v : ℕ} {β : Type} [Finite β] {X : Fin 3 → Set G}
    (hX : ∀ x e e', x ∈ X e → x ∈ X e' → e = e') (O : β → Fin v → Fin v → Fin 3 → Prop)
    (h : ∀ i j, i ≠ j → ∀ e, ∃ b, O b i j e ∧ ∀ b', O b' i j e → b' = b)
    (hO : ∀ b, BlockFilled X (O b)) : Fills (Fin v) {x | ∃ e, x ∈ X e} := by
  choose ι hι S g h3 hm ho using hO
  refine ⟨Σ b, ι b, inferInstance, fun r => S r.1 r.2, fun r => g r.1 r.2, fun r => h3 r.1 r.2,
    fun i j hij r hi hj => ?_, fun i j hij x hx => card_one_of_existsUnique ?_⟩
  · obtain ⟨e, -, he⟩ := hm r.1 i j hij r.2 hi hj
    exact ⟨e, he⟩
  · obtain ⟨e, he⟩ := hx
    obtain ⟨b, hb, hu⟩ := h i j hij e
    obtain ⟨s, hs, hsu⟩ := ho b i j e hij hb x he
    refine ⟨⟨b, s⟩, hs, ?_⟩
    rintro ⟨b', s'⟩ ⟨h1, h2, h4⟩
    obtain ⟨e', he', hx'⟩ := hm b' i j hij s' h1 h2
    have h4 : g b' s' i * (g b' s' j)⁻¹ = x := h4
    rw [h4] at hx'
    obtain rfl := hX x e' e hx' he
    obtain rfl := hu b' he'
    rw [hsu s' ⟨h1, h2, h4⟩]

/-- The classes used by a triangle: class `c a` on the edge from its point `a` to the next one. -/
def triUses {v : ℕ} (p : Fin 3 → Fin v) (c : Fin 3 → Fin 3) (i j : Fin v) (e : Fin 3) : Bool :=
  decide (∃ a : Fin 3, c a = e ∧ ((p a = i ∧ p (a + 1) = j) ∨ (p a = j ∧ p (a + 1) = i)))

/-- The class used by a four-set, the same on every pair. -/
def fourUses {v : ℕ} (q : Fin 4 → Fin v) (d : Fin 3) (i j : Fin v) (e : Fin 3) : Bool :=
  decide (d = e ∧ (∃ a, q a = i) ∧ ∃ a, q a = j)

/-- Label the points of a triangle so that its quotients are given elements with product one. -/
theorem triangle_labels {v : ℕ} {p : Fin 3 → Fin v} (hp : Function.Injective p) {ι : Type u}
    (a : Fin 3 → ι → G) (hprod : ∀ r, a 0 r * a 1 r * a 2 r = 1) :
    ∃ g : ι → Fin v → G, ∀ s k, g s (p k) * (g s (p (k + 1)))⁻¹ = a k s := by
  let l : ι → Fin 3 → G := fun s => ![1, (a 0 s)⁻¹, a 2 s]
  have hg : ∀ s k, Function.extend p (l s) 1 (p k) = l s k := fun s k => hp.extend_apply _ _ _
  refine ⟨fun s => Function.extend p (l s) 1, fun s k => ?_⟩
  change Function.extend p (l s) 1 (p k) * (Function.extend p (l s) 1 (p (k + 1)))⁻¹ = _
  rw [hg, hg]
  have three : k = 0 ∨ k = 1 ∨ k = 2 := by
    revert k
    decide
  rcases three with rfl | rfl | rfl
  · change 1 * ((a 0 s)⁻¹)⁻¹ = _
    group
  · change (a 0 s)⁻¹ * (a 2 s)⁻¹ = _
    rw [← mul_inv_rev, inv_eq_iff_mul_eq_one]
    have h1 : a 2 s * (a 0 s * a 1 s) = 1 := mul_eq_one_comm.1 (hprod s)
    rw [mul_assoc, h1]
  · change a 2 s * (1 : G)⁻¹ = _
    group

theorem triangle_filled {v : ℕ} {X : Fin 3 → Set G} (hinv : ∀ e, ∀ x ∈ X e, x⁻¹ ∈ X e)
    {p : Fin 3 → Fin v} (hp : Function.Injective p) (c : Fin 3 → Fin 3)
    (hf : ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → G),
      (∀ k, Set.BijOn (a k) Set.univ (X (c k))) ∧ ∀ r, a 0 r * a 1 r * a 2 r = 1) :
    BlockFilled X fun i j e => triUses p c i j e = true := by
  obtain ⟨ι, hι, a, ha, hprod⟩ := hf
  obtain ⟨g, hq⟩ := triangle_labels hp a hprod
  have hq' : ∀ s k, g s (p (k + 1)) * (g s (p k))⁻¹ = (a k s)⁻¹ := by
    intro s k
    rw [← hq, mul_inv_rev, inv_inv]
  have hmem : ∀ k, p k ∈ Finset.univ.image p := fun k => Finset.mem_image_of_mem p (Finset.mem_univ k)
  have hstep : ∀ k k' : Fin 3, k ≠ k' → k' = k + 1 ∨ k = k' + 1 := by decide
  refine ⟨ι, hι, fun _ => Finset.univ.image p, g, fun _ => ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  · intro i j hij s hi hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hj
    rcases hstep k k' (fun h => hij (h ▸ rfl)) with rfl | rfl
    · exact ⟨c k, decide_eq_true ⟨k, rfl, Or.inl ⟨rfl, rfl⟩⟩, by
        rw [hq]; exact (ha k).mapsTo (Set.mem_univ s)⟩
    · exact ⟨c k', decide_eq_true ⟨k', rfl, Or.inr ⟨rfl, rfl⟩⟩, by
        rw [hq']; exact hinv _ _ ((ha k').mapsTo (Set.mem_univ s))⟩
  · intro i j e _ hO x hx
    obtain ⟨k, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := of_decide_eq_true hO
    · obtain ⟨s, -, hs⟩ := (ha k).surjOn hx
      refine ⟨s, ⟨hmem _, hmem _, by rw [hq, hs]⟩, fun s' h => ?_⟩
      have h1 := h.2.2
      rw [hq] at h1
      exact (ha k).injOn (Set.mem_univ _) (Set.mem_univ _) (h1.trans hs.symm)
    · obtain ⟨s, -, hs⟩ := (ha k).surjOn (hinv _ x hx)
      refine ⟨s, ⟨hmem _, hmem _, by rw [hq', hs, inv_inv]⟩, fun s' h => ?_⟩
      have h1 := h.2.2
      rw [hq', inv_eq_iff_eq_inv] at h1
      exact (ha k).injOn (Set.mem_univ _) (Set.mem_univ _) (h1.trans hs.symm)

theorem four_filled {v : ℕ} {X : Fin 3 → Set G} {q : Fin 4 → Fin v} (hq : Function.Injective q)
    (d : Fin 3) (hf : Fills (Fin 4) (X d)) :
    BlockFilled X fun i j e => fourUses q d i j e = true := by
  obtain ⟨ι, hι, S, l, h3, hm, ho⟩ := hf
  let g : ι → Fin v → G := fun s => Function.extend q (l s) 1
  have hg : ∀ s k, g s (q k) = l s k := fun s k => hq.extend_apply _ _ _
  have hmem : ∀ s k, q k ∈ (S s).image q ↔ k ∈ S s := fun s k => hq.mem_finset_image
  refine ⟨ι, hι, fun s => (S s).image q, g, fun s => ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hq, h3]
  · intro i j hij s hi hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hj
    refine ⟨d, decide_eq_true ⟨rfl, ⟨k, rfl⟩, k', rfl⟩, ?_⟩
    rw [hg, hg]
    exact hm k k' (fun h => hij (h ▸ rfl)) s hk hk'
  · intro i j e hij hO x hx
    obtain ⟨rfl, ⟨k, rfl⟩, k', rfl⟩ := of_decide_eq_true hO
    obtain ⟨s, hs, hu⟩ := existsUnique_of_card_one (ho k k' (fun h => hij (h ▸ rfl)) x hx)
    refine ⟨s, ⟨(hmem _ _).2 hs.1, (hmem _ _).2 hs.2.1, by rw [hg, hg]; exact hs.2.2⟩, fun s' h => ?_⟩
    have h1 := h.2.2
    rw [hg, hg] at h1
    exact hu s' ⟨(hmem _ _).1 h.1, (hmem _ _).1 h.2.1, h1⟩

/-- The ten triples on five points, each pair in three of them. -/
def fivePoints : Fin 10 → Fin 3 → Fin 5 :=
    ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 2, 3], ![0, 2, 4], ![0, 3, 4], ![1, 2, 3],
      ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]]

/-- The classes on the edges of the ten triples. -/
def fiveClasses : Fin 10 → Fin 3 → Fin 3 :=
    ![![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![1, 0, 1], ![2, 0, 1], ![2, 0, 2], ![1, 1, 1],
      ![2, 1, 1], ![2, 1, 2], ![2, 2, 2]]

/-- The twenty-four triples on eight points. -/
def eightPoints : Fin 24 → Fin 3 → Fin 8 :=
    ![![4, 1, 2], ![4, 1, 3], ![4, 2, 3], ![5, 0, 2], ![5, 0, 3], ![5, 2, 3], ![6, 0, 1],
      ![6, 0, 3], ![6, 1, 3], ![7, 0, 1], ![7, 0, 2], ![7, 1, 2], ![0, 4, 5], ![0, 4, 6],
      ![0, 4, 7], ![1, 5, 4], ![1, 5, 6], ![1, 5, 7], ![2, 6, 4], ![2, 6, 5], ![2, 6, 7],
      ![3, 7, 4], ![3, 7, 5], ![3, 7, 6]]

/-- The classes on the edges of the twenty-four triples. -/
def eightClasses : Fin 24 → Fin 3 → Fin 3 :=
    ![![0, 1, 0], ![1, 1, 0], ![1, 1, 1], ![0, 1, 0], ![1, 1, 0], ![1, 2, 1], ![0, 1, 0],
      ![1, 2, 0], ![1, 2, 1], ![0, 2, 0], ![1, 2, 0], ![1, 2, 1], ![0, 1, 2], ![1, 1, 2],
      ![2, 1, 2], ![0, 2, 2], ![1, 1, 2], ![2, 1, 2], ![0, 2, 2], ![1, 2, 2], ![2, 1, 2],
      ![0, 2, 2], ![1, 2, 2], ![2, 2, 2]]

/-- The two four-sets on eight points, which use class zero. -/
def eightFours : Fin 2 → Fin 4 → Fin 8 := ![![0, 1, 2, 3], ![4, 5, 6, 7]]

/-- The classes that a block of the eight-point template uses. -/
def eightUses : Fin 24 ⊕ Fin 2 → Fin 8 → Fin 8 → Fin 3 → Bool
  | .inl r => triUses (eightPoints r) (eightClasses r)
  | .inr r => fourUses (eightFours r) 0

/-- **Three classes on five and eight points.** Let `X 0`, `X 1`, `X 2` be disjoint and inverse-closed
sets such that any three of them, repetitions allowed, can be filled on a triangle. Then their union has
a filling on five points. If `X 0` also has a filling on four points, their union has a filling on eight
points. -/
theorem fills_of_three_classes {X : Fin 3 → Set G} (hX : ∀ x e e', x ∈ X e → x ∈ X e' → e = e')
    (hinv : ∀ e, ∀ x ∈ X e, x⁻¹ ∈ X e)
    (hf : ∀ c : Fin 3 → Fin 3, ∃ (ι : Type u) (_ : Finite ι) (a : Fin 3 → ι → G),
      (∀ k, Set.BijOn (a k) Set.univ (X (c k))) ∧ ∀ r, a 0 r * a 1 r * a 2 r = 1) :
    Fills (Fin 5) {x | ∃ e, x ∈ X e} ∧
      (Fills (Fin 4) (X 0) → Fills (Fin 8) {x | ∃ e, x ∈ X e}) := by
  constructor
  · refine fills_of_blocks hX (fun r i j e => triUses (fivePoints r) (fiveClasses r) i j e = true)
      (by decide +kernel) fun r => triangle_filled hinv ?_ _ (hf _)
    revert r
    decide +kernel
  · intro h4
    refine fills_of_blocks hX (fun r i j e => eightUses r i j e = true) (by decide +kernel) ?_
    rintro (r | r)
    · refine triangle_filled hinv (p := eightPoints r) ?_ (eightClasses r) (hf _)
      revert r
      decide +kernel
    · refine four_filled (q := eightFours r) ?_ 0 h4
      revert r
      decide +kernel

end HPT

end
