-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.Definitions

/-! # Parity on a graph of rows (Lemma 5, Section 2.2) -/

@[expose] public section

universe u

namespace HPT

/-- Two vertices of the multigraph with edges `e` from `src e` to `tgt e` lie in one component. -/
def Joined {V E : Type*} (src tgt : E → V) : V → V → Prop :=
  Relation.EqvGen fun a b => ∃ e, src e = a ∧ tgt e = b

open Classical in
/-- **Parity on a graph of rows.** Give every vertex `v` of a finite multigraph a bit `b v`. One can
put opposite bits `x e` and `x e + 1` on the two ends of every edge, with sum `b v` at each vertex
`v`, if and only if in each component the sum of the prescribed bits is the number of edges
modulo two. -/
theorem parity_graph {V E : Type u} [Fintype V] [Fintype E] (src tgt : E → V) (b : V → ZMod 2) :
    (∃ x : E → ZMod 2, ∀ v, (∑ e, if src e = v then x e else 0) +
        (∑ e, if tgt e = v then x e + 1 else 0) = b v) ↔
      ∀ v₀, (∑ v, if Joined src tgt v v₀ then b v else 0) =
        ∑ e, if Joined src tgt (src e) v₀ then (1 : ZMod 2) else 0 := by
  -- the pairing of a function on vertices with the end sums
  have pair : ∀ (φ : V → ZMod 2) (x : E → ZMod 2),
      ∑ v, φ v * ((∑ e, if src e = v then x e else 0) + ∑ e, if tgt e = v then x e + 1 else 0) =
        ∑ e, (φ (src e) * x e + φ (tgt e) * (x e + 1)) := by
    intro φ x
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp
    · rw [Finset.sum_comm]
      simp only [← mul_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [mul_add]
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have hjoin : ∀ e v₀, Joined src tgt (tgt e) v₀ ↔ Joined src tgt (src e) v₀ := fun e v₀ =>
    ⟨fun h => (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩).trans _ _ _ h,
      fun h => ((Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩).symm _ _).trans _ _ _ h⟩
  constructor
  · rintro ⟨x, hx⟩ v₀
    have h := pair (fun v => if Joined src tgt v v₀ then 1 else 0) x
    simp only [hx, ite_mul, one_mul, zero_mul, hjoin] at h
    rw [h]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [← add_assoc, two, zero_add]
    · rfl
  · intro hb
    let D : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
      { toFun := fun x v => (∑ e, if src e = v then x e else 0) + ∑ e, if tgt e = v then x e else 0
        map_add' := fun x y => by
          funext v
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        map_smul' := fun a x => by
          funext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_ite,
            mul_zero] }
    let c : V → ZMod 2 := fun v => ∑ e, if tgt e = v then 1 else 0
    suffices h : b - c ∈ LinearMap.range D by
      obtain ⟨x, hx⟩ := h
      refine ⟨x, fun v => ?_⟩
      have := congrFun hx v
      change (∑ e, if src e = v then x e else 0) + (∑ e, if tgt e = v then x e else 0) =
        b v - ∑ e, (if tgt e = v then 1 else 0) at this
      rw [eq_sub_iff_add_eq, add_assoc, ← Finset.sum_add_distrib] at this
      rw [← this]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    by_contra hne
    obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_notMem hne
    let φ : V → ZMod 2 := fun v => F (Pi.single v 1)
    have hFφ : ∀ y : V → ZMod 2, F y = ∑ v, φ v * y v := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : (Pi.single v (y v) : V → ZMod 2) = y v • Pi.single v 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    -- `φ` is constant on components
    have hφe : ∀ e, φ (src e) = φ (tgt e) := by
      intro e
      have h0 : F (D (Pi.single e 1)) = 0 := hle ⟨_, rfl⟩
      rw [hFφ] at h0
      have h1 : ∀ v, D (Pi.single e 1) v =
          (if src e = v then 1 else 0) + if tgt e = v then 1 else 0 := by
        intro v
        change (∑ e', if src e' = v then (Pi.single e 1 : E → ZMod 2) e' else 0) +
          (∑ e', if tgt e' = v then (Pi.single e 1 : E → ZMod 2) e' else 0) = _
        congr 1
        · rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ he
            simp [Pi.single_eq_of_ne he]
          · simp
        · rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ he
            simp [Pi.single_eq_of_ne he]
          · simp
      simp only [h1, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
      have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact this _ _ h0
    have hφ : ∀ v w, Joined src tgt v w → φ v = φ w := by
      intro v w h
      induction h with
      | rel _ _ h => obtain ⟨e, rfl, rfl⟩ := h; exact hφe e
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    -- sum over components
    let R : Setoid V := ⟨Joined src tgt, Relation.EqvGen.is_equivalence _⟩
    have hsplit : ∀ (W : Type u) [Fintype W] (p : W → V) (y : W → ZMod 2),
        ∑ w, φ (p w) * y w =
          ∑ q : Quotient R, φ q.out * ∑ w, if Joined src tgt (p w) q.out then y w else 0 := by
      intro W _ p y
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (Quotient.mk R (p w))]
      · have h : Joined src tgt (p w) (Quotient.mk R (p w)).out :=
          (Quotient.exact (Quotient.out_eq (Quotient.mk R (p w))) : R _ _).symm _ _
        rw [ite_eq_left h, hφ _ _ h]
      · intro q _ hq
        have h : ¬ Joined src tgt (p w) q.out := by
          intro h
          exact hq ((Quotient.out_eq q).symm.trans (Quotient.sound (s := R) (h.symm _ _)))
        rw [ite_eq_right h, mul_zero]
      · simp
    apply hF
    rw [map_sub, sub_eq_zero, hFφ, hFφ]
    have h1 := hsplit V id b
    have h2 := hsplit E src fun _ => 1
    simp only [id] at h1
    rw [h1]
    simp only [hb]
    rw [← h2]
    change _ = ∑ v, φ v * ∑ e, (if tgt e = v then (1 : ZMod 2) else 0)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [hφe]

end HPT

end
