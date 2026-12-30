-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.DoubleLift

/-! # The central lift on six points (two pentagons, Lemma 6, Section 2.2) -/

@[expose] public section

universe u

namespace HPT

/-- Transport of a design along a bijection of the points. -/
theorem HasDesign.of_equiv {P P' : Type} {G : Type u} [Group G] {K : Set ℕ} {t : ℕ} (e : P ≃ P')
    (h : HasDesign P G K t) : HasDesign P' G K t := by
  obtain ⟨ι, hι, S, g, hS, hd⟩ := h
  refine ⟨ι, hι, fun r => (S r).map e.toEmbedding, fun r p => g r (e.symm p),
    fun r => by rw [Finset.card_map]; exact hS r, fun i j hij x => ?_⟩
  rw [← hd (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h)) x]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
  simp only [Finset.mem_map_equiv]

namespace Six

/-- The points: `none` is the point `∞` and `some i` is `i` modulo five. -/
abbrev Pt := Option (Fin 5)

/-- The faces: `(true, i)` is the outer face `O_i` and `(false, i)` is the inner face `I_i`. -/
def face : Bool × Fin 5 → Finset Pt
  | (true, i) => {none, some i, some (i + 1)}
  | (false, i) => {some (i + 3), some i, some (i + 1)}

/-- The directed pairs: spokes `∞ → i`, sides `i → i + 1` and diagonals `i + 3 → i`. -/
def hd : Fin 3 × Fin 5 → Pt
  | (0, _) => none
  | (1, i) => some i
  | (2, i) => some (i + 3)

def tl : Fin 3 × Fin 5 → Pt
  | (0, i) => some i
  | (1, i) => some (i + 1)
  | (2, i) => some i

theorem hd_ne_tl : ∀ a, hd a ≠ tl a := by decide

theorem slot : ∀ i j, i ≠ j → ∃ a, (hd a = i ∧ tl a = j) ∨ (hd a = j ∧ tl a = i) := by decide

theorem slot_unique : ∀ a a', (hd a = hd a' ∧ tl a = tl a') ∨ (hd a = tl a' ∧ tl a = hd a') →
    a = a' := by decide +kernel

theorem face_card : ∀ c, (face c).card = 3 := by decide

theorem mem_spoke : ∀ i c, (hd (0, i) ∈ face c ∧ tl (0, i) ∈ face c) ↔
    (c = (true, i) ∨ c = (true, i + 4)) := by decide

theorem mem_side : ∀ i c, (hd (1, i) ∈ face c ∧ tl (1, i) ∈ face c) ↔
    (c = (false, i) ∨ c = (true, i)) := by decide

theorem mem_diag : ∀ i c, (hd (2, i) ∈ face c ∧ tl (2, i) ∈ face c) ↔
    (c = (false, i) ∨ c = (false, i + 2)) := by decide

variable {G Q : Type u} [Group G] [Group Q]

/-- The labels of a row on the face `(_, i)` with outgoing quotients `A` to `i` and `B` to
`i + 1`. -/
def lab (i : Fin 5) (A B : G) (p : Pt) : G :=
  if p = some i then A⁻¹ else if p = some (i + 1) then B⁻¹ else 1

theorem lab_fst (i : Fin 5) (A B : G) : lab i A B (some i) = A⁻¹ := by simp [lab]

theorem lab_snd (i : Fin 5) (A B : G) : lab i A B (some (i + 1)) = B⁻¹ := by
  have : ∀ i : Fin 5, i + 1 ≠ i := by decide
  simp [lab, this]

theorem lab_none (i : Fin 5) (A B : G) : lab i A B none = 1 := by simp [lab]

theorem lab_far (i : Fin 5) (A B : G) : lab i A B (some (i + 3)) = 1 := by
  have h1 : ∀ i : Fin 5, i + 3 ≠ i := by decide
  have h2 : ∀ i : Fin 5, i + 3 ≠ i + 1 := by decide
  simp [lab, h1, h2]

end Six

open Six in
/-- **Two pentagons.** Let `Q` be the quotient of `G` by a central involution `s`. If `Q` has even
order, a complete mapping and a generating set `{a, b}`, then `F_6(G)` holds. -/
theorem central_lift_six {G Q : Type u} [Group G] [Group Q] [Finite Q] {s : G} {π : G →* Q}
    (hπ : CentralQuotient s π) (heven : Even (Nat.card Q)) (hcm : HasCompleteMapping Q)
    (a b : Q) (hgen : Subgroup.closure {a, b} = ⊤) : F 6 G := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨f₀, hf₀, hz₀⟩ := hcm
  let f : Q ≃ Q := Equiv.ofBijective f₀ hf₀
  have hz : Function.Bijective fun x => x⁻¹ * f x := hz₀
  -- the five complete mappings
  let f' : Fin 5 → Q ≃ Q := ![f.trans (Equiv.mulRight b), f, f, f, f.trans (Equiv.mulRight a)]
  have hz' : ∀ i, Function.Bijective fun x => x⁻¹ * f' i x := by
    have h1 : ∀ c : Q, Function.Bijective fun x => x⁻¹ * (f x * c) := by
      intro c
      have : (fun x => x⁻¹ * (f x * c)) = (Equiv.mulRight c) ∘ fun x => x⁻¹ * f x := by
        funext x
        exact (mul_assoc _ _ _).symm
      rw [this]
      exact (Equiv.bijective _).comp hz
    intro i
    fin_cases i
    · exact h1 b
    · exact hz
    · exact hz
    · exact hz
    · exact h1 a
  let z : Fin 5 → Q ≃ Q := fun i => Equiv.ofBijective _ (hz' i)
  have hzv : ∀ i x, z i x = x⁻¹ * f' i x := fun i x => rfl
  -- the outgoing quotients and the side quotient of a row
  let pA : Bool × Fin 5 → Q ≃ Q := fun c => if c = (true, 0) then f' 0 else Equiv.refl Q
  let pB : Bool × Fin 5 → Q ≃ Q := fun c => if c = (true, 0) then Equiv.refl Q else f' c.2
  let pZ : Bool × Fin 5 → Q ≃ Q := fun c =>
    if c = (true, 0) then (z 0).trans (Equiv.inv Q) else z c.2
  have hpZ : ∀ c x, pZ c x = (pA c x)⁻¹ * pB c x := by
    intro c x
    by_cases h : c = (true, 0)
    · simp only [pZ, pA, pB, h, ite_true]
      change (z 0 x)⁻¹ = (f' 0 x)⁻¹ * x
      rw [hzv]
      group
    · simp only [pZ, pA, pB, h, ite_false]
      rfl
  -- lift by a section
  let σ : Q → G := Function.surjInv hπ.surj
  have hσ : ∀ q, π (σ q) = q := Function.surjInv_eq hπ.surj
  let κ : Type u := ULift (Bool × Fin 5) × Q
  let S : κ → Finset Pt := fun r => face r.1.down
  let g : κ → Pt → G := fun r => lab r.1.down.2 (σ (pA r.1.down r.2)) (σ (pB r.1.down r.2))
  let mk : Bool × Fin 5 → Q → κ := fun c x => (⟨c⟩, x)
  let r₁ : Fin 3 × Fin 5 → Q → κ
    | (0, i), q => mk (true, i) ((pA (true, i)).symm q)
    | (1, i), q => mk (false, i) ((pZ (false, i)).symm q)
    | (2, i), q => mk (false, i) ((pA (false, i)).symm q)
  let r₂ : Fin 3 × Fin 5 → Q → κ
    | (0, i), q => mk (true, i + 4) ((pB (true, i + 4)).symm q)
    | (1, i), q => mk (true, i) ((pZ (true, i)).symm q)
    | (2, i), q => mk (false, i + 2) ((pB (false, i + 2)).symm q⁻¹)
  have e41 : ∀ i : Fin 5, i + 4 + 1 = i := by decide
  have e21 : ∀ i : Fin 5, i + 2 + 1 = i + 3 := by decide
  have e23 : ∀ i : Fin 5, i + 2 + 3 = i := by decide
  -- quotients of the lifted rows
  have q0 : ∀ i x, g (mk (true, i) x) (hd (0, i)) * (g (mk (true, i) x) (tl (0, i)))⁻¹ =
      σ (pA (true, i) x) := by
    intro i x
    change lab i _ _ none * (lab i _ _ (some i))⁻¹ = _
    rw [lab_none, lab_fst, inv_inv, one_mul]
  have q0' : ∀ i x, g (mk (true, i + 4) x) (hd (0, i)) * (g (mk (true, i + 4) x) (tl (0, i)))⁻¹ =
      σ (pB (true, i + 4) x) := by
    intro i x
    have h := lab_snd (i + 4) (σ (pA (true, i + 4) x)) (σ (pB (true, i + 4) x))
    rw [e41] at h
    change lab (i + 4) _ _ none * (lab (i + 4) _ _ (some i))⁻¹ = _
    rw [lab_none, h, inv_inv, one_mul]
  have q1 : ∀ t i x, g (mk (t, i) x) (hd (1, i)) * (g (mk (t, i) x) (tl (1, i)))⁻¹ =
      (σ (pA (t, i) x))⁻¹ * σ (pB (t, i) x) := by
    intro t i x
    change lab i _ _ (some i) * (lab i _ _ (some (i + 1)))⁻¹ = _
    rw [lab_fst, lab_snd, inv_inv]
  have q2 : ∀ i x, g (mk (false, i) x) (hd (2, i)) * (g (mk (false, i) x) (tl (2, i)))⁻¹ =
      σ (pA (false, i) x) := by
    intro i x
    change lab i _ _ (some (i + 3)) * (lab i _ _ (some i))⁻¹ = _
    rw [lab_far, lab_fst, inv_inv, one_mul]
  have q2' : ∀ i x, g (mk (false, i + 2) x) (hd (2, i)) *
      (g (mk (false, i + 2) x) (tl (2, i)))⁻¹ = (σ (pB (false, i + 2) x))⁻¹ := by
    intro i x
    have h := lab_snd (i + 2) (σ (pA (false, i + 2) x)) (σ (pB (false, i + 2) x))
    have h' := lab_far (i + 2) (σ (pA (false, i + 2) x)) (σ (pB (false, i + 2) x))
    rw [e21] at h
    rw [e23] at h'
    change lab (i + 2) _ _ (some (i + 3)) * (lab (i + 2) _ _ (some i))⁻¹ = _
    rw [h, h', inv_one, mul_one]
  have hmk : ∀ c c' x x', mk c x = mk c' x' ↔ c = c' ∧ x = x' := by
    intro c c' x x'
    exact ⟨fun h => ⟨congrArg (fun r : κ => r.1.down) h, congrArg (fun r : κ => r.2) h⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hrow : ∀ a q r, (hd a ∈ S r ∧ tl a ∈ S r ∧ π (g r (hd a) * (g r (tl a))⁻¹) = q) ↔
      (r = r₁ a q ∨ r = r₂ a q) := by
    rintro ⟨k, i⟩ q ⟨⟨c⟩, x⟩
    change (hd (k, i) ∈ face c ∧ tl (k, i) ∈ face c ∧ _) ↔ (mk c x = _ ∨ mk c x = _)
    rw [← and_assoc]
    have hsplit : k = 0 ∨ k = 1 ∨ k = 2 := by
      have : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      exact this k
    rcases hsplit with rfl | rfl | rfl
    · rw [mem_spoke]
      change _ ↔ (mk c x = mk (true, i) ((pA (true, i)).symm q) ∨
        mk c x = mk (true, i + 4) ((pB (true, i + 4)).symm q))
      rw [hmk, hmk, Equiv.eq_symm_apply, Equiv.eq_symm_apply, or_and_right]
      refine or_congr (and_congr_right ?_) (and_congr_right ?_)
      · rintro rfl
        change π (g (mk (true, i) x) _ * (g (mk (true, i) x) _)⁻¹) = q ↔ _
        rw [q0, hσ]
      · rintro rfl
        change π (g (mk (true, i + 4) x) _ * (g (mk (true, i + 4) x) _)⁻¹) = q ↔ _
        rw [q0', hσ]
    · rw [mem_side]
      change _ ↔ (mk c x = mk (false, i) ((pZ (false, i)).symm q) ∨
        mk c x = mk (true, i) ((pZ (true, i)).symm q))
      rw [hmk, hmk, Equiv.eq_symm_apply, Equiv.eq_symm_apply, or_and_right]
      refine or_congr (and_congr_right ?_) (and_congr_right ?_)
      · rintro rfl
        change π (g (mk (false, i) x) _ * (g (mk (false, i) x) _)⁻¹) = q ↔ _
        rw [q1, map_mul, map_inv, hσ, hσ, hpZ]
      · rintro rfl
        change π (g (mk (true, i) x) _ * (g (mk (true, i) x) _)⁻¹) = q ↔ _
        rw [q1, map_mul, map_inv, hσ, hσ, hpZ]
    · rw [mem_diag]
      change _ ↔ (mk c x = mk (false, i) ((pA (false, i)).symm q) ∨
        mk c x = mk (false, i + 2) ((pB (false, i + 2)).symm q⁻¹))
      rw [hmk, hmk, Equiv.eq_symm_apply, Equiv.eq_symm_apply, or_and_right]
      refine or_congr (and_congr_right ?_) (and_congr_right ?_)
      · rintro rfl
        change π (g (mk (false, i) x) _ * (g (mk (false, i) x) _)⁻¹) = q ↔ _
        rw [q2, hσ]
      · rintro rfl
        change π (g (mk (false, i + 2) x) _ * (g (mk (false, i + 2) x) _)⁻¹) = q ↔ _
        rw [q2', map_inv, hσ, inv_eq_iff_eq_inv]
  have hr : ∀ a q, r₁ a q ≠ r₂ a q := by
    have n4 : ∀ i : Fin 5, i ≠ i + 4 := by decide
    have n2 : ∀ i : Fin 5, i ≠ i + 2 := by decide
    rintro ⟨k, i⟩ q h
    have hsplit : k = 0 ∨ k = 1 ∨ k = 2 := by
      have : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      exact this k
    rcases hsplit with rfl | rfl | rfl
    · exact n4 i (Prod.mk.inj ((hmk _ _ _ _).1 h).1).2
    · exact absurd (Prod.mk.inj ((hmk _ _ _ _).1 h).1).1 (by decide)
    · exact n2 i (Prod.mk.inj ((hmk _ _ _ _).1 h).1).2
  refine HasDesign.of_equiv (finSuccEquiv 5).symm ?_
  refine double_lift hπ hd tl hd_ne_tl slot slot_unique S (fun r => face_card _) g r₁ r₂ hr hrow ?_
  intro φ hφ
  -- `φ` is constant
  let ψ : Bool × Fin 5 → Q → ZMod 2 := fun c x => φ (1, c.2) (pZ c x)
  have hψ1 : ∀ a q c x, mk c x = r₁ a q ∨ mk c x = r₂ a q → φ a q = ψ c x := by
    rintro a q ⟨t, i⟩ x h
    refine hφ (mk (t, i) x) a q (1, i) _ h ?_
    cases t
    · exact Or.inl (by change _ = mk _ _; rw [Equiv.symm_apply_apply])
    · exact Or.inr (by change _ = mk _ _; rw [Equiv.symm_apply_apply])
  have spoke : ∀ i q, ψ (true, i) ((pA (true, i)).symm q) =
      ψ (true, i + 4) ((pB (true, i + 4)).symm q) := fun i q =>
    (hψ1 (0, i) q _ _ (Or.inl rfl)).symm.trans (hψ1 (0, i) q _ _ (Or.inr rfl))
  have side : ∀ i q, ψ (false, i) ((pZ (false, i)).symm q) =
      ψ (true, i) ((pZ (true, i)).symm q) := fun i q =>
    (hψ1 (1, i) q _ _ (Or.inl rfl)).symm.trans (hψ1 (1, i) q _ _ (Or.inr rfl))
  have diag : ∀ i q, ψ (false, i) ((pA (false, i)).symm q) =
      ψ (false, i + 2) ((pB (false, i + 2)).symm q⁻¹) := fun i q =>
    (hψ1 (2, i) q _ _ (Or.inl rfl)).symm.trans (hψ1 (2, i) q _ _ (Or.inr rfl))
  let A : Fin 5 → Q → ZMod 2 := fun i => ψ (false, i)
  have hO : ∀ i, i ≠ 0 → ∀ x, ψ (true, i) x = A i x := by
    intro i hi x
    have h1 : pZ (true, i) = z i := by simp [pZ, hi]
    have h2 : pZ (false, i) = z i := by simp [pZ]
    have := side i (z i x)
    rw [h1, h2, Equiv.symm_apply_apply] at this
    exact this.symm
  have dg : ∀ i j, j = i + 2 → ∀ x, A i (f' j x)⁻¹ = A j x := by
    rintro i _ rfl x
    have h1 : pA (false, i) = Equiv.refl Q := by simp [pA]
    have h2 : pB (false, i + 2) = f' (i + 2) := by simp [pB]
    have := diag i (f' (i + 2) x)⁻¹
    rw [h1, h2, inv_inv, Equiv.symm_apply_apply] at this
    exact this
  have sp : ∀ i j, j = i + 1 → i ≠ 0 → j ≠ 0 → ∀ x, A j (f' i x) = A i x := by
    rintro i _ rfl hi hj x
    have e : i + 1 + 4 = i := by
      have : ∀ i : Fin 5, i + 1 + 4 = i := by decide
      exact this i
    have h1 : pA (true, i + 1) = Equiv.refl Q := by simp [pA, hj]
    have h2 : pB (true, i) = f' i := by simp [pB, hi]
    have := spoke (i + 1) (f' i x)
    rw [e, h1, h2, Equiv.symm_apply_apply, hO _ hi] at this
    rw [← this]
    exact (hO _ hj _).symm
  have F0 : ∀ x, f' 0 x = f x * b := fun x => rfl
  have F1 : ∀ x, f' 1 x = f x := fun x => rfl
  have F2 : ∀ x, f' 2 x = f x := fun x => rfl
  have F3 : ∀ x, f' 3 x = f x := fun x => rfl
  have F4 : ∀ x, f' 4 x = f x * a := fun x => rfl
  have s12 : ∀ x, A 2 (f x) = A 1 x := sp 1 2 (by decide) (by decide) (by decide)
  have s23 : ∀ x, A 3 (f x) = A 2 x := sp 2 3 (by decide) (by decide) (by decide)
  have s34 : ∀ x, A 4 (f x) = A 3 x := sp 3 4 (by decide) (by decide) (by decide)
  have d41 : ∀ x, A 4 (f x)⁻¹ = A 1 x := dg 4 1 (by decide)
  have d13 : ∀ x, A 1 (f x)⁻¹ = A 3 x := dg 1 3 (by decide)
  have d24 : ∀ x, A 2 (f x * a)⁻¹ = A 4 x := dg 2 4 (by decide)
  have d30 : ∀ x, A 3 (f x * b)⁻¹ = A 0 x := dg 3 0 (by decide)
  have d02 : ∀ x, A 0 (f x)⁻¹ = A 2 x := dg 0 2 (by decide)
  have u1 : ∀ u, A 1 u⁻¹ = A 4 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [d13, s34]
  have u2 : ∀ u, A 4 u⁻¹ = A 2 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [d41, s12]
  have h12 : ∀ u, A 2 u = A 1 u := fun u => by rw [← u2, ← u1, inv_inv]
  have hf1 : ∀ x, A 1 (f x) = A 1 x := fun x => by rw [← h12, s12]
  have h3 : ∀ u, A 3 u = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [s23, h12, hf1]
  have h4 : ∀ u, A 4 u = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [s34, h3, hf1]
  have hinv : ∀ u, A 1 u⁻¹ = A 1 u := fun u => by rw [u1, h4]
  have h0 : ∀ u, A 0 u = A 1 u := by
    intro u
    obtain ⟨x, hx⟩ := f.surjective u⁻¹
    rw [← inv_inv u, ← hx, d02, h12, hinv, hf1]
  have ha : ∀ u, A 1 (u * a) = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [← hinv, ← h12, d24, h4, hf1]
  have hb : ∀ u, A 1 (u * b) = A 1 u := by
    intro u
    obtain ⟨x, rfl⟩ := f.surjective u
    rw [← hinv, ← h3, d30, h0, hf1]
  have hconst : ∀ u, A 1 u = A 1 1 := by
    have h : ∀ w ∈ Subgroup.closure ({a, b} : Set Q), ∀ u, A 1 (u * w) = A 1 u := by
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem w hw =>
        rcases hw with rfl | rfl
        · exact ha
        · exact hb
      | one => intro u; rw [mul_one]
      | mul v w _ _ h1 h2 => intro u; rw [← mul_assoc, h2, h1]
      | inv w _ h1 => intro u; rw [← h1 (u * w⁻¹), inv_mul_cancel_right]
    intro u
    have := h u (by rw [hgen]; trivial) 1
    rwa [one_mul] at this
  have hA : ∀ i u, A i u = A 1 1 := by
    intro i u
    have : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases this i with rfl | rfl | rfl | rfl | rfl
    · rw [h0, hconst]
    · exact hconst u
    · rw [h12, hconst]
    · rw [h3, hconst]
    · rw [h4, hconst]
  have hφc : ∀ a q, φ a q = A 1 1 := by
    rintro ⟨k, i⟩ q
    have hsplit : k = 0 ∨ k = 1 ∨ k = 2 := by
      have : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      exact this k
    rcases hsplit with rfl | rfl | rfl
    · by_cases hi : i = 0
      · subst hi
        exact (hψ1 (0, 0) q _ _ (Or.inr rfl)).trans ((hO _ (by decide) _).trans (hA _ _))
      · exact (hψ1 (0, i) q _ _ (Or.inl rfl)).trans ((hO _ hi _).trans (hA _ _))
    · exact (hψ1 (1, i) q _ _ (Or.inl rfl)).trans (hA _ _)
    · exact (hψ1 (2, i) q _ _ (Or.inl rfl)).trans (hA _ _)
  simp only [hφc, ← Finset.mul_sum]
  -- the parity count
  let lam : Q → G := fun q => (σ ((z 0).symm q))⁻¹ * σ (f' 0 ((z 0).symm q))
  have hlam : ∀ q, π (lam q) = q := by
    intro q
    simp only [lam]
    rw [map_mul, map_inv, hσ, hσ, ← hzv, Equiv.apply_symm_apply]
  have bself : ∀ x : G, bit x x = 0 := fun x => by simp [bit]
  have b0 : ∀ i q, bit (g (r₁ (0, i) q) (hd (0, i)) * (g (r₁ (0, i) q) (tl (0, i)))⁻¹)
      (g (r₂ (0, i) q) (hd (0, i)) * (g (r₂ (0, i) q) (tl (0, i)))⁻¹) = 0 := by
    intro i q
    change bit (g (mk (true, i) _) _ * (g (mk (true, i) _) _)⁻¹)
      (g (mk (true, i + 4) _) _ * (g (mk (true, i + 4) _) _)⁻¹) = 0
    rw [q0, q0', Equiv.apply_symm_apply, Equiv.apply_symm_apply, bself]
  have b1 : ∀ i, i ≠ 0 → ∀ q, bit (g (r₁ (1, i) q) (hd (1, i)) * (g (r₁ (1, i) q) (tl (1, i)))⁻¹)
      (g (r₂ (1, i) q) (hd (1, i)) * (g (r₂ (1, i) q) (tl (1, i)))⁻¹) = 0 := by
    intro i hi q
    change bit (g (mk (false, i) _) _ * (g (mk (false, i) _) _)⁻¹)
      (g (mk (true, i) _) _ * (g (mk (true, i) _) _)⁻¹) = 0
    rw [q1, q1]
    have h1 : pZ (true, i) = pZ (false, i) := by simp [pZ, hi]
    have h2 : pA (true, i) = pA (false, i) := by simp [pA, hi]
    have h3 : pB (true, i) = pB (false, i) := by simp [pB, hi]
    rw [h1, h2, h3, bself]
  have b10 : ∀ q, bit (g (r₁ (1, 0) q) (hd (1, 0)) * (g (r₁ (1, 0) q) (tl (1, 0)))⁻¹)
      (g (r₂ (1, 0) q) (hd (1, 0)) * (g (r₂ (1, 0) q) (tl (1, 0)))⁻¹) =
        bit (lam q) (lam q⁻¹)⁻¹ := by
    intro q
    change bit (g (mk (false, 0) _) _ * (g (mk (false, 0) _) _)⁻¹)
      (g (mk (true, 0) _) _ * (g (mk (true, 0) _) _)⁻¹) = _
    rw [q1, q1]
    simp only [lam]
    rw [mul_inv_rev, inv_inv]
    rfl
  have b2 : ∀ i q, bit (g (r₁ (2, i) q) (hd (2, i)) * (g (r₁ (2, i) q) (tl (2, i)))⁻¹)
      (g (r₂ (2, i) q) (hd (2, i)) * (g (r₂ (2, i) q) (tl (2, i)))⁻¹) =
        bit (σ q) (σ q⁻¹)⁻¹ := by
    intro i q
    change bit (g (mk (false, i) _) _ * (g (mk (false, i) _) _)⁻¹)
      (g (mk (false, i + 2) _) _ * (g (mk (false, i + 2) _) _)⁻¹) = _
    rw [q2, q2', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcard : (∑ _q : Q, (1 : ZMod 2)) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    exact (ZMod.natCast_eq_zero_iff_even).2 heven
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_five, Finset.sum_add_distrib, hcard, zero_add, b0, b10, b2,
    b1 1 (by decide), b1 2 (by decide), b1 3 (by decide), b1 4 (by decide), Finset.sum_const_zero,
    add_zero]
  rw [hπ.sum_bit_section hlam hσ]
  have six : ∀ y : ZMod 2, y + (y + y + y + y + y) = 0 := by decide
  rw [six, mul_zero]

end HPT

end
