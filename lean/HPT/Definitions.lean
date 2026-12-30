-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-!
# Designs of labelled triples and fillings: definitions

Definitions for *The generalized Hall-Paige conjecture for groups without sporadic composition
factors*. Lemma numbers are those of `paper/main.pdf`. Groups are written multiplicatively. The
quotient of the labels `g i` and `g j` is `g i * (g j)⁻¹`.
-/

@[expose] public section

universe u

namespace HPT

/-- `G` has a complete mapping: a permutation `f` such that `x ↦ x⁻¹ * f x` is a permutation. -/
def HasCompleteMapping (G : Type u) [Group G] : Prop :=
  ∃ f : G → G, Function.Bijective f ∧ Function.Bijective fun x => x⁻¹ * f x

/-- A collection of labelled blocks: block `r` has the points `S r`, and `g r i` is the label of its
point `i`. Every ordered pair of distinct points receives every group element exactly `t` times.
Blocks may repeat, since `r` ranges over an index type. -/
def IsDesign {P ι G : Type*} [Group G] (S : ι → Finset P) (g : ι → P → G) (t : ℕ) : Prop :=
  ∀ i j : P, i ≠ j → ∀ x : G,
    Nat.card {r : ι // i ∈ S r ∧ j ∈ S r ∧ g r i * (g r j)⁻¹ = x} = t

/-- There is a design over `G` of multiplicity `t` on the points `P` whose blocks have sizes
in `K`. -/
def HasDesign (P : Type) (G : Type u) [Group G] (K : Set ℕ) (t : ℕ) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (S : ι → Finset P) (g : ι → P → G),
    (∀ r, (S r).card ∈ K) ∧ IsDesign S g t

/-- `F_v(G)`: a design of labelled triples of multiplicity one on `v` points (Section 2.1). -/
def F (v : ℕ) (G : Type u) [Group G] : Prop := HasDesign (Fin v) G {3} 1

variable {G : Type u} [Group G]

/-- The double coset `H x K`. -/
def cell (H K : Subgroup G) (x : G) : Set G := {g | ∃ h ∈ H, ∃ k ∈ K, g = h * x * k}

/-- The sets `X`, `Y`, `Z` on the three sides of a triangle can be filled: there is a list of
triples with product one that exhausts each set once in its position (Section 3). -/
def Fillable (X Y Z : Set G) : Prop :=
  ∃ (ι : Type u) (a b c : ι → G), Set.BijOn a Set.univ X ∧ Set.BijOn b Set.univ Y ∧
    Set.BijOn c Set.univ Z ∧ ∀ r, a r * b r * c r = 1

/-- The three sets have a seed: representatives with product one (Section 3). -/
def HasSeed (X Y Z : Set G) : Prop := ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, a * b * c = 1

end HPT

end
