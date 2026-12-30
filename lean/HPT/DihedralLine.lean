-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPT.BinaryLine
public import HPT.Sector

/-! # The groups `SL₂(q)` for every even `q > 2` (Section 4.3)

For `q` an odd power of two the solvable subgroup is the normalizer of a torus of order `q + 1`. The
theorems quoted from the literature enter as explicit hypotheses. -/

@[expose] public section

universe u

namespace HPT.Line

variable {k : Type u} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k

variable (k) in
/-- The matrices with rows `(a, b)` and `(b, a + b)`: multiplications by elements of norm one in the
quadratic extension by a root of `X ^ 2 + X + 1`. -/
def T : Subgroup SL₂ where
  carrier := {g | g.1 1 0 = g.1 0 1 ∧ g.1 1 1 = g.1 0 0 + g.1 0 1}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [mul10, mul01, g1, g2, h1, h2]
      ring
    · rw [mul11, mul00, mul01, g1, g2, h1, h2]
      ring
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    refine ⟨?_, ?_⟩
    · rw [inv10, inv01, g1]
    · rw [inv11, inv00, inv01, g2]
      ring

theorem T_comm : ∀ g ∈ T k, ∀ h ∈ T k, g * h = h * g := by
  rintro g ⟨g1, g2⟩ h ⟨h1, h2⟩
  refine ext4 ?_ ?_ ?_ ?_
  · rw [mul00, mul00, g1, h1]
    ring
  · rw [mul01, mul01, g2, h2]
    ring
  · rw [mul10, mul10, g1, g2, h1, h2]
    ring
  · rw [mul11, mul11, g1, g2, h1, h2]
    ring

section

variable [CharP k 2]

theorem two : (2 : k) = 0 := CharTwo.two_eq_zero

variable (k) in
/-- The involution exchanging the two basis vectors. -/
def J : SL₂ := mk 0 1 1 0 (by linear_combination (-1 : k) * two (k := k))

theorem mulJ (g : SL₂) : (g * J k).1 0 0 = g.1 0 1 ∧ (g * J k).1 0 1 = g.1 0 0 ∧
    (g * J k).1 1 0 = g.1 1 1 ∧ (g * J k).1 1 1 = g.1 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul00]
    change g.1 0 0 * 0 + g.1 0 1 * 1 = _
    ring
  · rw [mul01]
    change g.1 0 0 * 1 + g.1 0 1 * 0 = _
    ring
  · rw [mul10]
    change g.1 1 0 * 0 + g.1 1 1 * 1 = _
    ring
  · rw [mul11]
    change g.1 1 0 * 1 + g.1 1 1 * 0 = _
    ring

theorem Jmul (g : SL₂) : (J k * g).1 0 0 = g.1 1 0 ∧ (J k * g).1 0 1 = g.1 1 1 ∧
    (J k * g).1 1 0 = g.1 0 0 ∧ (J k * g).1 1 1 = g.1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul00]
    change 0 * g.1 0 0 + 1 * g.1 1 0 = _
    ring
  · rw [mul01]
    change 0 * g.1 0 1 + 1 * g.1 1 1 = _
    ring
  · rw [mul10]
    change 1 * g.1 0 0 + 0 * g.1 1 0 = _
    ring
  · rw [mul11]
    change 1 * g.1 0 1 + 0 * g.1 1 1 = _
    ring

theorem JJ : J k * J k = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := mulJ (J k)
  exact ext4 h1 h2 h3 h4

theorem J_notMem : J k ∉ T k := by
  rintro ⟨-, h⟩
  have h : (0 : k) = 0 + 1 := h
  rw [zero_add] at h
  exact zero_ne_one h

theorem J_inv : ∀ t ∈ T k, J k * t * J k = t⁻¹ := by
  rintro t ⟨t1, t2⟩
  obtain ⟨h1, h2, h3, h4⟩ := mulJ (J k * t)
  obtain ⟨e1, e2, e3, e4⟩ := Jmul t
  refine ext4 ?_ ?_ ?_ ?_
  · rw [h1, e2, inv00]
  · rw [h2, e1, inv01, t1, CharTwo.neg_eq]
  · rw [h3, e4, inv10, t1, CharTwo.neg_eq]
  · rw [h4, e3, inv11]

/-- The norm of the antilinear part of a matrix. -/
def n (g : SL₂) : k := (g.1 0 0 + g.1 0 1 + g.1 1 1) ^ 2 +
  (g.1 0 0 + g.1 0 1 + g.1 1 1) * (g.1 0 1 + g.1 1 0) + (g.1 0 1 + g.1 1 0) ^ 2

theorem n_left {t : SL₂} (ht : t ∈ T k) (g : SL₂) : n (t * g) = n g := by
  obtain ⟨t1, t2⟩ := ht
  have hd := det_eq t
  rw [t1, t2] at hd
  unfold n
  rw [mul00, mul01, mul10, mul11, t1, t2]
  generalize t.1 0 0 = a at *
  generalize t.1 0 1 = b at *
  generalize g.1 0 0 = p at *
  generalize g.1 0 1 = q at *
  generalize g.1 1 0 = r at *
  generalize g.1 1 1 = s at *
  linear_combination ((p + q + s) ^ 2 + (p + q + s) * (q + r) + (q + r) ^ 2) * hd +
    (a*b*p*q + 2*a*b*p*r + 2*a*b*p*s + 2*a*b*q*r + 4*a*b*q*s + a*b*r^2 + 3*a*b*r*s + 2*a*b*s^2 + b^2*p^2 + 2*b^2*p*q + 2*b^2*p*r + 3*b^2*p*s + 2*b^2*q^2 + 3*b^2*q*r + 4*b^2*q*s + 2*b^2*r^2 + 5*b^2*r*s + 4*b^2*s^2) * two (k := k)

theorem n_right {t : SL₂} (ht : t ∈ T k) (g : SL₂) : n (g * t) = n g := by
  obtain ⟨t1, t2⟩ := ht
  have hd := det_eq t
  rw [t1, t2] at hd
  unfold n
  rw [mul00, mul01, mul10, mul11, t1, t2]
  generalize t.1 0 0 = a at *
  generalize t.1 0 1 = b at *
  generalize g.1 0 0 = p at *
  generalize g.1 0 1 = q at *
  generalize g.1 1 0 = r at *
  generalize g.1 1 1 = s at *
  linear_combination ((p + q + s) ^ 2 + (p + q + s) * (q + r) + (q + r) ^ 2) * hd +
    (a*b*p^2 + 4*a*b*p*q + 2*a*b*p*r + 2*a*b*p*s + 3*a*b*q^2 + 2*a*b*q*r + 4*a*b*q*s + 2*a*b*r*s + a*b*s^2 + 2*b^2*p^2 + 6*b^2*p*q + 2*b^2*p*r + 4*b^2*p*s + 5*b^2*q^2 + 4*b^2*q*r + 6*b^2*q*s + b^2*r^2 + 2*b^2*r*s + 2*b^2*s^2) * two (k := k)

theorem n_mulJ (g : SL₂) : n (g * J k) = 1 + n g := by
  have hd := det_eq g
  obtain ⟨h1, h2, h3, h4⟩ := mulJ g
  unfold n
  rw [h1, h2, h3, h4]
  generalize g.1 0 0 = p at *
  generalize g.1 0 1 = q at *
  generalize g.1 1 0 = r at *
  generalize g.1 1 1 = s at *
  linear_combination (1 : k) * hd + (p^2 + p*r - q^2 - q*s) * two (k := k)

theorem n_Jmul (g : SL₂) : n (J k * g) = 1 + n g := by
  have hd := det_eq g
  obtain ⟨h1, h2, h3, h4⟩ := Jmul g
  unfold n
  rw [h1, h2, h3, h4]
  generalize g.1 0 0 = p at *
  generalize g.1 0 1 = q at *
  generalize g.1 1 0 = r at *
  generalize g.1 1 1 = s at *
  linear_combination (1 : k) * hd + (-p*q - q^2 + r*s + s^2) * two (k := k)

/-- The involutions `h`. -/
def hB (B : k) : SL₂ := mk (1 + B) B B (1 + B) (by linear_combination B * two (k := k))

theorem n_hB (B : k) : n (hB B) = B * B := by
  change (1 + B + B + (1 + B)) ^ 2 + (1 + B + B + (1 + B)) * (B + B) + (B + B) ^ 2 = B * B
  linear_combination (9*B^2 + 8*B + 2) * two (k := k)

theorem hB_sq (B : k) : hB B * hB B = 1 := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [mul00]
    change (1 + B) * (1 + B) + B * B = 1
    linear_combination (B + B ^ 2) * two (k := k)
  · rw [mul01]
    change (1 + B) * B + B * (1 + B) = 0
    linear_combination (B + B ^ 2) * two (k := k)
  · rw [mul10]
    change B * (1 + B) + (1 + B) * B = 0
    linear_combination (B + B ^ 2) * two (k := k)
  · rw [mul11]
    change B * B + (1 + B) * (1 + B) = 1
    linear_combination (B + B ^ 2) * two (k := k)

theorem hB_J (B : k) : hB B * J k = J k * hB B := by
  obtain ⟨h1, h2, h3, h4⟩ := mulJ (hB B)
  obtain ⟨e1, e2, e3, e4⟩ := Jmul (hB B)
  exact ext4 (h1.trans e1.symm) (h2.trans e2.symm) (h3.trans e3.symm) (h4.trans e4.symm)

theorem eq_one_of_sq {a : k} (h : a * a = 1) : a = 1 := by
  have h1 : (a - 1) * (a - 1) = 0 := by linear_combination h - (a - 1) * two (k := k)
  exact sub_eq_zero.1 (mul_self_eq_zero.1 h1)

theorem T_eq_one {t : SL₂} (ht : t ∈ T k) (hb : t.1 0 1 = 0) : t = 1 := by
  have hd := det_eq t
  obtain ⟨t1, t2⟩ := ht
  rw [t1, t2, hb] at hd
  have ha : t.1 0 0 = 1 := eq_one_of_sq (by linear_combination hd)
  refine ext4 ha hb (t1.trans hb) ?_
  rw [t2, ha, hb, add_zero]
  rfl

theorem hB_free {B : k} (h0 : B ≠ 0) (h1 : B ≠ 1) : FreeCell (T k) (T k) (hB B) := by
  rintro t ht ⟨-, h⟩
  rw [inv_eq_of_mul_eq_one_right (hB_sq B)] at h
  refine T_eq_one ht ?_
  obtain ⟨t1, t2⟩ := ht
  simp only [mul00, mul01, mul10, mul11, t1, t2] at h
  change (B * t.1 0 0 + (1 + B) * t.1 0 1) * B + (B * t.1 0 1 + (1 + B) * (t.1 0 0 + t.1 0 1)) *
    (1 + B) = ((1 + B) * t.1 0 0 + B * t.1 0 1) * (1 + B) + ((1 + B) * t.1 0 1 + B *
      (t.1 0 0 + t.1 0 1)) * B + (((1 + B) * t.1 0 0 + B * t.1 0 1) * B + ((1 + B) * t.1 0 1 +
        B * (t.1 0 0 + t.1 0 1)) * (1 + B)) at h
  generalize t.1 0 0 = a at *
  generalize t.1 0 1 = b at *
  have h2 : B * (1 + B) * b = 0 := by
    linear_combination h - (-B^2*a - 2*B^2*b - B*a - B*b) * two (k := k)
  refine (mul_eq_zero.1 h2).resolve_left (mul_ne_zero h0 fun h3 => h1 ?_)
  linear_combination h3 - two (k := k)

theorem hB_ne (B : k) : ∀ t ∈ T k, ∀ t' ∈ T k, t * hB B * t' ≠ hB B * J k := by
  intro t ht t' ht' h
  have h1 := congrArg n h
  rw [n_right ht', n_left ht, n_mulJ] at h1
  exact one_ne_zero (left_eq_add.1 (h1.trans (add_comm _ _)))

/-- A matrix of determinant and trace one has order three. -/
theorem cube_of_trace {z : SL₂} (h : z.1 1 1 = 1 - z.1 0 0) : z * z * z = 1 := by
  have hd := det_eq z
  rw [h] at hd
  refine ext4 ?_ ?_ ?_ ?_
  · rw [mul00, mul00, mul01, h]
    change _ = (1 : k)
    generalize z.1 0 0 = p at *
    generalize z.1 0 1 = q at *
    generalize z.1 1 0 = r at *
    linear_combination (-p - 1) * hd + (-1) * two (k := k)
  · rw [mul01, mul00, mul01, h]
    change _ = (0 : k)
    generalize z.1 0 0 = p at *
    generalize z.1 0 1 = q at *
    generalize z.1 1 0 = r at *
    linear_combination (-q) * hd + (0) * two (k := k)
  · rw [mul10, mul10, mul11, h]
    change _ = (0 : k)
    generalize z.1 0 0 = p at *
    generalize z.1 0 1 = q at *
    generalize z.1 1 0 = r at *
    linear_combination (-r) * hd + (0) * two (k := k)
  · rw [mul11, mul10, mul11, h]
    change _ = (1 : k)
    generalize z.1 0 0 = p at *
    generalize z.1 0 1 = q at *
    generalize z.1 1 0 = r at *
    linear_combination (p - 2) * hd + (-1) * two (k := k)

theorem exists_sqrt_T [Finite k] {t : SL₂} (ht : t ∈ T k) : ∃ l ∈ T k, l * l = t := by
  have hone : ∀ x ∈ T k, x * x = 1 → x = 1 := by
    intro x hx h
    have h1 : (x * x).1 0 1 = 0 := by rw [h]; rfl
    obtain ⟨x1, x2⟩ := hx
    rw [mul01, x2] at h1
    refine T_eq_one ⟨x1, x2⟩ (mul_self_eq_zero.1 ?_)
    linear_combination h1 - x.1 0 0 * x.1 0 1 * two (k := k)
  have hinj : Function.Injective fun x : T k => x * x := by
    intro x y h
    have h : x * x = y * y := h
    have hc : x * y⁻¹ = y⁻¹ * x := Subtype.ext (T_comm _ x.2 _ (y⁻¹).2)
    have h1 : x * y⁻¹ * (x * y⁻¹) = 1 := by
      calc x * y⁻¹ * (x * y⁻¹) = x * (y⁻¹ * x) * y⁻¹ := by group
        _ = x * (x * y⁻¹) * y⁻¹ := by rw [hc]
        _ = x * x * (y * y)⁻¹ := by group
        _ = 1 := by rw [h, mul_inv_cancel]
    have h2 := hone _ (x * y⁻¹).2 (congrArg Subtype.val h1)
    exact mul_inv_eq_one.1 (Subtype.ext h2)
  obtain ⟨l, hl⟩ := Finite.injective_iff_surjective.1 hinj ⟨t, ht⟩
  exact ⟨l, l.2, congrArg Subtype.val hl⟩

/-- The element of order three in the double coset. -/
theorem exists_c [Finite k] {B x : k} (h1 : B ≠ 1) (hx : x * x + x = B * B) :
    ∃ c ∈ T k, c * hB B * c * (c * hB B * c) * (c * hB B * c) = 1 := by
  have hB1 : (1 : k) + B ≠ 0 := fun h => h1 (by linear_combination h - two (k := k))
  let b : k := (1 + B)⁻¹
  have hb : b * (1 + B) = 1 := inv_mul_cancel₀ hB1
  let t : SL₂ := mk (b * x) b b (b * x + b) (by
    linear_combination b ^ 2 * hx + (b * (1 + B) + 1) * hb - (b ^ 2 + b ^ 2 * B) * two (k := k))
  obtain ⟨c, hc, hct⟩ := exists_sqrt_T (t := t) ⟨rfl, rfl⟩
  refine ⟨c, hc, ?_⟩
  have h3 : t * hB B * (t * hB B) * (t * hB B) = 1 := by
    refine cube_of_trace ?_
    rw [mul11, mul00]
    change b * B + (b * x + b) * (1 + B) = 1 - (b * x * (1 + B) + b * B)
    linear_combination hb + (b * B + b * x * (1 + B)) * two (k := k)
  calc _ = c⁻¹ * (c * c * hB B * (c * c * hB B) * (c * c * hB B)) * c := by group
    _ = 1 := by rw [hct, h3]; group

/-- `T h T` consists of the matrices with the same norm as `h`. -/
theorem exists_rep [Finite k] {g : SL₂} {B : k} (h0 : B ≠ 0) (h1 : B ≠ 1) (hg : n g = B * B) :
    ∃ l ∈ T k, ∃ r ∈ T k, g = l * hB B * r := by
  have hB1 : (1 : k) + B ≠ 0 := fun h => h1 (by linear_combination h - two (k := k))
  have hd := det_eq g
  unfold n at hg
  let a := g.1 0 0 + g.1 0 1 + g.1 1 0
  let b := g.1 0 0 + g.1 1 1
  let a' := g.1 0 0 + g.1 0 1 + g.1 1 1
  let b' := g.1 0 1 + g.1 1 0
  have e1 : a * (a + b) - b * b = (1 + B) * (1 + B) := by
    simp only [a, b]
    generalize g.1 0 0 = p at *
    generalize g.1 0 1 = q at *
    generalize g.1 1 0 = r at *
    generalize g.1 1 1 = s at *
    linear_combination hg + (1 : k) * hd + (-B + p*r - 2*p*s - q^2 - q*s - s^2) * two (k := k)
  have e2 : a' * (a' + b') - b' * b' = B * B := by
    simp only [a', b']
    generalize g.1 0 0 = p at *
    generalize g.1 0 1 = q at *
    generalize g.1 1 0 = r at *
    generalize g.1 1 1 = s at *
    linear_combination hg + (-q^2 - 2*q*r - r^2) * two (k := k)
  let u' : SL₂ := mk (a / (1 + B)) (b / (1 + B)) (b / (1 + B)) ((a + b) / (1 + B)) (by
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, e1, div_self (mul_ne_zero hB1 hB1)])
  let v : SL₂ := mk (a' / B) (b' / B) (b' / B) ((a' + b') / B) (by
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, e2, div_self (mul_ne_zero h0 h0)])
  have hu : u' ∈ T k := ⟨rfl, add_div a b (1 + B)⟩
  have hv : v ∈ T k := ⟨rfl, add_div a' b' B⟩
  obtain ⟨l, hl, hll⟩ := exists_sqrt_T ((T k).mul_mem hu hv)
  refine ⟨l, hl, l⁻¹ * u', (T k).mul_mem ((T k).inv_mem hl) hu, ?_⟩
  have hJ : ∀ t ∈ T k, J k * t = t⁻¹ * J k := by
    intro t ht
    rw [← J_inv t ht, mul_assoc _ (J k), JJ, mul_one]
  have k1 : l * (l⁻¹ * u') = u' := mul_inv_cancel_left _ _
  have k2 : l * J k * (l⁻¹ * u') = v * J k := by
    calc l * J k * (l⁻¹ * u') = l * (J k * l⁻¹) * u' := by group
      _ = l * l * (J k * u') := by rw [hJ _ ((T k).inv_mem hl), inv_inv]; group
      _ = v * u' * (u'⁻¹ * J k) := by rw [hll, hJ _ hu, T_comm _ hu _ hv]
      _ = v * J k := by group
  have hh : (hB B).1 = (1 + B) • (1 : Matrix (Fin 2) (Fin 2) k) + B • (J k).1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hB, J, mk]
  have hm : (l * hB B * (l⁻¹ * u')).1 = (1 + B) • u'.1 + B • (v * J k).1 := by
    rw [← k2, show (1 + B) • u'.1 = (1 + B) • (l * (l⁻¹ * u')).1 by rw [k1]]
    simp only [Matrix.SpecialLinearGroup.coe_mul, hh, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_one]
  obtain ⟨j1, j2, j3, j4⟩ := mulJ v
  have c1 : ∀ x : k, (1 + B) * (x / (1 + B)) = x := fun x => mul_div_cancel₀ x hB1
  have c2 : ∀ x : k, B * (x / B) = x := fun x => mul_div_cancel₀ x h0
  have hent : ∀ i j, (l * hB B * (l⁻¹ * u')).1 i j = (1 + B) * u'.1 i j + B * (v * J k).1 i j := by
    intro i j
    rw [hm]
    rfl
  refine ext4 ?_ ?_ ?_ ?_
  · rw [hent, j1]
    change _ = (1 + B) * (a / (1 + B)) + B * (b' / B)
    rw [c1, c2]
    linear_combination (-(g.1 0 1 + g.1 1 0)) * two (k := k)
  · rw [hent, j2]
    change _ = (1 + B) * (b / (1 + B)) + B * (a' / B)
    rw [c1, c2]
    linear_combination (-(g.1 0 0 + g.1 1 1)) * two (k := k)
  · rw [hent, j3]
    change _ = (1 + B) * (b / (1 + B)) + B * ((a' + b') / B)
    rw [c1, c2]
    linear_combination (-(g.1 0 0 + g.1 1 1 + g.1 0 1)) * two (k := k)
  · rw [hent, j4]
    change _ = (1 + B) * ((a + b) / (1 + B)) + B * (b' / B)
    rw [c1, c2]
    linear_combination (-(g.1 0 0 + g.1 0 1 + g.1 1 0)) * two (k := k)

/-- If three divides `q + 1`, the polynomial `X ^ 2 + X + 1` has no root. -/
theorem no_root [Finite k] (h3 : 3 ∣ Nat.card k + 1) (x : k) : x * x + x + 1 ≠ 0 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx : x ≠ 0 := by
    rintro rfl
    exact one_ne_zero (α := k) (by linear_combination h)
  have h1 : (Units.mk0 x hx) ^ 3 = 1 := Units.ext (by
    change x ^ 3 = 1
    linear_combination (x - 1) * h)
  have h2 : Units.mk0 x hx ≠ 1 := by
    intro e
    have e : x = 1 := congrArg Units.val e
    rw [e] at h
    exact one_ne_zero (α := k) (by linear_combination h - two (k := k))
  have h4 := orderOf_dvd_natCard (Units.mk0 x hx)
  rw [orderOf_eq_prime h1 h2, Nat.card_units] at h4
  have h5 : 0 < Nat.card k := Nat.card_pos
  omega

theorem mem_T_of_n [Finite k] (h3 : 3 ∣ Nat.card k + 1) {g : SL₂} (h : n g = 0) : g ∈ T k := by
  unfold n at h
  have h1 : g.1 0 1 + g.1 1 0 = 0 := by
    by_contra h0
    refine no_root h3 ((g.1 0 0 + g.1 0 1 + g.1 1 1) / (g.1 0 1 + g.1 1 0)) ?_
    field_simp
    linear_combination h
  rw [h1] at h
  have h2 : g.1 0 0 + g.1 0 1 + g.1 1 1 = 0 := mul_self_eq_zero.1 (by linear_combination h)
  refine ⟨?_, ?_⟩
  · linear_combination h1 - g.1 0 1 * two (k := k)
  · linear_combination h2 - (g.1 0 0 + g.1 0 1) * two (k := k)

/-- Half of the field consists of the values of `x ^ 2 + x`, and one is not among them. -/
theorem value_or [Finite k] (e : k) (h3 : 3 ∣ Nat.card k + 1) :
    (∃ x, x * x + x = e) ∨ ∃ x, x * x + x = 1 + e := by
  let φ : k →+ k :=
    { toFun := fun x => x * x + x
      map_zero' := by ring
      map_add' := fun x y => by linear_combination x * y * two (k := k) }
  have hker : Nat.card φ.ker = 2 := by
    have hs : (φ.ker : Set k) = {0, 1} := by
      ext x
      constructor
      · intro hx
        have hx : x * x + x = 0 := hx
        rcases mul_eq_zero.1 (show x * (x + 1) = 0 by linear_combination hx) with h | h
        · exact Or.inl h
        · exact Or.inr (show x = 1 by linear_combination h - two (k := k))
      · rintro (rfl | rfl)
        · exact φ.ker.zero_mem
        · change (1 : k) * 1 + 1 = 0
          linear_combination two (k := k)
    have h1 : Nat.card φ.ker = (φ.ker : Set k).ncard := Nat.card_coe_set_eq _
    rw [h1, hs, Set.ncard_pair zero_ne_one]
  have hi : φ.range.index = 2 := by
    have h1 := φ.ker.card_mul_index
    rw [hker, AddSubgroup.index_ker, ← φ.range.card_mul_index, mul_comm] at h1
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1).symm
  have h1 : (1 : k) ∉ φ.range := by
    rintro ⟨x, hx⟩
    have hx : x * x + x = 1 := hx
    exact no_root h3 x (by linear_combination hx + two (k := k))
  by_cases he : e ∈ φ.range
  · exact Or.inl he
  · exact Or.inr ((AddSubgroup.add_mem_iff_of_index_two hi).2 (iff_of_false h1 he))

/-- The complement of `H = T ∪ T J` is filled on `v` points if `F_v` holds for groups of order six. -/
theorem torus_fills [Finite k] (h3 : 3 ∣ Nat.card k + 1) {H : Subgroup SL₂}
    (hP : DihedralPair (T k) H (J k)) (hT3 : 3 ∣ Nat.card (T k)) {v : ℕ}
    (h6 : ∀ (R : Type u) [Group R] [Finite R], Nat.card R = 6 → F v R) :
    Fills (Fin v) ((H : Set SL₂)ᶜ) := by
  let I : Type u := {B : k // B ≠ 0 ∧ B ≠ 1 ∧ ∃ x, x * x + x = B * B}
  let X : I → Set SL₂ := fun B => {q | ∃ Y Y' : H, q = Y * hB B.1 * (Y' : SL₂)⁻¹}
  have hnH : ∀ Y ∈ H, ∀ g, n (Y * g) = n g ∨ n (Y * g) = 1 + n g := by
    intro Y hY g
    rcases (hP.mem Y).1 hY with h | h
    · exact Or.inl (n_left h g)
    · right
      have : Y * g = Y * J k * (J k * g) := by
        rw [mul_assoc, ← mul_assoc (J k), JJ, one_mul]
      rw [this, n_left h, n_Jmul]
  have hnH' : ∀ Y ∈ H, ∀ g, n (g * Y) = n g ∨ n (g * Y) = 1 + n g := by
    intro Y hY g
    rcases (hP.mem Y).1 hY with h | h
    · exact Or.inl (n_right h g)
    · right
      have : g * Y = g * (Y * J k) * J k := by
        rw [mul_assoc, mul_assoc Y, JJ, mul_one]
      rw [this, n_mulJ, n_right h]
  have h11 : ∀ x : k, 1 + (1 + x) = x := fun x => by linear_combination two (k := k)
  have hn1 : n (1 : SL₂) = 0 := by
    change ((1 : k) + 0 + 1) ^ 2 + (1 + 0 + 1) * (0 + 0) + (0 + 0) ^ 2 = 0
    linear_combination (2 : k) * two (k := k)
  have hnX : ∀ B q, q ∈ X B → n q = B.1 * B.1 ∨ n q = 1 + B.1 * B.1 := by
    rintro B _ ⟨Y, Y', rfl⟩
    have h1 := hnH Y Y.2 (hB B.1)
    have h2 := hnH' (Y' : SL₂)⁻¹ (H.inv_mem Y'.2) ((Y : SL₂) * hB B.1)
    rw [n_hB] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2
    · exact Or.inl h2
    · exact Or.inr h2
    · exact Or.inr h2
    · exact Or.inl (h2.trans (h11 _))
  have hsq : ∀ x y : k, x * x = y * y → x = y := by
    intro x y h
    have h1 : (x - y) * (x - y) = 0 := by linear_combination h + (y * y - x * y) * two (k := k)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 h1)
  have hno : ∀ B B' : I, B.1 * B.1 ≠ 1 + B'.1 * B'.1 := by
    intro B B' h
    obtain ⟨x, hx⟩ := B.2.2.2
    obtain ⟨y, hy⟩ := B'.2.2.2
    refine no_root h3 (x + y) ?_
    linear_combination hx - hy + h + (x * y + y * y + y + 1) * two (k := k)
  have hdisj : ∀ q B B', q ∈ X B → q ∈ X B' → B = B' := by
    intro q B B' h h'
    refine Subtype.ext (hsq _ _ ?_)
    rcases hnX B q h with e | e <;> rcases hnX B' q h' with e' | e' <;> rw [e] at e'
    · exact e'
    · exact absurd e' (hno B B')
    · exact absurd e'.symm (hno B' B)
    · exact add_left_cancel e'
  have hU : {q : SL₂ | ∃ B, q ∈ X B} = (H : Set SL₂)ᶜ := by
    ext q
    constructor
    · rintro ⟨B, hq⟩ hqH
      have h1 := hnH q hqH 1
      rw [mul_one, hn1, add_zero] at h1
      have h0 := B.2.1
      have h2 := B.2.2.1
      rcases hnX B q hq with e | e <;> rw [e] at h1 <;> rcases h1 with h1 | h1
      · exact h0 (mul_self_eq_zero.1 h1)
      · exact h2 (eq_one_of_sq h1)
      · exact h2 (eq_one_of_sq (by linear_combination h1 - two (k := k)))
      · exact h0 (mul_self_eq_zero.1 (by linear_combination h1))
    · intro hq
      have hq : q ∉ H := hq
      have hq0 : n q ≠ 0 := fun h => hq ((hP.mem q).2 (Or.inl (mem_T_of_n h3 h)))
      have hq1 : n q ≠ 1 := fun h => hq ((hP.mem q).2 (Or.inr (mem_T_of_n h3 (by
        rw [n_mulJ, h]
        linear_combination two (k := k)))))
      obtain ⟨D, hD⟩ := Finite.injective_iff_surjective.1 (fun x y h => hsq x y h :
        Function.Injective fun x : k => x * x) (n q)
      have hD : D * D = n q := hD
      rcases value_or (D * D) h3 with ⟨x, hx⟩ | ⟨x, hx⟩
      · have h0 : D ≠ 0 := fun h => hq0 (by rw [← hD, h, mul_zero])
        have h1 : D ≠ 1 := fun h => hq1 (by rw [← hD, h, mul_one])
        obtain ⟨l, hl, r, hr, e⟩ := exists_rep h0 h1 hD.symm
        refine ⟨⟨D, h0, h1, x, hx⟩, ⟨l, hP.le hl⟩, ⟨r⁻¹, H.inv_mem (hP.le hr)⟩, ?_⟩
        change q = l * hB D * (r⁻¹)⁻¹
        rw [inv_inv, e]
      · have hsq1 : (1 + D) * (1 + D) = 1 + D * D := by linear_combination D * two (k := k)
        have h0 : 1 + D ≠ 0 := fun h => hq1 (by
          rw [← hD]
          linear_combination (D - 1) * h + two (k := k) * 1 - two (k := k))
        have h1 : 1 + D ≠ 1 := fun h => hq0 (by rw [← hD, left_eq_add.1 h.symm, mul_zero])
        obtain ⟨l, hl, r, hr, e⟩ := exists_rep (g := q * J k) h0 h1 (by rw [n_mulJ, hsq1, hD])
        refine ⟨⟨1 + D, h0, h1, x, by rw [hsq1, hx]⟩, ⟨l, hP.le hl⟩,
          ⟨(r * J k)⁻¹, H.inv_mem (H.mul_mem (hP.le hr) hP.j_mem)⟩, ?_⟩
        change q = l * hB (1 + D) * ((r * J k)⁻¹)⁻¹
        rw [inv_inv, ← mul_assoc, ← e, mul_assoc, JJ, mul_one]
  rw [← hU]
  refine fills_iUnion hdisj fun B => ?_
  obtain ⟨x, hx⟩ := B.2.2.2
  obtain ⟨c, hc, hc3⟩ := exists_c B.2.2.1 hx
  exact hP.sector_fills hT3 (hB_sq B.1) (hB_J B.1) (hB_free B.2.1 B.2.2.1) (hB_ne B.1) hc hc3 h6

/-- **The groups `SL₂(q)`, `q > 2` even.** Let `k` be a finite field of characteristic two with more than
two elements. Then `SL₂(k)` satisfies the conjecture: for `v ≥ 4` and `t ≥ 1` a design exists exactly
when the three conditions hold. These groups are simple, which is not proved here.

Quoted results, as hypotheses: `hHP` is the Hall--Paige theorem, `h23` the known case of groups of
order `2 ^ a * 3 ^ b`, `h3'` the known case of solvable groups of order prime to three, and `h4568`
the reduction to `v = 4, 5, 6, 8`. -/
theorem even_line_satisfies
    (hHP : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → HasCompleteMapping H)
    (h23 : ∀ (H : Type u) [Group H] [Finite H], (∃ a b, Nat.card H = 2 ^ a * 3 ^ b) → Satisfies H)
    (h3' : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ¬ 3 ∣ Nat.card H → Satisfies H)
    (h4568 : ∀ (H : Type u) [Group H] [Finite H], ¬ CyclicSylow2 H → 3 ∣ Nat.card H →
      F 4 H → F 5 H → F 6 H → F 8 H → Satisfies H)
    [Finite k] (hk : 2 < Nat.card k) : Satisfies SL₂ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- the order of the field is a power of two
  have hk3 : ¬ 3 ∣ Nat.card k := by
    intro h
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 3 h
    have h1 : 2 • x = 0 := by rw [two_nsmul, CharTwo.add_self_eq_zero]
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero h1
    rw [hx] at h2
    exact absurd h2 (by decide)
  by_cases h1 : 3 ∣ Nat.card k - 1
  · exact binary_line_satisfies hHP h23 h3' h4568 h1
  have h3 : 3 ∣ Nat.card k + 1 := by omega
  obtain ⟨hcG, hcB⟩ := not_cyclicSylow2 (k := k) hk
  -- four and six points through the normalizer of `U`
  let B := Subgroup.normalizer (U k : Set SL₂)
  have hcB : ¬ CyclicSylow2 B := hcB
  have hBs : Satisfies B := solvable_satisfies hHP h23 h3' h4568 B isSolvable_normalizer
  have hBe := even_of_not_cyclicSylow2 hcB
  have h6 : F 6 B := hBs 6 1 (by norm_num) le_rfl ⟨Or.inl (hBe.mul_right 1), Or.inr (by decide),
    fun h => by
      have := four_dvd_of_not_cyclicSylow2 hcB
      omega⟩
  obtain ⟨g4, g6⟩ := binary_line (k := k) hk
  -- five and eight points through the normalizer of `T`
  obtain ⟨H, hP⟩ := exists_dihedralPair (T_comm (k := k)) JJ J_notMem J_inv
  have hT3 : 3 ∣ Nat.card (T k) := by
    let w : SL₂ := mk 0 1 1 1 (by linear_combination (-1 : k) * two (k := k))
    have hw : w ∈ T k := ⟨rfl, (zero_add 1).symm⟩
    have h1 : w * w * w = 1 := cube_of_trace (sub_zero 1).symm
    have h2 : (⟨w, hw⟩ : T k) ^ 3 = 1 := Subtype.ext (by
      change w ^ 3 = 1
      rw [pow_succ, pow_two, h1])
    have h4 : (⟨w, hw⟩ : T k) ≠ 1 := fun h => by
      have h5 : w = 1 := congrArg Subtype.val h
      have h6 : w.1 0 1 = (1 : SL₂).1 0 1 := by rw [h5]
      exact one_ne_zero (α := k) h6
    rw [← orderOf_eq_prime h2 h4]
    exact orderOf_dvd_natCard _
  have hHs : Satisfies H := solvable_satisfies hHP h23 h3' h4568 H hP.isSolvable
  have hH3 : 3 ∣ Nat.card H := hT3.trans (Subgroup.card_dvd_of_le hP.le)
  have hH2 : Even (Nat.card H) := by
    have h5 := ((T k).subgroupOf H).card_mul_index
    rw [show ((T k).subgroupOf H).index = 2 from hP.relIndex] at h5
    rw [← h5]
    exact even_two.mul_left _
  obtain ⟨h5, h8⟩ := hHs.five_eight hH2 hH3
  have hsix : ∀ (R : Type u) [Group R] [Finite R], Nat.card R = 6 → F 5 R ∧ F 8 R := by
    intro R _ _ hR
    exact (h23 R ⟨1, 1, by rw [hR]; norm_num⟩).five_eight (by rw [hR]; decide) (by rw [hR]; decide)
  exact h4568 _ hcG (hH3.trans H.card_subgroup_dvd_card) (g4 (hBs.four hBe))
    (F_of_subgroup_of_fills H h5 (torus_fills h3 hP hT3 fun R _ _ hR => (hsix R hR).1)) (g6 h6)
    (F_of_subgroup_of_fills H h8 (torus_fills h3 hP hT3 fun R _ _ hR => (hsix R hR).2))

end

end HPT.Line

end
