/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Jordan homomorphisms of
   triangular algebras over noncommutative algebras", arXiv:2509.17090 (v1),
   https://arxiv.org/abs/2509.17090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2509_17090.JordanDerivations

import Mathlib.Tactic.NoncommRing

/-!
# Essentiality of `T_n^0(R)`, Non-Vacuity Witnesses, and Errata Disproofs (`arXiv:2509.17090v1`)

Counterexamples, joint intended-domain non-vacuity witnesses, and formal errata disproofs
accompanying the formalization of `arXiv:2509.17090v1` (Oksana Bezushchak, *Jordan homomorphisms
of triangular algebras over noncommutative algebras*):

1. **Essentiality of restricting to `T_n^0(R)` (`Rem`, Section 3, lines 498–506)**:
   * General Remark theorems (`jordanAlgHom_topLeft_comp_not_exists_algHom_add_anti`,
     `jordanAlgHom_topLeft_comp_not_exists_ringHom_add_anti`): whenever `ψ : R → B` is a
     Jordan homomorphism not representable as the sum of a homomorphism and an antihomomorphism,
     `ψ ∘ p : T_n(R) → B` (for `p = Papers.arxiv_2509_17090.topLeftAlgHom`) has the same
     obstruction.
   * Standard Lean axioms noncommutative algebra witness `Papers.arxiv_2509_17090.ExtTwoInt`
     (`\Lambda(\mathbb{Z}^2)`) and its degree-`2` truncation Jordan homomorphism
     `Papers.arxiv_2509_17090.ExtTwoInt.truncHom`, yielding an unconditional witness
     `Papers.arxiv_2509_17090.rem_triTwo_extTwoInt_witness` on `T_2(ExtTwoInt)` without
     appealing to external literature.
2. **Joint intended-domain non-vacuity witnesses**:
   * `Papers.arxiv_2509_17090.symmDiagPairJordanHom` and
     `theorems_one_two_noncomm_witness`: over `Φ = ℤ`, `n = Fin 2`, noncommutative `R = Matrix
     (Fin 2) (Fin 2) ℤ`,
     the canonical Jordan homomorphism `φ : T_2(R) → T_2(R) × T_2(R)^{\mathrm{op}}` restricts to
     a uniquely standard Jordan homomorphism on `T_2^0(R)` with unique decomposition `(ψ₁, ψ₂)`
     whose components are both nonzero, distinct, non-antihomomorphic / non-homomorphic, alongside
     `Diag(ℤ) < T_2^0(R) < T_2(R)` and `S_2(R) ≠ ⊥, ⊤`.
   * `Papers.arxiv_2509_17090.IntDiagShiftBimodule` and
     `Papers.arxiv_2509_17090.theorem_three_noncomm_witness`: over `Φ = ℤ`,
     `n = Fin 3`, noncommutative `R = T_2(ℤ)`, `[S_3(R), S_3(R)] ≠ ⊥`, a nontrivial Jordan
     derivation `d : T_3(R) → T_3(R) × IntDiagShiftBimodule` whose every splitting pair `(d₁, d₂)`
     has **both** `d₁` and `d₂` nonzero.
3. **Errata disproofs (`README.md#formalization-notes`)**:
   * Missing `Φ`-linearity in Section 1 (lines 70–75): additive `NonUnitalJordanRingHom`s violating
     both standardness and decomposition over `Φ = ZMod 2 × ZMod 2` (characteristic `2`) and
     `Φ = GaussianInt` (characteristic `0`).
   * Prose typo at lines 475 & 479: `leftFactorSubalgebra` (`\ref{Eq2}`) and
     `rightFactorSubalgebra` (`\ref{Eq3}`) are unital (`1 ≠ 0`) and cannot be ring-isomorphic
     to the nilpotent ideals `S_n(R)` and `S_n(R)^{\mathrm{op}}`
     (`Papers.arxiv_2509_17090.errata_leftFactorSubalgebra_not_ringEquiv_strictUpper`,
     `Papers.arxiv_2509_17090.errata_rightFactorSubalgebra_not_ringEquiv_strictUpperOp`,
     `Papers.arxiv_2509_17090.errata_eq2_not_iso_strictUpperIdeal`,
     `Papers.arxiv_2509_17090.errata_eq3_not_iso_strictUpperIdealOp`).

## Main declarations

* `Papers.arxiv_2509_17090.ExtTwoInt`, `Papers.arxiv_2509_17090.ExtTwoInt.truncHom`,
  `Papers.arxiv_2509_17090.ExtTwoInt.truncHom_not_exists_ringHom_add_anti`,
  `Papers.arxiv_2509_17090.ExtTwoInt.truncHom_not_exists_algHom_add_anti`
* `Papers.arxiv_2509_17090.jordanAlgHom_topLeft_comp_not_exists_algHom_add_anti`,
  `Papers.arxiv_2509_17090.jordanAlgHom_topLeft_comp_not_exists_ringHom_add_anti`,
  `Papers.arxiv_2509_17090.rem_triTwo_extTwoInt_witness`
* `Papers.arxiv_2509_17090.symmDiagPairJordanHom`,
  `Papers.arxiv_2509_17090.theorems_one_two_noncomm_witness`,
  `Papers.arxiv_2509_17090.IntDiagShiftBimodule`,
  `Papers.arxiv_2509_17090.theorem_three_noncomm_witness`
* `errata_char_two_additive_jordanRingHom_not_standard_nor_decomposable`,
  `errata_char_zero_additive_jordanRingHom_not_standard_nor_decomposable`,
  `Papers.arxiv_2509_17090.errata_leftFactorSubalgebra_not_ringEquiv_strictUpper`,
  `Papers.arxiv_2509_17090.errata_rightFactorSubalgebra_not_ringEquiv_strictUpperOp`,
  `Papers.arxiv_2509_17090.errata_eq2_not_iso_strictUpperIdeal`,
  `Papers.arxiv_2509_17090.errata_eq3_not_iso_strictUpperIdealOp`

## Source correspondence

* `Jordan_hom_triangular_alg.tex`:
  * Section 1:
    `Papers.arxiv_2509_17090.theorems_one_two_noncomm_witness`,
    `Papers.arxiv_2509_17090.theorem_three_noncomm_witness`.
  * Section 3 Remark `Rem` (lines 498–506):
    `Papers.arxiv_2509_17090.jordanAlgHom_topLeft_comp_not_exists_algHom_add_anti`,
    `Papers.arxiv_2509_17090.jordanAlgHom_topLeft_comp_not_exists_ringHom_add_anti`,
    `Papers.arxiv_2509_17090.rem_triTwo_extTwoInt_witness`.

## Formalization Notes

See `README.md#formalization-notes` for full explanations and repairs corresponding to the
disproof theorems in Section 4 below.
-/

@[expose] public section

namespace Papers.arxiv_2509_17090

open Matrix

/-! ### 1. Noncommutative exterior algebra `Λ(ℤ²)` (`ExtTwoInt`) and its Jordan truncation -/

/-- The associative unital `ℤ`-algebra `Λ(ℤ²)` on generators `e₁, e₂` with `e₁² = e₂² = 0` and
`e₁ * e₂ = -e₂ * e₁`, represented directly in coordinates `(c, a, b, d)` corresponding to
`c · 1 + a · e₁ + b · e₂ + d · (e₁ ∧ e₂)`. -/
@[ext]
structure ExtTwoInt where
  /-- Scalar coefficient of `1`. -/
  c : ℤ
  /-- Coefficient of `e₁`. -/
  a : ℤ
  /-- Coefficient of `e₂`. -/
  b : ℤ
  /-- Coefficient of `e₁ ∧ e₂`. -/
  d : ℤ

namespace ExtTwoInt

instance instZero : Zero ExtTwoInt := ⟨⟨0, 0, 0, 0⟩⟩
instance instOne : One ExtTwoInt := ⟨⟨1, 0, 0, 0⟩⟩
instance instAdd : Add ExtTwoInt := ⟨fun x y ↦ ⟨x.c + y.c, x.a + y.a, x.b + y.b, x.d + y.d⟩⟩
instance instNeg : Neg ExtTwoInt := ⟨fun x ↦ ⟨-x.c, -x.a, -x.b, -x.d⟩⟩
instance instSub : Sub ExtTwoInt := ⟨fun x y ↦ ⟨x.c - y.c, x.a - y.a, x.b - y.b, x.d - y.d⟩⟩
instance instMul : Mul ExtTwoInt :=
  ⟨fun x y ↦
    ⟨x.c * y.c, x.c * y.a + x.a * y.c, x.c * y.b + x.b * y.c,
      x.c * y.d + x.d * y.c + x.a * y.b - x.b * y.a⟩⟩
instance instNatCast : NatCast ExtTwoInt := ⟨fun n ↦ ⟨n, 0, 0, 0⟩⟩
instance instIntCast : IntCast ExtTwoInt := ⟨fun k ↦ ⟨k, 0, 0, 0⟩⟩
instance instSMulNat : SMul ℕ ExtTwoInt := ⟨fun n x ↦ ⟨n * x.c, n * x.a, n * x.b, n * x.d⟩⟩
instance instSMulInt : SMul ℤ ExtTwoInt := ⟨fun k x ↦ ⟨k * x.c, k * x.a, k * x.b, k * x.d⟩⟩

@[simp, grind =] theorem zero_c : (0 : ExtTwoInt).c = 0 := rfl
@[simp, grind =] theorem zero_a : (0 : ExtTwoInt).a = 0 := rfl
@[simp, grind =] theorem zero_b : (0 : ExtTwoInt).b = 0 := rfl
@[simp, grind =] theorem zero_d : (0 : ExtTwoInt).d = 0 := rfl
@[simp, grind =] theorem one_c : (1 : ExtTwoInt).c = 1 := rfl
@[simp, grind =] theorem one_a : (1 : ExtTwoInt).a = 0 := rfl
@[simp, grind =] theorem one_b : (1 : ExtTwoInt).b = 0 := rfl
@[simp, grind =] theorem one_d : (1 : ExtTwoInt).d = 0 := rfl
@[simp, grind =] theorem add_c (x y : ExtTwoInt) : (x + y).c = x.c + y.c := rfl
@[simp, grind =] theorem add_a (x y : ExtTwoInt) : (x + y).a = x.a + y.a := rfl
@[simp, grind =] theorem add_b (x y : ExtTwoInt) : (x + y).b = x.b + y.b := rfl
@[simp, grind =] theorem add_d (x y : ExtTwoInt) : (x + y).d = x.d + y.d := rfl
@[simp, grind =] theorem neg_c (x : ExtTwoInt) : (-x).c = -x.c := rfl
@[simp, grind =] theorem neg_a (x : ExtTwoInt) : (-x).a = -x.a := rfl
@[simp, grind =] theorem neg_b (x : ExtTwoInt) : (-x).b = -x.b := rfl
@[simp, grind =] theorem neg_d (x : ExtTwoInt) : (-x).d = -x.d := rfl
@[simp, grind =] theorem sub_c (x y : ExtTwoInt) : (x - y).c = x.c - y.c := rfl
@[simp, grind =] theorem sub_a (x y : ExtTwoInt) : (x - y).a = x.a - y.a := rfl
@[simp, grind =] theorem sub_b (x y : ExtTwoInt) : (x - y).b = x.b - y.b := rfl
@[simp, grind =] theorem sub_d (x y : ExtTwoInt) : (x - y).d = x.d - y.d := rfl
@[simp, grind =] theorem mul_c (x y : ExtTwoInt) : (x * y).c = x.c * y.c := rfl
@[simp, grind =] theorem mul_a (x y : ExtTwoInt) : (x * y).a = x.c * y.a + x.a * y.c := rfl
@[simp, grind =] theorem mul_b (x y : ExtTwoInt) : (x * y).b = x.c * y.b + x.b * y.c := rfl
@[simp, grind =] theorem mul_d (x y : ExtTwoInt) :
    (x * y).d = x.c * y.d + x.d * y.c + x.a * y.b - x.b * y.a := rfl
@[simp, grind =] theorem nsmul_c (n : ℕ) (x : ExtTwoInt) : (n • x).c = n * x.c := rfl
@[simp, grind =] theorem nsmul_a (n : ℕ) (x : ExtTwoInt) : (n • x).a = n * x.a := rfl
@[simp, grind =] theorem nsmul_b (n : ℕ) (x : ExtTwoInt) : (n • x).b = n * x.b := rfl
@[simp, grind =] theorem nsmul_d (n : ℕ) (x : ExtTwoInt) : (n • x).d = n * x.d := rfl
@[simp, grind =] theorem zsmul_c (k : ℤ) (x : ExtTwoInt) : (k • x).c = k * x.c := rfl
@[simp, grind =] theorem zsmul_a (k : ℤ) (x : ExtTwoInt) : (k • x).a = k * x.a := rfl
@[simp, grind =] theorem zsmul_b (k : ℤ) (x : ExtTwoInt) : (k • x).b = k * x.b := rfl
@[simp, grind =] theorem zsmul_d (k : ℤ) (x : ExtTwoInt) : (k • x).d = k * x.d := rfl
@[simp, grind =] theorem natCast_c (n : ℕ) : (n : ExtTwoInt).c = n := rfl
@[simp, grind =] theorem natCast_a (n : ℕ) : (n : ExtTwoInt).a = 0 := rfl
@[simp, grind =] theorem natCast_b (n : ℕ) : (n : ExtTwoInt).b = 0 := rfl
@[simp, grind =] theorem natCast_d (n : ℕ) : (n : ExtTwoInt).d = 0 := rfl
@[simp, grind =] theorem intCast_c (k : ℤ) : (k : ExtTwoInt).c = k := rfl
@[simp, grind =] theorem intCast_a (k : ℤ) : (k : ExtTwoInt).a = 0 := rfl
@[simp, grind =] theorem intCast_b (k : ℤ) : (k : ExtTwoInt).b = 0 := rfl
@[simp, grind =] theorem intCast_d (k : ℤ) : (k : ExtTwoInt).d = 0 := rfl

/-- Associative unital ring structure on `ExtTwoInt`. -/
instance instRing : Ring ExtTwoInt where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_mul]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  zsmul k x := k • x
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [add_mul]
  zsmul_neg' n x := by ext <;> simp [Int.negSucc_eq] <;> ring
  add_comm _ _ := by ext <;> simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

/-- `ExtTwoInt` is nontrivial since `(1 : ExtTwoInt).c = 1 ≠ 0`. -/
instance instNontrivial : Nontrivial ExtTwoInt :=
  ⟨⟨0, 1, fun h ↦ one_ne_zero (congrArg c h).symm⟩⟩

/-- Basis generator `e₁` of `ExtTwoInt`. -/
def e1 : ExtTwoInt := ⟨0, 1, 0, 0⟩

/-- Basis generator `e₂` of `ExtTwoInt`. -/
def e2 : ExtTwoInt := ⟨0, 0, 1, 0⟩

@[simp, grind =] theorem e1_mul_e2 : e1 * e2 = ⟨0, 0, 0, 1⟩ := by ext <;> simp [e1, e2]
@[simp, grind =] theorem e2_mul_e1 : e2 * e1 = ⟨0, 0, 0, -1⟩ := by ext <;> simp [e1, e2]

/-- `ExtTwoInt` is noncommutative (`e₁ * e₂ ≠ e₂ * e₁`). -/
theorem e1_mul_e2_ne_e2_mul_e1 : e1 * e2 ≠ e2 * e1 := by
  intro h
  have hd := congrArg d h
  simp at hd

/-- Every idempotent in `ExtTwoInt` is `0` or `1`. -/
theorem eq_zero_or_one_of_mul_self_eq {u : ExtTwoInt} (hu : u * u = u) : u = 0 ∨ u = 1 := by
  have hc : u.c * (u.c - 1) = 0 := by
    have h := congrArg c hu
    simp only [mul_c] at h
    linarith
  rcases mul_eq_zero.mp hc with hc0 | hc1
  · have ha : u.a = 0 := by have h := congrArg a hu; simp only [mul_a, hc0] at h; linarith
    have hb : u.b = 0 := by have h := congrArg b hu; simp only [mul_b, hc0] at h; linarith
    have hd : u.d = 0 := by have h := congrArg d hu; simp only [mul_d, hc0, ha, hb] at h; linarith
    exact Or.inl (by ext <;> simp [hc0, ha, hb, hd])
  · have hc1' : u.c = 1 := sub_eq_zero.mp hc1
    have ha : u.a = 0 := by have h := congrArg a hu; simp only [mul_a, hc1'] at h; linarith
    have hb : u.b = 0 := by have h := congrArg b hu; simp only [mul_b, hc1'] at h; linarith
    have hd : u.d = 0 := by
      have h := congrArg d hu; simp only [mul_d, hc1', ha, hb] at h; linarith
    exact Or.inr (by ext <;> simp [hc1', ha, hb, hd])

/-- Degree-`2` truncation `c · 1 + a · e₁ + b · e₂ + d · (e₁ ∧ e₂) ↦ c · 1 + a · e₁ + b · e₂`,
giving an explicit `ℤ`-linear Jordan homomorphism `ExtTwoInt → ExtTwoInt` that cannot be
written as the sum of a homomorphism and an antihomomorphism. -/
def truncHom : NonUnitalJordanAlgHom ℤ ExtTwoInt ExtTwoInt where
  toFun x := ⟨x.c, x.a, x.b, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' r x := by
    change (⟨(r • x).c, (r • x).a, (r • x).b, 0⟩ : ExtTwoInt) = r • ⟨x.c, x.a, x.b, 0⟩
    ext <;> simp
  map_sq' _ := by ext <;> simp; ring
  map_mul_mul_self' _ _ := by ext <;> simp; ring

/-- Explicit formula for `ExtTwoInt.truncHom`. -/
theorem truncHom_def (x : ExtTwoInt) : truncHom x = ⟨x.c, x.a, x.b, 0⟩ := rfl

@[simp, grind =] theorem truncHom_apply (x : ExtTwoInt) :
    truncHom x = ⟨x.c, x.a, x.b, 0⟩ := rfl
theorem truncHom_one : truncHom 1 = 1 := by ext <;> simp
theorem truncHom_e1 : truncHom e1 = e1 := by ext <;> simp [e1]
theorem truncHom_e2 : truncHom e2 = e2 := by ext <;> simp [e2]
theorem truncHom_e1_mul_e2 : truncHom (e1 * e2) = 0 := by ext <;> simp

/-- `ExtTwoInt.truncHom` cannot be expressed as the sum of a non-unital ring homomorphism and a
non-unital ring antihomomorphism. -/
theorem truncHom_not_exists_ringHom_add_anti :
    ¬ ∃ (f₁ : ExtTwoInt →ₙ+* ExtTwoInt) (f₂ : ExtTwoInt →ₙ+* ExtTwoIntᵐᵒᵖ),
      ∀ x : ExtTwoInt, truncHom x = f₁ x + MulOpposite.unop (f₂ x) := by
  rintro ⟨f₁, f₂, hf⟩
  have h1 : f₁ 1 + MulOpposite.unop (f₂ 1) = 1 := (hf 1).symm.trans truncHom_one
  have hid1 : f₁ 1 * f₁ 1 = f₁ 1 := by rw [← map_mul, mul_one]
  have hid2 : MulOpposite.unop (f₂ 1) * MulOpposite.unop (f₂ 1) = MulOpposite.unop (f₂ 1) := by
    rw [← MulOpposite.unop_mul, ← map_mul, mul_one]
  rcases eq_zero_or_one_of_mul_self_eq hid1 with h10 | h11 <;>
    rcases eq_zero_or_one_of_mul_self_eq hid2 with h20 | h21
  · have hc := congrArg c h1; simp [h10, h20] at hc
  · have hf1_zero : ∀ x : ExtTwoInt, f₁ x = 0 := fun x ↦ by
      have hx : f₁ x = f₁ (1 * x) := by rw [one_mul]
      rw [hx, map_mul, h10, zero_mul]
    have hcontra : truncHom (e1 * e2) = e2 * e1 := by
      rw [hf (e1 * e2), hf1_zero, zero_add, map_mul, MulOpposite.unop_mul]
      have he1 : MulOpposite.unop (f₂ e1) = e1 := by
        have := hf e1; rw [hf1_zero, zero_add, truncHom_e1] at this; exact this.symm
      have he2 : MulOpposite.unop (f₂ e2) = e2 := by
        have := hf e2; rw [hf1_zero, zero_add, truncHom_e2] at this; exact this.symm
      rw [he1, he2]
    have hd := congrArg d hcontra
    simp at hd
  · have hf2_zero : ∀ x : ExtTwoInt, MulOpposite.unop (f₂ x) = 0 := fun x ↦ by
      have hx : MulOpposite.unop (f₂ x) = MulOpposite.unop (f₂ (1 * x)) := by rw [one_mul]
      rw [hx, map_mul, MulOpposite.unop_mul, h20, mul_zero]
    have hcontra : truncHom (e1 * e2) = e1 * e2 := by
      rw [hf (e1 * e2), hf2_zero, add_zero, map_mul]
      have he1 : f₁ e1 = e1 := by
        have := hf e1; rw [hf2_zero, add_zero, truncHom_e1] at this; exact this.symm
      have he2 : f₁ e2 = e2 := by
        have := hf e2; rw [hf2_zero, add_zero, truncHom_e2] at this; exact this.symm
      rw [he1, he2]
    have hd := congrArg d hcontra
    simp at hd
  · have hc := congrArg c h1
    simp only [h11, h21, add_c, one_c] at hc
    omega

/-- `ExtTwoInt.truncHom` cannot be expressed as the sum of a `ℤ`-algebra homomorphism and a
`ℤ`-algebra antihomomorphism. -/
theorem truncHom_not_exists_algHom_add_anti :
    ¬ ∃ (f₁ : ExtTwoInt →ₙₐ[ℤ] ExtTwoInt) (f₂ : ExtTwoInt →ₙₐ[ℤ] ExtTwoIntᵐᵒᵖ),
      ∀ x : ExtTwoInt, truncHom x = f₁ x + MulOpposite.unop (f₂ x) := by
  rintro ⟨f₁, f₂, hf⟩
  exact truncHom_not_exists_ringHom_add_anti
    ⟨(f₁ : ExtTwoInt →ₙ+* ExtTwoInt), (f₂ : ExtTwoInt →ₙ+* ExtTwoIntᵐᵒᵖ), hf⟩

end ExtTwoInt

/-! ### 2. Essentiality of restricting to `T_n^0(R)` -/

section Section3Remark

private def topLeftSectionAlgHom (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n]
    [OrderBot n] [Ring R] [Algebra Φ R] : R →ₙₐ[Φ] upperTriangularSubalgebra Φ n R where
  toFun r := triSingle Φ (le_refl (⊥ : n)) r
  map_zero' := triSingle_zero (le_refl (⊥ : n))
  map_add' r₁ r₂ := triSingle_add (le_refl (⊥ : n)) r₁ r₂
  map_mul' r₁ r₂ := (triSingle_mul_triSingle_same (le_refl (⊥ : n)) (le_refl (⊥ : n)) r₁ r₂).symm
  map_smul' c r := (triSingle_smul (le_refl (⊥ : n)) c r).symm

/-- Given any Jordan `Φ`-algebra homomorphism `ψ : R → B` that cannot be represented as the sum of
a `Φ`-algebra homomorphism and antihomomorphism, composing with the top-left projection
`p : T_n(R) →ₐ[Φ] R` yields a Jordan `Φ`-algebra homomorphism `ψ ∘ p : T_n(R) → B` with the same
impossibility property. -/
theorem jordanAlgHom_topLeft_comp_not_exists_algHom_add_anti
    {Φ n R B : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [OrderBot n]
    [Ring R] [Algebra Φ R] [NonUnitalRing B] [Module Φ B]
    {ψ : NonUnitalJordanAlgHom Φ R B}
    (hψ : ¬ ∃ (f₁ : R →ₙₐ[Φ] B) (f₂ : R →ₙₐ[Φ] Bᵐᵒᵖ),
      ∀ r : R, ψ r = f₁ r + MulOpposite.unop (f₂ r)) :
    ¬ ∃ (h₁ : upperTriangularSubalgebra Φ n R →ₙₐ[Φ] B)
        (h₂ : upperTriangularSubalgebra Φ n R →ₙₐ[Φ] Bᵐᵒᵖ),
      ∀ a : upperTriangularSubalgebra Φ n R,
        (ψ.compAlgHom (topLeftAlgHom Φ n R)) a = h₁ a + MulOpposite.unop (h₂ a) := by
  rintro ⟨h₁, h₂, hh⟩
  let s := topLeftSectionAlgHom Φ n R
  refine hψ ⟨h₁.comp s, h₂.comp s, fun r ↦ ?_⟩
  have hr := hh (s r)
  have hps : topLeftAlgHom Φ n R (s r) = r := topLeftAlgHom_triSingle_bot Φ n R r
  simpa only [NonUnitalJordanAlgHom.compAlgHom_apply, hps, NonUnitalAlgHom.comp_apply] using hr

/-- Additive ring-homomorphism criterion showing that precomposing a non-decomposable Jordan ring
homomorphism `ψ : R → B` with the top-left projection `T_n(R) →ₐ[Φ] R` preserves
non-decomposability as a sum of a ring homomorphism and a ring antihomomorphism. -/
theorem jordanAlgHom_topLeft_comp_not_exists_ringHom_add_anti
    {Φ n R B : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [OrderBot n]
    [Ring R] [Algebra Φ R] [NonUnitalRing B]
    {ψ : NonUnitalJordanRingHom R B}
    (hψ : ¬ ∃ (f₁ : R →ₙ+* B) (f₂ : R →ₙ+* Bᵐᵒᵖ),
      ∀ r : R, ψ r = f₁ r + MulOpposite.unop (f₂ r)) :
    ¬ ∃ (h₁ : upperTriangularSubalgebra Φ n R →ₙ+* B)
        (h₂ : upperTriangularSubalgebra Φ n R →ₙ+* Bᵐᵒᵖ),
      ∀ a : upperTriangularSubalgebra Φ n R,
        (ψ.comp (NonUnitalJordanRingHom.ofNonUnitalRingHom
          (topLeftAlgHom Φ n R).toNonUnitalRingHom)) a = h₁ a + MulOpposite.unop (h₂ a) := by
  rintro ⟨h₁, h₂, hh⟩
  let s : R →ₙ+* upperTriangularSubalgebra Φ n R := topLeftSectionAlgHom Φ n R
  refine hψ ⟨h₁.comp s, h₂.comp s, fun r ↦ ?_⟩
  have hr := hh (s r)
  have harg : (topLeftAlgHom Φ n R).toNonUnitalRingHom (s r) = r :=
    topLeftAlgHom_triSingle_bot Φ n R r
  rw [NonUnitalJordanRingHom.comp_apply, NonUnitalJordanRingHom.ofNonUnitalRingHom_apply,
    harg] at hr
  exact hr

/-- Concrete witness (under standard Lean axioms) over a noncommutative algebra: `ExtTwoInt` is
  noncommutative and the
Jordan homomorphism `ExtTwoInt.truncHom ∘ p : T_2(ExtTwoInt) → ExtTwoInt` cannot be represented
as the sum of a homomorphism and an antihomomorphism (either `ℤ`-linear or merely additive). -/
theorem rem_triTwo_extTwoInt_witness :
    ∃ x y : ExtTwoInt, x * y ≠ y * x ∧
      let φ : NonUnitalJordanAlgHom ℤ (upperTriangularSubalgebra ℤ (Fin 2) ExtTwoInt) ExtTwoInt :=
        ExtTwoInt.truncHom.compAlgHom (topLeftAlgHom ℤ (Fin 2) ExtTwoInt)
      (¬ ∃ (h₁ : upperTriangularSubalgebra ℤ (Fin 2) ExtTwoInt →ₙₐ[ℤ] ExtTwoInt)
           (h₂ : upperTriangularSubalgebra ℤ (Fin 2) ExtTwoInt →ₙₐ[ℤ] ExtTwoIntᵐᵒᵖ),
        ∀ a, φ a = h₁ a + MulOpposite.unop (h₂ a)) ∧
      (¬ ∃ (h₁ : upperTriangularSubalgebra ℤ (Fin 2) ExtTwoInt →ₙ+* ExtTwoInt)
           (h₂ : upperTriangularSubalgebra ℤ (Fin 2) ExtTwoInt →ₙ+* ExtTwoIntᵐᵒᵖ),
        ∀ a, φ a = h₁ a + MulOpposite.unop (h₂ a)) := by
  refine ⟨ExtTwoInt.e1, ExtTwoInt.e2, ExtTwoInt.e1_mul_e2_ne_e2_mul_e1, ?_, ?_⟩
  · exact jordanAlgHom_topLeft_comp_not_exists_algHom_add_anti
      ExtTwoInt.truncHom_not_exists_algHom_add_anti
  · have h := jordanAlgHom_topLeft_comp_not_exists_ringHom_add_anti (Φ := ℤ) (n := Fin 2)
      (ψ := ExtTwoInt.truncHom.toNonUnitalJordanRingHom)
      ExtTwoInt.truncHom_not_exists_ringHom_add_anti
    exact fun ⟨h₁, h₂, hh⟩ ↦ h ⟨h₁, h₂, fun a ↦ hh a⟩

end Section3Remark

/-! ### 3. Joint intended-domain non-vacuity witnesses for main results -/

section NonVacuity

/-- Canonical `Φ`-linear Jordan homomorphism `T_n(R) → T_n(R) × (T_n(R))^{\mathrm{op}}` sending
`a ↦ (a, a^{\mathrm{op}})`. -/
def symmDiagPairJordanHom (Φ n R : Type*)
    [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R] :
    NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R)
      (upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ) where
  toFun a := symmDiagPair _ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sq' a := Prod.ext rfl (congrArg MulOpposite.op rfl)
  map_mul_mul_self' _ _ := Prod.ext rfl <| by
    simp only [Prod.snd_mul, symmDiagPair_snd, ← MulOpposite.op_mul, mul_assoc]

/-- Explicit formula for `Papers.arxiv_2509_17090.symmDiagPairJordanHom`. -/
theorem symmDiagPairJordanHom_def (Φ n R : Type*)
    [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
    (a : upperTriangularSubalgebra Φ n R) :
    symmDiagPairJordanHom Φ n R a = symmDiagPair _ a := rfl

@[simp, grind =]
theorem symmDiagPairJordanHom_apply (Φ n R : Type*)
    [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
    (a : upperTriangularSubalgebra Φ n R) :
    symmDiagPairJordanHom Φ n R a = symmDiagPair _ a := rfl

private def leftFactorPairHom (Φ n R : Type*)
    [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R] :
    triZeroSubalgebra Φ n R →ₙₐ[Φ]
      (upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ) where
  toFun a := (a.1, MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1)
  map_smul' c a := by
    refine Prod.ext rfl (congrArg MulOpposite.op ?_)
    change (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (c • a))).1 =
      (c • diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1
    rw [map_smul, map_smul]
  map_zero' := by simp
  map_add' a b := by
    refine Prod.ext rfl (congrArg MulOpposite.op ?_)
    change (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (a + b))).1 =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a) +
        diagPhiInclTriZero Φ n R (diagPartZeroAlgHom b)).1
    rw [map_add, map_add]
  map_mul' a b := by
    refine Prod.ext rfl (congrArg MulOpposite.op ?_)
    change (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (a * b))).1 =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom b)).1 *
        (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1
    rw [coe_diagPhiInclTriZero, coe_diagPhiInclTriZero, coe_diagPhiInclTriZero,
      map_mul, Subalgebra.coe_mul]
    exact diagPhiSubalgebra_comm (diagPartZeroAlgHom a).2 (diagPartZeroAlgHom b).2

private def rightFactorPairHom (Φ n R : Type*)
    [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R] :
    triZeroSubalgebra Φ n R →ₙₐ[Φ]
      (upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ)ᵐᵒᵖ where
  toFun a :=
    MulOpposite.op ((diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1, MulOpposite.op a.1)
  map_smul' c a := by
    refine congrArg MulOpposite.op (Prod.ext ?_ (congrArg MulOpposite.op rfl))
    change (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (c • a))).1 =
      (c • diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1
    rw [map_smul, map_smul]
  map_zero' := by simp
  map_add' a b := by
    refine congrArg MulOpposite.op (Prod.ext ?_ (congrArg MulOpposite.op rfl))
    change (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (a + b))).1 =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a) +
        diagPhiInclTriZero Φ n R (diagPartZeroAlgHom b)).1
    rw [map_add, map_add]
  map_mul' a b := by
    refine congrArg MulOpposite.op (Prod.ext ?_ (congrArg MulOpposite.op rfl))
    change (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (a * b))).1 =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom b)).1 *
        (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1
    rw [coe_diagPhiInclTriZero, coe_diagPhiInclTriZero, coe_diagPhiInclTriZero,
      map_mul, Subalgebra.coe_mul]
    exact diagPhiSubalgebra_comm (diagPartZeroAlgHom a).2 (diagPartZeroAlgHom b).2

private lemma theorems_one_two_std_poly (Φ n R : Type*)
    [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R] :
    ∃! χ : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ]
        (upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ),
      ∀ a : triZeroSubalgebra Φ n R,
        χ (symmDiagMap Φ (triZeroSubalgebra Φ n R) a) = symmDiagPairJordanHom Φ n R a.1 :=
  jordanAlgHom_triZero_existsUnique_factorization (symmDiagPairJordanHom Φ n R)

private lemma theorems_one_two_decomp_poly (Φ n R : Type*)
    [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Nontrivial R] [Algebra Φ R]
    (i j : n) (hij : i < j) :
    ∃! p : (triZeroSubalgebra Φ n R →ₙₐ[Φ]
          (upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ)) ×
        (triZeroSubalgebra Φ n R →ₙₐ[Φ]
          (upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ)ᵐᵒᵖ),
      ((∀ a : triZeroSubalgebra Φ n R, a.1 ∈ diagPhiSubalgebra Φ n R →
        symmDiagPairJordanHom Φ n R a.1 = p.1 a ∧
          symmDiagPairJordanHom Φ n R a.1 = MulOpposite.unop (p.2 a)) ∧
      (∀ a b : triZeroSubalgebra Φ n R,
        a.1 ∈ strictUpperIdeal Φ n R → b.1 ∈ strictUpperIdeal Φ n R →
        p.1 a * MulOpposite.unop (p.2 b) = 0 ∧ MulOpposite.unop (p.2 b) * p.1 a = 0) ∧
      (∀ a : triZeroSubalgebra Φ n R, a.1 ∈ strictUpperIdeal Φ n R →
        symmDiagPairJordanHom Φ n R a.1 = p.1 a + MulOpposite.unop (p.2 a))) ∧
      (∃ a, p.1 a ≠ 0) ∧ (∃ a, p.2 a ≠ 0) ∧
      (∃ a, p.1 a ≠ MulOpposite.unop (p.2 a)) ∧
      (∃ a b, p.1 (a * b) ≠ p.1 b * p.1 a) ∧
      (∃ a b, MulOpposite.unop (p.2 (a * b)) ≠
        MulOpposite.unop (p.2 a) * MulOpposite.unop (p.2 b)) := by
  let e0 : triZeroSubalgebra Φ n R :=
    ⟨diagIdem Φ R i, diagPhiSubalgebra_le_triZeroSubalgebra (diagIdem_mem_diagPhiSubalgebra i)⟩
  let e01 : triZeroSubalgebra Φ n R :=
    ⟨triSingle Φ hij.le 1, triSingle_mem_triZeroSubalgebra_of_lt hij 1⟩
  have he01_ne : e01.1 ≠ 0 := fun h ↦ by
    have hval := congr_fun (congr_fun (congrArg Subtype.val h) i) j
    change single i j (1 : R) i j = 0 at hval
    rw [single_apply_same] at hval
    exact one_ne_zero hval
  have he0_mul : e0 * e01 = e01 := Subtype.ext <| by
    change diagIdem Φ R i * triSingle Φ hij.le 1 = _
    exact diagIdem_mul_triSingle_same hij.le 1
  have he01_mul : e01 * e0 = 0 := Subtype.ext <| by
    change triSingle Φ hij.le 1 * diagIdem Φ R i = 0
    exact triSingle_mul_diagIdem_of_ne hij.le hij.ne.symm 1
  have hdiag_e01 : diagPartZeroAlgHom e01 = 0 :=
    (RingHom.mem_ker (f := diagPartZeroAlgHom)).mp (mem_ker_diagPartZeroAlgHom_iff.mpr
      (triSingle_mem_strictUpperIdeal hij 1))
  have hspec :
      (∀ a : triZeroSubalgebra Φ n R, a.1 ∈ diagPhiSubalgebra Φ n R →
        symmDiagPairJordanHom Φ n R a.1 = leftFactorPairHom Φ n R a ∧
          symmDiagPairJordanHom Φ n R a.1 = MulOpposite.unop (rightFactorPairHom Φ n R a)) ∧
      (∀ a b : triZeroSubalgebra Φ n R,
        a.1 ∈ strictUpperIdeal Φ n R → b.1 ∈ strictUpperIdeal Φ n R →
        leftFactorPairHom Φ n R a * MulOpposite.unop (rightFactorPairHom Φ n R b) = 0 ∧
          MulOpposite.unop (rightFactorPairHom Φ n R b) * leftFactorPairHom Φ n R a = 0) ∧
      (∀ a : triZeroSubalgebra Φ n R, a.1 ∈ strictUpperIdeal Φ n R →
        symmDiagPairJordanHom Φ n R a.1 =
          leftFactorPairHom Φ n R a + MulOpposite.unop (rightFactorPairHom Φ n R a)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have hda : (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1 = a.1 :=
        congrArg (fun d : diagPhiSubalgebra Φ n R ↦ d.1) (diagPartZeroAlgHom_idem ha)
      refine ⟨Prod.ext rfl (congrArg MulOpposite.op hda.symm), Prod.ext hda.symm rfl⟩
    · intro a b ha hb
      have hda : diagPartZeroAlgHom a = 0 :=
        (RingHom.mem_ker (f := diagPartZeroAlgHom)).mp (mem_ker_diagPartZeroAlgHom_iff.mpr ha)
      have hdb : diagPartZeroAlgHom b = 0 :=
        (RingHom.mem_ker (f := diagPartZeroAlgHom)).mp (mem_ker_diagPartZeroAlgHom_iff.mpr hb)
      have hmul_ab : a.1 * (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom b)).1 = 0 := by
        rw [hdb, map_zero, ZeroMemClass.coe_zero, mul_zero]
      have hmul_ba : (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom b)).1 * a.1 = 0 := by
        rw [hdb, map_zero, ZeroMemClass.coe_zero, zero_mul]
      have hmul_oa : (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1 * b.1 = 0 := by
        rw [hda, map_zero, ZeroMemClass.coe_zero, zero_mul]
      have hmul_ob : b.1 * (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1 = 0 := by
        rw [hda, map_zero, ZeroMemClass.coe_zero, mul_zero]
      refine ⟨Prod.ext hmul_ab (congrArg MulOpposite.op hmul_ob),
        Prod.ext hmul_ba (congrArg MulOpposite.op hmul_oa)⟩
    · intro a ha
      have hda : diagPartZeroAlgHom a = 0 :=
        (RingHom.mem_ker (f := diagPartZeroAlgHom)).mp (mem_ker_diagPartZeroAlgHom_iff.mpr ha)
      refine Prod.ext ?_ (congrArg MulOpposite.op ?_)
      · change a.1 = a.1 + (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1
        rw [hda, map_zero, ZeroMemClass.coe_zero, add_zero]
      · change a.1 = (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)).1 + a.1
        rw [hda, map_zero, ZeroMemClass.coe_zero, zero_add]
  have hnondeg :
      (∃ a, leftFactorPairHom Φ n R a ≠ 0) ∧ (∃ a, rightFactorPairHom Φ n R a ≠ 0) ∧
      (∃ a, leftFactorPairHom Φ n R a ≠ MulOpposite.unop (rightFactorPairHom Φ n R a)) ∧
      (∃ a b, leftFactorPairHom Φ n R (a * b) ≠
        leftFactorPairHom Φ n R b * leftFactorPairHom Φ n R a) ∧
      (∃ a b, MulOpposite.unop (rightFactorPairHom Φ n R (a * b)) ≠
        MulOpposite.unop (rightFactorPairHom Φ n R a) *
          MulOpposite.unop (rightFactorPairHom Φ n R b)) := by
    refine ⟨⟨e01, fun h ↦ he01_ne (congrArg Prod.fst h)⟩,
      ⟨e01, fun h ↦ he01_ne (congrArg (fun p :
        (upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ)ᵐᵒᵖ ↦
          MulOpposite.unop (MulOpposite.unop p).2) h)⟩,
      ⟨e01, fun h ↦ he01_ne ?_⟩,
      ⟨e0, e01, fun h ↦ he01_ne ?_⟩,
      ⟨e0, e01, fun h ↦ he01_ne ?_⟩⟩
    · have hf := congrArg Prod.fst h
      change e01.1 = (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom e01)).1 at hf
      rw [hdiag_e01, map_zero, ZeroMemClass.coe_zero] at hf
      exact hf
    · rw [he0_mul, ← map_mul (leftFactorPairHom Φ n R), he01_mul, map_zero] at h
      exact congrArg Prod.fst h
    · have hmul : MulOpposite.unop (rightFactorPairHom Φ n R e0) *
            MulOpposite.unop (rightFactorPairHom Φ n R e01) =
          MulOpposite.unop (rightFactorPairHom Φ n R (e01 * e0)) := by
        rw [map_mul (rightFactorPairHom Φ n R), MulOpposite.unop_mul]
      rw [he0_mul, hmul, he01_mul, map_zero, MulOpposite.unop_zero] at h
      exact congrArg (fun p :
        upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ ↦
          MulOpposite.unop p.2) h
  refine ⟨⟨leftFactorPairHom Φ n R, rightFactorPairHom Φ n R⟩, ⟨hspec, hnondeg⟩, ?_⟩
  rintro ⟨p₁, p₂⟩ ⟨⟨hp1, hp2, hp3⟩, _⟩
  exact Prod.ext
    ((eq_triZeroHomPart_of_decomposition (symmDiagPairJordanHom Φ n R) hp1 hp2 hp3).trans
      (eq_triZeroHomPart_of_decomposition (symmDiagPairJordanHom Φ n R)
        hspec.1 hspec.2.1 hspec.2.2).symm)
    ((eq_triZeroAntiHomPart_of_decomposition (symmDiagPairJordanHom Φ n R) hp1 hp2 hp3).trans
      (eq_triZeroAntiHomPart_of_decomposition (symmDiagPairJordanHom Φ n R)
        hspec.1 hspec.2.1 hspec.2.2).symm)

/-- Joint intended-domain non-vacuity witness for standardness and homomorphism-antihomomorphism
decomposition on upper-triangular matrices over noncommutative rings: over `Φ = ℤ`, `n = Fin 2`,
and `R = Matrix (Fin 2) (Fin 2) ℤ`, `φ = symmDiagPairJordanHom ℤ (Fin 2) R` restricts on `T_2^0(R)`
to a uniquely standard Jordan homomorphism whose unique decomposition `(ψ₁, ψ₂)` has both
components nonzero, distinct, non-antihomomorphic / non-homomorphic respectively, alongside
`Diag(ℤ) < T_2^0(R) < T_2(R)` and `S_2(R) ≠ ⊥, ⊤`. -/
theorem theorems_one_two_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℤ, X * Y ≠ Y * X ∧
      diagPhiSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) <
        triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ∧
      triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) < ⊤ ∧
      strictUpperIdeal ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ≠ ⊥ ∧
      strictUpperIdeal ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ≠ ⊤ ∧
      (∃! χ : symmetricDiagSubalgebra ℤ
          (triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) →ₙₐ[ℤ]
          (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ×
            (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))ᵐᵒᵖ),
        ∀ a : triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
          χ (symmDiagMap ℤ (triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) a) =
            symmDiagPairJordanHom ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) a.1) ∧
      (∃! p : (triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) →ₙₐ[ℤ]
            (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ×
              (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))ᵐᵒᵖ)) ×
          (triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) →ₙₐ[ℤ]
            (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ×
              (upperTriangularSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))ᵐᵒᵖ)ᵐᵒᵖ),
        ((∀ a : triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
            a.1 ∈ diagPhiSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) →
            symmDiagPairJordanHom ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) a.1 = p.1 a ∧
              symmDiagPairJordanHom ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) a.1 =
                MulOpposite.unop (p.2 a)) ∧
          (∀ a b : triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
            a.1 ∈ strictUpperIdeal ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) →
            b.1 ∈ strictUpperIdeal ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) →
            p.1 a * MulOpposite.unop (p.2 b) = 0 ∧
              MulOpposite.unop (p.2 b) * p.1 a = 0) ∧
          (∀ a : triZeroSubalgebra ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
            a.1 ∈ strictUpperIdeal ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) →
            symmDiagPairJordanHom ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) a.1 =
              p.1 a + MulOpposite.unop (p.2 a))) ∧
          (∃ a, p.1 a ≠ 0) ∧ (∃ a, p.2 a ≠ 0) ∧
          (∃ a, p.1 a ≠ MulOpposite.unop (p.2 a)) ∧
          (∃ a b, p.1 (a * b) ≠ p.1 b * p.1 a) ∧
          (∃ a b, MulOpposite.unop (p.2 (a * b)) ≠
            MulOpposite.unop (p.2 a) * MulOpposite.unop (p.2 b))) := by
  obtain ⟨_, hlt1, hlt2, hnb, hnt⟩ := noncomm_fin_two_matrix_int_witness
  refine ⟨single 0 1 1, single 1 0 1,
    fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp at h00,
    hlt1, hlt2, hnb, hnt, ?_, ?_⟩
  · exact theorems_one_two_std_poly ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)
  · exact theorems_one_two_decomp_poly ℤ (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) 0 1 (by decide)

end NonVacuity

/-! #### Joint non-vacuity witness for Jordan bimodule derivations -/

/-- Auxiliary `T_3(T_2(ℤ))`-bimodule supported on `ℤ`, with left action through the `(1, 1)`
diagonal top-left corner and opposite right action through the `(0, 0)` diagonal top-left
corner. Used to witness a nontrivial antiderivation component in a genuine noncommutative `3 × 3`
Jordan derivation. -/
@[ext]
structure IntDiagShiftBimodule where
  /-- Underlying integer coordinate. -/
  val : ℤ

namespace IntDiagShiftBimodule

instance instZero : Zero IntDiagShiftBimodule := ⟨⟨0⟩⟩
instance instAdd : Add IntDiagShiftBimodule := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg IntDiagShiftBimodule := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub IntDiagShiftBimodule := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ IntDiagShiftBimodule := ⟨fun n x ↦ ⟨n * x.val⟩⟩
instance instSMulInt : SMul ℤ IntDiagShiftBimodule := ⟨fun k x ↦ ⟨k * x.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : IntDiagShiftBimodule).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : IntDiagShiftBimodule) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : IntDiagShiftBimodule) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : IntDiagShiftBimodule) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem nsmul_val (n : ℕ) (x : IntDiagShiftBimodule) :
    (n • x).val = n * x.val := rfl
@[simp, grind =] theorem zsmul_val (k : ℤ) (x : IntDiagShiftBimodule) :
    (k • x).val = k * x.val := rfl

/-- Additive commutative group structure on `IntDiagShiftBimodule`. -/
instance instAddCommGroup : AddCommGroup IntDiagShiftBimodule where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul n x := n • x
  nsmul_zero _ := by ext; simp
  nsmul_succ n x := by ext; simp [add_mul]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  zsmul k x := k • x
  zsmul_zero' _ := by ext; simp
  zsmul_succ' n x := by ext; simp [add_mul]
  zsmul_neg' n x := by ext; simp [Int.negSucc_eq]; ring
  add_comm _ _ := by ext; simp [add_comm]

/-- Left `T_3(T_2(ℤ))`-module structure via the `(1, 1)` top-left scalar entry. -/
instance instModuleTri :
    Module (upperTriangularSubalgebra ℤ (Fin 3)
      (upperTriangularSubalgebra ℤ (Fin 2) ℤ)) IntDiagShiftBimodule :=
  Module.compHom IntDiagShiftBimodule
    ((topLeftAlgHom ℤ (Fin 2) ℤ).comp
      (diagEntryAlgHom ℤ _ (1 : Fin 3))).toRingHom

/-- Right `(T_3(T_2(ℤ)))ᵐᵒᵖ`-module structure via the `(0, 0)` top-left scalar entry. -/
instance instModuleTriOp :
    Module (upperTriangularSubalgebra ℤ (Fin 3)
      (upperTriangularSubalgebra ℤ (Fin 2) ℤ))ᵐᵒᵖ IntDiagShiftBimodule :=
  Module.compHom IntDiagShiftBimodule
    { toFun := fun x ↦
        topLeftAlgHom ℤ (Fin 2) ℤ
          (diagEntryAlgHom ℤ _ (0 : Fin 3) (MulOpposite.unop x))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [MulOpposite.unop_mul, map_mul]
        exact mul_comm _ _
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }

@[simp] theorem smul_val
    (a : upperTriangularSubalgebra ℤ (Fin 3)
      (upperTriangularSubalgebra ℤ (Fin 2) ℤ)) (m : IntDiagShiftBimodule) :
    (a • m).val = (a.1 1 1).1 ⊥ ⊥ * m.val := rfl

@[simp] theorem op_smul_val
    (a : upperTriangularSubalgebra ℤ (Fin 3)
      (upperTriangularSubalgebra ℤ (Fin 2) ℤ)) (m : IntDiagShiftBimodule) :
    (MulOpposite.op a • m).val = (a.1 0 0).1 ⊥ ⊥ * m.val := rfl

/-- Commutativity of left and opposite right actions on `IntDiagShiftBimodule`. -/
instance instSMulCommClass :
    SMulCommClass
      (upperTriangularSubalgebra ℤ (Fin 3)
        (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
      (upperTriangularSubalgebra ℤ (Fin 3)
        (upperTriangularSubalgebra ℤ (Fin 2) ℤ))ᵐᵒᵖ
      IntDiagShiftBimodule where
  smul_comm a b m := by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    ext; simp only [smul_val, op_smul_val]; ring

/-- `ℤ`-bilinearity compatibility with the left `T_3(T_2(ℤ))`-action. -/
instance instIsScalarTower :
    IsScalarTower ℤ
      (upperTriangularSubalgebra ℤ (Fin 3)
        (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
      IntDiagShiftBimodule where
  smul_assoc c a m := by
    ext
    simp only [zsmul_val, smul_val, Subalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- `ℤ`-bilinearity compatibility with the opposite `T_3(T_2(ℤ))`-action. -/
instance instIsScalarTowerOp :
    IsScalarTower ℤ
      (upperTriangularSubalgebra ℤ (Fin 3)
        (upperTriangularSubalgebra ℤ (Fin 2) ℤ))ᵐᵒᵖ
      IntDiagShiftBimodule where
  smul_assoc c b m := by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    ext
    have hmul : (c • MulOpposite.op b) = MulOpposite.op (c • b) := rfl
    rw [hmul]
    simp only [zsmul_val, op_smul_val, Subalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul,
      mul_assoc]

end IntDiagShiftBimodule

section Theorem3NonVacuity

open scoped TriZeroBimodule

private lemma triThree_mul_apply_zero_one
    (a b : upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ)) :
    (a * b).1 0 1 = a.1 0 0 * b.1 0 1 + a.1 0 1 * b.1 1 1 := by
  change (a.1 * b.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hb21 : b.1 2 1 = 0 := b.2 (by decide : (1 : Fin 3) < 2)
  rw [hb21, mul_zero, add_zero]

private lemma triThree_mul_apply_diag
    (a b : upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
    (i : Fin 3) :
    (a * b).1 i i = a.1 i i * b.1 i i :=
  mul_apply_diag_of_isUpperTriangular a.2 b.2 i

private lemma triTwo_mul_bot
    (x y : upperTriangularSubalgebra ℤ (Fin 2) ℤ) :
    (x * y).1 ⊥ ⊥ = x.1 ⊥ ⊥ * y.1 ⊥ ⊥ :=
  mul_apply_diag_of_isUpperTriangular x.2 y.2 ⊥

private def innerTriThreeDeriv :
    TauCeti.BimoduleDerivation ℤ
      (upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
      (upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ)) where
  toLinearMap :=
    let m₀ := triSingle ℤ (by decide : (0 : Fin 3) ≤ 1)
      (1 : upperTriangularSubalgebra ℤ (Fin 2) ℤ)
    { toFun := fun a ↦ a * m₀ - m₀ * a
      map_add' := fun a b ↦ by simp only [add_mul, mul_add]; abel
      map_smul' := fun c a ↦ by simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]; rfl }
  map_one_eq_zero' := by simp
  leibniz' := fun a b ↦ by
    change (a * b) * _ - _ * (a * b) =
      a * (b * _ - _ * b) + (a * _ - _ * a) * b
    noncomm_ring

private def shiftAntideriv :
    JordanBimoduleDerivation ℤ
      (upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
      IntDiagShiftBimodule where
  toLinearMap :=
    { toFun := fun a ↦ ⟨topLeftAlgHom ℤ (Fin 2) ℤ (a.1 0 1)⟩
      map_add' := fun a b ↦ by
        ext
        change topLeftAlgHom ℤ (Fin 2) ℤ (a.1 0 1 + b.1 0 1) =
          topLeftAlgHom ℤ (Fin 2) ℤ (a.1 0 1) + topLeftAlgHom ℤ (Fin 2) ℤ (b.1 0 1)
        exact map_add _ _ _
      map_smul' := fun c a ↦ by
        ext
        change topLeftAlgHom ℤ (Fin 2) ℤ (c • a.1 0 1) =
          c * topLeftAlgHom ℤ (Fin 2) ℤ (a.1 0 1)
        rw [map_smul, smul_eq_mul] }
  map_sq' := fun a ↦ by
    ext
    change topLeftAlgHom ℤ (Fin 2) ℤ ((a * a).1 0 1) = _
    rw [triThree_mul_apply_zero_one a a, map_add, map_mul, map_mul]
    simp only [IntDiagShiftBimodule.add_val, IntDiagShiftBimodule.smul_val,
      IntDiagShiftBimodule.op_smul_val, LinearMap.coe_mk, AddHom.coe_mk, topLeftAlgHom_apply]
    ring
  map_mul_mul_self' := fun a b ↦ by
    ext
    change topLeftAlgHom ℤ (Fin 2) ℤ (((a * b) * a).1 0 1) = _
    rw [triThree_mul_apply_zero_one (a * b) a, triThree_mul_apply_zero_one a b,
      triThree_mul_apply_diag a b 0]
    simp only [IntDiagShiftBimodule.add_val, IntDiagShiftBimodule.smul_val,
      IntDiagShiftBimodule.op_smul_val, LinearMap.coe_mk, AddHom.coe_mk,
      triThree_mul_apply_diag, add_mul, map_add, map_mul, topLeftAlgHom_apply, triTwo_mul_bot]
    ring

private def prodJordanDeriv :
    JordanBimoduleDerivation ℤ
      (upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
      (upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ) ×
        IntDiagShiftBimodule) where
  toLinearMap :=
    { toFun := fun a ↦ (innerTriThreeDeriv a, shiftAntideriv a)
      map_add' := fun a b ↦ Prod.ext (map_add _ a b) (map_add _ a b)
      map_smul' := fun c a ↦
        Prod.ext (innerTriThreeDeriv.map_smul c a) (map_smul shiftAntideriv c a) }
  map_sq' := fun a ↦ Prod.ext
    ((JordanBimoduleDerivation.ofBimoduleDerivation innerTriThreeDeriv).map_sq a)
    (shiftAntideriv.map_sq a)
  map_mul_mul_self' := fun a b ↦ Prod.ext
    ((JordanBimoduleDerivation.ofBimoduleDerivation
      innerTriThreeDeriv).map_mul_mul_self a b)
    (shiftAntideriv.map_mul_mul_self a b)

private lemma innerTriThreeDeriv_diagIdem_zero :
    let R := upperTriangularSubalgebra ℤ (Fin 2) ℤ
    innerTriThreeDeriv (diagIdem ℤ R 0) =
      triSingle ℤ (by decide : (0 : Fin 3) ≤ 1) (1 : R) := by
  let R := upperTriangularSubalgebra ℤ (Fin 2) ℤ
  change diagIdem ℤ R 0 * triSingle ℤ (by decide : (0 : Fin 3) ≤ 1) (1 : R) -
    triSingle ℤ (by decide : (0 : Fin 3) ≤ 1) (1 : R) * diagIdem ℤ R 0 = _
  rw [diagIdem_mul_triSingle_same,
    triSingle_mul_diagIdem_of_ne _ (by decide : (1 : Fin 3) ≠ 0), sub_zero]

private lemma prod_shift_snd_val_add
    (x y : upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ) ×
      IntDiagShiftBimodule) :
    (x + y).2.val = x.2.val + y.2.val := rfl

private lemma prod_shift_snd_val_zero :
    ((0 : upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ) ×
      IntDiagShiftBimodule)).2.val = 0 := rfl

private lemma theorem_three_split_nonzero
    (d₁ : TauCeti.BimoduleDerivation ℤ
      (triZeroSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
      (upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ) ×
        IntDiagShiftBimodule))
    (d₂ : BimoduleAntiderivation ℤ
      (triZeroSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ))
      (upperTriangularSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ) ×
        IntDiagShiftBimodule))
    (hsum : ∀ a : triZeroSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ),
      prodJordanDeriv a.1 = d₁ a + d₂ a)
    (hdiagPhi : ∀ a : triZeroSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ),
      a.1 ∈ diagPhiSubalgebra ℤ (Fin 3) (upperTriangularSubalgebra ℤ (Fin 2) ℤ) → d₂ a = 0) :
    (∃ a, d₁ a ≠ 0) ∧ (∃ a, d₂ a ≠ 0) := by
  let R := upperTriangularSubalgebra ℤ (Fin 2) ℤ
  let A := upperTriangularSubalgebra ℤ (Fin 3) R
  let e0 : triZeroSubalgebra ℤ (Fin 3) R :=
    ⟨diagIdem ℤ R 0, diagPhiSubalgebra_le_triZeroSubalgebra (diagIdem_mem_diagPhiSubalgebra 0)⟩
  let s01 : triZeroSubalgebra ℤ (Fin 3) R :=
    ⟨triSingle ℤ (by decide : (0 : Fin 3) ≤ 1) (1 : R),
      triSingle_mem_triZeroSubalgebra_of_lt (by decide : (0 : Fin 3) < 1) 1⟩
  have hd1 : ∃ a, d₁ a ≠ 0 := by
    by_contra hd1_0
    have hd1_all : ∀ a, d₁ a = 0 := fun a ↦ by by_contra ha; exact hd1_0 ⟨a, ha⟩
    have heq := hsum e0
    rw [hd1_all e0, hdiagPhi e0 (diagIdem_mem_diagPhiSubalgebra 0), zero_add] at heq
    have h01 := congrArg (fun v : A × IntDiagShiftBimodule ↦ (v.1.1 0 1).1 0 0) heq
    change ((innerTriThreeDeriv (diagIdem ℤ R 0)).1 0 1).1 0 0 = 0 at h01
    rw [innerTriThreeDeriv_diagIdem_zero] at h01
    change (single (0 : Fin 3) (1 : Fin 3) (1 : R) 0 1).1 0 0 = 0 at h01
    rw [single_apply_same, Subalgebra.coe_one, Matrix.one_apply_eq] at h01
    exact one_ne_zero h01
  have hd2 : ∃ a, d₂ a ≠ 0 := by
    by_contra hd2_0
    have hd2_all : ∀ a, d₂ a = 0 := fun a ↦ by by_contra ha; exact hd2_0 ⟨a, ha⟩
    have hs_mul : e0 * s01 = s01 := Subtype.ext <| by
      change diagIdem ℤ R 0 * triSingle ℤ (by decide : (0 : Fin 3) ≤ 1) (1 : R) = _
      exact diagIdem_mul_triSingle_same (by decide : (0 : Fin 3) ≤ 1) 1
    have hleib := d₁.leibniz e0 s01
    rw [hs_mul] at hleib
    have hleib_snd := congrArg (fun v : A × IntDiagShiftBimodule ↦ v.2.val) hleib
    have hsmul1 : (e0 • d₁ s01).2.val = 0 := by
      change ((e0 : A) • (d₁ s01).2).val = 0
      rw [IntDiagShiftBimodule.smul_val]
      have h11 : (e0 : A).1 1 1 = 0 := by
        change single (0 : Fin 3) (0 : Fin 3) (1 : R) 1 1 = 0
        exact single_apply_of_ne 0 0 (1 : R) 1 1 (by decide)
      rw [h11, Subalgebra.coe_zero, Matrix.zero_apply, zero_mul]
    have hsmul2 : (MulOpposite.op s01 • d₁ e0).2.val = 0 := by
      change (MulOpposite.op (s01 : A) • (d₁ e0).2).val = 0
      rw [IntDiagShiftBimodule.op_smul_val]
      have h00 : (s01 : A).1 0 0 = 0 := by
        change single (0 : Fin 3) (1 : Fin 3) (1 : R) 0 0 = 0
        exact single_apply_of_ne 0 1 (1 : R) 0 0 (by decide)
      rw [h00, Subalgebra.coe_zero, Matrix.zero_apply, zero_mul]
    have hd1_s01 : (d₁ s01).2.val = 0 := by
      rw [prod_shift_snd_val_add, hsmul1, hsmul2, add_zero] at hleib_snd
      exact hleib_snd
    have heq := congrArg (fun v : A × IntDiagShiftBimodule ↦ v.2.val) (hsum s01)
    rw [hd2_all s01, prod_shift_snd_val_add, hd1_s01, prod_shift_snd_val_zero, add_zero] at heq
    have hsval : (prodJordanDeriv s01.1).2.val = 1 := by
      change topLeftAlgHom ℤ (Fin 2) ℤ (single (0 : Fin 3) (1 : Fin 3) (1 : R) 0 1) = 1
      rw [single_apply_same, map_one]
    rw [hsval] at heq
    exact one_ne_zero heq
  exact ⟨hd1, hd2⟩

/-- Joint intended-domain non-vacuity witness for Jordan bimodule derivation splitting on
`T_3(T_2(ℤ))`: `T_2(ℤ)` is noncommutative, `[S_3(T_2(ℤ)), S_3(T_2(ℤ))] ≠ ⊥`, and there exist a
`T_3(T_2(ℤ))`-bimodule `M` and a nontrivial Jordan derivation `d : T_3(T_2(ℤ)) → M` such that
every splitting pair `(d₁, d₂)` agreeing with `d` on `T_3^0(T_2(ℤ))` with `d₂` vanishing on
`\mathrm{Diag}(\mathbb{Z})` and `[S_3(T_2(ℤ)), S_3(T_2(ℤ))]` has both `d₁` and `d₂` nonzero. -/
theorem theorem_three_noncomm_witness :
    let R := upperTriangularSubalgebra ℤ (Fin 2) ℤ
    let A := upperTriangularSubalgebra ℤ (Fin 3) R
    (∃ r₁ r₂ : R, r₁ * r₂ ≠ r₂ * r₁) ∧
      3 ≤ Fintype.card (Fin 3) ∧
      strictUpperCommutatorSubmodule ℤ (Fin 3) R ≠ ⊥ ∧
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Module A M)
        (_ : Module Aᵐᵒᵖ M) (_ : SMulCommClass A Aᵐᵒᵖ M) (_ : IsScalarTower ℤ A M)
        (_ : IsScalarTower ℤ Aᵐᵒᵖ M) (d : JordanBimoduleDerivation ℤ A M),
        (∃ a, d a ≠ 0) ∧
        ∀ (d₁ : TauCeti.BimoduleDerivation ℤ (triZeroSubalgebra ℤ (Fin 3) R) M)
          (d₂ : BimoduleAntiderivation ℤ (triZeroSubalgebra ℤ (Fin 3) R) M),
          (∀ a : triZeroSubalgebra ℤ (Fin 3) R, d a.1 = d₁ a + d₂ a) →
          (∀ a : triZeroSubalgebra ℤ (Fin 3) R, a.1 ∈ diagPhiSubalgebra ℤ (Fin 3) R →
            d₂ a = 0) →
          (∀ x ∈ strictUpperCommutatorSubmodule ℤ (Fin 3) R, d₂ x = 0) →
          (∃ a, d₁ a ≠ 0) ∧ (∃ a, d₂ a ≠ 0) := by
  let R := upperTriangularSubalgebra ℤ (Fin 2) ℤ
  let A := upperTriangularSubalgebra ℤ (Fin 3) R
  have hr : ∃ r₁ r₂ : R, r₁ * r₂ ≠ r₂ * r₁ := by
    refine ⟨diagIdem ℤ ℤ (0 : Fin 2), triSingle ℤ (by decide : (0 : Fin 2) ≤ 1) 1, fun h ↦ ?_⟩
    rw [diagIdem_mul_triSingle_same, triSingle_mul_diagIdem_of_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      at h
    have h01 := congr_fun (congr_fun (congrArg Subtype.val h) 0) 1
    simp at h01
  have hcomm_ne : strictUpperCommutatorSubmodule ℤ (Fin 3) R ≠ ⊥ :=
    strictUpperCommutatorSubmodule_ne_bot (by decide : 3 ≤ Fintype.card (Fin 3))
  refine ⟨hr, by decide, hcomm_ne,
    A × IntDiagShiftBimodule, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, prodJordanDeriv, ?_, ?_⟩
  · refine ⟨diagIdem ℤ R 0, fun h0 ↦ ?_⟩
    have hval := congrArg (fun v : A × IntDiagShiftBimodule ↦ (v.1.1 0 1).1 0 0) h0
    change ((innerTriThreeDeriv (diagIdem ℤ R 0)).1 0 1).1 0 0 = 0 at hval
    rw [innerTriThreeDeriv_diagIdem_zero] at hval
    change (single (0 : Fin 3) (1 : Fin 3) (1 : R) 0 1).1 0 0 = 0 at hval
    rw [single_apply_same, Subalgebra.coe_one, Matrix.one_apply_eq] at hval
    exact one_ne_zero hval
  · exact fun d₁ d₂ hsum hdiagPhi _ ↦ theorem_three_split_nonzero d₁ d₂ hsum hdiagPhi

end Theorem3NonVacuity

/-! ### 4. Formal errata disproofs (`README.md#formalization-notes`) -/

section ErrataDisproofs

private def entrywiseMapTri {Φ R : Type*} [CommRing Φ] [Ring R] [Algebra Φ R]
    (σ : R →+* R) (A : upperTriangularSubalgebra Φ (Fin 2) R) :
    upperTriangularSubalgebra Φ (Fin 2) R :=
  ⟨of (fun i j ↦ σ (A.1 i j)), fun {i j} hij ↦ by
    change σ (A.1 i j) = 0
    rw [A.2 hij, map_zero]⟩

private lemma entrywiseMapTri_mul {Φ R : Type*} [CommRing Φ] [Ring R] [Algebra Φ R]
    (σ : R →+* R) (A B : upperTriangularSubalgebra Φ (Fin 2) R) :
    entrywiseMapTri σ (A * B) = entrywiseMapTri σ A * entrywiseMapTri σ B := by
  ext i j
  change σ ((A.1 * B.1) i j) = (of (fun a b ↦ σ (A.1 a b)) * of (fun a b ↦ σ (B.1 a b))) i j
  simp only [Matrix.mul_apply, of_apply, map_sum, map_mul]

private def entrywiseJordanRingHom {Φ R : Type*} [CommRing Φ] [Ring R] [Algebra Φ R]
    (σ : R →+* R) :
    NonUnitalJordanRingHom (upperTriangularSubalgebra Φ (Fin 2) R)
      (upperTriangularSubalgebra Φ (Fin 2) R) where
  toFun := entrywiseMapTri σ
  map_zero' := by ext i j; change σ 0 = 0; exact map_zero σ
  map_add' A B := by ext i j; change σ (A.1 i j + B.1 i j) = σ (A.1 i j) + σ (B.1 i j); simp
  map_sq' A := entrywiseMapTri_mul σ A A
  map_mul_mul_self' A B := by
    rw [entrywiseMapTri_mul σ (A * B) A, entrywiseMapTri_mul σ A B]

private lemma additive_not_standard_nor_decomposable_of_aut {Φ : Type*} [CommRing Φ]
    (σ : Φ →+* Φ) (c : Φ) (hc : σ c ≠ c) :
    (¬ ∃ χ : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ (Fin 2) Φ) →ₙₐ[Φ]
          upperTriangularSubalgebra Φ (Fin 2) Φ,
      ∀ a : triZeroSubalgebra Φ (Fin 2) Φ,
        χ (symmDiagMap Φ _ a) = entrywiseJordanRingHom (Φ := Φ) σ a.1) ∧
    (¬ ∃ (ψ₁ : triZeroSubalgebra Φ (Fin 2) Φ →ₙₐ[Φ] upperTriangularSubalgebra Φ (Fin 2) Φ)
         (ψ₂ : triZeroSubalgebra Φ (Fin 2) Φ →ₙₐ[Φ]
           (upperTriangularSubalgebra Φ (Fin 2) Φ)ᵐᵒᵖ),
      (∀ a : triZeroSubalgebra Φ (Fin 2) Φ, a.1 ∈ diagPhiSubalgebra Φ (Fin 2) Φ →
        entrywiseJordanRingHom (Φ := Φ) σ a.1 = ψ₁ a ∧
          entrywiseJordanRingHom (Φ := Φ) σ a.1 = MulOpposite.unop (ψ₂ a)) ∧
      (∀ a b : triZeroSubalgebra Φ (Fin 2) Φ,
        a.1 ∈ strictUpperIdeal Φ (Fin 2) Φ → b.1 ∈ strictUpperIdeal Φ (Fin 2) Φ →
        ψ₁ a * MulOpposite.unop (ψ₂ b) = 0 ∧ MulOpposite.unop (ψ₂ b) * ψ₁ a = 0) ∧
      (∀ a : triZeroSubalgebra Φ (Fin 2) Φ, a.1 ∈ strictUpperIdeal Φ (Fin 2) Φ →
        entrywiseJordanRingHom (Φ := Φ) σ a.1 = ψ₁ a + MulOpposite.unop (ψ₂ a))) := by
  let A := upperTriangularSubalgebra Φ (Fin 2) Φ
  let φ := entrywiseJordanRingHom (Φ := Φ) σ
  have h1 : φ (1 : A) = 1 := by
    ext i j
    change σ ((1 : Matrix (Fin 2) (Fin 2) Φ) i j) = (1 : Matrix (Fin 2) (Fin 2) Φ) i j
    fin_cases i <;> fin_cases j <;> simp
  have hcmul : φ (c • (1 : A)) = (σ c) • (1 : A) := by
    ext i j
    change σ (c * (1 : Matrix (Fin 2) (Fin 2) Φ) i j) = σ c * (1 : Matrix (Fin 2) (Fin 2) Φ) i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_⟩
  · rintro ⟨χ, hχ⟩
    have hlhs : χ (symmDiagMap Φ _ (c • (1 : triZeroSubalgebra Φ (Fin 2) Φ))) = c • (1 : A) := by
      rw [map_smul, map_smul, hχ 1, Subalgebra.coe_one, h1]
    rw [hχ (c • 1), Subalgebra.coe_smul, Subalgebra.coe_one, hcmul] at hlhs
    have h00 := congrArg (fun M : A ↦ M.1 0 0) hlhs
    change σ c * (1 : Matrix (Fin 2) (Fin 2) Φ) 0 0 = c * (1 : Matrix (Fin 2) (Fin 2) Φ) 0 0 at h00
    simp only [Matrix.one_apply_eq, mul_one] at h00
    exact hc h00
  · rintro ⟨ψ₁, ψ₂, hi, _, _⟩
    have hdiag1 : (1 : triZeroSubalgebra Φ (Fin 2) Φ).1 ∈ diagPhiSubalgebra Φ (Fin 2) Φ :=
      (diagPhiSubalgebra Φ (Fin 2) Φ).one_mem
    have hdiagc : (c • (1 : triZeroSubalgebra Φ (Fin 2) Φ)).1 ∈ diagPhiSubalgebra Φ (Fin 2) Φ :=
      SMulMemClass.smul_mem c hdiag1
    have hlhs : ψ₁ (c • 1) = c • (1 : A) := by
      rw [map_smul, ← (hi 1 hdiag1).1, Subalgebra.coe_one, h1]
    rw [← (hi (c • 1) hdiagc).1, Subalgebra.coe_smul, Subalgebra.coe_one, hcmul] at hlhs
    have h00 := congrArg (fun M : A ↦ M.1 0 0) hlhs
    change σ c * (1 : Matrix (Fin 2) (Fin 2) Φ) 0 0 = c * (1 : Matrix (Fin 2) (Fin 2) Φ) 0 0 at h00
    simp only [Matrix.one_apply_eq, mul_one] at h00
    exact hc h00

/-- Characteristic-`2` disproof showing that over `Φ = ZMod 2 × ZMod 2` (which has `CharP Φ 2`),
an additive Jordan ring homomorphism `NonUnitalJordanRingHom` on `T_2(Φ)` preserving `x * x` and
`x * y * x` without `Φ`-linearity need not be `Φ`-linearly standard or admit a `Φ`-linear
homomorphism-antihomomorphism decomposition on `T_2^0(Φ)`. -/
theorem errata_char_two_additive_jordanRingHom_not_standard_nor_decomposable :
    CharP (ZMod 2 × ZMod 2) 2 ∧
      ∃ φ : NonUnitalJordanRingHom
          (upperTriangularSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2))
          (upperTriangularSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2)),
        (¬ ∃ χ : symmetricDiagSubalgebra (ZMod 2 × ZMod 2)
              (triZeroSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2)) →ₙₐ[ZMod 2 × ZMod 2]
              upperTriangularSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2),
          ∀ a : triZeroSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2),
            χ (symmDiagMap (ZMod 2 × ZMod 2) _ a) = φ a.1) ∧
        (¬ ∃ (ψ₁ : triZeroSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2) →ₙₐ[
                ZMod 2 × ZMod 2]
                upperTriangularSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2))
             (ψ₂ : triZeroSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2) →ₙₐ[
                ZMod 2 × ZMod 2]
                (upperTriangularSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2))ᵐᵒᵖ),
          (∀ a : triZeroSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2),
            a.1 ∈ diagPhiSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2) →
            φ a.1 = ψ₁ a ∧ φ a.1 = MulOpposite.unop (ψ₂ a)) ∧
          (∀ a b : triZeroSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2),
            a.1 ∈ strictUpperIdeal (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2) →
            b.1 ∈ strictUpperIdeal (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2) →
            ψ₁ a * MulOpposite.unop (ψ₂ b) = 0 ∧ MulOpposite.unop (ψ₂ b) * ψ₁ a = 0) ∧
          (∀ a : triZeroSubalgebra (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2),
            a.1 ∈ strictUpperIdeal (ZMod 2 × ZMod 2) (Fin 2) (ZMod 2 × ZMod 2) →
            φ a.1 = ψ₁ a + MulOpposite.unop (ψ₂ a))) := by
  let Φ := ZMod 2 × ZMod 2
  have hchar : CharP Φ 2 := ⟨fun n ↦ by
    rw [Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_zero, Prod.snd_zero,
      ZMod.natCast_eq_zero_iff]
    simp⟩
  let σ : Φ →+* Φ :=
    { toFun := Prod.swap
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hc : σ ((1 : ZMod 2), (0 : ZMod 2)) ≠ ((1 : ZMod 2), (0 : ZMod 2)) := by
    intro h
    have hfst := congrArg Prod.fst h
    exact (by decide : (0 : ZMod 2) ≠ 1) hfst
  exact ⟨hchar, entrywiseJordanRingHom σ, additive_not_standard_nor_decomposable_of_aut σ _ hc⟩

/-- Characteristic-`0` disproof showing that over `Φ = GaussianInt` (which has `CharZero Φ`), an
additive Jordan ring homomorphism `NonUnitalJordanRingHom` on `T_2(ℤ[i])` preserving `x * x` and
`x * y * x` without `Φ`-linearity need not be `Φ`-linearly standard or admit a `Φ`-linear
homomorphism-antihomomorphism decomposition on `T_2^0(ℤ[i])`. -/
theorem errata_char_zero_additive_jordanRingHom_not_standard_nor_decomposable :
    CharZero GaussianInt ∧
      ∃ φ : NonUnitalJordanRingHom
          (upperTriangularSubalgebra GaussianInt (Fin 2) GaussianInt)
          (upperTriangularSubalgebra GaussianInt (Fin 2) GaussianInt),
        (¬ ∃ χ : symmetricDiagSubalgebra GaussianInt
              (triZeroSubalgebra GaussianInt (Fin 2) GaussianInt) →ₙₐ[GaussianInt]
              upperTriangularSubalgebra GaussianInt (Fin 2) GaussianInt,
          ∀ a : triZeroSubalgebra GaussianInt (Fin 2) GaussianInt,
            χ (symmDiagMap GaussianInt _ a) = φ a.1) ∧
        (¬ ∃ (ψ₁ : triZeroSubalgebra GaussianInt (Fin 2) GaussianInt →ₙₐ[GaussianInt]
                upperTriangularSubalgebra GaussianInt (Fin 2) GaussianInt)
             (ψ₂ : triZeroSubalgebra GaussianInt (Fin 2) GaussianInt →ₙₐ[GaussianInt]
                (upperTriangularSubalgebra GaussianInt (Fin 2) GaussianInt)ᵐᵒᵖ),
          (∀ a : triZeroSubalgebra GaussianInt (Fin 2) GaussianInt,
            a.1 ∈ diagPhiSubalgebra GaussianInt (Fin 2) GaussianInt →
            φ a.1 = ψ₁ a ∧ φ a.1 = MulOpposite.unop (ψ₂ a)) ∧
          (∀ a b : triZeroSubalgebra GaussianInt (Fin 2) GaussianInt,
            a.1 ∈ strictUpperIdeal GaussianInt (Fin 2) GaussianInt →
            b.1 ∈ strictUpperIdeal GaussianInt (Fin 2) GaussianInt →
            ψ₁ a * MulOpposite.unop (ψ₂ b) = 0 ∧ MulOpposite.unop (ψ₂ b) * ψ₁ a = 0) ∧
          (∀ a : triZeroSubalgebra GaussianInt (Fin 2) GaussianInt,
            a.1 ∈ strictUpperIdeal GaussianInt (Fin 2) GaussianInt →
            φ a.1 = ψ₁ a + MulOpposite.unop (ψ₂ a))) := by
  let σ : GaussianInt →+* GaussianInt :=
    { toFun := star
      map_one' := star_one _
      map_mul' := fun x y ↦ by rw [star_mul, mul_comm]
      map_zero' := star_zero _
      map_add' := star_add }
  have hc : σ ⟨0, 1⟩ ≠ ⟨0, 1⟩ := by
    intro h
    have him := congrArg Zsqrtd.im h
    change (-1 : ℤ) = 1 at him
    omega
  exact ⟨inferInstance, entrywiseJordanRingHom σ,
    additive_not_standard_nor_decomposable_of_aut σ ⟨0, 1⟩ hc⟩

/-- Whenever `n` is nonempty and `R` is nontrivial, the left factor subalgebra
`Papers.arxiv_2509_17090.leftFactorSubalgebra Φ n R` is unital (`1 ≠ 0`) whereas `S_n(R)` is
nilpotent, so no ring isomorphism
`leftFactorSubalgebra Φ n R ≃+* strictUpperNonUnitalSubalgebra Φ n R` exists. -/
theorem errata_leftFactorSubalgebra_not_ringEquiv_strictUpper
    {Φ n R : Type*} [CommRing Φ] [Fintype n] [Nonempty n] [LinearOrder n]
    [Ring R] [Nontrivial R] [Algebra Φ R] :
    IsEmpty (leftFactorSubalgebra Φ n R ≃+* strictUpperNonUnitalSubalgebra Φ n R) := by
  refine ⟨fun e ↦ ?_⟩
  let x : strictUpperNonUnitalSubalgebra Φ n R := e 1
  have hx_pow : ∀ k : ℕ, 1 ≤ k → (x.1 : upperTriangularSubalgebra Φ n R) ^ k = x.1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [pow_one]
    | succ k _ ih =>
      have hmul : x * x = x := by
        change e 1 * e 1 = e 1
        rw [← map_mul, mul_one]
      have hmul' : (x.1 : upperTriangularSubalgebra Φ n R) * x.1 = x.1 :=
        congrArg Subtype.val hmul
      rw [pow_succ, ih, hmul']
  have hzero : x = 0 := Subtype.ext <| by
    rw [← hx_pow (Fintype.card n) Fintype.card_pos]
    exact pow_card_eq_zero_of_mem_strictUpperIdeal (mem_strictUpperIdeal.mpr x.2)
  have h10 : (1 : leftFactorSubalgebra Φ n R) = 0 :=
    e.injective (hzero.trans (map_zero e).symm)
  obtain ⟨i⟩ := ‹Nonempty n›
  have hi := congr_fun (congr_fun
    (congrArg (fun p : leftFactorSubalgebra Φ n R ↦ p.1.1.1.1) h10) i) i
  simp at hi

/-- Whenever `n` is nonempty and `R` is nontrivial, the right factor subalgebra
`Papers.arxiv_2509_17090.rightFactorSubalgebra Φ n R` is unital (`1 ≠ 0`) whereas
`(S_n(R))^{\mathrm{op}}` is nilpotent, so no ring isomorphism
`rightFactorSubalgebra Φ n R ≃+* (strictUpperNonUnitalSubalgebra Φ n R)ᵐᵒᵖ` exists. -/
theorem errata_rightFactorSubalgebra_not_ringEquiv_strictUpperOp
    {Φ n R : Type*} [CommRing Φ] [Fintype n] [Nonempty n] [LinearOrder n]
    [Ring R] [Nontrivial R] [Algebra Φ R] :
    IsEmpty (rightFactorSubalgebra Φ n R ≃+* (strictUpperNonUnitalSubalgebra Φ n R)ᵐᵒᵖ) := by
  refine ⟨fun e ↦ ?_⟩
  let x : strictUpperNonUnitalSubalgebra Φ n R := MulOpposite.unop (e 1)
  have hx_pow : ∀ k : ℕ, 1 ≤ k → (x.1 : upperTriangularSubalgebra Φ n R) ^ k = x.1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [pow_one]
    | succ k _ ih =>
      have hmul : x * x = x := by
        change MulOpposite.unop (e 1) * MulOpposite.unop (e 1) = MulOpposite.unop (e 1)
        rw [← MulOpposite.unop_mul, ← map_mul, mul_one]
      have hmul' : (x.1 : upperTriangularSubalgebra Φ n R) * x.1 = x.1 :=
        congrArg Subtype.val hmul
      rw [pow_succ, ih, hmul']
  have hzero : e 1 = 0 := MulOpposite.unop_injective <| Subtype.ext <| by
    change (x.1 : upperTriangularSubalgebra Φ n R) = 0
    rw [← hx_pow (Fintype.card n) Fintype.card_pos]
    exact pow_card_eq_zero_of_mem_strictUpperIdeal (mem_strictUpperIdeal.mpr x.2)
  have h10 : (1 : rightFactorSubalgebra Φ n R) = 0 :=
    e.injective (hzero.trans (map_zero e).symm)
  obtain ⟨i⟩ := ‹Nonempty n›
  have hi := congr_fun (congr_fun
    (congrArg (fun p : rightFactorSubalgebra Φ n R ↦ (MulOpposite.unop p.1.2).1.1) h10) i) i
  simp at hi

/-- Concrete disproof that `Papers.arxiv_2509_17090.leftFactorSubalgebra ℤ (Fin 2) ℤ` is not
ring-isomorphic to `Papers.arxiv_2509_17090.strictUpperNonUnitalSubalgebra ℤ (Fin 2) ℤ`. -/
theorem errata_eq2_not_iso_strictUpperIdeal :
    IsEmpty (leftFactorSubalgebra ℤ (Fin 2) ℤ ≃+* strictUpperNonUnitalSubalgebra ℤ (Fin 2) ℤ) :=
  errata_leftFactorSubalgebra_not_ringEquiv_strictUpper

/-- Concrete disproof that `Papers.arxiv_2509_17090.rightFactorSubalgebra ℤ (Fin 2) ℤ` is not
ring-isomorphic to
`(Papers.arxiv_2509_17090.strictUpperNonUnitalSubalgebra ℤ (Fin 2) ℤ)ᵐᵒᵖ`. -/
theorem errata_eq3_not_iso_strictUpperIdealOp :
    IsEmpty
      (rightFactorSubalgebra ℤ (Fin 2) ℤ ≃+* (strictUpperNonUnitalSubalgebra ℤ (Fin 2) ℤ)ᵐᵒᵖ) :=
  errata_rightFactorSubalgebra_not_ringEquiv_strictUpperOp

end ErrataDisproofs

end Papers.arxiv_2509_17090
