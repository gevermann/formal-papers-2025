module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari Abdou, Bouzid Mosbahi,
   "Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz
   algebras", arXiv:2501.10887, https://arxiv.org/abs/2501.10887. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10887.Algebras

/-!
# Linear-System Algorithms and Inner Biderivations for 4D Right Leibniz Algebras

Specializes the homogeneous structure-constant linear systems for derivations, antiderivations,
and biderivations to the canonical 4-dimensional complex carrier `Alg4 γ` (`basis4 γ`), provides
4×4 matrix builders and parametric equivalence helpers, establishes the Lie-algebra inner
biderivation homomorphism `x ↦ (-R_x, L_x)`, and records concrete counterexamples on `L₁`
for the source inner-biderivation claims and Section 4–5 matrix equation typos.

## Main declarations

- `row4`, `mat4`, `linMat4`,
  `linMat4Pair`: 4×4 matrix builders and linear parameterization helpers.
- `derEq`, `antiDerEq`, `compatEq`,
  `mem_derivationSubmodule_alg4_iff`,
  `mem_antiDerivationSubmodule_alg4_iff`,
  `biderivation_compat_alg4_iff`,
  `finrank_derivation_alg4`, `finrank_antiDerivation_alg4`,
  `finrank_biderivation_alg4`: matrix-system characterizations and rank-nullity
  dimension formulas on `Alg4 γ`.
- `derEquiv4`, `antiDerEquiv4`, `biderEquiv4`,
  `finrank_derivation_of_equiv4`,
  `finrank_antiDerivation_of_equiv4`,
  `finrank_biderivation_of_equiv4`: parametric equivalence and dimension wrappers.
- `leftMulDerivOfLie`,
  `leftMulAntiDerivOfLie`, `innerBiderivationOfLie`,
  `innerBiderivationHomOfLie`: inner biderivation homomorphism on Lie algebras.
- `not_isDerivation_leftMul_L1`, `not_bideriv_compat_right_left_L1`,
  `not_exists_biderivation_toDeriv_eq_rightMul_L1`,
  `paperInnerDerivL1_not_derEq_one_zero`,
  `paperInnerDerivL1_not_derEq_zero_one`,
  `paperInnerAntiDerivL1_not_antiDerEq`,
  `section4_paper_eq_mismatch_L1`,
  `section5_paper_eq_mismatch_L1`: concrete `L₁` counterexamples for the source
  inner-biderivation construction and Section 4–5 index/sign formulas.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 190–208, 331–352, 599–620,
  859–883, 1282–1299): biderivations, inner biderivations, and structure-constant linear systems
  for derivations, antiderivations, and biderivations.

## Formalization notes

- Statement discrepancy in `main.tex` (arXiv:2501.10887, lines
  199–208 and 1282–1299): the map `x ↦ (-ad_x, Ad_x)` gives a right Leibniz homomorphism
  `L → BiDer(L)` on Lie algebras (`innerBiderivationHomOfLie`), whereas on non-Lie right
  Leibniz algebras such as `L₁` neither `±rightMul` nor `±RightLeibnizAlgebra.leftMul` yields a
  biderivation at `e₁` (`not_exists_biderivation_toDeriv_eq_rightMul_L1`,
  `not_bideriv_compat_right_left_L1`), and the explicit `(a₁, a₂)` matrix pair on lines 1285–1297
  fails both the derivation and antiderivation rules (`paperInnerDerivL1_not_derEq_one_zero`,
  `paperInnerDerivL1_not_derEq_zero_one`, `paperInnerAntiDerivL1_not_antiDerEq`).
- Index/sign discrepancy in `main.tex` (arXiv:2501.10887, line
  615): the antiderivation linear-system formula writes `d_{ki} γ^t_{kj} - d_{kj} γ^t_{ik}`
  instead of `d_{kj} γ^t_{ik} - d_{ki} γ^t_{jk}`, failing on `L₁`
  (`section4_paper_eq_mismatch_L1`).
- Index discrepancy in `main.tex` (arXiv:2501.10887, line 880):
  the biderivation compatibility formula omits summation coupling (`γ^t_{ij}` in place of
  `γ^t_{kj}`), failing on genuine biderivations of `L₁` (`section5_paper_eq_mismatch_L1`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

/-! ### 4×4 matrix builders and linear parameterization helpers -/

/-- Constructs a 4-element vector from explicit entries `(x₀, x₁, x₂, x₃)`. -/
@[expose] def row4 {α : Type*} (x0 x1 x2 x3 : α) : Fin 4 → α
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3

@[simp] theorem row4_zero {α : Type*} (x0 x1 x2 x3 : α) : row4 x0 x1 x2 x3 0 = x0 := rfl
@[simp] theorem row4_one {α : Type*} (x0 x1 x2 x3 : α) : row4 x0 x1 x2 x3 1 = x1 := rfl
@[simp] theorem row4_two {α : Type*} (x0 x1 x2 x3 : α) : row4 x0 x1 x2 x3 2 = x2 := rfl
@[simp] theorem row4_three {α : Type*} (x0 x1 x2 x3 : α) : row4 x0 x1 x2 x3 3 = x3 := rfl

/-- Constructs a `4 × 4` complex matrix from four explicit rows. -/
@[expose] def mat4 (r0 r1 r2 r3 : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (row4 r0 r1 r2 r3)

@[simp] theorem mat4_apply (r0 r1 r2 r3 : Fin 4 → ℂ) (i j : Fin 4) :
    mat4 r0 r1 r2 r3 i j = row4 r0 r1 r2 r3 i j := rfl

/-- Equality criterion on `Matrix (Fin 4) (Fin 4) ℂ` avoiding `Fin.mk` proof-term splitting. -/
theorem matrix4_ext {M N : Matrix (Fin 4) (Fin 4) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2) (h03 : M 0 3 = N 0 3)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2) (h13 : M 1 3 = N 1 3)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) (h23 : M 2 3 = N 2 3)
    (h30 : M 3 0 = N 3 0) (h31 : M 3 1 = N 3 1) (h32 : M 3 2 = N 3 2) (h33 : M 3 3 = N 3 3) :
    M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- Bundles a linear parameterization `(Fin d → ℂ) → Matrix (Fin 4) (Fin 4) ℂ` from pointwise
coordinate linearity. -/
@[expose] def linMat4 {d : ℕ} (f : (Fin d → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hadd : ∀ c₁ c₂ : Fin d → ℂ, ∀ i j : Fin 4, f (c₁ + c₂) i j = f c₁ i j + f c₂ i j)
    (hsmul : ∀ (r : ℂ) (c : Fin d → ℂ), ∀ i j : Fin 4, f (r • c) i j = r * f c i j) :
    (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := f
  map_add' c₁ c₂ := by ext i j; exact hadd c₁ c₂ i j
  map_smul' r c := by ext i j; exact hsmul r c i j

@[simp] theorem linMat4_apply {d : ℕ} (f : (Fin d → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hadd : ∀ c₁ c₂ : Fin d → ℂ, ∀ i j : Fin 4, f (c₁ + c₂) i j = f c₁ i j + f c₂ i j)
    (hsmul : ∀ (r : ℂ) (c : Fin d → ℂ), ∀ i j : Fin 4, f (r • c) i j = r * f c i j)
    (c : Fin d → ℂ) :
    linMat4 f hadd hsmul c = f c := rfl

/-- Bundles a linear parameterization `(Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × ...`
from a pair of linear matrix parameterizations. -/
@[expose] def linMat4Pair {d : ℕ}
    (P₁ : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (P₂ : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.prod P₁ P₂

@[simp] theorem linMat4Pair_apply {d : ℕ}
    (P₁ P₂ : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) (c : Fin d → ℂ) :
    linMat4Pair P₁ P₂ c = (P₁ c, P₂ c) := rfl

/-! ### Matrix equations and rank formulas on `Alg4 γ` -/

/-- Matrix derivation condition for structure-constant tensor `γ : Fin 4 → Fin 4 → Fin 4 → ℂ`. -/
@[expose] def derEq (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ i j t : Fin 4,
    (∑ k : Fin 4, γ i j k * M t k) =
      (∑ k : Fin 4, (M k i * γ k j t + M k j * γ i k t))

/-- Definitional expansion of `derEq`. -/
theorem derEq_def (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    derEq γ M ↔
      ∀ i j t : Fin 4,
        (∑ k : Fin 4, γ i j k * M t k) =
          (∑ k : Fin 4, (M k i * γ k j t + M k j * γ i k t)) := Iff.rfl

/-- Matrix antiderivation condition for structure-constant tensor
`γ : Fin 4 → Fin 4 → Fin 4 → ℂ`. -/
@[expose] def antiDerEq (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ i j t : Fin 4,
    (∑ k : Fin 4, γ i j k * M t k) =
      (∑ k : Fin 4, (M k j * γ i k t - M k i * γ j k t))

/-- Definitional expansion of `antiDerEq`. -/
theorem antiDerEq_def (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    antiDerEq γ M ↔
      ∀ i j t : Fin 4,
        (∑ k : Fin 4, γ i j k * M t k) =
          (∑ k : Fin 4, (M k j * γ i k t - M k i * γ j k t)) := Iff.rfl

/-- Matrix biderivation compatibility condition `[d(e_i), e_j] = [D(e_i), e_j]` for `γ`. -/
@[expose] def compatEq (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    Prop :=
  ∀ i j t : Fin 4,
    (∑ k : Fin 4, M₁ k i * γ k j t) = (∑ k : Fin 4, M₂ k i * γ k j t)

/-- Definitional expansion of `compatEq`. -/
theorem compatEq_def (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    compatEq γ M₁ M₂ ↔
      ∀ i j t : Fin 4,
        (∑ k : Fin 4, M₁ k i * γ k j t) = (∑ k : Fin 4, M₂ k i * γ k j t) := Iff.rfl

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i
  fin_cases i <;> assumption

/-- Evaluates `derEq γ M` at explicit indices `(i, j, t)` with the sum expanded over `Fin 4`. -/
theorem derEq_eval {γ : Fin 4 → Fin 4 → Fin 4 → ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h : derEq γ M) (i j t : Fin 4) :
    γ i j 0 * M t 0 + γ i j 1 * M t 1 + γ i j 2 * M t 2 + γ i j 3 * M t 3 =
      (M 0 i * γ 0 j t + M 0 j * γ i 0 t) + (M 1 i * γ 1 j t + M 1 j * γ i 1 t) +
      (M 2 i * γ 2 j t + M 2 j * γ i 2 t) + (M 3 i * γ 3 j t + M 3 j * γ i 3 t) := by
  simpa [Fin.sum_univ_four, add_assoc] using h i j t

/-- Evaluates `antiDerEq γ M` at explicit indices `(i, j, t)` with the sum expanded over
`Fin 4`. -/
theorem antiDerEq_eval {γ : Fin 4 → Fin 4 → Fin 4 → ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h : antiDerEq γ M) (i j t : Fin 4) :
    γ i j 0 * M t 0 + γ i j 1 * M t 1 + γ i j 2 * M t 2 + γ i j 3 * M t 3 =
      (M 0 j * γ i 0 t - M 0 i * γ j 0 t) + (M 1 j * γ i 1 t - M 1 i * γ j 1 t) +
      (M 2 j * γ i 2 t - M 2 i * γ j 2 t) + (M 3 j * γ i 3 t - M 3 i * γ j 3 t) := by
  have h0 := h i j t
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h0
  simpa only [add_assoc] using h0

/-- Evaluates `compatEq γ M₁ M₂` at explicit indices `(i, j, t)` with the sum expanded over
`Fin 4`. -/
theorem compatEq_eval {γ : Fin 4 → Fin 4 → Fin 4 → ℂ} {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h : compatEq γ M₁ M₂) (i j t : Fin 4) :
    M₁ 0 i * γ 0 j t + M₁ 1 i * γ 1 j t + M₁ 2 i * γ 2 j t + M₁ 3 i * γ 3 j t =
      M₂ 0 i * γ 0 j t + M₂ 1 i * γ 1 j t + M₂ 2 i * γ 2 j t + M₂ 3 i * γ 3 j t := by
  simpa [Fin.sum_univ_four, add_assoc] using h i j t

/-- Canonical `Fin 4` triple reduction for proving `derEq γ M` using numerals `0, 1, 2, 3`. -/
theorem derEq_of_fin4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ i j t : Fin 4,
      γ i j 0 * M t 0 + γ i j 1 * M t 1 + γ i j 2 * M t 2 + γ i j 3 * M t 3 =
        (M 0 i * γ 0 j t + M 0 j * γ i 0 t) + (M 1 i * γ 1 j t + M 1 j * γ i 1 t) +
        (M 2 i * γ 2 j t + M 2 j * γ i 2 t) + (M 3 i * γ 3 j t + M 3 j * γ i 3 t)) :
    derEq γ M := fun i j t ↦ by
  simpa [Fin.sum_univ_four, add_assoc] using h i j t

/-- Canonical `Fin 4` triple reduction for proving `antiDerEq γ M` using numerals
`0, 1, 2, 3`. -/
theorem antiDerEq_of_fin4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ i j t : Fin 4,
      γ i j 0 * M t 0 + γ i j 1 * M t 1 + γ i j 2 * M t 2 + γ i j 3 * M t 3 =
        (M 0 j * γ i 0 t - M 0 i * γ j 0 t) + (M 1 j * γ i 1 t - M 1 i * γ j 1 t) +
        (M 2 j * γ i 2 t - M 2 i * γ j 2 t) + (M 3 j * γ i 3 t - M 3 i * γ j 3 t)) :
    antiDerEq γ M := fun i j t ↦ by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simpa only [add_assoc] using h i j t

/-- Canonical `Fin 4` triple reduction for proving `compatEq γ M₁ M₂` using numerals
`0, 1, 2, 3`. -/
theorem compatEq_of_fin4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ i j t : Fin 4,
      M₁ 0 i * γ 0 j t + M₁ 1 i * γ 1 j t + M₁ 2 i * γ 2 j t + M₁ 3 i * γ 3 j t =
        M₂ 0 i * γ 0 j t + M₂ 1 i * γ 1 j t + M₂ 2 i * γ 2 j t + M₂ 3 i * γ 3 j t) :
    compatEq γ M₁ M₂ := fun i j t ↦ by
  simpa [Fin.sum_univ_four, add_assoc] using h i j t

/-- Expands a universal statement over `Fin 4 × Fin 4 × Fin 4` into concrete numerals
`0, 1, 2, 3`. -/
theorem forall_fin4_triple {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (h000 : P 0 0 0) (h001 : P 0 0 1) (h002 : P 0 0 2) (h003 : P 0 0 3)
    (h010 : P 0 1 0) (h011 : P 0 1 1) (h012 : P 0 1 2) (h013 : P 0 1 3)
    (h020 : P 0 2 0) (h021 : P 0 2 1) (h022 : P 0 2 2) (h023 : P 0 2 3)
    (h030 : P 0 3 0) (h031 : P 0 3 1) (h032 : P 0 3 2) (h033 : P 0 3 3)
    (h100 : P 1 0 0) (h101 : P 1 0 1) (h102 : P 1 0 2) (h103 : P 1 0 3)
    (h110 : P 1 1 0) (h111 : P 1 1 1) (h112 : P 1 1 2) (h113 : P 1 1 3)
    (h120 : P 1 2 0) (h121 : P 1 2 1) (h122 : P 1 2 2) (h123 : P 1 2 3)
    (h130 : P 1 3 0) (h131 : P 1 3 1) (h132 : P 1 3 2) (h133 : P 1 3 3)
    (h200 : P 2 0 0) (h201 : P 2 0 1) (h202 : P 2 0 2) (h203 : P 2 0 3)
    (h210 : P 2 1 0) (h211 : P 2 1 1) (h212 : P 2 1 2) (h213 : P 2 1 3)
    (h220 : P 2 2 0) (h221 : P 2 2 1) (h222 : P 2 2 2) (h223 : P 2 2 3)
    (h230 : P 2 3 0) (h231 : P 2 3 1) (h232 : P 2 3 2) (h233 : P 2 3 3)
    (h300 : P 3 0 0) (h301 : P 3 0 1) (h302 : P 3 0 2) (h303 : P 3 0 3)
    (h310 : P 3 1 0) (h311 : P 3 1 1) (h312 : P 3 1 2) (h313 : P 3 1 3)
    (h320 : P 3 2 0) (h321 : P 3 2 1) (h322 : P 3 2 2) (h323 : P 3 2 3)
    (h330 : P 3 3 0) (h331 : P 3 3 1) (h332 : P 3 3 2) (h333 : P 3 3 3) :
    ∀ i j t : Fin 4, P i j t :=
  forall_fin4
    (forall_fin4 (forall_fin4 h000 h001 h002 h003) (forall_fin4 h010 h011 h012 h013)
      (forall_fin4 h020 h021 h022 h023) (forall_fin4 h030 h031 h032 h033))
    (forall_fin4 (forall_fin4 h100 h101 h102 h103) (forall_fin4 h110 h111 h112 h113)
      (forall_fin4 h120 h121 h122 h123) (forall_fin4 h130 h131 h132 h133))
    (forall_fin4 (forall_fin4 h200 h201 h202 h203) (forall_fin4 h210 h211 h212 h213)
      (forall_fin4 h220 h221 h222 h223) (forall_fin4 h230 h231 h232 h233))
    (forall_fin4 (forall_fin4 h300 h301 h302 h303) (forall_fin4 h310 h311 h312 h313)
      (forall_fin4 h320 h321 h322 h323) (forall_fin4 h330 h331 h332 h333))

/-- Matrix characterization of `RightLeibnizDerivation` on `Alg4 γ` in `basis4 γ`. -/
theorem mem_derivationSubmodule_alg4_iff (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)]
    (f : Alg4 γ →ₗ[ℂ] Alg4 γ) :
    f ∈ RightLeibnizDerivation.derivationSubmodule ℂ (Alg4 γ) ↔
      derEq γ (LinearMap.toMatrix (basis4 γ) (basis4 γ) f) := by
  rw [RightLeibnizAlgebra.mem_derivationSubmodule_iff_toMatrix (basis4 γ)]
  simp only [structureConstant_basis4, derEq_def]

/-- Matrix characterization of `RightLeibnizRightSlotAntiDerivation` on `Alg4 γ` in
`basis4 γ`. -/
theorem mem_antiDerivationSubmodule_alg4_iff (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)]
    (f : Alg4 γ →ₗ[ℂ] Alg4 γ) :
    f ∈ RightLeibnizRightSlotAntiDerivation.antiDerivationSubmodule ℂ (Alg4 γ) ↔
      antiDerEq γ (LinearMap.toMatrix (basis4 γ) (basis4 γ) f) := by
  rw [RightLeibnizAlgebra.mem_rightSlotAntiDerivationSubmodule_iff_toMatrix (basis4 γ)]
  simp only [structureConstant_basis4, antiDerEq_def]

/-- Matrix characterization of biderivation compatibility on `Alg4 γ` in `basis4 γ`. -/
theorem biderivation_compat_alg4_iff (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)]
    (f g : Alg4 γ →ₗ[ℂ] Alg4 γ) :
    (∀ x y : Alg4 γ, ⁅f x, y⁆ = ⁅g x, y⁆) ↔
      compatEq γ (LinearMap.toMatrix (basis4 γ) (basis4 γ) f)
        (LinearMap.toMatrix (basis4 γ) (basis4 γ) g) := by
  rw [RightLeibnizAlgebra.leftCompatBiderivation_compat_iff_toMatrix (basis4 γ)]
  simp only [structureConstant_basis4, compatEq_def]

/-- Derivation dimension formula `dim Der(Alg4 γ) = 16 - rank (derivationSystemMatrix (basis4 γ))`.
-/
theorem finrank_derivation_alg4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (Alg4 γ)) =
      16 - (RightLeibnizAlgebra.derivationSystemMatrix (basis4 γ)).rank := by
  simpa using RightLeibnizAlgebra.finrank_derivation_eq_sub_rank (basis4 γ)

/-- Antiderivation dimension formula
`dim AntiDer(Alg4 γ) = 16 - rank (rightSlotAntiDerivationSystemMatrix (basis4 γ))`. -/
theorem finrank_antiDerivation_alg4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ)) =
      16 - (RightLeibnizAlgebra.rightSlotAntiDerivationSystemMatrix (basis4 γ)).rank := by
  simpa using RightLeibnizAlgebra.finrank_rightSlotAntiDerivation_eq_sub_rank (basis4 γ)

/-- Biderivation dimension formula
`dim BiDer(Alg4 γ) = 32 - rank (leftCompatBiderivationSystemMatrix (basis4 γ))`. -/
theorem finrank_biderivation_alg4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (Alg4 γ)) =
      32 - (RightLeibnizAlgebra.leftCompatBiderivationSystemMatrix (basis4 γ)).rank := by
  simpa using RightLeibnizAlgebra.finrank_leftCompatBiderivation_eq_sub_rank (basis4 γ)

/-- Parametric equivalence `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (Alg4 γ)` from a matrix
parameterization satisfying `derEq`. -/
noncomputable def derEquiv4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (P : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (cOf : Matrix (Fin 4) (Fin 4) ℂ → (Fin d → ℂ))
    (hmem : ∀ c : Fin d → ℂ, derEq γ (P c))
    (hleft : ∀ c : Fin d → ℂ, cOf (P c) = c)
    (hright : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, derEq γ M → P (cOf M) = M) :
    (Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (Alg4 γ) :=
  RightLeibnizDerivation.equivFunOfMatrix (basis4 γ) P cOf
    (fun c i j t ↦ by simpa [structureConstant_basis4] using hmem c i j t)
    hleft
    (fun M hM ↦ hright M fun i j t ↦ by simpa [structureConstant_basis4] using hM i j t)

@[simp] theorem derEquiv4_toMatrix (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (P : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (cOf : Matrix (Fin 4) (Fin 4) ℂ → (Fin d → ℂ))
    (hmem hleft hright) (c : Fin d → ℂ) :
    LinearMap.toMatrix (basis4 γ) (basis4 γ)
      ((derEquiv4 γ P cOf hmem hleft hright c : RightLeibnizDerivation ℂ (Alg4 γ)) :
        Alg4 γ →ₗ[ℂ] Alg4 γ) = P c :=
  RightLeibnizDerivation.equivFunOfMatrix_toMatrix (basis4 γ) P cOf _ hleft _ c

/-- Computes `Module.finrank ℂ (RightLeibnizDerivation ℂ (Alg4 γ))` from a parametric equivalence
`derEquiv4`. -/
theorem finrank_derivation_of_equiv4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (e : (Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (Alg4 γ)) :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (Alg4 γ)) = d := by
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Parametric equivalence `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ)`
from a matrix parameterization satisfying `antiDerEq`. -/
noncomputable def antiDerEquiv4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (P : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (cOf : Matrix (Fin 4) (Fin 4) ℂ → (Fin d → ℂ))
    (hmem : ∀ c : Fin d → ℂ, antiDerEq γ (P c))
    (hleft : ∀ c : Fin d → ℂ, cOf (P c) = c)
    (hright : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, antiDerEq γ M → P (cOf M) = M) :
    (Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ) :=
  RightLeibnizRightSlotAntiDerivation.equivFunOfMatrix (basis4 γ) P cOf
    (fun c i j t ↦ by simpa [structureConstant_basis4] using hmem c i j t)
    hleft
    (fun M hM ↦ hright M fun i j t ↦ by simpa [structureConstant_basis4] using hM i j t)

@[simp] theorem antiDerEquiv4_toMatrix (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (P : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (cOf : Matrix (Fin 4) (Fin 4) ℂ → (Fin d → ℂ))
    (hmem hleft hright) (c : Fin d → ℂ) :
    LinearMap.toMatrix (basis4 γ) (basis4 γ)
      ((antiDerEquiv4 γ P cOf hmem hleft hright c :
        RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ)) : Alg4 γ →ₗ[ℂ] Alg4 γ) = P c :=
  RightLeibnizRightSlotAntiDerivation.equivFunOfMatrix_toMatrix (basis4 γ) P cOf _ hleft _ c

/-- Computes `Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ))` from a parametric
equivalence `antiDerEquiv4`. -/
theorem finrank_antiDerivation_of_equiv4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (e : (Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ)) :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ)) = d := by
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Parametric equivalence `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (Alg4 γ)` from
a matrix pair parameterization satisfying `derEq`, `antiDerEq`, and `compatEq`. -/
noncomputable def biderEquiv4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (P : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (cOf : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ → (Fin d → ℂ))
    (hmemDeriv : ∀ c : Fin d → ℂ, derEq γ (P c).1)
    (hmemAnti : ∀ c : Fin d → ℂ, antiDerEq γ (P c).2)
    (hmemCompat : ∀ c : Fin d → ℂ, compatEq γ (P c).1 (P c).2)
    (hleft : ∀ c : Fin d → ℂ, cOf (P c) = c)
    (hright : ∀ p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ,
      derEq γ p.1 → antiDerEq γ p.2 → compatEq γ p.1 p.2 → P (cOf p) = p) :
    (Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (Alg4 γ) :=
  RightLeibnizLeftCompatBiderivation.equivFunOfMatrix (basis4 γ) P cOf
    (fun c i j t ↦ by simpa [structureConstant_basis4] using hmemDeriv c i j t)
    (fun c i j t ↦ by simpa [structureConstant_basis4] using hmemAnti c i j t)
    (fun c i j t ↦ by simpa [structureConstant_basis4] using hmemCompat c i j t)
    hleft
    (fun p h1 h2 h3 ↦ hright p
      (fun i j t ↦ by simpa [structureConstant_basis4] using h1 i j t)
      (fun i j t ↦ by simpa [structureConstant_basis4] using h2 i j t)
      (fun i j t ↦ by simpa [structureConstant_basis4] using h3 i j t))

@[simp] theorem biderEquiv4_toMatrix_fst (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (P : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (cOf : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ → (Fin d → ℂ))
    (hmemDeriv hmemAnti hmemCompat hleft hright) (c : Fin d → ℂ) :
    LinearMap.toMatrix (basis4 γ) (basis4 γ)
      (((biderEquiv4 γ P cOf hmemDeriv hmemAnti hmemCompat hleft hright c).toDeriv :
        RightLeibnizDerivation ℂ (Alg4 γ)) : Alg4 γ →ₗ[ℂ] Alg4 γ) = (P c).1 :=
  RightLeibnizLeftCompatBiderivation.equivFunOfMatrix_toMatrix_fst (basis4 γ) P cOf _ _ _ hleft _
    c

@[simp] theorem biderEquiv4_toMatrix_snd (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (P : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (cOf : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ → (Fin d → ℂ))
    (hmemDeriv hmemAnti hmemCompat hleft hright) (c : Fin d → ℂ) :
    LinearMap.toMatrix (basis4 γ) (basis4 γ)
      (((biderEquiv4 γ P cOf hmemDeriv hmemAnti hmemCompat hleft hright c).toAntiDeriv :
        RightLeibnizRightSlotAntiDerivation ℂ (Alg4 γ)) : Alg4 γ →ₗ[ℂ] Alg4 γ) = (P c).2 :=
  RightLeibnizLeftCompatBiderivation.equivFunOfMatrix_toMatrix_snd (basis4 γ) P cOf _ _ _ hleft _
    c

/-- Computes `Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (Alg4 γ))` from a parametric
equivalence `biderEquiv4`. -/
theorem finrank_biderivation_of_equiv4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {d : ℕ}
    (e : (Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (Alg4 γ)) :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (Alg4 γ)) = d := by
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-! ### Inner biderivations on Lie algebras and `L₁` discrepancy witnesses -/

/-- On a Lie algebra `L`, left multiplication `y ↦ ⁅x, y⁆` is a derivation. -/
@[expose] def leftMulDerivOfLie (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) : RightLeibnizDerivation R L where
  toLinearMap := RightLeibnizAlgebra.leftMul R L x
  leibniz' a b := by
    change ⁅x, ⁅a, b⁆⁆ = ⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆
    rw [leibniz_lie]

@[simp] theorem leftMulDerivOfLie_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : leftMulDerivOfLie R L x y = ⁅x, y⁆ := rfl

/-- On a Lie algebra `L`, left multiplication `y ↦ ⁅x, y⁆` is a right-slot antiderivation. -/
@[expose] def leftMulAntiDerivOfLie (R : Type*) (L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (x : L) : RightLeibnizRightSlotAntiDerivation R L where
  toLinearMap := RightLeibnizAlgebra.leftMul R L x
  antideriv' a b := by
    change ⁅x, ⁅a, b⁆⁆ = ⁅a, ⁅x, b⁆⁆ - ⁅b, ⁅x, a⁆⁆
    rw [leibniz_lie, sub_eq_add_neg, add_comm, ← lie_skew ⁅x, a⁆ b]

@[simp] theorem leftMulAntiDerivOfLie_apply {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (x y : L) : leftMulAntiDerivOfLie R L x y = ⁅x, y⁆ := rfl

/-- On a Lie algebra `L`, `(-rightMul R L x, leftMul R L x)` is a left-compatible biderivation.
-/
@[expose] noncomputable def innerBiderivationOfLie (R : Type*) (L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (x : L) : RightLeibnizLeftCompatBiderivation R L where
  toDeriv := -RightLeibnizAlgebra.rightMulDeriv R L x
  toAntiDeriv := leftMulAntiDerivOfLie R L x
  compat' a b := by
    change ⁅-(RightLeibnizAlgebra.rightMulDeriv R L x) a, b⁆ = ⁅⁅x, a⁆, b⁆
    have ha : -(RightLeibnizAlgebra.rightMulDeriv R L x a) = ⁅x, a⁆ := by
      change -⁅a, x⁆ = ⁅x, a⁆
      rw [lie_skew]
    rw [ha]

@[simp] theorem innerBiderivationOfLie_toDeriv_apply {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (x y : L) : (innerBiderivationOfLie R L x).toDeriv y = ⁅x, y⁆ := by
  change -⁅y, x⁆ = ⁅x, y⁆
  rw [lie_skew]

@[simp] theorem innerBiderivationOfLie_toAntiDeriv_apply {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (x y : L) : (innerBiderivationOfLie R L x).toAntiDeriv y = ⁅x, y⁆ := rfl

/-- On a Lie algebra `L`, `x ↦ (-R_x, L_x)` defines a right Leibniz algebra homomorphism
`L → BiDer(L)` whose range is closed under brackets and forms a right Leibniz subalgebra. -/
@[expose] noncomputable def innerBiderivationHomOfLie (R : Type*) (L : Type*) [CommRing R]
    [LieRing L] [LieAlgebra R L] :
    RightLeibnizHom R L (RightLeibnizLeftCompatBiderivation R L) where
  toFun := innerBiderivationOfLie R L
  map_add' x y := by
    ext z
    · rw [RightLeibnizLeftCompatBiderivation.toDeriv_add, RightLeibnizDerivation.add_apply,
        innerBiderivationOfLie_toDeriv_apply, innerBiderivationOfLie_toDeriv_apply,
        innerBiderivationOfLie_toDeriv_apply, add_lie]
    · rw [RightLeibnizLeftCompatBiderivation.toAntiDeriv_add,
        RightLeibnizRightSlotAntiDerivation.add_apply,
        innerBiderivationOfLie_toAntiDeriv_apply, innerBiderivationOfLie_toAntiDeriv_apply,
        innerBiderivationOfLie_toAntiDeriv_apply, add_lie]
  map_smul' r x := by
    ext z
    · rw [RightLeibnizLeftCompatBiderivation.toDeriv_smul, RightLeibnizDerivation.smul_apply,
        innerBiderivationOfLie_toDeriv_apply, innerBiderivationOfLie_toDeriv_apply,
        RingHom.id_apply, smul_lie]
    · rw [RightLeibnizLeftCompatBiderivation.toAntiDeriv_smul,
        RightLeibnizRightSlotAntiDerivation.smul_apply,
        innerBiderivationOfLie_toAntiDeriv_apply, innerBiderivationOfLie_toAntiDeriv_apply,
        RingHom.id_apply, smul_lie]
  map_lie' x y := by
    ext z
    · rw [RightLeibnizLeftCompatBiderivation.toDeriv_lie, RightLeibnizDerivation.bracket_apply,
        innerBiderivationOfLie_toDeriv_apply, innerBiderivationOfLie_toDeriv_apply,
        innerBiderivationOfLie_toDeriv_apply, innerBiderivationOfLie_toDeriv_apply,
        innerBiderivationOfLie_toDeriv_apply, leibniz_lie]
      abel
    · rw [RightLeibnizLeftCompatBiderivation.toAntiDeriv_lie_apply,
        innerBiderivationOfLie_toAntiDeriv_apply, innerBiderivationOfLie_toDeriv_apply,
        innerBiderivationOfLie_toAntiDeriv_apply, innerBiderivationOfLie_toDeriv_apply,
        innerBiderivationOfLie_toAntiDeriv_apply, leibniz_lie]
      abel

@[simp] theorem innerBiderivationHomOfLie_apply {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (x : L) :
    innerBiderivationHomOfLie R L x = innerBiderivationOfLie R L x := rfl

/-- Left multiplication by `e₁` in `L₁` is not a derivation (`⁅e₁, ⁅e₁, e₁⁆⁆ = 0 ≠ e₃`). -/
theorem not_isDerivation_leftMul_L1 :
    ¬ ∃ D : RightLeibnizDerivation ℂ L1,
        (D : L1 →ₗ[ℂ] L1) = RightLeibnizAlgebra.leftMul ℂ L1 (basis4 gamma1 0) := by
  rintro ⟨D, hD⟩
  have h1 := D.map_lie (basis4 gamma1 0) (basis4 gamma1 0)
  have hDeq : ∀ x : L1, D x = ⁅basis4 gamma1 0, x⁆ := fun x ↦ by
    simpa using congrArg (fun f : L1 →ₗ[ℂ] L1 ↦ f x) hD
  rw [hDeq, hDeq] at h1
  have hc := congrArg (fun z : L1 ↦ z.val 2) h1
  simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply] at hc

/-- In `L₁`, no nonzero scalar multiple of `rightMul ℂ L1 e₁` matches any scalar multiple of
`RightLeibnizAlgebra.leftMul ℂ L1 e₁` under left-multiplication compatibility
`[d(e₂), e₁] = [D(e₂), e₁]`. -/
theorem not_bideriv_compat_right_left_L1 (s₁ s₂ : ℂ) (hs : s₁ ≠ 0) :
    ⁅s₁ • RightLeibnizAlgebra.rightMul ℂ L1 (basis4 gamma1 0) (basis4 gamma1 1),
        basis4 gamma1 0⁆ ≠
      ⁅s₂ • RightLeibnizAlgebra.leftMul ℂ L1 (basis4 gamma1 0) (basis4 gamma1 1),
        basis4 gamma1 0⁆ := by
  intro h
  have hc := congrArg (fun z : L1 ↦ z.val 3) h
  simp only [RightLeibnizAlgebra.rightMul_apply, RightLeibnizAlgebra.leftMul_apply,
    LinearMap.BilinLie.lie_val, LinearMap.BilinLie.smul_val, basis4_apply, LinearMap.toBilinLie_val,
    LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply,
    Pi.smul_apply, smul_eq_mul, gamma1_apply, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte] at hc
  norm_num at hc
  exact hs hc

/-- In `L₁`, neither `rightMul ℂ L1 e₁` nor `-rightMul ℂ L1 e₁` occurs as the derivation
component of any biderivation. -/
theorem not_exists_biderivation_toDeriv_eq_rightMul_L1
    (b : RightLeibnizLeftCompatBiderivation ℂ L1) :
    (b.toDeriv : L1 →ₗ[ℂ] L1) ≠ RightLeibnizAlgebra.rightMul ℂ L1 (basis4 gamma1 0) ∧
      (b.toDeriv : L1 →ₗ[ℂ] L1) ≠ -RightLeibnizAlgebra.rightMul ℂ L1 (basis4 gamma1 0) := by
  let M := LinearMap.toMatrix (basis4 gamma1) (basis4 gamma1) (b.toDeriv : L1 →ₗ[ℂ] L1)
  let N := LinearMap.toMatrix (basis4 gamma1) (basis4 gamma1) (b.toAntiDeriv : L1 →ₗ[ℂ] L1)
  have hM : derEq gamma1 M :=
    (mem_derivationSubmodule_alg4_iff gamma1 _).mp b.toDeriv.leibniz'
  have hN : antiDerEq gamma1 N :=
    (mem_antiDerivationSubmodule_alg4_iff gamma1 _).mp b.toAntiDeriv.antideriv'
  have hMN : compatEq gamma1 M N :=
    (biderivation_compat_alg4_iff gamma1 _ _).mp b.compat
  have hn01 : N 0 1 = 0 := by
    have h := antiDerEq_eval hN 0 1 1
    simpa using h.symm
  have hn00 : N 0 0 = 0 := by
    have h := antiDerEq_eval hN 0 1 2
    simpa [hn01] using h
  have hn21 : N 2 1 = 0 := by
    have h := antiDerEq_eval hN 0 0 2
    simpa [hn00] using h
  have hm21 : M 2 1 = 0 := by
    have h := compatEq_eval hMN 1 0 3
    simpa [hn21] using h
  have hm10 : M 1 0 = 0 := by
    have h := derEq_eval hM 0 0 2
    simpa [hm21] using h.symm
  have hcoord : (b.toDeriv (basis4 gamma1 0)).val 1 = 0 := by
    have hr : (basis4 gamma1).repr (b.toDeriv (basis4 gamma1 0)) 1 = M 1 0 := by
      simp [M, LinearMap.toMatrix_apply]
    simpa [basis4_repr_apply, hm10] using hr
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg (fun f : L1 →ₗ[ℂ] L1 ↦ (f (basis4 gamma1 0)).val 1) h
    rw [RightLeibnizDerivation.coe_toLinearMap, hcoord] at hv
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply] at hv
  · have hv := congrArg (fun f : L1 →ₗ[ℂ] L1 ↦ (f (basis4 gamma1 0)).val 1) h
    rw [RightLeibnizDerivation.coe_toLinearMap, hcoord] at hv
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply] at hv

/-- First matrix component of the candidate inner biderivations of `L₁` stated in the source
proof (`main.tex` lines 1285–1290). -/
def paperInnerDerivL1 (a₁ a₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  mat4
    (row4 0 0 0 0)
    (row4 0 0 0 0)
    (row4 (-a₂) a₁ 0 0)
    (row4 0 0 0 0)

/-- Second matrix component of the candidate inner biderivations of `L₁` stated in the source
proof (`main.tex` lines 1291–1296). -/
def paperInnerAntiDerivL1 (a₁ a₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  mat4
    (row4 0 0 0 0)
    (row4 (2 * a₁) 0 0 0)
    (row4 a₂ a₁ 0 0)
    (row4 0 0 0 0)

/-- The matrix `paperInnerDerivL1 1 0` fails the derivation condition on `L₁` at `(0, 0, 2)`. -/
theorem paperInnerDerivL1_not_derEq_one_zero : ¬ derEq gamma1 (paperInnerDerivL1 1 0) := by
  intro h
  have h002 := derEq_eval h 0 0 2
  simp [paperInnerDerivL1] at h002

/-- The matrix `paperInnerDerivL1 0 1` fails the derivation condition on `L₁` at `(0, 0, 3)`. -/
theorem paperInnerDerivL1_not_derEq_zero_one : ¬ derEq gamma1 (paperInnerDerivL1 0 1) := by
  intro h
  have h003 := derEq_eval h 0 0 3
  simp [paperInnerDerivL1] at h003

/-- The matrix `paperInnerAntiDerivL1 1 0` fails the antiderivation condition on `L₁` at
`(0, 0, 2)`. -/
theorem paperInnerAntiDerivL1_not_antiDerEq : ¬ antiDerEq gamma1 (paperInnerAntiDerivL1 1 0) := by
  intro h
  have h002 := antiDerEq_eval h 0 0 2
  simp [paperInnerAntiDerivL1] at h002

/-- Counterexample on `L₁` to the printed Section 4 equation (`main.tex` line 615): the
genuine antiderivation matrix `D₂₁ = 1` satisfies `antiDerEq gamma1` yet fails
`∑ k, γ i j k * M t k = ∑ k, (M k i * γ k j t - M k j * γ i k t)` at `(i, j, t) = (0, 0, 2)`. -/
theorem section4_paper_eq_mismatch_L1 :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 1 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0)
    antiDerEq gamma1 M ∧
      (∑ k : Fin 4, gamma1 0 0 k * M 2 k) ≠
        (∑ k : Fin 4, (M k 0 * gamma1 k 0 2 - M k 0 * gamma1 0 k 2)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine antiDerEq_of_fin4 gamma1 _ ?_
    refine forall_fin4_triple ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp
  · simp [Fin.sum_univ_four]

/-- Counterexample on `L₁` to the printed Section 5 equation (`main.tex` line 880): the
genuine biderivation pair `(d₃₁ = d₄₂ = 1, D₃₁ = 1)` satisfies `derEq`, `antiDerEq`, and
`compatEq` on `L₁`, yet fails `∑ k, γ t i j * M₁ k i = ∑ k, γ t i j * M₂ k i` at
`(i, j, t) = (1, 0, 2)`. -/
theorem section5_paper_eq_mismatch_L1 :
    let M₁ : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 0 0 0) (row4 0 1 0 0)
    let M₂ : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 0 0 0) (row4 0 0 0 0)
    derEq gamma1 M₁ ∧ antiDerEq gamma1 M₂ ∧ compatEq gamma1 M₁ M₂ ∧
      (∑ k : Fin 4, gamma1 1 0 2 * M₁ k 1) ≠ (∑ k : Fin 4, gamma1 1 0 2 * M₂ k 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine derEq_of_fin4 gamma1 _ ?_
    refine forall_fin4_triple ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp
  · refine antiDerEq_of_fin4 gamma1 _ ?_
    refine forall_fin4_triple ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp
  · refine compatEq_of_fin4 gamma1 _ _ ?_
    refine forall_fin4_triple ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp
  · simp [Fin.sum_univ_four]

end Papers.arxiv_2501_10887
