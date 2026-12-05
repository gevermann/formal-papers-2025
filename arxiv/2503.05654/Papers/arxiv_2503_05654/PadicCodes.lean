module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound",
   arXiv:2503.05654 (v1), https://arxiv.org/abs/2503.05654. Original paper copyright (c) 2025
   K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.PadicHilbert
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# $p$-adic Spherical Codes, Kissing Numbers, and Pfender Upper Bounds

This module formalizes the theory of $p$-adic spherical codes, $p$-adic kissing numbers, and the
non-Archimedean Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender upper bounds from
Section 2 of K. Mahesh Krishna, *"p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender
Bound"* (`arXiv:2503.05654v1`).

Building on `PaperLib.Analysis.NormedSpace.PadicHilbert`, we formulate spherical codes both over
arbitrary seminormed spaces equipped with a pairing `B : X → X → K` (capturing arbitrary $p$-adic
Hilbert spaces) and on Kalisch's coordinate model `Fin d → ℚ_[p]` equipped with the supremum norm
and coordinate dot product `NormedSpace.piPadicInner`. Alongside the primary pairing separation
`2 * (1 - Real.cos θ) ≤ ‖2 - 2 * B (τ j) (τ k)‖`, we establish the chordal norm-separation bound
`Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖`, prove via a concrete $2$-adic witness in
`Fin 2 → ℚ_[2]` that norm separation does not imply pairing separation, and formalize the relaxed
code predicates obtained by omitting unit-norm or unit-diagonal hypotheses. Using properness of
`ℚ_[p]`, we establish compactness finiteness of admissible code sizes when `Real.cos θ < 1`, define
`Papers.arxiv_2503_05654.padicSphericalCodeMax` and `Papers.arxiv_2503_05654.padicKissingNumber`,
and prove the discrete-range, `[0, ∞)`-domain, and `ℝ`-domain Pfender bounds together with
kissing-number specializations and exact evaluations in `ℚ_[2]^d` (`1 ≤ d`) and `ℚ_[p]^1` (`p ≠ 2`).

## Main declarations

* `Papers.arxiv_2503_05654.IsGenPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsUnitNormPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsNormPadicSphericalCode`: general non-Archimedean `(n, θ)`-spherical
  codes and their unit-diagonal, unit-norm, and norm-separation variants.
* `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.norm_two_sub_two_mul_le_norm_sub_sq`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.sqrt_two_mul_one_sub_cos_le_norm_sub`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.toIsNormPadicSphericalCode`: chordal separation
  bounds over any non-Archimedean inner product space.
* `Papers.arxiv_2503_05654.IsPadicSphericalCode`,
  `Papers.arxiv_2503_05654.AdmitsPadicSphericalCode`,
  `Papers.arxiv_2503_05654.bddAbove_admitsPadicSphericalCode_of_cos_lt_one`,
  `Papers.arxiv_2503_05654.padicSphericalCodeMax`,
  `Papers.arxiv_2503_05654.padicKissingNumber`,
  `Papers.arxiv_2503_05654.exists_isNormPadicSphericalCode_not_isPadicSphericalCode`: standard
  $p$-adic `(d, n, θ)`-spherical codes in `Fin d → ℚ_[p]`, total-boundedness finiteness, extremal
  code size and kissing number, and non-implication from norm separation to pairing separation.
* `Papers.arxiv_2503_05654.padicCodeDistSet`, `Papers.arxiv_2503_05654.padicCodeOffDiagDistSet`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.discrete_pfender_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.discrete_pfender_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound`: finite pairwise distance
  sets and the discrete-domain Pfender bound (with reciprocal and `ℝ → ℝ` companions).
* `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_quad_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_quad_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound_inv`: $p$-adic
  Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender spherical code bounds on `[0, ∞)` and
  `ℝ`.
* `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.kissing_pfender_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound`,
  `Papers.arxiv_2503_05654.padicKissingNumber_le_pfender`,
  `Papers.arxiv_2503_05654.padicKissingNumber_le_pfender_inv`,
  `Papers.arxiv_2503_05654.padicKissingNumber_two_of_one_le`,
  `Papers.arxiv_2503_05654.padicKissingNumber_one_of_ne_two`: $p$-adic kissing-number Pfender
  bounds at `θ = π / 3` and exact evaluations in `ℚ_[2]^d` (`1 ≤ d`) and `ℚ_[p]^1` (`p ≠ 2`).

## Source correspondence

* Source file: `CODES.tex` (`arXiv:2503.05654v1`, Section 2,
  lines 166–271).
* Definition 2.1 (lines 168–176) and Example 2.2 (lines 178–187): re-exported from
  `PaperLib.Analysis.NormedSpace.PadicHilbert` (`NormedSpace.IsPadicInnerProduct`,
  `NormedSpace.IsPadicHilbertSpace`, `NormedSpace.piPadicInner`, `NormedSpace.norm_pi_fin_eq_sup'`,
  `NormedSpace.isPadicInnerProduct_padicPi`, `NormedSpace.isPadicHilbertSpace_padicPi`).
* Definition 2.3 and Eq. (2) (lines 189–200) together with line 270 (replacement of `ℚ_[p]^d` by
  any $p$-adic Hilbert space):
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode`,
  `Papers.arxiv_2503_05654.AdmitsPadicSphericalCode`,
  `Papers.arxiv_2503_05654.bddAbove_admitsPadicSphericalCode_of_cos_lt_one`,
  `Papers.arxiv_2503_05654.padicSphericalCodeMax`,
  `Papers.arxiv_2503_05654.padicKissingNumber`.
* Eq. (3) and remarks on norm-separation and relaxed variants (lines 201–210):
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.norm_two_sub_two_mul_le_norm_sub_sq`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.sqrt_two_mul_one_sub_cos_le_norm_sub`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.norm_two_sub_two_mul_le_norm_sub_sq`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.sqrt_two_mul_one_sub_cos_le_norm_sub`,
  `Papers.arxiv_2503_05654.IsNormPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.toIsNormPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.toIsNormPadicSphericalCode`,
  `Papers.arxiv_2503_05654.exists_isNormPadicSphericalCode_not_isPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode`,
  `Papers.arxiv_2503_05654.IsUnitNormPadicSphericalCode`.
* Theorem 2.4 (lines 212–240) and line 270:
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.pfender_quad_bound`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.pfender_bound`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_quad_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_quad_bound_real`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound_inv_real`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_quad_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_quad_bound_real`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound_inv_real`,
  `Papers.arxiv_2503_05654.padicSphericalCodeMax_le_pfender`,
  `Papers.arxiv_2503_05654.padicSphericalCodeMax_le_pfender_inv`.
* Corollary 2.5 (lines 241–252) and line 270:
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.kissing_pfender_quad_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.kissing_pfender_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.kissing_pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.kissing_pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.kissing_pfender_bound_inv_real`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_quad_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound_inv_real`,
  `Papers.arxiv_2503_05654.padicKissingNumber_le_pfender`,
  `Papers.arxiv_2503_05654.padicKissingNumber_le_pfender_inv`,
  `Papers.arxiv_2503_05654.padicKissingNumber_le_pfender_real`,
  `Papers.arxiv_2503_05654.padicKissingNumber_le_pfender_inv_real`,
  `Papers.arxiv_2503_05654.padicKissingNumber_two_of_one_le`,
  `Papers.arxiv_2503_05654.padicKissingNumber_one_of_ne_two`.
* Theorem 2.6 (lines 254–269) and line 270:
  `Papers.arxiv_2503_05654.padicCodeDistSet`,
  `Papers.arxiv_2503_05654.padicCodeOffDiagDistSet`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.discrete_pfender_bound`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.discrete_pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.discrete_pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode.discrete_pfender_bound_inv_real`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.discrete_pfender_bound`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.discrete_pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.discrete_pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.discrete_pfender_bound_inv_real`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound_inv`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound_real`,
  `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound_inv_real`.
-/

@[expose] public section

open NormedSpace

namespace Papers.arxiv_2503_05654

/-! ### 1. General Non-Archimedean Spherical Codes and Relaxed Variants -/

section GenPadicSphericalCode

/-- A general non-Archimedean `(n, θ)`-spherical code in a seminormed group `X` with respect to a
pairing `B : X → X → K` over a normed field `K` is an `n`-tuple `τ : Fin n → X` satisfying
`‖τ j‖ = 1`, `B (τ j) (τ j) = 1`, and `2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖` for
all `j ≠ k`. -/
def IsGenPadicSphericalCode (K : Type*) {X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) : Prop :=
  (∀ j : Fin n, ‖τ j‖ = 1) ∧
    (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
    ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.IsGenPadicSphericalCode`. -/
theorem isGenPadicSphericalCode_def (K : Type*) {X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) :
    IsGenPadicSphericalCode K B θ τ =
      ((∀ j : Fin n, ‖τ j‖ = 1) ∧ (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖) :=
  rfl

@[simp, grind =]
theorem isGenPadicSphericalCode_iff {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X} :
    IsGenPadicSphericalCode K B θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧ (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  Iff.rfl

/-- Relaxed unit-diagonal `(n, θ)`-spherical code predicate obtained by omitting `‖τ j‖ = 1` and
retaining `B (τ j) (τ j) = 1` with `2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖`
(`j ≠ k`). -/
def IsDiagPadicSphericalCode (K : Type*) {X : Type*} [NormedField K]
    (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) : Prop :=
  (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
    ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode`. -/
theorem isDiagPadicSphericalCode_def (K : Type*) {X : Type*} [NormedField K]
    (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) :
    IsDiagPadicSphericalCode K B θ τ =
      ((∀ j : Fin n, B (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖) :=
  rfl

@[simp, grind =]
theorem isDiagPadicSphericalCode_iff {K X : Type*} [NormedField K]
    {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X} :
    IsDiagPadicSphericalCode K B θ τ ↔
      (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  Iff.rfl

/-- Relaxed unit-norm `(n, θ)`-spherical code predicate obtained by omitting `B (τ j) (τ j) = 1`
and retaining `‖τ j‖ = 1` with `2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖` (`j ≠ k`). -/
def IsUnitNormPadicSphericalCode (K : Type*) {X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) : Prop :=
  (∀ j : Fin n, ‖τ j‖ = 1) ∧
    ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.IsUnitNormPadicSphericalCode`. -/
theorem isUnitNormPadicSphericalCode_def (K : Type*) {X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) :
    IsUnitNormPadicSphericalCode K B θ τ =
      ((∀ j : Fin n, ‖τ j‖ = 1) ∧
        ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖) :=
  rfl

@[simp, grind =]
theorem isUnitNormPadicSphericalCode_iff {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X} :
    IsUnitNormPadicSphericalCode K B θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧
        ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  Iff.rfl

/-- Norm-separation `(n, θ)`-spherical code predicate obtained by replacing the pairing inequality
with the chordal norm lower bound `Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖` (`j ≠ k`). -/
def IsNormPadicSphericalCode (K : Type*) {X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) : Prop :=
  (∀ j : Fin n, ‖τ j‖ = 1) ∧
    (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
    ∀ j k : Fin n, j ≠ k → Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.IsNormPadicSphericalCode`. -/
theorem isNormPadicSphericalCode_def (K : Type*) {X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] (B : X → X → K) {n : ℕ} (θ : ℝ) (τ : Fin n → X) :
    IsNormPadicSphericalCode K B θ τ =
      ((∀ j : Fin n, ‖τ j‖ = 1) ∧ (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k → Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖) :=
  rfl

@[simp, grind =]
theorem isNormPadicSphericalCode_iff {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X} :
    IsNormPadicSphericalCode K B θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧ (∀ j : Fin n, B (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k → Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ :=
  Iff.rfl

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.cos θ < 1 := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hle⟩ hθ.1
  · have hsub : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith⟩
    have hlt : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
    have hcos : Real.cos (2 * Real.pi - θ) < 1 := by
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub hlt
    rwa [Real.cos_two_pi_sub] at hcos

namespace IsDiagPadicSphericalCode

variable {K X : Type*} [NormedField K] {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- Every entry of a unit-diagonal spherical code satisfies `B (τ j) (τ j) = 1`. -/
theorem diag_eq_one (hcode : IsDiagPadicSphericalCode K B θ τ) (j : Fin n) :
    B (τ j) (τ j) = 1 :=
  hcode.1 j

/-- Off-diagonal entries satisfy `2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖`. -/
theorem two_mul_one_sub_cos_le (hcode : IsDiagPadicSphericalCode K B θ τ) {j k : Fin n}
    (hjk : j ≠ k) :
    2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  hcode.2 j k hjk

/-- Diagonal chordal pairing distance vanishes: `‖(2 : K) - 2 * B (τ j) (τ j)‖ = 0`. -/
theorem diag_dist_eq_zero (hcode : IsDiagPadicSphericalCode K B θ τ) (j : Fin n) :
    ‖(2 : K) - 2 * B (τ j) (τ j)‖ = 0 := by
  rw [hcode.diag_eq_one j, mul_one, sub_self, norm_zero]

/-- Nonnegativity of every pairwise quantity `‖(2 : K) - 2 * B (τ j) (τ k)‖`. -/
theorem dist_nonneg (_hcode : IsDiagPadicSphericalCode K B θ τ) (j k : Fin n) :
    0 ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  norm_nonneg _

/-- Any unit-diagonal `(n, θ)`-spherical code is injective whenever `Real.cos θ < 1`. -/
theorem injective_of_cos_lt_one (hcode : IsDiagPadicSphericalCode K B θ τ)
    (hcos : Real.cos θ < 1) :
    Function.Injective τ := by
  intro j k hjk
  by_contra hne
  have hle := hcode.two_mul_one_sub_cos_le hne
  rw [hjk, hcode.diag_dist_eq_zero k] at hle
  linarith

/-- Monotonicity of `IsDiagPadicSphericalCode` in `Real.cos θ`. -/
theorem mono_cos {θ₂ : ℝ} (hcode : IsDiagPadicSphericalCode K B θ τ)
    (hcos : Real.cos θ ≤ Real.cos θ₂) :
    IsDiagPadicSphericalCode K B θ₂ τ :=
  ⟨hcode.diag_eq_one, fun _ _ hjk ↦
    (by linarith : 2 * (1 - Real.cos θ₂) ≤ 2 * (1 - Real.cos θ)).trans
      (hcode.two_mul_one_sub_cos_le hjk)⟩

end IsDiagPadicSphericalCode

namespace IsUnitNormPadicSphericalCode

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X]
  {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- Every entry of a unit-norm spherical code has norm `1`. -/
theorem norm_eq_one (hcode : IsUnitNormPadicSphericalCode K B θ τ) (j : Fin n) : ‖τ j‖ = 1 :=
  hcode.1 j

/-- Off-diagonal entries satisfy `2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖`. -/
theorem two_mul_one_sub_cos_le (hcode : IsUnitNormPadicSphericalCode K B θ τ) {j k : Fin n}
    (hjk : j ≠ k) :
    2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  hcode.2 j k hjk

end IsUnitNormPadicSphericalCode

namespace IsNormPadicSphericalCode

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X]
  {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- Every entry of a norm-separation spherical code has norm `1`. -/
theorem norm_eq_one (hcode : IsNormPadicSphericalCode K B θ τ) (j : Fin n) : ‖τ j‖ = 1 :=
  hcode.1 j

/-- Every entry of a norm-separation spherical code satisfies `B (τ j) (τ j) = 1`. -/
theorem diag_eq_one (hcode : IsNormPadicSphericalCode K B θ τ) (j : Fin n) : B (τ j) (τ j) = 1 :=
  hcode.2.1 j

/-- Distinct entries satisfy `Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖`. -/
theorem sqrt_two_mul_one_sub_cos_le_norm_sub (hcode : IsNormPadicSphericalCode K B θ τ)
    {j k : Fin n} (hjk : j ≠ k) :
    Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ :=
  hcode.2.2 j k hjk

end IsNormPadicSphericalCode

namespace IsGenPadicSphericalCode

section Basic

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X]
  {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- Every entry of a general non-Archimedean spherical code has unit norm `‖τ j‖ = 1`. -/
theorem norm_eq_one (hcode : IsGenPadicSphericalCode K B θ τ) (j : Fin n) : ‖τ j‖ = 1 :=
  hcode.1 j

/-- Every entry of a general non-Archimedean spherical code satisfies `B (τ j) (τ j) = 1`. -/
theorem diag_eq_one (hcode : IsGenPadicSphericalCode K B θ τ) (j : Fin n) : B (τ j) (τ j) = 1 :=
  hcode.2.1 j

/-- Distinct entries satisfy `2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖`. -/
theorem two_mul_one_sub_cos_le (hcode : IsGenPadicSphericalCode K B θ τ) {j k : Fin n}
    (hjk : j ≠ k) :
    2 * (1 - Real.cos θ) ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  hcode.2.2 j k hjk

/-- Forgetful projection from `IsGenPadicSphericalCode` to `IsDiagPadicSphericalCode`. -/
theorem toIsDiagPadicSphericalCode (hcode : IsGenPadicSphericalCode K B θ τ) :
    IsDiagPadicSphericalCode K B θ τ :=
  ⟨hcode.diag_eq_one, hcode.2.2⟩

/-- Forgetful projection from `IsGenPadicSphericalCode` to `IsUnitNormPadicSphericalCode`. -/
theorem toIsUnitNormPadicSphericalCode (hcode : IsGenPadicSphericalCode K B θ τ) :
    IsUnitNormPadicSphericalCode K B θ τ :=
  ⟨hcode.norm_eq_one, hcode.2.2⟩

/-- Diagonal chordal pairing distance vanishes: `‖(2 : K) - 2 * B (τ j) (τ j)‖ = 0`. -/
theorem diag_dist_eq_zero (hcode : IsGenPadicSphericalCode K B θ τ) (j : Fin n) :
    ‖(2 : K) - 2 * B (τ j) (τ j)‖ = 0 :=
  hcode.toIsDiagPadicSphericalCode.diag_dist_eq_zero j

/-- Nonnegativity of every pairwise quantity `‖(2 : K) - 2 * B (τ j) (τ k)‖`. -/
theorem dist_nonneg (hcode : IsGenPadicSphericalCode K B θ τ) (j k : Fin n) :
    0 ≤ ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  hcode.toIsDiagPadicSphericalCode.dist_nonneg j k

/-- A general `(n, θ)`-spherical code is injective whenever `Real.cos θ < 1`. -/
theorem injective_of_cos_lt_one (hcode : IsGenPadicSphericalCode K B θ τ)
    (hcos : Real.cos θ < 1) :
    Function.Injective τ :=
  hcode.toIsDiagPadicSphericalCode.injective_of_cos_lt_one hcos

/-- A general `(n, θ)`-spherical code is injective for every `θ ∈ (0, 2π)`. -/
theorem injective_of_mem_Ioo (hcode : IsGenPadicSphericalCode K B θ τ)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Function.Injective τ :=
  hcode.injective_of_cos_lt_one (cos_lt_one_of_mem_Ioo hθ)

/-- Monotonicity of `IsGenPadicSphericalCode` in `Real.cos θ`. -/
theorem mono_cos {θ₂ : ℝ} (hcode : IsGenPadicSphericalCode K B θ τ)
    (hcos : Real.cos θ ≤ Real.cos θ₂) :
    IsGenPadicSphericalCode K B θ₂ τ :=
  ⟨hcode.norm_eq_one, (hcode.toIsDiagPadicSphericalCode.mono_cos hcos).1,
    (hcode.toIsDiagPadicSphericalCode.mono_cos hcos).2⟩

/-- Reindexing along an equivalence `e : Fin m ≃ Fin n` preserves `IsGenPadicSphericalCode`. -/
theorem comp_equiv {m : ℕ} (hcode : IsGenPadicSphericalCode K B θ τ) (e : Fin m ≃ Fin n) :
    IsGenPadicSphericalCode K B θ (τ ∘ e) :=
  ⟨fun j ↦ hcode.norm_eq_one (e j), fun j ↦ hcode.diag_eq_one (e j),
    fun _ _ hjk ↦ hcode.two_mul_one_sub_cos_le (e.injective.ne hjk)⟩

end Basic

section NormedSpace

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X] [NormedSpace K X]
  {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- Transport of a general non-Archimedean spherical code along `e : X ≃ₗᵢ[K] Y` with pushed-forward
pairing `fun u v ↦ B (e.symm u) (e.symm v)`. -/
theorem comp_linearIsometryEquiv {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace K Y]
    (hcode : IsGenPadicSphericalCode K B θ τ) (e : X ≃ₗᵢ[K] Y) :
    IsGenPadicSphericalCode K (fun u v : Y ↦ B (e.symm u) (e.symm v)) θ (e ∘ τ) :=
  ⟨fun j ↦ (e.norm_map (τ j)).trans (hcode.norm_eq_one j),
    fun j ↦ by simpa only [Function.comp_apply, e.symm_apply_apply] using hcode.diag_eq_one j,
    fun j k hjk ↦ by
      simpa only [Function.comp_apply, e.symm_apply_apply] using hcode.two_mul_one_sub_cos_le hjk⟩

/-- Squared chordal norm inequality under `IsPadicInnerProduct K B`:
`‖(2 : K) - 2 * B (τ j) (τ k)‖ ≤ ‖τ j - τ k‖ ^ 2`. -/
theorem norm_two_sub_two_mul_le_norm_sub_sq (hcode : IsGenPadicSphericalCode K B θ τ)
    (hB : IsPadicInnerProduct K B) (j k : Fin n) :
    ‖(2 : K) - 2 * B (τ j) (τ k)‖ ≤ ‖τ j - τ k‖ ^ 2 :=
  hB.norm_two_sub_two_mul_le_norm_sub_sq (hcode.diag_eq_one j) (hcode.diag_eq_one k)

/-- Norm-separation lower bound for distinct entries under `IsPadicInnerProduct K B`:
`Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖` for `j ≠ k`. -/
theorem sqrt_two_mul_one_sub_cos_le_norm_sub (hcode : IsGenPadicSphericalCode K B θ τ)
    (hB : IsPadicInnerProduct K B) {j k : Fin n} (hjk : j ≠ k) :
    Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ :=
  hB.sqrt_le_norm_sub_of_le_norm_two_sub_two_mul (hcode.diag_eq_one j) (hcode.diag_eq_one k)
    (hcode.two_mul_one_sub_cos_le hjk)

/-- Over any `IsPadicInnerProduct K B`, every general `(n, θ)`-spherical code satisfies
`IsNormPadicSphericalCode K B θ τ`. -/
theorem toIsNormPadicSphericalCode (hcode : IsGenPadicSphericalCode K B θ τ)
    (hB : IsPadicInnerProduct K B) :
    IsNormPadicSphericalCode K B θ τ :=
  ⟨hcode.norm_eq_one, hcode.diag_eq_one, fun _ _ hjk ↦
    hcode.sqrt_two_mul_one_sub_cos_le_norm_sub hB hjk⟩

end NormedSpace

end IsGenPadicSphericalCode

/-- Invariance of `Papers.arxiv_2503_05654.IsGenPadicSphericalCode` under pullback along
`e : Y ≃ₗᵢ[K] X`. -/
theorem isGenPadicSphericalCode_comp_linearIsometryEquiv_iff {K X Y : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] [SeminormedAddCommGroup Y] [NormedSpace K Y]
    (e : Y ≃ₗᵢ[K] X) {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → Y} :
    IsGenPadicSphericalCode K B θ (e ∘ τ) ↔
      IsGenPadicSphericalCode K (fun u v : Y ↦ B (e u) (e v)) θ τ := by
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ h.diag_eq_one j, fun _ _ hjk ↦ h.two_mul_one_sub_cos_le hjk⟩,
    fun h ↦ ⟨fun j ↦ ?_, fun j ↦ h.diag_eq_one j, fun _ _ hjk ↦ h.two_mul_one_sub_cos_le hjk⟩⟩
  · simpa only [Function.comp_apply, e.norm_map] using h.norm_eq_one j
  · simpa only [Function.comp_apply, e.norm_map] using h.norm_eq_one j

end GenPadicSphericalCode

/-! ### 2. Standard $p$-adic Spherical Codes in `Fin d → ℚ_[p]` and Extremal Kissing Numbers -/

section StandardPadicSphericalCode

/-- A **$p$-adic `(d, n, θ)`-spherical code** in Kalisch's coordinate space `Fin d → ℚ_[p]`
(with supremum norm and `piPadicInner`) is an `n`-tuple `τ : Fin n → (Fin d → ℚ_[p])` satisfying
`‖τ j‖ = 1`, `piPadicInner (τ j) (τ j) = 1`, and
`2 * (1 - Real.cos θ) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖` for all `j ≠ k`. -/
def IsPadicSphericalCode (p : ℕ) [Fact p.Prime] {d n : ℕ} (θ : ℝ)
    (τ : Fin n → (Fin d → ℚ_[p])) : Prop :=
  (∀ j : Fin n, ‖τ j‖ = 1) ∧
    (∀ j : Fin n, piPadicInner (τ j) (τ j) = 1) ∧
    ∀ j k : Fin n, j ≠ k → 2 * (1 - Real.cos θ) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.IsPadicSphericalCode`. -/
theorem isPadicSphericalCode_def (p : ℕ) [Fact p.Prime] {d n : ℕ} (θ : ℝ)
    (τ : Fin n → (Fin d → ℚ_[p])) :
    IsPadicSphericalCode p θ τ =
      ((∀ j : Fin n, ‖τ j‖ = 1) ∧ (∀ j : Fin n, piPadicInner (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k →
          2 * (1 - Real.cos θ) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖) :=
  rfl

@[simp, grind =]
theorem isPadicSphericalCode_iff {p : ℕ} [Fact p.Prime] {d n : ℕ} {θ : ℝ}
    {τ : Fin n → (Fin d → ℚ_[p])} :
    IsPadicSphericalCode p θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧ (∀ j : Fin n, piPadicInner (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k →
          2 * (1 - Real.cos θ) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ :=
  Iff.rfl

/-- `IsPadicSphericalCode` coincides with `IsGenPadicSphericalCode` specialized to `ℚ_[p]` and
`piPadicInner` on `Fin d → ℚ_[p]`. -/
theorem isPadicSphericalCode_iff_isGenPadicSphericalCode {p : ℕ} [Fact p.Prime] {d n : ℕ} {θ : ℝ}
    {τ : Fin n → (Fin d → ℚ_[p])} :
    IsPadicSphericalCode p θ τ ↔
      IsGenPadicSphericalCode ℚ_[p] (piPadicInner (K := ℚ_[p]) (ι := Fin d)) θ τ :=
  Iff.rfl

namespace IsPadicSphericalCode

variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {θ : ℝ} {τ : Fin n → (Fin d → ℚ_[p])}

/-- View a standard $p$-adic spherical code in `Fin d → ℚ_[p]` as a general non-Archimedean
spherical code with respect to `piPadicInner`. -/
theorem toIsGenPadicSphericalCode (hcode : IsPadicSphericalCode p θ τ) :
    IsGenPadicSphericalCode ℚ_[p] (piPadicInner (K := ℚ_[p]) (ι := Fin d)) θ τ :=
  hcode

/-- View a standard $p$-adic spherical code as a unit-diagonal spherical code. -/
theorem toIsDiagPadicSphericalCode (hcode : IsPadicSphericalCode p θ τ) :
    IsDiagPadicSphericalCode ℚ_[p] (piPadicInner (K := ℚ_[p]) (ι := Fin d)) θ τ :=
  hcode.toIsGenPadicSphericalCode.toIsDiagPadicSphericalCode

/-- Every codeword in a $p$-adic `(d, n, θ)`-spherical code has supremum norm `1`. -/
theorem norm_eq_one (hcode : IsPadicSphericalCode p θ τ) (j : Fin n) : ‖τ j‖ = 1 :=
  hcode.1 j

/-- Every codeword satisfies `piPadicInner (τ j) (τ j) = 1`. -/
theorem inner_self_eq_one (hcode : IsPadicSphericalCode p θ τ) (j : Fin n) :
    piPadicInner (τ j) (τ j) = 1 :=
  hcode.2.1 j

/-- Distinct codewords satisfy
`2 * (1 - Real.cos θ) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖`. -/
theorem two_mul_one_sub_cos_le (hcode : IsPadicSphericalCode p θ τ) {j k : Fin n} (hjk : j ≠ k) :
    2 * (1 - Real.cos θ) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ :=
  hcode.2.2 j k hjk

/-- Diagonal chordal pairing distance vanishes: `‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ j)‖ = 0`.
-/
theorem diag_dist_eq_zero (hcode : IsPadicSphericalCode p θ τ) (j : Fin n) :
    ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ j)‖ = 0 :=
  hcode.toIsGenPadicSphericalCode.diag_dist_eq_zero j

/-- Nonnegativity of `‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖`. -/
theorem dist_nonneg (hcode : IsPadicSphericalCode p θ τ) (j k : Fin n) :
    0 ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ :=
  hcode.toIsGenPadicSphericalCode.dist_nonneg j k

/-- A $p$-adic `(d, n, θ)`-spherical code is injective whenever `Real.cos θ < 1`. -/
theorem injective_of_cos_lt_one (hcode : IsPadicSphericalCode p θ τ) (hcos : Real.cos θ < 1) :
    Function.Injective τ :=
  hcode.toIsGenPadicSphericalCode.injective_of_cos_lt_one hcos

/-- A $p$-adic `(d, n, θ)`-spherical code is injective for every `θ ∈ (0, 2π)`. -/
theorem injective_of_mem_Ioo (hcode : IsPadicSphericalCode p θ τ)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Function.Injective τ :=
  hcode.toIsGenPadicSphericalCode.injective_of_mem_Ioo hθ

/-- Monotonicity of `IsPadicSphericalCode` in `Real.cos θ`. -/
theorem mono_cos {θ₂ : ℝ} (hcode : IsPadicSphericalCode p θ τ)
    (hcos : Real.cos θ ≤ Real.cos θ₂) :
    IsPadicSphericalCode p θ₂ τ :=
  hcode.toIsGenPadicSphericalCode.mono_cos hcos

/-- Squared chordal norm inequality on `Fin d → ℚ_[p]`:
`‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ ≤ ‖τ j - τ k‖ ^ 2`. -/
theorem norm_two_sub_two_mul_le_norm_sub_sq (hcode : IsPadicSphericalCode p θ τ) (j k : Fin n) :
    ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ ≤ ‖τ j - τ k‖ ^ 2 :=
  hcode.toIsGenPadicSphericalCode.norm_two_sub_two_mul_le_norm_sub_sq
    (isPadicInnerProduct_padicPi p d) j k

/-- Norm-separation inequality on `Fin d → ℚ_[p]`: for distinct `j ≠ k`,
`Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖`. -/
theorem sqrt_two_mul_one_sub_cos_le_norm_sub (hcode : IsPadicSphericalCode p θ τ) {j k : Fin n}
    (hjk : j ≠ k) :
    Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ :=
  hcode.toIsGenPadicSphericalCode.sqrt_two_mul_one_sub_cos_le_norm_sub
    (isPadicInnerProduct_padicPi p d) hjk

/-- Every $p$-adic `(d, n, θ)`-spherical code satisfies `IsNormPadicSphericalCode`. -/
theorem toIsNormPadicSphericalCode (hcode : IsPadicSphericalCode p θ τ) :
    IsNormPadicSphericalCode ℚ_[p] (piPadicInner (K := ℚ_[p]) (ι := Fin d)) θ τ :=
  hcode.toIsGenPadicSphericalCode.toIsNormPadicSphericalCode (isPadicInnerProduct_padicPi p d)

end IsPadicSphericalCode

/-- Local primality witness `Fact (Nat.Prime 2)` for $2$-adic spherical code benchmarks. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Norm separation does not imply pairing separation**: in `Fin 2 → ℚ_[2]` at angle `θ = π / 3`,
the standard basis pair `![Pi.single 0 1, Pi.single 1 1]` satisfies `IsNormPadicSphericalCode`
(`‖e₀ - e₁‖ = 1 ≥ √1`) yet fails `IsPadicSphericalCode` (`‖(2 : ℚ_[2]) - 0‖ = 2⁻¹ < 1`). -/
theorem exists_isNormPadicSphericalCode_not_isPadicSphericalCode :
    ∃ τ : Fin 2 → (Fin 2 → ℚ_[2]),
      IsNormPadicSphericalCode ℚ_[2] (piPadicInner (K := ℚ_[2]) (ι := Fin 2)) (Real.pi / 3) τ ∧
        ¬ IsPadicSphericalCode 2 (Real.pi / 3) τ := by
  let τ : Fin 2 → (Fin 2 → ℚ_[2]) := ![Pi.single 0 1, Pi.single 1 1]
  refine ⟨τ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;> simp [τ, Pi.norm_single]
  · intro j
    fin_cases j <;> simp [τ]
  · intro j k hjk
    rw [Real.cos_pi_div_three, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, Real.sqrt_one]
    have hcoord : ‖(τ j - τ k) 0‖ = 1 := by
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · simp [τ]
      · simp [τ]
      · exact (hjk rfl).elim
    exact hcoord ▸ norm_le_pi_norm (τ j - τ k) 0
  · intro hcode
    have hle := hcode.two_mul_one_sub_cos_le (by decide : (0 : Fin 2) ≠ 1)
    have hinner : piPadicInner (τ 0) (τ 1) = 0 := by simp [τ]
    have hnorm2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [Real.cos_pi_div_three, hinner, mul_zero, sub_zero, hnorm2] at hle
    norm_num at hle

/-- Existence of a $p$-adic `(d, n, θ)`-spherical code in `Fin d → ℚ_[p]`. -/
def AdmitsPadicSphericalCode (p d n : ℕ) [Fact p.Prime] (θ : ℝ) : Prop :=
  ∃ τ : Fin n → (Fin d → ℚ_[p]), IsPadicSphericalCode p θ τ

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.AdmitsPadicSphericalCode`. -/
theorem admitsPadicSphericalCode_def (p d n : ℕ) [Fact p.Prime] (θ : ℝ) :
    AdmitsPadicSphericalCode p d n θ = ∃ τ : Fin n → (Fin d → ℚ_[p]), IsPadicSphericalCode p θ τ :=
  rfl

@[simp, grind =]
theorem admitsPadicSphericalCode_iff {p d n : ℕ} [Fact p.Prime] {θ : ℝ} :
    AdmitsPadicSphericalCode p d n θ ↔ ∃ τ : Fin n → (Fin d → ℚ_[p]), IsPadicSphericalCode p θ τ :=
  Iff.rfl

/-- Every coordinate space `Fin d → ℚ_[p]` admits the empty `0`-point $p$-adic spherical code. -/
theorem admitsPadicSphericalCode_zero (p d : ℕ) [Fact p.Prime] (θ : ℝ) :
    AdmitsPadicSphericalCode p d 0 θ :=
  ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- In positive dimension `1 ≤ d`, `Fin d → ℚ_[p]` admits a `1`-point $p$-adic spherical code. -/
theorem admitsPadicSphericalCode_one_of_one_le (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d)
    (θ : ℝ) :
    AdmitsPadicSphericalCode p d 1 θ := by
  let e0 : Fin d := ⟨0, by omega⟩
  refine ⟨fun _ ↦ Pi.single e0 1, fun _ ↦ by simp [Pi.norm_single], fun _ ↦ by simp,
    fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim⟩

/-- **Compactness finiteness of $p$-adic spherical codes**: whenever `Real.cos θ < 1`, the set of
admissible code sizes `{n : ℕ | AdmitsPadicSphericalCode p d n θ}` in `Fin d → ℚ_[p]` is bounded
above. -/
theorem bddAbove_admitsPadicSphericalCode_of_cos_lt_one (p d : ℕ) [Fact p.Prime] {θ : ℝ}
    (hcos : Real.cos θ < 1) :
    BddAbove {n : ℕ | AdmitsPadicSphericalCode p d n θ} := by
  classical
  set δ : ℝ := Real.sqrt (2 * (1 - Real.cos θ))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_sphere (0 : Fin d → ℚ_[p]) 1).totallyBounded (δ / 2) (half_pos hδ)
  refine ⟨htf.toFinset.card, fun n ⟨τ, hcode⟩ ↦ ?_⟩
  have hmem (j : Fin n) : ∃ c ∈ htf.toFinset, dist (τ j) c < δ / 2 := by
    have hsp : τ j ∈ Metric.sphere (0 : Fin d → ℚ_[p]) 1 := by simp [hcode.norm_eq_one j]
    obtain ⟨c, hct, hball⟩ := Set.mem_iUnion₂.mp (hcov hsp)
    exact ⟨c, htf.mem_toFinset.mpr hct, Metric.mem_ball.mp hball⟩
  let g : Fin n → htf.toFinset := fun j ↦ ⟨(hmem j).choose, (hmem j).choose_spec.1⟩
  have hg : Function.Injective g := by
    intro j k hjk
    by_contra hne
    have hsep : δ ≤ ‖τ j - τ k‖ := hcode.sqrt_two_mul_one_sub_cos_le_norm_sub hne
    have hdj : dist (τ j) (g j).1 < δ / 2 := (hmem j).choose_spec.2
    have hdk : dist (τ k) (g k).1 < δ / 2 := (hmem k).choose_spec.2
    have htri : ‖τ j - τ k‖ ≤ dist (τ j) (g j).1 + dist (τ k) (g k).1 := by
      rw [← dist_eq_norm_sub, show (g k).1 = (g j).1 from congrArg Subtype.val hjk.symm,
        dist_comm (τ k)]
      exact dist_triangle (τ j) (g j).1 (τ k)
    linarith
  simpa using Fintype.card_le_of_injective g hg

/-- Maximum size of a $p$-adic `(d, n, θ)`-spherical code in `Fin d → ℚ_[p]`, defined as
`sSup {n : ℕ | AdmitsPadicSphericalCode p d n θ}`. -/
noncomputable def padicSphericalCodeMax (p d : ℕ) [Fact p.Prime] (θ : ℝ) : ℕ :=
  sSup {n : ℕ | AdmitsPadicSphericalCode p d n θ}

/-- Definitional formula for `Papers.arxiv_2503_05654.padicSphericalCodeMax`. -/
theorem padicSphericalCodeMax_def (p d : ℕ) [Fact p.Prime] (θ : ℝ) :
    padicSphericalCodeMax p d θ = sSup {n : ℕ | AdmitsPadicSphericalCode p d n θ} :=
  rfl

/-- Upper-bound elimination principle for `padicSphericalCodeMax`. -/
theorem padicSphericalCodeMax_le {p d B : ℕ} [Fact p.Prime] {θ : ℝ}
    (hB : ∀ n : ℕ, AdmitsPadicSphericalCode p d n θ → n ≤ B) :
    padicSphericalCodeMax p d θ ≤ B :=
  csSup_le ⟨0, admitsPadicSphericalCode_zero p d θ⟩ hB

/-- Any admissible $p$-adic spherical code size with `Real.cos θ < 1` is at most
`padicSphericalCodeMax p d θ`. -/
theorem le_padicSphericalCodeMax_of_cos_lt_one {p d n : ℕ} [Fact p.Prime] {θ : ℝ}
    (hcos : Real.cos θ < 1) (hadm : AdmitsPadicSphericalCode p d n θ) :
    n ≤ padicSphericalCodeMax p d θ :=
  le_csSup (bddAbove_admitsPadicSphericalCode_of_cos_lt_one p d hcos) hadm

/-- Attainment of `padicSphericalCodeMax` whenever `Real.cos θ < 1`. -/
theorem admitsPadicSphericalCode_padicSphericalCodeMax_of_cos_lt_one (p d : ℕ) [Fact p.Prime]
    {θ : ℝ} (hcos : Real.cos θ < 1) :
    AdmitsPadicSphericalCode p d (padicSphericalCodeMax p d θ) θ :=
  Nat.sSup_mem ⟨0, admitsPadicSphericalCode_zero p d θ⟩
    (bddAbove_admitsPadicSphericalCode_of_cos_lt_one p d hcos)

/-- The **$p$-adic kissing number** in dimension `d` over `ℚ_[p]`, defined as
`padicSphericalCodeMax p d (Real.pi / 3)`. -/
noncomputable def padicKissingNumber (p d : ℕ) [Fact p.Prime] : ℕ :=
  padicSphericalCodeMax p d (Real.pi / 3)

/-- Definitional formula for `Papers.arxiv_2503_05654.padicKissingNumber`. -/
theorem padicKissingNumber_def (p d : ℕ) [Fact p.Prime] :
    padicKissingNumber p d = padicSphericalCodeMax p d (Real.pi / 3) :=
  rfl

/-- In dimension `0`, the unit sphere in `Fin 0 → ℚ_[p]` is empty and `padicKissingNumber p 0 = 0`.
-/
@[simp, grind =]
theorem padicKissingNumber_zero (p : ℕ) [Fact p.Prime] : padicKissingNumber p 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (padicSphericalCodeMax_le fun n ⟨τ, hcode⟩ ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_rfl
  · exfalso
    have hnorm := hcode.norm_eq_one ⟨0, hn⟩
    rw [Subsingleton.elim (τ ⟨0, hn⟩) 0, norm_zero] at hnorm
    exact zero_ne_one hnorm

end StandardPadicSphericalCode

/-! ### 3. Finite Pairwise Distance Sets and Discrete-Domain Pfender Generalization -/

section DiscretePfenderBound

section DistSet

variable {K X : Type*} [NormedField K]

/-- Finite set `{‖(2 : K) - 2 * B (τ j) (τ k)‖ | j, k : Fin n}` of all pairwise chordal pairing
norms attained by an `n`-tuple `τ : Fin n → X`. -/
def padicCodeDistSet (B : X → X → K) {n : ℕ} (τ : Fin n → X) : Set ℝ :=
  {r : ℝ | ∃ j k : Fin n, r = ‖(2 : K) - 2 * B (τ j) (τ k)‖}

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.padicCodeDistSet`. -/
theorem padicCodeDistSet_def (B : X → X → K) {n : ℕ} (τ : Fin n → X) :
    padicCodeDistSet B τ = {r : ℝ | ∃ j k : Fin n, r = ‖(2 : K) - 2 * B (τ j) (τ k)‖} :=
  rfl

@[simp, grind =]
theorem mem_padicCodeDistSet {B : X → X → K} {n : ℕ} {τ : Fin n → X} {r : ℝ} :
    r ∈ padicCodeDistSet B τ ↔ ∃ j k : Fin n, r = ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  Iff.rfl

/-- Every pairwise norm `‖(2 : K) - 2 * B (τ j) (τ k)‖` belongs to `padicCodeDistSet B τ`. -/
theorem norm_two_sub_two_mul_mem_padicCodeDistSet (B : X → X → K) {n : ℕ} (τ : Fin n → X)
    (j k : Fin n) :
    ‖(2 : K) - 2 * B (τ j) (τ k)‖ ∈ padicCodeDistSet B τ :=
  ⟨j, k, rfl⟩

/-- When `1 ≤ n` and `∀ j, B (τ j) (τ j) = 1`, `0` belongs to `padicCodeDistSet B τ`. -/
theorem zero_mem_padicCodeDistSet {B : X → X → K} {n : ℕ} {τ : Fin n → X} (hn : 1 ≤ n)
    (hdiag : ∀ j : Fin n, B (τ j) (τ j) = 1) :
    (0 : ℝ) ∈ padicCodeDistSet B τ := by
  let j0 : Fin n := ⟨0, by omega⟩
  refine ⟨j0, j0, ?_⟩
  rw [hdiag j0, mul_one, sub_self, norm_zero]

/-- Off-diagonal pairwise norm set `{‖(2 : K) - 2 * B (τ j) (τ k)‖ | j ≠ k}` of `τ : Fin n → X`. -/
def padicCodeOffDiagDistSet (B : X → X → K) {n : ℕ} (τ : Fin n → X) : Set ℝ :=
  {r : ℝ | ∃ j k : Fin n, j ≠ k ∧ r = ‖(2 : K) - 2 * B (τ j) (τ k)‖}

/-- Definitional unfolding equality for `Papers.arxiv_2503_05654.padicCodeOffDiagDistSet`. -/
theorem padicCodeOffDiagDistSet_def (B : X → X → K) {n : ℕ} (τ : Fin n → X) :
    padicCodeOffDiagDistSet B τ =
      {r : ℝ | ∃ j k : Fin n, j ≠ k ∧ r = ‖(2 : K) - 2 * B (τ j) (τ k)‖} :=
  rfl

@[simp, grind =]
theorem mem_padicCodeOffDiagDistSet {B : X → X → K} {n : ℕ} {τ : Fin n → X} {r : ℝ} :
    r ∈ padicCodeOffDiagDistSet B τ ↔ ∃ j k : Fin n, j ≠ k ∧ r = ‖(2 : K) - 2 * B (τ j) (τ k)‖ :=
  Iff.rfl

/-- Every off-diagonal norm `‖(2 : K) - 2 * B (τ j) (τ k)‖` (`j ≠ k`) belongs to
`padicCodeOffDiagDistSet B τ`. -/
theorem norm_two_sub_two_mul_mem_padicCodeOffDiagDistSet (B : X → X → K) {n : ℕ} (τ : Fin n → X)
    {j k : Fin n} (hjk : j ≠ k) :
    ‖(2 : K) - 2 * B (τ j) (τ k)‖ ∈ padicCodeOffDiagDistSet B τ :=
  ⟨j, k, hjk, rfl⟩

/-- The off-diagonal distance value set is contained in the full pairwise distance value set. -/
theorem padicCodeOffDiagDistSet_subset (B : X → X → K) {n : ℕ} (τ : Fin n → X) :
    padicCodeOffDiagDistSet B τ ⊆ padicCodeDistSet B τ :=
  fun _ ⟨j, k, _, hr⟩ ↦ ⟨j, k, hr⟩

end DistSet

private lemma pfender_matrix_quad_bound {n : ℕ} {f : Fin n → Fin n → ℝ} {f₀ c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, f j k)
    (hdiag : ∀ j : Fin n, f j j = f₀)
    (hoff : ∀ j k : Fin n, j ≠ k → f j k + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (f₀ + c) := by
  have hc_sum : c * (n : ℝ) ^ 2 = ∑ _j : Fin n, ∑ _k : Fin n, c := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hrow (j : Fin n) : ∑ k : Fin n, (f j k + c) ≤ f₀ + c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag j]
    have herase : ∑ k ∈ Finset.univ.erase j, (f j k + c) ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ hoff j k (Finset.ne_of_mem_erase hk).symm
    linarith
  calc c * (n : ℝ) ^ 2
      ≤ (∑ j : Fin n, ∑ k : Fin n, f j k) + ∑ _j : Fin n, ∑ _k : Fin n, c := by linarith [hc_sum]
    _ = ∑ j : Fin n, ∑ k : Fin n, (f j k + c) := by simp_rw [← Finset.sum_add_distrib]
    _ ≤ ∑ _j : Fin n, (f₀ + c) := Finset.sum_le_sum fun j _ ↦ hrow j
    _ = (n : ℝ) * (f₀ + c) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma pfender_ratio_of_quad_bound {n : ℕ} {a c : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (hquad : c * (n : ℝ) ^ 2 ≤ (n : ℝ) * a) :
    (n : ℝ) ≤ a / c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hc]
  nlinarith

private lemma pfender_inv_of_quad_bound {n : ℕ} {a c : ℝ} (hc : 0 < c)
    (hquad : c * (n : ℝ) ^ 2 ≤ (n : ℝ) * a) (hle : a ≤ 1) :
    (n : ℝ) ≤ 1 / c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (one_div_pos.mpr hc).le
  · exact (pfender_ratio_of_quad_bound hn hc hquad).trans (div_le_div_of_nonneg_right hle hc.le)

section DiagDiscrete

variable {K X : Type*} [NormedField K] {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- **Discrete-domain Pfender bound** for unit-diagonal spherical codes (subtype domain
`padicCodeDistSet B τ → ℝ`): for `1 ≤ n` and `0 < c`, if `φ` has nonnegative double sum and
`φ r + c ≤ 0` on `padicCodeOffDiagDistSet B τ`, then `(n : ℝ) ≤ (φ 0 + c) / c`. -/
theorem IsDiagPadicSphericalCode.discrete_pfender_bound
    (hcode : IsDiagPadicSphericalCode K B θ τ) (hn : 1 ≤ n)
    {φ : padicCodeDistSet B τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_two_sub_two_mul_mem_padicCodeDistSet B τ j k⟩)
    (hneg : ∀ r : padicCodeDistSet B τ, (r : ℝ) ∈ padicCodeOffDiagDistSet B τ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, zero_mem_padicCodeDistSet hn hcode.diag_eq_one⟩ + c) / c := by
  refine pfender_ratio_of_quad_bound hn hc (pfender_matrix_quad_bound hsum (fun j ↦ ?_)
    fun j k hjk ↦ hneg _ (norm_two_sub_two_mul_mem_padicCodeOffDiagDistSet B τ hjk))
  exact congrArg φ (Subtype.ext (hcode.diag_dist_eq_zero j))

/-- **Normalized discrete-domain Pfender reciprocal bound** for unit-diagonal spherical codes
(subtype domain `padicCodeDistSet B τ → ℝ`): when `φ 0 + c ≤ 1`, `(n : ℝ) ≤ 1 / c`. -/
theorem IsDiagPadicSphericalCode.discrete_pfender_bound_inv
    (hcode : IsDiagPadicSphericalCode K B θ τ) (hn : 1 ≤ n)
    {φ : padicCodeDistSet B τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_two_sub_two_mul_mem_padicCodeDistSet B τ j k⟩)
    (hneg : ∀ r : padicCodeDistSet B τ, (r : ℝ) ∈ padicCodeOffDiagDistSet B τ → φ r + c ≤ 0)
    (hle : φ ⟨0, zero_mem_padicCodeDistSet hn hcode.diag_eq_one⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  (hcode.discrete_pfender_bound hn hc hsum hneg).trans (div_le_div_of_nonneg_right hle hc.le)

/-- **Discrete-domain Pfender bound** for unit-diagonal spherical codes (`ℝ → ℝ` version). -/
theorem IsDiagPadicSphericalCode.discrete_pfender_bound_real
    (hcode : IsDiagPadicSphericalCode K B θ τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ padicCodeOffDiagDistSet B τ, φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.discrete_pfender_bound hn hc (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 hr

/-- **Normalized discrete-domain Pfender reciprocal bound** for unit-diagonal spherical codes
(`ℝ → ℝ` version, valid for all `n : ℕ`). -/
theorem IsDiagPadicSphericalCode.discrete_pfender_bound_inv_real
    (hcode : IsDiagPadicSphericalCode K B θ τ) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ padicCodeOffDiagDistSet B τ, φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c := by
  refine pfender_inv_of_quad_bound hc (pfender_matrix_quad_bound hsum (fun j ↦ ?_)
    fun j k hjk ↦ hneg _ (norm_two_sub_two_mul_mem_padicCodeOffDiagDistSet B τ hjk)) hle
  rw [hcode.diag_dist_eq_zero j]

end DiagDiscrete

section GenDiscrete

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X]
  {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- **Discrete-domain Pfender bound** for general non-Archimedean spherical codes (subtype domain
`padicCodeDistSet B τ → ℝ`). -/
theorem IsGenPadicSphericalCode.discrete_pfender_bound
    (hcode : IsGenPadicSphericalCode K B θ τ) (hn : 1 ≤ n)
    {φ : padicCodeDistSet B τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_two_sub_two_mul_mem_padicCodeDistSet B τ j k⟩)
    (hneg : ∀ r : padicCodeDistSet B τ, (r : ℝ) ∈ padicCodeOffDiagDistSet B τ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, zero_mem_padicCodeDistSet hn hcode.diag_eq_one⟩ + c) / c :=
  hcode.toIsDiagPadicSphericalCode.discrete_pfender_bound hn hc hsum hneg

/-- **Normalized discrete-domain Pfender reciprocal bound** for general non-Archimedean spherical
codes (subtype domain `padicCodeDistSet B τ → ℝ`). -/
theorem IsGenPadicSphericalCode.discrete_pfender_bound_inv
    (hcode : IsGenPadicSphericalCode K B θ τ) (hn : 1 ≤ n)
    {φ : padicCodeDistSet B τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_two_sub_two_mul_mem_padicCodeDistSet B τ j k⟩)
    (hneg : ∀ r : padicCodeDistSet B τ, (r : ℝ) ∈ padicCodeOffDiagDistSet B τ → φ r + c ≤ 0)
    (hle : φ ⟨0, zero_mem_padicCodeDistSet hn hcode.diag_eq_one⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsDiagPadicSphericalCode.discrete_pfender_bound_inv hn hc hsum hneg hle

/-- **Discrete-domain Pfender bound** for general non-Archimedean spherical codes (`ℝ → ℝ`
version). -/
theorem IsGenPadicSphericalCode.discrete_pfender_bound_real
    (hcode : IsGenPadicSphericalCode K B θ τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ padicCodeOffDiagDistSet B τ, φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.toIsDiagPadicSphericalCode.discrete_pfender_bound_real hn hc hsum hneg

/-- **Normalized discrete-domain Pfender reciprocal bound** for general non-Archimedean spherical
codes (`ℝ → ℝ` version, valid for all `n : ℕ`). -/
theorem IsGenPadicSphericalCode.discrete_pfender_bound_inv_real
    (hcode : IsGenPadicSphericalCode K B θ τ) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ padicCodeOffDiagDistSet B τ, φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsDiagPadicSphericalCode.discrete_pfender_bound_inv_real hc hsum hneg hle

end GenDiscrete

section PadicDiscrete

variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {θ : ℝ} {τ : Fin n → (Fin d → ℚ_[p])}

/-- **Discrete-domain Pfender bound** on `Fin d → ℚ_[p]` (subtype domain
`padicCodeDistSet piPadicInner τ → ℝ`): for `1 ≤ n` and `0 < c`, if `φ` has nonnegative double sum
and `φ r + c ≤ 0` on `padicCodeOffDiagDistSet piPadicInner τ`, then `(n : ℝ) ≤ (φ 0 + c) / c`. -/
theorem IsPadicSphericalCode.discrete_pfender_bound (hcode : IsPadicSphericalCode p θ τ)
    (hn : 1 ≤ n)
    {φ : padicCodeDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖,
        norm_two_sub_two_mul_mem_padicCodeDistSet piPadicInner τ j k⟩)
    (hneg : ∀ r : padicCodeDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ,
      (r : ℝ) ∈ padicCodeOffDiagDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ →
        φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, zero_mem_padicCodeDistSet hn hcode.inner_self_eq_one⟩ + c) / c :=
  hcode.toIsGenPadicSphericalCode.discrete_pfender_bound hn hc hsum hneg

/-- **Normalized discrete-domain Pfender reciprocal bound** on `Fin d → ℚ_[p]` (subtype domain
`padicCodeDistSet piPadicInner τ → ℝ`). -/
theorem IsPadicSphericalCode.discrete_pfender_bound_inv (hcode : IsPadicSphericalCode p θ τ)
    (hn : 1 ≤ n)
    {φ : padicCodeDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖,
        norm_two_sub_two_mul_mem_padicCodeDistSet piPadicInner τ j k⟩)
    (hneg : ∀ r : padicCodeDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ,
      (r : ℝ) ∈ padicCodeOffDiagDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ →
        φ r + c ≤ 0)
    (hle : φ ⟨0, zero_mem_padicCodeDistSet hn hcode.inner_self_eq_one⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsGenPadicSphericalCode.discrete_pfender_bound_inv hn hc hsum hneg hle

/-- **Discrete-domain Pfender bound** on `Fin d → ℚ_[p]` (`ℝ → ℝ` version). -/
theorem IsPadicSphericalCode.discrete_pfender_bound_real (hcode : IsPadicSphericalCode p θ τ)
    (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ padicCodeOffDiagDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ,
      φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.toIsGenPadicSphericalCode.discrete_pfender_bound_real hn hc hsum hneg

/-- **Normalized discrete-domain Pfender reciprocal bound** on `Fin d → ℚ_[p]` (`ℝ → ℝ` version,
valid for all `n : ℕ`). -/
theorem IsPadicSphericalCode.discrete_pfender_bound_inv_real (hcode : IsPadicSphericalCode p θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ padicCodeOffDiagDistSet (piPadicInner (K := ℚ_[p]) (ι := Fin d)) τ,
      φ r + c ≤ 0)
    (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsGenPadicSphericalCode.discrete_pfender_bound_inv_real hc hsum hneg hle

end PadicDiscrete

end DiscretePfenderBound

/-! ### 4. $p$-adic Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender Bound -/

section PadicPfenderBound

section DiagPfender

variable {K X : Type*} [NormedField K] {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- **Pfender quadratic inequality** for unit-diagonal spherical codes (subtype domain
`Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`): `c * n ^ 2 ≤ n * (φ 0 + c)`. -/
theorem IsDiagPadicSphericalCode.pfender_quad_bound (hcode : IsDiagPadicSphericalCode K B θ τ)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨0, le_rfl⟩ + c) := by
  refine pfender_matrix_quad_bound hsum (fun j ↦ ?_)
    fun j k hjk ↦ hneg ⟨_, norm_nonneg _⟩ (hcode.two_mul_one_sub_cos_le hjk)
  exact congrArg φ (Subtype.ext (hcode.diag_dist_eq_zero j))

/-- **Pfender spherical code upper bound** for unit-diagonal spherical codes (subtype domain
`Set.Ici (0 : ℝ) → ℝ`): for `1 ≤ n` and `0 < c`, `(n : ℝ) ≤ (φ 0 + c) / c`. -/
theorem IsDiagPadicSphericalCode.pfender_bound (hcode : IsDiagPadicSphericalCode K B θ τ)
    (hn : 1 ≤ n) {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, le_rfl⟩ + c) / c :=
  pfender_ratio_of_quad_bound hn hc (hcode.pfender_quad_bound hsum hneg)

/-- **Normalized Pfender reciprocal bound** for unit-diagonal spherical codes (subtype domain
`Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`): when `φ 0 + c ≤ 1`, `(n : ℝ) ≤ 1 / c`. -/
theorem IsDiagPadicSphericalCode.pfender_bound_inv (hcode : IsDiagPadicSphericalCode K B θ τ)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0)
    (hle : φ ⟨0, le_rfl⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  pfender_inv_of_quad_bound hc (hcode.pfender_quad_bound hsum hneg) hle

/-- **Pfender quadratic inequality** for unit-diagonal spherical codes (`ℝ → ℝ` version). -/
theorem IsDiagPadicSphericalCode.pfender_quad_bound_real (hcode : IsDiagPadicSphericalCode K B θ τ)
    {φ : ℝ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 0 + c) :=
  hcode.pfender_quad_bound (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 hr

/-- **Pfender spherical code upper bound** for unit-diagonal spherical codes (`ℝ → ℝ` version,
requiring no unit-norm hypothesis `‖τ j‖ = 1`). -/
theorem IsDiagPadicSphericalCode.pfender_bound_real (hcode : IsDiagPadicSphericalCode K B θ τ)
    (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.pfender_bound hn hc (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 hr

/-- **Normalized Pfender reciprocal bound** for unit-diagonal spherical codes (`ℝ → ℝ` version,
valid for all `n : ℕ`). -/
theorem IsDiagPadicSphericalCode.pfender_bound_inv_real (hcode : IsDiagPadicSphericalCode K B θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.pfender_bound_inv hc (φ := fun r ↦ φ r.1) hsum (fun r hr ↦ hneg r.1 hr) hle

end DiagPfender

section GenPfender

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X]
  {B : X → X → K} {n : ℕ} {θ : ℝ} {τ : Fin n → X}

/-- **General non-Archimedean Pfender quadratic inequality** (subtype domain
`Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`): `c * n ^ 2 ≤ n * (φ 0 + c)`. -/
theorem IsGenPadicSphericalCode.pfender_quad_bound (hcode : IsGenPadicSphericalCode K B θ τ)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨0, le_rfl⟩ + c) :=
  hcode.toIsDiagPadicSphericalCode.pfender_quad_bound hsum hneg

/-- **General non-Archimedean Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender bound**
(subtype domain `Set.Ici (0 : ℝ) → ℝ`): for `1 ≤ n` and `0 < c`, `(n : ℝ) ≤ (φ 0 + c) / c`. -/
theorem IsGenPadicSphericalCode.pfender_bound (hcode : IsGenPadicSphericalCode K B θ τ)
    (hn : 1 ≤ n) {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, le_rfl⟩ + c) / c :=
  hcode.toIsDiagPadicSphericalCode.pfender_bound hn hc hsum hneg

/-- **General non-Archimedean normalized Pfender reciprocal bound** (subtype domain
`Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`): when `φ 0 + c ≤ 1`, `(n : ℝ) ≤ 1 / c`. -/
theorem IsGenPadicSphericalCode.pfender_bound_inv (hcode : IsGenPadicSphericalCode K B θ τ)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0)
    (hle : φ ⟨0, le_rfl⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsDiagPadicSphericalCode.pfender_bound_inv hc hsum hneg hle

/-- **General non-Archimedean Pfender quadratic inequality** (`ℝ → ℝ` version). -/
theorem IsGenPadicSphericalCode.pfender_quad_bound_real (hcode : IsGenPadicSphericalCode K B θ τ)
    {φ : ℝ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 0 + c) :=
  hcode.toIsDiagPadicSphericalCode.pfender_quad_bound_real hsum hneg

/-- **General non-Archimedean Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender bound**
(`ℝ → ℝ` version). -/
theorem IsGenPadicSphericalCode.pfender_bound_real (hcode : IsGenPadicSphericalCode K B θ τ)
    (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.toIsDiagPadicSphericalCode.pfender_bound_real hn hc hsum hneg

/-- **General non-Archimedean normalized Pfender reciprocal bound** (`ℝ → ℝ` version, valid for all
`n : ℕ`). -/
theorem IsGenPadicSphericalCode.pfender_bound_inv_real (hcode : IsGenPadicSphericalCode K B θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsDiagPadicSphericalCode.pfender_bound_inv_real hc hsum hneg hle

end GenPfender

section StandardPfender

variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {θ : ℝ} {τ : Fin n → (Fin d → ℚ_[p])}

/-- **$p$-adic Pfender quadratic inequality** on `Fin d → ℚ_[p]` (subtype domain
`Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`): `c * n ^ 2 ≤ n * (φ 0 + c)`. -/
theorem IsPadicSphericalCode.pfender_quad_bound (hcode : IsPadicSphericalCode p θ τ)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨0, le_rfl⟩ + c) :=
  hcode.toIsGenPadicSphericalCode.pfender_quad_bound hsum hneg

/-- **$p$-adic Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender spherical codes bound** on
`Fin d → ℚ_[p]` (subtype domain `Set.Ici (0 : ℝ) → ℝ`): for `1 ≤ n` and `0 < c`,
`(n : ℝ) ≤ (φ 0 + c) / c`. -/
theorem IsPadicSphericalCode.pfender_bound (hcode : IsPadicSphericalCode p θ τ) (hn : 1 ≤ n)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, le_rfl⟩ + c) / c :=
  hcode.toIsGenPadicSphericalCode.pfender_bound hn hc hsum hneg

/-- **Normalized $p$-adic Pfender reciprocal bound** on `Fin d → ℚ_[p]` (subtype domain
`Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`): when `φ 0 + c ≤ 1`, `(n : ℝ) ≤ 1 / c`. -/
theorem IsPadicSphericalCode.pfender_bound_inv (hcode : IsPadicSphericalCode p θ τ)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0)
    (hle : φ ⟨0, le_rfl⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsGenPadicSphericalCode.pfender_bound_inv hc hsum hneg hle

/-- **$p$-adic Pfender quadratic inequality** on `Fin d → ℚ_[p]` (`ℝ → ℝ` version). -/
theorem IsPadicSphericalCode.pfender_quad_bound_real (hcode : IsPadicSphericalCode p θ τ)
    {φ : ℝ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 0 + c) :=
  hcode.toIsGenPadicSphericalCode.pfender_quad_bound_real hsum hneg

/-- **$p$-adic Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender spherical codes bound** on
`Fin d → ℚ_[p]` (`ℝ → ℝ` version). -/
theorem IsPadicSphericalCode.pfender_bound_real (hcode : IsPadicSphericalCode p θ τ) (hn : 1 ≤ n)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.toIsGenPadicSphericalCode.pfender_bound_real hn hc hsum hneg

/-- **Normalized $p$-adic Pfender reciprocal bound** on `Fin d → ℚ_[p]` (`ℝ → ℝ` version, valid for
all `n : ℕ`). -/
theorem IsPadicSphericalCode.pfender_bound_inv_real (hcode : IsPadicSphericalCode p θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (2 * (1 - Real.cos θ)), φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsGenPadicSphericalCode.pfender_bound_inv_real hc hsum hneg hle

end StandardPfender

/-- Universal-kernel upper bound on `padicSphericalCodeMax p d θ` in positive dimension `1 ≤ d`
when `Real.cos θ < 1`. -/
theorem padicSphericalCodeMax_le_pfender {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {θ : ℝ}
    (hcos : Real.cos θ < 1) {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ (n : ℕ) (τ : Fin n → (Fin d → ℚ_[p])), IsPadicSphericalCode p θ τ →
      0 ≤ ∑ j : Fin n, ∑ k : Fin n,
        φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0) :
    (padicSphericalCodeMax p d θ : ℝ) ≤ (φ ⟨0, le_rfl⟩ + c) / c := by
  obtain ⟨τ, hcode⟩ := admitsPadicSphericalCode_padicSphericalCodeMax_of_cos_lt_one p d hcos
  have h1 : 1 ≤ padicSphericalCodeMax p d θ :=
    le_padicSphericalCodeMax_of_cos_lt_one hcos (admitsPadicSphericalCode_one_of_one_le p hd θ)
  exact hcode.pfender_bound h1 hc (hpos _ τ hcode) hneg

/-- Universal-kernel normalized reciprocal upper bound on `padicSphericalCodeMax p d θ` (valid in
all dimensions `d : ℕ` when `Real.cos θ < 1` and `φ 0 + c ≤ 1`). -/
theorem padicSphericalCodeMax_le_pfender_inv {p d : ℕ} [Fact p.Prime] {θ : ℝ}
    (hcos : Real.cos θ < 1) {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ (n : ℕ) (τ : Fin n → (Fin d → ℚ_[p])), IsPadicSphericalCode p θ τ →
      0 ≤ ∑ j : Fin n, ∑ k : Fin n,
        φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 2 * (1 - Real.cos θ) ≤ (r : ℝ) → φ r + c ≤ 0)
    (hle : φ ⟨0, le_rfl⟩ + c ≤ 1) :
    (padicSphericalCodeMax p d θ : ℝ) ≤ 1 / c := by
  obtain ⟨τ, hcode⟩ := admitsPadicSphericalCode_padicSphericalCodeMax_of_cos_lt_one p d hcos
  exact hcode.pfender_bound_inv hc (hpos _ τ hcode) hneg hle

end PadicPfenderBound

/-! ### 5. $p$-adic Kissing Number Bound (`θ = π / 3`) and Exact Evaluations -/

section PadicKissingBound

private lemma two_mul_one_sub_cos_pi_div_three : 2 * (1 - Real.cos (Real.pi / 3)) = 1 := by
  rw [Real.cos_pi_div_three]
  norm_num

private lemma cos_pi_div_three_lt_one : Real.cos (Real.pi / 3) < 1 := by
  rw [Real.cos_pi_div_three]
  norm_num

section GenKissing

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X]
  {B : X → X → K} {n : ℕ} {τ : Fin n → X}

/-- **General non-Archimedean kissing-number Pfender quadratic inequality** at `θ = π / 3`
(subtype domain `Set.Ici (0 : ℝ) → ℝ`). -/
theorem IsGenPadicSphericalCode.kissing_pfender_quad_bound
    (hcode : IsGenPadicSphericalCode K B (Real.pi / 3) τ) {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨0, le_rfl⟩ + c) :=
  hcode.pfender_quad_bound hsum fun r hr ↦ hneg r (two_mul_one_sub_cos_pi_div_three ▸ hr)

/-- **General non-Archimedean Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender kissing
number bound** at `θ = π / 3` (subtype domain `Set.Ici (0 : ℝ) → ℝ`). -/
theorem IsGenPadicSphericalCode.kissing_pfender_bound
    (hcode : IsGenPadicSphericalCode K B (Real.pi / 3) τ) (hn : 1 ≤ n)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, le_rfl⟩ + c) / c :=
  hcode.pfender_bound hn hc hsum fun r hr ↦ hneg r (two_mul_one_sub_cos_pi_div_three ▸ hr)

/-- **General non-Archimedean normalized kissing-number Pfender reciprocal bound** at `θ = π / 3`
(subtype domain `Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`). -/
theorem IsGenPadicSphericalCode.kissing_pfender_bound_inv
    (hcode : IsGenPadicSphericalCode K B (Real.pi / 3) τ)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨‖(2 : K) - 2 * B (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0)
    (hle : φ ⟨0, le_rfl⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.pfender_bound_inv hc hsum
    (fun r hr ↦ hneg r (two_mul_one_sub_cos_pi_div_three ▸ hr)) hle

/-- **General non-Archimedean kissing-number Pfender bound** (`ℝ → ℝ` version). -/
theorem IsGenPadicSphericalCode.kissing_pfender_bound_real
    (hcode : IsGenPadicSphericalCode K B (Real.pi / 3) τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (1 : ℝ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.kissing_pfender_bound hn hc (φ := fun r ↦ φ r.1) hsum fun r hr ↦ hneg r.1 hr

/-- **General non-Archimedean normalized kissing-number Pfender reciprocal bound** (`ℝ → ℝ`
version, valid for all `n : ℕ`). -/
theorem IsGenPadicSphericalCode.kissing_pfender_bound_inv_real
    (hcode : IsGenPadicSphericalCode K B (Real.pi / 3) τ) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : K) - 2 * B (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (1 : ℝ), φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.kissing_pfender_bound_inv hc (φ := fun r ↦ φ r.1) hsum (fun r hr ↦ hneg r.1 hr) hle

end GenKissing

section StandardKissing

variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {τ : Fin n → (Fin d → ℚ_[p])}

/-- **$p$-adic kissing-number Pfender quadratic inequality** on `Fin d → ℚ_[p]` at `θ = π / 3`
(subtype domain `Set.Ici (0 : ℝ) → ℝ`). -/
theorem IsPadicSphericalCode.kissing_pfender_quad_bound
    (hcode : IsPadicSphericalCode p (Real.pi / 3) τ) {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨0, le_rfl⟩ + c) :=
  hcode.toIsGenPadicSphericalCode.kissing_pfender_quad_bound hsum hneg

/-- **$p$-adic Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein–Pfender kissing number bound** on
`Fin d → ℚ_[p]` (subtype domain `Set.Ici (0 : ℝ) → ℝ`): for `1 ≤ n`, `0 < c`, and `φ r + c ≤ 0`
on `[1, ∞)`, `(n : ℝ) ≤ (φ 0 + c) / c`. -/
theorem IsPadicSphericalCode.kissing_pfender_bound
    (hcode : IsPadicSphericalCode p (Real.pi / 3) τ) (hn : 1 ≤ n)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨0, le_rfl⟩ + c) / c :=
  hcode.toIsGenPadicSphericalCode.kissing_pfender_bound hn hc hsum hneg

/-- **Normalized $p$-adic kissing-number Pfender reciprocal bound** on `Fin d → ℚ_[p]` (subtype
domain `Set.Ici (0 : ℝ) → ℝ`, valid for all `n : ℕ`). -/
theorem IsPadicSphericalCode.kissing_pfender_bound_inv
    (hcode : IsPadicSphericalCode p (Real.pi / 3) τ) {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0)
    (hle : φ ⟨0, le_rfl⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsGenPadicSphericalCode.kissing_pfender_bound_inv hc hsum hneg hle

/-- **$p$-adic kissing-number Pfender bound** on `Fin d → ℚ_[p]` (`ℝ → ℝ` version). -/
theorem IsPadicSphericalCode.kissing_pfender_bound_real
    (hcode : IsPadicSphericalCode p (Real.pi / 3) τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (1 : ℝ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 0 + c) / c :=
  hcode.toIsGenPadicSphericalCode.kissing_pfender_bound_real hn hc hsum hneg

/-- **Normalized $p$-adic kissing-number Pfender reciprocal bound** on `Fin d → ℚ_[p]` (`ℝ → ℝ`
version, valid for all `n : ℕ`). -/
theorem IsPadicSphericalCode.kissing_pfender_bound_inv_real
    (hcode : IsPadicSphericalCode p (Real.pi / 3) τ) {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (1 : ℝ), φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.toIsGenPadicSphericalCode.kissing_pfender_bound_inv_real hc hsum hneg hle

end StandardKissing

/-- **Universal-kernel upper bound on `padicKissingNumber p d`** (subtype domain
`Set.Ici (0 : ℝ) → ℝ`, valid for `1 ≤ d`). -/
theorem padicKissingNumber_le_pfender {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ (n : ℕ) (τ : Fin n → (Fin d → ℚ_[p])), IsPadicSphericalCode p (Real.pi / 3) τ →
      0 ≤ ∑ j : Fin n, ∑ k : Fin n,
        φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0) :
    (padicKissingNumber p d : ℝ) ≤ (φ ⟨0, le_rfl⟩ + c) / c :=
  padicSphericalCodeMax_le_pfender hd cos_pi_div_three_lt_one hc hpos fun r hr ↦
    hneg r (two_mul_one_sub_cos_pi_div_three ▸ hr)

/-- **Universal-kernel normalized reciprocal upper bound on `padicKissingNumber p d`** (subtype
domain `Set.Ici (0 : ℝ) → ℝ`, valid for all `d : ℕ`). -/
theorem padicKissingNumber_le_pfender_inv {p d : ℕ} [Fact p.Prime]
    {φ : Set.Ici (0 : ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ (n : ℕ) (τ : Fin n → (Fin d → ℚ_[p])), IsPadicSphericalCode p (Real.pi / 3) τ →
      0 ≤ ∑ j : Fin n, ∑ k : Fin n,
        φ ⟨‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖, norm_nonneg _⟩)
    (hneg : ∀ r : Set.Ici (0 : ℝ), 1 ≤ (r : ℝ) → φ r + c ≤ 0)
    (hle : φ ⟨0, le_rfl⟩ + c ≤ 1) :
    (padicKissingNumber p d : ℝ) ≤ 1 / c :=
  padicSphericalCodeMax_le_pfender_inv cos_pi_div_three_lt_one hc hpos
    (fun r hr ↦ hneg r (two_mul_one_sub_cos_pi_div_three ▸ hr)) hle

/-- **Universal-kernel upper bound on `padicKissingNumber p d`** (`ℝ → ℝ` version). -/
theorem padicKissingNumber_le_pfender_real {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ (n : ℕ) (τ : Fin n → (Fin d → ℚ_[p])), IsPadicSphericalCode p (Real.pi / 3) τ →
      0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (1 : ℝ), φ r + c ≤ 0) :
    (padicKissingNumber p d : ℝ) ≤ (φ 0 + c) / c :=
  padicKissingNumber_le_pfender hd (φ := fun r ↦ φ r.1) hc hpos fun r hr ↦ hneg r.1 hr

/-- **Universal-kernel normalized reciprocal upper bound on `padicKissingNumber p d`** (`ℝ → ℝ`
version, valid for all `d : ℕ`). -/
theorem padicKissingNumber_le_pfender_inv_real {p d : ℕ} [Fact p.Prime]
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ (n : ℕ) (τ : Fin n → (Fin d → ℚ_[p])), IsPadicSphericalCode p (Real.pi / 3) τ →
      0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖)
    (hneg : ∀ r ∈ Set.Ici (1 : ℝ), φ r + c ≤ 0) (hle : φ 0 + c ≤ 1) :
    (padicKissingNumber p d : ℝ) ≤ 1 / c :=
  padicKissingNumber_le_pfender_inv (φ := fun r ↦ φ r.1) hc hpos (fun r hr ↦ hneg r.1 hr) hle

/-- **Exact $2$-adic kissing number in positive dimension**: for every `1 ≤ d`,
`padicKissingNumber 2 d = 1`, certified from above by `padicKissingNumber_le_pfender_inv` applied
to `r ↦ if r < 1 then 0 else -1` via `‖(2 : ℚ_[2]) - 2 * piPadicInner x y‖ ≤ 2⁻¹`. -/
theorem padicKissingNumber_two_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    padicKissingNumber 2 d = 1 := by
  refine le_antisymm ?_
    (le_padicSphericalCodeMax_of_cos_lt_one cos_pi_div_three_lt_one
      (admitsPadicSphericalCode_one_of_one_le 2 hd (Real.pi / 3)))
  let φ : Set.Ici (0 : ℝ) → ℝ := fun r ↦ if (r : ℝ) < 1 then 0 else -1
  have hub : (padicKissingNumber 2 d : ℝ) ≤ 1 / (1 : ℝ) := by
    refine padicKissingNumber_le_pfender_inv (φ := φ) zero_lt_one (fun n τ hcode ↦ ?_)
      (fun r hr ↦ ?_) (by simp [φ])
    · refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
      have hdyadic : ‖(2 : ℚ_[2]) - 2 * piPadicInner (τ j) (τ k)‖ ≤ 2⁻¹ :=
        (isPadicInnerProduct_padicPi 2 d).norm_two_sub_two_mul_le_inv_two_padic_two
          (hcode.norm_eq_one j).le (hcode.norm_eq_one k).le
      have hlt : ‖(2 : ℚ_[2]) - 2 * piPadicInner (τ j) (τ k)‖ < 1 := by linarith
      simp [φ, hlt]
    · simp [φ, not_lt.mpr hr]
  rw [div_one] at hub
  exact_mod_cast hub

/-- **Exact $p$-adic kissing number in dimension `1` for odd primes**: for every prime `p ≠ 2`,
`padicKissingNumber p 1 = 2`, realized by the antipodal pair `![1, -1]`. -/
theorem padicKissingNumber_one_of_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    padicKissingNumber p 1 = 2 := by
  refine le_antisymm ?_ ?_
  · refine padicSphericalCodeMax_le fun n ⟨τ, hcode⟩ ↦ ?_
    have hinj : Function.Injective τ := hcode.injective_of_cos_lt_one cos_pi_div_three_lt_one
    classical
    let sgn : Fin n → Bool := fun j ↦ decide (τ j 0 = 1)
    have hsgn_inj : Function.Injective sgn := by
      intro j k hjk
      have hpm (i : Fin n) : τ i 0 = 1 ∨ τ i 0 = -1 := by
        have hsq : τ i 0 * τ i 0 = 1 := by
          simpa [piPadicInner_def] using hcode.inner_self_eq_one i
        exact mul_self_eq_one_iff.mp hsq
      have hval : τ j 0 = τ k 0 := by
        rcases hpm j with hj1 | hjm1 <;> rcases hpm k with hk1 | hkm1
        · rw [hj1, hk1]
        · exfalso
          have hne1 : (-1 : ℚ_[p]) ≠ 1 := by norm_num
          simp [sgn, hj1, hkm1, hne1] at hjk
        · exfalso
          have hne1 : (-1 : ℚ_[p]) ≠ 1 := by norm_num
          simp [sgn, hjm1, hk1, hne1] at hjk
        · rw [hjm1, hkm1]
      exact hinj (funext fun i ↦ Subsingleton.elim i 0 ▸ hval)
    simpa using Fintype.card_le_of_injective sgn hsgn_inj
  · refine le_padicSphericalCodeMax_of_cos_lt_one cos_pi_div_three_lt_one
      ⟨![fun _ ↦ 1, fun _ ↦ -1], ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp
    · intro j
      fin_cases j <;> simp [piPadicInner_def]
    · intro j k hjk
      rw [two_mul_one_sub_cos_pi_div_three]
      have hcoprime : p.Coprime 4 := by
        have hp_prime : p.Prime := Fact.out
        refine (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr (fun hdvd ↦ ?_)
        have hdvd2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 2)
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with hp1 | hp2
        · exact hp_prime.ne_one hp1
        · exact hp hp2
      have hnorm4 : ‖(4 : ℚ_[p])‖ = 1 := by
        change ‖((4 : ℕ) : ℚ_[p])‖ = 1
        exact (Padic.norm_natCast_eq_one_iff (p := p) (n := 4)).mpr hcoprime
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · have hval : (2 : ℚ_[p]) - 2 * piPadicInner (fun _ : Fin 1 ↦ (1 : ℚ_[p])) (fun _ ↦ -1) =
            (4 : ℚ_[p]) := by
          rw [piPadicInner_def, Fin.sum_univ_one]
          norm_num
        dsimp
        rw [hval, hnorm4]
      · have hval : (2 : ℚ_[p]) - 2 * piPadicInner (fun _ : Fin 1 ↦ (-1 : ℚ_[p])) (fun _ ↦ 1) =
            (4 : ℚ_[p]) := by
          rw [piPadicInner_def, Fin.sum_univ_one]
          norm_num
        dsimp
        rw [hval, hnorm4]
      · exact (hjk rfl).elim

end PadicKissingBound

end Papers.arxiv_2503_05654
