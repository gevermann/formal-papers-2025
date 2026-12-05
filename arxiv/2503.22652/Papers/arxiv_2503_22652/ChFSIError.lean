module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import Papers.arxiv_2503_22652.ChFSI

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inexact ChFSI Recurrence and Floating-Point Error Accumulation (`thm:deltaNChFSI`)

This module formalizes the inexact Chebyshev filtered subspace iteration recurrence
(`eqn:ChFSIrecurrenceSEPMP`) under approximate matrix-matrix multiplications and approximate
overlap inverses $D^{-1} \approx B^{-1}$, together with explicit and uniform spectral-norm
error bounds (`thm:deltaNChFSI`) and concrete floating-point instantiations:

1. **Inexact ChFSI recurrence (`inexactChFSIIter`)**: defines the three-term recurrence
   $\underline{Y}_{k+1} = a_k (D^{-1} \otimes A \otimes \underline{Y}_k) +
   b_k \underline{Y}_k + c_k \underline{Y}_{k-1}$ with $\underline{Y}_0 = X$ and
   $\underline{Y}_1 = (\sigma_1 / e)(D^{-1} A - c I) X$.
2. **Constructive error constants (`chfsiErrEta`, `chfsiErrEtaTilde`, `deltaNChFSI_mul_norm`,
   `deltaNChFSI`)**: proves $\|\underline{Y}_k - Y_k\| \le (\gamma_m \eta_k + \zeta \tilde{\eta}_k)
   \|X\|$ for arbitrary $X$ (and $\gamma_m \eta_k + \zeta \tilde{\eta}_k$ when $\|X\| \le 1$)
   where $\zeta = \|D^{-1} - B^{-1}\|$ and $\gamma_m$ bounds the relative matrix-product error.
3. **Uniform constants (`chfsiErrEtaUnif`, `chfsiErrEtaTildeUnif`, `deltaNChFSI_le_unif`,
   `deltaNChFSI_ghep_unif`)**: eliminates dependence on $(D, \otimes, \gamma_m, X)$ whenever
   $\|B\| \|D^{-1} - B^{-1}\| \le 1 / 2$ and $0 \le \gamma_m \le 1$ (both for $\|X\| \le 1$ and
   for $B$-orthonormal $X^\dagger B X = I$).
4. **Concrete IEEE-style floating-point instantiations**: `deltaNChFSI_flMatMul`,
   `deltaNChFSI_flMatMul_unif`, `deltaNChFSI_flGaussMatMul`, and
   `deltaNChFSI_flGaussMatMul_unif` via `FloatingPoint.flMatMul` and
   `FloatingPoint.flGaussMatMul`.

## Main declarations

* `Papers.«arxiv-2503.22652».inexactChFSIIter`,
  `Papers.«arxiv-2503.22652».inexactChFSIIter_zero`,
  `Papers.«arxiv-2503.22652».inexactChFSIIter_one`,
  `Papers.«arxiv-2503.22652».inexactChFSIIter_succ_succ`.
* `Papers.«arxiv-2503.22652».chfsiErrEta`, `Papers.«arxiv-2503.22652».chfsiErrEtaTilde`,
  `Papers.«arxiv-2503.22652».chfsiErrEta_nonneg`,
  `Papers.«arxiv-2503.22652».chfsiErrEtaTilde_nonneg`,
  `Papers.«arxiv-2503.22652».deltaNChFSI_mul_norm`, `Papers.«arxiv-2503.22652».deltaNChFSI`.
* `Papers.«arxiv-2503.22652».chfsiErrEtaUnif`, `Papers.«arxiv-2503.22652».chfsiErrEtaTildeUnif`,
  `Papers.«arxiv-2503.22652».chfsiErrEta_le_unif`,
  `Papers.«arxiv-2503.22652».chfsiErrEtaTilde_le_unif`,
  `Papers.«arxiv-2503.22652».deltaNChFSI_le_unif`,
  `Papers.«arxiv-2503.22652».deltaNChFSI_ghep_unif`.
* `Papers.«arxiv-2503.22652».deltaNChFSI_flMatMul`,
  `Papers.«arxiv-2503.22652».deltaNChFSI_flMatMul_unif`,
  `Papers.«arxiv-2503.22652».deltaNChFSI_flGaussMatMul`,
  `Papers.«arxiv-2503.22652».deltaNChFSI_flGaussMatMul_unif`.

## Source correspondence

Formalizes Section 3.2.1 (`eqn:ChFSIrecurrenceSEPMP`, `thm:deltaNChFSI`) and Appendix B
(`prf:deltaNChFSI`, lines 799–810) from `arXiv:2503.22652v5`. In the constructive constants
`chfsiErrEta` and `chfsiErrEtaTilde`:
- Iterating two approximate multiplications $D^{-1} \otimes (A \otimes \underline{Y}_k)$
  produces the factor $\gamma_m (2 + \gamma_m) \|D^{-1}\| \|A\| \|\underline{Y}_k\|$.
- `deltaNChFSI_mul_norm` retains $\|X^{(i)}\|$ for general $X^{(i)}$ (with `deltaNChFSI_ghep_unif`
  bounding $\|X^{(i)}\| \le \|B^{-1/2}\|$ when $X^{(i)\dagger} B X^{(i)} = I$).
- Because $\|C_j(H)\|$ depends on the step index $j$, the inhomogeneous sum retains
  $\|C_{j+1}(H)\|$ inside the summation over $j$ rather than factoring $\|C_k(H)\|$ outside
  $g_{k-1}^1$.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_22652

section InexactRecurrenceError

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Inexact ChFSI recurrence using an approximate inverse `D⁻¹` and an approximate matrix-matrix
product `mulApprox`:
`Y_under_0 = X`, `Y_under_1 = (σ_1 / e) • ((D⁻¹ * A - c I) * X)`, and
`Y_under_{k+2} = a_{k+1} • mulApprox D⁻¹ (mulApprox A Y_under_{k+1}) +
  b_{k+1} • Y_under_{k+1} + c_{k+1} • Y_under_k`. -/
def inexactChFSIIter (A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) :
    ℕ → Matrix (Fin m) (Fin n) 𝕜
  | 0 => X
  | 1 =>
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        ((D⁻¹ * A - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X)
  | k + 2 =>
      chebRecCoeffA aLow lamT lamMax (k + 1) •
          mulApprox D⁻¹ (mulApprox A
            (inexactChFSIIter A D mulApprox aLow lamT lamMax X (k + 1))) +
        chebRecCoeffB aLow lamT lamMax (k + 1) •
          inexactChFSIIter A D mulApprox aLow lamT lamMax X (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) •
          inexactChFSIIter A D mulApprox aLow lamT lamMax X k

/-- Definitional expansion of `inexactChFSIIter` at `0`. -/
@[simp, grind =]
theorem inexactChFSIIter_zero (A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) :
    inexactChFSIIter A D mulApprox aLow lamT lamMax X 0 = X := rfl

/-- Definitional expansion of `inexactChFSIIter` at `1`. -/
@[simp, grind =]
theorem inexactChFSIIter_one (A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) :
    inexactChFSIIter A D mulApprox aLow lamT lamMax X 1 =
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        ((D⁻¹ * A - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X) :=
  rfl

/-- Definitional expansion of `inexactChFSIIter` at `k + 2`. -/
@[simp, grind =]
theorem inexactChFSIIter_succ_succ (A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    inexactChFSIIter A D mulApprox aLow lamT lamMax X (k + 2) =
      chebRecCoeffA aLow lamT lamMax (k + 1) •
          mulApprox D⁻¹ (mulApprox A
            (inexactChFSIIter A D mulApprox aLow lamT lamMax X (k + 1))) +
        chebRecCoeffB aLow lamT lamMax (k + 1) •
          inexactChFSIIter A D mulApprox aLow lamT lamMax X (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) •
          inexactChFSIIter A D mulApprox aLow lamT lamMax X k := rfl

/-- Constructive error constant `η_k` multiplying the matrix-product precision parameter `γ_m`
in the inexact ChFSI error bound. -/
def chfsiErrEta (B A D : Matrix (Fin m) (Fin m) 𝕜) (γ_m aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
      let a := chebRecCoeffA aLow lamT lamMax
      let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
      let g₀ := errRecG0 (ghepOp B A) a b c h₀ r
      let sumC := ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
      (2 + γ_m) * ‖D⁻¹‖ * ‖A‖ * g₀ * sumC

/-- Definitional expansion of `chfsiErrEta` at `0`. -/
@[simp, grind =]
theorem chfsiErrEta_zero (B A D : Matrix (Fin m) (Fin m) 𝕜) (γ_m aLow lamT lamMax : ℝ) :
    chfsiErrEta B A D γ_m aLow lamT lamMax 0 = 0 := rfl

/-- Definitional expansion of `chfsiErrEta` at `r + 1`. -/
theorem chfsiErrEta_succ (B A D : Matrix (Fin m) (Fin m) 𝕜) (γ_m aLow lamT lamMax : ℝ) (r : ℕ) :
    chfsiErrEta B A D γ_m aLow lamT lamMax (r + 1) =
      let a := chebRecCoeffA aLow lamT lamMax
      let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
      let g₀ := errRecG0 (ghepOp B A) a b c h₀ r
      let sumC := ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
      (2 + γ_m) * ‖D⁻¹‖ * ‖A‖ * g₀ * sumC := rfl

/-- Constructive error constant `η̃_k` multiplying `ζ = ‖D⁻¹ - B⁻¹‖` in the inexact ChFSI
error bound. -/
def chfsiErrEtaTilde (B A D : Matrix (Fin m) (Fin m) 𝕜) (γ_m aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
      let a := chebRecCoeffA aLow lamT lamMax
      let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
      let g₀ := errRecG0 (ghepOp B A) a b c h₀ r
      let sumC := ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
      ‖A‖ * g₀ * sumC +
        g₀ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖)

/-- Definitional expansion of `chfsiErrEtaTilde` at `0`. -/
@[simp, grind =]
theorem chfsiErrEtaTilde_zero (B A D : Matrix (Fin m) (Fin m) 𝕜) (γ_m aLow lamT lamMax : ℝ) :
    chfsiErrEtaTilde B A D γ_m aLow lamT lamMax 0 = 0 := rfl

/-- Definitional expansion of `chfsiErrEtaTilde` at `r + 1`. -/
theorem chfsiErrEtaTilde_succ (B A D : Matrix (Fin m) (Fin m) 𝕜) (γ_m aLow lamT lamMax : ℝ)
    (r : ℕ) :
    chfsiErrEtaTilde B A D γ_m aLow lamT lamMax (r + 1) =
      let a := chebRecCoeffA aLow lamT lamMax
      let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
      let g₀ := errRecG0 (ghepOp B A) a b c h₀ r
      let sumC := ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
      ‖A‖ * g₀ * sumC +
        g₀ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖) := rfl

/-- Nonnegativity of `chfsiErrEta` when `0 ≤ γ_m`. -/
theorem chfsiErrEta_nonneg (B A D : Matrix (Fin m) (Fin m) 𝕜) {γ_m : ℝ} (hγ : 0 ≤ γ_m)
    (aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ chfsiErrEta B A D γ_m aLow lamT lamMax k := by
  cases k with
  | zero => simp
  | succ r =>
    rw [chfsiErrEta_succ]
    dsimp only
    have hg₀ := errRecG0_nonneg (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
      (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax)
      ((γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖) r
    have hsum : 0 ≤ ∑ j ∈ Finset.range r,
        (|chebRecCoeffA aLow lamT lamMax (j + 1)| /
          errRecG0 (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
            (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax)
            ((γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖) (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (div_nonneg (abs_nonneg _) (errRecG0_nonneg _ _ _ _ _ _)) (norm_nonneg _)
    positivity

/-- Nonnegativity of `chfsiErrEtaTilde`. -/
theorem chfsiErrEtaTilde_nonneg (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (γ_m aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k := by
  cases k with
  | zero => simp
  | succ r =>
    rw [chfsiErrEtaTilde_succ]
    dsimp only
    have hg₀ := errRecG0_nonneg (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
      (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax)
      ((γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖) r
    have hsum : 0 ≤ ∑ j ∈ Finset.range r,
        (|chebRecCoeffA aLow lamT lamMax (j + 1)| /
          errRecG0 (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
            (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax)
            ((γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖) (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (div_nonneg (abs_nonneg _) (errRecG0_nonneg _ _ _ _ _ _)) (norm_nonneg _)
    positivity

private lemma norm_real_smul_mat (r : ℝ) (M : Matrix (Fin m) (Fin n) 𝕜) :
    ‖r • M‖ = |r| * ‖M‖ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r M, norm_smul, RCLike.norm_ofReal]

/-- **General inexact ChFSI subspace construction error bound**: for `0 ≤ γ_m`, arbitrary
`X : Matrix (Fin m) (Fin n) 𝕜`, and `‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖`, the error
`Δ_k = inexactChFSIIter ... k - chfsiIter (ghepOp B A) ... k` satisfies
`‖Δ_k‖ ≤ (γ_m * chfsiErrEta ... k + ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde ... k) * ‖X‖` for every `k`. -/
theorem deltaNChFSI_mul_norm (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT) (hγ : 0 ≤ γ_m)
    (hmul : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin m) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (X : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      (γ_m * chfsiErrEta B A D γ_m aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k) * ‖X‖ := by
  cases k with
  | zero =>
    simp
  | succ r =>
    let H : Matrix (Fin m) (Fin m) 𝕜 := ghepOp B A
    let Y_exact : ℕ → Matrix (Fin m) (Fin n) 𝕜 := chfsiIter H aLow lamT lamMax X
    let Y_inexact : ℕ → Matrix (Fin m) (Fin n) 𝕜 :=
      inexactChFSIIter A D mulApprox aLow lamT lamMax X
    let Δ : ℕ → Matrix (Fin m) (Fin n) 𝕜 := fun t ↦ Y_inexact t - Y_exact t
    let a : ℕ → ℝ := chebRecCoeffA aLow lamT lamMax
    let b : ℕ → ℝ := chebRecCoeffB aLow lamT lamMax
    let c : ℕ → ℝ := chebRecCoeffC aLow lamT lamMax
    let e : ℕ → Matrix (Fin m) (Fin n) 𝕜 := fun t ↦
      mulApprox D⁻¹ (mulApprox A (Y_inexact t)) - H * Y_inexact t
    have hrec : ∀ t : ℕ, 1 ≤ t →
        Δ (t + 1) = a t • (H * Δ t) + b t • Δ t + c t • Δ (t - 1) + a t • e t := fun t ht ↦ by
      cases t with
      | zero => omega
      | succ s =>
        rw [Nat.add_sub_cancel]
        have h1 : Y_inexact (s + 2) =
            a (s + 1) • mulApprox D⁻¹ (mulApprox A (Y_inexact (s + 1))) +
              b (s + 1) • Y_inexact (s + 1) + c (s + 1) • Y_inexact s :=
          inexactChFSIIter_succ_succ A D mulApprox aLow lamT lamMax X s
        have h2 : Y_exact (s + 2) =
            a (s + 1) • (H * Y_exact (s + 1)) +
              b (s + 1) • Y_exact (s + 1) + c (s + 1) • Y_exact s :=
          chfsiIter_succ_succ H aLow lamT lamMax X s
        have hdiff : mulApprox D⁻¹ (mulApprox A (Y_inexact (s + 1))) - H * Y_exact (s + 1) =
            H * Δ (s + 1) + e (s + 1) := by
          dsimp only [Δ, e]
          rw [Matrix.mul_sub]
          abel
        dsimp only [Δ]
        rw [h1, h2]
        calc
          (a (s + 1) • mulApprox D⁻¹ (mulApprox A (Y_inexact (s + 1))) +
              b (s + 1) • Y_inexact (s + 1) + c (s + 1) • Y_inexact s) -
            (a (s + 1) • (H * Y_exact (s + 1)) +
              b (s + 1) • Y_exact (s + 1) + c (s + 1) • Y_exact s)
            = a (s + 1) • (mulApprox D⁻¹ (mulApprox A (Y_inexact (s + 1))) -
                H * Y_exact (s + 1)) +
              b (s + 1) • (Y_inexact (s + 1) - Y_exact (s + 1)) +
              c (s + 1) • (Y_inexact s - Y_exact s) := by
            simp only [smul_sub]
            abel
          _ = a (s + 1) • (H * Δ (s + 1)) + b (s + 1) • Δ (s + 1) + c (s + 1) • Δ s +
                a (s + 1) • e (s + 1) := by
            rw [hdiff, smul_add]
            dsimp only [Δ]
            abel
    have hΔ0 : ‖Δ 0‖ = 0 := by simp [Δ, Y_inexact, Y_exact]
    have hΔ1 : ‖Δ 1‖ ≤
        ‖D⁻¹ - B⁻¹‖ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖) *
          ‖X‖ := by
      let σ₁_div_e : ℝ := chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax
      let cI : Matrix (Fin m) (Fin m) 𝕜 :=
        algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)
      have hΔ1_eq : Δ 1 = σ₁_div_e • ((D⁻¹ - B⁻¹) * A * X) := by
        dsimp only [Δ, Y_inexact, Y_exact]
        rw [inexactChFSIIter_one, chfsiIter_one, ← smul_sub]
        congr 1
        change (D⁻¹ * A - cI) * X - (ghepOp B A - cI) * X = (D⁻¹ - B⁻¹) * A * X
        rw [ghepOp_def, ← Matrix.sub_mul, sub_sub_sub_cancel_right, ← Matrix.sub_mul]
      rw [hΔ1_eq, norm_real_smul_mat]
      have hnorm_prod : ‖(D⁻¹ - B⁻¹) * A * X‖ ≤ ‖D⁻¹ - B⁻¹‖ * ‖A‖ * ‖X‖ := by
        calc
          ‖(D⁻¹ - B⁻¹) * A * X‖ ≤ ‖(D⁻¹ - B⁻¹) * A‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖D⁻¹ - B⁻¹‖ * ‖A‖ * ‖X‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      calc
        |σ₁_div_e| * ‖(D⁻¹ - B⁻¹) * A * X‖ ≤ |σ₁_div_e| * (‖D⁻¹ - B⁻¹‖ * ‖A‖ * ‖X‖) :=
          mul_le_mul_of_nonneg_left hnorm_prod (abs_nonneg _)
        _ = ‖D⁻¹ - B⁻¹‖ * (|σ₁_div_e| * ‖A‖) * ‖X‖ := by ring
    let h₀ : ℝ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    let h₁ : ℕ → ℝ := fun t ↦
      h₀ * ‖Polynomial.aeval H (scaledChebPoly aLow lamT lamMax t)‖ * ‖X‖
    have hh₀ : 0 ≤ h₀ := by positivity
    have hh₁ : ∀ t : ℕ, 1 ≤ t → 0 ≤ h₁ t := fun t _ ↦
      mul_nonneg (mul_nonneg hh₀ (norm_nonneg _)) (norm_nonneg _)
    have he : ∀ t : ℕ, 1 ≤ t → ‖e t‖ ≤ h₀ * ‖Δ t‖ + h₁ t := fun t _ ↦ by
      let Yt : Matrix (Fin m) (Fin n) 𝕜 := Y_inexact t
      let Zt : Matrix (Fin m) (Fin n) 𝕜 := mulApprox A Yt
      have he_split : e t = (mulApprox D⁻¹ Zt - D⁻¹ * Zt) +
          D⁻¹ * (Zt - A * Yt) + (D⁻¹ - B⁻¹) * (A * Yt) := by
        dsimp only [e, Zt, Yt, H]
        rw [ghepOp_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      have hZt_norm : ‖Zt‖ ≤ (1 + γ_m) * ‖A‖ * ‖Yt‖ := by
        calc
          ‖Zt‖ = ‖(Zt - A * Yt) + A * Yt‖ := by rw [sub_add_cancel]
          _ ≤ ‖Zt - A * Yt‖ + ‖A * Yt‖ := norm_add_le _ _
          _ ≤ γ_m * ‖A‖ * ‖Yt‖ + ‖A‖ * ‖Yt‖ :=
            add_le_add (hmul A Yt) (Matrix.l2_opNorm_mul A Yt)
          _ = (1 + γ_m) * ‖A‖ * ‖Yt‖ := by ring
      have ht1 : ‖mulApprox D⁻¹ Zt - D⁻¹ * Zt‖ ≤ γ_m * (1 + γ_m) * ‖D⁻¹‖ * ‖A‖ * ‖Yt‖ := by
        calc
          ‖mulApprox D⁻¹ Zt - D⁻¹ * Zt‖ ≤ γ_m * ‖D⁻¹‖ * ‖Zt‖ := hmul D⁻¹ Zt
          _ ≤ γ_m * ‖D⁻¹‖ * ((1 + γ_m) * ‖A‖ * ‖Yt‖) :=
            mul_le_mul_of_nonneg_left hZt_norm (by positivity)
          _ = γ_m * (1 + γ_m) * ‖D⁻¹‖ * ‖A‖ * ‖Yt‖ := by ring
      have ht2 : ‖D⁻¹ * (Zt - A * Yt)‖ ≤ γ_m * ‖D⁻¹‖ * ‖A‖ * ‖Yt‖ := by
        calc
          ‖D⁻¹ * (Zt - A * Yt)‖ ≤ ‖D⁻¹‖ * ‖Zt - A * Yt‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖D⁻¹‖ * (γ_m * ‖A‖ * ‖Yt‖) :=
            mul_le_mul_of_nonneg_left (hmul A Yt) (norm_nonneg _)
          _ = γ_m * ‖D⁻¹‖ * ‖A‖ * ‖Yt‖ := by ring
      have ht3 : ‖(D⁻¹ - B⁻¹) * (A * Yt)‖ ≤ ‖D⁻¹ - B⁻¹‖ * ‖A‖ * ‖Yt‖ := by
        calc
          ‖(D⁻¹ - B⁻¹) * (A * Yt)‖ ≤ ‖D⁻¹ - B⁻¹‖ * ‖A * Yt‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖D⁻¹ - B⁻¹‖ * (‖A‖ * ‖Yt‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul A Yt) (norm_nonneg _)
          _ = ‖D⁻¹ - B⁻¹‖ * ‖A‖ * ‖Yt‖ := by ring
      have het_Yt : ‖e t‖ ≤ h₀ * ‖Yt‖ := by
        calc
          ‖e t‖ ≤ ‖(mulApprox D⁻¹ Zt - D⁻¹ * Zt) + D⁻¹ * (Zt - A * Yt)‖ +
              ‖(D⁻¹ - B⁻¹) * (A * Yt)‖ := by rw [he_split]; exact norm_add_le _ _
          _ ≤ ‖mulApprox D⁻¹ Zt - D⁻¹ * Zt‖ + ‖D⁻¹ * (Zt - A * Yt)‖ +
              ‖(D⁻¹ - B⁻¹) * (A * Yt)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ γ_m * (1 + γ_m) * ‖D⁻¹‖ * ‖A‖ * ‖Yt‖ + γ_m * ‖D⁻¹‖ * ‖A‖ * ‖Yt‖ +
              ‖D⁻¹ - B⁻¹‖ * ‖A‖ * ‖Yt‖ := by linarith
          _ = h₀ * ‖Yt‖ := by dsimp only [h₀]; ring
      have hYt_le : ‖Yt‖ ≤
          ‖Δ t‖ + ‖Polynomial.aeval H (scaledChebPoly aLow lamT lamMax t)‖ * ‖X‖ := by
        have hYt_eq : Yt = Δ t + Y_exact t := (sub_add_cancel Yt (Y_exact t)).symm
        have htri : ‖Yt‖ ≤ ‖Δ t‖ + ‖Y_exact t‖ := by
          rw [hYt_eq]
          exact norm_add_le (Δ t) (Y_exact t)
        have hYex_norm :
            ‖Y_exact t‖ ≤ ‖Polynomial.aeval H (scaledChebPoly aLow lamT lamMax t)‖ * ‖X‖ := by
          dsimp only [Y_exact]
          rw [chfsiIter_eq_aeval H h ha X t]
          exact Matrix.l2_opNorm_mul _ _
        linarith
      have hmul_Yt : h₀ * ‖Yt‖ ≤
          h₀ * (‖Δ t‖ + ‖Polynomial.aeval H (scaledChebPoly aLow lamT lamMax t)‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left hYt_le hh₀
      have hlin_h1 :
          h₀ * (‖Δ t‖ + ‖Polynomial.aeval H (scaledChebPoly aLow lamT lamMax t)‖ * ‖X‖) =
          h₀ * ‖Δ t‖ + h₁ t := by
        dsimp only [h₁]
        ring
      linarith
    have hrec_le := norm_errRec_le hrec he hh₁ r
    let g₀ : ℝ := errRecG0 H a b c h₀ r
    let sumC : ℝ := ∑ j ∈ Finset.range r,
      (|a (j + 1)| / errRecG0 H a b c h₀ (j + 1)) *
        ‖Polynomial.aeval H (scaledChebPoly aLow lamT lamMax (j + 1))‖
    have hg₀_nonneg : 0 ≤ g₀ := errRecG0_nonneg H a b c h₀ r
    have hsum_eq : ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 H a b c h₀ (j + 1)) * h₁ (j + 1) = h₀ * sumC * ‖X‖ := by
      dsimp only [h₁, sumC]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hΔ0, zero_add, hsum_eq] at hrec_le
    rw [chfsiErrEta_succ, chfsiErrEtaTilde_succ]
    dsimp only
    change ‖Δ (r + 1)‖ ≤
      (γ_m * ((2 + γ_m) * ‖D⁻¹‖ * ‖A‖ * g₀ * sumC) +
        ‖D⁻¹ - B⁻¹‖ * (‖A‖ * g₀ * sumC +
          g₀ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖))) * ‖X‖
    have hsumC_nonneg : 0 ≤ sumC := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (abs_nonneg _) (errRecG0_nonneg _ _ _ _ _ _)) (norm_nonneg _)
    calc
      ‖Δ (r + 1)‖ ≤ g₀ * (‖Δ 1‖ + h₀ * sumC * ‖X‖) := hrec_le
      _ ≤ g₀ * (‖D⁻¹ - B⁻¹‖ *
              (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖) * ‖X‖ +
            h₀ * sumC * ‖X‖) := by gcongr
      _ = (γ_m * ((2 + γ_m) * ‖D⁻¹‖ * ‖A‖ * g₀ * sumC) +
            ‖D⁻¹ - B⁻¹‖ * (‖A‖ * g₀ * sumC +
              g₀ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖))) * ‖X‖ := by
          dsimp only [h₀]
          ring

/-- **Inexact ChFSI subspace construction error bound**: for `0 ≤ γ_m`, `‖X‖ ≤ 1`, and
`‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖`, the error
`Δ_k = inexactChFSIIter ... k - chfsiIter (ghepOp B A) ... k` satisfies
`‖Δ_k‖ ≤ γ_m * chfsiErrEta ... k + ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde ... k` for every `k : ℕ`. -/
theorem deltaNChFSI (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT) (hγ : 0 ≤ γ_m)
    (hmul : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin m) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    {X : Matrix (Fin m) (Fin n) 𝕜} (hX : ‖X‖ ≤ 1) (k : ℕ) :
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      γ_m * chfsiErrEta B A D γ_m aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k := by
  have hmain := deltaNChFSI_mul_norm B A D mulApprox h ha hγ hmul X k
  have hcoeff_nn : 0 ≤ γ_m * chfsiErrEta B A D γ_m aLow lamT lamMax k +
      ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k :=
    add_nonneg (mul_nonneg hγ (chfsiErrEta_nonneg B A D hγ aLow lamT lamMax k))
      (mul_nonneg (norm_nonneg _) (chfsiErrEtaTilde_nonneg B A D γ_m aLow lamT lamMax k))
  exact hmain.trans ((mul_le_mul_of_nonneg_left hX hcoeff_nn).trans_eq (mul_one _))

private lemma norm_inv_sub_and_norm_inv_le_of_close {B D : Matrix (Fin m) (Fin m) 𝕜}
    (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2) :
    ‖D⁻¹ - B⁻¹‖ ≤ (1 / 2) * ‖B⁻¹‖ ∧ ‖D⁻¹‖ ≤ (3 / 2) * ‖B⁻¹‖ := by
  by_cases hm : 0 < m
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hcond : 1 ≤ ‖B‖ * ‖B⁻¹‖ := by
      simpa only [Matrix.l2CondNumber_def] using Matrix.one_le_l2CondNumber hB
    have hB_pos : 0 < ‖B‖ := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (norm_nonneg B), zero_mul] at hcond
      linarith
    have hBinv_ge : ‖B‖⁻¹ ≤ ‖B⁻¹‖ := (inv_le_iff_one_le_mul₀' hB_pos).2 hcond
    have hzeta : ‖D⁻¹ - B⁻¹‖ ≤ (1 / 2) * ‖B⁻¹‖ := by
      have h1 : ‖D⁻¹ - B⁻¹‖ ≤ (1 / 2) / ‖B‖ := (le_div_iff₀' hB_pos).2 hclose
      calc
        ‖D⁻¹ - B⁻¹‖ ≤ (1 / 2) * ‖B‖⁻¹ := by simpa [div_eq_mul_inv] using h1
        _ ≤ (1 / 2) * ‖B⁻¹‖ := mul_le_mul_of_nonneg_left hBinv_ge (by norm_num)
    have hDinv : ‖D⁻¹‖ ≤ (3 / 2) * ‖B⁻¹‖ := by
      have htri : ‖B⁻¹ + (D⁻¹ - B⁻¹)‖ ≤ ‖B⁻¹‖ + ‖D⁻¹ - B⁻¹‖ := norm_add_le B⁻¹ (D⁻¹ - B⁻¹)
      rw [add_sub_cancel] at htri
      linarith
    exact ⟨hzeta, hDinv⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) 𝕜, ‖M‖ = 0 := fun M ↦ by
      rw [Matrix.l2_opNorm_def]
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_) (norm_nonneg _)
      have hv : v = 0 := by ext i; exact Fin.elim0 i
      rw [hv, map_zero, norm_zero, zero_mul]
    rw [h0 (D⁻¹ - B⁻¹), h0 B⁻¹, h0 D⁻¹]
    norm_num

private lemma errRecG0_mono_h0 (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ)
    {h₀ h₀' : ℝ} (hh₀ : 0 ≤ h₀) (hle : h₀ ≤ h₀') (k : ℕ) :
    errRecG0 H a b c h₀ k ≤ errRecG0 H a b c h₀' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [errRecG0_succ, errRecG0_succ]
    have hstep : ‖errRecStepMat H (a (k + 1)) (b (k + 1)) (c (k + 1)) h₀‖ ≤
        ‖errRecStepMat H (a (k + 1)) (b (k + 1)) (c (k + 1)) h₀'‖ := by
      refine l2_opNorm_mono_of_entryAbs_le fun i j ↦ ?_
      rw [Matrix.entryAbs_apply, errRecStepMat_def, errRecStepMat_def]
      fin_cases i <;> fin_cases j
      · change |(|a (k + 1)| * ‖H‖ + |b (k + 1)| + |a (k + 1)| * h₀)| ≤
          |a (k + 1)| * ‖H‖ + |b (k + 1)| + |a (k + 1)| * h₀'
        have hnn : 0 ≤ |a (k + 1)| * ‖H‖ + |b (k + 1)| + |a (k + 1)| * h₀ := by positivity
        rw [abs_of_nonneg hnn]
        gcongr
      · simp
      · simp
      · simp
    exact mul_le_mul hstep ih (errRecG0_nonneg H a b c h₀ k) (norm_nonneg _)

/-- Uniform error constant `η_k^{\mathrm{unif}}` independent of `(D, mulApprox, γ_m, X)`. -/
def chfsiErrEtaUnif (B A : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
      let a := chebRecCoeffA aLow lamT lamMax
      let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀ := 5 * ‖B⁻¹‖ * ‖A‖
      let g₀ := errRecG0 (ghepOp B A) a b c h₀ r
      let sumC := ∑ j ∈ Finset.range r,
        |a (j + 1)| *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
      (9 / 2) * ‖B⁻¹‖ * ‖A‖ * g₀ * sumC

/-- Uniform error constant `η̃_k^{\mathrm{unif}}` independent of `(D, mulApprox, γ_m, X)`. -/
def chfsiErrEtaTildeUnif (B A : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
      let a := chebRecCoeffA aLow lamT lamMax
      let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀ := 5 * ‖B⁻¹‖ * ‖A‖
      let g₀ := errRecG0 (ghepOp B A) a b c h₀ r
      let sumC := ∑ j ∈ Finset.range r,
        |a (j + 1)| *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
      ‖A‖ * g₀ * sumC +
        g₀ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖)

private lemma errRecG0_and_sumC_le_unif (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {γ_m : ℝ} (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1) (aLow lamT lamMax : ℝ) (r : ℕ) :
    let a := chebRecCoeffA aLow lamT lamMax
    let b := chebRecCoeffB aLow lamT lamMax
    let c := chebRecCoeffC aLow lamT lamMax
    let h₀ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    let h₀_u := 5 * ‖B⁻¹‖ * ‖A‖
    ‖D⁻¹‖ ≤ (3 / 2) * ‖B⁻¹‖ ∧
      errRecG0 (ghepOp B A) a b c h₀ r ≤ errRecG0 (ghepOp B A) a b c h₀_u r ∧
      ∑ j ∈ Finset.range r,
          (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
            ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ ≤
        ∑ j ∈ Finset.range r,
          |a (j + 1)| *
            ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ := by
  dsimp only
  obtain ⟨hzeta, hDinv⟩ := norm_inv_sub_and_norm_inv_le_of_close hB hclose
  let h₀ : ℝ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
  let h₀_u : ℝ := 5 * ‖B⁻¹‖ * ‖A‖
  have hh₀_le : h₀ ≤ h₀_u := by
    dsimp only [h₀, h₀_u]
    have h1 : γ_m * (2 + γ_m) * ‖D⁻¹‖ ≤ 3 * ((3 / 2) * ‖B⁻¹‖) := by
      calc
        γ_m * (2 + γ_m) * ‖D⁻¹‖ ≤ 1 * (2 + 1) * ((3 / 2) * ‖B⁻¹‖) := by gcongr
        _ = 3 * ((3 / 2) * ‖B⁻¹‖) := by ring
    calc
      (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖ ≤
          (3 * ((3 / 2) * ‖B⁻¹‖) + (1 / 2) * ‖B⁻¹‖) * ‖A‖ := by gcongr
      _ = 5 * ‖B⁻¹‖ * ‖A‖ := by ring
  let a := chebRecCoeffA aLow lamT lamMax
  let b := chebRecCoeffB aLow lamT lamMax
  let c := chebRecCoeffC aLow lamT lamMax
  have hg₀_le : errRecG0 (ghepOp B A) a b c h₀ r ≤ errRecG0 (ghepOp B A) a b c h₀_u r :=
    errRecG0_mono_h0 (ghepOp B A) a b c (by positivity) hh₀_le r
  have hsum_le : ∑ j ∈ Finset.range r,
      (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
        ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ ≤
      ∑ j ∈ Finset.range r,
        |a (j + 1)| *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hg_ge : 1 ≤ errRecG0 (ghepOp B A) a b c h₀ (j + 1) :=
      one_le_errRecG0 (ghepOp B A) a b c h₀ (j + 1)
    exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hg_ge) (norm_nonneg _)
  exact ⟨hDinv, hg₀_le, hsum_le⟩

/-- Uniform upper bound `chfsiErrEta B A D γ_m ... k ≤ chfsiErrEtaUnif B A ... k` when
`IsUnit B`, `‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, and `0 ≤ γ_m ≤ 1`. -/
theorem chfsiErrEta_le_unif (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {γ_m : ℝ} (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1) (aLow lamT lamMax : ℝ) (k : ℕ) :
    chfsiErrEta B A D γ_m aLow lamT lamMax k ≤
      chfsiErrEtaUnif B A aLow lamT lamMax k := by
  cases k with
  | zero => simp [chfsiErrEtaUnif]
  | succ r =>
    obtain ⟨hDinv, hg₀_le, hsum_le⟩ :=
      errRecG0_and_sumC_le_unif B A D hB hclose hγ₀ hγ₁ aLow lamT lamMax r
    let a := chebRecCoeffA aLow lamT lamMax
    let b := chebRecCoeffB aLow lamT lamMax
    let c := chebRecCoeffC aLow lamT lamMax
    let h₀ : ℝ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    let h₀_u : ℝ := 5 * ‖B⁻¹‖ * ‖A‖
    have hcoeff : (2 + γ_m) * ‖D⁻¹‖ ≤ (9 / 2) * ‖B⁻¹‖ := by
      calc
        (2 + γ_m) * ‖D⁻¹‖ ≤ (2 + 1) * ((3 / 2) * ‖B⁻¹‖) := by gcongr
        _ = (9 / 2) * ‖B⁻¹‖ := by ring
    rw [chfsiErrEta_succ]
    change (2 + γ_m) * ‖D⁻¹‖ * ‖A‖ * errRecG0 (ghepOp B A) a b c h₀ r * _ ≤
      (9 / 2) * ‖B⁻¹‖ * ‖A‖ * errRecG0 (ghepOp B A) a b c h₀_u r * _
    have hg₀_nn := errRecG0_nonneg (ghepOp B A) a b c h₀ r
    have hg₀_u_nn := errRecG0_nonneg (ghepOp B A) a b c h₀_u r
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (div_nonneg (abs_nonneg _) (errRecG0_nonneg _ _ _ _ _ _)) (norm_nonneg _)
    calc
      (2 + γ_m) * ‖D⁻¹‖ * ‖A‖ * errRecG0 (ghepOp B A) a b c h₀ r *
          ∑ j ∈ Finset.range r, (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
            ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
        ≤ (9 / 2) * ‖B⁻¹‖ * ‖A‖ * errRecG0 (ghepOp B A) a b c h₀_u r *
            ∑ j ∈ Finset.range r, (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
              ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ := by
          gcongr
      _ ≤ (9 / 2) * ‖B⁻¹‖ * ‖A‖ * errRecG0 (ghepOp B A) a b c h₀_u r *
            ∑ j ∈ Finset.range r, |a (j + 1)| *
              ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ := by
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Uniform upper bound `chfsiErrEtaTilde B A D γ_m ... k ≤ chfsiErrEtaTildeUnif B A ... k` when
`IsUnit B`, `‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, and `0 ≤ γ_m ≤ 1`. -/
theorem chfsiErrEtaTilde_le_unif (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {γ_m : ℝ} (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1) (aLow lamT lamMax : ℝ) (k : ℕ) :
    chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k ≤
      chfsiErrEtaTildeUnif B A aLow lamT lamMax k := by
  cases k with
  | zero => simp [chfsiErrEtaTildeUnif]
  | succ r =>
    obtain ⟨_, hg₀_le, hsum_le⟩ :=
      errRecG0_and_sumC_le_unif B A D hB hclose hγ₀ hγ₁ aLow lamT lamMax r
    let a := chebRecCoeffA aLow lamT lamMax
    let b := chebRecCoeffB aLow lamT lamMax
    let c := chebRecCoeffC aLow lamT lamMax
    let h₀ : ℝ := (γ_m * (2 + γ_m) * ‖D⁻¹‖ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    let h₀_u : ℝ := 5 * ‖B⁻¹‖ * ‖A‖
    rw [chfsiErrEtaTilde_succ]
    change ‖A‖ * errRecG0 (ghepOp B A) a b c h₀ r * _ +
        errRecG0 (ghepOp B A) a b c h₀ r *
          (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖) ≤
      ‖A‖ * errRecG0 (ghepOp B A) a b c h₀_u r * _ +
        errRecG0 (ghepOp B A) a b c h₀_u r *
          (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖A‖)
    have hg₀_nn := errRecG0_nonneg (ghepOp B A) a b c h₀ r
    have hg₀_u_nn := errRecG0_nonneg (ghepOp B A) a b c h₀_u r
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (div_nonneg (abs_nonneg _) (errRecG0_nonneg _ _ _ _ _ _)) (norm_nonneg _)
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hg₀_le (by positivity))
    calc
      ‖A‖ * errRecG0 (ghepOp B A) a b c h₀ r *
          ∑ j ∈ Finset.range r, (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
            ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖
        ≤ ‖A‖ * errRecG0 (ghepOp B A) a b c h₀_u r *
            ∑ j ∈ Finset.range r, (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
              ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ := by
          gcongr
      _ ≤ ‖A‖ * errRecG0 (ghepOp B A) a b c h₀_u r *
            ∑ j ∈ Finset.range r, |a (j + 1)| *
              ‖Polynomial.aeval (ghepOp B A) (scaledChebPoly aLow lamT lamMax (j + 1))‖ := by
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Uniform inexact ChFSI error bound**: when `IsUnit B`,
`‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, `0 ≤ γ_m ≤ 1`, and `‖X‖ ≤ 1`, the recurrence error satisfies
`‖inexactChFSIIter ... k - chfsiIter (ghepOp B A) ... k‖ ≤
  γ_m * chfsiErrEtaUnif ... k + ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTildeUnif ... k`
with constants independent of `(D, mulApprox, γ_m, X)`. -/
theorem deltaNChFSI_le_unif (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1)
    (hmul : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin m) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    {X : Matrix (Fin m) (Fin n) 𝕜} (hX : ‖X‖ ≤ 1) (k : ℕ) :
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      γ_m * chfsiErrEtaUnif B A aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTildeUnif B A aLow lamT lamMax k := by
  have hmain := deltaNChFSI B A D mulApprox h ha hγ₀ hmul hX k
  have heta := chfsiErrEta_le_unif B A D hB hclose hγ₀ hγ₁ aLow lamT lamMax k
  have hetat := chfsiErrEtaTilde_le_unif B A D hB hclose hγ₀ hγ₁ aLow lamT lamMax k
  exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_left heta hγ₀)
    (mul_le_mul_of_nonneg_left hetat (norm_nonneg _)))

/-- **Concrete real floating-point ChFSI error bound** (`FloatingPoint.flMatMul`):
for rounding schedules `δ, η` bounded by unit roundoff `u` with `0 ≤ u` and `m * u < 1`,
`deltaNChFSI` holds with `γ_m = m^2 * u / (1 - m * u)`. -/
theorem deltaNChFSI_flMatMul (B A D : Matrix (Fin m) (Fin m) ℝ)
    (δ η : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ → Fin m → Fin n → Fin m → ℝ)
    {aLow lamT lamMax u : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1)
    (hδ : ∀ M Y i j l, |δ M Y i j l| ≤ u) (hη : ∀ M Y i j l, |η M Y i j l| ≤ u)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : ‖X‖ ≤ 1) (k : ℕ) :
    let mulApprox : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ →
        Matrix (Fin m) (Fin n) ℝ :=
      fun M Y ↦ FloatingPoint.flMatMul M Y (δ M Y) (η M Y)
    let γ_m : ℝ := (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u)
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      γ_m * chfsiErrEta B A D γ_m aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k := by
  dsimp only
  have hden : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
  have hγ : 0 ≤ (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u) := by positivity
  refine deltaNChFSI B A D _ h ha hγ (fun M Y ↦ ?_) hX k
  rw [norm_sub_rev]
  exact fpErrorMatmul_real M Y (δ M Y) (η M Y) hu hmu (hδ M Y) (hη M Y)

/-- **Concrete complex Gauss-multiplication ChFSI error bound** (`FloatingPoint.flGaussMatMul`):
for Gauss rounding schedules `ρ` bounded by unit roundoff `u` with `0 ≤ u` and `(m + 4) * u < 1`,
`deltaNChFSI` holds with `γ_m = 12 * m * (m + 4) * u / (1 - (m + 4) * u)`. -/
theorem deltaNChFSI_flGaussMatMul (B A D : Matrix (Fin m) (Fin m) ℂ)
    (ρ : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin n) ℂ →
      FloatingPoint.GaussMatMulRound (Fin m) (Fin n) m)
    {aLow lamT lamMax u : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hu : 0 ≤ u) (hmu : ((m + 4 : ℕ) : ℝ) * u < 1)
    (hρ : ∀ M Y, (ρ M Y).BoundedBy u)
    {X : Matrix (Fin m) (Fin n) ℂ} (hX : ‖X‖ ≤ 1) (k : ℕ) :
    let mulApprox : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin n) ℂ →
        Matrix (Fin m) (Fin n) ℂ :=
      fun M Y ↦ FloatingPoint.flGaussMatMul
        (M.map Complex.re) (M.map Complex.im) (Y.map Complex.re) (Y.map Complex.im) (ρ M Y)
    let γ_m : ℝ := 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u)
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      γ_m * chfsiErrEta B A D γ_m aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k := by
  dsimp only
  have hden : 0 < 1 - ((m + 4 : ℕ) : ℝ) * u := sub_pos.mpr hmu
  have hγ : 0 ≤ 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u) := by
    positivity
  refine deltaNChFSI B A D _ h ha hγ (fun M Y ↦ ?_) hX k
  rw [norm_sub_rev]
  exact fpErrorMatmul_complex M Y (ρ M Y) hu hmu (hρ M Y)

/-- **Uniform real floating-point ChFSI error bound**: combines `deltaNChFSI_flMatMul` with
`deltaNChFSI_le_unif` when `IsUnit B`, `‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, and `γ_m ≤ 1`. -/
theorem deltaNChFSI_flMatMul_unif (B A D : Matrix (Fin m) (Fin m) ℝ)
    (δ η : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ → Fin m → Fin n → Fin m → ℝ)
    {aLow lamT lamMax u : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1)
    (hγ₁ : (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u) ≤ 1)
    (hδ : ∀ M Y i j l, |δ M Y i j l| ≤ u) (hη : ∀ M Y i j l, |η M Y i j l| ≤ u)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : ‖X‖ ≤ 1) (k : ℕ) :
    let mulApprox : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ →
        Matrix (Fin m) (Fin n) ℝ :=
      fun M Y ↦ FloatingPoint.flMatMul M Y (δ M Y) (η M Y)
    let γ_m : ℝ := (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u)
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      γ_m * chfsiErrEtaUnif B A aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTildeUnif B A aLow lamT lamMax k := by
  dsimp only
  have hden : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
  have hγ₀ : 0 ≤ (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u) := by positivity
  refine deltaNChFSI_le_unif B A D _ h ha hB hclose hγ₀ hγ₁ (fun M Y ↦ ?_) hX k
  rw [norm_sub_rev]
  exact fpErrorMatmul_real M Y (δ M Y) (η M Y) hu hmu (hδ M Y) (hη M Y)

/-- **Uniform complex Gauss-multiplication ChFSI error bound**: combines
`deltaNChFSI_flGaussMatMul` with `deltaNChFSI_le_unif` when `IsUnit B`,
`‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, and `γ_m ≤ 1`. -/
theorem deltaNChFSI_flGaussMatMul_unif (B A D : Matrix (Fin m) (Fin m) ℂ)
    (ρ : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin n) ℂ →
      FloatingPoint.GaussMatMulRound (Fin m) (Fin n) m)
    {aLow lamT lamMax u : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hu : 0 ≤ u) (hmu : ((m + 4 : ℕ) : ℝ) * u < 1)
    (hγ₁ : 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u) ≤ 1)
    (hρ : ∀ M Y, (ρ M Y).BoundedBy u)
    {X : Matrix (Fin m) (Fin n) ℂ} (hX : ‖X‖ ≤ 1) (k : ℕ) :
    let mulApprox : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin n) ℂ →
        Matrix (Fin m) (Fin n) ℂ :=
      fun M Y ↦ FloatingPoint.flGaussMatMul
        (M.map Complex.re) (M.map Complex.im) (Y.map Complex.re) (Y.map Complex.im) (ρ M Y)
    let γ_m : ℝ := 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u)
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      γ_m * chfsiErrEtaUnif B A aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTildeUnif B A aLow lamT lamMax k := by
  dsimp only
  have hden : 0 < 1 - ((m + 4 : ℕ) : ℝ) * u := sub_pos.mpr hmu
  have hγ₀ : 0 ≤ 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u) := by
    positivity
  refine deltaNChFSI_le_unif B A D _ h ha hB hclose hγ₀ hγ₁ (fun M Y ↦ ?_) hX k
  rw [norm_sub_rev]
  exact fpErrorMatmul_complex M Y (ρ M Y) hu hmu (hρ M Y)

/-- **Uniform inexact ChFSI error bound for `B`-orthonormal trial bases**: when `B.PosDef`,
`‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, `0 ≤ γ_m ≤ 1`, and `Xᴴ * B * X = 1` (without any Euclidean `‖X‖ ≤ 1`
restriction), the recurrence error satisfies
`‖inexactChFSIIter ... k - chfsiIter (ghepOp B A) ... k‖ ≤
  γ_m * (‖(CFC.sqrt B)⁻¹‖ * chfsiErrEtaUnif B A aLow lamT lamMax k) +
  ‖D⁻¹ - B⁻¹‖ * (‖(CFC.sqrt B)⁻¹‖ * chfsiErrEtaTildeUnif B A aLow lamT lamMax k)`. -/
theorem deltaNChFSI_ghep_unif (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hB : B.PosDef) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1)
    (hmul : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin m) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    {X : Matrix (Fin m) (Fin n) 𝕜} (hX : Xᴴ * B * X = 1) (k : ℕ) :
    ‖inexactChFSIIter A D mulApprox aLow lamT lamMax X k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      γ_m * (‖(CFC.sqrt B)⁻¹‖ * chfsiErrEtaUnif B A aLow lamT lamMax k) +
        ‖D⁻¹ - B⁻¹‖ * (‖(CFC.sqrt B)⁻¹‖ * chfsiErrEtaTildeUnif B A aLow lamT lamMax k) := by
  have hB_unit : IsUnit B :=
    (Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB.det_pos.ne')
  have hS_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS_det : IsUnit (CFC.sqrt B).det := isUnit_iff_ne_zero.2 fun h0 ↦
    hB.det_pos.ne' (by rw [← hS_sq, Matrix.det_mul, h0, zero_mul])
  have hX_hat : (CFC.sqrt B * X)ᴴ * (CFC.sqrt B * X) = 1 :=
    (conjTranspose_cfcSqrt_mul hB X).trans hX
  have hX_hat_norm : ‖CFC.sqrt B * X‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hX_hat, one_pow]
      exact Matrix.l2_opNorm_one_le)
  have hX_norm : ‖X‖ ≤ ‖(CFC.sqrt B)⁻¹‖ := by
    have hX_eq : X = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * X) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    rw [hX_eq]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_left hX_hat_norm (norm_nonneg _)).trans_eq (mul_one _))
  have hmain := deltaNChFSI_mul_norm B A D mulApprox h ha hγ₀ hmul X k
  have heta := chfsiErrEta_le_unif B A D hB_unit hclose hγ₀ hγ₁ aLow lamT lamMax k
  have hetat := chfsiErrEtaTilde_le_unif B A D hB_unit hclose hγ₀ hγ₁ aLow lamT lamMax k
  have hcoeff_nn : 0 ≤ γ_m * chfsiErrEta B A D γ_m aLow lamT lamMax k +
      ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k :=
    add_nonneg (mul_nonneg hγ₀ (chfsiErrEta_nonneg B A D hγ₀ aLow lamT lamMax k))
      (mul_nonneg (norm_nonneg _) (chfsiErrEtaTilde_nonneg B A D γ_m aLow lamT lamMax k))
  have hstep1 : (γ_m * chfsiErrEta B A D γ_m aLow lamT lamMax k +
      ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTilde B A D γ_m aLow lamT lamMax k) * ‖X‖ ≤
      (γ_m * chfsiErrEtaUnif B A aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * chfsiErrEtaTildeUnif B A aLow lamT lamMax k) * ‖(CFC.sqrt B)⁻¹‖ :=
    mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left heta hγ₀)
        (mul_le_mul_of_nonneg_left hetat (norm_nonneg _)))
      hX_norm (norm_nonneg _)
      (hcoeff_nn.trans (add_le_add (mul_le_mul_of_nonneg_left heta hγ₀)
        (mul_le_mul_of_nonneg_left hetat (norm_nonneg _))))
  exact hmain.trans (hstep1.trans_eq (by ring))

end InexactRecurrenceError

end Papers.arxiv_2503_22652
