module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Convex.Basic

/-!
# LTI SISO Plant Model, Standing Assumptions, and Auxiliary Regressor Reformulation

This module formalizes Section II of Mohamad T. Shahab, *"Adaptive Control
with Set-Point Tracking and Linear-like Closed-loop Behavior"* (`arXiv:2508.12225v1`):

1. **Discrete-time LTI SISO plant (`plantA`, `plantB`, `plantDenomPoly`, `plantNumerPoly`,
   `IsPlantTrajectory`, `IsPlantTrajectoryFrom`)**: the $n$-th order plant
   $y(t+1) = \sum_{j=1}^n a_j y(t-j+1) + \sum_{j=1}^n b_j u(t-j+1) + w(t)$ (bi-infinite for
   $t \in \mathbb{Z}$, or causal from initial time $t_0$ for $t \ge t_0$),
   parameterized by $\theta = [a_1, \dots, a_n, b_1, \dots, b_n]^\top \in \mathbb{R}^{2n}$, with
   associated polynomials $z^n \mathbf{A}_\theta(z^{-1})$ and $z^n \mathbf{B}_\theta(z^{-1})$.
2. **Standing assumptions (`IsAdmissibleParamSet`, `HasNonzeroStaticGain`)**: convexity,
   compactness, and pointwise polynomial coprimeness of $\mathcal{S} \subset \mathbb{R}^{2n}$,
   together with nonzero DC gain $\mathbf{B}_\theta(1) \neq 0$.
3. **Lifting matrix $\mathcal{V}_n$, auxiliary set $\overline{\mathcal{S}}$, and regressor form
   (`liftingMatrix`, `liftParam`, `auxParamSet`, `regressorVec`,
   `auxOutput_eq_inner_regressor`)**: invertible $(2n+1) \times (2n+1)$ lifting matrix
   $\mathcal{V}_n$ with $\det \mathcal{V}_n = (-1)^n$, image set $\overline{\mathcal{S}}$,
   auxiliary regressor representation $\overline{y}(t+1) = \psi(t)^\top \theta^* +
   \overline{w}(t)$, and proofs that $\overline{\mathcal{S}}$ preserves compactness, convexity,
   coprimeness of $z^{n+1} \overline{\mathbf{A}}_{\theta^*}(z^{-1})$ and
   $z^n \mathbf{B}_{\theta^*}(z^{-1})$, and nonzero static gain.

## Main declarations

- `Papers.arxiv_2508_12225.plantA`, `Papers.arxiv_2508_12225.plantB`,
  `Papers.arxiv_2508_12225.plantDenomPoly`, `Papers.arxiv_2508_12225.plantNumerPoly`,
  `Papers.arxiv_2508_12225.IsPlantTrajectory`, `Papers.arxiv_2508_12225.IsPlantTrajectoryFrom`.
- `Papers.arxiv_2508_12225.IsAdmissibleParamSet`,
  `Papers.arxiv_2508_12225.HasNonzeroStaticGain`.
- `Papers.arxiv_2508_12225.liftingMatrix`, `Papers.arxiv_2508_12225.det_liftingMatrix`,
  `Papers.arxiv_2508_12225.isUnit_liftingMatrix`, `Papers.arxiv_2508_12225.liftParam`,
  `Papers.arxiv_2508_12225.auxParamSet`, `Papers.arxiv_2508_12225.auxDenomPoly`,
  `Papers.arxiv_2508_12225.auxNumerPoly`.
- `Papers.arxiv_2508_12225.trackingError`, `Papers.arxiv_2508_12225.diffInput`,
  `Papers.arxiv_2508_12225.diffDisturbance`, `Papers.arxiv_2508_12225.regressorVec`,
  `Papers.arxiv_2508_12225.auxOutput_eq_inner_regressor`.
- `Papers.arxiv_2508_12225.isCompact_auxParamSet`,
  `Papers.arxiv_2508_12225.convex_auxParamSet`,
  `Papers.arxiv_2508_12225.isCoprime_auxPoly_of_mem_auxParamSet`,
  `Papers.arxiv_2508_12225.auxStaticGain_ne_zero`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`), Section II:
  - `\label{plant1}` (lines 464–475): `IsPlantTrajectory`, `IsPlantTrajectoryFrom`.
  - `\label{assume1}` (lines 506–511): `IsAdmissibleParamSet`.
  - `\label{assm2}` (lines 528–530): `HasNonzeroStaticGain`.
  - `\label{tracking}`, `\label{wbar_def}` (lines 545–558):
    `trackingError`, `diffInput`, `diffDisturbance`.
  - Lifting matrix $\mathcal{V}_n$ and `\label{const_multi}` (lines 588–651):
    `liftingMatrix`, `det_liftingMatrix`, `liftParam`, `auxParamSet`.
  - `\label{plant2}` (lines 652–677): `regressorVec`, `auxOutput_eq_inner_regressor`.
  - Structural preservation on $\overline{\mathcal{S}}$ (lines 683–685):
    `isCompact_auxParamSet`, `convex_auxParamSet`, `isCoprime_auxPoly_of_mem_auxParamSet`,
    `auxStaticGain_ne_zero`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2508_12225/Errata.lean` regarding the
lower-right $I_n$ block in the display of $\mathcal{V}_n$ at lines 590–610 of
`cdc25_pp_arxiv_v1.tex`.
-/

@[expose] public section

noncomputable section

open Polynomial Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2508_12225

/-! ### 1. LTI SISO Plant Model and Standing Assumptions -/

section Plant

/-- Output feedback coefficients `a₁, ..., aₙ` extracted from `θ ∈ ℝ^(2n)`. -/
def plantA (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) : ℝ :=
  θ ⟨j.1, by omega⟩

/-- Input feedforward coefficients `b₁, ..., bₙ` extracted from `θ ∈ ℝ^(2n)`. -/
def plantB (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) : ℝ :=
  θ ⟨n + j.1, by omega⟩

/-- Definitional unfolding of `plantA`. -/
theorem plantA_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    plantA n θ j = θ ⟨j.1, by omega⟩ :=
  rfl

/-- Definitional unfolding of `plantB`. -/
theorem plantB_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    plantB n θ j = θ ⟨n + j.1, by omega⟩ :=
  rfl

/-- Reversed denominator polynomial
$z^n \mathbf{A}_\theta(z^{-1}) = z^n - \sum_{j=1}^n a_j z^{n-j}$. -/
def plantDenomPoly (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) : Polynomial ℝ :=
  X ^ n - ∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1)

/-- Definitional unfolding of `plantDenomPoly`. -/
theorem plantDenomPoly_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    plantDenomPoly n θ = X ^ n - ∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1) :=
  rfl

/-- Reversed numerator polynomial $z^n \mathbf{B}_\theta(z^{-1}) = \sum_{j=1}^n b_j z^{n-j}$. -/
def plantNumerPoly (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) : Polynomial ℝ :=
  ∑ j : Fin n, C (plantB n θ j) * X ^ (n - 1 - j.1)

/-- Definitional unfolding of `plantNumerPoly`. -/
theorem plantNumerPoly_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    plantNumerPoly n θ = ∑ j : Fin n, C (plantB n θ j) * X ^ (n - 1 - j.1) :=
  rfl

@[simp]
lemma eval_one_plantNumerPoly (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    (plantNumerPoly n θ).eval 1 = ∑ j : Fin n, plantB n θ j := by
  simp only [plantNumerPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one]

/-- Bi-infinite discrete-time LTI SISO plant difference equation:
$y(t+1) = \sum_{j=1}^n a_j y(t - j + 1) + \sum_{j=1}^n b_j u(t - j + 1) + w(t)$ for all
$t \in \mathbb{Z}$. -/
def IsPlantTrajectory (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (y u w : ℤ → ℝ) : Prop :=
  ∀ t : ℤ,
    y (t + 1) =
      (∑ j : Fin n, plantA n θ j * y (t - (j.1 : ℤ))) +
        (∑ j : Fin n, plantB n θ j * u (t - (j.1 : ℤ))) + w t

/-- Definitional unfolding of `IsPlantTrajectory`. -/
theorem isPlantTrajectory_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (y u w : ℤ → ℝ) :
    IsPlantTrajectory n θ y u w =
      (∀ t : ℤ, y (t + 1) =
        (∑ j : Fin n, plantA n θ j * y (t - (j.1 : ℤ))) +
          (∑ j : Fin n, plantB n θ j * u (t - (j.1 : ℤ))) + w t) :=
  rfl

/-- Causal discrete-time LTI SISO plant difference equation from initial time `t₀`:
$y(t+1) = \sum_{j=1}^n a_j y(t - j + 1) + \sum_{j=1}^n b_j u(t - j + 1) + w(t)$ for all
$t \ge t_0$. -/
def IsPlantTrajectoryFrom (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (t₀ : ℤ)
    (y u w : ℤ → ℝ) : Prop :=
  ∀ t ≥ t₀,
    y (t + 1) =
      (∑ j : Fin n, plantA n θ j * y (t - (j.1 : ℤ))) +
        (∑ j : Fin n, plantB n θ j * u (t - (j.1 : ℤ))) + w t

/-- Definitional unfolding of `IsPlantTrajectoryFrom`. -/
theorem isPlantTrajectoryFrom_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) (t₀ : ℤ)
    (y u w : ℤ → ℝ) :
    IsPlantTrajectoryFrom n θ t₀ y u w =
      (∀ t ≥ t₀, y (t + 1) =
        (∑ j : Fin n, plantA n θ j * y (t - (j.1 : ℤ))) +
          (∑ j : Fin n, plantB n θ j * u (t - (j.1 : ℤ))) + w t) :=
  rfl

/-- Admissibility condition on the plant uncertainty set $\mathcal{S} \subset \mathbb{R}^{2n}$:
$\mathcal{S}$ is convex and compact, and $z^n \mathbf{A}_\theta(z^{-1})$ and
$z^n \mathbf{B}_\theta(z^{-1})$ are coprime for every $\theta \in \mathcal{S}$. -/
def IsAdmissibleParamSet (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n)))) : Prop :=
  Convex ℝ S ∧ IsCompact S ∧ ∀ θ ∈ S, IsCoprime (plantDenomPoly n θ) (plantNumerPoly n θ)

/-- Definitional unfolding of `IsAdmissibleParamSet`. -/
theorem isAdmissibleParamSet_def (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    IsAdmissibleParamSet n S =
      (Convex ℝ S ∧ IsCompact S ∧
        ∀ θ ∈ S, IsCoprime (plantDenomPoly n θ) (plantNumerPoly n θ)) :=
  rfl

/-- Nonzero static gain condition on $\mathcal{S} \subset \mathbb{R}^{2n}$: for every
$\theta \in \mathcal{S}$, $\mathbf{B}_\theta(1) \neq 0$. -/
def HasNonzeroStaticGain (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n)))) : Prop :=
  ∀ θ ∈ S, (plantNumerPoly n θ).eval 1 ≠ 0

/-- Definitional unfolding of `HasNonzeroStaticGain`. -/
theorem hasNonzeroStaticGain_def (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    HasNonzeroStaticGain n S = (∀ θ ∈ S, (plantNumerPoly n θ).eval 1 ≠ 0) :=
  rfl

end Plant

/-! ### 2. Lifting Matrix `𝒱_n`, Auxiliary Set `S̄`, and Regressor Form -/

section AuxiliaryModel

/-- Upper-triangular block lifting matrix $\mathcal{V}_n \in \mathbb{R}^{(2n+1)\times(2n+1)}$
mapping $[1, a_1, \dots, a_n, b_1, \dots, b_n]^\top$ to
$[\overline{a}_1, \dots, \overline{a}_{n+1}, b_1, \dots, b_n]^\top$. -/
def liftingMatrix (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun i k ↦
    if i.1 = 0 ∧ k.1 = 0 then 1
    else if 1 ≤ i.1 ∧ i.1 ≤ n ∧ k.1 = i.1 then -1
    else if i.1 < n ∧ k.1 = i.1 + 1 then 1
    else if n + 1 ≤ i.1 ∧ k.1 = i.1 then 1
    else 0

/-- Definitional unfolding of `liftingMatrix`. -/
theorem liftingMatrix_def (n : ℕ) :
    liftingMatrix n = Matrix.of fun i k ↦
      if i.1 = 0 ∧ k.1 = 0 then 1
      else if 1 ≤ i.1 ∧ i.1 ≤ n ∧ k.1 = i.1 then -1
      else if i.1 < n ∧ k.1 = i.1 + 1 then 1
      else if n + 1 ≤ i.1 ∧ k.1 = i.1 then 1
      else 0 :=
  rfl

private lemma liftingMatrix_eq_zero {n : ℕ} (i k : Fin (2 * n + 1))
    (h1 : ¬ (i.1 = 0 ∧ k.1 = 0))
    (h2 : ¬ (1 ≤ i.1 ∧ i.1 ≤ n ∧ k.1 = i.1))
    (h3 : ¬ (i.1 < n ∧ k.1 = i.1 + 1))
    (h4 : ¬ (n + 1 ≤ i.1 ∧ k.1 = i.1)) :
    liftingMatrix n i k = 0 := by
  rw [liftingMatrix, Matrix.of_apply]
  split_ifs
  rfl

private lemma liftingMatrix_eq_one_diag0 {n : ℕ} (i k : Fin (2 * n + 1))
    (h1 : i.1 = 0) (h2 : k.1 = 0) :
    liftingMatrix n i k = 1 := by
  rw [liftingMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private lemma liftingMatrix_eq_neg_one {n : ℕ} (i k : Fin (2 * n + 1))
    (hi : 1 ≤ i.1) (hin : i.1 ≤ n) (hik : k.1 = i.1) :
    liftingMatrix n i k = -1 := by
  rw [liftingMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private lemma liftingMatrix_eq_one_super {n : ℕ} (i k : Fin (2 * n + 1))
    (hin : i.1 < n) (hik : k.1 = i.1 + 1) :
    liftingMatrix n i k = 1 := by
  rw [liftingMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private lemma liftingMatrix_eq_one_subdiag {n : ℕ} (i k : Fin (2 * n + 1))
    (hin : n + 1 ≤ i.1) (hik : k.1 = i.1) :
    liftingMatrix n i k = 1 := by
  rw [liftingMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

/-- `liftingMatrix n` is upper triangular with determinant $(-1)^n$. -/
theorem det_liftingMatrix (n : ℕ) : (liftingMatrix n).det = (-1 : ℝ) ^ n := by
  have htri : (liftingMatrix n).BlockTriangular id := by
    intro i k hik
    simp only [id_eq, Fin.lt_def] at hik
    exact liftingMatrix_eq_zero i k (by omega) (by omega) (by omega) (by omega)
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ i : Fin (2 * n + 1), liftingMatrix n i i =
      if i.1 = 0 then (1 : ℝ) else if i.1 ≤ n then (-1 : ℝ) else (1 : ℝ) := by
    intro i
    rcases eq_or_ne i.1 0 with h0 | h0
    · simp only [h0, ↓reduceIte]
      exact liftingMatrix_eq_one_diag0 i i h0 h0
    · simp only [h0, ↓reduceIte]
      by_cases hin : i.1 ≤ n
      · simp only [hin, ↓reduceIte]
        exact liftingMatrix_eq_neg_one i i (Nat.pos_of_ne_zero h0) hin rfl
      · simp only [hin, ↓reduceIte]
        exact liftingMatrix_eq_one_subdiag i i (by omega) rfl
  simp_rw [hdiag]
  have hsplit : (∏ i : Fin (2 * n + 1),
      if i.1 = 0 then (1 : ℝ) else if i.1 ≤ n then (-1 : ℝ) else (1 : ℝ)) =
      ∏ i ∈ Finset.range (2 * n + 1),
        if i = 0 then (1 : ℝ) else if i ≤ n then (-1 : ℝ) else (1 : ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range]
  rw [hsplit]
  have hrange : 2 * n + 1 = (n + 1) + n := by ring
  rw [hrange, Finset.prod_range_add]
  have hleft : (∏ i ∈ Finset.range (n + 1),
      if i = 0 then (1 : ℝ) else if i ≤ n then (-1 : ℝ) else (1 : ℝ)) = (-1 : ℝ) ^ n := by
    rw [Finset.prod_range_succ']
    simp only [↓reduceIte, mul_one]
    have hprod : (∏ i ∈ Finset.range n,
        if i + 1 = 0 then (1 : ℝ) else if i + 1 ≤ n then (-1 : ℝ) else (1 : ℝ)) =
        ∏ _i ∈ Finset.range n, (-1 : ℝ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have h2 : i + 1 ≤ n := Finset.mem_range.mp hi
      simp [h2]
    rw [hprod, Finset.prod_const, Finset.card_range]
  have hright : (∏ i ∈ Finset.range n,
      if n + 1 + i = 0 then (1 : ℝ) else if n + 1 + i ≤ n then (-1 : ℝ) else (1 : ℝ)) = 1 := by
    have hprod : (∏ i ∈ Finset.range n,
        if n + 1 + i = 0 then (1 : ℝ) else if n + 1 + i ≤ n then (-1 : ℝ) else (1 : ℝ)) =
        ∏ _i ∈ Finset.range n, (1 : ℝ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h2 : ¬ (n + 1 + i ≤ n) := by omega
      simp [h2]
    rw [hprod, Finset.prod_const, Finset.card_range, one_pow]
  rw [hleft, hright, mul_one]

/-- `liftingMatrix n` is invertible (`IsUnit (liftingMatrix n).det`). -/
theorem isUnit_liftingMatrix (n : ℕ) : IsUnit (liftingMatrix n).det := by
  rw [det_liftingMatrix]
  exact (isUnit_one.neg).pow n

/-- Affine lifting map $\theta \mapsto \mathcal{V}_n \begin{bmatrix} 1 \\ \theta \end{bmatrix}$
mapping $\mathbb{R}^{2n}$ to $\mathbb{R}^{2n+1}$. -/
def liftParam (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
    if _h0 : i.1 = 0 then
      1 + (if hn : 0 < n then θ ⟨0, by omega⟩ else 0)
    else if hn : i.1 < n then
      θ ⟨i.1, by omega⟩ - θ ⟨i.1 - 1, by omega⟩
    else if _hin : i.1 = n then
      -θ ⟨n - 1, by omega⟩
    else
      θ ⟨i.1 - 1, by omega⟩)

/-- Definitional unfolding of `liftParam`. -/
theorem liftParam_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    liftParam n θ = WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
      if _h0 : i.1 = 0 then
        1 + (if hn : 0 < n then θ ⟨0, by omega⟩ else 0)
      else if hn : i.1 < n then
        θ ⟨i.1, by omega⟩ - θ ⟨i.1 - 1, by omega⟩
      else if _hin : i.1 = n then
        -θ ⟨n - 1, by omega⟩
      else
        θ ⟨i.1 - 1, by omega⟩) :=
  rfl

/-- Matrix-vector verification that `liftParam n θ` equals `liftingMatrix n *ᵥ [1, θ]ᵀ`. -/
theorem liftParam_eq_liftingMatrix_mulVec {n : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    (liftParam n θ).ofLp =
      liftingMatrix n *ᵥ (fun k : Fin (2 * n + 1) ↦
        if _hk : k.1 = 0 then 1 else θ ⟨k.1 - 1, by omega⟩) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  let v : Fin (2 * n + 1) → ℝ := fun k ↦ if _hk : k.1 = 0 then 1 else θ ⟨k.1 - 1, by omega⟩
  change (liftParam n θ).ofLp i = ∑ k : Fin (2 * n + 1), liftingMatrix n i k * v k
  have hv0 : v ⟨0, Nat.succ_pos _⟩ = 1 := by simp [v]
  have hv_succ : ∀ m (hm : m + 1 < 2 * n + 1), v ⟨m + 1, hm⟩ = θ ⟨m, by omega⟩ := by
    intro m hm
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [v, hne, ↓reduceDIte, Nat.add_sub_cancel]
  rcases eq_or_ne i.1 0 with h0 | h0
  · have hi0 : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
    subst hi0
    have hL : (liftParam n θ).ofLp ⟨0, Nat.succ_pos _⟩ = 1 + θ ⟨0, by omega⟩ := by
      simp only [liftParam, ↓reduceDIte, hn]
    have hM00 : liftingMatrix n ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ = 1 :=
      liftingMatrix_eq_one_diag0 _ _ rfl rfl
    have hM01 : liftingMatrix n ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ = 1 :=
      liftingMatrix_eq_one_super _ _ hn rfl
    have hR : (∑ k : Fin (2 * n + 1), liftingMatrix n ⟨0, Nat.succ_pos _⟩ k * v k) =
        liftingMatrix n ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ * v ⟨0, Nat.succ_pos _⟩ +
          liftingMatrix n ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ * v ⟨1, by omega⟩ := by
      refine Finset.sum_eq_add (⟨0, Nat.succ_pos _⟩ : Fin (2 * n + 1))
        (⟨1, by omega⟩ : Fin (2 * n + 1))
        (Fin.ne_of_val_ne Nat.zero_ne_one) (fun k _ hk ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hk0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have hk1 : k.1 ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
      have hzero : liftingMatrix n ⟨0, Nat.succ_pos _⟩ k = 0 := by
        apply liftingMatrix_eq_zero
        · exact fun h ↦ hk0 h.2
        · intro h; simp at h
        · intro h; exact hk1 h.2
        · intro h; simp at h
      rw [hzero, zero_mul]
    rw [hL, hR, hM00, hM01, hv0, hv_succ 0 (by omega), one_mul, one_mul]
  · by_cases hin : i.1 < n
    · have hL : (liftParam n θ).ofLp i = θ ⟨i.1, by omega⟩ - θ ⟨i.1 - 1, by omega⟩ := by
        simp only [liftParam, h0, hin, ↓reduceDIte]
      let ip1 : Fin (2 * n + 1) := ⟨i.1 + 1, by omega⟩
      have hM1 : liftingMatrix n i ip1 = 1 :=
        liftingMatrix_eq_one_super i ip1 hin rfl
      have hM2 : liftingMatrix n i i = -1 :=
        liftingMatrix_eq_neg_one i i (Nat.pos_of_ne_zero h0) hin.le rfl
      have hne_ip1 : ip1 ≠ i := Fin.ne_of_val_ne (Nat.succ_ne_self i.1)
      have hR : (∑ k : Fin (2 * n + 1), liftingMatrix n i k * v k) =
          liftingMatrix n i ip1 * v ip1 + liftingMatrix n i i * v i := by
        refine Finset.sum_eq_add ip1 i hne_ip1 (fun k _ hk ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        have hki1 : k.1 ≠ i.1 + 1 := fun h ↦ hk.1 (Fin.ext h)
        have hki : k.1 ≠ i.1 := fun h ↦ hk.2 (Fin.ext h)
        have hzero : liftingMatrix n i k = 0 := by
          apply liftingMatrix_eq_zero
          · intro h; exact h0 h.1
          · intro h; exact hki h.2.2
          · intro h; exact hki1 h.2
          · intro h; exact hki h.2
        rw [hzero, zero_mul]
      have hvi : v i = θ ⟨i.1 - 1, by omega⟩ := by
        simp only [v, h0, ↓reduceDIte]
      have hv_eq : v ip1 = θ ⟨i.1, by omega⟩ := by
        simpa using hv_succ i.1 (by omega)
      rw [hL, hR, hM1, hM2, hv_eq, hvi]
      ring
    · by_cases hien : i.1 = n
      · have hL : (liftParam n θ).ofLp i = -θ ⟨n - 1, by omega⟩ := by
          simp only [liftParam, hien, hn.ne', lt_irrefl, ↓reduceDIte]
        have hMn : liftingMatrix n i ⟨n, by omega⟩ = -1 :=
          liftingMatrix_eq_neg_one i _ (by omega) hien.le hien.symm
        have hR : (∑ k : Fin (2 * n + 1), liftingMatrix n i k * v k) =
            liftingMatrix n i ⟨n, by omega⟩ * v ⟨n, by omega⟩ := by
          refine Finset.sum_eq_single (⟨n, by omega⟩ : Fin (2 * n + 1)) (fun k _ hkn ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
          have hkn' : k.1 ≠ n := fun h ↦ hkn (Fin.ext h)
          have hzero : liftingMatrix n i k = 0 := by
            apply liftingMatrix_eq_zero
            · intro h; exact h0 h.1
            · intro h; exact hkn' (h.2.2.trans hien)
            · intro h; exact hin h.1
            · intro h; exact hkn' (h.2.trans hien)
          rw [hzero, zero_mul]
        have hvn : v ⟨n, by omega⟩ = θ ⟨n - 1, by omega⟩ := by
          have hn0 : n ≠ 0 := hn.ne'
          simp only [v, hn0, ↓reduceDIte]
        rw [hL, hR, hMn, hvn, neg_one_mul]
      · have hgt : n + 1 ≤ i.1 := by omega
        have hL : (liftParam n θ).ofLp i = θ ⟨i.1 - 1, by omega⟩ := by
          simp only [liftParam, h0, hin, hien, ↓reduceDIte]
        have hMi : liftingMatrix n i i = 1 :=
          liftingMatrix_eq_one_subdiag i i hgt rfl
        have hR : (∑ k : Fin (2 * n + 1), liftingMatrix n i k * v k) =
            liftingMatrix n i i * v i := by
          refine Finset.sum_eq_single i (fun k _ hki ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
          have hki' : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
          have hzero : liftingMatrix n i k = 0 := by
            apply liftingMatrix_eq_zero
            · intro h; exact h0 h.1
            · intro h; omega
            · intro h; exact hin h.1
            · intro h; exact hki' h.2
          rw [hzero, zero_mul]
        have hvi : v i = θ ⟨i.1 - 1, by omega⟩ := by
          simp only [v, h0, ↓reduceDIte]
        rw [hL, hR, hMi, hvi, one_mul]

/-- Auxiliary parameter set $\overline{\mathcal{S}} = \{ \mathcal{V}_n [1, \theta^\top]^\top :
\theta \in \mathcal{S} \} \subset \mathbb{R}^{2n+1}$. -/
def auxParamSet (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    Set (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
  liftParam n '' S

/-- Definitional unfolding of `auxParamSet`. -/
theorem auxParamSet_def (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    auxParamSet n S = liftParam n '' S :=
  rfl

/-- Auxiliary denominator coefficients $\overline{a}_1, \dots, \overline{a}_{n+1}$ from
$\theta^* \in \mathbb{R}^{2n+1}$. -/
def auxA (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin (n + 1)) : ℝ :=
  θstar ⟨j.1, by omega⟩

/-- Auxiliary numerator coefficients $b_1, \dots, b_n$ from $\theta^* \in \mathbb{R}^{2n+1}$. -/
def auxB (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n) : ℝ :=
  θstar ⟨(n + 1) + j.1, by omega⟩

/-- Definitional unfolding of `auxA`. -/
theorem auxA_def (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin (n + 1)) :
    auxA n θstar j = θstar ⟨j.1, by omega⟩ :=
  rfl

/-- Definitional unfolding of `auxB`. -/
theorem auxB_def (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n) :
    auxB n θstar j = θstar ⟨(n + 1) + j.1, by omega⟩ :=
  rfl

/-- Auxiliary reversed denominator polynomial
$z^{n+1} \overline{\mathbf{A}}_{\theta^*}(z^{-1}) =
z^{n+1} - \sum_{j=1}^{n+1} \overline{a}_j z^{n+1-j}$. -/
def auxDenomPoly (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : Polynomial ℝ :=
  X ^ (n + 1) - ∑ j : Fin (n + 1), C (auxA n θstar j) * X ^ (n - j.1)

/-- Auxiliary reversed numerator polynomial
$z^n \mathbf{B}_{\theta^*}(z^{-1}) = \sum_{j=1}^n b_j z^{n-j}$. -/
def auxNumerPoly (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : Polynomial ℝ :=
  ∑ j : Fin n, C (auxB n θstar j) * X ^ (n - 1 - j.1)

/-- Definitional unfolding of `auxDenomPoly`. -/
theorem auxDenomPoly_def (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    auxDenomPoly n θstar = X ^ (n + 1) - ∑ j : Fin (n + 1), C (auxA n θstar j) * X ^ (n - j.1) :=
  rfl

/-- Definitional unfolding of `auxNumerPoly`. -/
theorem auxNumerPoly_def (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    auxNumerPoly n θstar = ∑ j : Fin n, C (auxB n θstar j) * X ^ (n - 1 - j.1) :=
  rfl

/-- Continuity of `liftParam n`. -/
theorem continuous_liftParam (n : ℕ) : Continuous (liftParam n) := by
  refine PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun i ↦ ?_)
  rcases eq_or_ne i.1 0 with h0 | h0
  · simp only [h0, ↓reduceDIte]
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact continuous_const.add ((PiLp.continuous_apply 2 _ _).comp continuous_id)
    · simp only [hn, ↓reduceDIte]
      exact continuous_const
  · simp only [h0, ↓reduceDIte]
    by_cases hin : i.1 < n
    · simp only [hin, ↓reduceDIte]
      exact ((PiLp.continuous_apply 2 _ _).comp continuous_id).sub
        ((PiLp.continuous_apply 2 _ _).comp continuous_id)
    · simp only [hin, ↓reduceDIte]
      by_cases hien : i.1 = n
      · simp only [hien, ↓reduceDIte]
        exact ((PiLp.continuous_apply 2 _ _).comp continuous_id).neg
      · simp only [hien, ↓reduceDIte]
        exact (PiLp.continuous_apply 2 _ _).comp continuous_id

/-- `liftParam n` preserves convex combinations (`Convex.affine_image`-style property). -/
theorem liftParam_convex_comb (n : ℕ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (2 * n)))
    {a b : ℝ} (hab : a + b = 1) :
    liftParam n (a • θ₁ + b • θ₂) = a • liftParam n θ₁ + b • liftParam n θ₂ := by
  ext i
  simp only [liftParam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_ne i.1 0 with h0 | h0
  · simp only [h0, ↓reduceDIte]
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      calc 1 + (a * θ₁ ⟨0, by omega⟩ + b * θ₂ ⟨0, by omega⟩)
          = (a + b) + (a * θ₁ ⟨0, by omega⟩ + b * θ₂ ⟨0, by omega⟩) := by rw [hab]
        _ = a * (1 + θ₁ ⟨0, by omega⟩) + b * (1 + θ₂ ⟨0, by omega⟩) := by ring
    · simp only [hn, ↓reduceDIte]
      calc (1 : ℝ) + 0 = a + b := by rw [hab, add_zero]
        _ = a * (1 + 0) + b * (1 + 0) := by ring
  · simp only [h0, ↓reduceDIte]
    by_cases hin : i.1 < n
    · simp only [hin, ↓reduceDIte]
      ring
    · simp only [hin, ↓reduceDIte]
      by_cases hien : i.1 = n
      · simp only [hien, ↓reduceDIte]
        ring
      · simp only [hien, ↓reduceDIte]

/-- Compactness of $\mathcal{S}$ implies compactness of $\overline{\mathcal{S}}$. -/
theorem isCompact_auxParamSet {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS : IsCompact S) :
    IsCompact (auxParamSet n S) :=
  hS.image (continuous_liftParam n)

/-- Convexity of $\mathcal{S}$ implies convexity of $\overline{\mathcal{S}}$. -/
theorem convex_auxParamSet {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS : Convex ℝ S) :
    Convex ℝ (auxParamSet n S) := by
  rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ a b ha hb hab
  refine ⟨a • θ₁ + b • θ₂, hS hθ₁ hθ₂ ha hb hab, ?_⟩
  exact liftParam_convex_comb n θ₁ θ₂ hab

private lemma auxA_liftParam_zero {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    auxA n (liftParam n θ) ⟨0, Nat.succ_pos n⟩ = 1 + plantA n θ ⟨0, hn⟩ := by
  simp only [auxA, liftParam, plantA, ↓reduceDIte, hn]

private lemma auxA_liftParam_succ_lt {n : ℕ} (θ : EuclideanSpace ℝ (Fin (2 * n)))
    {j : ℕ} (hj : j + 1 < n) :
    auxA n (liftParam n θ) ⟨j + 1, by omega⟩ =
      plantA n θ ⟨j + 1, hj⟩ - plantA n θ ⟨j, by omega⟩ := by
  have hne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
  simp only [auxA, liftParam, plantA, hne0, hj, ↓reduceDIte, Nat.add_sub_cancel]

private lemma auxA_liftParam_last {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    auxA n (liftParam n θ) ⟨n, Nat.lt_succ_self n⟩ = -plantA n θ ⟨n - 1, by omega⟩ := by
  have hne0 : n ≠ 0 := hn.ne'
  have hnlt : ¬ (n < n) := Nat.lt_irrefl n
  simp only [auxA, liftParam, plantA, hne0, hnlt, ↓reduceDIte]

private lemma auxB_liftParam {n : ℕ} (θ : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    auxB n (liftParam n θ) j = plantB n θ j := by
  have hne0 : n + 1 + j.1 ≠ 0 := by omega
  have hnlt : ¬ (n + 1 + j.1 < n) := by omega
  have hne_n : n + 1 + j.1 ≠ n := by omega
  simp only [auxB, liftParam, plantB, hne0, hnlt, hne_n, ↓reduceDIte]
  have hij : (⟨n + 1 + j.1 - 1, by have := j.isLt; omega⟩ : Fin (2 * n)) =
      ⟨n + j.1, by have := j.isLt; omega⟩ :=
    Fin.ext (by simp)
  rw [hij]

/-- Polynomial factorization identity $z^{n+1} \overline{\mathbf{A}}_\theta(z^{-1}) =
(z - 1) z^n \mathbf{A}_\theta(z^{-1})$. -/
theorem auxDenomPoly_liftParam_eq {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    auxDenomPoly n (liftParam n θ) = (X - 1) * plantDenomPoly n θ := by
  rw [auxDenomPoly_def, plantDenomPoly_def]
  have hmul : (X - 1) * (X ^ n - ∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1)) =
      X ^ (n + 1) -
        (X ^ n + (∑ j : Fin n, C (plantA n θ j) * X ^ (n - j.1)) -
          (∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1))) := by
    calc (X - 1) * (X ^ n - ∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1))
        = X * (X ^ n - ∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1)) -
            1 * (X ^ n - ∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1)) := sub_mul _ _ _
      _ = X * X ^ n - (∑ j : Fin n, X * (C (plantA n θ j) * X ^ (n - 1 - j.1))) -
            (X ^ n - ∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1)) := by
          rw [mul_sub, one_mul, Finset.mul_sum]
      _ = X ^ (n + 1) -
            (X ^ n + (∑ j : Fin n, C (plantA n θ j) * X ^ (n - j.1)) -
              (∑ j : Fin n, C (plantA n θ j) * X ^ (n - 1 - j.1))) := by
          have hpow1 : (X : Polynomial ℝ) * X ^ n = X ^ (n + 1) := by rw [pow_succ']
          have hpow2 : (∑ j : Fin n, X * (C (plantA n θ j) * X ^ (n - 1 - j.1))) =
              ∑ j : Fin n, C (plantA n θ j) * X ^ (n - j.1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hexp : n - 1 - j.1 + 1 = n - j.1 := by omega
            calc X * (C (plantA n θ j) * X ^ (n - 1 - j.1))
                = C (plantA n θ j) * (X * X ^ (n - 1 - j.1)) := by ring
              _ = C (plantA n θ j) * X ^ (n - 1 - j.1 + 1) := by rw [pow_succ']
              _ = C (plantA n θ j) * X ^ (n - j.1) := by rw [hexp]
          rw [hpow1, hpow2]
          abel
  rw [hmul]
  congr 1
  rw [Fin.sum_univ_succ]
  have h0 : C (auxA n (liftParam n θ) 0) * X ^ (n - (0 : Fin (n + 1)).1) =
      X ^ n + C (plantA n θ ⟨0, hn⟩) * X ^ n := by
    change C (auxA n (liftParam n θ) ⟨0, Nat.succ_pos n⟩) * X ^ (n - 0) = _
    rw [auxA_liftParam_zero hn θ, Nat.sub_zero, map_add, map_one, add_mul, one_mul]
  rw [h0]
  have htail : (∑ i : Fin n,
      C (auxA n (liftParam n θ) i.succ) * X ^ (n - i.succ.1)) =
      (∑ i : Fin n, C (plantA n θ ⟨i.1, by omega⟩) * X ^ (n - i.1)) -
      (∑ i : Fin n, C (plantA n θ ⟨i.1, by omega⟩) * X ^ (n - (i.1 + 1))) -
      C (plantA n θ ⟨0, hn⟩) * X ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    have hlast : C (auxA (m + 1) (liftParam (m + 1) θ) (Fin.last m).succ) *
        X ^ (m + 1 - (Fin.last m).succ.1) =
        -C (plantA (m + 1) θ ⟨m, by omega⟩) * X ^ 0 := by
      change C (auxA (m + 1) (liftParam (m + 1) θ) ⟨m + 1, by omega⟩) *
        X ^ (m + 1 - (m + 1)) = _
      rw [auxA_liftParam_last hn θ, Nat.sub_self, map_neg]
      rfl
    have hmid : (∑ i : Fin m,
        C (auxA (m + 1) (liftParam (m + 1) θ) i.castSucc.succ) *
          X ^ (m + 1 - i.castSucc.succ.1)) =
        ∑ i : Fin m,
          (C (plantA (m + 1) θ ⟨i.1 + 1, by omega⟩) - C (plantA (m + 1) θ ⟨i.1, by omega⟩)) *
            X ^ (m - i.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change C (auxA (m + 1) (liftParam (m + 1) θ) ⟨i.1 + 1, by omega⟩) *
        X ^ (m + 1 - (i.1 + 1)) = _
      rw [auxA_liftParam_succ_lt θ (by omega), map_sub]
      congr 2
      omega
    rw [hlast, hmid]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hs1 : (∑ i : Fin m, C (plantA (m + 1) θ ⟨i.1 + 1, by omega⟩) * X ^ (m - i.1)) +
        C (plantA (m + 1) θ ⟨0, hn⟩) * X ^ (m + 1) =
        ∑ i : Fin (m + 1), C (plantA (m + 1) θ i) * X ^ (m + 1 - i.1) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, Fin.val_succ]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      omega
    have hs2 : (∑ i : Fin m, C (plantA (m + 1) θ ⟨i.1, by omega⟩) * X ^ (m - i.1)) +
        C (plantA (m + 1) θ ⟨m, by omega⟩) * X ^ 0 =
        ∑ i : Fin (m + 1), C (plantA (m + 1) θ i) * X ^ (m + 1 - (i.1 + 1)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      omega
    have hcast_sum :
        (∑ i : Fin (m + 1), C (plantA (m + 1) θ ⟨i.1, by omega⟩) * X ^ (m + 1 - i.1)) =
        ∑ i : Fin (m + 1), C (plantA (m + 1) θ i) * X ^ (m + 1 - i.1) := rfl
    have hcast_sum2 :
        (∑ i : Fin (m + 1), C (plantA (m + 1) θ ⟨i.1, by omega⟩) * X ^ (m + 1 - (i.1 + 1))) =
        ∑ i : Fin (m + 1), C (plantA (m + 1) θ i) * X ^ (m + 1 - (i.1 + 1)) := rfl
    rw [hcast_sum, hcast_sum2, ← hs1, ← hs2]
    simp only [sub_eq_add_neg, neg_mul]
    abel
  rw [htail]
  have hcastA : ∀ i : Fin n, (⟨i.1, by omega⟩ : Fin n) = i := fun _ ↦ rfl
  have hsubA : (∑ i : Fin n, C (plantA n θ i) * X ^ (n - (i.1 + 1))) =
      ∑ i : Fin n, C (plantA n θ i) * X ^ (n - 1 - i.1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    omega
  simp_rw [hcastA]
  rw [hsubA]
  simp only [sub_eq_add_neg]
  abel

/-- `auxNumerPoly n (liftParam n θ) = plantNumerPoly n θ`. -/
@[simp]
theorem auxNumerPoly_liftParam_eq (n : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * n))) :
    auxNumerPoly n (liftParam n θ) = plantNumerPoly n θ := by
  simp only [auxNumerPoly_def, plantNumerPoly_def, auxB_liftParam]

private lemma isCoprime_X_sub_one_of_eval_one_ne_zero (P : Polynomial ℝ) (hP : P.eval 1 ≠ 0) :
    IsCoprime (X - 1 : Polynomial ℝ) P := by
  have hX1 : (X - 1 : Polynomial ℝ) = X - C 1 := by simp
  rw [hX1]
  have hdvd : (X - C (1 : ℝ)) ∣ (C (P.eval 1) - P) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨C (P.eval 1)⁻¹ * Q, C (P.eval 1)⁻¹, ?_⟩
  calc (C (P.eval 1)⁻¹ * Q) * (X - C 1) + C (P.eval 1)⁻¹ * P
      = C (P.eval 1)⁻¹ * ((X - C 1) * Q + P) := by ring
    _ = C (P.eval 1)⁻¹ * C (P.eval 1) := by rw [← hQ]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hP, map_one]

/-- If `S` is admissible with nonzero static gain, then for every
$\theta^* \in \overline{\mathcal{S}}$, the auxiliary polynomials
$z^{n+1} \overline{\mathbf{A}}_{\theta^*}(z^{-1})$ and $z^n \mathbf{B}_{\theta^*}(z^{-1})$ are
coprime. -/
theorem isCoprime_auxPoly_of_mem_auxParamSet {n : ℕ} (hn : 0 < n)
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))} (hθ : θstar ∈ auxParamSet n S) :
    IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar) := by
  obtain ⟨θ, hθS, rfl⟩ := hθ
  rw [auxDenomPoly_liftParam_eq hn θ, auxNumerPoly_liftParam_eq n θ]
  exact (isCoprime_X_sub_one_of_eval_one_ne_zero _ (hS₂ θ hθS)).mul_left (hS₁.2.2 θ hθS)

/-- If `S` has nonzero static gain, then for every $\theta^* \in \overline{\mathcal{S}}$,
$(z^n \mathbf{B}_{\theta^*}(z^{-1}))(1) \neq 0$. -/
theorem auxStaticGain_ne_zero {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₂ : HasNonzeroStaticGain n S)
    {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))} (hθ : θstar ∈ auxParamSet n S) :
    (auxNumerPoly n θstar).eval 1 ≠ 0 := by
  obtain ⟨θ, hθS, rfl⟩ := hθ
  rw [auxNumerPoly_liftParam_eq]
  exact hS₂ θ hθS

/-- Tracking error $\overline{y}(t) = y(t) - r$. -/
def trackingError (r : ℝ) (y : ℤ → ℝ) (t : ℤ) : ℝ :=
  y t - r

/-- Auxiliary control input $\overline{u}(t) = u(t) - u(t - 1)$. -/
def diffInput (u : ℤ → ℝ) (t : ℤ) : ℝ :=
  u t - u (t - 1)

/-- Adjusted disturbance $\overline{w}(t) = w(t) - w(t - 1)$. -/
def diffDisturbance (w : ℤ → ℝ) (t : ℤ) : ℝ :=
  w t - w (t - 1)

/-- Definitional unfolding of `trackingError`. -/
theorem trackingError_def (r : ℝ) (y : ℤ → ℝ) (t : ℤ) :
    trackingError r y t = y t - r :=
  rfl

/-- Definitional unfolding of `diffInput`. -/
theorem diffInput_def (u : ℤ → ℝ) (t : ℤ) :
    diffInput u t = u t - u (t - 1) :=
  rfl

/-- Definitional unfolding of `diffDisturbance`. -/
theorem diffDisturbance_def (w : ℤ → ℝ) (t : ℤ) :
    diffDisturbance w t = w t - w (t - 1) :=
  rfl

/-- Auxiliary regressor vector
$\psi(t) = [\overline{y}(t), \dots, \overline{y}(t-n), \overline{u}(t), \dots,
\overline{u}(t-n+1)]^\top \in \mathbb{R}^{2n+1}$. -/
def regressorVec (n : ℕ) (r : ℝ) (y u : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
    if _hi : i.1 < n + 1 then
      trackingError r y (t - (i.1 : ℤ))
    else
      diffInput u (t - ((i.1 - (n + 1) : ℕ) : ℤ)))

/-- Definitional unfolding of `regressorVec`. -/
theorem regressorVec_def (n : ℕ) (r : ℝ) (y u : ℤ → ℝ) (t : ℤ) :
    regressorVec n r y u t = WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
      if _hi : i.1 < n + 1 then
        trackingError r y (t - (i.1 : ℤ))
      else
        diffInput u (t - ((i.1 - (n + 1) : ℕ) : ℤ))) :=
  rfl

@[simp]
lemma regressorVec_apply_castAdd (n : ℕ) (r : ℝ) (y u : ℤ → ℝ) (t : ℤ) (j : Fin (n + 1)) :
    regressorVec n r y u t ⟨j.1, by omega⟩ = trackingError r y (t - (j.1 : ℤ)) := by
  have hj : (⟨j.1, by omega⟩ : Fin (2 * n + 1)).1 < n + 1 := j.2
  simp only [regressorVec, hj, ↓reduceDIte]

@[simp]
lemma regressorVec_apply_natAdd (n : ℕ) (r : ℝ) (y u : ℤ → ℝ) (t : ℤ) (j : Fin n) :
    regressorVec n r y u t ⟨(n + 1) + j.1, by omega⟩ = diffInput u (t - (j.1 : ℤ)) := by
  have hj : ¬ ((n + 1) + j.1 < n + 1) := by omega
  have hsub : (n + 1) + j.1 - (n + 1) = j.1 := by omega
  rw [regressorVec]
  simp only [hj, ↓reduceDIte, hsub]

/-- Auxiliary plant regressor identity: for any bi-infinite plant trajectory $(y, u, w)$ under
$\theta \in \mathbb{R}^{2n}$ and any set-point $r \in \mathbb{R}$,
$\overline{y}(t+1) = \psi(t)^\top \theta^* + \overline{w}(t)$ for all $t \in \mathbb{Z}$, where
$\theta^* = \mathrm{liftParam}\ n\ \theta$. -/
theorem auxOutput_eq_inner_regressor {n : ℕ} (hn : 0 < n)
    {θ : EuclideanSpace ℝ (Fin (2 * n))} {y u w : ℤ → ℝ}
    (hplant : IsPlantTrajectory n θ y u w) (r : ℝ) (t : ℤ) :
    trackingError r y (t + 1) =
      inner ℝ (regressorVec n r y u t) (liftParam n θ) + diffDisturbance w t := by
  rw [PiLp.inner_apply]
  have hrange : 2 * n + 1 = (n + 1) + n := by ring
  have hsplit : (∑ i : Fin (2 * n + 1),
      inner ℝ (regressorVec n r y u t i) (liftParam n θ i)) =
      (∑ i : Fin (n + 1),
        inner ℝ (regressorVec n r y u t ⟨i.1, by omega⟩) (liftParam n θ ⟨i.1, by omega⟩)) +
      (∑ j : Fin n,
        inner ℝ (regressorVec n r y u t ⟨(n + 1) + j.1, by omega⟩)
          (liftParam n θ ⟨(n + 1) + j.1, by omega⟩)) := by
    let f : ℕ → ℝ := fun k ↦
      if hk : k < 2 * n + 1 then
        inner ℝ (regressorVec n r y u t ⟨k, hk⟩) (liftParam n θ ⟨k, hk⟩)
      else 0
    have h1 : (∑ i : Fin (2 * n + 1),
        inner ℝ (regressorVec n r y u t i) (liftParam n θ i)) =
        ∑ k ∈ Finset.range (2 * n + 1), f k := by
      have hfin : (∑ i : Fin (2 * n + 1),
          inner ℝ (regressorVec n r y u t i) (liftParam n θ i)) =
          ∑ i : Fin (2 * n + 1), f i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f, i.isLt, ↓reduceDIte]
      rw [hfin, Fin.sum_univ_eq_sum_range f (2 * n + 1)]
    have h2 : (∑ k ∈ Finset.range (n + 1), f k) =
        ∑ i : Fin (n + 1),
          inner ℝ (regressorVec n r y u t ⟨i.1, by omega⟩) (liftParam n θ ⟨i.1, by omega⟩) := by
      rw [← Fin.sum_univ_eq_sum_range f (n + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < 2 * n + 1 := by omega
      simp only [f, hi, ↓reduceDIte]
    have h3 : (∑ k ∈ Finset.range n, f (n + 1 + k)) =
        ∑ j : Fin n,
          inner ℝ (regressorVec n r y u t ⟨(n + 1) + j.1, by omega⟩)
            (liftParam n θ ⟨(n + 1) + j.1, by omega⟩) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (n + 1 + k)) n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : n + 1 + j.1 < 2 * n + 1 := by omega
      simp only [f, hj, ↓reduceDIte]
    have hrange_eq : Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) :=
      congr_arg Finset.range hrange
    rw [h1, hrange_eq, Finset.sum_range_add, h2, h3]
  rw [hsplit]
  have hsum1 : (∑ i : Fin (n + 1),
      inner ℝ (regressorVec n r y u t ⟨i.1, by omega⟩) (liftParam n θ ⟨i.1, by omega⟩)) =
      trackingError r y t +
        (∑ j : Fin n, plantA n θ j * (y (t - (j.1 : ℤ)) - y (t - 1 - (j.1 : ℤ)))) := by
    simp only [RCLike.inner_apply, conj_trivial, regressorVec_apply_castAdd]
    change (∑ i : Fin (n + 1), auxA n (liftParam n θ) i * trackingError r y (t - (i.1 : ℤ))) = _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : auxA (m + 1) (liftParam (m + 1) θ) 0 *
        trackingError r y (t - ((0 : Fin (m + 2)).1 : ℤ)) =
        (1 + plantA (m + 1) θ ⟨0, hn⟩) * (y t - r) := by
      change auxA (m + 1) (liftParam (m + 1) θ) ⟨0, Nat.succ_pos (m + 1)⟩ *
        trackingError r y (t - 0) = _
      rw [auxA_liftParam_zero hn θ, sub_zero, trackingError]
    have hlast : auxA (m + 1) (liftParam (m + 1) θ) (Fin.last m).succ *
        trackingError r y (t - ((Fin.last m).succ.1 : ℤ)) =
        -plantA (m + 1) θ ⟨m, by omega⟩ * (y (t - (m + 1 : ℤ)) - r) := by
      change auxA (m + 1) (liftParam (m + 1) θ) ⟨m + 1, by omega⟩ *
        trackingError r y (t - (m + 1 : ℤ)) = _
      rw [auxA_liftParam_last hn θ, trackingError]
      rfl
    have hmid : (∑ i : Fin m, auxA (m + 1) (liftParam (m + 1) θ) i.castSucc.succ *
        trackingError r y (t - (i.castSucc.succ.1 : ℤ))) =
        ∑ i : Fin m,
          (plantA (m + 1) θ ⟨i.1 + 1, by omega⟩ - plantA (m + 1) θ ⟨i.1, by omega⟩) *
            (y (t - ((i.1 + 1 : ℕ) : ℤ)) - r) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change auxA (m + 1) (liftParam (m + 1) θ) ⟨i.1 + 1, by omega⟩ *
        trackingError r y (t - ((i.1 + 1 : ℕ) : ℤ)) = _
      rw [auxA_liftParam_succ_lt θ (by omega), trackingError]
    rw [h0, hlast, hmid]
    have hA_split1 : (∑ j : Fin (m + 1), plantA (m + 1) θ j * y (t - (j.1 : ℤ))) =
        plantA (m + 1) θ ⟨0, hn⟩ * y t +
          ∑ i : Fin m, plantA (m + 1) θ ⟨i.1 + 1, by omega⟩ * y (t - ((i.1 + 1 : ℕ) : ℤ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, sub_zero, Fin.val_succ]
      rfl
    have hA_split2 : (∑ j : Fin (m + 1), plantA (m + 1) θ j * y (t - 1 - (j.1 : ℤ))) =
        (∑ i : Fin m, plantA (m + 1) θ ⟨i.1, by omega⟩ * y (t - ((i.1 + 1 : ℕ) : ℤ))) +
          plantA (m + 1) θ ⟨m, by omega⟩ * y (t - (m + 1 : ℤ)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        omega
      · congr 2
        omega
    have hAr1 : (∑ i : Fin m, plantA (m + 1) θ ⟨i.1 + 1, by omega⟩ * r) +
        plantA (m + 1) θ ⟨0, hn⟩ * r =
        (∑ i : Fin m, plantA (m + 1) θ ⟨i.1, by omega⟩ * r) +
          plantA (m + 1) θ ⟨m, by omega⟩ * r := by
      have hs1 : (∑ i : Fin m, plantA (m + 1) θ ⟨i.1 + 1, by omega⟩ * r) +
          plantA (m + 1) θ ⟨0, hn⟩ * r =
          ∑ j : Fin (m + 1), plantA (m + 1) θ j * r := by
        rw [Fin.sum_univ_succ, add_comm]
        rfl
      have hs2 : (∑ i : Fin m, plantA (m + 1) θ ⟨i.1, by omega⟩ * r) +
          plantA (m + 1) θ ⟨m, by omega⟩ * r =
          ∑ j : Fin (m + 1), plantA (m + 1) θ j * r := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hs1, hs2]
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
    rw [hA_split1, hA_split2, trackingError]
    linarith
  have hsum2 : (∑ j : Fin n,
      inner ℝ (regressorVec n r y u t ⟨(n + 1) + j.1, by omega⟩)
        (liftParam n θ ⟨(n + 1) + j.1, by omega⟩)) =
      ∑ j : Fin n, plantB n θ j * (u (t - (j.1 : ℤ)) - u (t - 1 - (j.1 : ℤ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, regressorVec_apply_natAdd]
    change auxB n (liftParam n θ) j * diffInput u (t - (j.1 : ℤ)) = _
    rw [auxB_liftParam, diffInput]
    have hu : u (t - (j.1 : ℤ) - 1) = u (t - 1 - (j.1 : ℤ)) := by congr 1; omega
    rw [hu]
  rw [hsum1, hsum2]
  have hp1 := hplant t
  have hp0 := hplant (t - 1)
  have heq_y : (∑ j : Fin n, plantA n θ j * y (t - 1 - (j.1 : ℤ))) =
      (∑ j : Fin n, plantA n θ j * y (t - (j.1 : ℤ))) -
        (∑ j : Fin n, plantA n θ j * (y (t - (j.1 : ℤ)) - y (t - 1 - (j.1 : ℤ)))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have heq_u : (∑ j : Fin n, plantB n θ j * u (t - 1 - (j.1 : ℤ))) =
      (∑ j : Fin n, plantB n θ j * u (t - (j.1 : ℤ))) -
        (∑ j : Fin n, plantB n θ j * (u (t - (j.1 : ℤ)) - u (t - 1 - (j.1 : ℤ)))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [trackingError, trackingError, diffDisturbance]
  have hp0' : y t = (∑ j : Fin n, plantA n θ j * y (t - 1 - (j.1 : ℤ))) +
      (∑ j : Fin n, plantB n θ j * u (t - 1 - (j.1 : ℤ))) + w (t - 1) := by
    simpa only [sub_add_cancel, sub_sub] using hp0
  linarith

end AuxiliaryModel

end Papers.arxiv_2508_12225
