module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohai Guo, Jiang Zhu, Xing Jiang,
   Fengzhong Qu, "Fast and Efficient Implementation of the Maximum Likelihood Estimation for the
   Linear Regression with Gaussian Model Uncertainty", arXiv:2507.11249 (v1),
   https://arxiv.org/abs/2507.11249v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Core Definitions for MLE in Linear Regression with Gaussian Model Uncertainty

This module formalizes the mathematical objects, objective functions, slack and lifted
reparameterizations, Lagrangian, Karush–Kuhn–Tucker (KKT) conditions, and scalar dual residual
equations of Ruohai Guo, Jiang Zhu, Xing Jiang, and Fengzhong Qu, *"Fast and Efficient
Implementation of the Maximum Likelihood Estimation for the Linear Regression with Gaussian Model
Uncertainty"*, `arXiv:2507.11249v1`.

## Main declarations

* `Papers.arxiv_2507_11249.eqNoiseVar`, `eqNoiseCovMatrix`, `measurementLaw`,
  `mleNegLogLikelihood`, `IsMLE`: Gaussian measurement law, equivalent noise variance
  `σ_e^2 ‖x‖^2 + σ_ε^2`, negative log-likelihood objective `f(y; x)`, and global MLE predicate.
* `Papers.arxiv_2507_11249.rotVec`, `unrotVec`, `tailNormSq`, `rotatedMleObj`: orthogonal SVD
  coordinate transforms `ỹ = Uᵀ y` and `x̃ = Vᵀ x`, tail squared norm `‖ỹ_{R+1:M}‖_2^2`, and
  SVD-rotated negative log-likelihood objective.
* `Papers.arxiv_2507_11249.IsSlackFeasible`, `slackObjH`, `IsSymSlackFeasible`, `symObjG`,
  `realSign`: slack reparameterization `(u, t)` and sign-aligned nonnegative slack problem `(o, t)`.
* `Papers.arxiv_2507_11249.quadTermQ`, `hessianMatrixQ`, `liftedObj`, `IsLiftedFeasible`,
  `liftedFeasibleSet`, `IsLiftedOptimal`, `liftedLagrangian`, `liftedDualObj`, `IsInteriorKKT`,
  `IsGeneralKKT`: squared-variable convex lifting `(w, z)`, linear feasible set, Lagrangian
  `L(w, z, ν, η)`, dual objective, interior KKT system (`w_j > 0` for `1 ≤ j ≤ R`), and general KKT
  system allowing boundary modes `w_j = 0` when `ỹ_j = 0`.
* `Papers.arxiv_2507_11249.dualZ`, `dualW`, `dualResidualG`, `dualResidualGDeriv`, `thresholdS`,
  `reconstructRotXNuZero`, `reconstructRotXNuNonzero`, `recoverRotXFromLifted`: dual
  primal-recovery maps, scalar secular function `g(ν)` and its derivative `g'(ν)`, rank-deficient
  regime threshold `S`, and primal reconstructions.

## Source correspondence

* `main_SP.tex`, Section 2: `eqNoiseVar`, `eqNoiseCovMatrix`,
  `measurementLaw`, `mleNegLogLikelihood`, `IsMLE`.
* Section 3: `rotVec`, `unrotVec`, `tailNormSq`,
  `rotatedMleObj`, `IsSlackFeasible`, `slackObjH`, `IsSymSlackFeasible`, `symObjG`, `quadTermQ`,
  `hessianMatrixQ`, `liftedObj`, `IsLiftedFeasible`, `liftedLagrangian`, `IsInteriorKKT`,
  `IsGeneralKKT`.
* Subsections 3.1–3.2: `thresholdS`, `dualZ`, `dualW`, `dualResidualG`,
  `dualResidualGDeriv`, `reconstructRotXNuZero`, `reconstructRotXNuNonzero`,
  `recoverRotXFromLifted`.

## Formalization Notes

See `README.md#formalization-notes` for boundary refinements when `ỹ_j = 0` for some
`1 ≤ j ≤ R` (captured here by distinguishing `IsInteriorKKT` from `IsGeneralKKT`).
-/

public section

namespace Papers.arxiv_2507_11249

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators

/-! ### 1. Gaussian Measurement Model and Negative Log-Likelihood (`§2`) -/

/-- Equivalent noise scalar variance `σ_e^2 ‖x‖_2^2 + σ_ε^2` of `ε_eq = E x + ε`
(`main_SP.tex`, Eq. `\label{eqnoise}`–`\label{measmodelred}`). -/
noncomputable def eqNoiseVar {N : ℕ} (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  σeSq * ‖x‖ ^ 2 + σepsSq

theorem eqNoiseVar_def {N : ℕ} (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    eqNoiseVar σeSq σepsSq x = σeSq * ‖x‖ ^ 2 + σepsSq := by rfl

@[simp, grind =]
theorem eqNoiseVar_apply {N : ℕ} (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    eqNoiseVar σeSq σepsSq x = σeSq * (∑ j : Fin N, (x j) ^ 2) + σepsSq := by
  rw [eqNoiseVar_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- At `x = 0`, the equivalent noise variance reduces to `σ_ε^2`. -/
theorem eqNoiseVar_zero {N : ℕ} (σeSq σepsSq : ℝ) :
    eqNoiseVar σeSq σepsSq (0 : EuclideanSpace ℝ (Fin N)) = σepsSq := by
  simp

/-- Positive-definite isotropic covariance matrix `(σ_e^2 ‖x‖_2^2 + σ_ε^2) I_M` of `ε_eq`. -/
noncomputable def eqNoiseCovMatrix {N : ℕ} (M : ℕ) (σeSq σepsSq : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  eqNoiseVar σeSq σepsSq x • (1 : Matrix (Fin M) (Fin M) ℝ)

theorem eqNoiseCovMatrix_def {N : ℕ} (M : ℕ) (σeSq σepsSq : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    eqNoiseCovMatrix M σeSq σepsSq x =
      eqNoiseVar σeSq σepsSq x • (1 : Matrix (Fin M) (Fin M) ℝ) := by rfl

@[simp, grind =]
theorem eqNoiseCovMatrix_apply {N M : ℕ} (σeSq σepsSq : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin M) :
    eqNoiseCovMatrix M σeSq σepsSq x i j =
      if i = j then eqNoiseVar σeSq σepsSq x else 0 := by
  rw [eqNoiseCovMatrix_def]
  simp [Matrix.one_apply]

/-- Marginalized multivariate Gaussian measurement distribution
`y ~ N(H x, (σ_e^2 ‖x‖_2^2 + σ_ε^2) I_M)` on `EuclideanSpace ℝ (Fin M)`
(`main_SP.tex`, Eq. `\label{measmodelred}`). -/
noncomputable def measurementLaw {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Measure (EuclideanSpace ℝ (Fin M)) :=
  multivariateGaussian (toEuclideanLin H x) (eqNoiseCovMatrix M σeSq σepsSq x)

theorem measurementLaw_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    measurementLaw H σeSq σepsSq x =
      multivariateGaussian (toEuclideanLin H x) (eqNoiseCovMatrix M σeSq σepsSq x) := by rfl

/-- Negative log-likelihood objective `f(y; x)` dropping additive constants
(`main_SP.tex`, Eq. `\label{fxydef}`):
`f(y; x) = ‖y - H x‖_2^2 / (2 (σ_e^2 ‖x‖_2^2 + σ_ε^2)) + (M / 2) log(σ_e^2 ‖x‖_2^2 + σ_ε^2)`. -/
noncomputable def mleNegLogLikelihood {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖y - toEuclideanLin H x‖ ^ 2 / (2 * eqNoiseVar σeSq σepsSq x) +
    ((M : ℝ) / 2) * Real.log (eqNoiseVar σeSq σepsSq x)

theorem mleNegLogLikelihood_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    mleNegLogLikelihood H y σeSq σepsSq x =
      ‖y - toEuclideanLin H x‖ ^ 2 / (2 * eqNoiseVar σeSq σepsSq x) +
        ((M : ℝ) / 2) * Real.log (eqNoiseVar σeSq σepsSq x) := by rfl

/-- Predicate asserting that `xHat` is a global minimizer (maximum likelihood estimator) of
`mleNegLogLikelihood H y σeSq σepsSq` over `EuclideanSpace ℝ (Fin N)`
(`main_SP.tex`, Eq. `\label{mle}`). -/
def IsMLE {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (xHat : EuclideanSpace ℝ (Fin N)) : Prop :=
  IsMinOn (mleNegLogLikelihood H y σeSq σepsSq) Set.univ xHat

theorem isMLE_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (xHat : EuclideanSpace ℝ (Fin N)) :
    IsMLE H y σeSq σepsSq xHat =
      IsMinOn (mleNegLogLikelihood H y σeSq σepsSq) Set.univ xHat := by rfl

@[simp, grind =]
theorem isMLE_iff {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (σeSq σepsSq : ℝ) (xHat : EuclideanSpace ℝ (Fin N)) :
    IsMLE H y σeSq σepsSq xHat ↔
      ∀ x : EuclideanSpace ℝ (Fin N),
        mleNegLogLikelihood H y σeSq σepsSq xHat ≤ mleNegLogLikelihood H y σeSq σepsSq x := by
  simp [IsMLE, isMinOn_iff]

/-! ### 2. SVD Coordinate Transforms and Rotated Objective (`§3`, Eqs. 6–8) -/

/-- Orthogonal transpose coordinate transform `v ↦ Qᵀ v` on `Fin K → ℝ` / `EuclideanSpace`
(`main_SP.tex`, Eq. `\label{defxy}`). -/
noncomputable def rotVec {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) : Fin K → ℝ :=
  Qᵀ *ᵥ v.ofLp

theorem rotVec_def {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) :
    rotVec Q v = Qᵀ *ᵥ v.ofLp := by rfl

@[simp, grind =]
theorem rotVec_apply {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    rotVec Q v i = ∑ k : Fin K, Q k i * v k := by
  simp [rotVec_def, Matrix.mulVec, dotProduct]

/-- Inverse orthogonal coordinate transform `ṽ ↦ Q ṽ` returning a vector in
`EuclideanSpace ℝ (Fin K)` (`main_SP.tex`, Eq. `\label{xMLend}`). -/
noncomputable def unrotVec {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (vTilde : Fin K → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (Q *ᵥ vTilde)

theorem unrotVec_def {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (vTilde : Fin K → ℝ) :
    unrotVec Q vTilde = WithLp.toLp 2 (Q *ᵥ vTilde) := by rfl

@[simp, grind =]
theorem unrotVec_apply {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (vTilde : Fin K → ℝ) (i : Fin K) :
    (unrotVec Q vTilde) i = (Q *ᵥ vTilde) i := by rfl

/-- Tail squared Euclidean norm `‖v_{R+1:K}‖_2^2 = ∑_{i : Fin K, R ≤ i} v_i^2`
(vanishing when `R ≥ K`, matching `main_SP.tex` line 246). -/
def tailNormSq {K : ℕ} (R : ℕ) (v : Fin K → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ R ≤ (i : ℕ)), v i ^ 2

theorem tailNormSq_def {K : ℕ} (R : ℕ) (v : Fin K → ℝ) :
    tailNormSq R v = ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ R ≤ (i : ℕ)), v i ^ 2 := by rfl

@[simp, grind =]
theorem tailNormSq_of_le {K R : ℕ} (hKR : K ≤ R) (v : Fin K → ℝ) :
    tailNormSq R v = 0 := by
  rw [tailNormSq_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hge : R ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
  omega

/-- Prefix squared Euclidean norm `‖v_{1:R}‖_2^2 = ∑_{j : Fin R} v_j^2` for `R ≤ K`. -/
def prefixNormSq {K R : ℕ} (hRK : R ≤ K) (v : Fin K → ℝ) : ℝ :=
  ∑ j : Fin R, v (Fin.castLE hRK j) ^ 2

theorem prefixNormSq_def {K R : ℕ} (hRK : R ≤ K) (v : Fin K → ℝ) :
    prefixNormSq hRK v = ∑ j : Fin R, v (Fin.castLE hRK j) ^ 2 := by rfl

/-- SVD-rotated negative log-likelihood objective in `x̃ ∈ ℝ^N`
(`main_SP.tex`, Eq. `\label{MLtildefunc}`). -/
noncomputable def rotatedMleObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (xTilde : Fin N → ℝ) : ℝ :=
  let var := σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq
  ((∑ j : Fin R, (yTilde (Fin.castLE hRM j) - lam j * xTilde (Fin.castLE hRN j)) ^ 2) +
      tailNormSq R yTilde) / (2 * var) +
    ((M : ℝ) / 2) * Real.log var

theorem rotatedMleObj_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (xTilde : Fin N → ℝ) :
    rotatedMleObj hRM hRN lam yTilde σeSq σepsSq xTilde =
      ((∑ j : Fin R, (yTilde (Fin.castLE hRM j) - lam j * xTilde (Fin.castLE hRN j)) ^ 2) +
          tailNormSq R yTilde) / (2 * (σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq)) +
        ((M : ℝ) / 2) * Real.log (σeSq * (∑ i : Fin N, xTilde i ^ 2) + σepsSq) := by rfl

/-! ### 3. Slack `(u, t)` and Sign-Aligned `(o, t)` Reparameterizations (`§3`, Eqs. 9–14) -/

/-- Sign convention `realSign r ∈ {1, -1}` (`1` for `0 ≤ r`, `-1` for `r < 0`) so that
`realSign r * |r| = r` and `(realSign r)^2 = 1` everywhere (including at `r = 0`). -/
noncomputable def realSign (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else -1

theorem realSign_def (r : ℝ) : realSign r = if 0 ≤ r then 1 else -1 := by rfl

@[simp, grind =]
theorem realSign_sq (r : ℝ) : realSign r ^ 2 = 1 := by
  rw [realSign_def]
  split_ifs <;> norm_num

@[simp, grind =]
theorem realSign_mul_abs (r : ℝ) : realSign r * |r| = r := by
  rw [realSign_def]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · push Not at h
    simp [abs_of_neg h]

@[simp, grind =]
theorem abs_mul_realSign (r : ℝ) : |r| * realSign r = r := by
  rw [mul_comm, realSign_mul_abs]

/-- Feasibility predicate for the `(u, t)` slack problem (`main_SP.tex`, Eq. `\label{solvehtu}`):
`0 < t` and `∑_{i=1}^N σ_e^2 u_i^2 + σ_ε^2 t^2 = 1`. -/
def IsSlackFeasible {N : ℕ} (σeSq σepsSq : ℝ) (u : Fin N → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ (∑ i : Fin N, σeSq * u i ^ 2) + σepsSq * t ^ 2 = 1

theorem isSlackFeasible_def {N : ℕ} (σeSq σepsSq : ℝ) (u : Fin N → ℝ) (t : ℝ) :
    IsSlackFeasible σeSq σepsSq u t =
      (0 < t ∧ (∑ i : Fin N, σeSq * u i ^ 2) + σepsSq * t ^ 2 = 1) := by rfl

@[simp, grind =]
theorem isSlackFeasible_iff {N : ℕ} (σeSq σepsSq : ℝ) (u : Fin N → ℝ) (t : ℝ) :
    IsSlackFeasible σeSq σepsSq u t ↔
      0 < t ∧ (∑ i : Fin N, σeSq * u i ^ 2) + σepsSq * t ^ 2 = 1 := by rfl

/-- Objective `h(u, t)` of the `(u, t)` slack problem (`main_SP.tex`, Eq. `\label{hutdef}`). -/
noncomputable def slackObjH {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (u : Fin N → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin R, (yTilde (Fin.castLE hRM j) * t - lam j * u (Fin.castLE hRN j)) ^ 2) +
    (1 / 2 : ℝ) * tailNormSq R yTilde * t ^ 2 - (M : ℝ) * Real.log t

theorem slackObjH_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (u : Fin N → ℝ) (t : ℝ) :
    slackObjH hRM hRN lam yTilde u t =
      (1 / 2 : ℝ) *
          (∑ j : Fin R, (yTilde (Fin.castLE hRM j) * t - lam j * u (Fin.castLE hRN j)) ^ 2) +
        (1 / 2 : ℝ) * tailNormSq R yTilde * t ^ 2 - (M : ℝ) * Real.log t := by rfl

/-- Feasibility predicate for the nonnegative sign-aligned `(o, t)` problem
(`main_SP.tex`, Eq. `\label{solvehsymtu}`). -/
def IsSymSlackFeasible {N : ℕ} (σeSq σepsSq : ℝ) (o : Fin N → ℝ) (t : ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ o i) ∧ 0 < t ∧ (∑ i : Fin N, σeSq * o i ^ 2) + σepsSq * t ^ 2 = 1

theorem isSymSlackFeasible_def {N : ℕ} (σeSq σepsSq : ℝ) (o : Fin N → ℝ) (t : ℝ) :
    IsSymSlackFeasible σeSq σepsSq o t =
      ((∀ i : Fin N, 0 ≤ o i) ∧ 0 < t ∧ (∑ i : Fin N, σeSq * o i ^ 2) + σepsSq * t ^ 2 = 1) := by
  rfl

@[simp, grind =]
theorem isSymSlackFeasible_iff {N : ℕ} (σeSq σepsSq : ℝ) (o : Fin N → ℝ) (t : ℝ) :
    IsSymSlackFeasible σeSq σepsSq o t ↔
      (∀ i : Fin N, 0 ≤ o i) ∧ 0 < t ∧ (∑ i : Fin N, σeSq * o i ^ 2) + σepsSq * t ^ 2 = 1 := by
  rfl

/-- Objective `g(o, t)` of the sign-aligned slack problem (`main_SP.tex`, Eq. `\label{got}`). -/
noncomputable def symObjG {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (o : Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ j : Fin R,
      (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 + lam j ^ 2 * o (Fin.castLE hRN j) ^ 2 -
        2 * t * |yTilde (Fin.castLE hRM j)| * lam j * o (Fin.castLE hRN j))) +
    (1 / 2 : ℝ) * tailNormSq R yTilde * t ^ 2 - (M : ℝ) * Real.log t

theorem symObjG_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (o : Fin N → ℝ) (t : ℝ) :
    symObjG hRM hRN lam yTilde o t =
      (∑ j : Fin R,
          (1 / 2 : ℝ) *
            (yTilde (Fin.castLE hRM j) ^ 2 * t ^ 2 + lam j ^ 2 * o (Fin.castLE hRN j) ^ 2 -
              2 * t * |yTilde (Fin.castLE hRM j)| * lam j * o (Fin.castLE hRN j))) +
        (1 / 2 : ℝ) * tailNormSq R yTilde * t ^ 2 - (M : ℝ) * Real.log t := by rfl

/-! ### 4. Lifted Convex Program `(w, z)`, Lagrangian, and KKT Conditions (`§3`, Eqs. 15–18) -/

/-- Auxiliary function `q(w, z) = -√z ∑_{j=1}^R C_j √w_j` studied in Proposition 1
(`main_SP.tex`, lines 324–326). -/
noncomputable def quadTermQ {R : ℕ} (C : Fin R → ℝ) (w : Fin R → ℝ) (z : ℝ) : ℝ :=
  -Real.sqrt z * ∑ j : Fin R, C j * Real.sqrt (w j)

theorem quadTermQ_def {R : ℕ} (C : Fin R → ℝ) (w : Fin R → ℝ) (z : ℝ) :
    quadTermQ C w z = -Real.sqrt z * ∑ j : Fin R, C j * Real.sqrt (w j) := by rfl

/-- Exact block Hessian matrix `∇² q(w, z)` from `main_SP.tex`, Eq. `\label{henssian}`:
`∂²q/∂z² = (1/4) ∑_j C_j w_j^{1/2} z^{-3/2}`, `p_j = (1/4) C_j w_j^{-3/2} z^{1/2}`,
`d_j = -(1/4) C_j w_j^{-1/2} z^{-1/2}`. -/
noncomputable def hessianMatrixQ {R : ℕ} (C : Fin R → ℝ) (w : Fin R → ℝ) (z : ℝ) :
    Matrix (Unit ⊕ Fin R) (Unit ⊕ Fin R) ℝ :=
  let dzz : Matrix Unit Unit ℝ :=
    Matrix.of fun _ _ ↦
      (1 / 4 : ℝ) * ∑ j : Fin R, C j * Real.sqrt (w j) / (z * Real.sqrt z)
  let dVec : Fin R → ℝ :=
    fun j ↦ -(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z)
  let pVec : Fin R → ℝ :=
    fun j ↦ (1 / 4 : ℝ) * C j * Real.sqrt z / (w j * Real.sqrt (w j))
  Matrix.fromBlocks dzz (Matrix.of fun _ j ↦ dVec j) (Matrix.of fun j _ ↦ dVec j)
    (Matrix.diagonal pVec)

theorem hessianMatrixQ_def {R : ℕ} (C : Fin R → ℝ) (w : Fin R → ℝ) (z : ℝ) :
    hessianMatrixQ C w z =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦
          (1 / 4 : ℝ) * ∑ j : Fin R, C j * Real.sqrt (w j) / (z * Real.sqrt z))
        (Matrix.of fun _ j ↦ -(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z))
        (Matrix.of fun j _ ↦ -(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z))
        (Matrix.diagonal fun j ↦ (1 / 4 : ℝ) * C j * Real.sqrt z / (w j * Real.sqrt (w j))) := by
  rfl

/-- Objective function of the lifted convex optimization problem in `(w, z)`
(`main_SP.tex`, Eq. `\label{optobj}`). -/
noncomputable def liftedObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (w : Fin N → ℝ) (z : ℝ) : ℝ :=
  (∑ j : Fin R,
      (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * z + lam j ^ 2 * w (Fin.castLE hRN j) -
        2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (w (Fin.castLE hRN j) * z))) +
    (1 / 2 : ℝ) * tailNormSq R yTilde * z - (1 / 2 : ℝ) * (M : ℝ) * Real.log z

theorem liftedObj_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (w : Fin N → ℝ) (z : ℝ) :
    liftedObj hRM hRN lam yTilde w z =
      (∑ j : Fin R,
          (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * z + lam j ^ 2 * w (Fin.castLE hRN j) -
            2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (w (Fin.castLE hRN j) * z))) +
        (1 / 2 : ℝ) * tailNormSq R yTilde * z - (1 / 2 : ℝ) * (M : ℝ) * Real.log z := by rfl

/-- Feasibility predicate for the lifted `(w, z)` convex optimization problem
(`main_SP.tex`, Eqs. `\label{equcons}`–`\label{inequconsi}`). -/
def IsLiftedFeasible {N : ℕ} (σeSq σepsSq : ℝ) (w : Fin N → ℝ) (z : ℝ) : Prop :=
  0 < z ∧ (∀ i : Fin N, 0 ≤ w i) ∧ (∑ i : Fin N, σeSq * w i) + σepsSq * z = 1

theorem isLiftedFeasible_def {N : ℕ} (σeSq σepsSq : ℝ) (w : Fin N → ℝ) (z : ℝ) :
    IsLiftedFeasible σeSq σepsSq w z =
      (0 < z ∧ (∀ i : Fin N, 0 ≤ w i) ∧ (∑ i : Fin N, σeSq * w i) + σepsSq * z = 1) := by rfl

@[simp, grind =]
theorem isLiftedFeasible_iff {N : ℕ} (σeSq σepsSq : ℝ) (w : Fin N → ℝ) (z : ℝ) :
    IsLiftedFeasible σeSq σepsSq w z ↔
      0 < z ∧ (∀ i : Fin N, 0 ≤ w i) ∧ (∑ i : Fin N, σeSq * w i) + σepsSq * z = 1 := by rfl

/-- Feasible set `{(w, z) | IsLiftedFeasible σeSq σepsSq w z}` in `(Fin N → ℝ) × ℝ`. -/
def liftedFeasibleSet (N : ℕ) (σeSq σepsSq : ℝ) : Set ((Fin N → ℝ) × ℝ) :=
  {p | IsLiftedFeasible σeSq σepsSq p.1 p.2}

theorem liftedFeasibleSet_def (N : ℕ) (σeSq σepsSq : ℝ) :
    liftedFeasibleSet N σeSq σepsSq = {p | IsLiftedFeasible σeSq σepsSq p.1 p.2} := by rfl

@[simp, grind =]
theorem mem_liftedFeasibleSet_iff {N : ℕ} (σeSq σepsSq : ℝ) {p : (Fin N → ℝ) × ℝ} :
    p ∈ liftedFeasibleSet N σeSq σepsSq ↔ IsLiftedFeasible σeSq σepsSq p.1 p.2 := by rfl

/-- Global optimality predicate for the lifted `(w, z)` convex problem. -/
def IsLiftedOptimal {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (wStar : Fin N → ℝ) (zStar : ℝ) :
    Prop :=
  IsLiftedFeasible σeSq σepsSq wStar zStar ∧
    ∀ w z, IsLiftedFeasible σeSq σepsSq w z →
      liftedObj hRM hRN lam yTilde wStar zStar ≤ liftedObj hRM hRN lam yTilde w z

theorem isLiftedOptimal_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (wStar : Fin N → ℝ) (zStar : ℝ) :
    IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar =
      (IsLiftedFeasible σeSq σepsSq wStar zStar ∧
        ∀ w z, IsLiftedFeasible σeSq σepsSq w z →
          liftedObj hRM hRN lam yTilde wStar zStar ≤ liftedObj hRM hRN lam yTilde w z) := by rfl

@[simp, grind =]
theorem isLiftedOptimal_iff {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (wStar : Fin N → ℝ) (zStar : ℝ) :
    IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar ↔
      IsLiftedFeasible σeSq σepsSq wStar zStar ∧
        ∀ w z, IsLiftedFeasible σeSq σepsSq w z →
          liftedObj hRM hRN lam yTilde wStar zStar ≤ liftedObj hRM hRN lam yTilde w z := by rfl

/-- Lagrangian function `L(w, z, ν, η)` of the lifted convex problem
(`main_SP.tex`, Eq. `\label{Larg}`). -/
noncomputable def liftedLagrangian {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (w : Fin N → ℝ) (z : ℝ) (ν : ℝ) (η : Fin N → ℝ) : ℝ :=
  liftedObj hRM hRN lam yTilde w z +
    ν * ((∑ i : Fin N, σeSq * w i) + σepsSq * z - 1) -
    ∑ i : Fin N, η i * w i

theorem liftedLagrangian_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (w : Fin N → ℝ) (z : ℝ) (ν : ℝ) (η : Fin N → ℝ) :
    liftedLagrangian hRM hRN lam yTilde σeSq σepsSq w z ν η =
      liftedObj hRM hRN lam yTilde w z +
        ν * ((∑ i : Fin N, σeSq * w i) + σepsSq * z - 1) -
        ∑ i : Fin N, η i * w i := by rfl

/-- Domain `{(w, z) | (∀ i, 0 ≤ w i) ∧ 0 < z}` of the lifted objective and Lagrangian. -/
def liftedDomain (N : ℕ) : Set ((Fin N → ℝ) × ℝ) :=
  {p | (∀ i : Fin N, 0 ≤ p.1 i) ∧ 0 < p.2}

theorem liftedDomain_def (N : ℕ) :
    liftedDomain N = {p | (∀ i : Fin N, 0 ≤ p.1 i) ∧ 0 < p.2} := by rfl

@[simp, grind =]
theorem mem_liftedDomain_iff {N : ℕ} {p : (Fin N → ℝ) × ℝ} :
    p ∈ liftedDomain N ↔ (∀ i : Fin N, 0 ≤ p.1 i) ∧ 0 < p.2 := by rfl

/-- Dual function `g_dual(ν, η) = inf_{(w, z) ∈ liftedDomain N} L(w, z, ν, η)` valued in `EReal`
so unbounded-below dual points evaluate cleanly to `⊥` without junk defaults. -/
noncomputable def liftedDualObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (ν : ℝ) (η : Fin N → ℝ) : EReal :=
  sInf ((fun p : (Fin N → ℝ) × ℝ ↦
    (liftedLagrangian hRM hRN lam yTilde σeSq σepsSq p.1 p.2 ν η : EReal)) '' liftedDomain N)

theorem liftedDualObj_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (ν : ℝ) (η : Fin N → ℝ) :
    liftedDualObj hRM hRN lam yTilde σeSq σepsSq ν η =
      sInf ((fun p : (Fin N → ℝ) × ℝ ↦
        (liftedLagrangian hRM hRN lam yTilde σeSq σepsSq p.1 p.2 ν η : EReal)) ''
          liftedDomain N) := by
  rfl

/-- Interior KKT conditions (`main_SP.tex`, Eq. `\label{KKTcon}`, where `w_j > 0` for all
`j : Fin R` so `w_j^{-1/2}` is finite and strictly positive). -/
def IsInteriorKKT {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (w : Fin N → ℝ) (z : ℝ) (ν : ℝ) (η : Fin N → ℝ) : Prop :=
  IsLiftedFeasible σeSq σepsSq w z ∧
    (∀ j : Fin R, 0 < w (Fin.castLE hRN j)) ∧
    (∀ i : Fin N, 0 ≤ η i) ∧
    (∀ i : Fin N, η i * w i = 0) ∧
    (∀ j : Fin R,
      (1 / 2 : ℝ) * lam j ^ 2 -
        (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt z / Real.sqrt (w (Fin.castLE hRN j)) +
        ν * σeSq - η (Fin.castLE hRN j) = 0) ∧
    (∀ i : Fin N, R ≤ (i : ℕ) → ν * σeSq - η i = 0) ∧
    (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
      (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
        Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z) +
      (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / z + ν * σepsSq = 0

theorem isInteriorKKT_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (w : Fin N → ℝ) (z : ℝ) (ν : ℝ) (η : Fin N → ℝ) :
    IsInteriorKKT hRM hRN lam yTilde σeSq σepsSq w z ν η ↔
      IsLiftedFeasible σeSq σepsSq w z ∧
        (∀ j : Fin R, 0 < w (Fin.castLE hRN j)) ∧
        (∀ i : Fin N, 0 ≤ η i) ∧
        (∀ i : Fin N, η i * w i = 0) ∧
        (∀ j : Fin R,
          (1 / 2 : ℝ) * lam j ^ 2 -
            (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt z / Real.sqrt (w (Fin.castLE hRN j)) +
            ν * σeSq - η (Fin.castLE hRN j) = 0) ∧
        (∀ i : Fin N, R ≤ (i : ℕ) → ν * σeSq - η i = 0) ∧
        (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
          (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z) +
          (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / z + ν * σepsSq = 0 := by
  rfl

/-- General KKT optimality system on the entire feasible domain `w ≥ 0, z > 0`:
for each `j < R`, either `w_j > 0` with the interior stationarity equation `\label{KKTwj}`, or
`w_j = 0` with `ỹ_j = 0` (the only case where `w_j = 0` can be optimal, since
`-|ỹ_j| λ_j √(w_j z)` has infinite inward slope when `ỹ_j ≠ 0`) and
`(1/2) λ_j^2 + ν σ_e^2 - η_j = 0`. -/
def IsGeneralKKT {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (w : Fin N → ℝ) (z : ℝ) (ν : ℝ) (η : Fin N → ℝ) : Prop :=
  IsLiftedFeasible σeSq σepsSq w z ∧
    (∀ i : Fin N, 0 ≤ η i) ∧
    (∀ i : Fin N, η i * w i = 0) ∧
    (∀ j : Fin R,
      (0 < w (Fin.castLE hRN j) ∧
        (1 / 2 : ℝ) * lam j ^ 2 -
          (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt z / Real.sqrt (w (Fin.castLE hRN j)) +
          ν * σeSq - η (Fin.castLE hRN j) = 0) ∨
      (w (Fin.castLE hRN j) = 0 ∧ yTilde (Fin.castLE hRM j) = 0 ∧
        (1 / 2 : ℝ) * lam j ^ 2 + ν * σeSq - η (Fin.castLE hRN j) = 0)) ∧
    (∀ i : Fin N, R ≤ (i : ℕ) → ν * σeSq - η i = 0) ∧
    (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
      (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
        Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z) +
      (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / z + ν * σepsSq = 0

theorem isGeneralKKT_def {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (w : Fin N → ℝ) (z : ℝ) (ν : ℝ) (η : Fin N → ℝ) :
    IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η ↔
      IsLiftedFeasible σeSq σepsSq w z ∧
        (∀ i : Fin N, 0 ≤ η i) ∧
        (∀ i : Fin N, η i * w i = 0) ∧
        (∀ j : Fin R,
          (0 < w (Fin.castLE hRN j) ∧
            (1 / 2 : ℝ) * lam j ^ 2 -
              (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
                Real.sqrt z / Real.sqrt (w (Fin.castLE hRN j)) +
              ν * σeSq - η (Fin.castLE hRN j) = 0) ∨
          (w (Fin.castLE hRN j) = 0 ∧ yTilde (Fin.castLE hRM j) = 0 ∧
            (1 / 2 : ℝ) * lam j ^ 2 + ν * σeSq - η (Fin.castLE hRN j) = 0)) ∧
        (∀ i : Fin N, R ≤ (i : ℕ) → ν * σeSq - η i = 0) ∧
        (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
          (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z) +
          (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / z + ν * σepsSq = 0 := by
  rfl

/-! ### 5. Secular Residual `g(ν)`, Threshold `S`, and Primal Recovery (`§§3.1–3.2`) -/

/-- Rank-deficient threshold scalar `S` (`main_SP.tex`, Eq. `\label{sumgeq0}`):
`S = 1 / σ_e^2 - (∑_{j=1}^R ỹ_j^2 / λ_j^2 + σ_ε^2 / σ_e^2) * (M / ‖ỹ_{R+1:M}‖_2^2)`. -/
noncomputable def thresholdS {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) : ℝ :=
  1 / σeSq -
    ((∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) + σepsSq / σeSq) *
      ((M : ℝ) / tailNormSq R yTilde)

theorem thresholdS_def {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) :
    thresholdS hRM lam yTilde σeSq σepsSq =
      1 / σeSq -
        ((∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) + σepsSq / σeSq) *
          ((M : ℝ) / tailNormSq R yTilde) := by rfl

/-- Primal variable `z(ν)` as a function of the dual multiplier `ν`
(`main_SP.tex`, Eq. `\label{znu}`). -/
noncomputable def dualZ {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) : ℝ :=
  1 / ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2) + σepsSq)

theorem dualZ_def {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) :
    dualZ hRM lam yTilde σeSq σepsSq ν =
      1 / ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * ν * σeSq) ^ 2) + σepsSq) := by rfl

/-- Primal variable vector `w(ν)` on `Fin N` (`w_j(ν)` from Eq. `\label{wnu}` for `j < R`, and `0`
for `i ≥ R` as in Eq. `\label{wi0}`). -/
noncomputable def dualW {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) (i : Fin N) : ℝ :=
  if hi : (i : ℕ) < R then
    let j : Fin R := ⟨i.1, hi⟩
    dualZ hRM lam yTilde σeSq σepsSq ν *
      (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * ν * σeSq) ^ 2)
  else 0

theorem dualW_def {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) (i : Fin N) :
    dualW hRM lam yTilde σeSq σepsSq ν i =
      if hi : (i : ℕ) < R then
        dualZ hRM lam yTilde σeSq σepsSq ν *
          (yTilde (Fin.castLE hRM ⟨i.1, hi⟩) ^ 2 * lam ⟨i.1, hi⟩ ^ 2 /
            (lam ⟨i.1, hi⟩ ^ 2 + 2 * ν * σeSq) ^ 2)
      else 0 := by rfl

@[simp, grind =]
theorem dualW_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) (j : Fin R) :
    dualW hRM lam yTilde σeSq σepsSq ν (Fin.castLE hRN j) =
      dualZ hRM lam yTilde σeSq σepsSq ν *
        (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * ν * σeSq) ^ 2) := by
  simp [dualW_def, j.2]

@[simp, grind =]
theorem dualW_of_ge {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ)
    {i : Fin N} (hi : R ≤ (i : ℕ)) :
    dualW hRM lam yTilde σeSq σepsSq ν i = 0 := by
  have hnot : ¬ ((i : ℕ) < R) := not_lt.mpr hi
  simp [dualW_def, hnot]

/-- Scalar dual residual function `g(ν)` (`main_SP.tex`, Eq. `\label{Rnufunc}`). -/
noncomputable def dualResidualG {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) : ℝ :=
  (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq)) +
    (1 / 2 : ℝ) * tailNormSq R yTilde -
    ((M : ℝ) / 2) *
      ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2) + σepsSq) +
    ν * σepsSq

theorem dualResidualG_def {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) :
    dualResidualG hRM lam yTilde σeSq σepsSq ν =
      (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq)) +
        (1 / 2 : ℝ) * tailNormSq R yTilde -
        ((M : ℝ) / 2) *
          ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * ν * σeSq) ^ 2) + σepsSq) +
        ν * σepsSq := by rfl

/-- First derivative formula `g'(ν)` from `main_SP.tex`, line 582. -/
noncomputable def dualResidualGDeriv {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) : ℝ :=
  (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * σeSq /
      (lam j ^ 2 + 2 * ν * σeSq) ^ 2) +
    2 * (M : ℝ) *
      (∑ j : Fin R, σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 3) +
    σepsSq

theorem dualResidualGDeriv_def {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (ν : ℝ) :
    dualResidualGDeriv hRM lam yTilde σeSq σepsSq ν =
      (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * σeSq /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2) +
        2 * (M : ℝ) *
          (∑ j : Fin R, σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * ν * σeSq) ^ 3) +
        σepsSq := by rfl

/-- Primal rotated estimator `x̃*` in the `ν = 0` regime (`main_SP.tex`, Eqs. `\label{xstar}`):
`x̃*_j = ỹ_j / λ_j` for `j < R`, and
`x̃*_i = sgn_i * √(w_i* / z*)` for `i ≥ R` (with `sgn_i ∈ {1, -1}`). -/
noncomputable def reconstructRotXNuZero {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (sgn : Fin N → ℝ) (zStar : ℝ)
    (i : Fin N) : ℝ :=
  if hi : (i : ℕ) < R then
    yTilde (Fin.castLE hRM ⟨i.1, hi⟩) / lam ⟨i.1, hi⟩
  else
    sgn i * Real.sqrt (wTail i / zStar)

theorem reconstructRotXNuZero_def {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (sgn : Fin N → ℝ) (zStar : ℝ)
    (i : Fin N) :
    reconstructRotXNuZero hRM lam yTilde wTail sgn zStar i =
      if hi : (i : ℕ) < R then
        yTilde (Fin.castLE hRM ⟨i.1, hi⟩) / lam ⟨i.1, hi⟩
      else
        sgn i * Real.sqrt (wTail i / zStar) := by rfl

@[simp, grind =]
theorem reconstructRotXNuZero_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (sgn : Fin N → ℝ) (zStar : ℝ)
    (j : Fin R) :
    reconstructRotXNuZero hRM lam yTilde wTail sgn zStar (Fin.castLE hRN j) =
      yTilde (Fin.castLE hRM j) / lam j := by
  simp [reconstructRotXNuZero_def, j.2]

@[simp, grind =]
theorem reconstructRotXNuZero_of_ge {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (sgn : Fin N → ℝ) (zStar : ℝ)
    {i : Fin N} (hi : R ≤ (i : ℕ)) :
    reconstructRotXNuZero hRM lam yTilde wTail sgn zStar i =
      sgn i * Real.sqrt (wTail i / zStar) := by
  have hnot : ¬ ((i : ℕ) < R) := not_lt.mpr hi
  simp [reconstructRotXNuZero_def, hnot]

/-- Primal rotated estimator `x̃*` in the `ν ≠ 0` regime (`main_SP.tex`, Eqs.
`\label{xstarwi0}`): `x̃*_j = ỹ_j λ_j / (λ_j^2 + 2 ν* σ_e^2)` for `j < R`, and `0` for
`i ≥ R`. -/
noncomputable def reconstructRotXNuNonzero {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq : ℝ) (νStar : ℝ) (i : Fin N) : ℝ :=
  if hi : (i : ℕ) < R then
    let j : Fin R := ⟨i.1, hi⟩
    yTilde (Fin.castLE hRM j) * lam j / (lam j ^ 2 + 2 * νStar * σeSq)
  else 0

theorem reconstructRotXNuNonzero_def {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq : ℝ) (νStar : ℝ) (i : Fin N) :
    reconstructRotXNuNonzero hRM lam yTilde σeSq νStar i =
      if hi : (i : ℕ) < R then
        yTilde (Fin.castLE hRM ⟨i.1, hi⟩) * lam ⟨i.1, hi⟩ /
          (lam ⟨i.1, hi⟩ ^ 2 + 2 * νStar * σeSq)
      else 0 := by rfl

@[simp, grind =]
theorem reconstructRotXNuNonzero_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq : ℝ) (νStar : ℝ) (j : Fin R) :
    reconstructRotXNuNonzero hRM lam yTilde σeSq νStar (Fin.castLE hRN j) =
      yTilde (Fin.castLE hRM j) * lam j / (lam j ^ 2 + 2 * νStar * σeSq) := by
  simp [reconstructRotXNuNonzero_def, j.2]

@[simp, grind =]
theorem reconstructRotXNuNonzero_of_ge {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq : ℝ) (νStar : ℝ)
    {i : Fin N} (hi : R ≤ (i : ℕ)) :
    reconstructRotXNuNonzero hRM lam yTilde σeSq νStar i = 0 := by
  have hnot : ¬ ((i : ℕ) < R) := not_lt.mpr hi
  simp [reconstructRotXNuNonzero_def, hnot]

/-- General primal recovery map from a lifted feasible point `(w, z)` to `x̃ ∈ ℝ^N`
(`main_SP.tex`, Eq. `\label{xstar}`): `x̃_j = realSign(ỹ_j) √(w_j / z)` for `j < R`, and
`x̃_i = sgn_i √(w_i / z)` for `i ≥ R`. -/
noncomputable def recoverRotXFromLifted {M N R : ℕ} (hRM : R ≤ M)
    (yTilde : Fin M → ℝ) (sgn : Fin N → ℝ) (w : Fin N → ℝ) (z : ℝ) (i : Fin N) : ℝ :=
  if hi : (i : ℕ) < R then
    realSign (yTilde (Fin.castLE hRM ⟨i.1, hi⟩)) * Real.sqrt (w i / z)
  else
    sgn i * Real.sqrt (w i / z)

theorem recoverRotXFromLifted_def {M N R : ℕ} (hRM : R ≤ M)
    (yTilde : Fin M → ℝ) (sgn : Fin N → ℝ) (w : Fin N → ℝ) (z : ℝ) (i : Fin N) :
    recoverRotXFromLifted hRM yTilde sgn w z i =
      if hi : (i : ℕ) < R then
        realSign (yTilde (Fin.castLE hRM ⟨i.1, hi⟩)) * Real.sqrt (w i / z)
      else
        sgn i * Real.sqrt (w i / z) := by rfl

@[simp, grind =]
theorem recoverRotXFromLifted_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (yTilde : Fin M → ℝ) (sgn : Fin N → ℝ) (w : Fin N → ℝ) (z : ℝ) (j : Fin R) :
    recoverRotXFromLifted hRM yTilde sgn w z (Fin.castLE hRN j) =
      realSign (yTilde (Fin.castLE hRM j)) * Real.sqrt (w (Fin.castLE hRN j) / z) := by
  simp [recoverRotXFromLifted_def, j.2]

@[simp, grind =]
theorem recoverRotXFromLifted_of_ge {M N R : ℕ} (hRM : R ≤ M)
    (yTilde : Fin M → ℝ) (sgn : Fin N → ℝ) (w : Fin N → ℝ) (z : ℝ)
    {i : Fin N} (hi : R ≤ (i : ℕ)) :
    recoverRotXFromLifted hRM yTilde sgn w z i = sgn i * Real.sqrt (w i / z) := by
  have hnot : ¬ ((i : ℕ) < R) := not_lt.mpr hi
  simp [recoverRotXFromLifted_def, hnot]

end Papers.arxiv_2507_11249
