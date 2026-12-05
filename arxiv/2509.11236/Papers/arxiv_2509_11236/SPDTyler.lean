
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Sahinoglu, Shahin Shahrampour, "Online
   Optimization on Hadamard Manifolds: Curvature Independent Regret Bounds on Horospherically
   Convex Objectives", arXiv:2509.11236, https://arxiv.org/abs/2509.11236. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.Busemann
public import Papers.arxiv_2509_11236.SPDManifold

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Instances.Matrix

/-!
# Online Tyler's M-Estimator on the SPD Manifold

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Section IV-A experiment model (`Online Tyler's M-Estimator on SPD Manifold`) from
Sahinoglu–Shahrampour (`arXiv:2509.11236v1`), built on `Papers.arxiv_2509_11236.SPDManifold` and
`PaperLib.Geometry.Riemannian.PositiveDefiniteMetric`.

## Main declarations
* `tylerQuadForm`, `tylerQuadForm_def`, `tylerQuadForm_pos`, `tylerLoss`, `tylerLoss_def`.
* `tylerEucGrad`, `tylerEucGrad_def`, `tylerEucGrad_isSymm`, `tylerRGrad`, `tylerRGrad_def`,
  `tylerRGrad_isSymm`, `tylerRGrad_eq_mul_tylerEucGrad`,
  `traceMetric_tylerRGrad_eq_trace_tylerEucGrad`.
* `hasFDerivAt_tylerLoss`, `hasDerivAt_tylerLoss_spdExp`, `tylerRGrad_unique`,
  `traceMetric_tylerRGrad_self`, `abs_tylerLoss_sub_le`, `lipschitzWith_one_tylerLoss`.
* `tyler_rogd_update`, `busemannRay_tylerRGrad_eq`.

## Source correspondence
* `numerical.tex` (`arXiv:2509.11236v1`, Section IV-A):
  * `numerical.tex:33`: `tylerQuadForm`, `tylerLoss`.
  * `numerical.tex:34-36`: `abs_tylerLoss_sub_le`, `lipschitzWith_one_tylerLoss`,
    `busemannRay_tylerRGrad_eq`.
  * `numerical.tex:38`: `tylerEucGrad`, `tylerRGrad`, `tylerRGrad_eq_mul_tylerEucGrad`,
    `hasFDerivAt_tylerLoss`, `hasDerivAt_tylerLoss_spdExp`, `traceMetric_tylerRGrad_self`.
  * `numerical.tex:42-47`: `tyler_rogd_update`.
-/

public section

noncomputable section

open Finset Filter Matrix Topology Unitary
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_11236

section TylerEstimator

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isSymm_iff_isHermitian {m : Type*} (A : Matrix m m ℝ) :
    A.IsSymm ↔ A.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.symm

private lemma isHermitian_smul {m : Type*} {A : Matrix m m ℝ} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Quadratic form `s = aᵀ Σ⁻¹ a` appearing in Tyler's `M`-estimator (`numerical.tex:38`). -/
def tylerQuadForm (a : n → ℝ) (X : Matrix.PosDefMatrix n) : ℝ :=
  dotProduct a ((X : Matrix n n ℝ)⁻¹ *ᵥ a)

/-- Unfolding lemma for `tylerQuadForm`. -/
theorem tylerQuadForm_def (a : n → ℝ) (X : Matrix.PosDefMatrix n) :
    tylerQuadForm a X = dotProduct a ((X : Matrix n n ℝ)⁻¹ *ᵥ a) := by
  unfold tylerQuadForm
  rfl

/-- Positivity `0 < aᵀ Σ⁻¹ a` for `a ≠ 0` and `Σ ∈ SPD(n)`. -/
theorem tylerQuadForm_pos {a : n → ℝ} (ha : a ≠ 0) (X : Matrix.PosDefMatrix n) :
    0 < tylerQuadForm a X := by
  rw [tylerQuadForm_def]
  simpa only [star_trivial] using X.prop.inv.dotProduct_mulVec_pos ha

/-- Per-sample Online Tyler's `M`-estimator objective `f_t(Σ) = log(a_tᵀ Σ⁻¹ a_t)`
(`numerical.tex:33`). -/
def tylerLoss (a : n → ℝ) (X : Matrix.PosDefMatrix n) : ℝ :=
  Real.log (tylerQuadForm a X)

/-- Unfolding lemma for `tylerLoss`. -/
theorem tylerLoss_def (a : n → ℝ) (X : Matrix.PosDefMatrix n) :
    tylerLoss a X = Real.log (tylerQuadForm a X) := by
  unfold tylerLoss
  rfl

/-- Euclidean gradient `∇ f_t(Σ) = -(Σ⁻¹ a_t a_tᵀ Σ⁻¹) / (a_tᵀ Σ⁻¹ a_t)` of Tyler's
`M`-estimator (`numerical.tex:38`). -/
def tylerEucGrad (a : n → ℝ) (X : Matrix.PosDefMatrix n) : Matrix n n ℝ :=
  -((1 / tylerQuadForm a X) •
    ((X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹))

/-- Unfolding lemma for `tylerEucGrad`. -/
theorem tylerEucGrad_def (a : n → ℝ) (X : Matrix.PosDefMatrix n) :
    tylerEucGrad a X =
      -((1 / tylerQuadForm a X) •
        ((X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹)) := by
  unfold tylerEucGrad
  rfl

/-- `tylerEucGrad a X` is symmetric. -/
theorem tylerEucGrad_isSymm (a : n → ℝ) (X : Matrix.PosDefMatrix n) :
    (tylerEucGrad a X).IsSymm := by
  rw [isSymm_iff_isHermitian, tylerEucGrad_def]
  have hvec : (Matrix.vecMulVec a a).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_trivial]
  have hXinv : ((X : Matrix n n ℝ)⁻¹).IsHermitian := X.prop.inv.1
  have hconj :
      ((X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹).IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul (X : Matrix n n ℝ)⁻¹ hvec
    rwa [hXinv.eq] at h
  exact (isHermitian_smul hconj (1 / tylerQuadForm a X)).neg

/-- Closed-form affine-invariant Riemannian gradient
`grad f_t(Σ) = -a_t a_tᵀ / (a_tᵀ Σ⁻¹ a_t)` of Tyler's `M`-estimator (`numerical.tex:38`). -/
def tylerRGrad (a : n → ℝ) (X : Matrix.PosDefMatrix n) : Matrix n n ℝ :=
  -((1 / tylerQuadForm a X) • Matrix.vecMulVec a a)

/-- Unfolding lemma for `tylerRGrad`. -/
theorem tylerRGrad_def (a : n → ℝ) (X : Matrix.PosDefMatrix n) :
    tylerRGrad a X = -((1 / tylerQuadForm a X) • Matrix.vecMulVec a a) := by
  unfold tylerRGrad
  rfl

/-- `tylerRGrad a X` is symmetric, so it lies in `T_X SPD(n)`. -/
theorem tylerRGrad_isSymm (a : n → ℝ) (X : Matrix.PosDefMatrix n) :
    (tylerRGrad a X).IsSymm := by
  rw [isSymm_iff_isHermitian, tylerRGrad_def]
  have hvec : (Matrix.vecMulVec a a).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_trivial]
  exact (isHermitian_smul hvec (1 / tylerQuadForm a X)).neg

/-- Relation `grad f_t(Σ) = Σ (∇ f_t(Σ)) Σ` between Riemannian and Euclidean gradients
(`numerical.tex:38`). -/
theorem tylerRGrad_eq_mul_tylerEucGrad (a : n → ℝ) (X : Matrix.PosDefMatrix n) :
    tylerRGrad a X = (X : Matrix n n ℝ) * tylerEucGrad a X * (X : Matrix n n ℝ) := by
  rw [tylerRGrad_def, tylerEucGrad_def, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  have hunit : IsUnit (X : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp X.prop.isUnit
  have hX :
      (X : Matrix n n ℝ) *
          ((X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹) *
          (X : Matrix n n ℝ) =
        Matrix.vecMulVec a a := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X : Matrix n n ℝ) (X : Matrix n n ℝ)⁻¹,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul, Matrix.nonsing_inv_mul _ hunit,
      Matrix.mul_one]
  rw [hX]

/-- For every direction `H`, `⟨tylerRGrad a X, H⟩_X = Tr(tylerEucGrad a X * H)`. -/
theorem traceMetric_tylerRGrad_eq_trace_tylerEucGrad (a : n → ℝ) (X : Matrix.PosDefMatrix n)
    (H : Matrix n n ℝ) :
    PosDefMatrix.traceMetric X (tylerRGrad a X) H = (tylerEucGrad a X * H).trace := by
  have hunit : IsUnit (X : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp X.prop.isUnit
  rw [PosDefMatrix.traceMetric_def, tylerRGrad_eq_mul_tylerEucGrad]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X : Matrix n n ℝ)⁻¹ (X : Matrix n n ℝ),
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul,
    ← Matrix.mul_assoc (tylerEucGrad a X) (X : Matrix n n ℝ),
    ← Matrix.mul_assoc (tylerEucGrad a X * (X : Matrix n n ℝ)) (X : Matrix n n ℝ)⁻¹,
    Matrix.mul_assoc (tylerEucGrad a X), Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]

section Calculus

open scoped Matrix.Norms.L2Operator

omit [DecidableEq n] in
private lemma trace_vecMulVec_mul (a : n → ℝ) (B : Matrix n n ℝ) :
    (Matrix.vecMulVec a a * B).trace = dotProduct a (B *ᵥ a) := by
  calc
    (Matrix.vecMulVec a a * B).trace
        = ∑ i : n, ∑ j : n, a i * a j * B j i := by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply]
    _ = ∑ j : n, ∑ i : n, a j * (B j i * a i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = dotProduct a (B *ᵥ a) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- **Euclidean Fréchet derivative of Tyler's `M`-estimator loss** (`numerical.tex:38`):
on `Matrix n n ℝ` (in particular on the open positive-definite neighborhood in the symmetric
subspace), `M ↦ log(aᵀ M⁻¹ a)` is Fréchet differentiable at `X : Matrix.PosDefMatrix n` with
derivative `H ↦ Tr(tylerEucGrad a X * H)`. -/
theorem hasFDerivAt_tylerLoss {a : n → ℝ} (ha : a ≠ 0) (X : Matrix.PosDefMatrix n) :
    HasFDerivAt (fun M : Matrix n n ℝ ↦ Real.log (dotProduct a (M⁻¹ *ᵥ a)))
      (traceMulCLM (tylerEucGrad a X)) (X : Matrix n n ℝ) := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨u, hu⟩ := X.prop.isUnit
  have hinv_ring :
      HasFDerivAt (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (u⁻¹ : (Matrix n n ℝ)ˣ)
          (u⁻¹ : (Matrix n n ℝ)ˣ)) u :=
    hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have huinv : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = (X : Matrix n n ℝ)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hinv :
      HasFDerivAt (fun M : Matrix n n ℝ ↦ M⁻¹)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (X : Matrix n n ℝ)⁻¹
          (X : Matrix n n ℝ)⁻¹) (X : Matrix n n ℝ) := by
    have hfun : (fun M : Matrix n n ℝ ↦ M⁻¹) = Ring.inverse :=
      funext Matrix.nonsing_inv_eq_ringInverse
    rw [hfun]
    rw [hu, huinv] at hinv_ring
    exact hinv_ring
  let qCLM : Matrix n n ℝ →L[ℝ] ℝ := traceMulCLM (Matrix.vecMulVec a a)
  have hq_eq : (fun N : Matrix n n ℝ ↦ dotProduct a (N *ᵥ a)) = qCLM := by
    ext N
    simp only [qCLM, traceMulCLM_apply, trace_vecMulVec_mul]
  have hquad :
      HasFDerivAt (fun M : Matrix n n ℝ ↦ dotProduct a (M⁻¹ *ᵥ a))
        (qCLM.comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (X : Matrix n n ℝ)⁻¹
          (X : Matrix n n ℝ)⁻¹)) (X : Matrix n n ℝ) := by
    change HasFDerivAt
      (fun M : Matrix n n ℝ ↦ (fun N : Matrix n n ℝ ↦ dotProduct a (N *ᵥ a)) M⁻¹)
      _ (X : Matrix n n ℝ)
    rw [hq_eq]
    exact qCLM.hasFDerivAt.comp (X : Matrix n n ℝ) hinv
  have hlog :
      HasFDerivAt (fun M : Matrix n n ℝ ↦ Real.log (dotProduct a (M⁻¹ *ᵥ a)))
        ((tylerQuadForm a X)⁻¹ •
          (qCLM.comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (X : Matrix n n ℝ)⁻¹
            (X : Matrix n n ℝ)⁻¹))) (X : Matrix n n ℝ) := by
    change HasFDerivAt (Real.log ∘ fun M : Matrix n n ℝ ↦ dotProduct a (M⁻¹ *ᵥ a)) _
      (X : Matrix n n ℝ)
    exact (Real.hasDerivAt_log (tylerQuadForm_pos ha X).ne').comp_hasFDerivAt
      (X : Matrix n n ℝ) hquad
  refine hlog.congr_fderiv ?_
  ext H
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, qCLM, traceMulCLM_apply, smul_eq_mul, Matrix.mul_neg,
    Matrix.trace_neg]
  rw [tylerEucGrad_def, Matrix.neg_mul, Matrix.trace_neg, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  have hcyc :
      ((X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹ * H).trace =
        (Matrix.vecMulVec a a * ((X : Matrix n n ℝ)⁻¹ * H * (X : Matrix n n ℝ)⁻¹)).trace := by
    calc
      ((X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹ * H).trace
          = ((X : Matrix n n ℝ)⁻¹ *
              (Matrix.vecMulVec a a * ((X : Matrix n n ℝ)⁻¹ * H))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.vecMulVec a a * ((X : Matrix n n ℝ)⁻¹ * H) * (X : Matrix n n ℝ)⁻¹).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.vecMulVec a a * ((X : Matrix n n ℝ)⁻¹ * H * (X : Matrix n n ℝ)⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hcyc, one_div]
  ring

/-- **Riemannian directional derivative of Tyler's `M`-estimator loss along `spdExp`**
(`numerical.tex:38`): for `a ≠ 0`, `X : Matrix.PosDefMatrix n`, and symmetric `V`,
`(d/dt)|_{t=0} tylerLoss a (spdExp X (t • V) _) = ⟨tylerRGrad a X, V⟩_X`. -/
theorem hasDerivAt_tylerLoss_spdExp {a : n → ℝ} (ha : a ≠ 0) (X : Matrix.PosDefMatrix n)
    {V : Matrix n n ℝ} (hV : V.IsSymm) :
    HasDerivAt (fun t : ℝ ↦ tylerLoss a (spdExp X (t • V) (hV.smul t)))
      (PosDefMatrix.traceMetric X (tylerRGrad a X) V) 0 := by
  have h0 : (spdExp X ((0 : ℝ) • V) (hV.smul 0) : Matrix n n ℝ) = (X : Matrix n n ℝ) := by
    rw [coe_spdExp, zero_smul, Matrix.mul_zero, Matrix.zero_mul, NormedSpace.exp_zero,
      Matrix.mul_one, PosDefMatrix.sqrt_mul_sqrt]
  have hfd :
      HasFDerivAt (fun M : Matrix n n ℝ ↦ Real.log (dotProduct a (M⁻¹ *ᵥ a)))
        (traceMulCLM (tylerEucGrad a X)) (spdExp X ((0 : ℝ) • V) (hV.smul 0) : Matrix n n ℝ) := by
    rw [h0]
    exact hasFDerivAt_tylerLoss ha X
  have hcomp := hfd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_spdExp X V hV)
  have hfun :
      (fun t : ℝ ↦ tylerLoss a (spdExp X (t • V) (hV.smul t))) =
        (fun t : ℝ ↦
          Real.log (dotProduct a ((spdExp X (t • V) (hV.smul t) : Matrix n n ℝ)⁻¹ *ᵥ a))) := by
    ext t
    rw [tylerLoss_def, tylerQuadForm_def]
  rw [hfun, traceMetric_tylerRGrad_eq_trace_tylerEucGrad]
  simpa only [Function.comp_def, traceMulCLM_apply] using hcomp

/-- Uniqueness of the Riemannian gradient `tylerRGrad a X` among symmetric tangent matrices
`G.IsSymm` representing the directional derivative of `tylerLoss a` along `spdExp`. -/
theorem tylerRGrad_unique {a : n → ℝ} (ha : a ≠ 0) (X : Matrix.PosDefMatrix n)
    {G : Matrix n n ℝ} (hG : G.IsSymm)
    (hderiv : ∀ (V : Matrix n n ℝ) (hV : V.IsSymm),
      HasDerivAt (fun t : ℝ ↦ tylerLoss a (spdExp X (t • V) (hV.smul t)))
        (PosDefMatrix.traceMetric X G V) 0) :
    G = tylerRGrad a X := by
  have heq : ∀ (V : Matrix n n ℝ), V.IsSymm →
      PosDefMatrix.traceMetric X (G - tylerRGrad a X) V = 0 := by
    intro V hV
    have h1 := (hderiv V hV).unique (hasDerivAt_tylerLoss_spdExp ha X hV)
    rw [PosDefMatrix.traceMetric_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.trace_sub, ← PosDefMatrix.traceMetric_def, ← PosDefMatrix.traceMetric_def, h1,
      sub_self]
  have hsymm : (G - tylerRGrad a X).IsSymm := hG.sub (tylerRGrad_isSymm a X)
  exact sub_eq_zero.mp (eq_zero_of_traceMetric_eq_zero X hsymm (heq _ hsymm))

/-- Unit Riemannian norm squared `⟨grad f_t(X), grad f_t(X)⟩_X = 1` of Tyler's gradient
for every `a ≠ 0` (`numerical.tex:36, 38`). -/
theorem traceMetric_tylerRGrad_self {a : n → ℝ} (ha : a ≠ 0) (X : Matrix.PosDefMatrix n) :
    PosDefMatrix.traceMetric X (tylerRGrad a X) (tylerRGrad a X) = 1 := by
  have hs_ne : tylerQuadForm a X ≠ 0 := (tylerQuadForm_pos ha X).ne'
  rw [PosDefMatrix.traceMetric_def, tylerRGrad_def]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_neg,
    Matrix.trace_smul, smul_eq_mul]
  have hcyc :
      ((X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹ *
          Matrix.vecMulVec a a).trace =
        (Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a *
          (X : Matrix n n ℝ)⁻¹).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hrank1 :
      Matrix.vecMulVec a a * (X : Matrix n n ℝ)⁻¹ * Matrix.vecMulVec a a =
        tylerQuadForm a X • Matrix.vecMulVec a a := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      tylerQuadForm_def, dotProduct, Matrix.mulVec]
    calc
      ∑ k : n, (∑ l : n, a i * a l * (X : Matrix n n ℝ)⁻¹ l k) * (a k * a j)
          = ∑ k : n, ∑ l : n, (a l * ((X : Matrix n n ℝ)⁻¹ l k * a k)) * (a i * a j) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
      _ = ∑ l : n, ∑ k : n, a l * ((X : Matrix n n ℝ)⁻¹ l k * a k) * (a i * a j) :=
            Finset.sum_comm
      _ = (∑ l : n, ∑ k : n, a l * ((X : Matrix n n ℝ)⁻¹ l k * a k)) * (a i * a j) := by
            simp_rw [← Finset.sum_mul]
      _ = (∑ l : n, a l * ∑ k : n, (X : Matrix n n ℝ)⁻¹ l k * a k) * (a i * a j) := by
            refine congrArg (· * (a i * a j)) (Finset.sum_congr rfl fun l _ ↦ ?_)
            rw [← Finset.mul_sum]
  rw [hcyc, hrank1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_vecMulVec_mul, ← tylerQuadForm_def]
  field_simp [hs_ne]

/-- **1-Lipschitz bound for Online Tyler's `M`-estimator** (`numerical.tex:34-36`), proved via
the Mean Value Inequality along `PosDefMatrix.geodesic X Y`. -/
theorem abs_tylerLoss_sub_le {a : n → ℝ} (ha : a ≠ 0) (X Y : Matrix.PosDefMatrix n) :
    |tylerLoss a X - tylerLoss a Y| ≤ dist X Y := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let L₀ : Matrix n n ℝ :=
    cfc Real.log ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ))
  let γ : ℝ → Matrix.PosDefMatrix n := PosDefMatrix.geodesic X Y
  let γ' : ℝ → Matrix n n ℝ := fun t ↦
    (X.sqrt : Matrix n n ℝ) * (NormedSpace.exp (t • L₀) * L₀) * (X.sqrt : Matrix n n ℝ)
  let g : ℝ → ℝ := fun t ↦ tylerLoss a (γ t)
  let g' : ℝ → ℝ := fun t ↦ PosDefMatrix.traceMetric (γ t) (tylerRGrad a (γ t)) (γ' t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (γ s : Matrix n n ℝ)) (γ' t) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L₀))
        (NormedSpace.exp (t • L₀) * L₀) t := hasDerivAt_exp_smul_const L₀ t
    have h := (hexp.const_mul (X.sqrt : Matrix n n ℝ)).mul_const (X.sqrt : Matrix n n ℝ)
    simpa only [γ, γ', PosDefMatrix.coe_geodesic, ← PosDefMatrix.coe_sqrt,
      ← PosDefMatrix.coe_invSqrt, L₀] using h
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hcomp := (hasFDerivAt_tylerLoss ha (γ t)).comp_hasDerivAt t (hγ_deriv t)
    have hfun : g = fun s : ℝ ↦ Real.log (dotProduct a ((γ s : Matrix n n ℝ)⁻¹ *ᵥ a)) := by
      ext s
      dsimp only [g]
      rw [tylerLoss_def, tylerQuadForm_def]
    rw [hfun, show g' t = traceMulCLM (tylerEucGrad a (γ t)) (γ' t) by
      rw [traceMulCLM_apply]
      exact traceMetric_tylerRGrad_eq_trace_tylerEucGrad a (γ t) (γ' t)]
    exact hcomp
  have hγ0 : γ 0 = X := PosDefMatrix.geodesic_zero X Y
  have hγ1 : γ 1 = Y := PosDefMatrix.geodesic_one X Y
  have hbound : ∀ t : ℝ, |g' t| ≤ dist X Y := by
    intro t
    have hL₀_herm : L₀.IsHermitian := cfc_predicate Real.log _
    have hcomm : Commute (NormedSpace.exp (t • L₀)) L₀ :=
      (((isHermitian_smul hL₀_herm t).commute_exp_iff).mpr
        ((Commute.refl L₀).smul_left t).symm).symm
    have hγ'_symm : (γ' t).IsSymm := by
      rw [isSymm_iff_isHermitian]
      have hmid : (NormedSpace.exp (t • L₀) * L₀).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hL₀_herm.eq,
          (isHermitian_smul hL₀_herm t).posDef_exp.1.eq, ← hcomm.eq]
      have h := Matrix.isHermitian_conjTranspose_mul_mul (X.sqrt : Matrix n n ℝ) hmid
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_coe_posDef X.sqrt] at h
    have hcs := abs_traceMetric_le (γ t) (tylerRGrad_isSymm a (γ t)) hγ'_symm
    have h1 : PosDefMatrix.traceMetric (γ t) (tylerRGrad a (γ t)) (tylerRGrad a (γ t)) = 1 :=
      traceMetric_tylerRGrad_self ha (γ t)
    have h2 : PosDefMatrix.traceMetric (γ t) (γ' t) (γ' t) = dist X Y ^ 2 := by
      have hspd := PosDefMatrix.geodesic_speed X Y t
      rwa [(hγ_deriv t).deriv] at hspd
    rw [h1, Real.sqrt_one, one_mul, h2, Real.sqrt_sq dist_nonneg] at hcs
    exact hcs
  have hmvi : ‖g 1 - g 0‖ ≤ dist X Y * ‖(1 : ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g') (s := Set.Icc (0 : ℝ) 1)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hbound t)
      (convex_Icc (0 : ℝ) 1)
      (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one, abs_sub_comm] at hmvi
  dsimp only [g] at hmvi
  rw [hγ0, hγ1] at hmvi
  exact hmvi

end Calculus

/-- `tylerLoss a` is `1`-Lipschitz on `Matrix.PosDefMatrix n` for every `a ≠ 0`
(`numerical.tex:34-36`). -/
theorem lipschitzWith_one_tylerLoss {a : n → ℝ} (ha : a ≠ 0) :
    LipschitzWith 1 (tylerLoss a) :=
  LipschitzWith.of_dist_le_mul fun X Y ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_tylerLoss_sub_le ha X Y

/-- **Closed-form ROGD update for Online Tyler's `M`-Estimator** (`numerical.tex:42-47`):
`Exp_Σ(-η grad f_t(Σ)) = Σ^{1/2} exp((η / s) Σ^{-1/2} (a aᵀ) Σ^{-1/2}) Σ^{1/2}`. -/
theorem tyler_rogd_update (a : n → ℝ) (X : Matrix.PosDefMatrix n) (η : ℝ) :
    (spdExp X (-η • tylerRGrad a X) ((tylerRGrad_isSymm a X).smul (-η)) : Matrix n n ℝ) =
      (X.sqrt : Matrix n n ℝ) *
        NormedSpace.exp
          ((η / tylerQuadForm a X) •
            ((X.invSqrt : Matrix n n ℝ) * Matrix.vecMulVec a a * (X.invSqrt : Matrix n n ℝ))) *
        (X.sqrt : Matrix n n ℝ) := by
  rw [coe_spdExp, tylerRGrad_def]
  have hsmul :
      -η • -((1 / tylerQuadForm a X) • Matrix.vecMulVec a a) =
        (η / tylerQuadForm a X) • Matrix.vecMulVec a a := by
    rw [smul_neg, neg_smul, neg_neg, smul_smul]
    congr 1
    ring
  rw [hsmul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq n] in
private lemma vecMulVec_mulVec (u v w : n → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (dotProduct v w) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq n] in
private lemma vecMulVec_mul_vecMulVec (u v w z : n → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (dotProduct v w) • Matrix.vecMulVec u z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq n] in
private lemma mul_vecMulVec (A : Matrix n n ℝ) (a b : n → ℝ) :
    A * Matrix.vecMulVec a b = Matrix.vecMulVec (A *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq n] in
private lemma vecMulVec_mul (a b : n → ℝ) (B : Matrix n n ℝ) :
    Matrix.vecMulVec a b * B = Matrix.vecMulVec a (Bᵀ *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq n] in
private lemma trace_vecMulVec (u v : n → ℝ) :
    (Matrix.vecMulVec u v).trace = dotProduct u v := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]

omit [DecidableEq n] in
private lemma dotProduct_symm_mulVec {A : Matrix n n ℝ} (hA : Aᵀ = A) (u v : n → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct (A *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
  rw [hij]; ring

section BusemannHelpers

open scoped Matrix.Norms.L2Operator

private lemma exp_smul_idempotent {P : Matrix n n ℝ} (hP : P * P = P) (s : ℝ) :
    NormedSpace.exp (s • P) = 1 + (Real.exp s - 1) • P := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let f : ℝ → Matrix n n ℝ := fun t ↦ 1 + (Real.exp t - 1) • P
  let g : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp ((-t) • P) * f t
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hexp_neg : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • P))
        (NormedSpace.exp ((-t) • P) * (-P)) t := by
      simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const (-P) t
    have hf : HasDerivAt f (Real.exp t • P) t := by
      simpa only [f, one_smul] using
        (((Real.hasDerivAt_exp t).sub_const 1).smul_const P).const_add (1 : Matrix n n ℝ)
    have hmid : (-P) * f t + Real.exp t • P = 0 := by
      rw [show f t = 1 + (Real.exp t - 1) • P from rfl, Matrix.mul_add, Matrix.neg_mul,
        Matrix.neg_mul, Matrix.mul_one, Matrix.mul_smul, hP]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    have halg : NormedSpace.exp ((-t) • P) * (-P) * f t +
        NormedSpace.exp ((-t) • P) * (Real.exp t • P) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add, hmid, Matrix.mul_zero]
    convert hexp_neg.mul hf using 1
    exact halg.symm
  have hconst : g s = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) s 0
  rw [show g 0 = 1 by simp [g, f, NormedSpace.exp_zero]] at hconst
  have hcomm : Commute (s • P) ((-s) • P) := ((Commute.refl P).smul_left s).smul_right (-s)
  calc
    NormedSpace.exp (s • P) = NormedSpace.exp (s • P) * g s := by rw [hconst, Matrix.mul_one]
    _ = NormedSpace.exp (s • P + (-s) • P) * f s := by
          dsimp only [g]; rw [← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ hcomm]
    _ = f s := by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

private lemma spectrum_abs_sub_one_le_norm {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ B) : |μ - 1| ≤ ‖B - 1‖ := by
  rw [hB.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨j, rfl⟩ := hμ
  set v : EuclideanSpace ℝ n := hB.eigenvectorBasis j
  have hmulvec : (B - 1) *ᵥ v.ofLp = (hB.eigenvalues j - 1) • v.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hB.mulVec_eigenvectorBasis, sub_smul, one_smul]
  have hlin : (EuclideanSpace.equiv n ℝ).symm ((B - 1) *ᵥ v.ofLp) =
      (hB.eigenvalues j - 1) • v := by ext i; simp [hmulvec]
  have hbound := Matrix.l2_opNorm_mulVec (B - 1) v
  rw [hlin, norm_smul, Real.norm_eq_abs, hB.eigenvectorBasis.orthonormal.norm_eq_one j] at hbound
  simpa only [mul_one] using hbound

private lemma tendsto_dist_congr_exp_rankOne_zero (w q : n → ℝ) :
    Tendsto
      (fun t : ℝ ↦
        PosDefMatrix.frobNorm
          (cfc Real.log
            (1 + Real.exp (-t / 2) • (Matrix.vecMulVec w q + Matrix.vecMulVec q w) +
              (Real.exp (-t) * dotProduct q q) • Matrix.vecMulVec w w)))
      atTop (𝓝 0) := by
  let P : Matrix n n ℝ := Matrix.vecMulVec w w
  let K : Matrix n n ℝ := Matrix.vecMulVec w q + Matrix.vecMulVec q w
  let R : ℝ → Matrix n n ℝ := fun t ↦
    1 + Real.exp (-t / 2) • K + (Real.exp (-t) * dotProduct q q) • P
  have hR_lim : Tendsto R atTop (𝓝 (1 : Matrix n n ℝ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by
        simpa only [Function.comp_def, id_eq, neg_div] using
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * dotProduct q q) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (dotProduct q q)
    simpa [R] using ((tendsto_const_nhds.add (h1.smul_const K)).add (h2.smul_const P))
  have hK_herm : K.IsHermitian := by
    rw [← isSymm_iff_isHermitian, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]
  have hP_herm : P.IsHermitian := by
    rw [← isSymm_iff_isHermitian, Matrix.IsSymm, Matrix.transpose_vecMulVec]
  have hR_herm (t : ℝ) : (R t).IsHermitian :=
    (Matrix.isHermitian_one.add (isHermitian_smul hK_herm _)).add (isHermitian_smul hP_herm _)
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖R t - 1‖) atTop (𝓝 0) := by
    simpa [sub_self, norm_zero] using
      (hR_lim.sub (tendsto_const_nhds (x := (1 : Matrix n n ℝ)))).norm
  have hnorm_ev : ∀ᶠ t : ℝ in atTop, ‖R t - 1‖ < 1 / 2 :=
    hnorm_lim (Iio_mem_nhds (by norm_num))
  have hspec_ev : ∀ᶠ t : ℝ in atTop, spectrum ℝ (R t) ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
    filter_upwards [hnorm_ev] with t ht μ hμ
    have hle := (spectrum_abs_sub_one_le_norm (hR_herm t) hμ).trans_lt ht
    rw [abs_lt] at hle; exact ⟨by linarith, by linarith⟩
  have h1_herm : (1 : Matrix n n ℝ).IsHermitian := Matrix.isHermitian_one
  have hcfc_lim :
      Tendsto (fun t : ℝ ↦ cfc Real.log (R t)) atTop (𝓝 (cfc Real.log (1 : Matrix n n ℝ))) := by
    refine Filter.Tendsto.cfc isCompact_Icc Real.log hR_lim hspec_ev
      (Eventually.of_forall fun t ↦ (hR_herm t).isSelfAdjoint) ?_ h1_herm.isSelfAdjoint
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1]))
    intro μ hμ
    have h := spectrum_abs_sub_one_le_norm h1_herm hμ
    rw [sub_self, norm_zero, abs_nonpos_iff, sub_eq_zero] at h; rw [h]; norm_num
  have hcfc_one : cfc Real.log (1 : Matrix n n ℝ) = 0 := by
    rw [← NormedSpace.exp_zero (𝔸 := Matrix n n ℝ),
      Matrix.IsHermitian.cfc_log_exp Matrix.isHermitian_zero]
  have hfrob_cont : Continuous (PosDefMatrix.frobNorm : Matrix n n ℝ → ℝ) := by
    have hsq : Continuous (PosDefMatrix.frobNormSq : Matrix n n ℝ → ℝ) := by
      change Continuous (fun A : Matrix n n ℝ ↦ PosDefMatrix.frobNormSq A)
      simp_rw [PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
      exact (continuous_id.matrix_transpose.mul continuous_id).matrix_trace
    exact Continuous.sqrt hsq
  have hres := hfrob_cont.continuousAt.tendsto.comp hcfc_lim
  rwa [hcfc_one, PosDefMatrix.frobNorm_zero] at hres

end BusemannHelpers

omit [DecidableEq n] in
private lemma trace_sub_smul_sq (A B : Matrix n n ℝ) (t : ℝ) :
    ((A - t • B) * (A - t • B)).trace =
      (A * A).trace - t * (A * B).trace - t * (B * A).trace + t ^ 2 * (B * B).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

private lemma tendsto_dist_commuting_ray (D : Matrix.PosDefMatrix n) {w : n → ℝ}
    (hw_dot : dotProduct w w = 1) {sZ : ℝ} (hDw : (D : Matrix n n ℝ) *ᵥ w = sZ⁻¹ • w)
    (hP_herm : (Matrix.vecMulVec w w).IsHermitian) :
    Tendsto
      (fun t : ℝ ↦
        dist D ⟨NormedSpace.exp (t • Matrix.vecMulVec w w),
          (isHermitian_smul hP_herm t).posDef_exp⟩ - t)
      atTop (𝓝 (Real.log sZ)) := by
  let P : Matrix n n ℝ := Matrix.vecMulVec w w
  have hPP : P * P = P := by rw [vecMulVec_mul_vecMulVec, hw_dot, one_smul]
  let E : ℝ → Matrix.PosDefMatrix n := fun t ↦
    ⟨NormedSpace.exp (t • P), (isHermitian_smul hP_herm t).posDef_exp⟩
  have hcomm_DP : Commute (D : Matrix n n ℝ) P := by
    have h1 : (D : Matrix n n ℝ) * P = sZ⁻¹ • P := by
      dsimp only [P]; rw [mul_vecMulVec, hDw]
      ext i j; simp [Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
    have h2 : P * (D : Matrix n n ℝ) = sZ⁻¹ • P := by
      have hP_symm : Pᵀ = P := Matrix.transpose_vecMulVec w w
      calc
        P * (D : Matrix n n ℝ) = Pᵀ * (D : Matrix n n ℝ)ᵀ := by
          rw [hP_symm, transpose_coe_posDef D]
        _ = ((D : Matrix n n ℝ) * P)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = sZ⁻¹ • P := by rw [h1, Matrix.transpose_smul, hP_symm]
    exact h1.trans h2.symm
  let LD : Matrix n n ℝ := cfc Real.log (D : Matrix n n ℝ)
  have hLD_herm : LD.IsHermitian := cfc_predicate Real.log _
  have hcomm_LDP : Commute LD P := D.prop.1.cfc_mul_eq_mul_cfc D.prop.1 hcomm_DP.eq Real.log
  have hLDw : LD *ᵥ w = (-Real.log sZ) • w := by
    let w_euc : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm w
    have hw_euc : (D : Matrix n n ℝ).toEuclideanLin w_euc = sZ⁻¹ • w_euc := by
      ext i; simpa [w_euc, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congr_fun hDw i
    have hcfc_euc := D.prop.1.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hw_euc
    ext i
    have hi := congr_arg (fun z : EuclideanSpace ℝ n ↦ z i) hcfc_euc
    simp only [w_euc, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
      WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul] at hi
    change (LD *ᵥ w) i = Real.log sZ⁻¹ * w i at hi
    rw [hi, Real.log_inv, Pi.smul_apply, smul_eq_mul, neg_mul]
  have hdist_sq (t : ℝ) : dist D (E t) ^ 2 = t ^ 2 + 2 * Real.log sZ * t + (LD * LD).trace := by
    have hprod :
        ((E t).invSqrt : Matrix n n ℝ) * (D : Matrix n n ℝ) * ((E t).invSqrt : Matrix n n ℝ) =
          NormedSpace.exp (LD - t • P) := by
      rw [coe_invSqrt_exp hP_herm t, ← D.prop.exp_cfc_log]
      change NormedSpace.exp ((-(t / 2)) • P) * NormedSpace.exp LD *
          NormedSpace.exp ((-(t / 2)) • P) = _
      have hc1 : Commute ((-(t / 2)) • P) LD := hcomm_LDP.symm.smul_left _
      have hc2 : Commute ((-(t / 2)) • P + LD) ((-(t / 2)) • P) :=
        (((Commute.refl P).smul_left (-(t / 2))).smul_right (-(t / 2))).add_left
          (hcomm_LDP.smul_right _)
      rw [← Matrix.exp_add_of_commute _ _ hc1, ← Matrix.exp_add_of_commute _ _ hc2]
      congr 1; rw [add_right_comm, ← add_smul, show -(t / 2) + -(t / 2) = -t by ring, neg_smul,
        sub_eq_add_neg, add_comm]
    rw [dist_comm, PosDefMatrix.dist_def, PosDefMatrix.frobNorm_sq,
      PosDefMatrix.frobNormSq_eq_trace_transpose_mul, ← PosDefMatrix.coe_invSqrt, hprod,
      (hLD_herm.sub (isHermitian_smul hP_herm t)).cfc_log_exp]
    have hsymm : (LD - t • P)ᵀ = LD - t • P := by
      have h := (hLD_herm.sub (isHermitian_smul hP_herm t)).eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hLDP_tr : (LD * P).trace = -Real.log sZ := by
      dsimp only [P]
      rw [mul_vecMulVec, hLDw, trace_vecMulVec, smul_dotProduct, smul_eq_mul, hw_dot, mul_one]
    have hPLD_tr : (P * LD).trace = -Real.log sZ := by rw [Matrix.trace_mul_comm, hLDP_tr]
    have hPP_tr : (P * P).trace = 1 := by rw [hPP, trace_vecMulVec, hw_dot]
    rw [hsymm, trace_sub_smul_sq, hLDP_tr, hPLD_tr, hPP_tr]; ring
  let C : ℝ := (LD * LD).trace
  have hsqrt_lim :
      Tendsto (fun t : ℝ ↦ Real.sqrt (1 + 2 * Real.log sZ / t + C / t ^ 2)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun t : ℝ ↦ 1 + 2 * Real.log sZ / t + C / t ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_id)).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsum
  have hnum_lim : Tendsto (fun t : ℝ ↦ 2 * Real.log sZ + C / t) atTop (𝓝 (2 * Real.log sZ)) := by
    simpa using (tendsto_const_nhds (x := 2 * Real.log sZ)).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  have hratio_lim : Tendsto (fun t : ℝ ↦ (2 * Real.log sZ + C / t) /
      (Real.sqrt (1 + 2 * Real.log sZ / t + C / t ^ 2) + 1)) atTop (𝓝 (Real.log sZ)) := by
    convert hnum_lim.div (hsqrt_lim.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num) using 1
    ring
  refine hratio_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hden_pos : 0 < dist D (E t) + t := add_pos_of_nonneg_of_pos dist_nonneg ht
  have hsq : (dist D (E t) / t) ^ 2 = 1 + 2 * Real.log sZ / t + C / t ^ 2 := by
    rw [div_pow, hdist_sq t]; field_simp [ht.ne']; dsimp only [C]
  rw [← hsq, Real.sqrt_sq (div_nonneg dist_nonneg ht.le)]
  have hdiff_sq : (dist D (E t) - t) * (dist D (E t) + t) = 2 * Real.log sZ * t + C := by
    rw [show (dist D (E t) - t) * (dist D (E t) + t) = dist D (E t) ^ 2 - t ^ 2 by ring,
      hdist_sq t]
    dsimp only [C]; ring
  rw [← eq_div_iff hden_pos.ne'] at hdiff_sq
  rw [hdiff_sq]; field_simp [ht.ne']

private lemma one_add_smul_mul_one_add_smul {P : Matrix n n ℝ} (hP : P * P = P) (a b : ℝ) :
    (1 + a • P) * (1 + b • P) = 1 + (a + b + a * b) • P := by
  ext i j
  have hPij : (P * P) i j = P i j := congr_fun (congr_fun hP i) j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hPij]
  ring

private lemma congr_rankOne_exp_id (w q : n → ℝ) (hw : dotProduct w w = 1)
    (hwq : dotProduct w q = 0) (t : ℝ) :
    let P : Matrix n n ℝ := Matrix.vecMulVec w w
    let L : Matrix n n ℝ := 1 + Matrix.vecMulVec q w
    let α : ℝ := Real.exp (-t / 2) - 1
    (1 + α • P) * (Lᵀ * (1 + (Real.exp t - 1) • P) * L) * (1 + α • P) =
      1 + Real.exp (-t / 2) • (Matrix.vecMulVec w q + Matrix.vecMulVec q w) +
        (Real.exp (-t) * dotProduct q q) • P := by
  intro P L α
  let Wq : Matrix n n ℝ := Matrix.vecMulVec w q
  let Qw : Matrix n n ℝ := Matrix.vecMulVec q w
  have hqw : dotProduct q w = 0 := by rw [dotProduct_comm, hwq]
  have hPP : P * P = P := by rw [vecMulVec_mul_vecMulVec, hw, one_smul]
  have hWqP : Wq * P = 0 := by simp [Wq, P, vecMulVec_mul_vecMulVec, hqw]
  have hPWq : P * Wq = Wq := by simp [Wq, P, vecMulVec_mul_vecMulVec, hw]
  have hPQw : P * Qw = 0 := by simp [Qw, P, vecMulVec_mul_vecMulVec, hwq]
  have hQwP : Qw * P = Qw := by simp [Qw, P, vecMulVec_mul_vecMulVec, hw]
  have hWqQw : Wq * Qw = dotProduct q q • P := by simp [Wq, Qw, P, vecMulVec_mul_vecMulVec]
  have hLt : Lᵀ = 1 + Wq := by
    simp [L, Wq, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec]
  set γ : ℝ := Real.exp t - 1 + dotProduct q q
  have hmid : Lᵀ * (1 + (Real.exp t - 1) • P) * L = (1 + γ • P) + (Wq + Qw) := by
    rw [hLt]
    have h1 : (1 + Wq) * (1 + (Real.exp t - 1) • P) = 1 + (Real.exp t - 1) • P + Wq := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
        hWqP, add_zero]
      abel
    rw [h1]
    simp only [L, Qw, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, hPQw, hWqQw, smul_zero, add_zero]
    rw [add_smul]; abel
  have hK_left : (1 + α • P) * (Wq + Qw) = (1 + α) • Wq + Qw := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, hPWq, hPQw,
      smul_zero, add_zero, add_smul, one_smul]
  have hK_right : ((1 + α) • Wq + Qw) * (1 + α • P) = (1 + α) • (Wq + Qw) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hWqP, hQwP, smul_zero, add_zero, smul_add, add_smul, one_smul]
    abel
  have hα : 1 + α = Real.exp (-t / 2) := by dsimp [α]; ring
  have hsq : (1 + α) * (1 + α) = Real.exp (-t) := by
    rw [hα, ← Real.exp_add]; congr 1; ring
  have hexp_inv : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc : (α + γ + α * γ) + α + (α + γ + α * γ) * α = Real.exp (-t) * dotProduct q q := by
    have h1 : (α + γ + α * γ) + α + (α + γ + α * γ) * α =
        ((1 + α) * (1 + α) - 1) + ((1 + α) * (1 + α)) * γ := by ring
    rw [h1, hsq]; dsimp [γ]; linarith [hexp_inv]
  have hleft : (1 + α • P) * ((1 + γ • P) + (Wq + Qw)) =
      (1 + (α + γ + α * γ) • P) + ((1 + α) • Wq + Qw) := by
    rw [Matrix.mul_add, one_add_smul_mul_one_add_smul hPP α γ, hK_left]
  rw [hmid, hleft, Matrix.add_mul, one_add_smul_mul_one_add_smul hPP (α + γ + α * γ) α,
    hK_right, hα, hc]
  abel

/-- **Section IV-A Busemann ray identity for Tyler's `M`-estimator** (`numerical.tex:36`):
the Busemann function along the unit-speed geodesic ray `t ↦ Exp_X(-t grad f_t(X))` recovers
`tylerLoss a Y - tylerLoss a X` exactly. -/
theorem busemannRay_tylerRGrad_eq {a : n → ℝ} (ha : a ≠ 0)
    (X Y : Matrix.PosDefMatrix n) :
    Metric.busemannRay
        (fun t : ℝ ↦
          spdExp X (t • (-tylerRGrad a X)) ((tylerRGrad_isSymm a X).neg.smul t))
        Y =
      tylerLoss a Y - tylerLoss a X := by
  let U : Matrix n n ℝ := -tylerRGrad a X
  have hU : U.IsSymm := (tylerRGrad_isSymm a X).neg
  let γ : ℝ → Matrix.PosDefMatrix n := fun t ↦ spdExp X (t • U) (hU.smul t)
  have hU_norm : PosDefMatrix.traceMetric X U U = 1 := by
    simp only [U, PosDefMatrix.traceMetric_def, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    exact traceMetric_tylerRGrad_self ha X
  have hlim := Metric.tendsto_dist_sub_busemannRay (isIsometricRay_spdExp X hU hU_norm) Y
  set sX : ℝ := tylerQuadForm a X
  have hsX_pos : 0 < sX := tylerQuadForm_pos ha X
  have hsqrt_pos : 0 < Real.sqrt sX := Real.sqrt_pos.mpr hsX_pos
  have hsqrt_sq : Real.sqrt sX * Real.sqrt sX = sX := Real.mul_self_sqrt hsX_pos.le
  have hsqrt_inv_sq : (Real.sqrt sX)⁻¹ * (Real.sqrt sX)⁻¹ = sX⁻¹ := by
    rw [← mul_inv, hsqrt_sq]
  let v : n → ℝ := (X.invSqrt : Matrix n n ℝ) *ᵥ a
  let w : n → ℝ := (Real.sqrt sX)⁻¹ • v
  have hv_dot : dotProduct v v = sX := by
    dsimp only [v]
    rw [dotProduct_symm_mulVec (transpose_coe_posDef X.invSqrt), Matrix.mulVec_mulVec,
      coe_invSqrt_mul_coe_invSqrt X, dotProduct_comm, ← tylerQuadForm_def]
  have hw_dot : dotProduct w w = 1 := by
    simp only [w, dotProduct_smul, smul_dotProduct, smul_eq_mul, hv_dot]
    rw [← mul_assoc, hsqrt_inv_sq, inv_mul_cancel₀ hsX_pos.ne']
  let P : Matrix n n ℝ := Matrix.vecMulVec w w
  have hP_herm : P.IsHermitian := by
    rw [← isSymm_iff_isHermitian, Matrix.IsSymm, Matrix.transpose_vecMulVec]
  have hPP : P * P = P := by rw [vecMulVec_mul_vecMulVec, hw_dot, one_smul]
  have hXPX : (X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ) = P := by
    simp only [U, tylerRGrad_def, neg_neg, Matrix.mul_smul, Matrix.smul_mul]
    rw [mul_vecMulVec, vecMulVec_mul, transpose_coe_posDef X.invSqrt]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, P, Matrix.vecMulVec_apply, w, Pi.smul_apply, v,
      one_div]
    rw [← hsqrt_inv_sq]; ring
  have hcoe_γ (t : ℝ) :
      (γ t : Matrix n n ℝ) =
        (X.sqrt : Matrix n n ℝ) * NormedSpace.exp (t • P) * (X.sqrt : Matrix n n ℝ) := by
    rw [coe_spdExp, Matrix.mul_smul, Matrix.smul_mul, hXPX]
  have hinv_γ (t : ℝ) : (γ t : Matrix n n ℝ)⁻¹ =
      (X.invSqrt : Matrix n n ℝ) * NormedSpace.exp ((-t) • P) * (X.invSqrt : Matrix n n ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hcoe_γ]
    have hcomm : Commute (t • P) ((-t) • P) := ((Commute.refl P).smul_left t).smul_right (-t)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X.sqrt : Matrix n n ℝ) (X.invSqrt : Matrix n n ℝ),
      PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul,
      ← Matrix.mul_assoc (NormedSpace.exp (t • P)), ← Matrix.exp_add_of_commute _ _ hcomm,
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
      PosDefMatrix.sqrt_mul_invSqrt]
  have hloss_γ (t : ℝ) : tylerLoss a (γ t) = tylerLoss a X - t := by
    have hquad : tylerQuadForm a (γ t) = sX * Real.exp (-t) := by
      rw [tylerQuadForm_def, hinv_γ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_symm_mulVec (transpose_coe_posDef X.invSqrt)]
      change dotProduct v (NormedSpace.exp ((-t) • P) *ᵥ v) = _
      rw [exp_smul_idempotent hPP (-t), Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hv_dot, vecMulVec_mulVec]
      have hvw : dotProduct w v = Real.sqrt sX := by
        calc
          dotProduct w v = (Real.sqrt sX)⁻¹ * sX := by simp [w, smul_dotProduct, hv_dot]
          _ = (Real.sqrt sX)⁻¹ * (Real.sqrt sX * Real.sqrt sX) := by
            congr 1; exact hsqrt_sq.symm
          _ = Real.sqrt sX := inv_mul_cancel_left₀ hsqrt_pos.ne' (Real.sqrt sX)
      rw [hvw, dotProduct_smul, smul_eq_mul, dotProduct_comm v w, hvw, hsqrt_sq]
      ring
    rw [tylerLoss_def, hquad, Real.log_mul hsX_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      ← tylerLoss_def]
    ring
  have hlower : tylerLoss a Y - tylerLoss a X ≤ Metric.busemannRay γ Y := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    have hlip := (le_abs_self (tylerLoss a Y - tylerLoss a (γ t))).trans
      (abs_tylerLoss_sub_le ha Y (γ t))
    linarith [hloss_γ t]
  have hupper : Metric.busemannRay γ Y ≤ tylerLoss a Y - tylerLoss a X := by
    let Sinv : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ)
    have hSinv_unit : IsUnit Sinv := X.invSqrt.prop.isUnit
    let Z : Matrix.PosDefMatrix n := PosDefMatrix.congr Sinv hSinv_unit Y
    let E : ℝ → Matrix.PosDefMatrix n := fun t ↦
      ⟨NormedSpace.exp (t • P), (isHermitian_smul hP_herm t).posDef_exp⟩
    have hcongr_γ (t : ℝ) : PosDefMatrix.congr Sinv hSinv_unit (γ t) = E t := by
      ext : 1
      rw [PosDefMatrix.coe_congr, transpose_coe_posDef X.invSqrt, hcoe_γ]
      simp only [E, Sinv, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ) (X.sqrt : Matrix n n ℝ),
        PosDefMatrix.invSqrt_mul_sqrt, Matrix.one_mul, PosDefMatrix.sqrt_mul_invSqrt,
        Matrix.mul_one]
    have hZ_inv : (Z : Matrix n n ℝ)⁻¹ =
        (X.sqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ)⁻¹ * (X.sqrt : Matrix n n ℝ) := by
      change (Sinvᵀ * (Y : Matrix n n ℝ) * Sinv)⁻¹ = _
      rw [transpose_coe_posDef X.invSqrt]
      exact inv_invSqrt_conj X Y
    let sZ : ℝ := dotProduct w ((Z : Matrix n n ℝ)⁻¹ *ᵥ w)
    have hsZ_eq : sZ = tylerQuadForm a Y / sX := by
      have hXw : (X.sqrt : Matrix n n ℝ) *ᵥ w = (Real.sqrt sX)⁻¹ • a := by
        dsimp only [w, v]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, PosDefMatrix.sqrt_mul_invSqrt,
          Matrix.one_mulVec]
      dsimp only [sZ]
      rw [hZ_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_symm_mulVec (transpose_coe_posDef X.sqrt), hXw, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← tylerQuadForm_def,
        ← mul_assoc, hsqrt_inv_sq, div_eq_mul_inv, mul_comm]
    have hsZ_pos : 0 < sZ := hsZ_eq ▸ div_pos (tylerQuadForm_pos ha Y) hsX_pos
    have hlog_sZ : Real.log sZ = tylerLoss a Y - tylerLoss a X := by
      rw [hsZ_eq, Real.log_div (tylerQuadForm_pos ha Y).ne' hsX_pos.ne', tylerLoss_def,
        tylerLoss_def]
    let p : n → ℝ := sZ⁻¹ • ((Z : Matrix n n ℝ)⁻¹ *ᵥ w)
    let q : n → ℝ := p - w
    have hwq : dotProduct w q = 0 := by
      have hwp : dotProduct w p = 1 := by
        simp only [p, dotProduct_smul, smul_eq_mul]; exact inv_mul_cancel₀ hsZ_pos.ne'
      rw [dotProduct_sub, hwp, hw_dot, sub_self]
    let L : Matrix n n ℝ := 1 + Matrix.vecMulVec q w
    let Linv : Matrix n n ℝ := 1 - Matrix.vecMulVec q w
    have hL_mul : L * Linv = 1 := by
      simp only [L, Linv, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        vecMulVec_mul_vecMulVec, hwq, zero_smul]; abel
    have hLinv_mul : Linv * L = 1 := by
      simp only [L, Linv, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        vecMulVec_mul_vecMulVec, hwq, zero_smul]; abel
    have hL_unit : IsUnit L := ⟨⟨L, Linv, hL_mul, hLinv_mul⟩, rfl⟩
    let D : Matrix.PosDefMatrix n := PosDefMatrix.congr L hL_unit Z
    let M : ℝ → Matrix.PosDefMatrix n := fun t ↦ PosDefMatrix.congr L hL_unit (E t)
    have hDw : (D : Matrix n n ℝ) *ᵥ w = sZ⁻¹ • w := by
      have hLw : L *ᵥ w = p := by
        simp only [L, Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, hw_dot, one_smul, q]
        abel
      have hZ_unit : IsUnit (Z : Matrix n n ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp Z.prop.isUnit
      have hZLw : (Z : Matrix n n ℝ) *ᵥ (L *ᵥ w) = sZ⁻¹ • w := by
        rw [hLw]; dsimp only [p]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZ_unit,
          Matrix.one_mulVec]
      have hLtw : Lᵀ *ᵥ w = w := by
        have hqw : dotProduct q w = 0 := by rw [dotProduct_comm, hwq]
        simp only [L, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec,
          Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, hqw, zero_smul, add_zero]
      rw [PosDefMatrix.coe_congr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZLw,
        Matrix.mulVec_smul, hLtw]
    have hlim_DE : Tendsto (fun t : ℝ ↦ dist D (E t) - t) atTop (𝓝 (Real.log sZ)) :=
      tendsto_dist_commuting_ray D hw_dot hDw hP_herm
    have hlim_EM : Tendsto (fun t : ℝ ↦ dist (E t) (M t)) atTop (𝓝 0) := by
      have hdist_eq (t : ℝ) : dist (E t) (M t) = PosDefMatrix.frobNorm (cfc Real.log
          (1 + Real.exp (-t / 2) • (Matrix.vecMulVec w q + Matrix.vecMulVec q w) +
            (Real.exp (-t) * dotProduct q q) • P)) := by
        have hS : ((E t).invSqrt : Matrix n n ℝ) = 1 + (Real.exp (-t / 2) - 1) • P := by
          rw [coe_invSqrt_exp hP_herm t, show -(t / 2) = -t / 2 by ring,
            exp_smul_idempotent hPP (-t / 2)]
        have hMt : (M t : Matrix n n ℝ) = Lᵀ * (1 + (Real.exp t - 1) • P) * L := by
          rw [PosDefMatrix.coe_congr]
          change Lᵀ * NormedSpace.exp (t • P) * L = _
          rw [exp_smul_idempotent hPP t]
        rw [PosDefMatrix.dist_def, ← PosDefMatrix.coe_invSqrt (E t), hS, hMt,
          congr_rankOne_exp_id w q hw_dot hwq t]
      simp_rw [hdist_eq]
      exact tendsto_dist_congr_exp_rankOne_zero w q
    have hsum_lim : Tendsto (fun t : ℝ ↦ (dist D (E t) - t) + dist (E t) (M t)) atTop
        (𝓝 (tylerLoss a Y - tylerLoss a X)) := by
      simpa [hlog_sZ, add_zero] using hlim_DE.add hlim_EM
    refine le_of_tendsto_of_tendsto hlim hsum_lim ?_
    refine Eventually.of_forall fun t ↦ ?_
    have hdist_YM : dist Y (γ t) = dist D (M t) := by
      rw [← PosDefMatrix.dist_congr Sinv hSinv_unit Y (γ t), hcongr_γ t,
        ← PosDefMatrix.dist_congr L hL_unit Z (E t)]
    linarith [hdist_YM, dist_triangle D (E t) (M t)]
  exact le_antisymm hupper hlower

end TylerEstimator

end Papers.arxiv_2509_11236
