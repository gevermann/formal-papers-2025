module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Jeremy Coulson, "Online Subspace
   Learning on Flag Manifolds for System Identification", arXiv:2511.06416,
   https://arxiv.org/abs/2511.06416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.Control.Willems
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2511_06416.FlagTracking
public import Papers.arxiv_2511_06416.SystemSetup

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section 5: Numerical Case Studies, Subspace Predictor, and Switched ARX System

Formalizes Section 5 (`v2/paper_v2.tex`, lines 243–651) and Section 2 Gaussian notation
(`line 35`) of Jin and Coulson, *Online Subspace Learning on Flag Manifolds for System
Identification* (`arXiv:2511.06416`), under standard Lean axioms inside
`namespace Papers.«arxiv-2511.06416»`.

- **Section 2 & 5.1 (Geodesic tracking)**: `isotropicGaussianMeasure` (`= multivariateGaussian 0
  (σ² • 1)`), `geodesicFlagStep`, `geodesicFlagTrack`, `geodesicSwitchedTrackingProblem`, and
  Proposition 1 tolerance-transfer (`isFlagToleranceTracking_frontRun_singleton_iff_greatRun`).
- **Section 5.2 (Offline Hankel & Thin SVD)**: `offlineHankelMatrix`, bridge to `ioHankelMatrix`,
  LTI behavioral containment, and `svdInitialFlag` (`svdInitialFlag_last_eq_range`).
- **Section 5.2 (Subspace predictor & ensemble)**: `subspacePredictorHorizon`, invariance under
  right-orthogonal change of basis and flag representatives, least-squares optimality, exact LTV
  recovery (`subspacePredictorHorizon_exact_ltv_of_lag`), `ensembleSubspacePredictor`, and Jensen
  CPE bound (`cumulativePredictionError_ensemble_le`).
- **Section 5.2 (Switched ARX)**: `switchedARXSystem`, observability rank jump (`2` pre-switch to
  `3` post-switch), behavioral dimension jump (`10` to `11` at `L = 8`), kernel stabilization at
  `T_ini = 4, T_f = 4`, exact prediction on both sides, and `switchedARXTrackingProblem_witness`.
-/

public section

namespace Papers.arxiv_2511_06416

noncomputable section

open MeasureTheory Module ProbabilityTheory Set PaperLib
open scoped InnerProductSpace Manifold Matrix Matrix.Norms.Operator RealInnerProductSpace

/-- Local `l∞` operator topology on real matrices for flag tangent spaces. -/
local instance instSubspacePredictorMatrixLinftyOpTop (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) := Matrix.linftyOpTopologicalSpace m n ℝ

/-- Local seminormed group instance derived from a normed group for flag tangent spaces. -/
local instance instSubspacePredictorNormedToSeminormed {E : Type*} [NormedAddCommGroup E] :
    SeminormedAddCommGroup E := NormedAddCommGroup.toSeminormedAddCommGroup

/-! ### 1. Isotropic Gaussian Distribution & Geodesic Tracking (Section 2, Section 5.1) -/

section GeodesicTracking

/-- Zero-mean isotropic Gaussian distribution $\mathcal{N}(0, \sigma^2 I_p)$ on
`EuclideanSpace ℝ (Fin p)`. -/
def isotropicGaussianMeasure (p : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun x ↦ σ • x)
theorem isotropicGaussianMeasure_def (p : ℕ) (σ : ℝ) : isotropicGaussianMeasure p σ =
    (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun x ↦ σ • x) := by rfl

instance isProbabilityMeasure_isotropicGaussianMeasure (p : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (isotropicGaussianMeasure p σ) := by
  rw [isotropicGaussianMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul σ).aemeasurable).mpr
    inferInstance

instance isGaussian_isotropicGaussianMeasure (p : ℕ) (σ : ℝ) :
    IsGaussian (isotropicGaussianMeasure p σ) := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))
  rw [isotropicGaussianMeasure_def, show (fun x : EuclideanSpace ℝ (Fin p) ↦ σ • x) = ⇑L from rfl]
  infer_instance

@[simp] theorem isotropicGaussianMeasure_one (p : ℕ) :
    isotropicGaussianMeasure p 1 = stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  simp [isotropicGaussianMeasure_def]

@[simp] theorem isotropicGaussianMeasure_zero (p : ℕ) :
    isotropicGaussianMeasure p 0 = Measure.dirac 0 := by
  rw [isotropicGaussianMeasure_def]; simp [Measure.map_const]

@[simp] theorem integral_id_isotropicGaussianMeasure (p : ℕ) (σ : ℝ) :
    ∫ x, x ∂(isotropicGaussianMeasure p σ) = 0 := by
  rw [isotropicGaussianMeasure_def, integral_map (measurable_const_smul σ).aemeasurable
    (by fun_prop), integral_smul, integral_id_stdGaussian, smul_zero]

/-- Equivalence with `ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • 1)`. -/
theorem isotropicGaussianMeasure_eq_multivariateGaussian (p : ℕ) (σ : ℝ) :
    isotropicGaussianMeasure p σ =
      multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  have hPSD : ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  apply IsGaussian.ext
  · simp [integral_id_isotropicGaussianMeasure, integral_id_multivariateGaussian]
  · ext x y
    let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))
    have hLadj : L.adjoint = L := ContinuousLinearMap.ext fun z ↦ ext_inner_right ℝ fun w ↦ by
      simp [L, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
    rw [covarianceBilin_multivariateGaussian hPSD, isotropicGaussianMeasure_def,
      show (fun z : EuclideanSpace ℝ (Fin p) ↦ σ • z) = ⇑L from rfl,
      covarianceBilin_map IsGaussian.memLp_two_id L, covarianceBilin_stdGaussian,
      innerSL_apply_apply, hLadj]
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem covariance_eval_isotropicGaussianMeasure (p : ℕ) (σ : ℝ) (i j : Fin p) :
    cov[fun x ↦ x i, fun x ↦ x j; isotropicGaussianMeasure p σ] =
      if i = j then σ ^ 2 else 0 := by
  have hPSD : ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [isotropicGaussianMeasure_eq_multivariateGaussian, covariance_eval_multivariateGaussian hPSD]
  simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

theorem variance_eval_isotropicGaussianMeasure (p : ℕ) (σ : ℝ) (i : Fin p) :
    Var[fun x ↦ x i; isotropicGaussianMeasure p σ] = σ ^ 2 := by
  rw [← covariance_self (Measurable.aemeasurable (by fun_prop)),
    covariance_eval_isotropicGaussianMeasure]; simp

/-- Single geodesic update step $\bm{U}^{t+1} = \mathrm{Exp}_{\bm{U}^t}(\alpha \bm{H}^t)$. -/
def geodesicFlagStep {p d : ℕ} {q : Fin d → ℕ} (F : Manifold.RealFlagManifold p q)
    (α : ℝ) (H : TangentSpace (Manifold.RealFlagManifold.model p q) F) :
    Manifold.RealFlagManifold p q :=
  TauCeti.Manifold.riemannianExp (Manifold.RealFlagManifold.model p q)
    (Manifold.RealFlagManifold p q) F (α • H)
theorem geodesicFlagStep_def {p d : ℕ} {q : Fin d → ℕ} (F : Manifold.RealFlagManifold p q)
    (α : ℝ) (H : TangentSpace (Manifold.RealFlagManifold.model p q) F) :
    geodesicFlagStep F α H = TauCeti.Manifold.riemannianExp
      (Manifold.RealFlagManifold.model p q) (Manifold.RealFlagManifold p q) F (α • H) := by rfl
@[simp] theorem geodesicFlagStep_zero_stepsize {p d : ℕ} {q : Fin d → ℕ}
    (F : Manifold.RealFlagManifold p q)
    (H : TangentSpace (Manifold.RealFlagManifold.model p q) F) :
    geodesicFlagStep F 0 H = F := by
  rw [geodesicFlagStep_def, zero_smul, TauCeti.Manifold.riemannianExp_zero]
@[simp] theorem geodesicFlagStep_zero_tangent {p d : ℕ} {q : Fin d → ℕ}
    (F : Manifold.RealFlagManifold p q) (α : ℝ) : geodesicFlagStep F α 0 = F := by
  rw [geodesicFlagStep_def, smul_zero, TauCeti.Manifold.riemannianExp_zero]

/-- Recursive geodesic flag sequence
$\bm{U}^{t+1} = \mathrm{Exp}_{\bm{U}^t}(\alpha \bm{H}^t(\bm{U}^t))$ starting from $\bm{U}^0$. -/
def geodesicFlagTrack {p d : ℕ} {q : Fin d → ℕ} (U₀ : Manifold.RealFlagManifold p q) (α : ℝ)
    (H : ℕ → ∀ F : Manifold.RealFlagManifold p q,
      TangentSpace (Manifold.RealFlagManifold.model p q) F) :
    ℕ → Manifold.RealFlagManifold p q
  | 0 => U₀
  | t + 1 => let U := geodesicFlagTrack U₀ α H t; geodesicFlagStep U α (H t U)
@[simp] theorem geodesicFlagTrack_zero {p d : ℕ} {q : Fin d → ℕ}
    (U₀ : Manifold.RealFlagManifold p q) (α : ℝ)
    (H : ℕ → ∀ F : Manifold.RealFlagManifold p q,
      TangentSpace (Manifold.RealFlagManifold.model p q) F) :
    geodesicFlagTrack U₀ α H 0 = U₀ := by rfl
@[simp] theorem geodesicFlagTrack_succ {p d : ℕ} {q : Fin d → ℕ}
    (U₀ : Manifold.RealFlagManifold p q) (α : ℝ)
    (H : ℕ → ∀ F : Manifold.RealFlagManifold p q,
      TangentSpace (Manifold.RealFlagManifold.model p q) F) (t : ℕ) :
    geodesicFlagTrack U₀ α H (t + 1) = geodesicFlagStep (geodesicFlagTrack U₀ α H t) α
      (H t (geodesicFlagTrack U₀ α H t)) := by rfl
theorem geodesicFlagTrack_zero_stepsize {p d : ℕ} {q : Fin d → ℕ}
    (U₀ : Manifold.RealFlagManifold p q)
    (H : ℕ → ∀ F : Manifold.RealFlagManifold p q,
      TangentSpace (Manifold.RealFlagManifold.model p q) F) (t : ℕ) :
    geodesicFlagTrack U₀ 0 H t = U₀ := by
  induction t with | zero => rfl | succ _ ih => simp [geodesicFlagTrack_succ, ih]

/-- Geodesic step size $\alpha = 5 \cdot 10^{-5}$ from Section 5.1. -/
def geodesicTrackingStepsize : ℝ := 5 / 100000
theorem geodesicTrackingStepsize_def : geodesicTrackingStepsize = 5 / 100000 := by rfl
theorem geodesicTrackingStepsize_pos : 0 < geodesicTrackingStepsize := by
  rw [geodesicTrackingStepsize_def]; norm_num

private lemma geodesicPreProfile_mono : Monotone (![1, 2, 3, 4, 5] : Fin 5 → ℕ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma geodesicPreProfile_le (j : Fin 5) : (![1, 2, 3, 4, 5] : Fin 5 → ℕ) j ≤ 5 := by
  fin_cases j <;> simp
private lemma geodesicPostProfile_mono : Monotone (![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma geodesicPostProfile_le (j : Fin 6) :
    (![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) j ≤ 6 := by fin_cases j <;> simp

/-- Initial pre-switch flag $\bm{U}^0 \in \mathrm{Fl}(10, (1, 2, 3, 4, 5))$ represented by
$I_{10 \times 5}$. -/
def geodesicInitFlagPre : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5] :=
  Manifold.RealFlagManifold.ofOrthonormalMatrix (rectIdentity 10 5)
    (rectIdentity_transpose_mul_self (by norm_num))
    geodesicPreProfile_mono geodesicPreProfile_le
theorem finrank_geodesicInitFlagPre_last :
    Module.finrank ℝ (geodesicInitFlagPre.subspace ⟨4, by decide⟩) = 5 := by
  rw [geodesicInitFlagPre.finrank_subspace]; simp

/-- Initial post-switch flag $\bm{U}^{T_{\mathrm{switch}}} \in \mathrm{Fl}(10, (1..6))$
represented by $I_{10 \times 6}$. -/
def geodesicInitFlagPost : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5, 6] :=
  Manifold.RealFlagManifold.ofOrthonormalMatrix (rectIdentity 10 6)
    (rectIdentity_transpose_mul_self (by norm_num))
    geodesicPostProfile_mono geodesicPostProfile_le
theorem finrank_geodesicInitFlagPost_last :
    Module.finrank ℝ (geodesicInitFlagPost.subspace ⟨5, by decide⟩) = 6 := by
  rw [geodesicInitFlagPost.finrank_subspace]; simp

/-- Ground-truth switched subspace sequence $\bm{U}^t$ from Section 5.1, switching from
dimension `5` (`t < T_switch`) to dimension `6` (`T_switch ≤ t`). -/
def geodesicSwitchedSubspace (T_switch : ℕ) (α : ℝ)
    (H_pre : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5]) F)
    (H_post : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5, 6],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5, 6]) F)
    (t : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin 10)) :=
  if t < T_switch then (geodesicFlagTrack geodesicInitFlagPre α H_pre t).subspace ⟨4, by decide⟩
  else (geodesicFlagTrack geodesicInitFlagPost α H_post (t - T_switch)).subspace ⟨5, by decide⟩
theorem geodesicSwitchedSubspace_def (T_switch : ℕ) (α : ℝ)
    (H_pre : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5]) F)
    (H_post : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5, 6],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5, 6]) F) (t : ℕ) :
    geodesicSwitchedSubspace T_switch α H_pre H_post t =
      if t < T_switch then
        (geodesicFlagTrack geodesicInitFlagPre α H_pre t).subspace ⟨4, by decide⟩
      else (geodesicFlagTrack geodesicInitFlagPost α H_post (t - T_switch)).subspace
        ⟨5, by decide⟩ := by rfl
theorem finrank_geodesicSwitchedSubspace_lt {T_switch : ℕ} (α : ℝ)
    (H_pre : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5]) F)
    (H_post : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5, 6],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5, 6]) F)
    {t : ℕ} (ht : t < T_switch) :
    Module.finrank ℝ (geodesicSwitchedSubspace T_switch α H_pre H_post t) = 5 := by
  rw [geodesicSwitchedSubspace_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    (geodesicFlagTrack geodesicInitFlagPre α H_pre t).finrank_subspace]; simp
theorem finrank_geodesicSwitchedSubspace_ge {T_switch : ℕ} (α : ℝ)
    (H_pre : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5]) F)
    (H_post : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5, 6],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5, 6]) F)
    {t : ℕ} (ht : T_switch ≤ t) :
    Module.finrank ℝ (geodesicSwitchedSubspace T_switch α H_pre H_post t) = 6 := by
  rw [geodesicSwitchedSubspace_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht),
    (geodesicFlagTrack geodesicInitFlagPost α H_post (t - T_switch)).finrank_subspace]; simp

/-- Realization of `SubspaceTrackingProblem 10 2` with profile `![5, 6]` from Section 5.1. -/
def geodesicSwitchedTrackingProblem (T_switch : ℕ) (α : ℝ)
    (H_pre : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5]) F)
    (H_post : ℕ → ∀ F : Manifold.RealFlagManifold 10 ![1, 2, 3, 4, 5, 6],
      TangentSpace (Manifold.RealFlagManifold.model 10 ![1, 2, 3, 4, 5, 6]) F)
    (z noise : ℕ → EuclideanSpace ℝ (Fin 10)) : SubspaceTrackingProblem 10 2 where
  q := ![5, 6]
  validSig := (isValidFlagSignature_iff _ _).mpr ⟨by norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun j ↦ by fin_cases j <;> simp⟩
  trueSubspace := geodesicSwitchedSubspace T_switch α H_pre H_post
  dimInProfile t := by
    by_cases ht : t < T_switch
    · exact ⟨0, by simpa using finrank_geodesicSwitchedSubspace_lt α H_pre H_post ht⟩
    · exact ⟨1, by
        simpa using finrank_geodesicSwitchedSubspace_ge α H_pre H_post (Nat.le_of_not_lt ht)⟩
  signal t := (geodesicSwitchedSubspace T_switch α H_pre H_post t).starProjection (z t)
  noise := noise
  signal_mem t := Submodule.starProjection_apply_mem _ (z t)

theorem geodesicSwitchedTrackingProblem_finrank_zero_and_switch :
    let P := geodesicSwitchedTrackingProblem 100 geodesicTrackingStepsize
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) (fun _ ↦ 0)
    Module.finrank ℝ (P.trueSubspace 0) = 5 ∧
      Module.finrank ℝ (P.trueSubspace 100) = 6 ∧ P.signal 0 ≠ 0 := by
  intro P
  refine ⟨finrank_geodesicSwitchedSubspace_lt _ _ _ (by norm_num),
    finrank_geodesicSwitchedSubspace_ge _ _ _ le_rfl, ?_⟩
  have hmem : EuclideanSpace.single (0 : Fin 10) (1 : ℝ) ∈
      geodesicSwitchedSubspace 100 geodesicTrackingStepsize (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 := by
    rw [geodesicSwitchedSubspace_def, ite_eq_left_iff.mpr (by norm_num), geodesicFlagTrack_zero,
      geodesicInitFlagPre, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace]
    refine ⟨WithLp.toLp 2 (fun l : Fin 5 ↦ if l = 0 then (1 : ℝ) else 0), ?_⟩
    ext i; change ((rectIdentity 10 5).submatrix id (Fin.castLE (by norm_num)) *ᵥ
      (fun l : Fin 5 ↦ if l = 0 then (1 : ℝ) else 0)) i = _
    simp [Matrix.mulVec, dotProduct, rectIdentity_apply, EuclideanSpace.single]
  dsimp only [P, geodesicSwitchedTrackingProblem]
  rw [Submodule.starProjection_eq_self_iff.mpr hmem]
  intro h0; have := congrArg (fun x : EuclideanSpace ℝ (Fin 10) ↦ x.ofLp 0) h0
  simp [EuclideanSpace.single] at this

/-- Transport a flag along a profile equality `q = q'`. -/
def castFlagProfile {p d : ℕ} {q q' : Fin d → ℕ} (h : q = q')
    (F : Manifold.RealFlagManifold p q) : Manifold.RealFlagManifold p q' := h ▸ F
@[simp] theorem castFlagProfile_subspace {p d : ℕ} {q q' : Fin d → ℕ} (h : q = q')
    (F : Manifold.RealFlagManifold p q) (j : Fin d) :
    (castFlagProfile h F).subspace j = F.subspace j := by subst h; rfl
theorem frontRun_castFlagProfile {p d : ℕ} {q q' : Fin d → ℕ} (h : q = q') (T K : ℕ)
    (U₀ : Manifold.RealFlagManifold p q) (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (t : ℕ) :
    frontRun T K (castFlagProfile h U₀) w α t = castFlagProfile h (frontRun T K U₀ w α t) := by
  subst h; rfl
theorem singleton_profile_eq (q : Fin 1 → ℕ) : ![q 0] = q := by
  funext i; rw [Fin.eq_zero i]; rfl

/-- **Proposition 1 Tolerance-Transfer Corollary** (`v2/paper_v2.tex`, lines 236–237):
for `d = 1`, `FRONT` on `RealFlagManifold p P.q` satisfies flag tolerance tracking iff `GREAT`
on `RealGrassmannian p (P.q 0)` satisfies tolerance tracking with the same tolerance `ε`. -/
theorem isFlagToleranceTracking_frontRun_singleton_iff_greatRun {p : ℕ}
    (P : SubspaceTrackingProblem p 1) (T K : ℕ) (U₀ : Manifold.RealGrassmannian p (P.q 0))
    (w : ℕ → Fin p → ℝ) (α : ℕ → ℝ) (ε : ℝ) :
    IsFlagToleranceTracking P (frontRun T K (castFlagProfile (singleton_profile_eq P.q)
          (Manifold.RealFlagManifold.singletonRiemannianIsometry p (P.q 0) U₀)) w α)
        (fun _ ↦ 0) ε ↔
      IsToleranceTracking P (fun t ↦ (greatRun T K U₀ w α t).submodule) ε := by
  simp only [isFlagToleranceTracking_iff, isToleranceTracking_iff, frontRun_castFlagProfile,
    castFlagProfile_subspace, subspaceChordalDist_frontRun_singleton_eq_greatRun]

end GeodesicTracking

/-! ### 2. Offline Input–Output Hankel Matrix & Thin SVD Initial Flag (Section 5.2) -/

section OfflineHankelAndSVD

/-- Offline input–output block Hankel matrix $H \in \mathbb{R}^{(Lm + Ln) \times (T_d - L + 1)}$
whose `c`-th column stacks `(u_{[c, c + L - 1]}, y_{[c, c + L - 1]})`. -/
def offlineHankelMatrix {m n : ℕ} (L T_d : ℕ) (u : ℕ → Fin m → ℝ) (y : ℕ → Fin n → ℝ) :
    Matrix (Fin (L * m + L * n)) (Fin (T_d - L + 1)) ℝ :=
  Matrix.of fun row col ↦ Fin.append (trajWindowLen u col.1 L) (trajWindowLen y col.1 L) row
theorem offlineHankelMatrix_def {m n : ℕ} (L T_d : ℕ) (u : ℕ → Fin m → ℝ) (y : ℕ → Fin n → ℝ) :
    offlineHankelMatrix L T_d u y = Matrix.of fun row col ↦
      Fin.append (trajWindowLen u col.1 L) (trajWindowLen y col.1 L) row := by rfl
@[simp] theorem offlineHankelMatrix_apply_castAdd {m n : ℕ} (L T_d : ℕ) (u : ℕ → Fin m → ℝ)
    (y : ℕ → Fin n → ℝ) (k : Fin L) (a : Fin m) (col : Fin (T_d - L + 1)) :
    offlineHankelMatrix L T_d u y (Fin.castAdd (L * n) (finProdFinEquiv (k, a))) col =
      u (col.1 + k.1) a := by
  rw [offlineHankelMatrix_def, Matrix.of_apply, Fin.append_left, trajWindowLen_apply]
@[simp] theorem offlineHankelMatrix_apply_natAdd {m n : ℕ} (L T_d : ℕ) (u : ℕ → Fin m → ℝ)
    (y : ℕ → Fin n → ℝ) (k : Fin L) (b : Fin n) (col : Fin (T_d - L + 1)) :
    offlineHankelMatrix L T_d u y (Fin.natAdd (L * m) (finProdFinEquiv (k, b))) col =
      y (col.1 + k.1) b := by
  rw [offlineHankelMatrix_def, Matrix.of_apply, Fin.append_right, trajWindowLen_apply]

/-- Row equivalence between `(Fin L × Fin m) ⊕ (Fin L × Fin n)` and `Fin (L * m + L * n)`. -/
def offlineHankelRowEquiv (L m n : ℕ) :
    (Fin L × Fin m) ⊕ (Fin L × Fin n) ≃ Fin (L * m + L * n) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
theorem offlineHankelRowEquiv_def (L m n : ℕ) : offlineHankelRowEquiv L m n =
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv := by rfl
@[simp] theorem offlineHankelRowEquiv_apply_inl (L m n : ℕ) (p : Fin L × Fin m) :
    offlineHankelRowEquiv L m n (Sum.inl p) = Fin.castAdd (L * n) (finProdFinEquiv p) := by
  simp [offlineHankelRowEquiv_def, finSumFinEquiv_apply_left]
@[simp] theorem offlineHankelRowEquiv_apply_inr (L m n : ℕ) (q : Fin L × Fin n) :
    offlineHankelRowEquiv L m n (Sum.inr q) = Fin.natAdd (L * m) (finProdFinEquiv q) := by
  simp [offlineHankelRowEquiv_def, finSumFinEquiv_apply_right]

/-- Exact reindexing bridge connecting `offlineHankelMatrix` to `Matrix.ioHankelMatrix`. -/
theorem offlineHankelMatrix_eq_reindex_ioHankelMatrix {m n : ℕ} {L T_d : ℕ} (hL : L ≤ T_d)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin n → ℝ) :
    offlineHankelMatrix L T_d u y =
      (Matrix.ioHankelMatrix L hL (fun t : Fin T_d ↦ u t.1) (fun t : Fin T_d ↦ y t.1)).reindex
        (offlineHankelRowEquiv L m n) (Equiv.refl _) := by
  ext row col; obtain ⟨s, rfl⟩ := (offlineHankelRowEquiv L m n).surjective row
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  rcases s with ⟨k, a⟩ | ⟨k, b⟩ <;> simp [Nat.add_comm]

theorem rank_offlineHankelMatrix_eq_rank_ioHankelMatrix {m n : ℕ} {L T_d : ℕ} (hL : L ≤ T_d)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin n → ℝ) :
    (offlineHankelMatrix L T_d u y).rank =
      (Matrix.ioHankelMatrix L hL (fun t : Fin T_d ↦ u t.1) (fun t : Fin T_d ↦ y t.1)).rank := by
  rw [offlineHankelMatrix_eq_reindex_ioHankelMatrix hL u y, Matrix.rank_reindex]

/-- If `sys` has constant state matrix `A₀` on `[t₀, t₀ + L)`, then
`ltvStateTransition sys t₀ (t₀ + k) = A₀ ^ k` for all `k ≤ L`. -/
theorem ltvStateTransition_eq_pow_of_eqOn {st m r : ℕ} (sys : LTVSystem st m r)
    (A₀ : Matrix (Fin st) (Fin st) ℝ) {L t₀ : ℕ}
    (hA : ∀ k < L, sys.A (t₀ + k) = A₀) {k : ℕ} (hk : k ≤ L) :
    ltvStateTransition sys t₀ (t₀ + k) = A₀ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, ltvStateTransition_succ_of_le sys (Nat.le_add_right _ _),
      hA k hk, ih (Nat.le_of_lt hk), pow_succ']

/-- If `sys` has constant `(A₀, C₀)` on `[t₀, t₀ + L)`, then `ltvObsMatrix sys L t₀` equals
`Matrix.observabilityMatrixUpTo A₀ C₀ L` up to `finProdFinEquiv`. -/
theorem ltvObsMatrix_eq_reindex_observabilityMatrixUpTo {st m r : ℕ} (sys : LTVSystem st m r)
    (A₀ : Matrix (Fin st) (Fin st) ℝ) (C₀ : Matrix (Fin r) (Fin st) ℝ) {L t₀ : ℕ}
    (hA : ∀ k < L, sys.A (t₀ + k) = A₀) (hC : ∀ k < L, sys.C (t₀ + k) = C₀) :
    ltvObsMatrix sys L t₀ =
      (Matrix.observabilityMatrixUpTo A₀ C₀ L).reindex finProdFinEquiv (Equiv.refl _) := by
  ext row col; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective row
  rw [ltvObsMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.observabilityMatrixUpTo_apply, hC i.1 i.isLt,
    ltvStateTransition_eq_pow_of_eqOn sys A₀ hA i.isLt.le]

/-- If two LTV systems agree in `(A, B, C, D)` on `[t₀, t₀ + L)` and `[t₁, t₁ + L)`, their
`L`-step behavior matrices coincide. -/
theorem ltvBehaviorMatrix_eq_of_eqOn {st m r : ℕ} (sys₁ sys₂ : LTVSystem st m r) {L t₀ t₁ : ℕ}
    (hA : ∀ k < L, sys₁.A (t₀ + k) = sys₂.A (t₁ + k))
    (hB : ∀ k < L, sys₁.B (t₀ + k) = sys₂.B (t₁ + k))
    (hC : ∀ k < L, sys₁.C (t₀ + k) = sys₂.C (t₁ + k))
    (hD : ∀ k < L, sys₁.D (t₀ + k) = sys₂.D (t₁ + k)) :
    ltvBehaviorMatrix sys₁ L t₀ = ltvBehaviorMatrix sys₂ L t₁ := by
  have htr : ∀ j d : ℕ, j + d < L →
      ltvStateTransition sys₁ (t₀ + j) (t₀ + j + d) =
        ltvStateTransition sys₂ (t₁ + j) (t₁ + j + d) := by
    intro j d hd; induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc (t₀ + j) d 1, ← Nat.add_assoc (t₁ + j) d 1,
        ltvStateTransition_succ_of_le sys₁ (by omega),
        ltvStateTransition_succ_of_le sys₂ (by omega), ih (by omega),
        Nat.add_assoc t₀ j d, Nat.add_assoc t₁ j d, hA (j + d) (by omega)]
  have htr_le : ∀ j i : ℕ, j ≤ i → i < L →
      ltvStateTransition sys₁ (t₀ + j) (t₀ + i) = ltvStateTransition sys₂ (t₁ + j) (t₁ + i) := by
    rintro j i hji hiL; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
    simpa [Nat.add_assoc] using htr j d hiL
  have hO : ltvObsMatrix sys₁ L t₀ = ltvObsMatrix sys₂ L t₁ := by
    ext row col; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [ltvObsMatrix_apply, ltvObsMatrix_apply, hC i.1 i.isLt,
      show ltvStateTransition sys₁ t₀ (t₀ + i.1) = ltvStateTransition sys₂ t₁ (t₁ + i.1) by
        simpa using htr_le 0 i.1 (Nat.zero_le _) i.isLt]
  have hT : ltvMarkovMatrix sys₁ L t₀ = ltvMarkovMatrix sys₂ L t₁ := by
    ext row col; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective row
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective col
    rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · rw [ltvMarkovMatrix_apply_of_lt sys₁ L t₀ hij, ltvMarkovMatrix_apply_of_lt sys₂ L t₁ hij]
    · rw [ltvMarkovMatrix_apply_of_eq sys₁ L t₀ hij, ltvMarkovMatrix_apply_of_eq sys₂ L t₁ hij,
        hD i.1 i.isLt]
    · rw [ltvMarkovMatrix_apply_of_gt sys₁ L t₀ hji, ltvMarkovMatrix_apply_of_gt sys₂ L t₁ hji,
        hC i.1 i.isLt, hB j.1 j.isLt, show ltvStateTransition sys₁ (t₀ + j.1 + 1) (t₀ + i.1) =
          ltvStateTransition sys₂ (t₁ + j.1 + 1) (t₁ + i.1) by
          simpa [Nat.add_assoc] using htr_le (j.1 + 1) i.1 hji i.isLt]
  rw [ltvBehaviorMatrix_def, ltvBehaviorMatrix_def, hO, hT]

theorem ltvRestrictedBehavior_eq_of_eqOn {st m r : ℕ} (sys₁ sys₂ : LTVSystem st m r) {L t₀ t₁ : ℕ}
    (hA : ∀ k < L, sys₁.A (t₀ + k) = sys₂.A (t₁ + k))
    (hB : ∀ k < L, sys₁.B (t₀ + k) = sys₂.B (t₁ + k))
    (hC : ∀ k < L, sys₁.C (t₀ + k) = sys₂.C (t₁ + k))
    (hD : ∀ k < L, sys₁.D (t₀ + k) = sys₂.D (t₁ + k)) :
    ltvRestrictedBehavior sys₁ L t₀ = ltvRestrictedBehavior sys₂ L t₁ := by
  rw [ltvRestrictedBehavior_def, ltvRestrictedBehavior_def,
    ltvBehaviorMatrix_eq_of_eqOn sys₁ sys₂ hA hB hC hD]

/-- If `sys` has constant matrices `(A₀, B₀, C₀, D₀)` on `[0, T_d)` and `L ≤ T_d`, then the column
space of `offlineHankelMatrix L T_d u y` for any trajectory lies in
`ltvRestrictedBehavior sys L 0`. -/
theorem range_offlineHankelMatrix_le_ltvRestrictedBehavior {st m n : ℕ}
    (sys : LTVSystem st m n) (A₀ : Matrix (Fin st) (Fin st) ℝ)
    (B₀ : Matrix (Fin st) (Fin m) ℝ) (C₀ : Matrix (Fin n) (Fin st) ℝ)
    (D₀ : Matrix (Fin n) (Fin m) ℝ) {L T_d : ℕ} (hL : L ≤ T_d)
    (hconst : ∀ t < T_d, sys.A t = A₀ ∧ sys.B t = B₀ ∧ sys.C t = C₀ ∧ sys.D t = D₀)
    {x : ℕ → Fin st → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin n → ℝ}
    (htraj : IsLTVTrajectory sys x u y) :
    LinearMap.range (offlineHankelMatrix L T_d u y).toEuclideanLin ≤
      ltvRestrictedBehavior sys L 0 := by
  rintro _ ⟨g, rfl⟩
  have hsum : (offlineHankelMatrix L T_d u y).toEuclideanLin g =
      ∑ c : Fin (T_d - L + 1), g.ofLp c • (WithLp.toLp 2
        (fun row ↦ offlineHankelMatrix L T_d u y row c) :
          EuclideanSpace ℝ (Fin (L * m + L * n))) := by
    ext row; change (offlineHankelMatrix L T_d u y *ᵥ g.ofLp) row = _
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum]; refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
  have hbeh : ltvRestrictedBehavior sys L c.1 = ltvRestrictedBehavior sys L 0 := by
    refine ltvRestrictedBehavior_eq_of_eqOn sys sys ?_ ?_ ?_ ?_ <;>
      intro k hk <;> simp only [Nat.zero_add]
    · exact (hconst (c.1 + k) (by omega)).1.trans (hconst k (by omega)).1.symm
    · exact (hconst (c.1 + k) (by omega)).2.1.trans (hconst k (by omega)).2.1.symm
    · exact (hconst (c.1 + k) (by omega)).2.2.1.trans (hconst k (by omega)).2.2.1.symm
    · exact (hconst (c.1 + k) (by omega)).2.2.2.trans (hconst k (by omega)).2.2.2.symm
  rw [← hbeh]; exact trajWindowLen_mem_ltvRestrictedBehavior sys htraj L c.1

section SVDInit
variable {p N d : ℕ} (H : Matrix (Fin p) (Fin N) ℝ) {q : Fin d → ℕ}
  (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ min p N)

/-- Initial partial flag $\bm{V}_{1:d}^0 \in \mathrm{Fl}(p, (q_1, \dots, q_d))$ built from the
ordered thin SVD `Matrix.canonicalThinSVD H`. -/
def svdInitialFlag : Manifold.RealFlagManifold p q :=
  Manifold.RealFlagManifold.ofOrthonormalMatrix (Matrix.canonicalThinSVD H).U
    (Matrix.isOrthonormalCols_iff.mp (Matrix.isOrderedThinSVD_canonicalThinSVD H).1.1)
    hq_mono hq_le
theorem svdInitialFlag_def : svdInitialFlag H hq_mono hq_le =
    Manifold.RealFlagManifold.ofOrthonormalMatrix (Matrix.canonicalThinSVD H).U
      (Matrix.isOrthonormalCols_iff.mp (Matrix.isOrderedThinSVD_canonicalThinSVD H).1.1)
      hq_mono hq_le := by rfl

theorem svdInitialFlag_subspace (j : Fin d) :
    (svdInitialFlag H hq_mono hq_le).subspace j = LinearMap.range
      (((Matrix.canonicalThinSVD H).U).submatrix id (Fin.castLE (hq_le j))).toEuclideanLin := by
  rw [svdInitialFlag_def, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace]

/-- Whenever `q j ≤ H.rank`, the `j`-th subspace of `svdInitialFlag` is contained in `im H`. -/
theorem svdInitialFlag_subspace_le_range {j : Fin d} (hj : q j ≤ H.rank) :
    (svdInitialFlag H hq_mono hq_le).subspace j ≤ LinearMap.range H.toEuclideanLin := by
  let D := Matrix.canonicalThinSVD H; have hD := Matrix.isOrderedThinSVD_canonicalThinSVD H
  rw [svdInitialFlag_def, Manifold.RealFlagManifold.ofOrthonormalMatrix_subspace_eq_span,
    Submodule.span_le]
  rintro _ ⟨l, rfl⟩; let k : Fin (min p N) := Fin.castLE (hq_le j) l
  have hs_pos : 0 < D.s k := (hD.singularValues_pos_iff_lt_rank k).mpr (lt_of_lt_of_le l.isLt hj)
  refine ⟨WithLp.toLp 2 (fun c ↦ (D.s k)⁻¹ * D.V c k), ?_⟩
  ext i; change (H *ᵥ ((D.s k)⁻¹ • fun c ↦ D.V c k)) i = D.U i k
  rw [Matrix.mulVec_smul, hD.1.mulVec_col_V k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]

/-- Whenever `q j = H.rank`, the `j`-th subspace of `svdInitialFlag` equals `im H`. -/
theorem svdInitialFlag_subspace_eq_range {j : Fin d} (hj : q j = H.rank) :
    (svdInitialFlag H hq_mono hq_le).subspace j = LinearMap.range H.toEuclideanLin := by
  refine Submodule.eq_of_le_of_finrank_eq
    (svdInitialFlag_subspace_le_range H hq_mono hq_le hj.le) ?_
  rw [(svdInitialFlag H hq_mono hq_le).finrank_subspace j, hj,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]

end SVDInit

/-- When `0 < d` and `q_{d-1} = rank H`, the top subspace of `svdInitialFlag` equals `im H`. -/
theorem svdInitialFlag_last_eq_range {p N d : ℕ} (H : Matrix (Fin p) (Fin N) ℝ)
    {q : Fin d → ℕ} (hd : 0 < d) (hq_mono : Monotone q)
    (hq_le : ∀ j : Fin d, q j ≤ min p N)
    (hlast : q ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = H.rank) :
    (svdInitialFlag H hq_mono hq_le).subspace ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ =
      LinearMap.range H.toEuclideanLin :=
  svdInitialFlag_subspace_eq_range H hq_mono hq_le hlast

end OfflineHankelAndSVD

/-! ### 3. Orthonormal Subspace Predictor & Ensemble Predictor (Section 5.2) -/

section SubspacePredictor

/-- Past-input row embedding into `Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)`. -/
def vpRow (T_ini T_f m n : ℕ) (i : Fin (T_ini * m)) :
    Fin ((T_ini + T_f) * m + (T_ini + T_f) * n) :=
  Fin.castAdd ((T_ini + T_f) * n)
    (Fin.cast (Nat.add_mul T_ini T_f m).symm (Fin.castAdd (T_f * m) i))
/-- Future-input row embedding into `Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)`. -/
def vfRow (T_ini T_f m n : ℕ) (i : Fin (T_f * m)) :
    Fin ((T_ini + T_f) * m + (T_ini + T_f) * n) :=
  Fin.castAdd ((T_ini + T_f) * n)
    (Fin.cast (Nat.add_mul T_ini T_f m).symm (Fin.natAdd (T_ini * m) i))
/-- Past-output row embedding into `Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)`. -/
def ypRow (T_ini T_f m n : ℕ) (i : Fin (T_ini * n)) :
    Fin ((T_ini + T_f) * m + (T_ini + T_f) * n) :=
  Fin.natAdd ((T_ini + T_f) * m)
    (Fin.cast (Nat.add_mul T_ini T_f n).symm (Fin.castAdd (T_f * n) i))
/-- Future-output row embedding into `Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)`. -/
def yfRow (T_ini T_f m n : ℕ) (i : Fin (T_f * n)) :
    Fin ((T_ini + T_f) * m + (T_ini + T_f) * n) :=
  Fin.natAdd ((T_ini + T_f) * m)
    (Fin.cast (Nat.add_mul T_ini T_f n).symm (Fin.natAdd (T_ini * n) i))
/-- Combined regressor row embedding `[V_p; V_f; Y_p]`. -/
def predictorRegRow (T_ini T_f m n : ℕ) :
    Fin (T_ini * m + T_f * m + T_ini * n) → Fin ((T_ini + T_f) * m + (T_ini + T_f) * n) :=
  Fin.addCases (Fin.addCases (vpRow T_ini T_f m n) (vfRow T_ini T_f m n)) (ypRow T_ini T_f m n)

section BlockExtractors
variable {T_ini T_f m n r : ℕ}
  (V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ)

/-- Past-input block $V_\mathrm{p} \in \mathbb{R}^{m T_{\mathrm{ini}} \times r}$. -/
def vpBlock : Matrix (Fin (T_ini * m)) (Fin r) ℝ := V.submatrix (vpRow T_ini T_f m n) id
theorem vpBlock_def : vpBlock V = V.submatrix (vpRow T_ini T_f m n) id := by rfl
/-- Future-input block $V_\mathrm{f} \in \mathbb{R}^{m T_{\mathrm{f}} \times r}$. -/
def vfBlock : Matrix (Fin (T_f * m)) (Fin r) ℝ := V.submatrix (vfRow T_ini T_f m n) id
theorem vfBlock_def : vfBlock V = V.submatrix (vfRow T_ini T_f m n) id := by rfl
/-- Past-output block $Y_\mathrm{p} \in \mathbb{R}^{n T_{\mathrm{ini}} \times r}$. -/
def ypBlock : Matrix (Fin (T_ini * n)) (Fin r) ℝ := V.submatrix (ypRow T_ini T_f m n) id
theorem ypBlock_def : ypBlock V = V.submatrix (ypRow T_ini T_f m n) id := by rfl
/-- Future-output block $Y_\mathrm{f} \in \mathbb{R}^{n T_{\mathrm{f}} \times r}$. -/
def yfBlock : Matrix (Fin (T_f * n)) (Fin r) ℝ := V.submatrix (yfRow T_ini T_f m n) id
theorem yfBlock_def : yfBlock V = V.submatrix (yfRow T_ini T_f m n) id := by rfl
/-- Stacked regressor matrix $[V_\mathrm{p}^\top ~ V_\mathrm{f}^\top ~ Y_\mathrm{p}^\top]^\top$.
-/
def predictorRegMatrix : Matrix (Fin (T_ini * m + T_f * m + T_ini * n)) (Fin r) ℝ :=
  V.submatrix (predictorRegRow T_ini T_f m n) id
theorem predictorRegMatrix_def :
    predictorRegMatrix V = V.submatrix (predictorRegRow T_ini T_f m n) id := by rfl

end BlockExtractors

@[simp] theorem yfBlock_mul {T_ini T_f m n r s : ℕ}
    (V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin s) ℝ) : yfBlock (V * Q) = yfBlock V * Q := by
  ext i j; simp [yfBlock_def, Matrix.mul_apply]
@[simp] theorem predictorRegMatrix_mul {T_ini T_f m n r s : ℕ}
    (V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin s) ℝ) :
    predictorRegMatrix (V * Q) = predictorRegMatrix V * Q := by
  ext i j; simp [predictorRegMatrix_def, Matrix.mul_apply]

/-- Stack past/future inputs and past/future outputs into a vector of length
`(T_ini + T_f) * m + (T_ini + T_f) * n`. -/
def stackIOHorizon {T_ini T_f m n : ℕ} (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) (yFut : Fin (T_f * n) → ℝ) :
    Fin ((T_ini + T_f) * m + (T_ini + T_f) * n) → ℝ :=
  Fin.append (Fin.append uPast uFut ∘ Fin.cast (Nat.add_mul T_ini T_f m))
    (Fin.append yPast yFut ∘ Fin.cast (Nat.add_mul T_ini T_f n))
theorem stackIOHorizon_def {T_ini T_f m n : ℕ} (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) (yFut : Fin (T_f * n) → ℝ) :
    stackIOHorizon uPast uFut yPast yFut =
      Fin.append (Fin.append uPast uFut ∘ Fin.cast (Nat.add_mul T_ini T_f m))
        (Fin.append yPast yFut ∘ Fin.cast (Nat.add_mul T_ini T_f n)) := by rfl

private lemma trajWindowLen_split {q : ℕ} (v : ℕ → Fin q → ℝ) (t₀ T_ini T_f : ℕ) :
    Fin.append (trajWindowLen v t₀ T_ini) (trajWindowLen v (t₀ + T_ini) T_f) ∘
        Fin.cast (Nat.add_mul T_ini T_f q) = trajWindowLen v t₀ (T_ini + T_f) := by
  ext idx; obtain ⟨⟨k, a⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [Function.comp_apply, trajWindowLen_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [show Fin.cast (Nat.add_mul T_ini T_f q) (finProdFinEquiv (Fin.castAdd T_f i, a)) =
        Fin.castAdd (T_f * q) (finProdFinEquiv (i, a)) from by ext; simp [finProdFinEquiv],
      Fin.append_left, trajWindowLen_apply]; rfl
  · rw [show Fin.cast (Nat.add_mul T_ini T_f q) (finProdFinEquiv (Fin.natAdd T_ini j, a)) =
        Fin.natAdd (T_ini * q) (finProdFinEquiv (j, a)) from by ext; simp [finProdFinEquiv]; ring,
      Fin.append_right, trajWindowLen_apply]; simp [Nat.add_assoc]

theorem stackIOHorizon_trajWindowLen {T_ini T_f m n : ℕ} (u : ℕ → Fin m → ℝ)
    (y : ℕ → Fin n → ℝ) (t₀ : ℕ) :
    stackIOHorizon (trajWindowLen u t₀ T_ini) (trajWindowLen u (t₀ + T_ini) T_f)
        (trajWindowLen y t₀ T_ini) (trajWindowLen y (t₀ + T_ini) T_f) =
      Fin.append (trajWindowLen u t₀ (T_ini + T_f)) (trajWindowLen y t₀ (T_ini + T_f)) := by
  rw [stackIOHorizon_def, trajWindowLen_split, trajWindowLen_split]

private lemma predictorRegMatrix_mulVec_of_eq {T_ini T_f m n r : ℕ}
    {V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ}
    {g : Fin r → ℝ} {uPast : Fin (T_ini * m) → ℝ} {uFut : Fin (T_f * m) → ℝ}
    {yPast : Fin (T_ini * n) → ℝ} {yFut : Fin (T_f * n) → ℝ}
    (hg : V *ᵥ g = stackIOHorizon uPast uFut yPast yFut) :
    predictorRegMatrix V *ᵥ g = Fin.append (Fin.append uPast uFut) yPast ∧
      yfBlock V *ᵥ g = yFut := by
  have hmul : ∀ {k : ℕ} (f : Fin k → Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (i : Fin k),
      (V.submatrix f id *ᵥ g) i = (V *ᵥ g) (f i) := fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · ext row; rw [predictorRegMatrix_def, hmul]
    refine Fin.addCases (fun ij ↦ ?_) (fun k ↦ ?_) row
    · simp only [Fin.append_left]; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;>
        simp [predictorRegRow, hg, stackIOHorizon_def, vpRow, vfRow]
    · simp [predictorRegRow, hg, stackIOHorizon_def, ypRow]
  · ext i; rw [yfBlock_def, hmul, hg, stackIOHorizon_def]; simp [yfRow]

section PredictorDefs
variable {T_ini T_f m n r : ℕ}
  (V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ)

/-- Orthonormal subspace predictor `\eqref{eq:subspace-predictor}` (`v2/paper_v2.tex`, line 369):
$y^{\mathrm{pred}}(V) = Y_\mathrm{f} [V_\mathrm{p}^\top ~ V_\mathrm{f}^\top ~
Y_\mathrm{p}^\top]^{\top\dagger} [u_{\mathrm{p}}; u_{\mathrm{f}}; y_{\mathrm{p}}]$. -/
def subspacePredictorHorizon (uPast : Fin (T_ini * m) → ℝ) (uFut : Fin (T_f * m) → ℝ)
    (yPast : Fin (T_ini * n) → ℝ) : Fin (T_f * n) → ℝ :=
  yfBlock V *ᵥ
    ((predictorRegMatrix V).pinv *ᵥ Fin.append (Fin.append uPast uFut) yPast)
theorem subspacePredictorHorizon_def (uPast : Fin (T_ini * m) → ℝ) (uFut : Fin (T_f * m) → ℝ)
    (yPast : Fin (T_ini * n) → ℝ) :
    subspacePredictorHorizon V uPast uFut yPast = yfBlock V *ᵥ
      ((predictorRegMatrix V).pinv *ᵥ Fin.append (Fin.append uPast uFut) yPast) := by rfl

/-- First $n$-dimensional output component of `subspacePredictorHorizon` when `0 < T_f`. -/
def subspacePredictorFirst (hTf : 0 < T_f) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) : Fin n → ℝ :=
  fun a ↦ subspacePredictorHorizon V uPast uFut yPast (finProdFinEquiv (⟨0, hTf⟩, a))
theorem subspacePredictorFirst_def (hTf : 0 < T_f) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) :
    subspacePredictorFirst V hTf uPast uFut yPast = fun a ↦
      subspacePredictorHorizon V uPast uFut yPast (finProdFinEquiv (⟨0, hTf⟩, a)) := by rfl
@[simp] theorem subspacePredictorFirst_apply (hTf : 0 < T_f) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) (a : Fin n) :
    subspacePredictorFirst V hTf uPast uFut yPast a =
      subspacePredictorHorizon V uPast uFut yPast (finProdFinEquiv (⟨0, hTf⟩, a)) := by rfl

/-- Right-orthogonal invariance: `subspacePredictorHorizon (V * Q) = subspacePredictorHorizon V`
for every `Q : Matrix (Fin r) (Fin r) ℝ` with `Q.IsOrthonormalCols`. -/
theorem subspacePredictorHorizon_mul_orthogonal {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (uPast : Fin (T_ini * m) → ℝ) (uFut : Fin (T_f * m) → ℝ)
    (yPast : Fin (T_ini * n) → ℝ) :
    subspacePredictorHorizon (V * Q) uPast uFut yPast =
      subspacePredictorHorizon V uPast uFut yPast := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hQ)
  rw [subspacePredictorHorizon_def, subspacePredictorHorizon_def, yfBlock_mul,
    predictorRegMatrix_mul, pinv_mul_orthogonal _ hQ,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (yfBlock V) Q,
    ← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul, ← Matrix.mulVec_mulVec]

end PredictorDefs

/-- Subspace invariance: any two Stiefel bases spanning the same column subspace define the same
subspace predictor. -/
theorem subspacePredictorHorizon_eq_of_span_eq {T_ini T_f m n r : ℕ}
    {U V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hspan : Submodule.span ℝ (Set.range fun j : Fin r ↦
        (WithLp.toLp 2 (fun i ↦ U i j) :
          EuclideanSpace ℝ (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)))) =
      Submodule.span ℝ (Set.range fun j : Fin r ↦
        (WithLp.toLp 2 (fun i ↦ V i j) :
          EuclideanSpace ℝ (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)))))
    (uPast : Fin (T_ini * m) → ℝ) (uFut : Fin (T_f * m) → ℝ)
    (yPast : Fin (T_ini * n) → ℝ) :
    subspacePredictorHorizon U uPast uFut yPast =
      subspacePredictorHorizon V uPast uFut yPast := by
  obtain ⟨Q, hQ, rfl⟩ := exists_orthogonal_of_orthonormal_span_eq hU hV hspan
  exact (subspacePredictorHorizon_mul_orthogonal U hQ uPast uFut yPast).symm

section PredictorExact
variable {T_ini T_f m n r : ℕ}
  (V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ)

/-- Least-squares optimality of the subspace predictor coordinate vector
`g = [V_p; V_f; Y_p]^† [u_p; u_f; y_p]`, plus minimum Euclidean norm uniqueness. -/
theorem subspacePredictor_isLeastSquaresSol (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) :
    let b : EuclideanSpace ℝ (Fin (T_ini * m + T_f * m + T_ini * n)) :=
      WithLp.toLp 2 (Fin.append (Fin.append uPast uFut) yPast)
    let g : EuclideanSpace ℝ (Fin r) :=
      WithLp.toLp 2 ((predictorRegMatrix V).pinv *ᵥ b.ofLp)
    (predictorRegMatrix V).IsLeastSquaresSol b g ∧ ∀ y : EuclideanSpace ℝ (Fin r),
      (predictorRegMatrix V).IsLeastSquaresSol b y → ‖g‖ ≤ ‖y‖ := by
  intro b g
  change (predictorRegMatrix V).IsLeastSquaresSol b
      ((predictorRegMatrix V).pinv.toEuclideanLin b) ∧
    ∀ y : EuclideanSpace ℝ (Fin r), (predictorRegMatrix V).IsLeastSquaresSol b y →
      ‖(predictorRegMatrix V).pinv.toEuclideanLin b‖ ≤ ‖y‖
  exact ⟨Matrix.isLeastSquaresSol_pinv _ _, fun _ hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩

/-- Exact trajectory recovery: if `[u_p; u_f; y_p; y_f] ∈ im V` and
`ker [V_p; V_f; Y_p] ≤ ker Y_f`, then `subspacePredictorHorizon V u_p u_f y_p = y_f`. -/
theorem subspacePredictorHorizon_exact_of_mem_range {uPast : Fin (T_ini * m) → ℝ}
    {uFut : Fin (T_f * m) → ℝ} {yPast : Fin (T_ini * n) → ℝ} {yFut : Fin (T_f * n) → ℝ}
    (hmem : (WithLp.toLp 2 (stackIOHorizon uPast uFut yPast yFut) :
      EuclideanSpace ℝ (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n))) ∈
      LinearMap.range V.toEuclideanLin)
    (hker : LinearMap.ker (predictorRegMatrix V).mulVecLin ≤
      LinearMap.ker (yfBlock V).mulVecLin) :
    subspacePredictorHorizon V uPast uFut yPast = yFut := by
  obtain ⟨g0, hg0⟩ := hmem
  have hg_mul : V *ᵥ g0.ofLp = stackIOHorizon uPast uFut yPast yFut := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hg0
  obtain ⟨hreg, hfut⟩ := predictorRegMatrix_mulVec_of_eq hg_mul
  let R := predictorRegMatrix V
  have hdiff : R.pinv *ᵥ (R *ᵥ g0.ofLp) - g0.ofLp ∈ LinearMap.ker R.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self, sub_self]
  have hf := hker hdiff
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at hf
  rw [subspacePredictorHorizon_def, ← hreg]; exact hf.trans hfut

end PredictorExact

/-- Exact LTV prediction under observability kernel stabilization: if
`im V = ltvRestrictedBehavior sys (T_ini + T_f) t₀` and
`ker O_{[t₀, t₀ + T_ini - 1]} ≤ ker O_{[t₀, t₀ + T_ini + T_f - 1]}`, then
`subspacePredictorHorizon` recovers `y_{[t₀ + T_ini, t₀ + T_ini + T_f - 1]}` for every LTV
trajectory `(x, u, y)` of `sys`. -/
theorem subspacePredictorHorizon_exact_ltv_of_lag {st T_ini T_f m n r : ℕ}
    (sys : LTVSystem st m n)
    (V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ) (t₀ : ℕ)
    (hV : LinearMap.range V.toEuclideanLin = ltvRestrictedBehavior sys (T_ini + T_f) t₀)
    (hlag : LinearMap.ker (ltvObsMatrix sys T_ini t₀).mulVecLin ≤
      LinearMap.ker (ltvObsMatrix sys (T_ini + T_f) t₀).mulVecLin)
    {x : ℕ → Fin st → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin n → ℝ}
    (htraj : IsLTVTrajectory sys x u y) :
    subspacePredictorHorizon V (trajWindowLen u t₀ T_ini) (trajWindowLen u (t₀ + T_ini) T_f)
        (trajWindowLen y t₀ T_ini) = trajWindowLen y (t₀ + T_ini) T_f := by
  refine subspacePredictorHorizon_exact_of_mem_range V ?_ ?_
  · rw [stackIOHorizon_trajWindowLen, hV]
    exact trajWindowLen_mem_ltvRestrictedBehavior sys htraj (T_ini + T_f) t₀
  · intro g hg; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hg ⊢
    have hz : WithLp.toLp 2 (V *ᵥ g) ∈ ltvRestrictedBehavior sys (T_ini + T_f) t₀ := by
      rw [← hV]; exact ⟨WithLp.toLp 2 g, by ext i; simp [Matrix.toLpLin_apply]⟩
    obtain ⟨w, hw⟩ := (mem_ltvRestrictedBehavior_iff_exists_mulVec sys (T_ini + T_f) t₀ _).mp hz
    let x₀ : Fin st → ℝ := fun i ↦ w (Fin.castAdd ((T_ini + T_f) * m) i)
    let uWin : Fin ((T_ini + T_f) * m) → ℝ := fun j ↦ w (Fin.natAdd st j)
    have hVg : V *ᵥ g = Fin.append uWin (ltvObsMatrix sys (T_ini + T_f) t₀ *ᵥ x₀ +
        ltvMarkovMatrix sys (T_ini + T_f) t₀ *ᵥ uWin) := by
      rw [← hw, (Fin.append_castAdd_natAdd (f := w)).symm, ltvBehaviorMatrix_mulVec_append]
    have hrow : ∀ {k : ℕ} (f : Fin k → Fin ((T_ini + T_f) * m + (T_ini + T_f) * n))
        (i : Fin k), (V.submatrix f id *ᵥ g) i = (V *ᵥ g) (f i) := fun _ _ ↦ rfl
    have huWin : uWin = 0 := by
      ext idx
      rw [show idx = Fin.cast (Nat.add_mul T_ini T_f m).symm
          (Fin.cast (Nat.add_mul T_ini T_f m) idx) from Fin.ext rfl]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (Fin.cast (Nat.add_mul T_ini T_f m) idx)
      · have h0 := congrFun hg (Fin.castAdd (T_ini * n) (Fin.castAdd (T_f * m) i))
        rw [predictorRegMatrix_def, hrow, predictorRegRow, Fin.addCases_left, Fin.addCases_left,
          hVg] at h0; simpa [vpRow] using h0
      · have h0 := congrFun hg (Fin.castAdd (T_ini * n) (Fin.natAdd (T_ini * m) j))
        rw [predictorRegMatrix_def, hrow, predictorRegRow, Fin.addCases_left, Fin.addCases_right,
          hVg] at h0; simpa [vfRow] using h0
    have hVg_obs : V *ᵥ g = Fin.append 0 (ltvObsMatrix sys (T_ini + T_f) t₀ *ᵥ x₀) := by
      simpa [huWin, Matrix.mulVec_zero] using hVg
    have hx0_ker : x₀ ∈ LinearMap.ker (ltvObsMatrix sys T_ini t₀).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext row
      obtain ⟨⟨k, a⟩, rfl⟩ := finProdFinEquiv.surjective row
      have h0 := congrFun hg (Fin.natAdd (T_ini * m + T_f * m) (finProdFinEquiv (k, a)))
      rw [predictorRegMatrix_def, hrow, predictorRegRow, Fin.addCases_right, hVg_obs] at h0
      simp only [ypRow, Fin.append_right, show Fin.cast (Nat.add_mul T_ini T_f n).symm
        (Fin.castAdd (T_f * n) (finProdFinEquiv (k, a))) =
        finProdFinEquiv (Fin.castAdd T_f k, a) by ext; simp [finProdFinEquiv]] at h0
      simpa [Matrix.mulVec, dotProduct, ltvObsMatrix_apply, Fin.val_castAdd] using h0
    have hx0_full : ltvObsMatrix sys (T_ini + T_f) t₀ *ᵥ x₀ = 0 := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hlag hx0_ker
    ext i; rw [yfBlock_def, hrow, hVg_obs, hx0_full]; simp [yfRow]

theorem subspacePredictorFirst_exact_ltv_of_lag {st T_ini T_f m n r : ℕ}
    (sys : LTVSystem st m n)
    (V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ) (t₀ : ℕ)
    (hTf : 0 < T_f)
    (hV : LinearMap.range V.toEuclideanLin = ltvRestrictedBehavior sys (T_ini + T_f) t₀)
    (hlag : LinearMap.ker (ltvObsMatrix sys T_ini t₀).mulVecLin ≤
      LinearMap.ker (ltvObsMatrix sys (T_ini + T_f) t₀).mulVecLin)
    {x : ℕ → Fin st → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin n → ℝ}
    (htraj : IsLTVTrajectory sys x u y) :
    subspacePredictorFirst V hTf (trajWindowLen u t₀ T_ini)
        (trajWindowLen u (t₀ + T_ini) T_f) (trajWindowLen y t₀ T_ini) = y (t₀ + T_ini) := by
  funext a; rw [subspacePredictorFirst_apply,
    subspacePredictorHorizon_exact_ltv_of_lag sys V t₀ hV hlag htraj, trajWindowLen_apply]; simp

private lemma range_toEuclideanLin_eq_span_cols {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    LinearMap.range M.toEuclideanLin =
      Submodule.span ℝ (Set.range fun l : Fin k ↦ WithLp.toLp 2 (fun i ↦ M i l)) := by
  ext y; rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.ofLp, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, ?_⟩⟩ <;>
    [rw [← hx]; rw [← hc]] <;> ext i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Prefix Stiefel slice $V_{1:k} \in \mathrm{St}(p, q_k)$ consisting of the first `q k` columns
of a Stiefel representative `V`. -/
def flagPrefixStiefel {p d r : ℕ} {q : Fin d → ℕ} (V : Matrix (Fin p) (Fin r) ℝ)
    (hq_le : ∀ j : Fin d, q j ≤ r) (k : Fin d) : Matrix (Fin p) (Fin (q k)) ℝ :=
  V.submatrix id (Fin.castLE (hq_le k))
theorem flagPrefixStiefel_def {p d r : ℕ} {q : Fin d → ℕ} (V : Matrix (Fin p) (Fin r) ℝ)
    (hq_le : ∀ j : Fin d, q j ≤ r) (k : Fin d) :
    flagPrefixStiefel V hq_le k = V.submatrix id (Fin.castLE (hq_le k)) := by rfl
@[simp] theorem flagPrefixStiefel_apply {p d r : ℕ} {q : Fin d → ℕ} (V : Matrix (Fin p) (Fin r) ℝ)
    (hq_le : ∀ j : Fin d, q j ≤ r) (k : Fin d) (i : Fin p) (l : Fin (q k)) :
    flagPrefixStiefel V hq_le k i l = V i (Fin.castLE (hq_le k) l) := by rfl
theorem flagPrefixStiefel_isOrthonormalCols {p d r : ℕ} {q : Fin d → ℕ}
    {V : Matrix (Fin p) (Fin r) ℝ} (hV : V.IsOrthonormalCols)
    (hq_le : ∀ j : Fin d, q j ≤ r) (k : Fin d) :
    (flagPrefixStiefel V hq_le k).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hV ⊢; ext a b
  simpa [flagPrefixStiefel_def, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
    congrFun (congrFun hV (Fin.castLE (hq_le k) a)) (Fin.castLE (hq_le k) b)
theorem range_flagPrefixStiefel_eq_subspace {p d r : ℕ} {q : Fin d → ℕ}
    {V : Matrix (Fin p) (Fin r) ℝ} {F : Manifold.RealFlagManifold p q}
    (hrep : IsStiefelFlagRep V F) (k : Fin d) :
    LinearMap.range (flagPrefixStiefel V (isStiefelFlagRep_iff.mp hrep).2.1 k).toEuclideanLin =
      F.subspace k := by
  have h := isStiefelFlagRep_iff.mp hrep
  rw [range_toEuclideanLin_eq_span_cols, h.2.2 k (h.2.1 k)]; rfl

/-- Canonical Stiefel representative of the `k`-th subspace `F.subspace k`. -/
def flagStiefelRep {p d : ℕ} {q : Fin d → ℕ}
    (F : Manifold.RealFlagManifold p q) (k : Fin d) : Matrix (Fin p) (Fin (q k)) ℝ :=
  F.exists_orthonormalMatrix.choose.submatrix id (Fin.castLE (F.le_ambient k))
theorem flagStiefelRep_isOrthonormalCols {p d : ℕ} {q : Fin d → ℕ}
    (F : Manifold.RealFlagManifold p q) (k : Fin d) :
    (flagStiefelRep F k).IsOrthonormalCols := by
  have hU := F.exists_orthonormalMatrix.choose_spec.1
  rw [Matrix.isOrthonormalCols_iff]; ext a b
  simpa [flagStiefelRep, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
    congrFun (congrFun hU (Fin.castLE (F.le_ambient k) a)) (Fin.castLE (F.le_ambient k) b)
theorem range_flagStiefelRep_eq_subspace {p d : ℕ} {q : Fin d → ℕ}
    (F : Manifold.RealFlagManifold p q) (k : Fin d) :
    LinearMap.range (flagStiefelRep F k).toEuclideanLin = F.subspace k :=
  (F.exists_orthonormalMatrix.choose_spec.2.2 k).1.symm

section FlagPredictors
variable {T_ini T_f m n d : ℕ} {q : Fin d → ℕ}
  (F : Manifold.RealFlagManifold ((T_ini + T_f) * m + (T_ini + T_f) * n) q)

/-- Flag-based horizon subspace predictor $y^{\mathrm{pred}}(F_k)$, independent of the choice of
Stiefel representative of `F`. -/
def flagSubspacePredictorHorizon (k : Fin d) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) : Fin (T_f * n) → ℝ :=
  subspacePredictorHorizon (flagStiefelRep F k) uPast uFut yPast
theorem flagSubspacePredictorHorizon_def (k : Fin d) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) :
    flagSubspacePredictorHorizon F k uPast uFut yPast =
      subspacePredictorHorizon (flagStiefelRep F k) uPast uFut yPast := by rfl

/-- Flag-based 1-step subspace predictor $\hat{y}_t(k) = y_t^{\mathrm{pred}}(F_k)$,
invariant across all Stiefel representatives of `F`. -/
def flagSubspacePredictor (hTf : 0 < T_f) (k : Fin d) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) : Fin n → ℝ :=
  subspacePredictorFirst (flagStiefelRep F k) hTf uPast uFut yPast
theorem flagSubspacePredictor_def (hTf : 0 < T_f) (k : Fin d) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) :
    flagSubspacePredictor F hTf k uPast uFut yPast =
      subspacePredictorFirst (flagStiefelRep F k) hTf uPast uFut yPast := by rfl

/-- Uniform ensemble predictor $\hat{y}_t = \frac{1}{d} \sum_{k=1}^d \hat{y}_t(k)$
(`v2/paper_v2.tex`, line 483). -/
def ensembleSubspacePredictor (hTf : 0 < T_f) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) : Fin n → ℝ :=
  (1 / (d : ℝ)) • ∑ k : Fin d, flagSubspacePredictor F hTf k uPast uFut yPast
theorem ensembleSubspacePredictor_def (hTf : 0 < T_f) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) :
    ensembleSubspacePredictor F hTf uPast uFut yPast =
      (1 / (d : ℝ)) • ∑ k : Fin d, flagSubspacePredictor F hTf k uPast uFut yPast := by rfl
@[simp] theorem ensembleSubspacePredictor_apply (hTf : 0 < T_f) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) (a : Fin n) :
    ensembleSubspacePredictor F hTf uPast uFut yPast a =
      (1 / (d : ℝ)) * ∑ k : Fin d, flagSubspacePredictor F hTf k uPast uFut yPast a := by
  simp [ensembleSubspacePredictor_def, smul_eq_mul]

theorem ensembleSubspacePredictor_eq_of_forall_eq (hd : 0 < d) (hTf : 0 < T_f)
    (uPast : Fin (T_ini * m) → ℝ) (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ)
    {yPred : Fin n → ℝ}
    (heq : ∀ k : Fin d, flagSubspacePredictor F hTf k uPast uFut yPast = yPred) :
    ensembleSubspacePredictor F hTf uPast uFut yPast = yPred := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  funext a; simp only [ensembleSubspacePredictor_apply, heq, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]; field_simp [hd0]

end FlagPredictors

/-- Invariance across Stiefel representatives: for any `IsStiefelFlagRep V F`,
`subspacePredictorHorizon` on `flagPrefixStiefel V _ k` equals `flagSubspacePredictorHorizon F k`.
-/
theorem flagSubspacePredictorHorizon_eq_of_rep {T_ini T_f m n d r : ℕ} {q : Fin d → ℕ}
    {F : Manifold.RealFlagManifold ((T_ini + T_f) * m + (T_ini + T_f) * n) q}
    {V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ}
    (hrep : IsStiefelFlagRep V F) (k : Fin d) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) :
    flagSubspacePredictorHorizon F k uPast uFut yPast =
      subspacePredictorHorizon (flagPrefixStiefel V (isStiefelFlagRep_iff.mp hrep).2.1 k)
        uPast uFut yPast := by
  have h := isStiefelFlagRep_iff.mp hrep
  rw [flagSubspacePredictorHorizon_def]
  refine subspacePredictorHorizon_eq_of_span_eq (flagStiefelRep_isOrthonormalCols F k)
    (flagPrefixStiefel_isOrthonormalCols h.1 h.2.1 k) ?_ uPast uFut yPast
  rw [← range_toEuclideanLin_eq_span_cols, ← range_toEuclideanLin_eq_span_cols,
    range_flagStiefelRep_eq_subspace F k, range_flagPrefixStiefel_eq_subspace hrep k]

theorem flagSubspacePredictor_eq_of_rep {T_ini T_f m n d r : ℕ} {q : Fin d → ℕ}
    {F : Manifold.RealFlagManifold ((T_ini + T_f) * m + (T_ini + T_f) * n) q}
    {V : Matrix (Fin ((T_ini + T_f) * m + (T_ini + T_f) * n)) (Fin r) ℝ}
    (hrep : IsStiefelFlagRep V F) (hTf : 0 < T_f) (k : Fin d) (uPast : Fin (T_ini * m) → ℝ)
    (uFut : Fin (T_f * m) → ℝ) (yPast : Fin (T_ini * n) → ℝ) :
    flagSubspacePredictor F hTf k uPast uFut yPast =
      subspacePredictorFirst (flagPrefixStiefel V (isStiefelFlagRep_iff.mp hrep).2.1 k)
        hTf uPast uFut yPast := by
  funext a; simp only [flagSubspacePredictor_def, subspacePredictorFirst_apply]
  exact congrFun (flagSubspacePredictorHorizon_eq_of_rep hrep k uPast uFut yPast)
    (finProdFinEquiv (⟨0, hTf⟩, a))

theorem ensembleSubspacePredictor_singleton {T_ini T_f m n : ℕ} {q : Fin 1 → ℕ}
    (F : Manifold.RealFlagManifold ((T_ini + T_f) * m + (T_ini + T_f) * n) q)
    (hTf : 0 < T_f) (uPast : Fin (T_ini * m) → ℝ) (uFut : Fin (T_f * m) → ℝ)
    (yPast : Fin (T_ini * n) → ℝ) :
    ensembleSubspacePredictor F hTf uPast uFut yPast =
      flagSubspacePredictor F hTf 0 uPast uFut yPast := by
  simp [ensembleSubspacePredictor_def]

/-- Noise-to-signal ratio $\sigma_t = \|\eta_t\|_2 / \|y_t\|_2$ (`v2/paper_v2.tex`, line 345). -/
def noiseToSignalRatio {n : ℕ} (y η : ℕ → Fin n → ℝ) (t : ℕ) : ℝ :=
  ‖(WithLp.toLp 2 (η t) : EuclideanSpace ℝ (Fin n))‖ /
    ‖(WithLp.toLp 2 (y t) : EuclideanSpace ℝ (Fin n))‖
theorem noiseToSignalRatio_def {n : ℕ} (y η : ℕ → Fin n → ℝ) (t : ℕ) :
    noiseToSignalRatio y η t = ‖(WithLp.toLp 2 (η t) : EuclideanSpace ℝ (Fin n))‖ /
      ‖(WithLp.toLp 2 (y t) : EuclideanSpace ℝ (Fin n))‖ := by rfl
theorem noiseToSignalRatio_nonneg {n : ℕ} (y η : ℕ → Fin n → ℝ) (t : ℕ) :
    0 ≤ noiseToSignalRatio y η t := div_nonneg (norm_nonneg _) (norm_nonneg _)
theorem noiseToSignalRatio_eq_const {n : ℕ} {y η : ℕ → Fin n → ℝ} {t : ℕ} {σ : ℝ}
    (hy : y t ≠ 0) (hnorm : ‖(WithLp.toLp 2 (η t) : EuclideanSpace ℝ (Fin n))‖ =
      σ * ‖(WithLp.toLp 2 (y t) : EuclideanSpace ℝ (Fin n))‖) :
    noiseToSignalRatio y η t = σ := by
  have hy_norm : ‖(WithLp.toLp 2 (y t) : EuclideanSpace ℝ (Fin n))‖ ≠ 0 :=
    fun h0 ↦ hy (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
  rw [noiseToSignalRatio_def, hnorm, mul_div_cancel_right₀ _ hy_norm]

/-- Cumulative prediction error
$\sum_{t=0}^{T_{\mathrm{sim}} - T_{\mathrm{f}} - 1} \|y_t - \hat{y}_t\|_2^2$
(`v2/paper_v2.tex`, line 405). -/
def cumulativePredictionError {n : ℕ} (T_sim T_f : ℕ) (y yHat : ℕ → Fin n → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (T_sim - T_f),
    ‖(WithLp.toLp 2 (y t - yHat t) : EuclideanSpace ℝ (Fin n))‖ ^ 2
theorem cumulativePredictionError_def {n : ℕ} (T_sim T_f : ℕ) (y yHat : ℕ → Fin n → ℝ) :
    cumulativePredictionError T_sim T_f y yHat = ∑ t ∈ Finset.range (T_sim - T_f),
      ‖(WithLp.toLp 2 (y t - yHat t) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by rfl
theorem cumulativePredictionError_nonneg {n : ℕ} (T_sim T_f : ℕ) (y yHat : ℕ → Fin n → ℝ) :
    0 ≤ cumulativePredictionError T_sim T_f y yHat := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem cumulativePredictionError_eq_sum_sq {n : ℕ} (T_sim T_f : ℕ) (y yHat : ℕ → Fin n → ℝ) :
    cumulativePredictionError T_sim T_f y yHat =
      ∑ t ∈ Finset.range (T_sim - T_f), ∑ i : Fin n, (y t i - yHat t i) ^ 2 := by
  rw [cumulativePredictionError_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- **Jensen / Cauchy–Schwarz bound for uniform ensemble prediction**: for `0 < d`, the
cumulative prediction error of the averaged prediction `1/d ∑_k yHat k` is at most the average
of the individual cumulative prediction errors. -/
theorem cumulativePredictionError_ensemble_le {n d : ℕ} (hd : 0 < d) (T_sim T_f : ℕ)
    (y : ℕ → Fin n → ℝ) (yHat : Fin d → ℕ → Fin n → ℝ) :
    cumulativePredictionError T_sim T_f y (fun t ↦ (1 / (d : ℝ)) • ∑ k : Fin d, yHat k t) ≤
      (1 / (d : ℝ)) * ∑ k : Fin d, cumulativePredictionError T_sim T_f y (yHat k) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [cumulativePredictionError_eq_sum_sq, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff : y t i - ((1 / (d : ℝ)) • ∑ k : Fin d, yHat k t) i =
      (1 / (d : ℝ)) * ∑ k : Fin d, (y t i - yHat k t i) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hd0]
  rw [hdiff, mul_pow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k : Fin d ↦ y t i - yHat k t i)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  calc (1 / (d : ℝ)) ^ 2 * (∑ k : Fin d, (y t i - yHat k t i)) ^ 2
      ≤ (1 / (d : ℝ)) ^ 2 * ((d : ℝ) * ∑ k : Fin d, (y t i - yHat k t i) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ∑ k : Fin d, (1 / (d : ℝ)) * (y t i - yHat k t i) ^ 2 := by
        rw [← Finset.mul_sum]; field_simp [hd0]

/-- Valid partial flag profile `(8, ..., 15)` on `ℝ^16` (`v2/paper_v2.tex`, line 471). -/
def arxProfileEightToFifteen : Fin 8 → ℕ := ![8, 9, 10, 11, 12, 13, 14, 15]

/-- Valid partial flag profile `(9, 10)` on `ℝ^16` (`v2/paper_v2.tex`, line 488). -/
def arxProfileNineTen : Fin 2 → ℕ := ![9, 10]

/-- Valid partial flag profile `(8, ..., 11)` on `ℝ^16` (`v2/paper_v2.tex`, line 543). -/
def arxProfileEightToEleven : Fin 4 → ℕ := ![8, 9, 10, 11]

theorem isValidFlagSignature_arxProfileEightToFifteen :
    IsValidFlagSignature 16 arxProfileEightToFifteen :=
  (isValidFlagSignature_iff _ _).mpr ⟨by norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [arxProfileEightToFifteen],
    fun j ↦ by fin_cases j <;> simp [arxProfileEightToFifteen]⟩
theorem isValidFlagSignature_arxProfileNineTen : IsValidFlagSignature 16 arxProfileNineTen :=
  (isValidFlagSignature_iff _ _).mpr ⟨by norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [arxProfileNineTen],
    fun j ↦ by fin_cases j <;> simp [arxProfileNineTen]⟩
theorem isValidFlagSignature_arxProfileEightToEleven :
    IsValidFlagSignature 16 arxProfileEightToEleven :=
  (isValidFlagSignature_iff _ _).mpr ⟨by norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [arxProfileEightToEleven],
    fun j ↦ by fin_cases j <;> simp [arxProfileEightToEleven]⟩

end SubspacePredictor

/-! ### 4. Switched SISO ARX System (`\eqref{eq:ARX}`) & Concrete Non-Vacuity Witness -/

section SwitchedARX

/-- Switch time $T_{\mathrm{switch}} = 100$ of the switched SISO ARX system `\eqref{eq:ARX}`. -/
def arxSwitchTime : ℕ := 100
theorem arxSwitchTime_def : arxSwitchTime = 100 := by rfl

/-- Pre-switch ARX update $y_t = 0.3 y_{t-1} - 0.02 y_{t-2} + 0.6 u_{t-1} + 0.2 u_{t-2}$. -/
def arxMode1Step (y1 y2 u1 u2 : ℝ) : ℝ :=
  (3 / 10 : ℝ) * y1 - (1 / 50 : ℝ) * y2 + (3 / 5 : ℝ) * u1 + (1 / 5 : ℝ) * u2
theorem arxMode1Step_def (y1 y2 u1 u2 : ℝ) : arxMode1Step y1 y2 u1 u2 =
    (3 / 10 : ℝ) * y1 - (1 / 50 : ℝ) * y2 + (3 / 5 : ℝ) * u1 + (1 / 5 : ℝ) * u2 := by rfl

/-- Post-switch ARX update
$y_t = 1.5 y_{t-1} - 0.74 y_{t-2} + 0.12 y_{t-3} + 0.6 u_{t-1} + 0.2 u_{t-2} + 0.05 u_{t-3}$. -/
def arxMode2Step (y1 y2 y3 u1 u2 u3 : ℝ) : ℝ :=
  (3 / 2 : ℝ) * y1 - (37 / 50 : ℝ) * y2 + (3 / 25 : ℝ) * y3 +
    (3 / 5 : ℝ) * u1 + (1 / 5 : ℝ) * u2 + (1 / 20 : ℝ) * u3
theorem arxMode2Step_def (y1 y2 y3 u1 u2 u3 : ℝ) : arxMode2Step y1 y2 y3 u1 u2 u3 =
    (3 / 2 : ℝ) * y1 - (37 / 50 : ℝ) * y2 + (3 / 25 : ℝ) * y3 +
      (3 / 5 : ℝ) * u1 + (1 / 5 : ℝ) * u2 + (1 / 20 : ℝ) * u3 := by rfl

/-- Switched SISO ARX recurrence `\eqref{eq:ARX}` switching at `arxSwitchTime = 100`. -/
def switchedARXStep (t : ℕ) (y1 y2 y3 u1 u2 u3 : ℝ) : ℝ :=
  if t < arxSwitchTime then arxMode1Step y1 y2 u1 u2 else arxMode2Step y1 y2 y3 u1 u2 u3
theorem switchedARXStep_def (t : ℕ) (y1 y2 y3 u1 u2 u3 : ℝ) :
    switchedARXStep t y1 y2 y3 u1 u2 u3 =
      if t < arxSwitchTime then arxMode1Step y1 y2 u1 u2
      else arxMode2Step y1 y2 y3 u1 u2 u3 := by rfl

private def arxMode1A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of
  ![![3 / 10, -1 / 50, 0, 3 / 5, 1 / 5, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0]]
private def arxMode2A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of
  ![![3 / 2, -37 / 50, 3 / 25, 3 / 5, 1 / 5, 1 / 20], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0]]
private def arxB : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![0], ![1], ![0], ![0]]
private def arxMode1C : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of ![![3 / 10, -1 / 50, 0, 3 / 5, 1 / 5, 0]]
private def arxMode2C : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of ![![3 / 2, -37 / 50, 3 / 25, 3 / 5, 1 / 5, 1 / 20]]

/-- State-space LTV realization (`st = 6`, `m = 1`, `n = 1`) of the switched SISO ARX system
`\eqref{eq:ARX}` with state `x(t) = (y_{t-1}, y_{t-2}, y_{t-3}, u_{t-1}, u_{t-2}, u_{t-3})`. -/
def switchedARXSystem : LTVSystem 6 1 1 where
  A t := if t < arxSwitchTime then arxMode1A else arxMode2A
  B _ := arxB
  C t := if t < arxSwitchTime then arxMode1C else arxMode2C
  D _ := 0

private lemma switchedARXSystem_A_lt {t : ℕ} (ht : t < 100) :
    switchedARXSystem.A t = arxMode1A := by simp [switchedARXSystem, arxSwitchTime_def, ht]
private lemma switchedARXSystem_A_ge {t : ℕ} (ht : 100 ≤ t) : switchedARXSystem.A t = arxMode2A :=
  by simp [switchedARXSystem, arxSwitchTime_def, not_lt_of_ge ht]
private lemma switchedARXSystem_C_lt {t : ℕ} (ht : t < 100) :
    switchedARXSystem.C t = arxMode1C := by simp [switchedARXSystem, arxSwitchTime_def, ht]
private lemma switchedARXSystem_C_ge {t : ℕ} (ht : 100 ≤ t) : switchedARXSystem.C t = arxMode2C :=
  by simp [switchedARXSystem, arxSwitchTime_def, not_lt_of_ge ht]
private lemma arxMode1C_mulVec (x : Fin 6 → ℝ) :
    (arxMode1C *ᵥ x) 0 = arxMode1Step (x 0) (x 1) (x 3) (x 4) := by
  simp [arxMode1C, arxMode1Step_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]; ring
private lemma arxMode2C_mulVec (x : Fin 6 → ℝ) :
    (arxMode2C *ᵥ x) 0 = arxMode2Step (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [arxMode2C, arxMode2Step_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]; ring
private lemma arxMode1A_mulVec_add_arxB (x : Fin 6 → ℝ) (u : Fin 1 → ℝ) :
    arxMode1A *ᵥ x + arxB *ᵥ u =
      ![arxMode1Step (x 0) (x 1) (x 3) (x 4), x 0, x 1, u 0, x 3, x 4] := by
  ext k; fin_cases k <;>
    simp [arxMode1A, arxB, arxMode1Step_def, dotProduct, Fin.sum_univ_six]; ring
private lemma arxMode2A_mulVec_add_arxB (x : Fin 6 → ℝ) (u : Fin 1 → ℝ) :
    arxMode2A *ᵥ x + arxB *ᵥ u =
      ![arxMode2Step (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), x 0, x 1, u 0, x 3, x 4] := by
  ext k; fin_cases k <;>
    simp [arxMode2A, arxB, arxMode2Step_def, dotProduct, Fin.sum_univ_six]; ring
private lemma switchedARX_C_mulVec (t : ℕ) (x : Fin 6 → ℝ) :
    (switchedARXSystem.C t *ᵥ x) 0 =
      switchedARXStep t (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  by_cases ht : t < arxSwitchTime <;>
    simp [switchedARXSystem, switchedARXStep_def, ht, arxMode1C_mulVec, arxMode2C_mulVec]
private lemma switchedARX_A_mulVec_add_B (t : ℕ) (x : Fin 6 → ℝ) (u : Fin 1 → ℝ) :
    switchedARXSystem.A t *ᵥ x + switchedARXSystem.B t *ᵥ u =
      ![switchedARXStep t (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), x 0, x 1, u 0, x 3, x 4] := by
  by_cases ht : t < arxSwitchTime
  · simpa [switchedARXSystem, switchedARXStep_def, ht] using arxMode1A_mulVec_add_arxB x u
  · simpa [switchedARXSystem, switchedARXStep_def, ht] using arxMode2A_mulVec_add_arxB x u

/-- Exact trajectory equivalence between `IsLTVTrajectory switchedARXSystem x u y` and the
shifted ARX recurrence `\eqref{eq:ARX}` for all `t : ℕ`. -/
theorem isLTVTrajectory_switchedARXSystem_iff (x : ℕ → Fin 6 → ℝ) (u y : ℕ → Fin 1 → ℝ) :
    IsLTVTrajectory switchedARXSystem x u y ↔
      ∀ t : ℕ, y t 0 = switchedARXStep t (x t 0) (x t 1) (x t 2) (x t 3) (x t 4) (x t 5) ∧
        x (t + 1) = ![y t 0, x t 0, x t 1, u t 0, x t 3, x t 4] := by
  rw [isLTVTrajectory_iff]; constructor
  · rintro ⟨hx, hy⟩ t
    have hyt : y t 0 = switchedARXStep t (x t 0) (x t 1) (x t 2) (x t 3) (x t 4) (x t 5) := by
      simpa [show switchedARXSystem.D t = 0 from rfl, switchedARX_C_mulVec] using
        congrFun (hy t) 0
    exact ⟨hyt, by rw [hx t, hyt, switchedARX_A_mulVec_add_B]⟩
  · intro h; refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨hyt, hxt⟩ := h t; rw [hxt, hyt, switchedARX_A_mulVec_add_B]
    · obtain ⟨hyt, _⟩ := h t; ext a; rw [Subsingleton.elim a 0, hyt]
      simpa [show switchedARXSystem.D t = 0 from rfl] using (switchedARX_C_mulVec t (x t)).symm

/-- Any `ℤ`-indexed input–output trajectory satisfying `\eqref{eq:ARX}` for all `t : ℕ` yields
an `IsLTVTrajectory` of `switchedARXSystem`. -/
theorem isLTVTrajectory_switchedARXSystem {u y : ℤ → ℝ}
    (hrec : ∀ t : ℕ, y t = switchedARXStep t (y (t - 1)) (y (t - 2)) (y (t - 3))
      (u (t - 1)) (u (t - 2)) (u (t - 3))) :
    IsLTVTrajectory switchedARXSystem
      (fun t : ℕ ↦ ![y (t - 1), y (t - 2), y (t - 3), u (t - 1), u (t - 2), u (t - 3)])
      (fun t _ ↦ u t) (fun t _ ↦ y t) := by
  rw [isLTVTrajectory_switchedARXSystem_iff]
  intro t; refine ⟨by simpa using hrec t, ?_⟩; ext k; fin_cases k <;> simp <;> ring_nf

/-- For every `IsLTVTrajectory switchedARXSystem x u y` and `3 ≤ t`, `y t 0` satisfies the exact
ARX recurrence `\eqref{eq:ARX}` directly in terms of lagged `(y, u)`. -/
theorem switchedARXSystem_recurrence_of_ge_three {x : ℕ → Fin 6 → ℝ} {u y : ℕ → Fin 1 → ℝ}
    (htraj : IsLTVTrajectory switchedARXSystem x u y) {t : ℕ} (ht : 3 ≤ t) :
    y t 0 = switchedARXStep t (y (t - 1) 0) (y (t - 2) 0) (y (t - 3) 0)
      (u (t - 1) 0) (u (t - 2) 0) (u (t - 3) 0) := by
  have h := (isLTVTrajectory_switchedARXSystem_iff x u y).mp htraj
  have h1 := (h (t - 1)).2; have h2 := (h (t - 2)).2; have h3 := (h (t - 3)).2
  rw [← show t = t - 1 + 1 by omega] at h1; rw [← show t - 1 = t - 2 + 1 by omega] at h2
  rw [← show t - 2 = t - 3 + 1 by omega] at h3; simpa [h1, h2, h3] using (h t).1

private lemma arxMode1_char_step : arxMode1C * arxMode1A ^ 2 =
    (3 / 10 : ℝ) • (arxMode1C * arxMode1A) - (1 / 50 : ℝ) • arxMode1C := by
  ext i j; fin_cases i; fin_cases j <;>
    simp [arxMode1C, arxMode1A, pow_two, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
private lemma arxMode1_char_rec (k : ℕ) : arxMode1C * arxMode1A ^ (k + 2) =
    (3 / 10 : ℝ) • (arxMode1C * arxMode1A ^ (k + 1)) -
      (1 / 50 : ℝ) • (arxMode1C * arxMode1A ^ k) := by
  rw [show k + 2 = 2 + k by omega, pow_add, ← Matrix.mul_assoc, arxMode1_char_step,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc arxMode1C, ← pow_succ']
private lemma arxMode2_char_step : arxMode2C * arxMode2A ^ 3 =
    (3 / 2 : ℝ) • (arxMode2C * arxMode2A ^ 2) -
      (37 / 50 : ℝ) • (arxMode2C * arxMode2A) + (3 / 25 : ℝ) • arxMode2C := by
  ext i j; fin_cases i; fin_cases j <;>
    simp [arxMode2C, arxMode2A, pow_succ, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
private lemma arxMode2_char_rec (k : ℕ) : arxMode2C * arxMode2A ^ (k + 3) =
    (3 / 2 : ℝ) • (arxMode2C * arxMode2A ^ (k + 2)) -
      (37 / 50 : ℝ) • (arxMode2C * arxMode2A ^ (k + 1)) +
      (3 / 25 : ℝ) • (arxMode2C * arxMode2A ^ k) := by
  rw [show k + 3 = 3 + k by omega, pow_add, ← Matrix.mul_assoc, arxMode2_char_step,
    Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc arxMode2C, Matrix.mul_assoc arxMode2C, ← pow_add arxMode2A 2 k,
    ← pow_succ' arxMode2A k]; simp only [Nat.add_comm 2 k]
private lemma arxMode1_obs_ker_all {x : Fin 6 → ℝ}
    (h0 : arxMode1C *ᵥ x = 0) (h1 : (arxMode1C * arxMode1A) *ᵥ x = 0) :
    ∀ k : ℕ, (arxMode1C * arxMode1A ^ k) *ᵥ x = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih => match k with
    | 0 => simpa using h0 | 1 => simpa using h1
    | k + 2 => rw [arxMode1_char_rec k, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        ih (k + 1) (by omega), ih k (by omega)]; simp
private lemma arxMode2_obs_ker_all {x : Fin 6 → ℝ} (h0 : arxMode2C *ᵥ x = 0)
    (h1 : (arxMode2C * arxMode2A) *ᵥ x = 0) (h2 : (arxMode2C * arxMode2A ^ 2) *ᵥ x = 0) :
    ∀ k : ℕ, (arxMode2C * arxMode2A ^ k) *ᵥ x = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih => match k with
    | 0 => simpa using h0 | 1 => simpa using h1 | 2 => simpa using h2
    | k + 3 => rw [arxMode2_char_rec k, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, ih (k + 2) (by omega), ih (k + 1) (by omega),
        ih k (by omega)]; simp
private lemma ltvObsMatrix_switchedARX_pre {L t₀ : ℕ} (ht : t₀ + L ≤ 100) :
    ltvObsMatrix switchedARXSystem L t₀ =
      (Matrix.observabilityMatrixUpTo arxMode1A arxMode1C L).reindex finProdFinEquiv
        (Equiv.refl _) :=
  ltvObsMatrix_eq_reindex_observabilityMatrixUpTo switchedARXSystem arxMode1A arxMode1C
    (fun _ hk ↦ switchedARXSystem_A_lt (by omega)) (fun _ hk ↦ switchedARXSystem_C_lt (by omega))
private lemma ltvObsMatrix_switchedARX_post {L t₀ : ℕ} (ht : 100 ≤ t₀) :
    ltvObsMatrix switchedARXSystem L t₀ =
      (Matrix.observabilityMatrixUpTo arxMode2A arxMode2C L).reindex finProdFinEquiv
        (Equiv.refl _) :=
  ltvObsMatrix_eq_reindex_observabilityMatrixUpTo switchedARXSystem arxMode2A arxMode2C
    (fun _ _ ↦ switchedARXSystem_A_ge (by omega)) (fun _ _ ↦ switchedARXSystem_C_ge (by omega))

private lemma ker_obs_arxMode1_eq_two {L : ℕ} (hL : 2 ≤ L) :
    LinearMap.ker (Matrix.observabilityMatrixUpTo arxMode1A arxMode1C L).mulVecLin =
      LinearMap.ker (Matrix.observabilityMatrixUpTo arxMode1A arxMode1C 2).mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff,
    Matrix.observabilityMatrixUpTo_mulVec_apply]
  refine ⟨fun h ⟨i, a⟩ ↦ h (⟨i.1, lt_of_lt_of_le i.isLt hL⟩, a), fun h ⟨i, a⟩ ↦ ?_⟩
  rw [Subsingleton.elim a 0]
  have hc : ∀ (k : Fin 2), (arxMode1C * arxMode1A ^ k.1) *ᵥ x = 0 := fun k ↦ by
    ext r; rw [Subsingleton.elim r 0]; simpa using h (k, 0)
  exact congrFun (arxMode1_obs_ker_all (by simpa using hc ⟨0, by decide⟩)
    (by simpa using hc ⟨1, by decide⟩) i.1) 0

private lemma ker_obs_arxMode2_eq_three {L : ℕ} (hL : 3 ≤ L) :
    LinearMap.ker (Matrix.observabilityMatrixUpTo arxMode2A arxMode2C L).mulVecLin =
      LinearMap.ker (Matrix.observabilityMatrixUpTo arxMode2A arxMode2C 3).mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff,
    Matrix.observabilityMatrixUpTo_mulVec_apply]
  refine ⟨fun h ⟨i, a⟩ ↦ h (⟨i.1, lt_of_lt_of_le i.isLt hL⟩, a), fun h ⟨i, a⟩ ↦ ?_⟩
  rw [Subsingleton.elim a 0]
  have hc : ∀ (k : Fin 3), (arxMode2C * arxMode2A ^ k.1) *ᵥ x = 0 := fun k ↦ by
    ext r; rw [Subsingleton.elim r 0]; simpa using h (k, 0)
  exact congrFun (arxMode2_obs_ker_all (by simpa using hc ⟨0, by decide⟩)
    (by simpa using hc ⟨1, by decide⟩) (by simpa using hc ⟨2, by decide⟩) i.1) 0

private lemma rank_obs_arxMode1_two :
    (Matrix.observabilityMatrixUpTo arxMode1A arxMode1C 2).rank = 2 := by
  refine le_antisymm ((Matrix.rank_le_card_height
    (Matrix.observabilityMatrixUpTo arxMode1A arxMode1C 2)).trans_eq
      (by simp [Fintype.card_prod])) ?_
  have hsurj : Function.Surjective
      (Matrix.observabilityMatrixUpTo arxMode1A arxMode1C 2).mulVecLin := by
    intro b; let b0 := b ((0 : Fin 2), 0); let b1 := b ((1 : Fin 2), 0)
    let x0 : ℝ := 15 * b0 - 50 * b1; let x1 : ℝ := 175 * b0 - 750 * b1
    refine ⟨![x0, x1, 0, 0, 0, 0], ?_⟩; ext ⟨i, a⟩
    rw [Subsingleton.elim a 0, Matrix.mulVecLin_apply,
      Matrix.observabilityMatrixUpTo_mulVec_apply]
    fin_cases i
    · simp [arxMode1C, Matrix.mulVec, dotProduct, Fin.sum_univ_six, x0, x1]; ring
    · simp [arxMode1C, arxMode1A, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_six, x0, x1]; ring
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma rank_obs_arxMode2_three :
    (Matrix.observabilityMatrixUpTo arxMode2A arxMode2C 3).rank = 3 := by
  refine le_antisymm ((Matrix.rank_le_card_height
    (Matrix.observabilityMatrixUpTo arxMode2A arxMode2C 3)).trans_eq
      (by simp [Fintype.card_prod])) ?_
  have hsurj : Function.Surjective
      (Matrix.observabilityMatrixUpTo arxMode2A arxMode2C 3).mulVecLin := by
    intro b; let b0 := b ((0 : Fin 3), 0); let b1 := b ((1 : Fin 3), 0)
    let b2 := b ((2 : Fin 3), 0)
    let x0 : ℝ := (25 / 3 : ℝ) * (b2 - (3 / 2 : ℝ) * b1 + (37 / 50 : ℝ) * b0)
    let x1 : ℝ := (25 / 3 : ℝ) * (b1 - (3 / 2 : ℝ) * b0 + (37 / 50 : ℝ) * x0)
    let x2 : ℝ := (25 / 3 : ℝ) * (b0 - (3 / 2 : ℝ) * x0 + (37 / 50 : ℝ) * x1)
    refine ⟨![x0, x1, x2, 0, 0, 0], ?_⟩; ext ⟨i, a⟩
    rw [Subsingleton.elim a 0, Matrix.mulVecLin_apply,
      Matrix.observabilityMatrixUpTo_mulVec_apply]
    fin_cases i
    · simp [arxMode2C, Matrix.mulVec, dotProduct, Fin.sum_univ_six, x0, x1, x2]; ring
    · simp [arxMode2C, arxMode2A, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_six, x0, x1, x2]; ring
    · simp [arxMode2C, arxMode2A, pow_two, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_six, x0, x1, x2]; ring
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma rank_eq_of_ker_eq {m₁ m₂ n : Type*} [Fintype n] (A : Matrix m₁ n ℝ)
    (B : Matrix m₂ n ℝ) (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin) :
    A.rank = B.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [← Matrix.rank] at h1 h2; rw [hker] at h1; omega

/-- Pre-switch observability rank (`rank = 2`) for any horizon `2 ≤ L` with `t₀ + L ≤ 100`. -/
theorem rank_ltvObsMatrix_switchedARXSystem_pre {L t₀ : ℕ} (ht : t₀ + L ≤ 100) (hL : 2 ≤ L) :
    (ltvObsMatrix switchedARXSystem L t₀).rank = 2 := by
  rw [ltvObsMatrix_switchedARX_pre ht, Matrix.rank_reindex,
    rank_eq_of_ker_eq _ _ (ker_obs_arxMode1_eq_two hL), rank_obs_arxMode1_two]
/-- Pre-switch restricted behavior dimension (`dim = L + 2`) for `2 ≤ L`, `t₀ + L ≤ 100`. -/
theorem finrank_ltvRestrictedBehavior_switchedARXSystem_pre {L t₀ : ℕ}
    (ht : t₀ + L ≤ 100) (hL : 2 ≤ L) :
    Module.finrank ℝ (ltvRestrictedBehavior switchedARXSystem L t₀) = L + 2 := by
  rw [finrank_ltvRestrictedBehavior, rank_ltvObsMatrix_switchedARXSystem_pre ht hL, mul_one]
/-- At `L = 8` (`T_ini = 4, T_f = 4`), the pre-switch restricted behavior has dimension `10`. -/
theorem finrank_ltvRestrictedBehavior_switchedARXSystem_pre_eight {t₀ : ℕ} (ht : t₀ + 8 ≤ 100) :
    Module.finrank ℝ (ltvRestrictedBehavior switchedARXSystem 8 t₀) = 10 :=
  finrank_ltvRestrictedBehavior_switchedARXSystem_pre ht (by norm_num)
/-- Post-switch observability rank (`rank = 3`) for any horizon `3 ≤ L` with `100 ≤ t₀`. -/
theorem rank_ltvObsMatrix_switchedARXSystem_post {L t₀ : ℕ} (ht : 100 ≤ t₀) (hL : 3 ≤ L) :
    (ltvObsMatrix switchedARXSystem L t₀).rank = 3 := by
  rw [ltvObsMatrix_switchedARX_post ht, Matrix.rank_reindex,
    rank_eq_of_ker_eq _ _ (ker_obs_arxMode2_eq_three hL), rank_obs_arxMode2_three]
/-- Post-switch restricted behavior dimension (`dim = L + 3`) for `3 ≤ L`, `100 ≤ t₀`. -/
theorem finrank_ltvRestrictedBehavior_switchedARXSystem_post {L t₀ : ℕ}
    (ht : 100 ≤ t₀) (hL : 3 ≤ L) :
    Module.finrank ℝ (ltvRestrictedBehavior switchedARXSystem L t₀) = L + 3 := by
  rw [finrank_ltvRestrictedBehavior, rank_ltvObsMatrix_switchedARXSystem_post ht hL, mul_one]
/-- At `L = 8` (`T_ini = 4, T_f = 4`), the post-switch restricted behavior has dimension `11`. -/
theorem finrank_ltvRestrictedBehavior_switchedARXSystem_post_eight {t₀ : ℕ} (ht : 100 ≤ t₀) :
    Module.finrank ℝ (ltvRestrictedBehavior switchedARXSystem 8 t₀) = 11 :=
  finrank_ltvRestrictedBehavior_switchedARXSystem_post ht (by norm_num)

private lemma ker_ltvObsMatrix_eq_ker_obsUpTo {st m r L t₀ : ℕ} (sys : LTVSystem st m r)
    (A₀ : Matrix (Fin st) (Fin st) ℝ) (C₀ : Matrix (Fin r) (Fin st) ℝ)
    (hobs : ltvObsMatrix sys L t₀ =
      (Matrix.observabilityMatrixUpTo A₀ C₀ L).reindex finProdFinEquiv (Equiv.refl _)) :
    LinearMap.ker (ltvObsMatrix sys L t₀).mulVecLin =
      LinearMap.ker (Matrix.observabilityMatrixUpTo A₀ C₀ L).mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hobs, funext_iff]
  refine ⟨fun h p ↦ by simpa [Matrix.mulVec, dotProduct] using h (finProdFinEquiv p),
    fun h row ↦ ?_⟩
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective row
  simpa [Matrix.mulVec, dotProduct] using h p

/-- Pre-switch observability kernel stabilization (`ker O_{T_ini} ≤ ker O_{T_ini + T_f}`). -/
theorem ker_ltvObsMatrix_switchedARXSystem_pre_le {T_ini T_f t₀ : ℕ}
    (hini : 2 ≤ T_ini) (ht : t₀ + (T_ini + T_f) ≤ 100) :
    LinearMap.ker (ltvObsMatrix switchedARXSystem T_ini t₀).mulVecLin ≤
      LinearMap.ker (ltvObsMatrix switchedARXSystem (T_ini + T_f) t₀).mulVecLin := by
  rw [ker_ltvObsMatrix_eq_ker_obsUpTo _ _ _ (ltvObsMatrix_switchedARX_pre (by omega)),
    ker_ltvObsMatrix_eq_ker_obsUpTo _ _ _ (ltvObsMatrix_switchedARX_pre ht),
    ker_obs_arxMode1_eq_two hini, ker_obs_arxMode1_eq_two (L := T_ini + T_f) (by omega)]
/-- Post-switch observability kernel stabilization (`ker O_{T_ini} ≤ ker O_{T_ini + T_f}`). -/
theorem ker_ltvObsMatrix_switchedARXSystem_post_le {T_ini T_f t₀ : ℕ}
    (hini : 3 ≤ T_ini) (ht : 100 ≤ t₀) :
    LinearMap.ker (ltvObsMatrix switchedARXSystem T_ini t₀).mulVecLin ≤
      LinearMap.ker (ltvObsMatrix switchedARXSystem (T_ini + T_f) t₀).mulVecLin := by
  rw [ker_ltvObsMatrix_eq_ker_obsUpTo _ _ _ (ltvObsMatrix_switchedARX_post ht),
    ker_ltvObsMatrix_eq_ker_obsUpTo _ _ _ (ltvObsMatrix_switchedARX_post ht),
    ker_obs_arxMode2_eq_three hini, ker_obs_arxMode2_eq_three (L := T_ini + T_f) (by omega)]
/-- Exact pre-switch behavioral prediction (`T_ini = 4, T_f = 4`, `t₀ + 8 ≤ 100`). -/
theorem switchedARXSystem_subspacePredictor_exact_pre {r t₀ : ℕ}
    (V : Matrix (Fin ((4 + 4) * 1 + (4 + 4) * 1)) (Fin r) ℝ) (ht : t₀ + 8 ≤ 100)
    (hV : LinearMap.range V.toEuclideanLin = ltvRestrictedBehavior switchedARXSystem 8 t₀)
    {x : ℕ → Fin 6 → ℝ} {u y : ℕ → Fin 1 → ℝ}
    (htraj : IsLTVTrajectory switchedARXSystem x u y) :
    subspacePredictorHorizon V (trajWindowLen u t₀ 4) (trajWindowLen u (t₀ + 4) 4)
        (trajWindowLen y t₀ 4) = trajWindowLen y (t₀ + 4) 4 :=
  subspacePredictorHorizon_exact_ltv_of_lag switchedARXSystem V t₀ hV
    (ker_ltvObsMatrix_switchedARXSystem_pre_le (by norm_num) ht) htraj
/-- Exact post-switch behavioral prediction (`T_ini = 4, T_f = 4`, `100 ≤ t₀`). -/
theorem switchedARXSystem_subspacePredictor_exact_post {r t₀ : ℕ}
    (V : Matrix (Fin ((4 + 4) * 1 + (4 + 4) * 1)) (Fin r) ℝ) (ht : 100 ≤ t₀)
    (hV : LinearMap.range V.toEuclideanLin = ltvRestrictedBehavior switchedARXSystem 8 t₀)
    {x : ℕ → Fin 6 → ℝ} {u y : ℕ → Fin 1 → ℝ}
    (htraj : IsLTVTrajectory switchedARXSystem x u y) :
    subspacePredictorHorizon V (trajWindowLen u t₀ 4) (trajWindowLen u (t₀ + 4) 4)
        (trajWindowLen y t₀ 4) = trajWindowLen y (t₀ + 4) 4 :=
  subspacePredictorHorizon_exact_ltv_of_lag switchedARXSystem V t₀ hV
    (ker_ltvObsMatrix_switchedARXSystem_post_le (by norm_num) ht) htraj
/-- No subspace of dimension `≤ 10` (in particular, no pre-switch restricted behavior) can contain
the `11`-dimensional post-switch restricted behavior of `switchedARXSystem`. -/
theorem not_switchedARX_postBehavior_le_of_finrank_le_ten
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin 16))} (hW : Module.finrank ℝ W ≤ 10)
    {t₀ : ℕ} (ht : 100 ≤ t₀) : ¬ ltvRestrictedBehavior switchedARXSystem 8 t₀ ≤ W := by
  intro hle; have := Submodule.finrank_mono hle
  rw [finrank_ltvRestrictedBehavior_switchedARXSystem_post_eight ht] at this; linarith

/-- Concrete `SubspaceTrackingProblem 16 2` with profile `![10, 11]` switching between pre-switch
(`t < 100`) and post-switch (`100 ≤ t`) horizon-8 restricted behaviors of `switchedARXSystem`. -/
def switchedARXTrackingProblem : SubspaceTrackingProblem 16 2 where
  q := ![10, 11]
  validSig := (isValidFlagSignature_iff _ _).mpr ⟨by norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun j ↦ by fin_cases j <;> simp⟩
  trueSubspace t :=
    if t < 100 then ltvRestrictedBehavior switchedARXSystem 8 0
    else ltvRestrictedBehavior switchedARXSystem 8 100
  dimInProfile t := by
    by_cases ht : t < 100
    · refine ⟨0, ?_⟩; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact finrank_ltvRestrictedBehavior_switchedARXSystem_pre_eight (t₀ := 0) (by norm_num)
    · refine ⟨1, ?_⟩; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      exact finrank_ltvRestrictedBehavior_switchedARXSystem_post_eight (t₀ := 100) le_rfl
  signal t :=
    let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let x := ltvState switchedARXSystem 0 u; let y := ltvOutput switchedARXSystem x u
    let s := if t < 100 then 0 else 100
    WithLp.toLp 2 (Fin.append (trajWindowLen u s 8) (trajWindowLen y s 8))
  noise _ := 0
  signal_mem t := by
    let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    by_cases ht : t < 100
    · simpa [ht] using trajWindowLen_mem_ltvRestrictedBehavior switchedARXSystem
        (isLTVTrajectory_ltvState switchedARXSystem 0 u) 8 0
    · simpa [ht] using trajWindowLen_mem_ltvRestrictedBehavior switchedARXSystem
        (isLTVTrajectory_ltvState switchedARXSystem 0 u) 8 100

private lemma exists_stiefel_basis_of_finrank {p r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (hW : Module.finrank ℝ W = r) :
    ∃ V : Matrix (Fin p) (Fin r) ℝ,
      V.IsOrthonormalCols ∧ LinearMap.range V.toEuclideanLin = W := by
  let G : Manifold.RealGrassmannian p r :=
    ⟨⟨W.map (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq, hW]⟩⟩
  let F := Manifold.RealFlagManifold.ofGrassmannian G
  refine ⟨flagStiefelRep F 0, flagStiefelRep_isOrthonormalCols F 0, ?_⟩
  change LinearMap.range (flagStiefelRep F 0).toEuclideanLin = W
  rw [range_flagStiefelRep_eq_subspace F 0, Manifold.RealFlagManifold.subspace_ofGrassmannian,
    Manifold.RealGrassmannian.submodule_def]
  ext z; rw [TauCeti.finiteGrassmannian.mem_toEuclidean]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ((WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).injective hxy) ▸ hy,
    fun hz ↦ ⟨z, hz, rfl⟩⟩

theorem switchedARXTrackingProblem_witness :
    Module.finrank ℝ (switchedARXTrackingProblem.trueSubspace 0) = 10 ∧
      Module.finrank ℝ (switchedARXTrackingProblem.trueSubspace 100) = 11 ∧
      switchedARXTrackingProblem.signal 0 ≠ 0 ∧
      ∃ (V_pre : Matrix (Fin ((4 + 4) * 1 + (4 + 4) * 1)) (Fin 10) ℝ)
        (V_post : Matrix (Fin ((4 + 4) * 1 + (4 + 4) * 1)) (Fin 11) ℝ),
        V_pre.IsOrthonormalCols ∧ V_post.IsOrthonormalCols ∧
        LinearMap.range V_pre.toEuclideanLin = ltvRestrictedBehavior switchedARXSystem 8 0 ∧
        LinearMap.range V_post.toEuclideanLin = ltvRestrictedBehavior switchedARXSystem 8 100 ∧
        ∀ (x : ℕ → Fin 6 → ℝ) (u y : ℕ → Fin 1 → ℝ),
          IsLTVTrajectory switchedARXSystem x u y →
          subspacePredictorHorizon V_pre (trajWindowLen u 0 4) (trajWindowLen u 4 4)
              (trajWindowLen y 0 4) = trajWindowLen y 4 4 ∧
          subspacePredictorHorizon V_post (trajWindowLen u 100 4) (trajWindowLen u 104 4)
              (trajWindowLen y 100 4) = trajWindowLen y 104 4 := by
  have h10 := finrank_ltvRestrictedBehavior_switchedARXSystem_pre_eight (t₀ := 0) (by norm_num)
  have h11 := finrank_ltvRestrictedBehavior_switchedARXSystem_post_eight (t₀ := 100) le_rfl
  have hsig : switchedARXTrackingProblem.signal 0 ≠ 0 := by
    intro h0; have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 16) ↦ z.ofLp 0) h0
    have h0eq : (0 : Fin 16) = Fin.castAdd 8 (finProdFinEquiv ((0 : Fin 8), (0 : Fin 1))) := rfl
    rw [h0eq] at hval; dsimp only [switchedARXTrackingProblem] at hval
    simp only [Fin.isValue, Nat.ofNat_pos, ↓reduceIte, PiLp.zero_apply,
      Fin.append_left, trajWindowLen_apply] at hval; norm_num at hval
  obtain ⟨V_pre, hVpre_st, hVpre_rng⟩ :=
    exists_stiefel_basis_of_finrank (ltvRestrictedBehavior switchedARXSystem 8 0) h10
  obtain ⟨V_post, hVpost_st, hVpost_rng⟩ :=
    exists_stiefel_basis_of_finrank (ltvRestrictedBehavior switchedARXSystem 8 100) h11
  have ht0 : switchedARXTrackingProblem.trueSubspace 0 =
      ltvRestrictedBehavior switchedARXSystem 8 0 := by simp [switchedARXTrackingProblem]
  have ht100 : switchedARXTrackingProblem.trueSubspace 100 =
      ltvRestrictedBehavior switchedARXSystem 8 100 := by simp [switchedARXTrackingProblem]
  refine ⟨by rw [ht0]; exact h10, by rw [ht100]; exact h11, hsig,
    V_pre, V_post, hVpre_st, hVpost_st, hVpre_rng, hVpost_rng, fun x u y htraj ↦
    ⟨switchedARXSystem_subspacePredictor_exact_pre V_pre (by norm_num) hVpre_rng htraj,
      switchedARXSystem_subspacePredictor_exact_post V_post le_rfl hVpost_rng htraj⟩⟩

end SwitchedARX

end

end Papers.arxiv_2511_06416
