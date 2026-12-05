/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar JordÃ, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2507_01167.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Parametric Benchmarks, Projection Confidence Intervals, and Non-Vacuity Witness

Formalizes the parametric and semi-parametric benchmark models and projection-based confidence
intervals of Section 4 of Inoue, Jordà, and Kuersteiner (`arXiv:2507.01167v1`), together with an
explicit strongly identified Gaussian linear instrumental-variables witness verifying joint
satisfiability of the regularity conditions under standard Lean axioms.

## Main declarations

* `linearIVMoment`, `linearIVMomentJac`, `linearIVStackedEta`, `linearIVScoreJacVec`,
  `linearIVLimitJac`, `linearIVMoment_fderiv`, `holdsJacConv_of_linearIV`,
  `holdsLambdaConv_of_linearIV`: linear instrumental-variables moment equations, exact Jacobian,
  and verification of high-level Jacobian and HAC derivative convergence under weak laws of large
  numbers.
* `localProjectionResidual`, `localProjectionMoment`, `localProjectionMomentJac`,
  `localProjectionMoment_eq_linearIV_at_zero_horizon`, `localProjectionMoment_fderiv`,
  `localProjectionPseudoResidual_sum_eq_zero`: multi-horizon local projection IV moment equations,
  specialization to linear IV at horizon `H = 0`, and exact Kronecker Jacobian.
* `projConfidenceIntervalScalar`, `projConfidenceIntervalCoord`,
  `mem_arConfidenceRegion_imp_mem_projConfidenceIntervalScalar`,
  `prob_arConfidenceRegion_le_projConfidenceIntervalScalar`,
  `projConfidenceIntervalCoord_eq_scalar`: scalar and coordinate-projected subset Anderson–Rubin
  confidence intervals and conservative coverage bounds.
* `zeroLagKernel`, `isStandardHACKernel_zeroLagKernel`,
  `exists_stronglyIdentified_linearIV_witness`: concrete non-degenerate linear IV instance (`d = 2`,
  `d_β = 1`, `d_γ = 1`) satisfying `HoldsNullMomentCond`, full column rank of `piGamma`, and
  positive-definite identity population long-run variance `ΩLim = I_2`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex`:
  * Section 4.1 (`eq:Gen_y`–`eq:lin-Omega`, `assu:Mom_W`, L926–1025): `linearIVMoment`,
    `linearIVMomentJac`, `linearIVMoment_fderiv`, `holdsJacConv_of_linearIV`,
    `holdsLambdaConv_of_linearIV`.
  * Section 4.2 (`eq:LP_q`–`eq:GMM`, L1027–1114): `localProjectionResidual`,
    `localProjectionMoment`, `localProjectionMomentJac`,
    `localProjectionMoment_eq_linearIV_at_zero_horizon`, `localProjectionMoment_fderiv`.
  * Section 4.3 (L1115–1154): `projConfidenceIntervalScalar`, `projConfidenceIntervalCoord`,
    `mem_arConfidenceRegion_imp_mem_projConfidenceIntervalScalar`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

/-! ### 1. Linear Instrumental Variables -/

section LinearIV

variable {Ω : Type*} {d d_γ : ℕ}

/-- Linear instrumental-variables moment vector
`g_{n,t}(\beta, \gamma) = (y_{n,t} - x_{n,t} \beta - w_{n,t}' \gamma) z_{n,t}` for scalar
endogenous regressor `x_{n,t}`, control vector `w_{n,t}`, and instrument vector `z_{n,t}`. -/
def linearIVMoment (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ)
    (z : ℕ → ℕ → Ω → Fin d → ℝ) (n t : ℕ) (β : Fin 1 → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    Fin d → ℝ :=
  (y n t ω - x n t ω * β 0 - w n t ω ⬝ᵥ γ) • z n t ω

theorem linearIVMoment_def (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ)
    (z : ℕ → ℕ → Ω → Fin d → ℝ) (n t : ℕ) (β : Fin 1 → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    linearIVMoment y x w z n t β γ ω = (y n t ω - x n t ω * β 0 - w n t ω ⬝ᵥ γ) • z n t ω :=
  rfl

@[simp]
theorem linearIVMoment_apply (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ)
    (z : ℕ → ℕ → Ω → Fin d → ℝ) (n t : ℕ) (β : Fin 1 → ℝ) (γ : Fin d_γ → ℝ)
    (ω : Ω) (i : Fin d) :
    linearIVMoment y x w z n t β γ ω i =
      (y n t ω - x n t ω * β 0 - w n t ω ⬝ᵥ γ) * z n t ω i :=
  rfl

/-- Exact Jacobian `g_{n,t}^\gamma(\beta, \gamma) = - z_{n,t} w_{n,t}'` of `linearIVMoment` with
respect to the nuisance parameter vector `\gamma`. -/
def linearIVMomentJac (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (n t : ℕ) : (Fin 1 → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ :=
  fun _ _ ω ↦ -Matrix.vecMulVec (z n t ω) (w n t ω)

theorem linearIVMomentJac_def (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (n t : ℕ) (β : Fin 1 → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    linearIVMomentJac w z n t β γ ω = -Matrix.vecMulVec (z n t ω) (w n t ω) :=
  rfl

@[simp]
theorem linearIVMomentJac_apply (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (n t : ℕ) (β : Fin 1 → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) (i : Fin d) (j : Fin d_γ) :
    linearIVMomentJac w z n t β γ ω i j = -(z n t ω i * w n t ω j) := by
  simp [linearIVMomentJac, Matrix.vecMulVec_apply]

/-- Smoothness (`ContDiff ℝ 2`) and coordinate Fréchet derivative of `linearIVMoment` with respect
to `\gamma`, matching the regularity and Jacobian clauses of `HoldsNullMomentCond`. -/
theorem linearIVMoment_fderiv (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ)
    (z : ℕ → ℕ → Ω → Fin d → ℝ) (n t : ℕ) (β : Fin 1 → ℝ) (ω : Ω) :
    ContDiff ℝ 2 (fun γ ↦ linearIVMoment y x w z n t β γ ω) ∧
      ∀ (γ : Fin d_γ → ℝ) (i : Fin d) (j : Fin d_γ),
        fderiv ℝ (fun γ' ↦ linearIVMoment y x w z n t β γ' ω i) γ (Pi.single j 1) =
          linearIVMomentJac w z n t β γ ω i j := by
  let L : Fin d → (Fin d_γ → ℝ) →L[ℝ] ℝ := fun i ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun γ' ↦ -(w n t ω ⬝ᵥ γ') * z n t ω i
        map_add' := fun u v ↦ by simp only [dotProduct_add]; ring
        map_smul' := fun c u ↦ by simp only [dotProduct_smul, RingHom.id_apply, smul_eq_mul]; ring }
  have hfun : ∀ i : Fin d, (fun γ' : Fin d_γ → ℝ ↦ linearIVMoment y x w z n t β γ' ω i) =
      fun γ' ↦ (y n t ω - x n t ω * β 0) * z n t ω i + L i γ' := fun i ↦ by
    ext γ'; simp only [linearIVMoment_apply, L, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]; ring
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, fun γ i j ↦ ?_⟩
  · rw [hfun i]; exact contDiff_const.add (L i).contDiff
  · rw [hfun i]
    have hfd : HasFDerivAt (fun γ' : Fin d_γ → ℝ ↦
        (y n t ω - x n t ω * β 0) * z n t ω i + L i γ') (0 + L i) γ :=
      (hasFDerivAt_const _ γ).add (L i).hasFDerivAt
    rw [zero_add] at hfd
    rw [hfd.fderiv]
    simp [L, dotProduct_single, mul_comm]

/-- Stacked basic-input vector `\eta_{n,t} = (z_{n,t}', \varepsilon_{n,t}, V_{n,x,t}, V_{n,w,t}')'`
of dimension `d + 2 + d_γ` for the linear instrumental-variables model. -/
def linearIVStackedEta (z : ℕ → ℕ → Ω → Fin d → ℝ) (ε Vx : ℕ → ℕ → Ω → ℝ)
    (Vw : ℕ → ℕ → Ω → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) : Fin (d + 2 + d_γ) → ℝ :=
  fun idx ↦
    if h₁ : idx.1 < d then z n t ω ⟨idx.1, h₁⟩
    else if _ : idx.1 = d then ε n t ω
    else if _ : idx.1 = d + 1 then Vx n t ω
    else Vw n t ω ⟨idx.1 - (d + 2), by have := idx.isLt; omega⟩

@[simp]
theorem linearIVStackedEta_z (z : ℕ → ℕ → Ω → Fin d → ℝ) (ε Vx : ℕ → ℕ → Ω → ℝ)
    (Vw : ℕ → ℕ → Ω → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) (i : Fin d) :
    linearIVStackedEta z ε Vx Vw n t ω ⟨i.1, by omega⟩ = z n t ω i := by
  simp [linearIVStackedEta, i.isLt]

@[simp]
theorem linearIVStackedEta_eps (z : ℕ → ℕ → Ω → Fin d → ℝ) (ε Vx : ℕ → ℕ → Ω → ℝ)
    (Vw : ℕ → ℕ → Ω → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) :
    linearIVStackedEta z ε Vx Vw n t ω ⟨d, by omega⟩ = ε n t ω := by
  simp [linearIVStackedEta]

@[simp]
theorem linearIVStackedEta_vw (z : ℕ → ℕ → Ω → Fin d → ℝ) (ε Vx : ℕ → ℕ → Ω → ℝ)
    (Vw : ℕ → ℕ → Ω → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) (j : Fin d_γ) :
    linearIVStackedEta z ε Vx Vw n t ω ⟨d + 2 + j.1, by omega⟩ = Vw n t ω j := by
  have h1 : ¬ (d + 2 + j.1 < d) := by omega
  have h2 : d + 2 + j.1 ≠ d := by omega
  have h3 : d + 2 + j.1 ≠ d + 1 := by omega
  have hsub : d + 2 + j.1 - (d + 2) = j.1 := by omega
  simp [linearIVStackedEta, h1, h2, h3, hsub]

/-- Stacked moment-and-Jacobian residual vector
`\chi_{n,t} = (\tilde{\varepsilon}_{n,t}', \mathrm{vec}(V_{n,t})')'` of dimension `d + d * d_γ`
for the linear IV model, collecting `pseudoResidual` and `jacResidual`. -/
def linearIVScoreJacVec [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin 1 → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) :
    Fin (d + d * d_γ) → ℝ :=
  fun idx ↦
    if h : idx.1 < d then
      pseudoResidual (linearIVMoment y x w z) β₀ γ₀ n t ω ⟨idx.1, h⟩
    else
      let pj := finProdFinEquiv.symm ⟨idx.1 - d, by have := idx.isLt; omega⟩
      jacResidual (P n) (linearIVMomentJac w z) β₀ γ₀ n t ω pj.1 pj.2

@[simp]
theorem linearIVScoreJacVec_pseudo [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin 1 → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) (q : Fin d) :
    linearIVScoreJacVec P y x w z β₀ γ₀ n t ω ⟨q.1, by omega⟩ =
      pseudoResidual (linearIVMoment y x w z) β₀ γ₀ n t ω q := by
  simp [linearIVScoreJacVec, q.isLt]

theorem linearIVScoreJacVec_jac [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin 1 → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω)
    (p : Fin d) (j : Fin d_γ) :
    linearIVScoreJacVec P y x w z β₀ γ₀ n t ω
        ⟨d + (finProdFinEquiv (p, j)).1, by
          have := (finProdFinEquiv (p, j)).isLt; omega⟩ =
      jacResidual (P n) (linearIVMomentJac w z) β₀ γ₀ n t ω p j := by
  have h1 : ¬ (d + (finProdFinEquiv (p, j)).1 < d) := by omega
  have hsub : (⟨d + (finProdFinEquiv (p, j)).1 - d, by
      have := (finProdFinEquiv (p, j)).isLt; omega⟩ : Fin (d * d_γ)) =
      finProdFinEquiv (p, j) := by ext; simp
  simp only [linearIVScoreJacVec, h1, ↓reduceDIte, hsub, Equiv.symm_apply_apply]

/-- Linear map extracting the Jacobian matrix `- W_{zz} \pi_w - W_{z V_w}` from a second-moment
matrix `W` of `\eta_{n,t} = (z_{n,t}', \varepsilon_{n,t}, V_{n,x,t}, V_{n,w,t}')'`. -/
def linearIVLimitJac (πw : Matrix (Fin d) (Fin d_γ) ℝ) :
    Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ →L[ℝ] Matrix (Fin d) (Fin d_γ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ Matrix.of fun i j ↦
        -(∑ r : Fin d, W ⟨i.1, by omega⟩ ⟨r.1, by omega⟩ * πw r j +
          W ⟨i.1, by omega⟩ ⟨d + 2 + j.1, by omega⟩)
      map_add' := fun W₁ W₂ ↦ by ext i j; simp [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c W ↦ by
        ext i j
        simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          mul_add, mul_neg, Finset.mul_sum]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private theorem integrable_mul_of_norm_sq {d_η : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → Fin d_η → ℝ} (hmeas : Measurable v)
    (hint : Integrable (fun ω ↦ ‖WithLp.toLp 2 (v ω)‖ ^ 2) μ) (a b : Fin d_η) :
    Integrable (fun ω ↦ v ω a * v ω b) μ := by
  refine hint.mono'
    (((measurable_pi_apply a).comp hmeas).mul
      ((measurable_pi_apply b).comp hmeas)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have ha : (v ω a) ^ 2 ≤ ‖WithLp.toLp 2 (v ω)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa using Finset.single_le_sum (fun i _ ↦ sq_nonneg (v ω i)) (Finset.mem_univ a)
  have hb : (v ω b) ^ 2 ≤ ‖WithLp.toLp 2 (v ω)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa using Finset.single_le_sum (fun i _ ↦ sq_nonneg (v ω i)) (Finset.mem_univ b)
  rw [Real.norm_eq_abs, abs_mul]
  have hab : 2 * (|v ω a| * |v ω b|) ≤ |v ω a| ^ 2 + |v ω b| ^ 2 := by
    nlinarith [sq_nonneg (|v ω a| - |v ω b|)]
  rw [sq_abs, sq_abs] at hab
  linarith

private theorem tendstoInProb_clm_seq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} [∀ m, IsFiniteMeasure (μ m)]
    {X : ℕ → Ω → E} {X₀ : E} {L : ℕ → E →L[ℝ] F} {L₀ : E →L[ℝ] F}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (μ m).real {ω | ε ≤ ‖X m ω - X₀‖}) atTop (𝓝 0))
    (hL : Tendsto L atTop (𝓝 L₀)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (μ m).real {ω | ε ≤ ‖L m (X m ω) - L₀ X₀‖}) atTop (𝓝 0) := by
  intro ε hε
  have hL_norm : ∀ᶠ m in atTop, ‖L m‖ ≤ ‖L₀‖ + 1 :=
    ((tendsto_order.mp hL.norm).2 (‖L₀‖ + 1) (by linarith)).mono fun _ ↦ le_of_lt
  have hLX₀ : ∀ᶠ m in atTop, ‖(L m - L₀) X₀‖ ≤ ε / 2 := by
    have hsub : Tendsto (fun m ↦ L m - L₀) atTop (𝓝 0) := by simpa using hL.sub_const L₀
    have heval : Tendsto (fun m ↦ ‖(L m - L₀) X₀‖) atTop (𝓝 0) := by
      simpa using ((ContinuousLinearMap.apply ℝ F X₀).continuous.tendsto 0 |>.comp hsub).norm
    exact ((tendsto_order.mp heval).2 (ε / 2) (by linarith)).mono fun _ ↦ le_of_lt
  let δ := (ε / 2) / (‖L₀‖ + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX δ (div_pos (by linarith) (by positivity)))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hL_norm, hLX₀] with m hm_norm hm_X₀
  refine measureReal_mono fun ω hω ↦ ?_
  have hω' : ε ≤ ‖L m (X m ω) - L₀ X₀‖ := hω
  have hdecomp : L m (X m ω) - L₀ X₀ = L m (X m ω - X₀) + (L m - L₀) X₀ := by
    simp [map_sub]
  have htri : ‖L m (X m ω) - L₀ X₀‖ ≤ ‖L m‖ * ‖X m ω - X₀‖ + ‖(L m - L₀) X₀‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add ((L m).le_opNorm (X m ω - X₀)) le_rfl)
  have hmul : ‖L m‖ * ‖X m ω - X₀‖ ≤ (‖L₀‖ + 1) * ‖X m ω - X₀‖ :=
    mul_le_mul_of_nonneg_right hm_norm (norm_nonneg _)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < ‖L₀‖ + 1)).mpr (by linarith)

private theorem tendstoInProb_sub_seq {F : Type*} [NormedAddCommGroup F] [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} [∀ m, IsFiniteMeasure (μ m)]
    {Y : ℕ → Ω → F} {y : ℕ → F} {y₀ : F}
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (μ m).real {ω | ε ≤ ‖Y m ω - y₀‖}) atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 y₀)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (μ m).real {ω | ε ≤ ‖Y m ω - y m‖}) atTop (𝓝 0) := by
  intro ε hε
  have hy_close : ∀ᶠ m in atTop, ‖y₀ - y m‖ ≤ ε / 2 := by
    have hdist : Tendsto (fun m ↦ ‖y₀ - y m‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := y₀)).sub hy).norm
    exact ((tendsto_order.mp hdist).2 (ε / 2) (by linarith)).mono fun _ ↦ le_of_lt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY (ε / 2) (by linarith))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hy_close] with m hm
  refine measureReal_mono fun ω hω ↦ ?_
  have hω' : ε ≤ ‖Y m ω - y m‖ := hω
  have htri : ‖Y m ω - y m‖ ≤ ‖Y m ω - y₀‖ + ‖y₀ - y m‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact show ε / 2 ≤ ‖Y m ω - y₀‖ by linarith

/-- Under `HoldsLinearIVMoment` for `\eta_{n,t} = (z_{n,t}', \varepsilon_{n,t}, V_{n,x,t},
V_{n,w,t}')'` and reduced-form control equation `w_{n,t} = \pi_{n,w}' z_{n,t} + V_{n,w,t}` with
`\pi_{n_k, w} \to \pi_w`, the Jacobian regularity condition `HoldsJacConv` holds. Because
`linearIVMomentJac` does not depend on `\gamma`, local equicontinuity reduces directly to the weak
law of large numbers at `\gamma_{n_k, 0}`. -/
theorem holdsJacConv_of_linearIV [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (P n)]
    (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (ε Vx : ℕ → ℕ → Ω → ℝ) (Vw : ℕ → ℕ → Ω → Fin d_γ → ℝ)
    (πw : ℕ → Matrix (Fin d) (Fin d_γ) ℝ) (πwLim : Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin 1 → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (WLim : Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ)
    (hsub : StrictMono subseq)
    (hmeas : ∀ n t, Measurable (linearIVStackedEta z ε Vx Vw n t))
    (hw : ∀ n t ω, w n t ω = (πw n)ᵀ *ᵥ z n t ω + Vw n t ω)
    (hπw : Tendsto (fun m ↦ πw (subseq m)) atTop (𝓝 πwLim))
    (hMom : HoldsLinearIVMoment P (linearIVStackedEta z ε Vx Vw) subseq WLim) :
    HoldsJacConv P (linearIVMomentJac w z) β₀ γ₀ subseq (linearIVLimitJac πwLim WLim) := by
  let η := linearIVStackedEta z ε Vx Vw
  let What : ℕ → Ω → Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ := fun m ω ↦
    Matrix.of fun a b ↦
      ((subseq m : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m), η (subseq m) t ω a * η (subseq m) t ω b
  let Wbar : ℕ → Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ := fun m ↦
    Matrix.of fun a b ↦
      ((subseq m : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m),
        ∫ ω, η (subseq m) t ω a * η (subseq m) t ω b ∂P (subseq m)
  have hL_cont : Continuous (linearIVLimitJac (d := d) (d_γ := d_γ)) := by
    let A : Matrix (Fin d) (Fin d_γ) ℝ →ₗ[ℝ]
        (Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ →L[ℝ] Matrix (Fin d) (Fin d_γ) ℝ) :=
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap
          { toFun := fun W ↦ Matrix.of fun i j ↦
              -(∑ r : Fin d, W ⟨i.1, by omega⟩ ⟨r.1, by omega⟩ * M r j)
            map_add' := fun W₁ W₂ ↦ by ext i j; simp [add_mul, Finset.sum_add_distrib]; ring
            map_smul' := fun c W ↦ by
              ext i j
              simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
                mul_neg, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
        map_add' := fun M₁ M₂ ↦ by ext W i j; simp [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c M ↦ by
          ext W i j
          simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    let B : Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ →L[ℝ] Matrix (Fin d) (Fin d_γ) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun W ↦ Matrix.of fun i j ↦ -W ⟨i.1, by omega⟩ ⟨d + 2 + j.1, by omega⟩
          map_add' := fun W₁ W₂ ↦ by ext i j; simp; ring
          map_smul' := fun c W ↦ by ext i j; simp }
    have hdecomp : (linearIVLimitJac (d := d) (d_γ := d_γ)) = fun M ↦ A M + B := by
      ext M W i j; simp [linearIVLimitJac, A, B]; ring
    rw [hdecomp]
    exact A.continuous_of_finiteDimensional.add continuous_const
  have hL_tendsto :
      Tendsto (fun m ↦ linearIVLimitJac (πw (subseq m))) atTop (𝓝 (linearIVLimitJac πwLim)) :=
    (hL_cont.tendsto πwLim).comp hπw
  have hhat_eq : ∀ m ω γ,
      empiricalMomentJac (linearIVMomentJac w z) β₀ (subseq m) γ ω =
        linearIVLimitJac (πw (subseq m)) (What m ω) := by
    intro m ω γ
    ext i j
    simp only [empiricalMomentJac_apply, linearIVMomentJac_apply, hw, Pi.add_apply, mulVec,
      dotProduct, transpose_apply, linearIVLimitJac, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, of_apply, What]
    have hsum : ∀ t ∈ Finset.Icc 1 (subseq m),
        -(z (subseq m) t ω i *
            ((∑ r : Fin d, πw (subseq m) r j * z (subseq m) t ω r) + Vw (subseq m) t ω j)) =
          -(∑ r : Fin d,
              (η (subseq m) t ω ⟨i.1, by omega⟩ * η (subseq m) t ω ⟨r.1, by omega⟩) *
                πw (subseq m) r j +
            η (subseq m) t ω ⟨i.1, by omega⟩ * η (subseq m) t ω ⟨d + 2 + j.1, by omega⟩) := by
      intro t _
      simp only [η, linearIVStackedEta_z, linearIVStackedEta_vw, mul_add, Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have hpull : ∑ x : Fin d, ((subseq m : ℝ))⁻¹ *
        (∑ y ∈ Finset.Icc 1 (subseq m),
          η (subseq m) y ω ⟨i.1, by omega⟩ * η (subseq m) y ω ⟨x.1, by omega⟩) *
          πw (subseq m) x j =
        ((subseq m : ℝ))⁻¹ * ∑ x : Fin d, ∑ y ∈ Finset.Icc 1 (subseq m),
          η (subseq m) y ω ⟨i.1, by omega⟩ * η (subseq m) y ω ⟨x.1, by omega⟩ *
            πw (subseq m) x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
    rw [hpull]
    ring
  have hpi_eq : ∀ m : ℕ, 1 ≤ m →
      piGamma (P (subseq m)) (linearIVMomentJac w z) β₀ γ₀ (subseq m) =
        linearIVLimitJac (πw (subseq m)) (Wbar m) := by
    intro m hm
    have hnpos : 1 ≤ subseq m := le_trans hm (hsub.id_le m)
    ext i j
    simp only [piGamma_def, linearIVMomentJac_apply, linearIVLimitJac,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, of_apply, Wbar]
    have hint_term : ∀ t ∈ Finset.Icc 1 (subseq m),
        ∫ ω, -(z (subseq m) t ω i * w (subseq m) t ω j) ∂P (subseq m) =
          -(∑ r : Fin d,
              (∫ ω, η (subseq m) t ω ⟨i.1, by omega⟩ *
                  η (subseq m) t ω ⟨r.1, by omega⟩ ∂P (subseq m)) *
                πw (subseq m) r j +
            ∫ ω, η (subseq m) t ω ⟨i.1, by omega⟩ *
              η (subseq m) t ω ⟨d + 2 + j.1, by omega⟩ ∂P (subseq m)) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hint_ir : ∀ r : Fin d, Integrable (fun ω ↦
          η (subseq m) t ω ⟨i.1, by omega⟩ * η (subseq m) t ω ⟨r.1, by omega⟩) (P (subseq m)) :=
        fun _ ↦ integrable_mul_of_norm_sq (hmeas _ _) (hMom.2.1 _ _ hnpos ht1) _ _
      have hint_iv : Integrable (fun ω ↦
          η (subseq m) t ω ⟨i.1, by omega⟩ * η (subseq m) t ω ⟨d + 2 + j.1, by omega⟩)
          (P (subseq m)) :=
        integrable_mul_of_norm_sq (hmeas _ _) (hMom.2.1 _ _ hnpos ht1) _ _
      have hpt : (fun ω ↦ -(z (subseq m) t ω i * w (subseq m) t ω j)) =
          fun ω ↦ -((∑ r : Fin d,
              (η (subseq m) t ω ⟨i.1, by omega⟩ * η (subseq m) t ω ⟨r.1, by omega⟩) *
                πw (subseq m) r j) +
            η (subseq m) t ω ⟨i.1, by omega⟩ * η (subseq m) t ω ⟨d + 2 + j.1, by omega⟩) := by
        ext ω
        simp only [hw, Pi.add_apply, mulVec, dotProduct, transpose_apply, η, linearIVStackedEta_z,
          linearIVStackedEta_vw, mul_add, Finset.mul_sum]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpt, integral_neg, integral_add (integrable_finsetSum _ fun r _ ↦
        (hint_ir r).mul_const _) hint_iv, integral_finsetSum _ fun r _ ↦ (hint_ir r).mul_const _]
      simp only [integral_mul_const]
    rw [Finset.sum_congr rfl hint_term, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_comm]
    have hpull : ∑ x : Fin d, ((subseq m : ℝ))⁻¹ *
        (∑ y ∈ Finset.Icc 1 (subseq m),
          ∫ ω, η (subseq m) y ω ⟨i.1, by omega⟩ * η (subseq m) y ω ⟨x.1, by omega⟩ ∂P (subseq m)) *
          πw (subseq m) x j =
        ((subseq m : ℝ))⁻¹ * ∑ x : Fin d, ∑ y ∈ Finset.Icc 1 (subseq m),
          (∫ ω, η (subseq m) y ω ⟨i.1, by omega⟩ *
            η (subseq m) y ω ⟨x.1, by omega⟩ ∂P (subseq m)) * πw (subseq m) x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
    rw [hpull]
    ring
  have hpi_tendsto : Tendsto (fun m ↦
      piGamma (P (subseq m)) (linearIVMomentJac w z) β₀ γ₀ (subseq m))
      atTop (𝓝 (linearIVLimitJac πwLim WLim)) := by
    refine (isBoundedBilinearMap_apply.continuous.tendsto _ |>.comp
      (hL_tendsto.prodMk_nhds hMom.2.2.1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (hpi_eq m hm).symm
  have hhat_diff : ∀ ε₀ : ℝ, 0 < ε₀ → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε₀ ≤
      ‖empiricalMomentJac (linearIVMomentJac w z) β₀ (subseq m) (γ₀ (subseq m)) ω -
        piGamma (P (subseq m)) (linearIVMomentJac w z) β₀ γ₀ (subseq m)‖}) atTop (𝓝 0) := by
    intro ε₀ hε₀
    simpa only [hhat_eq] using
      tendstoInProb_sub_seq (tendstoInProb_clm_seq hMom.2.2.2 hL_tendsto) hpi_tendsto ε₀ hε₀
  refine ⟨hpi_tendsto, hhat_diff, fun γCheck _ ε₀ hε₀ ↦ ?_⟩
  have heq : ∀ m ω,
      empiricalMomentJac (linearIVMomentJac w z) β₀ (subseq m) (γCheck (subseq m) ω) ω =
        empiricalMomentJac (linearIVMomentJac w z) β₀ (subseq m) (γ₀ (subseq m)) ω := by
    intro m ω; rw [hhat_eq, hhat_eq]
  simpa only [heq] using hhat_diff ε₀ hε₀

/-- Under `HoldsLinearIVMoment` for both `\eta_{n,t}` and the stacked residual-Jacobian vector
`\chi_{n,t}`, cross-time independence of `\eta_{n,t}`, instrument exogeneity `E[z_{n,t}
\varepsilon_{n,t}] = 0`, and zero-lag HAC weights (`k 0 = 1`, `k u = 0` for `u \ne 0`, `a_n = 1`),
`HoldsLambdaConv` holds for the linear IV model. -/
theorem holdsLambdaConv_of_linearIV [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (P n)] (k : ℝ → ℝ) (a : ℕ → ℝ)
    (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin d_γ → ℝ) (z : ℕ → ℕ → Ω → Fin d → ℝ)
    (ε Vx : ℕ → ℕ → Ω → ℝ) (Vw : ℕ → ℕ → Ω → Fin d_γ → ℝ)
    (πw : ℕ → Matrix (Fin d) (Fin d_γ) ℝ) (β₀ : ℕ → Fin 1 → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (WLimEta : Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ)
    (WLimChi : Matrix (Fin (d + d * d_γ)) (Fin (d + d * d_γ)) ℝ)
    (hsub : StrictMono subseq)
    (hk0 : k 0 = 1) (hk_ne : ∀ u : ℝ, u ≠ 0 → k u = 0) (ha : ∀ n : ℕ, a n = 1)
    (hy : ∀ n t ω, y n t ω = x n t ω * β₀ n 0 + w n t ω ⬝ᵥ γ₀ n + ε n t ω)
    (hw : ∀ n t ω, w n t ω = (πw n)ᵀ *ᵥ z n t ω + Vw n t ω)
    (hmeas : ∀ n t, Measurable (linearIVStackedEta z ε Vx Vw n t))
    (hexog : ∀ n t (q : Fin d), 1 ≤ n → 1 ≤ t → ∫ ω, z n t ω q * ε n t ω ∂P n = 0)
    (hindep : ∀ n t s, 1 ≤ n → t ∈ Finset.Icc 1 n → s ∈ Finset.Icc 1 n → t ≠ s →
      IndepFun (linearIVStackedEta z ε Vx Vw n s) (linearIVStackedEta z ε Vx Vw n t) (P n))
    (hMomEta : HoldsLinearIVMoment P (linearIVStackedEta z ε Vx Vw) subseq WLimEta)
    (hMomChi : HoldsLinearIVMoment P (linearIVScoreJacVec P y x w z β₀ γ₀) subseq WLimChi) :
    HoldsLambdaConv P k a (linearIVMoment y x w z) (linearIVMomentJac w z) β₀ γ₀ subseq
      (Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
        WLimChi ⟨d + (finProdFinEquiv (pq.1, j)).1, by
          have := (finProdFinEquiv (pq.1, j)).isLt; omega⟩ ⟨pq.2.1, by omega⟩) := by
  let η := linearIVStackedEta z ε Vx Vw
  let χ := linearIVScoreJacVec P y x w z β₀ γ₀
  have hpseudo : ∀ n t ω (q : Fin d),
      pseudoResidual (linearIVMoment y x w z) β₀ γ₀ n t ω q = ε n t ω * z n t ω q := by
    intro n t ω q; simp only [pseudoResidual_def, linearIVMoment_apply, hy]; ring
  have hk_diag : ∀ n (t s : ℕ), k (((t : ℝ) - (s : ℝ)) / a n) = if t = s then 1 else 0 := by
    intro n t s; rw [ha n, div_one]
    by_cases hts : t = s
    · subst hts; simp [hk0]
    · simp [hts, hk_ne _ (sub_ne_zero.mpr (Nat.cast_injective.ne hts))]
  have hWLimEta_ze : ∀ q : Fin d, WLimEta ⟨q.1, by omega⟩ ⟨d, by omega⟩ = 0 := fun q ↦ by
    have hrow := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hMomEta.2.2.1 ⟨q.1, by omega⟩))
      ⟨d, by omega⟩
    have hzero : ∀ᶠ m in atTop,
        ((subseq m : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m),
          ∫ ω, η (subseq m) t ω ⟨q.1, by omega⟩ * η (subseq m) t ω ⟨d, by omega⟩ ∂P (subseq m) =
          0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hnpos : 1 ≤ subseq m := le_trans hm (hsub.id_le m)
      have hsum0 : ∑ t ∈ Finset.Icc 1 (subseq m),
          ∫ ω, η (subseq m) t ω ⟨q.1, by omega⟩ * η (subseq m) t ω ⟨d, by omega⟩ ∂P (subseq m) =
          0 := Finset.sum_eq_zero fun t ht ↦ by
        simpa [η, linearIVStackedEta_z, linearIVStackedEta_eps] using
          hexog (subseq m) t q hnpos (Finset.mem_Icc.mp ht).1
      rw [hsum0, mul_zero]
    exact tendsto_nhds_unique hrow (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))
  let LZ : Matrix (Fin (d + 2 + d_γ)) (Fin (d + 2 + d_γ)) ℝ →L[ℝ]
      Matrix (Fin d × Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ Matrix.of fun (pq : Fin d × Fin d) (j : Fin d) ↦
          (1 : Matrix (Fin d) (Fin d) ℝ) pq.1 j * W ⟨pq.2.1, by omega⟩ ⟨d, by omega⟩
        map_add' := fun W₁ W₂ ↦ by ext pq j; simp [mul_add]
        map_smul' := fun c W ↦ by ext pq j; simp [mul_left_comm] }
  have hLZ_zero : LZ WLimEta = 0 := by ext pq j; simp [LZ, hWLimEta_ze]
  have hZ_eq : ∀ m ω,
      lambdaHatZ k a (linearIVMoment y x w z) β₀ γ₀ (subseq m) ω =
        LZ (Matrix.of fun a' b' ↦ ((subseq m : ℝ))⁻¹ *
          ∑ t ∈ Finset.Icc 1 (subseq m), η (subseq m) t ω a' * η (subseq m) t ω b') := by
    intro m ω; ext pq j
    rw [lambdaHatZ_def]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
      hk_diag, hpseudo, LZ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have hinner : ∀ t ∈ Finset.Icc 1 (subseq m),
        ∑ s ∈ Finset.Icc 1 (subseq m),
          (if t = s then (1 : ℝ) else 0) *
            ((if pq.1 = j then (1 : ℝ) else 0) * (ε (subseq m) t ω * z (subseq m) t ω pq.2)) =
          (if pq.1 = j then (1 : ℝ) else 0) *
            (η (subseq m) t ω ⟨pq.2.1, by omega⟩ * η (subseq m) t ω ⟨d, by omega⟩) := by
      intro t ht
      rw [Finset.sum_eq_single t (fun s _ hst ↦ by simp [Ne.symm hst]) (fun h ↦ absurd ht h)]
      simp [η, linearIVStackedEta_z, linearIVStackedEta_eps, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    ring
  let LV : Matrix (Fin (d + d * d_γ)) (Fin (d + d * d_γ)) ℝ →L[ℝ]
      Matrix (Fin d × Fin d) (Fin d_γ) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
          W ⟨d + (finProdFinEquiv (pq.1, j)).1, by
            have := (finProdFinEquiv (pq.1, j)).isLt; omega⟩ ⟨pq.2.1, by omega⟩
        map_add' := fun W₁ W₂ ↦ by ext pq j; simp
        map_smul' := fun c W ↦ by ext pq j; simp }
  have hV_eq : ∀ m ω,
      lambdaHatV (P (subseq m)) k a (linearIVMoment y x w z) (linearIVMomentJac w z)
        β₀ γ₀ (subseq m) ω =
      LV (Matrix.of fun a' b' ↦ ((subseq m : ℝ))⁻¹ *
        ∑ t ∈ Finset.Icc 1 (subseq m), χ (subseq m) t ω a' * χ (subseq m) t ω b') := by
    intro m ω; ext pq j
    simp only [lambdaHatV_def, of_apply, hk_diag, LV, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.sum_eq_single t (fun s _ hst ↦ by simp [Ne.symm hst]) (fun h ↦ absurd ht h)]
    simp only [↓reduceIte, one_mul, χ]
    rw [linearIVScoreJacVec_jac, linearIVScoreJacVec_pseudo]
  have hoff_zero : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Finset.Icc 1 (subseq m),
      ∀ s ∈ Finset.Icc 1 (subseq m), t ≠ s → ∀ (pq : Fin d × Fin d) (j : Fin d_γ),
      ∫ ω, jacResidual (P (subseq m)) (linearIVMomentJac w z) β₀ γ₀ (subseq m) s ω pq.1 j *
        pseudoResidual (linearIVMoment y x w z) β₀ γ₀ (subseq m) t ω pq.2 ∂P (subseq m) = 0 := by
    intro m hm t ht s hs hts pq j
    have hnpos : 1 ≤ subseq m := le_trans hm (hsub.id_le m)
    let fJac : (Fin (d + 2 + d_γ) → ℝ) → ℝ := fun v ↦
      -(v ⟨pq.1.1, by omega⟩ *
          ((∑ r : Fin d, πw (subseq m) r j * v ⟨r.1, by omega⟩) + v ⟨d + 2 + j.1, by omega⟩)) -
        piGamma (P (subseq m)) (linearIVMomentJac w z) β₀ γ₀ (subseq m) pq.1 j
    let fEps : (Fin (d + 2 + d_γ) → ℝ) → ℝ := fun v ↦ v ⟨d, by omega⟩ * v ⟨pq.2.1, by omega⟩
    have hfJac_meas : Measurable fJac := by fun_prop
    have hfEps_meas : Measurable fEps := by fun_prop
    have hprod_eq : (fun ω ↦ jacResidual (P (subseq m)) (linearIVMomentJac w z)
          β₀ γ₀ (subseq m) s ω pq.1 j *
        pseudoResidual (linearIVMoment y x w z) β₀ γ₀ (subseq m) t ω pq.2) =
        ((fJac ∘ η (subseq m) s) * (fEps ∘ η (subseq m) t)) := by
      ext ω
      simp [fJac, fEps, jacResidual_def, linearIVMomentJac_apply, hw, hpseudo, mulVec, dotProduct,
        transpose_apply, η, linearIVStackedEta_z, linearIVStackedEta_vw, linearIVStackedEta_eps]
    have hind_comp := (hindep (subseq m) t s hnpos ht hs hts).comp hfJac_meas hfEps_meas
    have hmul := hind_comp.integral_mul_eq_mul_integral
      (hfJac_meas.comp (hmeas _ _)).aestronglyMeasurable
      (hfEps_meas.comp (hmeas _ _)).aestronglyMeasurable
    change ∫ ω, (fun ω' ↦ jacResidual (P (subseq m)) (linearIVMomentJac w z)
        β₀ γ₀ (subseq m) s ω' pq.1 j *
      pseudoResidual (linearIVMoment y x w z) β₀ γ₀ (subseq m) t ω' pq.2) ω ∂P (subseq m) = 0
    rw [hprod_eq, hmul]
    have heps0 : ∫ x, (fEps ∘ η (subseq m) t) x ∂P (subseq m) = 0 := by
      have hcomm : (fun x ↦ (fEps ∘ η (subseq m) t) x) =
          fun x ↦ z (subseq m) t x pq.2 * ε (subseq m) t x := by
        ext x; simp [fEps, η, linearIVStackedEta_eps, linearIVStackedEta_z, mul_comm]
      rw [hcomm]
      exact hexog (subseq m) t pq.2 hnpos (Finset.mem_Icc.mp ht).1
    rw [heps0, mul_zero]
  have hLV_lim : LV WLimChi = Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
      WLimChi ⟨d + (finProdFinEquiv (pq.1, j)).1, by
        have := (finProdFinEquiv (pq.1, j)).isLt; omega⟩ ⟨pq.2.1, by omega⟩ := rfl
  refine ⟨fun ε₀ hε₀ ↦ ?_, fun ε₀ hε₀ ↦ ?_, ?_⟩
  · simpa only [hZ_eq, hLZ_zero, sub_zero] using
      tendstoInProb_clm_seq hMomEta.2.2.2 (tendsto_const_nhds (x := LZ)) ε₀ hε₀
  · simpa only [hV_eq, hLV_lim] using
      tendstoInProb_clm_seq hMomChi.2.2.2 (tendsto_const_nhds (x := LV)) ε₀ hε₀
  · rw [← hLV_lim]
    refine ((LV.continuous.tendsto WLimChi).comp hMomChi.2.2.1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    ext pq j
    simp only [LV, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, of_apply]
    refine congrArg (((subseq m : ℝ))⁻¹ * ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    rw [Finset.sum_eq_single t (fun s hs hst ↦ hoff_zero m hm t ht s hs hst.symm pq j)
      (fun h ↦ absurd ht h)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simp only [linearIVScoreJacVec_jac, linearIVScoreJacVec_pseudo])

end LinearIV

/-! ### 2. Local Projections -/

section LocalProjections

variable {Ω : Type*} {H d_w d_z : ℕ}

/-- Multi-horizon local projection residual vector
`q(Y_{n,t}, X_{n,t}, \beta, \gamma) = Y_{n,t} - (I_{H+1} \otimes x_{n,t}) \beta -
(I_{H+1} \otimes w_{n,t}') \gamma` across horizons `h \in \{0, \dots, H\}`. -/
def localProjectionResidual (Y : ℕ → ℕ → Ω → Fin (H + 1) → ℝ) (x : ℕ → ℕ → Ω → ℝ)
    (w : ℕ → ℕ → Ω → Fin d_w → ℝ) (n t : ℕ) (β : Fin (H + 1) → ℝ)
    (γ : Fin ((H + 1) * d_w) → ℝ) (ω : Ω) : Fin (H + 1) → ℝ :=
  Y n t ω -
    (((1 : Matrix (Fin (H + 1)) (Fin (H + 1)) ℝ) ⊗ₖ
        Matrix.of fun (_ _ : Unit) ↦ x n t ω).submatrix
      (fun h ↦ (h, ())) (fun h ↦ (h, ())) *ᵥ β) -
    (((1 : Matrix (Fin (H + 1)) (Fin (H + 1)) ℝ) ⊗ₖ rowVecMat (w n t ω)).submatrix
      (fun h ↦ (h, ())) finProdFinEquiv.symm *ᵥ γ)

@[simp]
theorem localProjectionResidual_apply (Y : ℕ → ℕ → Ω → Fin (H + 1) → ℝ) (x : ℕ → ℕ → Ω → ℝ)
    (w : ℕ → ℕ → Ω → Fin d_w → ℝ) (n t : ℕ) (β : Fin (H + 1) → ℝ)
    (γ : Fin ((H + 1) * d_w) → ℝ) (ω : Ω) (h : Fin (H + 1)) :
    localProjectionResidual Y x w n t β γ ω h =
      Y n t ω h - x n t ω * β h -
        ∑ l : Fin d_w, w n t ω l * γ (finProdFinEquiv (h, l)) := by
  simp only [localProjectionResidual, Pi.sub_apply, mulVec, dotProduct, submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply, of_apply, rowVecMat_apply]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single h (fun h' _ hh' ↦ by simp [hh'.symm]) (by simp)]
    simp
  · rw [← (finProdFinEquiv (m := H + 1) (n := d_w)).sum_comp (fun i ↦
      (if h = (finProdFinEquiv.symm i).1 then (1 : ℝ) else 0) *
        w n t ω (finProdFinEquiv.symm i).2 * γ i)]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single h (fun h' _ hh' ↦ by simp [hh'.symm]) (by simp)]
    simp

/-- Local projection instrumental-variables moment vector
`g_{n,t}(\beta, \gamma) = q(Y_{n,t}, X_{n,t}, \beta, \gamma) \otimes z_{n,t}` indexed over
`Fin ((H + 1) * d_z)` via `finProdFinEquiv`. -/
def localProjectionMoment (Y : ℕ → ℕ → Ω → Fin (H + 1) → ℝ) (x : ℕ → ℕ → Ω → ℝ)
    (w : ℕ → ℕ → Ω → Fin d_w → ℝ) (z : ℕ → ℕ → Ω → Fin d_z → ℝ)
    (n t : ℕ) (β : Fin (H + 1) → ℝ) (γ : Fin ((H + 1) * d_w) → ℝ) (ω : Ω) :
    Fin ((H + 1) * d_z) → ℝ :=
  fun k ↦
    (colVecMat (localProjectionResidual Y x w n t β γ ω) ⊗ₖ colVecMat (z n t ω))
      (finProdFinEquiv.symm k) ((), ())

@[simp]
theorem localProjectionMoment_apply (Y : ℕ → ℕ → Ω → Fin (H + 1) → ℝ) (x : ℕ → ℕ → Ω → ℝ)
    (w : ℕ → ℕ → Ω → Fin d_w → ℝ) (z : ℕ → ℕ → Ω → Fin d_z → ℝ)
    (n t : ℕ) (β : Fin (H + 1) → ℝ) (γ : Fin ((H + 1) * d_w) → ℝ) (ω : Ω)
    (h : Fin (H + 1)) (i : Fin d_z) :
    localProjectionMoment Y x w z n t β γ ω (finProdFinEquiv (h, i)) =
      localProjectionResidual Y x w n t β γ ω h * z n t ω i := by
  simp [localProjectionMoment, kroneckerMap_apply]

/-- Kronecker Jacobian matrix `- ((I_{H+1} \otimes w_{n,t}') \otimes z_{n,t})` of
`localProjectionMoment` with respect to `\gamma`. -/
def localProjectionMomentJac (H : ℕ) (w : ℕ → ℕ → Ω → Fin d_w → ℝ)
    (z : ℕ → ℕ → Ω → Fin d_z → ℝ) (n t : ℕ) :
    (Fin (H + 1) → ℝ) → (Fin ((H + 1) * d_w) → ℝ) → Ω →
      Matrix (Fin ((H + 1) * d_z)) (Fin ((H + 1) * d_w)) ℝ :=
  fun _ _ ω ↦
    -((((1 : Matrix (Fin (H + 1)) (Fin (H + 1)) ℝ) ⊗ₖ rowVecMat (w n t ω)).submatrix
          (fun h ↦ (h, ())) finProdFinEquiv.symm) ⊗ₖ
        colVecMat (z n t ω)).submatrix
      finProdFinEquiv.symm (fun m ↦ (m, ()))

@[simp]
theorem localProjectionMomentJac_apply (H : ℕ) (w : ℕ → ℕ → Ω → Fin d_w → ℝ)
    (z : ℕ → ℕ → Ω → Fin d_z → ℝ) (n t : ℕ) (β : Fin (H + 1) → ℝ)
    (γ : Fin ((H + 1) * d_w) → ℝ) (ω : Ω)
    (h h' : Fin (H + 1)) (i : Fin d_z) (l : Fin d_w) :
    localProjectionMomentJac H w z n t β γ ω
        (finProdFinEquiv (h, i)) (finProdFinEquiv (h', l)) =
      if h = h' then -(z n t ω i * w n t ω l) else 0 := by
  simp only [localProjectionMomentJac, Matrix.neg_apply, submatrix_apply, Equiv.symm_apply_apply,
    kroneckerMap_apply, Matrix.one_apply, rowVecMat_apply, colVecMat_apply]
  by_cases hh : h = h' <;> simp [hh, mul_comm]

/-- At zero horizon `H = 0`, `localProjectionMoment` specializes directly to `linearIVMoment`. -/
theorem localProjectionMoment_eq_linearIV_at_zero_horizon
    (Y : ℕ → ℕ → Ω → Fin (0 + 1) → ℝ) (x : ℕ → ℕ → Ω → ℝ)
    (w : ℕ → ℕ → Ω → Fin d_w → ℝ) (z : ℕ → ℕ → Ω → Fin d_z → ℝ)
    (n t : ℕ) (β : Fin (0 + 1) → ℝ) (γ : Fin d_w → ℝ) (ω : Ω) (i : Fin d_z) :
    localProjectionMoment Y x w z n t β (fun k ↦ γ (finProdFinEquiv.symm k).2) ω
        (finProdFinEquiv (0, i)) =
      linearIVMoment (fun n' t' ω' ↦ Y n' t' ω' 0) x w z n t β γ ω i := by
  simp only [localProjectionMoment_apply, localProjectionResidual_apply, linearIVMoment_apply,
    dotProduct, Equiv.symm_apply_apply]

/-- Smoothness (`ContDiff ℝ 2`) and exact coordinate Fréchet derivative of `localProjectionMoment`
with respect to `\gamma`, matching `localProjectionMomentJac` and `HoldsNullMomentCond`. -/
theorem localProjectionMoment_fderiv (Y : ℕ → ℕ → Ω → Fin (H + 1) → ℝ) (x : ℕ → ℕ → Ω → ℝ)
    (w : ℕ → ℕ → Ω → Fin d_w → ℝ) (z : ℕ → ℕ → Ω → Fin d_z → ℝ)
    (n t : ℕ) (β : Fin (H + 1) → ℝ) (ω : Ω) :
    ContDiff ℝ 2 (fun γ ↦ localProjectionMoment Y x w z n t β γ ω) ∧
      ∀ (γ : Fin ((H + 1) * d_w) → ℝ) (p : Fin ((H + 1) * d_z))
        (q : Fin ((H + 1) * d_w)),
        fderiv ℝ (fun γ' ↦ localProjectionMoment Y x w z n t β γ' ω p) γ (Pi.single q 1) =
          localProjectionMomentJac H w z n t β γ ω p q := by
  let L : Fin (H + 1) → Fin d_z → (Fin ((H + 1) * d_w) → ℝ) →L[ℝ] ℝ := fun h i ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun γ' ↦ -(∑ l : Fin d_w, w n t ω l * γ' (finProdFinEquiv (h, l))) * z n t ω i
        map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c u ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          have hsum : ∑ l : Fin d_w, w n t ω l * (c * u (finProdFinEquiv (h, l))) =
              c * ∑ l : Fin d_w, w n t ω l * u (finProdFinEquiv (h, l)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum]; ring }
  have hfun : ∀ (h : Fin (H + 1)) (i : Fin d_z),
      (fun γ' ↦ localProjectionMoment Y x w z n t β γ' ω (finProdFinEquiv (h, i))) =
        fun γ' ↦ (Y n t ω h - x n t ω * β h) * z n t ω i + L h i γ' := fun h i ↦ by
    ext γ'
    simp only [localProjectionMoment_apply, localProjectionResidual_apply, L,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ring
  refine ⟨contDiff_pi.mpr fun p ↦ ?_, fun γ p q ↦ ?_⟩
  · obtain ⟨⟨h, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [hfun h i]; exact contDiff_const.add (L h i).contDiff
  · obtain ⟨⟨h, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨h', l'⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [hfun h i]
    have hfd : HasFDerivAt (fun γ' : Fin ((H + 1) * d_w) → ℝ ↦
        (Y n t ω h - x n t ω * β h) * z n t ω i + L h i γ') (0 + L h i) γ :=
      (hasFDerivAt_const _ γ).add (L h i).hasFDerivAt
    rw [zero_add] at hfd
    rw [hfd.fderiv, localProjectionMomentJac_apply]
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hh : h = h'
    · subst hh
      rw [Finset.sum_eq_single l' (fun l _ hll' ↦ ?_) (by simp)]
      · simp [mul_comm]
      · have hne : finProdFinEquiv (h, l) ≠ finProdFinEquiv (h, l') := fun heq ↦
          hll' (Prod.mk.inj (finProdFinEquiv.injective heq)).2
        simp [Pi.single_eq_of_ne hne]
    · simp only [hh, ↓reduceIte]
      have h0 : ∑ l : Fin d_w, w n t ω l *
          (Pi.single (M := fun _ ↦ ℝ) (finProdFinEquiv (h', l')) 1)
            (finProdFinEquiv (h, l)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          have hne : finProdFinEquiv (h, l) ≠ finProdFinEquiv (h', l') := fun heq ↦
            hh (Prod.mk.inj (finProdFinEquiv.injective heq)).1
          simp [Pi.single_eq_of_ne hne]
      rw [h0]; ring

/-- Under the population GMM condition `n^{-1} \sum_{t=1}^n E[g_{n,t}(\beta_{n,0}, \gamma_{n,0})]
= 0`, each horizon pseudo-residual `\varepsilon_{n,t}(h)` satisfies
`\sum_{t=1}^n E[\varepsilon_{n,t}(h) z_{n,t,i}] = 0`. -/
theorem localProjectionPseudoResidual_sum_eq_zero [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → ℕ → Ω → Fin (H + 1) → ℝ) (x : ℕ → ℕ → Ω → ℝ)
    (w : ℕ → ℕ → Ω → Fin d_w → ℝ) (z : ℕ → ℕ → Ω → Fin d_z → ℝ)
    (β₀ : ℕ → Fin (H + 1) → ℝ) (γ₀ : ℕ → Fin ((H + 1) * d_w) → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hgmm : ∀ k : Fin ((H + 1) * d_z),
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        ∫ ω, localProjectionMoment Y x w z n t (β₀ n) (γ₀ n) ω k ∂P = 0)
    (h : Fin (H + 1)) (i : Fin d_z) :
    ∑ t ∈ Finset.Icc 1 n,
      ∫ ω, localProjectionResidual Y x w n t (β₀ n) (γ₀ n) ω h * z n t ω i ∂P = 0 := by
  have hk := hgmm (finProdFinEquiv (h, i))
  simp only [localProjectionMoment_apply] at hk
  exact (mul_eq_zero.mp hk).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

end LocalProjections

/-! ### 3. Implementation via Projection Confidence Intervals -/

section ProjectionConfidenceIntervals

variable {Ω : Type*} {d d_β d_γ : ℕ}

/-- Scalar projection confidence interval
`\{b \in \mathbb{R} \mid (\exists x \in S, x \le b) \wedge (\exists y \in S, b \le y)\}` where
`S = \{b \mid b \in \mathrm{CI}\}` (`Section 4.3`, L1122–1131), avoiding real `sInf`/`sSup`
totalization collapse on unbounded AR confidence sets. -/
def projConfidenceIntervalScalar (Θ : Set ((Fin 1 → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin 1 → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (α : ℝ) (ω : Ω) : Set ℝ :=
  let S : Set ℝ := {b : ℝ | (fun _ : Fin 1 ↦ b) ∈ arConfidenceRegion Θ k a g n α ω}
  {b : ℝ | (∃ x ∈ S, x ≤ b) ∧ (∃ y ∈ S, b ≤ y)}

theorem projConfidenceIntervalScalar_def (Θ : Set ((Fin 1 → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin 1 → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (α : ℝ) (ω : Ω) :
    projConfidenceIntervalScalar Θ k a g n α ω =
      let S : Set ℝ := {b : ℝ | (fun _ : Fin 1 ↦ b) ∈ arConfidenceRegion Θ k a g n α ω}
      {b : ℝ | (∃ x ∈ S, x ≤ b) ∧ (∃ y ∈ S, b ≤ y)} :=
  rfl

/-- Coordinate projection confidence interval for `\beta_j` (`j : Fin d_β`) formed as the
interval closure `\{b \in \mathbb{R} \mid (\exists x \in S_j, x \le b) \wedge (\exists y \in S_j,
b \le y)\}` of the projected subset `AR_C` acceptance set
`S_j = \{\beta_j \mid (\exists \gamma, (\beta, \gamma) \in \Theta) \wedge \mathrm{AR}_C(\beta)
\le \tilde{c}_{1-\alpha}\}` (`Section 4.3`, L1132–1140) with `\chi^2_{d - d_\beta - d_\gamma + 1}`
critical value `\tilde{c}_{1-\alpha}`. -/
def projConfidenceIntervalCoord (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (α : ℝ) (j : Fin d_β) (ω : Ω) : Set ℝ :=
  let cTilde :=
    (TauCeti.Probability.chiSquaredMeasure
      ((d : ℝ) - (d_β : ℝ) - (d_γ : ℝ) + 1)).quantile (1 - α)
  let Sj : Set ℝ :=
    (fun β : Fin d_β → ℝ ↦ β j) ''
      {β : Fin d_β → ℝ | (∃ γ : Fin d_γ → ℝ, (β, γ) ∈ Θ) ∧
        subsetARStat Θ k a g n β ω ≤ cTilde}
  {b : ℝ | (∃ x ∈ Sj, x ≤ b) ∧ (∃ y ∈ Sj, b ≤ y)}

theorem projConfidenceIntervalCoord_def (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (α : ℝ) (j : Fin d_β) (ω : Ω) :
    projConfidenceIntervalCoord Θ k a g n α j ω =
      let Sj : Set ℝ := (fun β : Fin d_β → ℝ ↦ β j) ''
        {β : Fin d_β → ℝ | (∃ γ : Fin d_γ → ℝ, (β, γ) ∈ Θ) ∧
          subsetARStat Θ k a g n β ω ≤
            (TauCeti.Probability.chiSquaredMeasure
              ((d : ℝ) - (d_β : ℝ) - (d_γ : ℝ) + 1)).quantile (1 - α)}
      {b : ℝ | (∃ x ∈ Sj, x ≤ b) ∧ (∃ y ∈ Sj, b ≤ y)} :=
  rfl

/-- Unconditionally (without boundedness assumptions on the acceptance set),
`\beta_0 \in \mathrm{CI}` implies `\beta_0(0) \in projConfidenceIntervalScalar`. -/
theorem mem_arConfidenceRegion_imp_mem_projConfidenceIntervalScalar
    {Θ : Set ((Fin 1 → ℝ) × (Fin d_γ → ℝ))} {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin 1 → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {n : ℕ} {α : ℝ} {ω : Ω} {β₀ : Fin 1 → ℝ}
    (hmem : β₀ ∈ arConfidenceRegion Θ k a g n α ω) :
    β₀ 0 ∈ projConfidenceIntervalScalar Θ k a g n α ω := by
  have hβ₀ : (fun _ : Fin 1 ↦ β₀ 0) = β₀ := by ext i; rw [Subsingleton.elim i 0]
  have hmemS : β₀ 0 ∈ {b : ℝ | (fun _ : Fin 1 ↦ b) ∈ arConfidenceRegion Θ k a g n α ω} := by
    simpa [hβ₀] using hmem
  exact ⟨⟨β₀ 0, hmemS, le_rfl⟩, ⟨β₀ 0, hmemS, le_rfl⟩⟩

/-- Unconditional conservative finite-sample coverage inequality for `projConfidenceIntervalScalar`.
-/
theorem prob_arConfidenceRegion_le_projConfidenceIntervalScalar [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {Θ : Set ((Fin 1 → ℝ) × (Fin d_γ → ℝ))} {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin 1 → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {n : ℕ} {α : ℝ} {β₀ : Fin 1 → ℝ} :
    P.real {ω : Ω | β₀ ∈ arConfidenceRegion Θ k a g n α ω} ≤
      P.real {ω : Ω | β₀ 0 ∈ projConfidenceIntervalScalar Θ k a g n α ω} :=
  measureReal_mono (fun _ hω ↦ mem_arConfidenceRegion_imp_mem_projConfidenceIntervalScalar hω)
    (measure_ne_top _ _)

/-- For `d_β = 1` and `j = 0`, `projConfidenceIntervalCoord` coincides with
`projConfidenceIntervalScalar`. -/
theorem projConfidenceIntervalCoord_eq_scalar (Θ : Set ((Fin 1 → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin 1 → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (α : ℝ) (ω : Ω) :
    projConfidenceIntervalCoord Θ k a g n α 0 ω =
      projConfidenceIntervalScalar Θ k a g n α ω := by
  have hdof : (d : ℝ) - 1 - (d_γ : ℝ) + 1 = (d : ℝ) - (d_γ : ℝ) := by ring
  have hset : ((fun β : Fin 1 → ℝ ↦ β 0) '' {β : Fin 1 → ℝ |
      (∃ γ : Fin d_γ → ℝ, (β, γ) ∈ Θ) ∧
      subsetARStat Θ k a g n β ω ≤
        (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α)}) =
      {b : ℝ | (fun _ : Fin 1 ↦ b) ∈ arConfidenceRegion Θ k a g n α ω} := by
    ext b
    simp only [Set.mem_image, Set.mem_ofPred, mem_arConfidenceRegion_iff]
    refine ⟨fun ⟨β, hβ, h0⟩ ↦ ?_, fun hb ↦ ⟨fun _ ↦ b, hb, rfl⟩⟩
    have hβ_eq : (fun _ : Fin 1 ↦ b) = β := by ext i; rw [Subsingleton.elim i 0, h0]
    simpa [hβ_eq] using hβ
  rw [projConfidenceIntervalCoord_def, projConfidenceIntervalScalar_def]
  simp only [Nat.cast_one, hdof, hset]

end ProjectionConfidenceIntervals

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessEmbedSample (n : ℕ) (u : Fin (n + 1) × Fin 3 → ℝ) : ℕ → Fin 3 → ℝ :=
  fun t c ↦ if ht : t < n + 1 then u (⟨t, ht⟩, c) else 0

private theorem measurable_witnessEmbedSample (n : ℕ) : Measurable (witnessEmbedSample n) := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun c ↦ ?_
  by_cases ht : t < n + 1
  · simpa [witnessEmbedSample, ht] using measurable_pi_apply ((⟨t, ht⟩ : Fin (n + 1)), c)
  · simp [witnessEmbedSample, ht]

private def witnessPiMeasure (n : ℕ) : Measure (Fin (n + 1) × Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin (n + 1) × Fin 3 ↦ gaussianReal 0 1

private def witnessFlipFun {ι : Type*} [DecidableEq ι] (idx : ι) (u : ι → ℝ) (i : ι) : ℝ :=
  if i = idx then -u i else u i

private theorem measurable_witnessFlipFun {ι : Type*} [DecidableEq ι] (idx : ι) :
    Measurable (witnessFlipFun idx) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i = idx
    · have heq : (fun u : ι → ℝ ↦ witnessFlipFun idx u i) = fun u ↦ -u i := by
        ext u; simp [witnessFlipFun, h]
      rw [heq]; exact (measurable_pi_apply (X := fun _ : ι ↦ ℝ) i).neg
    · have heq : (fun u : ι → ℝ ↦ witnessFlipFun idx u i) = fun u ↦ u i := by
        ext u; simp [witnessFlipFun, h]
      rw [heq]; exact measurable_pi_apply (X := fun _ : ι ↦ ℝ) i

private def witnessFlipEquiv {ι : Type*} [DecidableEq ι] (idx : ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun := witnessFlipFun idx
  invFun := witnessFlipFun idx
  left_inv u := by ext i; by_cases h : i = idx <;> simp [witnessFlipFun, h]
  right_inv u := by ext i; by_cases h : i = idx <;> simp [witnessFlipFun, h]
  measurable_toFun := measurable_witnessFlipFun idx
  measurable_invFun := measurable_witnessFlipFun idx

@[simp]
private theorem witnessFlipEquiv_apply {ι : Type*} [DecidableEq ι] (idx i : ι) (u : ι → ℝ) :
    witnessFlipEquiv idx u i = if i = idx then -u i else u i :=
  rfl

private theorem measurePreserving_witnessFlipEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (idx : ι) :
    MeasurePreserving (witnessFlipEquiv idx)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine ⟨(witnessFlipEquiv idx).measurable, ?_⟩
  let f : ι → ℝ → ℝ := fun i ↦ if i = idx then (fun x ↦ -x) else id
  have hf : ∀ i : ι, AEMeasurable (f i) (gaussianReal 0 1) := fun i ↦ by
    by_cases h : i = idx
    · simp only [f, h, ↓reduceIte]; exact measurable_neg.aemeasurable
    · simp only [f, h, ↓reduceIte]; exact aemeasurable_id
  have hsigma : ∀ i : ι, SigmaFinite ((gaussianReal 0 1).map (f i)) := fun i ↦ by
    by_cases h : i = idx
    · simp only [f, h, ↓reduceIte, gaussianReal_map_neg, neg_zero]; infer_instance
    · simp only [f, h, ↓reduceIte, Measure.map_id]; infer_instance
  have hmap := Measure.pi_map_pi (μ := fun _ : ι ↦ gaussianReal 0 1) (f := f) hf
  have hfun : (fun (u : ι → ℝ) (i : ι) ↦ f i (u i)) = ⇑(witnessFlipEquiv idx) := by
    ext u i; by_cases h : i = idx <;> simp [f, h]
  rw [← hfun, hmap]
  congr 1; ext i : 1
  by_cases h : i = idx <;> simp [f, h, gaussianReal_map_neg]

private theorem integral_zero_of_odd_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (idx : ι) {F : (ι → ℝ) → ℝ} (hodd : ∀ u : ι → ℝ, F (witnessFlipEquiv idx u) = -F u) :
    ∫ u, F u ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  have hcomp := (measurePreserving_witnessFlipEquiv idx).integral_comp' F
  simp only [hodd, integral_neg] at hcomp
  linarith

private theorem integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_eq_sub (memLp_id_gaussianReal 2) (μ := gaussianReal 0 1)
  have hv1 : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  have hm0 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [hv1] at hvar
  simp only [Pi.pow_apply, id_eq, hm0] at hvar
  norm_num at hvar
  linarith

private theorem integral_pi_coord_sq {ι : Type*} [Fintype ι] (idx : ι) :
    ∫ u : ι → ℝ, (u idx) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
  classical
  let f : ι → ℝ → ℝ := fun i x ↦ if i = idx then x ^ 2 else 1
  have hprod : (fun u : ι → ℝ ↦ (u idx) ^ 2) = fun u : ι → ℝ ↦ ∏ i : ι, f i (u i) := by
    ext u
    rw [Finset.prod_eq_single idx (fun i _ hi ↦ by simp [f, hi]) (by simp)]
    simp [f]
  rw [hprod, integral_fintype_prod_eq_prod f]
  rw [Finset.prod_eq_single idx (fun i _ hi ↦ by simp [f, hi]) (by simp)]
  simp [f, integral_sq_gaussianReal_zero_one]

private theorem integral_pi_coord_sq_mul_sq {ι : Type*} [Fintype ι]
    {a b : ι} (hab : a ≠ b) :
    ∫ u : ι → ℝ, (u a) ^ 2 * (u b) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
  classical
  let f : ι → ℝ → ℝ := fun i x ↦ if i = a then x ^ 2 else if i = b then x ^ 2 else 1
  have hprod : (fun u : ι → ℝ ↦ (u a) ^ 2 * (u b) ^ 2) =
      fun u : ι → ℝ ↦ ∏ i : ι, f i (u i) := by
    ext u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase a).erase b, f i (u i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [f, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1, (Finset.mem_erase.mp hi).1]
    simp [f, hab.symm, hrest]
  rw [hprod, integral_fintype_prod_eq_prod f]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  by_cases hia : i = a
  · simp [f, hia, integral_sq_gaussianReal_zero_one]
  · by_cases hib : i = b <;> simp [f, hia, hib, integral_sq_gaussianReal_zero_one]

/-- Zero-lag HAC kernel `k(x) = 1` at `x = 0` and `0` elsewhere, used in independent linear IV
models. -/
def zeroLagKernel (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

theorem zeroLagKernel_def (x : ℝ) : zeroLagKernel x = if x = 0 then 1 else 0 :=
  rfl

/-- `zeroLagKernel` belongs to the repaired `IsStandardHACKernel` class. -/
theorem isStandardHACKernel_zeroLagKernel : IsStandardHACKernel zeroLagKernel := by
  have hae : zeroLagKernel =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hset : {x : ℝ | ¬ zeroLagKernel x = (0 : ℝ → ℝ) x} = {(0 : ℝ)} := by
      ext x; by_cases hx : x = 0 <;> simp [zeroLagKernel, hx]
    rw [hset, Real.volume_singleton]
  refine ⟨fun x ↦ ?_, by simp [zeroLagKernel], fun x ↦ ?_,
    (integrable_zero ℝ ℝ volume).congr hae.symm, fun ξ ↦ ?_⟩
  · by_cases hx : x = 0 <;> simp [zeroLagKernel, hx]
  · by_cases hx : x = 0
    · simp [zeroLagKernel, hx]
    · simp [zeroLagKernel, hx, neg_ne_zero.mpr hx]
  · have hint0 : ∫ x : ℝ, (zeroLagKernel x : ℂ) * cexp (I * (ξ : ℂ) * (x : ℂ)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      simp [hx]
    simp [hint0]

/-- Concrete intended-domain non-vacuity witness for the strongly identified linear IV model with
`d = 2`, `d_β = 1`, `d_γ = 1`: instruments `z_{n,t} \in \mathbb{R}^2` satisfy `E[z z'] = I_2`,
control `w_{n,t} = \pi_w' z_{n,t}` uses `\pi_w = (1, 0)' \ne 0`, structural shock
`\varepsilon_{n,t} \sim N(0, 1)` is independent of `z_{n,t}`, `\Theta = [-2, 2] \times [-2, 2]`,
`\beta_{n,0} = 0`, `\gamma_{n,0} = 0`, `k = \mathbf{1}_{\{0\}}`, `a_n = 1`, `HoldsNullMomentCond`
holds, `piGamma` has full column rank `1`, and `\Omega_{\mathrm{lim}} = I_2` is positive definite
and equals `popLongRunVar` for all `n \ge 1`. -/
theorem exists_stronglyIdentified_linearIV_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ℕ → Measure Ω)
      (_ : ∀ n, IsProbabilityMeasure (P n))
      (y x : ℕ → ℕ → Ω → ℝ) (w : ℕ → ℕ → Ω → Fin 1 → ℝ) (z : ℕ → ℕ → Ω → Fin 2 → ℝ)
      (ε : ℕ → ℕ → Ω → ℝ),
      let Θ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
        Set.Icc (-2 : Fin 1 → ℝ) 2 ×ˢ Set.Icc (-2 : Fin 1 → ℝ) 2
      let β₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
      let γ₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
      let subseq : ℕ → ℕ := fun m ↦ m + 1
      let k : ℝ → ℝ := fun u ↦ if u = 0 then 1 else 0
      let a : ℕ → ℝ := fun _ ↦ 1
      let ΩLim : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
      (∀ n t ω, w n t ω 0 = (![1, 0] : Fin 2 → ℝ) ⬝ᵥ z n t ω ∧
        y n t ω = x n t ω * β₀ n 0 + w n t ω ⬝ᵥ γ₀ n + ε n t ω) ∧
      (∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
        (Matrix.of fun i j : Fin 2 ↦ ∫ ω, z n t ω i * z n t ω j ∂P n) = 1 ∧
          HasLaw (ε n t) (gaussianReal 0 1) (P n) ∧
          IndepFun (z n t) (ε n t) (P n)) ∧
      IsStandardHACKernel k ∧
      (∀ n β γ ω, hacLongRunVar k a (linearIVMoment y x w z) n β γ ω =
        Matrix.of fun i j ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
          linearIVMoment y x w z n t β γ ω i * linearIVMoment y x w z n t β γ ω j) ∧
      HoldsNullMomentCond P Θ (linearIVMoment y x w z) (linearIVMomentJac w z)
        β₀ γ₀ subseq 0 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        Function.Injective (piGamma (P n) (linearIVMomentJac w z) β₀ γ₀ n).mulVec) ∧
      (ΩLim 0 0).PosDef ∧
      (∀ n : ℕ, 1 ≤ n →
        popLongRunVar (P n) (linearIVMoment y x w z) n (β₀ n) (γ₀ n) = ΩLim 0 0) := by
  let Ω := ℕ → Fin 3 → ℝ
  let P : ℕ → Measure Ω := fun n ↦ (witnessPiMeasure n).map (witnessEmbedSample n)
  have hProb : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    have hPi : IsProbabilityMeasure (witnessPiMeasure n) := by
      dsimp [witnessPiMeasure]; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_witnessEmbedSample n).aemeasurable).mpr
      hPi
  let z : ℕ → ℕ → Ω → Fin 2 → ℝ := fun _ t ω i ↦ ω t ⟨i.1, by omega⟩
  let ε : ℕ → ℕ → Ω → ℝ := fun _ t ω ↦ ω t 2
  let x : ℕ → ℕ → Ω → ℝ := fun _ _ _ ↦ 0
  let w : ℕ → ℕ → Ω → Fin 1 → ℝ := fun n t ω _ ↦ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ z n t ω
  let y : ℕ → ℕ → Ω → ℝ := fun n t ω ↦ ε n t ω
  refine ⟨Ω, inferInstance, P, hProb, y, x, w, z, ε, ?_⟩
  dsimp only
  let Θ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    Set.Icc (-2 : Fin 1 → ℝ) 2 ×ˢ Set.Icc (-2 : Fin 1 → ℝ) 2
  let β₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let γ₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let subseq : ℕ → ℕ := fun m ↦ m + 1
  have hhac : ∀ n β γ ω, hacLongRunVar (fun u : ℝ ↦ if u = 0 then 1 else 0) (fun _ : ℕ ↦ 1)
      (linearIVMoment y x w z) n β γ ω =
      Matrix.of fun i j ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        linearIVMoment y x w z n t β γ ω i * linearIVMoment y x w z n t β γ ω j := by
    intro n β γ ω; ext i j
    simp only [hacLongRunVar_apply, of_apply, div_one]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    rw [Finset.sum_eq_single t (fun s _ hst ↦ ?_) (fun h ↦ absurd ht h)]
    · simp
    · simp [sub_ne_zero.mpr (Nat.cast_injective.ne hst.symm)]
  have hcoord : ∀ (t : ℕ) (c : Fin 3), Measurable (fun ω : Ω ↦ ω t c) := fun t c ↦
    (measurable_pi_apply (X := fun _ : Fin 3 ↦ ℝ) c).comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 3 → ℝ) t)
  have hint_map : ∀ (n : ℕ) {F : Ω → ℝ}, Measurable F →
      ∫ ω, F ω ∂P n = ∫ u, F (witnessEmbedSample n u) ∂witnessPiMeasure n := fun n {F} hF ↦
    integral_map (measurable_witnessEmbedSample n).aemeasurable hF.aestronglyMeasurable
  have hg0 : ∀ n t ω (i : Fin 2),
      linearIVMoment y x w z n t (β₀ n) (γ₀ n) ω i = ω t 2 * ω t ⟨i.1, by omega⟩ :=
    fun _ _ _ _ ↦ by simp [linearIVMoment_apply, y, x, z, ε, β₀, γ₀]
  have hdgp : ∀ n t ω, w n t ω 0 = (![1, 0] : Fin 2 → ℝ) ⬝ᵥ z n t ω ∧
      y n t ω = x n t ω * β₀ n 0 + w n t ω ⬝ᵥ γ₀ n + ε n t ω := fun _ _ _ ↦
    ⟨rfl, by simp [y, x, β₀, γ₀]⟩
  have hinputs : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (Matrix.of fun i j : Fin 2 ↦ ∫ ω, z n t ω i * z n t ω j ∂P n) = 1 ∧
        HasLaw (ε n t) (gaussianReal 0 1) (P n) ∧ IndepFun (z n t) (ε n t) (P n) := by
    intro n t _ ht
    have htn : t < n + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have hm_ij : Measurable (fun ω : Ω ↦ z n t ω i * z n t ω j) :=
        Measurable.mul (hcoord t _) (hcoord t _)
      rw [of_apply, Matrix.one_apply, hint_map n hm_ij]
      simp only [z, witnessEmbedSample, htn, ↓reduceDIte]
      fin_cases i <;> fin_cases j
      · simp_rw [← sq]
        simpa [witnessPiMeasure] using
          integral_pi_coord_sq (ι := Fin (n + 1) × Fin 3) (⟨t, htn⟩, (0 : Fin 3))
      · exact integral_zero_of_odd_coord (⟨t, htn⟩, (0 : Fin 3)) fun u ↦ by simp
      · exact integral_zero_of_odd_coord (⟨t, htn⟩, (1 : Fin 3)) fun u ↦ by simp
      · simp_rw [← sq]
        simpa [witnessPiMeasure] using
          integral_pi_coord_sq (ι := Fin (n + 1) × Fin 3) (⟨t, htn⟩, (1 : Fin 3))
    · refine ⟨(hcoord t 2).aemeasurable, ?_⟩
      rw [Measure.map_map (hcoord t 2) (measurable_witnessEmbedSample n)]
      have hcomp : ε n t ∘ witnessEmbedSample n = Function.eval (⟨t, htn⟩, (2 : Fin 3)) := by
        ext u; simp [ε, witnessEmbedSample, htn]
      rw [hcomp]
      exact (measurePreserving_eval (fun _ : Fin (n + 1) × Fin 3 ↦ gaussianReal 0 1)
        (⟨t, htn⟩, 2)).map_eq
    · let S : Finset (Fin (n + 1) × Fin 3) := {(⟨t, htn⟩, 0), (⟨t, htn⟩, 1)}
      let T : Finset (Fin (n + 1) × Fin 3) := {(⟨t, htn⟩, 2)}
      have hST : Disjoint S T := Finset.disjoint_left.mpr fun idx hS hT ↦ by
        simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hS hT
        rcases hS with rfl | rfl <;> simp at hT
      have hiind : iIndepFun (fun idx (u : Fin (n + 1) × Fin 3 → ℝ) ↦ u idx)
          (witnessPiMeasure n) := by
        simpa [witnessPiMeasure] using
          iIndepFun_pi (μ := fun _ : Fin (n + 1) × Fin 3 ↦ gaussianReal 0 1)
            (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
      have hfin := hiind.indepFun_finset S T hST (fun idx ↦ measurable_pi_apply idx)
      let decodeZ : (S → ℝ) → (Fin 2 → ℝ) := fun f i ↦
        if i = 0 then f ⟨(⟨t, htn⟩, 0), by simp [S]⟩ else f ⟨(⟨t, htn⟩, 1), by simp [S]⟩
      let decodeEps : (T → ℝ) → ℝ := fun g ↦ g ⟨(⟨t, htn⟩, 2), by simp [T]⟩
      have hdZ : Measurable decodeZ := measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = 0
        · simpa [decodeZ, hi] using measurable_pi_apply (⟨(⟨t, htn⟩, 0), by simp [S]⟩ : S)
        · simpa [decodeZ, hi] using measurable_pi_apply (⟨(⟨t, htn⟩, 1), by simp [S]⟩ : S)
      have hdEps : Measurable decodeEps :=
        measurable_pi_apply (⟨(⟨t, htn⟩, 2), by simp [T]⟩ : T)
      have hind_pi := hfin.comp hdZ hdEps
      have hmeas_z : Measurable (z n t) := measurable_pi_iff.mpr fun i ↦ hcoord t _
      have hmeas_e : Measurable (ε n t) := hcoord t 2
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s₁ s₂ hs₁ hs₂
      rw [Measure.map_apply (measurable_witnessEmbedSample n)
          ((hs₁.preimage hmeas_z).inter (hs₂.preimage hmeas_e)),
        Measure.map_apply (measurable_witnessEmbedSample n) (hs₁.preimage hmeas_z),
        Measure.map_apply (measurable_witnessEmbedSample n) (hs₂.preimage hmeas_e)]
      have hz_eq : z n t ∘ witnessEmbedSample n =
          decodeZ ∘ fun (u : Fin (n + 1) × Fin 3 → ℝ) (idx : S) ↦ u idx.1 := by
        ext u i; fin_cases i <;> simp [z, witnessEmbedSample, htn, decodeZ]
      have he_eq : ε n t ∘ witnessEmbedSample n =
          decodeEps ∘ fun (u : Fin (n + 1) × Fin 3 → ℝ) (idx : T) ↦ u idx.1 := by
        ext u; simp [ε, witnessEmbedSample, htn, decodeEps]
      change witnessPiMeasure n
          ((z n t ∘ witnessEmbedSample n) ⁻¹' s₁ ∩ (ε n t ∘ witnessEmbedSample n) ⁻¹' s₂) =
        witnessPiMeasure n ((z n t ∘ witnessEmbedSample n) ⁻¹' s₁) *
          witnessPiMeasure n ((ε n t ∘ witnessEmbedSample n) ⁻¹' s₂)
      rw [hz_eq, he_eq]
      exact indepFun_iff_measure_inter_preimage_eq_mul.mp hind_pi s₁ s₂ hs₁ hs₂
  have hIcc_compact : IsCompact (Set.Icc (-2 : Fin 1 → ℝ) 2) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_Icc ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)]
    refine ⟨2, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (x := v) (by norm_num : (0 : ℝ) ≤ 2)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hlo : -2 ≤ v i := by simpa using hv.1 i
      have hhi : v i ≤ 2 := by simpa using hv.2 i
      exact ⟨hlo, hhi⟩
  have h0_int_Icc : (0 : Fin 1 → ℝ) ∈ interior (Set.Icc (-2 : Fin 1 → ℝ) 2) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Fin 1 → ℝ) zero_lt_one) fun v hv ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hv
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have habs : |v i| < 1 := by
        simpa using (norm_le_pi_norm v i).trans_lt hv
      simp only [Pi.neg_apply, Pi.ofNat_apply]
      linarith [abs_lt.mp habs]
    · have habs : |v i| < 1 := by
        simpa using (norm_le_pi_norm v i).trans_lt hv
      simp only [Pi.ofNat_apply]
      linarith [abs_lt.mp habs]
  have h0_int : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ interior Θ := by
    rw [show Θ = Set.Icc (-2 : Fin 1 → ℝ) 2 ×ˢ Set.Icc (-2 : Fin 1 → ℝ) 2 from rfl,
      interior_prod_eq]
    exact ⟨h0_int_Icc, h0_int_Icc⟩
  have hNull : HoldsNullMomentCond P Θ (linearIVMoment y x w z) (linearIVMomentJac w z)
      β₀ γ₀ subseq 0 0 := by
    refine ⟨hIcc_compact.prod hIcc_compact,
      fun n t ω β ↦ (linearIVMoment_fderiv y x w z n t β ω).1,
      fun n t ω β γ i j ↦ (linearIVMoment_fderiv y x w z n t β ω).2 γ i j,
      fun _ ↦ h0_int, ?_, fun _ _ hm ↦ Nat.add_lt_add_right hm 1, tendsto_const_nhds, h0_int⟩
    intro n _ i
    have hsum0 : ∑ t ∈ Finset.Icc 1 n,
        ∫ ω, linearIVMoment y x w z n t (β₀ n) (γ₀ n) ω i ∂P n = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have htn : t < n + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
        simp_rw [hg0]
        have hm_g : Measurable (fun ω : Ω ↦ ω t 2 * ω t ⟨i.1, by omega⟩) :=
          Measurable.mul (hcoord t 2) (hcoord t _)
        rw [hint_map n hm_g]
        simp only [witnessEmbedSample, htn, ↓reduceDIte]
        exact integral_zero_of_odd_coord (⟨t, htn⟩, 2) fun u ↦ by
          have hne : (⟨i.1, by omega⟩ : Fin 3) ≠ 2 := by fin_cases i <;> simp
          simp [hne]
    rw [hsum0, mul_zero]
  have hRank : ∀ n : ℕ, 1 ≤ n →
      Function.Injective (piGamma (P n) (linearIVMomentJac w z) β₀ γ₀ n).mulVec := by
    intro n hn v₁ v₂ hv
    have hrow0 := congrFun hv 0
    have hpi00 : piGamma (P n) (linearIVMomentJac w z) β₀ γ₀ n 0 0 = -1 := by
      rw [piGamma_def, of_apply]
      have hjac00 : ∀ t ω, linearIVMomentJac w z n t (β₀ n) (γ₀ n) ω 0 0 = -((ω t 0) ^ 2) :=
        fun t ω ↦ by
          simp [linearIVMomentJac_apply, w, z, dotProduct, Fin.sum_univ_two, sq]
      have hterm : ∀ t ∈ Finset.Icc 1 n,
          ∫ ω, linearIVMomentJac w z n t (β₀ n) (γ₀ n) ω 0 0 ∂P n = -1 := by
        intro t ht
        have htn : t < n + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
        simp_rw [hjac00]
        have hm_j : Measurable (fun ω : Ω ↦ -((ω t 0) ^ 2)) :=
          Measurable.neg (Measurable.pow_const (hcoord t 0) 2)
        rw [hint_map n hm_j]
        simp only [witnessEmbedSample, htn, ↓reduceDIte, integral_neg]
        exact neg_inj.mpr (integral_pi_coord_sq (ι := Fin (n + 1) × Fin 3) (⟨t, htn⟩, 0))
      rw [Finset.sum_congr rfl hterm]
      have hcard : (Finset.Icc 1 n).card = n := by simp
      simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    simp only [mulVec, dotProduct, Fin.sum_univ_one, hpi00] at hrow0
    ext j; rw [Subsingleton.elim j 0]; linarith
  have hPopVar : ∀ n : ℕ, 1 ≤ n →
      popLongRunVar (P n) (linearIVMoment y x w z) n (β₀ n) (γ₀ n) = 1 := by
    intro n hn
    ext i j
    rw [popLongRunVar_apply]
    have hts : ∀ t ∈ Finset.Icc 1 n, ∀ s ∈ Finset.Icc 1 n,
        ∫ ω, linearIVMoment y x w z n t (β₀ n) (γ₀ n) ω i *
          linearIVMoment y x w z n s (β₀ n) (γ₀ n) ω j ∂P n =
        if t = s then (if i = j then 1 else 0) else 0 := by
      intro t ht s hs
      have htn : t < n + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
      have hsn : s < n + 1 := by have := (Finset.mem_Icc.mp hs).2; omega
      simp_rw [hg0]
      have hm_p : Measurable (fun ω : Ω ↦
          (ω t 2 * ω t ⟨i.1, by omega⟩) * (ω s 2 * ω s ⟨j.1, by omega⟩)) :=
        Measurable.mul (Measurable.mul (hcoord t 2) (hcoord t _))
          (Measurable.mul (hcoord s 2) (hcoord s _))
      rw [hint_map n hm_p]
      simp only [witnessEmbedSample, htn, hsn, ↓reduceDIte]
      by_cases hts_eq : t = s
      · subst hts_eq
        simp only [↓reduceIte]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hsq : (fun u : Fin (n + 1) × Fin 3 → ℝ ↦
              (u (⟨t, htn⟩, 2) * u (⟨t, htn⟩, ⟨i.1, by omega⟩)) *
                (u (⟨t, htn⟩, 2) * u (⟨t, htn⟩, ⟨i.1, by omega⟩))) =
              fun u ↦ (u (⟨t, htn⟩, 2)) ^ 2 * (u (⟨t, htn⟩, ⟨i.1, by omega⟩)) ^ 2 := by
            ext u; ring
          rw [hsq]
          exact integral_pi_coord_sq_mul_sq fun heq ↦ by
            fin_cases i <;> simp at heq
        · simp only [hij, ↓reduceIte]
          exact integral_zero_of_odd_coord (⟨t, htn⟩, ⟨i.1, by omega⟩) fun u ↦ by
            have hi2 : (2 : Fin 3) ≠ ⟨i.1, by omega⟩ := by fin_cases i <;> simp
            have hji : (⟨j.1, by omega⟩ : Fin 3) ≠ ⟨i.1, by omega⟩ :=
              Fin.ne_of_val_ne fun hc ↦ hij (Fin.ext hc.symm)
            simp only [witnessFlipEquiv_apply, Prod.mk.injEq, true_and, hi2, hji, ↓reduceIte]
            ring
      · simp only [hts_eq, ↓reduceIte]
        have hts_fin : (⟨s, hsn⟩ : Fin (n + 1)) ≠ ⟨t, htn⟩ :=
          Fin.ne_of_val_ne (Ne.symm hts_eq)
        exact integral_zero_of_odd_coord (⟨t, htn⟩, 2) fun u ↦ by
          have hi2 : (⟨i.1, by omega⟩ : Fin 3) ≠ 2 := by fin_cases i <;> simp
          simp only [witnessFlipEquiv_apply, Prod.mk.injEq, hts_fin, false_and, true_and, hi2,
            ↓reduceIte]
          ring
    have houter : ∀ t ∈ Finset.Icc 1 n,
        ∑ s ∈ Finset.Icc 1 n,
          ∫ ω, linearIVMoment y x w z n t (β₀ n) (γ₀ n) ω i *
            linearIVMoment y x w z n s (β₀ n) (γ₀ n) ω j ∂P n =
        if i = j then 1 else 0 := fun t ht ↦ by
      rw [Finset.sum_congr rfl fun s hs ↦ hts t ht s hs,
        Finset.sum_eq_single t (fun s _ hst ↦ by simp [hst.symm]) (fun h ↦ absurd ht h)]
      simp
    rw [Finset.sum_congr rfl houter]
    have hcard : (Finset.Icc 1 n).card = n := by simp
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, Finset.sum_const, hcard, hn0]
  exact ⟨hdgp, hinputs, isStandardHACKernel_zeroLagKernel, hhac, hNull, hRank, Matrix.PosDef.one,
    hPopVar⟩

end NonVacuityWitness

end Papers.arxiv_2507_01167
