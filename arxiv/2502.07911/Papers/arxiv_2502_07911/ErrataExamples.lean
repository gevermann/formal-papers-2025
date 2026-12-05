module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.ExamplesInhomogeneous
public import Papers.arxiv_2502_07911.ExamplesIteratedGaussianCov
public import Papers.arxiv_2502_07911.ExamplesIteratedKernel
public import Papers.arxiv_2502_07911.ExamplesStationary
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2502_07911.ExamplesConvolution
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Section 4 Formula Discrepancy Counterexamples (Subsections 4.4, 4.5, and 4.6)

This module provides explicit, machine-checked counterexamples under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for the formula discrepancies in
Subsections 4.4, 4.5, and 4.6 of `arXiv:2502.07911v1`:
1. In Subsection 4.4 (`foup_arxiv.tex`, lines 712, 722, 726), including the extra prefactor
   $e^{-\Lambda t}$ on $U_t$ breaks stationarity, and writing $S_t = e^{-\Lambda t} U_0 + U_t$
   (with $+$ cross terms in $\mathrm{Cov}(S_t)$) violates $S_0 = 0$.
2. In Subsection 4.5 (`foup_arxiv.tex`, lines 783 and 803), writing $\mathcal{R}_D(s - v)$ with the
   outer kernel variables in the double integral instead of $\mathcal{R}_D(v - u)$ alters the
   off-diagonal entries of $\Sigma$ when $m \ge 2$ and $\mathcal{R}_D$ is asymmetric.
3. In Subsection 4.6 (`foup_arxiv.tex`, line 822), omitting the factor $\varepsilon^2$ on the
   marginal variance of $X^\varepsilon_t(x)$ disagrees with the exact Gaussian law of equation (4.8)
   for $\varepsilon \neq \pm 1$.

## Main declarations

- `errata_subsec4_4_stationary_prefactor_and_plus_sign_counterexample`
- `errata_prop4_5_double_integral_lag_sign_counterexample`
- `errata_subsec4_6_inhomogeneous_variance_missing_eps_sq_counterexample`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Subsection 4.4 Stationary Prefactor and Sign Relation Counterexample -/

section Subsec44Errata

/-- For $m = 1$, $\Lambda = 1$, $P = \mathcal{N}(0, 1)$, and stationary-increment continuous driver
$D_t(\omega) = t \omega$, the repaired convolution $U_t = \mathrm{stationaryOUConv}\;\Lambda\;D\;t$
is stationary (`P.map (U t) = P.map (U 0)`) and $S_t = U_t - e^{-\Lambda t} U_0$ satisfies
$S_0 = 0$, whereas multiplying $U_t$ by the extra factor $e^{-\Lambda t}$ (line 712) breaks
stationarity (`P.map (e^{-\Lambda \cdot 1} U_1) ≠ P.map (e^{-\Lambda \cdot 0} U_0)`), writing
$e^{-\Lambda t} U_0 + U_t$ (line 722) fails $S_0 = 0$, and the $+$-sign covariance formula (line
726) evaluates at $t = 0$ to $4 \neq 0 = \mathrm{Cov}(S_0)$. -/
theorem errata_subsec4_4_stationary_prefactor_and_plus_sign_counterexample :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let D : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ t • ω
    let U : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := stationaryOUConv Λ D
    let S : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := pathwiseStochasticConv Λ D
    (-Λ).IsHurwitzStable ∧
      (∀ t : ℝ, P.map (U t) = P.map (U 0)) ∧
      P.map (fun ω ↦ linearDriftFlow Λ 1 (U 1 ω)) ≠
        P.map (fun ω ↦ linearDriftFlow Λ 0 (U 0 ω)) ∧
      P.map (fun ω ↦ linearDriftFlow Λ 0 (U 0 ω) + U 0 ω) ≠ P.map (S 0) ∧
      (let E := NormedSpace.exp (-(0 : ℝ) • Λ)
       let R₀ := TauCeti.covMatrix (P.map (U 0))
       R₀ + E * R₀ * Eᵀ + E * R₀ + R₀ᵀ * Eᵀ ≠ TauCeti.covMatrix (P.map (S 0))) := by
  intro Λ P D U S
  obtain ⟨hΛ, _, hU_eq, _, _, _, _, _⟩ := stationaryOU_cutoff_witness
  have hU_pt (t : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) : U t ω = ω := hU_eq t ω
  have hU_fun (t : ℝ) : U t = id := funext (hU_pt t)
  have hP1 : P = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    multivariateGaussian_zero_one.symm
  have hflow1 (ω : EuclideanSpace ℝ (Fin 1)) :
      linearDriftFlow Λ 1 ω = Real.exp (-1) • ω := by
    ext i
    have hof := congrFun (ofLp_linearDriftFlow Λ 1 ω) i
    rw [show -(1 : ℝ) • Λ = (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by simp [Λ],
      Matrix.exp_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hof
    exact hof
  have hstat : ∀ t : ℝ, P.map (U t) = P.map (U 0) := fun t ↦ by rw [hU_fun t, hU_fun 0]
  have hcov_smul (c : ℝ) :
      cov[fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0, fun z ↦ z 0;
        P.map (fun ω : EuclideanSpace ℝ (Fin 1) ↦ c • ω)] = c ^ 2 := by
    have hmap : P.map (fun ω : EuclideanSpace ℝ (Fin 1) ↦ c • ω) =
        multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      have hv := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 1)) Matrix.PosSemidef.one 0 c
      simpa only [hP1, zero_add, smul_zero, add_zero] using hv
    rw [hmap, covariance_eval_multivariateGaussian (Matrix.PosSemidef.one.smul (sq_nonneg c)) 0 0]
    simp
  have hnonstat : P.map (fun ω ↦ linearDriftFlow Λ 1 (U 1 ω)) ≠
      P.map (fun ω ↦ linearDriftFlow Λ 0 (U 0 ω)) := fun heq ↦ by
    have hf1 : (fun ω ↦ linearDriftFlow Λ 1 (U 1 ω)) = fun ω ↦ Real.exp (-1) • ω :=
      funext fun ω ↦ by rw [hU_pt 1 ω, hflow1 ω]
    have hf0 : (fun ω ↦ linearDriftFlow Λ 0 (U 0 ω)) = fun ω ↦ (1 : ℝ) • ω :=
      funext fun ω ↦ by rw [linearDriftFlow_zero_time, hU_pt 0 ω, one_smul]
    rw [hf1, hf0] at heq
    have hc := congrArg (fun μ ↦ cov[fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0, fun z ↦ z 0; μ]) heq
    dsimp only at hc
    rw [hcov_smul (Real.exp (-1)), hcov_smul 1] at hc
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith [Real.exp_pos (-1)]
  have hS0_map : P.map (S 0) = Measure.dirac 0 := by
    rw [show S 0 = fun _ ↦ 0 from funext (pathwiseStochasticConv_zero Λ D),
      Measure.map_const, measure_univ, one_smul]
  have hcov_dirac : cov[fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0, fun z ↦ z 0;
      (Measure.dirac 0 : Measure (EuclideanSpace ℝ (Fin 1)))] = 0 := by
    simp [covariance]
  have hplus_ne : P.map (fun ω ↦ linearDriftFlow Λ 0 (U 0 ω) + U 0 ω) ≠ P.map (S 0) :=
    fun heq ↦ by
      have hf2 : (fun ω ↦ linearDriftFlow Λ 0 (U 0 ω) + U 0 ω) = fun ω ↦ (2 : ℝ) • ω :=
        funext fun ω ↦ by rw [linearDriftFlow_zero_time, hU_pt 0 ω, two_smul]
      rw [hf2, hS0_map] at heq
      have hc := congrArg (fun μ ↦ cov[fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0, fun z ↦ z 0; μ]) heq
      dsimp only at hc
      rw [hcov_smul 2, hcov_dirac] at hc
      norm_num at hc
  refine ⟨hΛ, hstat, hnonstat, hplus_ne, ?_⟩
  dsimp only
  intro hmat
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hmat
  have hR0 : TauCeti.covMatrix (P.map (U 0)) 0 0 = 1 := by
    rw [hU_fun 0, Measure.map_id, TauCeti.covMatrix_apply, hP1,
      covariance_eval_multivariateGaussian Matrix.PosSemidef.one 0 0]
    simp
  have hS0_cov : TauCeti.covMatrix (P.map (S 0)) 0 0 = 0 := by
    rw [hS0_map, TauCeti.covMatrix_apply, hcov_dirac]
  have hE : NormedSpace.exp (-(0 : ℝ) • Λ) = 1 := by simp
  simp only [hE, one_mul, mul_one, Matrix.transpose_one, Matrix.add_apply,
    Matrix.transpose_apply, hR0, hS0_cov] at h00
  norm_num at h00

end Subsec44Errata

/-! ### 2. Subsection 4.5 Double-Integral Covariance Lag Sign Counterexample -/

section Subsec45DoubleIntegralErrata

private lemma hasDerivAt_toLp_two {f : ℝ → Fin 2 → ℝ} {f' : Fin 2 → ℝ} {s : ℝ}
    (hf : ∀ k : Fin 2, HasDerivAt (fun u ↦ f u k) (f' k) s) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 (f u)) (WithLp.toLp 2 f') s :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm :
    (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr hf)

private lemma linearDriftFlow_diag_two (d : Fin 2 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    linearDriftFlow (Matrix.diagonal d) t x =
      WithLp.toLp 2 fun k ↦ Real.exp (-d k * t) * x k := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal d)
  let h : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 fun k ↦ Real.exp (-d k * s) * x k
  have hsol : ODE.IsLinearSol A 0 h := ODE.isLinearSol_iff.mpr fun s ↦ by
    rw [Pi.zero_apply, add_zero]
    have hA : A (h s) = WithLp.toLp 2 fun k ↦ -d k * (Real.exp (-d k * s) * x k) := by
      ext k; simp [A, h, Matrix.mulVec_diagonal]
    rw [hA]
    exact hasDerivAt_toLp_two fun k ↦
      (((hasDerivAt_id' s).const_mul (-d k)).exp.mul_const (x k)).congr_deriv (by ring)
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  have h0 : h 0 = x := by ext k; simp [h]
  rw [sub_zero, h0, smul_neg, ← neg_smul] at heq
  rw [linearDriftFlow_def]; exact heq.symm

private lemma iteratedOUKernel_diag_one_two (u : ℝ) :
    iteratedOUKernel (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) u =
      Matrix.diagonal ![Real.exp (-u), 2 * Real.exp (-2 * u)] := by
  let d : Fin 2 → ℝ := ![1, 2]
  have hexp : NormedSpace.exp (-u • Matrix.diagonal d) =
      Matrix.diagonal fun k ↦ Real.exp (-d k * u) := by
    ext i j
    let ej : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single j 1)
    have h1 := congrFun (ofLp_linearDriftFlow (Matrix.diagonal d) u ej) i
    rw [linearDriftFlow_diag_two d u ej] at h1
    simpa [ej, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Pi.single_apply] using h1.symm
  rw [iteratedOUKernel_def, hexp, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [d]

private lemma laplace_cos_and_sin {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.cos u = a / (a ^ 2 + 1)) ∧
      (∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.sin u = 1 / (a ^ 2 + 1)) := by
  have hden : 0 < a ^ 2 + 1 := by positivity
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  refine ⟨?_, ?_⟩
  · let f (u : ℝ) : ℝ := -(Real.exp (-a * u) * (a * Real.cos u - Real.sin u)) / (a ^ 2 + 1)
    have hderiv (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) :
        HasDerivAt f (Real.exp (-a * u) * Real.cos u) u := by
      have hd := ((((Real.hasDerivAt_exp (-a * u)).comp u ((hasDerivAt_id u).const_mul (-a))).mul
        (((Real.hasDerivAt_cos u).const_mul a).sub (Real.hasDerivAt_sin u)))).neg.div_const
          (a ^ 2 + 1)
      refine hd.congr_deriv ?_
      simp only [Function.comp_def, Pi.sub_apply]
      field_simp [hden.ne']; ring
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.cos u)
        (Ioi (0 : ℝ)) volume :=
      hint_exp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one u))
    have hlim : Tendsto f atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun u ↦ ?_) (tendsto_const_mul_exp_neg_atTop ((a + 1) / (a ^ 2 + 1)) ha))
      rw [Real.norm_eq_abs,
        show f u = -(Real.exp (-a * u) * (a * Real.cos u - Real.sin u)) / (a ^ 2 + 1) from rfl,
        abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
      have hnum : |a * Real.cos u - Real.sin u| ≤ a + 1 :=
        (abs_sub _ _).trans (by
          rw [abs_mul, abs_of_pos ha]
          linarith [mul_le_of_le_one_right ha.le (Real.abs_cos_le_one u), Real.abs_sin_le_one u])
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le) hden.le).trans_eq (by ring)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 hlim]
    simp only [f, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero,
      one_mul]
    ring
  · let f (u : ℝ) : ℝ := -(Real.exp (-a * u) * (a * Real.sin u + Real.cos u)) / (a ^ 2 + 1)
    have hderiv (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) :
        HasDerivAt f (Real.exp (-a * u) * Real.sin u) u := by
      have hd := ((((Real.hasDerivAt_exp (-a * u)).comp u ((hasDerivAt_id u).const_mul (-a))).mul
        (((Real.hasDerivAt_sin u).const_mul a).add (Real.hasDerivAt_cos u)))).neg.div_const
          (a ^ 2 + 1)
      refine hd.congr_deriv ?_
      simp only [Function.comp_def, Pi.add_apply]
      field_simp [hden.ne']; ring
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.sin u)
        (Ioi (0 : ℝ)) volume :=
      hint_exp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one u))
    have hlim : Tendsto f atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun u ↦ ?_) (tendsto_const_mul_exp_neg_atTop ((a + 1) / (a ^ 2 + 1)) ha))
      rw [Real.norm_eq_abs,
        show f u = -(Real.exp (-a * u) * (a * Real.sin u + Real.cos u)) / (a ^ 2 + 1) from rfl,
        abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
      have hnum : |a * Real.sin u + Real.cos u| ≤ a + 1 :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_pos ha]
          linarith [mul_le_of_le_one_right ha.le (Real.abs_sin_le_one u), Real.abs_cos_le_one u])
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le) hden.le).trans_eq (by ring)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 hlim]
    simp only [f, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_add]
    ring

/-- In dimension $m = 2$ with Hurwitz-stable $\Lambda = \mathrm{diag}(1, 2)$ and stationary
centered continuous planar rotation Gaussian driver $D_t(\omega) = R_t \omega$
($\omega \sim \mathcal{N}(0, I_2)$, $\mathcal{R}_D(s) = \begin{pmatrix} \cos s & -\sin s \\
\sin s & \cos s \end{pmatrix}$), the double integral in $\Sigma$ with repaired lag
$\mathcal{R}_D(v - u)$ has $(0, 1)$-entry $+1/5$ (giving $\Sigma_{0,1} = +1/10$), whereas
writing $\mathcal{R}_D(u - v)$ (`foup_arxiv.tex`, lines 783 and 803) flips the sign to $-1/5$
(giving $-3/10 \neq \Sigma_{0,1}$), to which $\mathrm{Cov}(S_t)$ does not converge. -/
theorem errata_prop4_5_double_integral_lag_sign_counterexample :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.cos s else -Real.sin s)
        else (if j = 0 then Real.sin s else Real.cos s)
    let D : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (R t) ω
    let K := iteratedOUKernel Λ
    let SigmaFlipped : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      R 0 i j - (∫ u in Ioi (0 : ℝ), (R u * (K u)ᵀ) i j) -
        (∫ u in Ioi (0 : ℝ), (K u * R (-u)) i j) +
        ∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (u - v) * (K v)ᵀ) i j
    (-Λ).IsHurwitzStable ∧
      IsGaussianProcess D P ∧
      (∀ t : ℝ, ∫ ω, D t ω ∂P = 0) ∧
      (∀ ω, Continuous (fun s ↦ D s ω)) ∧
      (∀ s t : ℝ, ∀ i j : Fin 2, cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) ∧
      (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) 0 1) = 1 / 5 ∧
      (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (u - v) * (K v)ᵀ) 0 1) = -1 / 5 ∧
      iteratedOULimitCov Λ R 0 1 = 1 / 10 ∧
      SigmaFlipped 0 1 = -3 / 10 ∧
      SigmaFlipped ≠ iteratedOULimitCov Λ R ∧
      ¬ Tendsto (fun t ↦ TauCeti.covMatrix (P.map (pathwiseStochasticConv Λ D t)))
        atTop (𝓝 SigmaFlipped) := by
  intro Λ P R D K SigmaFlipped
  have hΛ : (-Λ).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    simp [Λ]
    norm_num
  have hGP : IsGaussianProcess D P :=
    ⟨fun I ↦ (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun
      (ContinuousLinearMap.pi fun t : I ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (R t.1))⟩
  have hmean (t : ℝ) : ∫ ω, D t ω ∂P = 0 := by
    dsimp only [D]
    rw [(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (R t)).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := P)), integral_id_stdGaussian, map_zero]
  have hR_cont : Continuous R := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [R] <;> fun_prop
  have hcont (ω : EuclideanSpace ℝ (Fin 2)) : Continuous (fun s ↦ D s ω) :=
    ((Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℝ)).comp hR_cont).clm_apply
      continuous_const
  have hcov (s t : ℝ) (i j : Fin 2) :
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j := by
    have hP1 : P = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      multivariateGaussian_zero_one.symm
    have hcoord (k : Fin 2) : MemLp (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω k) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (IsGaussian.memLp_two_id (μ := P))
    have hc_kl (k l : Fin 2) :
        cov[fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω k, fun ω ↦ ω l; P] =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) k l := by
      rw [hP1]; exact covariance_eval_multivariateGaussian Matrix.PosSemidef.one k l
    have hD_coord (r : ℝ) (a : Fin 2) :
        (fun ω : EuclideanSpace ℝ (Fin 2) ↦ D r ω a) =
          fun ω ↦ R r a 0 * ω 0 + R r a 1 * ω 1 := funext fun ω ↦ by
      have hof := congrFun (Matrix.ofLp_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (R r) ω) a
      dsimp only [D]
      rw [show (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (R r) ω) a =
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (R r) ω).ofLp a from rfl, hof]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hD_coord s i, hD_coord t j]
    change cov[(fun ω : EuclideanSpace ℝ (Fin 2) ↦ R s i 0 * ω 0) + fun ω ↦ R s i 1 * ω 1,
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ R t j 0 * ω 0) + fun ω ↦ R t j 1 * ω 1; P] = _
    rw [covariance_add_left ((hcoord 0).const_mul _) ((hcoord 1).const_mul _)
        (((hcoord 0).const_mul _).add ((hcoord 1).const_mul _)),
      covariance_add_right ((hcoord 0).const_mul _) ((hcoord 0).const_mul _)
        ((hcoord 1).const_mul _),
      covariance_add_right ((hcoord 1).const_mul _) ((hcoord 0).const_mul _)
        ((hcoord 1).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hc_kl]
    fin_cases i <;> fin_cases j <;>
      simp only [R, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte, one_ne_zero, zero_ne_one, Real.cos_sub, Real.sin_sub] <;> ring
  have hK_eq (u : ℝ) : K u = Matrix.diagonal ![Real.exp (-u), 2 * Real.exp (-2 * u)] :=
    iteratedOUKernel_diag_one_two u
  have hc1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos u = 1 / 2 := by
    simpa only [neg_one_mul] using (laplace_cos_and_sin one_pos).1.trans (by norm_num)
  have hs1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin u = 1 / 2 := by
    simpa only [neg_one_mul] using (laplace_cos_and_sin one_pos).2.trans (by norm_num)
  have hc2 : ∫ u in Ioi (0 : ℝ), Real.exp (-2 * u) * Real.cos u = 2 / 5 :=
    (laplace_cos_and_sin two_pos).1.trans (by norm_num)
  have hs2 : ∫ u in Ioi (0 : ℝ), Real.exp (-2 * u) * Real.sin u = 1 / 5 :=
    (laplace_cos_and_sin two_pos).2.trans (by norm_num)
  have hint_exp (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hint_c1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.cos u) (Ioi (0 : ℝ)) volume :=
    (by simpa only [neg_one_mul] using hint_exp 1 one_pos :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (0 : ℝ)) volume).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one u))
  have hint_s1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.sin u) (Ioi (0 : ℝ)) volume :=
    (by simpa only [neg_one_mul] using hint_exp 1 one_pos :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (0 : ℝ)) volume).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one u))
  have hint_c2 : IntegrableOn (fun v : ℝ ↦ Real.exp (-2 * v) * Real.cos v) (Ioi (0 : ℝ)) volume :=
    (by simpa only [show -(2 : ℝ) * _ = -2 * _ from rfl] using hint_exp 2 two_pos :
      IntegrableOn (fun v : ℝ ↦ Real.exp (-2 * v)) (Ioi (0 : ℝ)) volume).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one v))
  have hint_s2 : IntegrableOn (fun v : ℝ ↦ Real.exp (-2 * v) * Real.sin v) (Ioi (0 : ℝ)) volume :=
    (by simpa only [show -(2 : ℝ) * _ = -2 * _ from rfl] using hint_exp 2 two_pos :
      IntegrableOn (fun v : ℝ ↦ Real.exp (-2 * v)) (Ioi (0 : ℝ)) volume).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one v))
  have hs_single1 : (∫ u in Ioi (0 : ℝ), (R u * (K u)ᵀ) 0 1) = -2 / 5 := by
    have heq : (fun u : ℝ ↦ (R u * (K u)ᵀ) 0 1) =
        fun u ↦ (-2 : ℝ) * (Real.exp (-2 * u) * Real.sin u) := funext fun u ↦ by
      simp [R, hK_eq u, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [heq, integral_const_mul, hs2]; norm_num
  have hs_single2 : (∫ u in Ioi (0 : ℝ), (K u * R (-u)) 0 1) = 1 / 2 := by
    have heq : (fun u : ℝ ↦ (K u * R (-u)) 0 1) = fun u ↦ Real.exp (-u) * Real.sin u :=
      funext fun u ↦ by simp [R, hK_eq u, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_neg]
    rw [heq, hs1]
  have hdbl_vu :
      (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) 0 1) = 1 / 5 := by
    have hin (v : ℝ) : (∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) 0 1) =
        (-2 * (Real.exp (-2 * v) * Real.sin v)) * (1 / 2) +
          (2 * (Real.exp (-2 * v) * Real.cos v)) * (1 / 2) := by
      have heq : (fun u : ℝ ↦ (K u * R (v - u) * (K v)ᵀ) 0 1) =
          fun u ↦ (-2 * (Real.exp (-2 * v) * Real.sin v)) * (Real.exp (-u) * Real.cos u) +
            (2 * (Real.exp (-2 * v) * Real.cos v)) * (Real.exp (-u) * Real.sin u) :=
        funext fun u ↦ by
          simp [R, hK_eq u, hK_eq v, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_sub]; ring
      rw [heq, integral_add (hint_c1.const_mul _) (hint_s1.const_mul _),
        integral_const_mul, integral_const_mul, hc1, hs1]
    simp_rw [hin]
    rw [integral_add ((hint_s2.const_mul (-2)).mul_const _)
        ((hint_c2.const_mul 2).mul_const _),
      integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul, hs2, hc2]
    norm_num
  have hdbl_uv :
      (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (u - v) * (K v)ᵀ) 0 1) = -1 / 5 := by
    have heq_neg : (fun v : ℝ ↦ ∫ u in Ioi (0 : ℝ), (K u * R (u - v) * (K v)ᵀ) 0 1) =
        fun v ↦ -(∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) 0 1) := funext fun v ↦ by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hsub : Real.sin (u - v) = -Real.sin (v - u) := by
        rw [show u - v = -(v - u) by ring, Real.sin_neg]
      simp [R, hK_eq u, hK_eq v, Matrix.mul_apply, Fin.sum_univ_two, hsub]
    simp_rw [heq_neg]
    rw [integral_neg, hdbl_vu]; norm_num
  have hR0 : R 0 0 1 = 0 := by simp [R]
  have hSigma01 : iteratedOULimitCov Λ R 0 1 = 1 / 10 := by
    rw [iteratedOULimitCov_def, Matrix.of_apply]
    change R 0 0 1 - (∫ u in Ioi (0 : ℝ), (R u * (K u)ᵀ) 0 1) -
      (∫ u in Ioi (0 : ℝ), (K u * R (-u)) 0 1) +
      (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) 0 1) = 1 / 10
    rw [hR0, hs_single1, hs_single2, hdbl_vu]; norm_num
  have hFlip01 : SigmaFlipped 0 1 = -3 / 10 := by
    dsimp only [SigmaFlipped]
    rw [Matrix.of_apply, hR0, hs_single1, hs_single2, hdbl_uv]; norm_num
  have hne : SigmaFlipped ≠ iteratedOULimitCov Λ R := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    rw [hFlip01, hSigma01] at h01; norm_num at h01
  refine ⟨hΛ, hGP, hmean, hcont, hcov, hdbl_vu, hdbl_uv, hSigma01, hFlip01, hne, fun hlim ↦ ?_⟩
  exact hne (tendsto_nhds_unique hlim
    (tendsto_covMatrix_pathwiseStochasticConv_atTop hΛ hGP hmean hcont hcov))

end Subsec45DoubleIntegralErrata

/-! ### 3. Subsection 4.6 Missing $\varepsilon^2$ Factor in Non-Homogeneous OU Variance -/

section Subsec46VarianceErrata

/-- On a filtered standard Brownian motion `(Ω, mΩ, P, ℱ, B, hW)` with continuous paths, for
$\lambda = 1$, $\tau \equiv 1$, $\varepsilon = 1/2$, $x = 1$, and $t = 1$, the exact marginal law
of $X^\varepsilon_1(1)$ is $\mathcal{N}(e^{-1}, \frac{1}{4} \cdot \frac{1 - e^{-2}}{2})$, which is
strictly distinct from the unscaled law $\mathcal{N}(e^{-1}, \frac{1 - e^{-2}}{2})$ displayed on
`foup_arxiv.tex` line 822. -/
theorem errata_subsec4_6_inhomogeneous_variance_missing_eps_sq_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P),
      (∀ ω, Continuous (fun s ↦ B s ω)) ∧
      P.map (inhomogeneousOUProcess hW 1 (1 / 2) (fun _ ↦ 1) 1 1) =
        gaussianReal (Real.exp (-1))
          (Real.toNNReal ((1 / 4 : ℝ) * (Real.exp (-2) * ∫ s in (0 : ℝ)..1, Real.exp (2 * s)))) ∧
      P.map (inhomogeneousOUProcess hW 1 (1 / 2) (fun _ ↦ 1) 1 1) ≠
        gaussianReal (Real.exp (-1))
          (Real.toNNReal (Real.exp (-2) * ∫ s in (0 : ℝ)..1, Real.exp (2 * s))) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, B, hW, _, hc, _, _, _, _, _, _, _, _, _⟩ :=
    exists_inhomogeneousOU_cutoff_witness
  have hlaw := map_inhomogeneousOUProcess_eq_gaussianReal hW (Eventually.of_forall hc)
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)) 1 (1 / 2) 1 (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [one_pow, mul_one, show (-1 : ℝ) * 1 = -1 by ring,
    show (2 : ℝ) * 1 = 2 by ring, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hlaw
  refine ⟨Ω, mΩ, P, hP, ℱ, B, hW, hc, hlaw, ?_⟩
  intro heq
  rw [hlaw] at heq
  have hvar := congrArg (fun μ : Measure ℝ ↦ Var[id; μ]) heq
  rw [ProbabilityTheory.variance_id_gaussianReal, ProbabilityTheory.variance_id_gaussianReal]
    at hvar
  have hint_eq : (∫ s in (0 : ℝ)..1, Real.exp (2 * s)) = (Real.exp 2 - 1) / 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u ↦ Real.exp (2 * u) / 2)
        (Real.exp (2 * s)) s := fun s _ ↦
      ((((hasDerivAt_id s).const_mul 2).exp).div_const 2).congr_deriv
        (by dsimp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp; ring
  have hv_pos : 0 < Real.exp (-2) * ∫ s in (0 : ℝ)..1, Real.exp (2 * s) := by
    rw [hint_eq]
    have hgt : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr two_pos
    exact mul_pos (Real.exp_pos _) (by linarith)
  rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) hv_pos.le),
    Real.coe_toNNReal _ hv_pos.le] at hvar
  linarith

end Subsec46VarianceErrata

end Papers.arxiv_2502_07911

end
