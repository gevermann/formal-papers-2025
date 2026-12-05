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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.ExamplesConvolution
public import Papers.arxiv_2502_07911.MultivariateCutoff
public import Papers.arxiv_2502_07911.MultivariateWasserstein
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2502_07911.DistanceProperties
import Papers.arxiv_2502_07911.HartmanGrobman
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Generalized Stationary Ornstein–Uhlenbeck Processes (Subsection 4.4)

This module formalizes Subsection 4.4 (Proposition 4.1 and its cut-off instantiations) of
`arXiv:2502.07911v1` under standard Lean axioms, covering the pathwise stationary convolution
$U_t = \int_{-\infty}^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$ via integration by parts, stationarity
under stationary increments, the exact relation $S_t = U_t - e^{-\Lambda t} U_0$, the finite-time
covariance identity, Proposition 4.1 (a.s., $L^p$, weak, moment, and $\mathcal{W}_p$ convergence),
Wasserstein-$p$ and total variation cut-off instantiations, and a concrete non-vacuity witness.

## Main declarations

- **Stationary convolution and covariance**: `stationaryOUConv`, `stationaryOUConv_def`,
  `integrableOn_stationaryOUConv`, `stationaryOUConv_sub_linearDriftFlow_zero`,
  `integral_Ioi_clm_exp_neg`, `stationaryOUConv_eq_integral_sub`, `map_stationaryOUConv_eq`,
  `linearProcess_of_stationary_eq`, `covMatrix_stationary_sub_flow_eq`.
- **Proposition 4.1 convergence**: `tendsto_sub_stationary_ae`, `tendsto_eLpNorm_sub_stationary`,
  `tendsto_probabilityMeasure_of_stationary`, `tendsto_lintegral_norm_rpow_of_stationary`,
  `tendsto_wassersteinDist_of_stationary`, `stationaryOU_convergence`.
- **Cut-off instantiations and witness**: `stationaryOU_cutoff_wasserstein`,
  `stationaryOU_cutoff_tv`, `stationaryOU_cutoff_witness`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), Subsection 4.4
(lines 706–765):
- Line 712: $U_t = \int_{-\infty}^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$
  without the stray leading $e^{-\Lambda t}$ factor (which would break stationarity).
- Lines 722 and 726: $S_t = U_t - e^{-\Lambda t} U_0$ (matching line 731
  and $S_0 = 0$), giving $-$ signs on the two cross terms in the covariance of $S_t$ (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Generalized Stationary Ornstein–Uhlenbeck Processes (Subsection 4.4) -/

section StationaryOU

variable {m : ℕ}

/-- Stationary Ornstein–Uhlenbeck representation
$U_t(\omega) = D_t(\omega) - \int_{-\infty}^t \Lambda e^{-\Lambda(t-s)} D_s(\omega)\,\mathrm{d}s$
obtained by integration by parts (`foup_arxiv.tex`, Subsection 4.4, equation
`\label{eq:stationary-U}` with stray leading $e^{-\Lambda t}$ removed). -/
def stationaryOUConv {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  D t ω - ∫ s in Iic t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
    (linearDriftFlow Λ (t - s) (D s ω))

theorem stationaryOUConv_def {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) :
    stationaryOUConv Λ D t ω =
      D t ω - ∫ s in Iic t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
        (linearDriftFlow Λ (t - s) (D s ω)) := by rfl

private lemma linearDriftFlow_comm_clm (Λ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow Λ t (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ x) =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ (linearDriftFlow Λ t x) := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  have hcomm : Commute (-t • A) A := by
    ext v; simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hmul := congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) ↦ T x)
    hcomm.exp_left.eq
  simpa only [linearDriftFlow_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply] using hmul

private lemma integrableOn_clm_linearDriftFlow_Ioi {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) (x : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun u ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
      (linearDriftFlow Λ u x)) (Ioi (0 : ℝ)) volume := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  obtain ⟨K, α, _, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul (‖A‖ * K * ‖x‖)).mono'
    (A.continuous.comp ((continuous_linearDriftFlow Λ).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdec u hu.le x)
        (norm_nonneg A))).trans_eq (by ring))

/-- Under Hurwitz stability of $-\Lambda$, continuity of $s \mapsto D_s(\omega)$, and
sub-exponential growth as $s \to -\infty$, the stationary convolution integrand
$s \mapsto \Lambda e^{-\Lambda(t - s)} D_s(\omega)$ is integrable on $(-\infty, t]$. -/
theorem integrableOn_stationaryOUConv {Ω : Type*} {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) {ω : Ω}
    (hD_cont : Continuous (fun s ↦ D s ω))
    (hD_subexp : ∀ β > 0, ∃ C : ℝ, ∀ s ≤ 0, ‖D s ω‖ ≤ C * Real.exp (-β * s)) (t : ℝ) :
    IntegrableOn (fun s ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
      (linearDriftFlow Λ (t - s) (D s ω))) (Iic t) volume := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  let f : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ A (linearDriftFlow Λ (t - s) (D s ω))
  have hf_cont : Continuous f := A.continuous.comp ((continuous_linearDriftFlow Λ).comp
    ((continuous_const.sub continuous_id).prodMk hD_cont))
  obtain ⟨K, α, hK, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
  obtain ⟨C, hC⟩ := hD_subexp (α / 2) (half_pos hα)
  have hf_Iic0 : IntegrableOn f (Iic (0 : ℝ)) volume := by
    let M : ℝ := ‖A‖ * ‖NormedSpace.exp (-t • A)‖ * K * max C 0
    refine ((integrableOn_exp_mul_Iic (half_pos hα) 0).const_mul M).mono'
      hf_cont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ ?_)
    have hD_le : ‖D s ω‖ ≤ max C 0 * Real.exp (-(α / 2) * s) :=
      (hC s hs).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _))
    have hflow_s : ‖linearDriftFlow Λ (-s) (D s ω)‖ ≤
        K * Real.exp (α * s) * (max C 0 * Real.exp (-(α / 2) * s)) := by
      have hbd1 := hdec (-s) (neg_nonneg.mpr hs) (D s ω)
      rw [show -α * -s = α * s by ring] at hbd1
      exact hbd1.trans (mul_le_mul_of_nonneg_left hD_le (mul_nonneg hK.le (Real.exp_nonneg _)))
    have hflow_ts : ‖linearDriftFlow Λ (t - s) (D s ω)‖ ≤ ‖NormedSpace.exp (-t • A)‖ *
        (K * Real.exp (α * s) * (max C 0 * Real.exp (-(α / 2) * s))) := by
      rw [show linearDriftFlow Λ (t - s) (D s ω) =
          linearDriftFlow Λ t (linearDriftFlow Λ (-s) (D s ω)) by
        rw [← linearDriftFlow_add_time, sub_eq_add_neg], linearDriftFlow_def]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hflow_s (norm_nonneg _))
    refine (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hflow_ts (norm_nonneg A)).trans_eq ?_)
    have hexp : Real.exp (α * s) * Real.exp (-(α / 2) * s) = Real.exp ((α / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [M]; rw [← hexp]; ring
  rcases le_or_gt t 0 with ht0 | ht0
  · exact hf_Iic0.mono_set (Iic_subset_Iic.mpr ht0)
  · simpa only [Iic_union_Ioc_eq_Iic ht0.le] using hf_Iic0.union
      ((hf_cont.continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := t))).mono_set Ioc_subset_Icc_self)

/-- Pathwise relation $U_t - e^{-\Lambda t} U_0 = S_t$ for $t \ge 0$ (`foup_arxiv.tex`, Subsection
4.4, equation `\label{eq:SU_relation}` with repaired $-$ sign matching line 731). -/
theorem stationaryOUConv_sub_linearDriftFlow_zero {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) {ω : Ω} {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (fun s ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
      (linearDriftFlow Λ (t - s) (D s ω))) (Iic t) volume) :
    stationaryOUConv Λ D t ω - linearDriftFlow Λ t (stationaryOUConv Λ D 0 ω) =
      pathwiseStochasticConv Λ D t ω := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  have hint0_aux := hint.mono_set (Iic_subset_Iic.mpr ht)
  have heq_neg (s : ℝ) : A (linearDriftFlow Λ (-s) (D s ω)) =
      (NormedSpace.exp (-(-t) • A)) (A (linearDriftFlow Λ (t - s) (D s ω))) := by
    rw [← linearDriftFlow_def, linearDriftFlow_comm_clm, ← linearDriftFlow_add_time]; congr 2; ring
  have hint0 : IntegrableOn (fun s ↦ A (linearDriftFlow Λ (-s) (D s ω))) (Iic (0 : ℝ)) volume := by
    simp_rw [heq_neg]; exact (NormedSpace.exp (-(-t) • A)).integrable_comp hint0_aux
  have hU0 : linearDriftFlow Λ t (stationaryOUConv Λ D 0 ω) =
      linearDriftFlow Λ t (D 0 ω) -
        ∫ s in Iic (0 : ℝ), A (linearDriftFlow Λ (t - s) (D s ω)) := by
    rw [stationaryOUConv_def, linearDriftFlow_def, map_sub]; simp_rw [zero_sub]
    rw [← ContinuousLinearMap.integral_comp_comm _ hint0,
      show (NormedSpace.exp (-t • A)) (D 0 ω) = linearDriftFlow Λ t (D 0 ω) from
        (linearDriftFlow_def Λ t (D 0 ω)).symm]
    congr 1; refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [← linearDriftFlow_def, linearDriftFlow_comm_clm, ← linearDriftFlow_add_time,
      sub_eq_add_neg]
  have hsplit : (∫ s in Iic t, A (linearDriftFlow Λ (t - s) (D s ω))) =
      (∫ s in Iic (0 : ℝ), A (linearDriftFlow Λ (t - s) (D s ω))) +
        ∫ s in (0 : ℝ)..t, A (linearDriftFlow Λ (t - s) (D s ω)) := by
    rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint0_aux (hint.mono_set Ioc_subset_Iic_self), intervalIntegral.integral_of_le ht]
  rw [stationaryOUConv_def, hU0, hsplit, pathwiseStochasticConv_def]; abel

/-- Improper exponential drift integral identity
$\int_0^\infty \Lambda e^{-\Lambda u} x\,\mathrm{d}u = x$ for Hurwitz-stable $-\Lambda$. -/
theorem integral_Ioi_clm_exp_neg {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∫ u in Ioi (0 : ℝ), Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
      (linearDriftFlow Λ u x) = x := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  obtain ⟨K, α, _, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
  have hf_cont : Continuous (fun u ↦ A (linearDriftFlow Λ u x)) :=
    A.continuous.comp ((continuous_linearDriftFlow Λ).comp (continuous_id.prodMk continuous_const))
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_clm_linearDriftFlow_Ioi hΛ x) tendsto_id
  have heval (T : ℝ) : ∫ u in (0 : ℝ)..T, A (linearDriftFlow Λ u x) =
      x - linearDriftFlow Λ T x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hasDerivAt_linearDriftFlow_const Λ x u).neg.congr_deriv (by simp [A]))
      (hf_cont.intervalIntegrable 0 T)]
    simp only [Pi.neg_apply, linearDriftFlow_zero_time]; abel
  have hflow0 : Tendsto (fun T : ℝ ↦ linearDriftFlow Λ T x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hdec T hT x)
        (by simpa only [zero_mul] using (tendsto_const_mul_exp_neg_atTop K hα).mul_const ‖x‖))
  have hlim2 := (tendsto_const_nhds (x := x)).sub hflow0
  rw [sub_zero] at hlim2
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun T ↦ (heval T).symm)

private lemma integrableOn_subLeft_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r : ℝ} (hf : IntegrableOn f (Iic r) volume) :
    IntegrableOn (fun u ↦ f (r - u)) (Ioi (0 : ℝ)) volume ∧
      ∫ s in Iic r, f s = ∫ u in Ioi (0 : ℝ), f (r - u) := by
  have hmp := Measure.measurePreserving_sub_left volume r
  let e := MeasurableEquiv.subLeft r
  have hpre : (fun t : ℝ ↦ r - t) ⁻¹' Iic r = Ici (0 : ℝ) := by
    ext u; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
  have hint_Ici : IntegrableOn (fun u ↦ f (r - u)) (Ici (0 : ℝ)) volume := by
    have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
    rwa [hpre] at hcomp
  refine ⟨hint_Ici.mono_set Ioi_subset_Ici_self, ?_⟩
  have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding f (Iic r)
  rw [hpre] at hset
  exact hset.symm.trans (setIntegral_congr_set Ioi_ae_eq_Ici.symm)

/-- Increment change-of-variables representation
$U_t(\omega) = \int_0^\infty \Lambda e^{-\Lambda u}
(D_t(\omega) - D_{t - u}(\omega))\,\mathrm{d}u$
(`foup_arxiv.tex`, Subsection 4.4, lines 714–715). -/
theorem stationaryOUConv_eq_integral_sub {Ω : Type*} {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) {ω : Ω} {t : ℝ}
    (hint : IntegrableOn (fun s ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
      (linearDriftFlow Λ (t - s) (D s ω))) (Iic t) volume) :
    stationaryOUConv Λ D t ω =
      ∫ u in Ioi (0 : ℝ), Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
        (linearDriftFlow Λ u (D t ω - D (t - u) ω)) := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  obtain ⟨hint_shift, hcov⟩ := integrableOn_subLeft_Ioi hint
  simp_rw [sub_sub_cancel] at hint_shift hcov
  have hsub_eq : (fun u ↦ A (linearDriftFlow Λ u (D t ω - D (t - u) ω))) =
      fun u ↦ A (linearDriftFlow Λ u (D t ω)) - A (linearDriftFlow Λ u (D (t - u) ω)) :=
    funext fun u ↦ by rw [linearDriftFlow_def, map_sub, map_sub, ← linearDriftFlow_def,
      ← linearDriftFlow_def]
  rw [stationaryOUConv_def]
  conv_lhs => rw [← integral_Ioi_clm_exp_neg hΛ (D t ω), hcov]
  rw [hsub_eq, integral_sub (integrableOn_clm_linearDriftFlow_Ioi hΛ (D t ω)) hint_shift]

/-- Stationarity of `stationaryOUConv`: when $D$ has continuous paths of sub-exponential growth
on $(-\infty, 0]$ and stationary increments, $\mathrm{Law}(U_t) = \mathrm{Law}(U_0)$ for every
$t \in \mathbb{R}$. -/
theorem map_stationaryOUConv_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (hD_cont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hD_subexp : ∀ ω, ∀ β > 0, ∃ C : ℝ, ∀ s ≤ 0, ‖D s ω‖ ≤ C * Real.exp (-β * s))
    (hD_meas : ∀ s : ℝ, AEMeasurable (D s) P)
    (hstat : ∀ t : ℝ, ∀ (N : ℕ) (us : Fin N → ℝ), (∀ k, 0 ≤ us k) →
      P.map (fun ω k ↦ D t ω - D (t - us k) ω) = P.map (fun ω k ↦ D 0 ω - D (-us k) ω))
    (t : ℝ) :
    P.map (stationaryOUConv Λ D t) = P.map (stationaryOUConv Λ D 0) := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  let Δ (r u : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) := D r ω - D (r - u) ω
  have hΔ_cont (r : ℝ) (ω : Ω) : Continuous (fun u ↦ Δ r u ω) :=
    continuous_const.sub ((hD_cont ω).comp (continuous_const.sub continuous_id))
  have hΔ_meas (r u : ℝ) : AEMeasurable (Δ r u) P := (hD_meas r).sub (hD_meas (r - u))
  let F (r : ℝ) (M : ℕ) (ω : Ω) := ∫ u in (0 : ℝ)..(M : ℝ), A (linearDriftFlow Λ u (Δ r u ω))
  let approx (r : ℝ) (M N : ℕ) (ω : Ω) :=
    ∑ k ∈ Finset.range N, ((M : ℝ) / (N : ℝ)) •
      A (linearDriftFlow Λ ((k : ℝ) * (M : ℝ) / (N : ℝ)) (Δ r ((k : ℝ) * (M : ℝ) / (N : ℝ)) ω))
  have happrox_lim (r : ℝ) (M : ℕ) (ω : Ω) :
      Tendsto (fun N ↦ approx r M N ω) atTop (𝓝 (F r M ω)) :=
    tendsto_riemannSum_intervalIntegral
      (A.continuous.comp ((continuous_linearDriftFlow Λ).comp
        (continuous_id.prodMk (hΔ_cont r ω))))
      (Nat.cast_nonneg M)
  have happrox_meas (r : ℝ) (M N : ℕ) : AEMeasurable (approx r M N) P :=
    aemeasurable_finset_sum_euc (Finset.range N) _ fun k _ ↦
      ((measurable_const_smul _).comp (A.measurable.comp
        (continuous_linearDriftFlow_const Λ _).measurable)).comp_aemeasurable
        (hΔ_meas r ((k : ℝ) * (M : ℝ) / (N : ℝ)))
  have hF_meas (r : ℝ) (M : ℕ) : AEMeasurable (F r M) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (happrox_meas r M)
      (Eventually.of_forall (happrox_lim r M))
  have hF_lim (r : ℝ) (ω : Ω) :
      Tendsto (fun M : ℕ ↦ F r M ω) atTop (𝓝 (stationaryOUConv Λ D r ω)) := by
    have hint_U := integrableOn_stationaryOUConv hΛ D (hD_cont ω) (hD_subexp ω) r
    rw [stationaryOUConv_eq_integral_sub hΛ D hint_U]
    have heq_sub : (fun u ↦ A (linearDriftFlow Λ u (Δ r u ω))) =
        fun u ↦ A (linearDriftFlow Λ u (D r ω)) - A (linearDriftFlow Λ u (D (r - u) ω)) :=
      funext fun u ↦ by simp only [Δ, linearDriftFlow_def, map_sub]
    have hint_shift := (integrableOn_subLeft_Ioi hint_U).1
    simp_rw [sub_sub_cancel] at hint_shift
    exact intervalIntegral_tendsto_integral_Ioi 0
      (heq_sub ▸ (integrableOn_clm_linearDriftFlow_Ioi hΛ (D r ω)).sub hint_shift)
      tendsto_natCast_atTop_atTop
  have hF_law (M : ℕ) : P.map (F t M) = P.map (F 0 M) := by
    refine map_eq_of_tendsto_charFun (happrox_meas t M) (happrox_meas 0 M)
      (happrox_lim t M) (happrox_lim 0 M) fun N ↦ ?_
    let us : Fin N → ℝ := fun k ↦ (k.1 : ℝ) * (M : ℝ) / (N : ℝ)
    let Φ : (Fin N → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) := fun y ↦
      ∑ k : Fin N, ((M : ℝ) / (N : ℝ)) • A (linearDriftFlow Λ (us k) (y k))
    have hΦ_cont : Continuous Φ := continuous_finset_sum_euc Finset.univ
      (fun (k : Fin N) (y : Fin N → EuclideanSpace ℝ (Fin m)) ↦
        ((M : ℝ) / (N : ℝ)) • A (linearDriftFlow Λ (us k) (y k))) fun k _ ↦
      (continuous_const : Continuous fun _ : Fin N → EuclideanSpace ℝ (Fin m) ↦
        (M : ℝ) / (N : ℝ)).smul (A.continuous.comp
          ((continuous_linearDriftFlow_const Λ (us k)).comp (continuous_apply k)))
    have hcomp (r : ℝ) : approx r M N = Φ ∘ (fun ω k ↦ Δ r (us k) ω) := by
      ext ω i; simp only [approx, Φ, us, Function.comp_apply, ← Fin.sum_univ_eq_sum_range]
    have hst : P.map (fun ω k ↦ Δ t (us k) ω) = P.map (fun ω k ↦ Δ 0 (us k) ω) := by
      simpa only [Δ, zero_sub] using hstat t N us fun k ↦ by dsimp only [us]; positivity
    rw [hcomp t, hcomp 0,
      ← AEMeasurable.map_map_of_aemeasurable hΦ_cont.measurable.aemeasurable
        (aemeasurable_pi_iff.mpr fun k ↦ hΔ_meas t (us k)),
      ← AEMeasurable.map_map_of_aemeasurable hΦ_cont.measurable.aemeasurable
        (aemeasurable_pi_iff.mpr fun k ↦ hΔ_meas 0 (us k)), hst]
  exact map_eq_of_tendsto_charFun (hF_meas t) (hF_meas 0) (hF_lim t) (hF_lim 0) hF_law

/-- Exact pathwise linear-process relation
$X^\varepsilon_t(x) = e^{-\Lambda t}(x - \varepsilon U_0) + \varepsilon U_t$ (`foup_arxiv.tex`,
Subsection 4.4, line 731). -/
theorem linearProcess_of_stationary_eq {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (ε t : ℝ) (ω : Ω)
    (hSU : S t ω = U t ω - linearDriftFlow Λ t (U 0 ω)) :
    linearDriftFlow Λ t x + ε • S t ω =
      linearDriftFlow Λ t (x - ε • U 0 ω) + ε • U t ω := by
  rw [hSU, linearDriftFlow_def, linearDriftFlow_def, linearDriftFlow_def, smul_sub, map_sub,
    map_smul]
  abel

/-- Covariance matrix formula for $S_t = U_t - e^{-\Lambda t} U_0$ (`foup_arxiv.tex`, Subsection
4.4, line 726 with repaired $-$ signs on the two cross terms matching line 731):
$\mathrm{Cov}(S_t) = \mathcal{R}_U(0) + e^{-\Lambda t} \mathcal{R}_U(0) (e^{-\Lambda t})^{\top}
- e^{-\Lambda t} \mathcal{R}_U(t) - \mathcal{R}_U(t)^{\top} (e^{-\Lambda t})^{\top}$. -/
theorem covMatrix_stationary_sub_flow_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Λ : Matrix (Fin m) (Fin m) ℝ)
    (U : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (hU0 : MemLp (U 0) 2 P)
    {t : ℝ} (hUt_meas : AEMeasurable (U t) P) (hU_stat : P.map (U t) = P.map (U 0)) :
    let E := NormedSpace.exp (-t • Λ)
    let R₀ := TauCeti.covMatrix (P.map (U 0))
    let Rt := Matrix.of fun i j : Fin m ↦ cov[fun ω ↦ U 0 ω i, fun ω ↦ U t ω j; P]
    TauCeti.covMatrix (P.map (fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω))) =
      R₀ + E * R₀ * Eᵀ - E * Rt - Rtᵀ * Eᵀ := by
  intro E R₀ Rt
  have hUt_mem : MemLp (U t) 2 P := (memLp_map_measure_iff aestronglyMeasurable_id hUt_meas).mp
    (hU_stat ▸ (memLp_map_measure_iff aestronglyMeasurable_id hU0.aemeasurable).mpr hU0)
  have hU0_c (i : Fin m) : MemLp (fun ω ↦ U 0 ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hU0
  have hUt_c (i : Fin m) : MemLp (fun ω ↦ U t ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hUt_mem
  have hEU0_mem : MemLp (fun ω ↦ linearDriftFlow Λ t (U 0 ω)) 2 P := by
    simpa only [Function.comp_def, ← linearDriftFlow_def] using
      (NormedSpace.exp (-t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ)).comp_memLp' hU0
  have hEU0_c (i : Fin m) : MemLp (fun ω ↦ linearDriftFlow Λ t (U 0 ω) i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hEU0_mem
  have hEU0_fun (k : Fin m) : (fun ω ↦ linearDriftFlow Λ t (U 0 ω) k) =
      fun ω ↦ ∑ a : Fin m, E k a * U 0 ω a := funext fun ω ↦ by
    rw [ofLp_linearDriftFlow, Matrix.mulVec_eq_sum]
    simp [E, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hproj (a : Fin m) {μ : Measure (EuclideanSpace ℝ (Fin m))} :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin m) ↦ z a) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
  have hR₀_eq (a b : Fin m) : R₀ a b = cov[fun ω ↦ U 0 ω a, fun ω ↦ U 0 ω b; P] := by
    dsimp only [R₀]
    rw [TauCeti.covMatrix_apply, covariance_map_fun (hproj a) (hproj b) hU0.aemeasurable]
  have hsub_meas : AEMeasurable (fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω)) P :=
    hUt_meas.sub hEU0_mem.aemeasurable
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_map_fun (hproj i) (hproj j) hsub_meas]
  change cov[fun ω ↦ U t ω i - linearDriftFlow Λ t (U 0 ω) i,
    fun ω ↦ U t ω j - linearDriftFlow Λ t (U 0 ω) j; P] = _
  rw [covariance_fun_sub_fun_sub (hUt_c i) (hEU0_c i) (hUt_c j) (hEU0_c j)]
  have hUt_cov : cov[fun ω ↦ U t ω i, fun ω ↦ U t ω j; P] = R₀ i j := by
    rw [← covariance_map_fun (hproj i) (hproj j) hUt_meas, hU_stat, ← TauCeti.covMatrix_apply]
  have hc1 : cov[fun ω ↦ U t ω i, fun ω ↦ linearDriftFlow Λ t (U 0 ω) j; P] = (Rtᵀ * Eᵀ) i j := by
    rw [hEU0_fun j, covariance_fun_sum_right (fun b ↦ (hU0_c b).const_mul _) (hUt_c i)]
    simp only [covariance_const_mul_right, Matrix.mul_apply, Matrix.transpose_apply, Rt,
      Matrix.of_apply, covariance_comm]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hc2 : cov[fun ω ↦ linearDriftFlow Λ t (U 0 ω) i, fun ω ↦ U t ω j; P] = (E * Rt) i j := by
    rw [hEU0_fun i, covariance_fun_sum_left (fun a ↦ (hU0_c a).const_mul _) (hUt_c j)]
    simp [covariance_const_mul_left, Matrix.mul_apply, Rt]
  have hc3 : cov[fun ω ↦ linearDriftFlow Λ t (U 0 ω) i,
      fun ω ↦ linearDriftFlow Λ t (U 0 ω) j; P] = (E * R₀ * Eᵀ) i j := by
    rw [hEU0_fun i, hEU0_fun j, covariance_fun_sum_fun_sum
      (fun a ↦ (hU0_c a).const_mul _) (fun b ↦ (hU0_c b).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, ← hR₀_eq, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hUt_cov, hc1, hc2, hc3]; simp only [Matrix.sub_apply, Matrix.add_apply]; ring

/-! ### 2. Proposition 4.1 Convergence and Cut-Off Instantiations -/

/-- Almost sure convergence $S_t - U_t \to 0$ as $t \to \infty$ (`foup_arxiv.tex`,
Proposition 4.1). -/
theorem tendsto_sub_stationary_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hSU : ∀ᵐ ω ∂P, ∀ᶠ t in atTop, S t ω = U t ω - linearDriftFlow Λ t (U 0 ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ S t ω - U t ω) atTop (𝓝 0) := by
  obtain ⟨K, α, _, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
  filter_upwards [hSU] with ω hω
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (K * ‖U 0 ω‖) hα))
  filter_upwards [hω, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  rw [ht, sub_sub_cancel_left, norm_neg]; exact (hdec t ht0 (U 0 ω)).trans_eq (by ring)

/-- $L^p(P)$ convergence $\|S_t - U_t\|_{L^p(P)} \to 0$ as $t \to \infty$ for $p \ge 1$ when
$U_0 \in L^p(P)$ (`foup_arxiv.tex`, Proposition 4.1). -/
theorem tendsto_eLpNorm_sub_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable) {p : ℝ} (_hp : 1 ≤ p)
    {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hU0_mem : MemLp (U 0) (ENNReal.ofReal p) P)
    (hSU : ∀ᶠ t in atTop, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω)) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun ω ↦ S t ω - U t ω) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
  have hbound : ∀ᶠ t in atTop, eLpNorm (fun ω ↦ S t ω - U t ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (K * Real.exp (-α * t)) * eLpNorm (U 0) (ENNReal.ofReal p) P := by
    filter_upwards [hSU, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [eLpNorm_congr_ae (ht.mono fun ω hω ↦ by rw [hω, sub_sub_cancel_left]),
      show (fun ω ↦ -linearDriftFlow Λ t (U 0 ω)) = -(fun ω ↦ linearDriftFlow Λ t (U 0 ω))
        from rfl, eLpNorm_neg]
    have hm := ((continuous_linearDriftFlow_const Λ t).measurable.comp_aemeasurable
      hU0_mem.aemeasurable).aestronglyMeasurable
    refine (eLpNorm_mono_eNorm_ae hm (g := fun ω ↦ (K * Real.exp (-α * t)) • U 0 ω)
      (Eventually.of_forall fun ω ↦ ?_)).trans_eq ?_
    · rw [eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg hK.le (Real.exp_nonneg _)),
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hK.le (Real.exp_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hdec t ht0 (U 0 ω))
    · rw [show (fun ω ↦ (K * Real.exp (-α * t)) • U 0 ω) = (K * Real.exp (-α * t)) • U 0
          from rfl, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg hK.le (Real.exp_nonneg _))]
  have hK_lim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (K * Real.exp (-α * t))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (tendsto_const_mul_exp_neg_atTop K hα)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
    (by simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const hK_lim (Or.inr hU0_mem.eLpNorm_ne_top))
    (Eventually.of_forall fun _ ↦ bot_le) hbound

private lemma tendsto_wassersteinEDist_of_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) {p : ℝ} (hp : 1 ≤ p)
    {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hU0_mem : MemLp (U 0) (ENNReal.ofReal p) P)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) P) (hU_meas : ∀ t ≥ 0, AEMeasurable (U t) P)
    (hU_stat : ∀ t ≥ 0, P.map (U t) = P.map (U 0))
    (hSU : ∀ᶠ t in atTop, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω)) :
    Tendsto (fun t : ℝ ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map (S t)) (P.map (U 0)))
      atTop (𝓝 0) := by
  have hdiag : Measurable fun ω : Ω ↦ (ω, ω) := measurable_id.prodMk measurable_id
  have hcoup : TauCeti.IsCoupling (P.map fun ω ↦ (ω, ω)) P P :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
    (tendsto_eLpNorm_sub_stationary hΛ hp hU0_mem hSU) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← hU_stat t ht]
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm hcoup (hS_meas t ht).aestronglyMeasurable
    (hU_meas t ht).aestronglyMeasurable).trans ?_
  have hd : AEStronglyMeasurable (fun z : Ω × Ω ↦ edist (S t z.1) (U t z.2))
      (P.map fun ω ↦ (ω, ω)) :=
    (measurable_edist.comp_aemeasurable
      (((hS_meas t ht).comp_quasiMeasurePreserving
        hcoup.measurePreserving_fst.quasiMeasurePreserving).prodMk
       ((hU_meas t ht).comp_quasiMeasurePreserving
        hcoup.measurePreserving_snd.quasiMeasurePreserving))).aestronglyMeasurable
  rw [eLpNorm_map_measure hd hdiag.aemeasurable]
  simpa only [Function.comp_def, eDist_eq_eNorm_sub] using (eLpNorm_eNorm (p := ENNReal.ofReal p)
    (fun ω ↦ S t ω - U t ω) ((hS_meas t ht).sub (hU_meas t ht)).aestronglyMeasurable).le

/-- Weak convergence $\mathrm{Law}(S_t) \Rightarrow \mathrm{Law}(U_0)$ in `ProbabilityMeasure`
via the Lévy–Prokhorov metric (`foup_arxiv.tex`, Proposition 4.1). -/
theorem tendsto_probabilityMeasure_of_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {p : ℝ} (hp : 1 ≤ p) {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hU0_mem : MemLp (U 0) (ENNReal.ofReal p) P)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) P) (hU_meas : ∀ t ≥ 0, AEMeasurable (U t) P)
    (hU_stat : ∀ t ≥ 0, P.map (U t) = P.map (U 0))
    (hSU : ∀ᶠ t in atTop, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω))
    (μs : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
    (hμs : ∀ t ≥ 0, (μs t : Measure (EuclideanSpace ℝ (Fin m))) = P.map (S t)) :
    Tendsto μs atTop (𝓝 ⟨P.map (U 0),
      (Measure.isProbabilityMeasure_map_iff hU0_mem.aemeasurable).mpr ‹_›⟩) := by
  have hW := tendsto_wassersteinEDist_of_stationary hΛ hp hU0_mem hS_meas hU_meas hU_stat hSU
  have hLP_lim : Tendsto (fun t : ℝ ↦
      levyProkhorovEDist (μs t : Measure (EuclideanSpace ℝ (Fin m))) (P.map (U 0)))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
    set η : ℝ≥0∞ := min (δ / 2) 1
    have hη_pos : 0 < η := lt_min (ENNReal.half_pos hδ.ne') one_pos
    filter_upwards [hW.eventually (gt_mem_nhds (ENNReal.mul_pos hη_pos.ne' hη_pos.ne')),
      eventually_ge_atTop (0 : ℝ)] with t htW ht0
    rw [hμs t ht0]
    exact (TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist
      (ENNReal.one_le_ofReal.mpr hp) htW).trans ((min_le_left _ _).trans ENNReal.half_le_self)
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    ⟨P.map (U 0), (Measure.isProbabilityMeasure_map_iff hU0_mem.aemeasurable).mpr ‹_›⟩
  exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp
    (tendsto_iff_dist_tendsto_zero.mpr <| by
      simpa only [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist, Function.comp_def,
        ENNReal.toReal_zero, μ₀, ProbabilityMeasure.coe_mk] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLP_lim)

/-- Convergence of the $p$-th absolute moments $\mathbb{E}[\|S_t\|^p] \to \mathbb{E}[\|U_0\|^p]$
for $p \ge 1$ (`foup_arxiv.tex`, Proposition 4.1). -/
theorem tendsto_lintegral_norm_rpow_of_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {p : ℝ} (hp : 1 ≤ p) {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hU0_mem : MemLp (U 0) (ENNReal.ofReal p) P)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) P) (hU_meas : ∀ t ≥ 0, AEMeasurable (U t) P)
    (hU_stat : ∀ t ≥ 0, P.map (U t) = P.map (U 0))
    (hSU : ∀ᶠ t in atTop, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω)) :
    Tendsto (fun t : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin m), edist 0 y ^ p ∂(P.map (S t)))
      atTop (𝓝 (∫⁻ y : EuclideanSpace ℝ (Fin m), edist 0 y ^ p ∂(P.map (U 0)))) := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_ge1 : (1 : ℝ≥0∞) ≤ q := ENNReal.one_le_ofReal.mpr hp
  have hnorm_U (t : ℝ) (ht : 0 ≤ t) : eLpNorm (U t) q P = eLpNorm (U 0) q P := by
    have heq (f : Ω → EuclideanSpace ℝ (Fin m)) (hf : AEMeasurable f P) :
        eLpNorm f q P = eLpNorm id q (P.map f) :=
      (eLpNorm_map_measure aestronglyMeasurable_id hf).symm
    rw [heq (U t) (hU_meas t ht), heq (U 0) hU0_mem.aemeasurable, hU_stat t ht]
  have hdiff := tendsto_eLpNorm_sub_stationary hΛ hp hU0_mem hSU
  have hU_fin : eLpNorm (U 0) q P ≠ ∞ := hU0_mem.eLpNorm_ne_top
  have htri (f g : Ω → EuclideanSpace ℝ (Fin m))
      (hf : eLpNorm f q P ≠ ∞) (hg : eLpNorm g q P ≠ ∞) :
      (eLpNorm (f + g) q P).toReal ≤ (eLpNorm f q P).toReal + (eLpNorm g q P).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eLpNorm_add_le hq_ge1)).trans_eq
      (ENNReal.toReal_add hf hg)
  have hev_fin : ∀ᶠ t in atTop, eLpNorm (S t) q P ≠ ∞ := by
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp hdiff) 1 one_pos,
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    have h1 := eLpNorm_add_le (μ := P) (f := fun ω ↦ S t ω - U t ω) (g := U t) hq_ge1
    rw [show (fun ω ↦ S t ω - U t ω) + U t = S t from funext fun _ ↦ sub_add_cancel _ _,
      hnorm_U t ht0] at h1
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top ht, hU_fin⟩) h1
  have heLp_lim : Tendsto (fun t : ℝ ↦ (eLpNorm (S t) q P).toReal)
      atTop (𝓝 (eLpNorm (U 0) q P).toReal) := by
    have hdiff_real : Tendsto (fun t : ℝ ↦ (eLpNorm (fun ω ↦ S t ω - U t ω) q P).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiff
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff_real)
    filter_upwards [hev_fin, (ENNReal.tendsto_nhds_zero.mp hdiff) 1 one_pos,
      eventually_ge_atTop (0 : ℝ)] with t htS ht_lt ht0
    have ht_ne : eLpNorm (fun ω ↦ S t ω - U t ω) q P ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ht_lt
    have hneg_e : eLpNorm (fun ω ↦ U t ω - S t ω) q P = eLpNorm (fun ω ↦ S t ω - U t ω) q P := by
      rw [show (fun ω ↦ U t ω - S t ω) = -(fun ω ↦ S t ω - U t ω) from
        funext fun _ ↦ (neg_sub _ _).symm, eLpNorm_neg]
    have h1 := htri (U t) (fun ω ↦ S t ω - U t ω) ((hnorm_U t ht0).symm ▸ hU_fin) ht_ne
    have h2 := htri (S t) (fun ω ↦ U t ω - S t ω) htS (hneg_e ▸ ht_ne)
    rw [show U t + (fun ω ↦ S t ω - U t ω) = S t from funext fun _ ↦ add_sub_cancel _ _,
      hnorm_U t ht0] at h1
    rw [show S t + (fun ω ↦ U t ω - S t ω) = U t from funext fun _ ↦ add_sub_cancel _ _,
      hnorm_U t ht0, hneg_e] at h2
    simpa only [Real.norm_eq_abs] using abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hl_eq (f : Ω → EuclideanSpace ℝ (Fin m)) (hf : AEMeasurable f P)
      (hfin : eLpNorm f q P ≠ ∞) :
      ∫⁻ y : EuclideanSpace ℝ (Fin m), edist 0 y ^ p ∂(P.map f) =
        ENNReal.ofReal ((eLpNorm f q P).toReal ^ p) := by
    rw [lintegral_map' (f := fun y : EuclideanSpace ℝ (Fin m) ↦ edist 0 y ^ p)
      (measurable_edist_right.pow_const p).aemeasurable hf]
    simp_rw [eDist_eq_eNorm_sub, zero_sub, eNorm_neg]
    have hpow := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := P) (f := f) hq0
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable
    have hl : (eLpNorm f q P) ^ p = ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P := by
      rw [hpow, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [← hl, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
      ENNReal.ofReal_toReal hfin]
  rw [hl_eq (U 0) hU0_mem.aemeasurable hU_fin]
  refine (ENNReal.tendsto_ofReal (((Real.continuousAt_rpow_const _ _
    (Or.inr hp_pos.le)).tendsto).comp heLp_lim)).congr' ?_
  filter_upwards [hev_fin, eventually_ge_atTop (0 : ℝ)] with t ht_fin ht0
  exact (hl_eq (S t) (hS_meas t ht0) ht_fin).symm

/-- Convergence $\mathcal{W}_p(S_t, U_0) \to 0$ as $t \to \infty$ for $p \ge 1$
(`foup_arxiv.tex`, Proposition 4.1, lines 740–742). -/
theorem tendsto_wassersteinDist_of_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {p : ℝ} (hp : 1 ≤ p) {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hU0_mem : MemLp (U 0) (ENNReal.ofReal p) P)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) P) (hU_meas : ∀ t ≥ 0, AEMeasurable (U t) P)
    (hU_stat : ∀ t ≥ 0, P.map (U t) = P.map (U 0))
    (hSU : ∀ᶠ t in atTop, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω)) :
    Tendsto (fun t : ℝ ↦ rvWassersteinDist p P (S t) P (U 0)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero, rvWassersteinDist_def,
    wassersteinDist_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_wassersteinEDist_of_stationary hΛ hp hU0_mem hS_meas hU_meas hU_stat hSU)

/-- Proposition 4.1 (`foup_arxiv.tex`): for Hurwitz-stable
$-\Lambda$ and stationary $U_t$ with $U_0 \in L^p(P)$ ($p \ge 1$) satisfying
$S_t = U_t - e^{-\Lambda t} U_0$, we have $S_t - U_t \to 0$ a.s. and in $L^p(P)$, weak
convergence $\mathrm{Law}(S_t) \Rightarrow \mathrm{Law}(U_0)$, moment convergence, and
$\mathcal{W}_p(S_t, U_0) \to 0$. -/
theorem stationaryOU_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {p : ℝ} (hp : 1 ≤ p) {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hU0_mem : MemLp (U 0) (ENNReal.ofReal p) P)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) P) (hU_meas : ∀ t ≥ 0, AEMeasurable (U t) P)
    (hU_stat : ∀ t ≥ 0, P.map (U t) = P.map (U 0))
    (hSU_ae : ∀ᵐ ω ∂P, ∀ᶠ t in atTop, S t ω = U t ω - linearDriftFlow Λ t (U 0 ω))
    (hSU : ∀ᶠ t in atTop, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω))
    (μs : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
    (hμs : ∀ t ≥ 0, (μs t : Measure (EuclideanSpace ℝ (Fin m))) = P.map (S t)) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ S t ω - U t ω) atTop (𝓝 0)) ∧
    Tendsto (fun t : ℝ ↦ eLpNorm (fun ω ↦ S t ω - U t ω) (ENNReal.ofReal p) P) atTop (𝓝 0) ∧
    Tendsto μs atTop (𝓝 ⟨P.map (U 0),
      (Measure.isProbabilityMeasure_map_iff hU0_mem.aemeasurable).mpr ‹_›⟩) ∧
    Tendsto (fun t : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin m), edist 0 y ^ p ∂(P.map (S t)))
      atTop (𝓝 (∫⁻ y : EuclideanSpace ℝ (Fin m), edist 0 y ^ p ∂(P.map (U 0)))) ∧
    Tendsto (fun t : ℝ ↦ rvWassersteinDist p P (S t) P (U 0)) atTop (𝓝 0) :=
  ⟨tendsto_sub_stationary_ae hΛ hSU_ae, tendsto_eLpNorm_sub_stationary hΛ hp hU0_mem hSU,
    tendsto_probabilityMeasure_of_stationary hΛ hp hU0_mem hS_meas hU_meas hU_stat hSU μs hμs,
    tendsto_lintegral_norm_rpow_of_stationary hΛ hp hU0_mem hS_meas hU_meas hU_stat hSU,
    tendsto_wassersteinDist_of_stationary hΛ hp hU0_mem hS_meas hU_meas hU_stat hSU⟩

/-- Wasserstein-$p$ ($p \ge 1$) window and profile cut-off instantiation for a stationary OU linear
process with $\sigma \equiv 1$ and $Z = U_0$ (`foup_arxiv.tex`, Subsection 4.4, lines 735–738,
Theorems 3.5 and 3.6 combined with Proposition 4.1). -/
theorem stationaryOU_cutoff_wasserstein {ΩX Ω : Type*} [MeasurableSpace ΩX] [MeasurableSpace Ω]
    {PX : Measure ΩX} {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hU0_mem : MemLp (U 0) (ENNReal.ofReal p) P)
    (hU_meas : ∀ t ≥ 0, AEMeasurable (U t) P)
    (hU_stat : ∀ t ≥ 0, P.map (U t) = P.map (U 0))
    (hSU : ∀ t ≥ 0, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω))
    (hLaw : HasLinearProcessLaw Λ x PX X P S)
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let σ : ℝ → ℝ := fun _ ↦ 1
    ((∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X P (U 0) σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p P (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + U 0 ω) P (U 0) ∧
        rvWassersteinDist p P (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vCheck + U 0 ω) P (U 0) =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X P (U 0) σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p P (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + U 0 ω) P (U 0) ∧
        rvWassersteinDist p P (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vHat + U 0 ω) P (U 0) =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vHat‖)) ∧
     Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X P (U 0) σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot atTop ∧
     Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X P (U 0) σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0)) ∧
    ((∀ r : ℝ, ∀ v ∈ hartmanOmegaSet Λ x,
      Tendsto (fun ε ↦ multivariateWpDiscrepancy p PX X P (U 0) σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w) * ‖v‖))) ↔
     (∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x, ‖v₁‖ = ‖v₂‖)) := by
  intro σ
  have hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) P := fun t ht ↦ by
    have hUt_lp : MemLp (U t) (ENNReal.ofReal p) P :=
      (memLp_map_measure_iff aestronglyMeasurable_id (hU_meas t ht)).mp
        ((hU_stat t ht) ▸
          (memLp_map_measure_iff aestronglyMeasurable_id hU0_mem.aemeasurable).mpr hU0_mem)
    have hEU0_lp : MemLp (fun ω ↦ linearDriftFlow Λ t (U 0 ω)) (ENNReal.ofReal p) P := by
      simpa only [Function.comp_def, ← linearDriftFlow_def] using
        (NormedSpace.exp (-t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ)).comp_memLp' hU0_mem
    exact (hUt_lp.sub hEU0_lp).ae_eq (hSU t ht).symm
  have hS_meas : ∀ t ≥ 0, AEMeasurable (S t) P := fun t ht ↦
    (hS_lp t ht).aestronglyMeasurable.aemeasurable
  have hSU_ev : ∀ᶠ t in atTop, S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω) :=
    (eventually_ge_atTop (0 : ℝ)).mono hSU
  have hσ := isAsymptoticCutoffScale_const (zero_lt_one : (0 : ℝ) < 1)
  have hS_wp : Tendsto (fun t ↦ rvWassersteinDist p P (fun ω ↦ (σ t)⁻¹ • S t ω) P (U 0))
      atTop (𝓝 0) := by
    simpa only [σ, inv_one, one_smul] using
      tendsto_wassersteinDist_of_stationary hΛ hp hU0_mem hS_meas hU_meas hU_stat hSU_ev
  exact ⟨window_cutoff_wasserstein hp hΛ hx hX hS_lp hU0_mem hσ hLaw hS_wp hw_pos hw,
    profile_cutoff_wasserstein_iff_norm hp hΛ hx hX hS_lp hU0_mem hσ hLaw hS_wp hw_pos hw⟩

/-- Total variation window and profile cut-off instantiation for a stationary OU linear process
with $\sigma \equiv 1$ and $Z = U_0$ (`foup_arxiv.tex`, Remark at line 754–763, Theorems 3.2 and
3.4). -/
theorem stationaryOU_cutoff_tv {ΩX Ω : Type*} [MeasurableSpace ΩX] [MeasurableSpace Ω]
    {PX : Measure ΩX} [IsProbabilityMeasure PX] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {U S : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) P) (hU0_meas : AEMeasurable (U 0) P)
    (hU0_ac : P.map (U 0) ≪ volume) (hLaw : HasLinearProcessLaw Λ x PX X P S)
    (hS_tv : Tendsto (fun t ↦ rvTvDist P (S t) P (U 0)) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let σ : ℝ → ℝ := fun _ ↦ 1
    ((∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X P (U 0) σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist P (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + U 0 ω) P (U 0)) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X P (U 0) σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist P (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + U 0 ω) P (U 0))) ∧
     Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X P (U 0) σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot (𝓝 1) ∧
     Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X P (U 0) σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0)) ∧
    ((∀ r : ℝ, ∀ v ∈ hartmanOmegaSet Λ x,
      Tendsto (fun ε ↦ multivariateTvDiscrepancy PX X P (U 0) σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (rvTvDist P (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • v + U 0 ω) P (U 0)))) ↔
     (∀ ρ : ℝ, 0 < ρ → ∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x,
      rvTvDist P (fun ω ↦ ρ • v₁ + U 0 ω) P (U 0) =
        rvTvDist P (fun ω ↦ ρ • v₂ + U 0 ω) P (U 0))) := by
  intro σ
  have hσ := isAsymptoticCutoffScale_const (zero_lt_one : (0 : ℝ) < 1)
  have hS' : Tendsto (fun t ↦ rvTvDist P (fun ω ↦ (σ t)⁻¹ • S t ω) P (U 0)) atTop (𝓝 0) := by
    simpa only [σ, inv_one, one_smul] using hS_tv
  exact ⟨window_cutoff_tv hΛ hx hX hS_meas hU0_meas hU0_ac hσ hLaw hS' hw_pos hw,
    profile_cutoff_tv_iff hΛ hx hX hS_meas hU0_meas hU0_ac hσ hLaw hS' hw_pos hw⟩

/-! ### 3. Concrete Stationary Ornstein–Uhlenbeck Cut-Off Witness -/

/-- Concrete non-vacuity witness for Subsection 4.4 (`stationaryOUConv`, `stationaryOU_convergence`,
`stationaryOU_cutoff_wasserstein`, and `stationaryOU_cutoff_tv`): for $m = 1$, $\Lambda = 1$,
$x = (1)$, standard Gaussian measure $P = \mathcal{N}(0, 1)$, and stationary-increment continuous
driver $D_t(\omega) = t \omega$, we have $U_t(\omega) = \omega$ for all $t \in \mathbb{R}$,
$S_t(\omega) = (1 - e^{-t})\omega$, $\mathcal{W}_p(S_t, U_0) \to 0$ ($p \ge 1$), and
$\mathrm{d}_{\mathrm{TV}}(S_t, U_0) \to 0$, yielding both Wasserstein-$p$ and total variation
profile cut-off. -/
theorem stationaryOU_cutoff_witness :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let D : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ t • ω
    let U : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := stationaryOUConv Λ D
    let S : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := pathwiseStochasticConv Λ D
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ε t ω ↦ linearDriftFlow Λ t x + ε • S t ω
    (-Λ).IsHurwitzStable ∧ x ≠ 0 ∧
      (∀ t : ℝ, ∀ ω, U t ω = ω) ∧
      (∀ t ≥ 0, ∀ ω, S t ω = U t ω - linearDriftFlow Λ t (U 0 ω)) ∧
      (∀ p : ℝ, 1 ≤ p → Tendsto (fun t ↦ rvWassersteinDist p P (S t) P (U 0)) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ rvTvDist P (S t) P (U 0)) atTop (𝓝 0) ∧
      HasProfileCutoff (multivariateTvDiscrepancy P X P (U 0) (fun _ ↦ 1))
        (multivariateCutoffTime Λ x (fun _ ↦ 1)) (fun _ ↦ 1)
        (fun r ↦ rvTvDist P (fun ω ↦ Real.exp (-r) • x + U 0 ω) P (U 0)) 1 ∧
      (∀ p : ℝ, 1 ≤ p →
        HasProfileCutoff (multivariateWpDiscrepancy p P X P (U 0) (fun _ ↦ 1))
          (multivariateCutoffTime Λ x (fun _ ↦ 1)) (fun _ ↦ 1)
          (fun r ↦ Real.exp (-r)) ⊤) := by
  intro Λ x P D U S X
  have hΛ : (-Λ).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hx : x ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; simp [x] at this
  have hx_norm : ‖x‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [x]
  have hexp_one (u : ℝ) :
      NormedSpace.exp (-u • Λ) = Real.exp (-u) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.exp_smul_one (-u)
  have hflow_eq (u : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
      linearDriftFlow Λ u y = Real.exp (-u) • y := by
    ext i
    have hof := congrFun (ofLp_linearDriftFlow Λ u y) i
    rw [hexp_one u, Matrix.smul_mulVec, Matrix.one_mulVec] at hof
    exact hof
  have hclm_eq (y : EuclideanSpace ℝ (Fin 1)) :
      Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Λ y = y := by
    ext i
    have hof := congrFun (Matrix.ofLp_toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Λ y) i
    rw [show Λ = 1 from rfl, Matrix.one_mulVec] at hof
    exact hof
  have hD_cont (ω : EuclideanSpace ℝ (Fin 1)) : Continuous (fun s ↦ D s ω) :=
    continuous_id.smul continuous_const
  have hD_subexp (ω : EuclideanSpace ℝ (Fin 1)) (β : ℝ) (hβ : 0 < β) :
      ∃ C : ℝ, ∀ s ≤ 0, ‖D s ω‖ ≤ C * Real.exp (-β * s) := by
    refine ⟨β⁻¹ * ‖ω‖, fun s hs ↦ ?_⟩
    have hle : -β * s ≤ Real.exp (-β * s) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (-β * s))
    have hs_le : -s ≤ β⁻¹ * Real.exp (-β * s) := by
      have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hβ).le
      rwa [show β⁻¹ * (-β * s) = -s by field_simp [hβ.ne']] at hmul
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hs]
    exact (mul_le_mul_of_nonneg_right hs_le (norm_nonneg ω)).trans_eq (by ring)
  have hint_u : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u = 1 := by
    let g (u : ℝ) : ℝ := -(Real.exp (-u) * (u + 1))
    have hderiv (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) : HasDerivAt g (Real.exp (-u) * u) u := by
      have hd := (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).mul
        ((hasDerivAt_id u).add_const (1 : ℝ))).neg
      refine hd.congr_deriv ?_
      dsimp only [Function.comp_def, id_eq]; ring
    have hbd_half (u : ℝ) (_ : 0 ≤ u) :
        Real.exp (-u) * (u + 1) ≤ 2 * Real.exp (-(1 / 2) * u) := by
      have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
      have h2 : u + 1 ≤ 2 * Real.exp (u / 2) := by linarith
      calc Real.exp (-u) * (u + 1)
          ≤ Real.exp (-u) * (2 * Real.exp (u / 2)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 2 * (Real.exp (-u) * Real.exp (u / 2)) := by ring
        _ = 2 * Real.exp (-(1 / 2) * u) := by rw [← Real.exp_add]; congr 2; ring
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u) (Ioi (0 : ℝ)) volume :=
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2).mono'
        (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hu.le)]
          exact (mul_le_mul_of_nonneg_left (by linarith : u ≤ u + 1) (Real.exp_pos _).le).trans
            (hbd_half u hu.le))
    have hlim : Tendsto g atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
        (tendsto_const_mul_exp_neg_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)))
      rw [Real.norm_eq_abs, show g u = -(Real.exp (-u) * (u + 1)) from rfl, abs_neg,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
      exact hbd_half u hu
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 hlim]
    simp [g]
  have hU_eq (t : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) : U t ω = ω := by
    have hint := integrableOn_stationaryOUConv hΛ D (hD_cont ω) (hD_subexp ω) t
    dsimp only [U]
    rw [stationaryOUConv_eq_integral_sub hΛ D hint]
    have heq : (fun u : ℝ ↦ Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Λ
        (linearDriftFlow Λ u (D t ω - D (t - u) ω))) =
        fun u ↦ (Real.exp (-u) * u) • ω := funext fun u ↦ by
      rw [hclm_eq, hflow_eq, show D t ω - D (t - u) ω = u • ω by
        dsimp only [D]; rw [← sub_smul]; congr 1; ring, smul_smul]
    rw [heq, integral_smul_const, hint_u, one_smul]
  have hU_fun (t : ℝ) : U t = id := funext (hU_eq t)
  have hSU (t : ℝ) (ht : 0 ≤ t) (ω : EuclideanSpace ℝ (Fin 1)) :
      S t ω = U t ω - linearDriftFlow Λ t (U 0 ω) :=
    (stationaryOUConv_sub_linearDriftFlow_zero Λ D ht
      (integrableOn_stationaryOUConv hΛ D (hD_cont ω) (hD_subexp ω) t)).symm
  have hS_eq (t : ℝ) (ht : 0 ≤ t) (ω : EuclideanSpace ℝ (Fin 1)) :
      S t ω = (1 - Real.exp (-t)) • ω := by
    rw [hSU t ht ω, hU_eq t ω, hU_eq 0 ω, hflow_eq t ω, sub_smul, one_smul]
  have hS_fun (t : ℝ) (ht : 0 ≤ t) : S t = fun ω ↦ (1 - Real.exp (-t)) • ω :=
    funext (hS_eq t ht)
  have hU_meas (t : ℝ) : AEMeasurable (U t) P := by rw [hU_fun t]; exact aemeasurable_id
  have hU_stat (t : ℝ) (_ : 0 ≤ t) : P.map (U t) = P.map (U 0) := by rw [hU_fun t, hU_fun 0]
  have hSU_ae (t : ℝ) (ht : 0 ≤ t) : S t =ᵐ[P] fun ω ↦ U t ω - linearDriftFlow Λ t (U 0 ω) :=
    Eventually.of_forall (hSU t ht)
  have hU0_lp (p : ℝ) : MemLp (U 0) (ENNReal.ofReal p) P := by
    rw [hU_fun 0]; exact IsGaussian.memLp_id P (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hS_meas (t : ℝ) (ht : 0 ≤ t) : AEMeasurable (S t) P := by
    rw [hS_fun t ht]; exact (measurable_const_smul _).aemeasurable
  have hwp (p : ℝ) (hp : 1 ≤ p) :
      Tendsto (fun t ↦ rvWassersteinDist p P (S t) P (U 0)) atTop (𝓝 0) :=
    tendsto_wassersteinDist_of_stationary hΛ hp (hU0_lp p) hS_meas (fun t _ ↦ hU_meas t)
      hU_stat ((eventually_ge_atTop (0 : ℝ)).mono hSU_ae)
  have htv : Tendsto (fun t ↦ rvTvDist P (S t) P (U 0)) atTop (𝓝 0) := by
    have hP1 : P = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      multivariateGaussian_zero_one.symm
    have hcov_lim : Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-t)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        atTop (𝓝 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) := by
        simpa only [one_mul, neg_one_mul] using tendsto_const_mul_exp_neg_atTop 1 one_pos
      have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ 2) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).pow 2
      simpa only [one_smul] using h1.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hsym : ∀ᶠ t : ℝ in atTop,
        (((1 - Real.exp (-t)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm :=
      Eventually.of_forall fun _ ↦ Matrix.IsSymm.smul Matrix.isSymm_one _
    have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
    have hg := tendsto_probTvDist_multivariateGaussian (l := atTop)
      (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 1)))) hcov_lim hsym h1_pd
    refine hg.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    rw [rvTvDist_def, hS_fun t ht, hU_fun 0, Measure.map_id]
    have hmap_S : P.map (fun ω : EuclideanSpace ℝ (Fin 1) ↦ (1 - Real.exp (-t)) • ω) =
        multivariateGaussian 0 (((1 - Real.exp (-t)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      have hv := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 1)) Matrix.PosSemidef.one 0 (1 - Real.exp (-t))
      simpa only [hP1, zero_add, smul_zero, add_zero] using hv
    rw [hmap_S, hP1]
  have hLaw : HasLinearProcessLaw Λ x P X P S := hasLinearProcessLaw_iff.mpr fun _ _ _ _ ↦ rfl
  have hX_meas : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) P := fun _ _ t ht ↦
    aemeasurable_const.add ((measurable_const_smul _).comp_aemeasurable (hS_meas t ht))
  have hU0_ac : P.map (U 0) ≪ volume := by
    rw [hU_fun 0, Measure.map_id]
    dsimp only [P]
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _
  obtain ⟨hrate, hsize, homega⟩ := hartmanParameters_dim_one hΛ hx
  have hΛ00 : Λ 0 0 = 1 := rfl
  rw [hΛ00] at hrate
  have hσ := isAsymptoticCutoffScale_const (zero_lt_one : (0 : ℝ) < 1)
  have hS_tv' : Tendsto (fun t ↦ rvTvDist P (fun ω ↦ ((1 : ℝ))⁻¹ • S t ω) P (U 0)) atTop (𝓝 0) := by
    simpa only [inv_one, one_smul] using htv
  have htv_prof := hasProfileCutoff_multivariate_tv hΛ hx hX_meas hS_meas (hU_meas 0) hU0_ac hσ
    hLaw hS_tv' zero_lt_one tendsto_const_nhds (homega ▸ mem_singleton x)
    (fun ρ _ v₁ hv₁ v₂ hv₂ ↦ by rw [homega, mem_singleton_iff] at hv₁ hv₂; rw [hv₁, hv₂])
  have htv_prof' : HasProfileCutoff (multivariateTvDiscrepancy P X P (U 0) (fun _ ↦ 1))
      (multivariateCutoffTime Λ x (fun _ ↦ 1)) (fun _ ↦ 1)
      (fun r ↦ rvTvDist P (fun ω ↦ Real.exp (-r) • x + U 0 ω) P (U 0)) 1 := by
    simpa only [hrate, hsize, Nat.cast_one, sub_self, zpow_zero, one_mul, neg_mul,
      mul_one] using htv_prof
  refine ⟨hΛ, hx, hU_eq, hSU, hwp, htv, htv_prof', fun p hp ↦ ?_⟩
  have hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) P := fun t ht ↦ by
    rw [hS_fun t ht]
    simpa only [Pi.smul_def, id_eq] using
      (IsGaussian.memLp_id P (ENNReal.ofReal p) ENNReal.ofReal_ne_top).const_smul
        (1 - Real.exp (-t))
  have hS_wp' : Tendsto (fun t ↦ rvWassersteinDist p P (fun ω ↦ ((1 : ℝ))⁻¹ • S t ω) P (U 0))
      atTop (𝓝 0) := by simpa only [inv_one, one_smul] using hwp p hp
  have hwp_prof := hasProfileCutoff_multivariate_wasserstein hp hΛ hx hX_meas hS_lp (hU0_lp p) hσ
    hLaw hS_wp' zero_lt_one tendsto_const_nhds (homega ▸ mem_singleton x)
    (fun v₁ hv₁ v₂ hv₂ ↦ by rw [homega, mem_singleton_iff] at hv₁ hv₂; rw [hv₁, hv₂])
  simpa only [hrate, hsize, Nat.cast_one, sub_self, zpow_zero, one_mul, neg_mul, mul_one,
    hx_norm] using hwp_prof

end StationaryOU

end Papers.arxiv_2502_07911

end
