module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11291.MarkovProcess
public import Papers.arxiv_2510_11291.StabilityAndMargin

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Case-2 Refutation of Sub-Gaussian Tails Under Assumption 1 Alone

This module provides an explicit Case-2 counterexample and formal disproof for Theorem 1 in
Section IV-D (`\label{thm:geo}`, Equations `\label{eq:sch_qtail}`–`\label{eq:sch_tails}`) of
Muhammad Bilal and Xiaolong Xu, *"Network-Optimised Spiking Neural Network (NOS) Scheduling for
6G O-RAN: Spectral Margin and Delay-Tail Control"* (`arXiv:2510.11291v2`,
`References.tex:475–496`), under standard Lean axioms.

## Mathematical Content

Assumption 1 requires only that single-slot arrivals possess **finite
exponential moments** ($\exists \gamma > 0, \mathbb{E}[\exp(\gamma a)] < \infty$, such as
compound-Poisson exponential arrivals `compoundPoissonArrivals r γ` with jump rate $\gamma > 0$),
globally Lipschitz drift, and mean offered load strictly within service capacity. Under these exact
standing hypotheses (together with positive spectral margin $\delta > 0$, stabilizing leak
$\beta < \chi$, small slot step $h$ satisfying both `IsAdmissibleDUSlotStep` and
`IsSmallSlotStepForDrift`, `HasAffineBoxMinorization`, and positive trigger threshold
$v_{\mathrm{th}} > 0$), `nosSlotKernel` is geometrically ergodic with a unique stationary
probability measure $\pi$ and Cramér exponential tails,
**but does NOT in general obey sub-Gaussian backlog or clearing-delay tails**:

For $N = 1$, $M = 1$, $h = 1 / 4$, $\varsigma = 1$, $\alpha = 1 / 10$, $\kappa = 1$,
$\beta = 1 / 10$, $\chi = 11 / 10$, $v_{\mathrm{ref}} = 1 / 2$, $v^* = -1$, $a = 1$,
$b = 1 / 2$, $c = 1 / 10$, $d = 1 / 10$, $\nu = 1$, $\tau_{\mathrm{rst}} = 1$,
$\Delta = 1 / 10$, $\tau_{\mathrm{ctrl}} = 1$, $g = 1 / 10$, $H = 1$, $\sigma_\eta = 1$,
$W = [[1 / 2]]$, $\lambda = 1 / 2$, $\mu^{\min} = 1$, $\bar{x} = 1$, $v_{\mathrm{th}} = 1$,
and compound-Poisson arrival law `compoundPoissonArrivals (fun _ ↦ 1) (fun _ ↦ 2)`
(mean $1 / 2 < 1$, finite exponential moments $\mathbb{E}[\exp(t a)] < \infty$ for all $t < 2$,
and uniform affine box minorization):
* every clause of `NOSArrivalAndDriftAssumptions`, $\beta < \chi$,
  $k = 1 / 20 < k_\star = \frac{31}{20} e^{-1 / 10}$ ($\delta = k_\star - k > 0$),
  `IsAdmissibleDUSlotStep` (at $\varepsilon = 1, h = 1 / 4$), and `IsSmallSlotStepForDrift` holds;
* from any state $X$ in a positive-probability Lyapunov sublevel ball $B = \{X : V(X) \le R_0\}$,
  since $f_{\mathrm{sat}} \ge 0$, the single-step update `nosSlotStep` yields pre-reset excitability
  $v_1 \ge \frac{3}{4} X_v(0) - \frac{1}{4} X_u(0) + \frac{1}{80} X_\xi(0, 0) + \frac{1}{4}\eta_0$,
  so for every $x \ge 0$, choosing $\eta_0$ in the unit-length interval $[A(x), A(x) + 1]$ above
  threshold yields post-reset $v_{\mathrm{next}} \ge x$ with probability $\ge c_0 e^{-8 e x}$,
  uniform over all $X \in B$;
* integrating against the invariant measure $\pi$ gives $\pi\{q_0 \ge x\} \ge c_1 e^{-8 e x}$ for
  all $x \ge 0$, which strictly exceeds $K \exp(-\theta x^2 / \varsigma^2)$ for large $x$, refuting
  both quadratic sub-Gaussian backlog and clearing-delay tails under Assumption 1 alone.

## Main declarations

* `Papers.arxiv_2510_11291.counterexNOSParams`,
  `Papers.arxiv_2510_11291.counterexNOSAssumptions`,
  `Papers.arxiv_2510_11291.counterexNOSMargin_pos`,
  `Papers.arxiv_2510_11291.counterexNOSParams_admissibleDUSlotStep`,
  `Papers.arxiv_2510_11291.counterexNOSParams_smallSlotStep`:
  strict interior non-degenerate witness satisfying every standing hypothesis of Assumption 1,
  `NOSArrivalAndDriftAssumptions`, $v^* < 0$, $k < k_\star$, $\delta > 0$, $\beta < \chi$,
  `IsAdmissibleDUSlotStep`, and `IsSmallSlotStepForDrift`.
* `Papers.arxiv_2510_11291.not_subgaussian_tail_compoundPoisson_witness`:
  unconditional proof that the unique invariant probability measure $\pi$ of `nosSlotKernel` on
  `counterexNOSParams` with compound-Poisson exponential arrivals violates both sub-Gaussian
  backlog and clearing-delay tail bounds for every $\theta > 0$ and $K > 0$.
* `Papers.arxiv_2510_11291.not_forall_thm1_subgaussian_tail_under_assumption1`:
  formal Case-2 negation of the universal sub-Gaussian tail statement under Assumption 1 (even when
  strengthened with `NOSArrivalAndDriftAssumptions`, $\beta < \chi$, `IsAdmissibleDUSlotStep`,
  `IsSmallSlotStepForDrift`, `HasAffineBoxMinorization`, strict positivity of $M, \Delta, d, g,
  \alpha, v_{\mathrm{th}}$, and finite exponential moments
  $\exists t > 0, \mathbb{E}[\exp(t \eta_i)] < \infty$).
* `Papers.arxiv_2510_11291.not_forall_thm1_strict_delay_subgaussian_tail_under_assumption1`:
  formal Case-2 negation of the strict clearing-delay inequality `\Pr\{D_i > \tau\}` in Eq.
  `\label{eq:sch_tails}` under Assumption 1.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory.Kernel

namespace Papers.arxiv_2510_11291

/-! ## Section 1: Compound-Poisson Lower Tail and Sub-Gaussian Impossibility Helpers -/

/-- For any rate $\gamma > 0$ and threshold $u \ge 0$,
`expMeasure γ (Ioi u) = ofReal (exp (-γ * u))`. -/
private lemma expMeasure_Ioi_eq_ofReal {γ u : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) :
    expMeasure γ (Set.Ioi u) = ENNReal.ofReal (Real.exp (-γ * u)) := by
  have hprob : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hreal := TauCeti.Probability.measureReal_Ioi_expMeasure hγ u
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu))] at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure γ) _), ← Measure.real_def, hreal,
    neg_mul]

/-- For any rate $\gamma > 0$ and $u \ge 0$, `expMeasure γ (Icc u (u + 1))` has a strict positive
exponential lower bound $\exp(-\gamma u) (1 - e^{-\gamma})$. -/
private lemma expMeasure_Icc_ge {γ u : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) :
    ENNReal.ofReal (Real.exp (-γ * u) * (1 - Real.exp (-γ))) ≤
      expMeasure γ (Set.Icc u (u + 1)) := by
  have hu1 : 0 ≤ u + 1 := by linarith
  have hsplit : Set.Ioi u = Set.Ioc u (u + 1) ∪ Set.Ioi (u + 1) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x (u + 1) with hx1 | hx1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr hx1
    · rintro (⟨hx, _⟩ | hx) <;> linarith
  have hdisj : Disjoint (Set.Ioc u (u + 1)) (Set.Ioi (u + 1)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
  have hunion : expMeasure γ (Set.Ioi u) =
      expMeasure γ (Set.Ioc u (u + 1)) + expMeasure γ (Set.Ioi (u + 1)) := by
    rw [hsplit, measure_union hdisj measurableSet_Ioi]
  rw [expMeasure_Ioi_eq_ofReal hγ hu, expMeasure_Ioi_eq_ofReal hγ hu1] at hunion
  have hIoc_eq : expMeasure γ (Set.Ioc u (u + 1)) =
      ENNReal.ofReal (Real.exp (-γ * u) * (1 - Real.exp (-γ))) := by
    have hid : Real.exp (-γ * u) =
        Real.exp (-γ * u) * (1 - Real.exp (-γ)) + Real.exp (-γ * (u + 1)) := by
      rw [show -γ * (u + 1) = -γ * u + -γ by ring, Real.exp_add]
      ring
    have hnn1 : 0 ≤ Real.exp (-γ * u) * (1 - Real.exp (-γ)) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    rw [hid, ENNReal.ofReal_add hnn1 (Real.exp_pos _).le] at hunion
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hunion.symm
  rw [← hIoc_eq]
  exact measure_mono Set.Ioc_subset_Icc_self

/-- For compound-Poisson exponential arrivals `compoundPoissonArrivalLaw r γ` with $r > 0$,
$\gamma > 0$, and $u \ge 0$, the interval $[u, u + 1]$ has probability at least
$r e^{-r} (1 - e^{-\gamma}) e^{-\gamma u}$. -/
private lemma compoundPoissonArrivalLaw_Icc_ge {r : ℝ≥0} {γ u : ℝ}
    (hr : 0 < (r : ℝ)) (hγ : 0 < γ) (hu : 0 ≤ u) :
    ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ)) * (1 - Real.exp (-γ)) * Real.exp (-γ * u)) ≤
      compoundPoissonArrivalLaw r γ (Set.Icc u (u + 1)) := by
  have h1 := Measure.le_iff'.mp (compoundPoissonMeasure_ge_smul_expMeasure r γ) (Set.Icc u (u + 1))
  rw [_root_.smul_apply, smul_eq_mul] at h1
  have h2 := expMeasure_Icc_ge hγ hu
  have hnn : 0 ≤ (r : ℝ) * Real.exp (-(r : ℝ)) := mul_nonneg hr.le (Real.exp_pos _).le
  have hprod : ENNReal.ofReal
      ((r : ℝ) * Real.exp (-(r : ℝ)) * (1 - Real.exp (-γ)) * Real.exp (-γ * u)) =
      ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ))) *
        ENNReal.ofReal (Real.exp (-γ * u) * (1 - Real.exp (-γ))) := by
    rw [← ENNReal.ofReal_mul hnn]
    congr 1
    ring
  rw [hprod]
  exact (mul_le_mul_of_nonneg_left h2 bot_le).trans h1

/-- No sub-Gaussian upper bound $K \exp(-\theta x^2)$ ($\theta > 0, K > 0$) can dominate an
exponential lower bound $c \exp(-\alpha x)$ ($c > 0, \alpha > 0$) for all $x \ge 0$. -/
private lemma not_exp_lower_le_subgaussian {c α θ K : ℝ}
    (hc : 0 < c) (_hα : 0 < α) (hθ : 0 < θ) (hK : 0 < K) :
    ¬ (∀ x ≥ 0, c * Real.exp (-α * x) ≤ K * Real.exp (-θ * x ^ 2)) := by
  intro h
  set B : ℝ := max 1 ((α + Real.log (K / c + 1)) / θ + 1)
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hB1 : 1 ≤ B := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hB2 : (α + Real.log (K / c + 1)) / θ + 1 ≤ B := le_max_right _ _
  have hbound : (α + Real.log (K / c + 1)) / θ < (n : ℝ) := by linarith
  have hmul : α + Real.log (K / c + 1) < θ * (n : ℝ) := by
    linarith [(div_lt_iff₀ hθ).mp hbound]
  have hquad : α * (n : ℝ) + Real.log (K / c + 1) < θ * (n : ℝ) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (K / c + 1) := Real.log_nonneg (by linarith [div_pos hK hc])
    nlinarith
  have hexp_ratio : K / c < Real.exp (θ * (n : ℝ) ^ 2 - α * (n : ℝ)) := by
    have h1 : K / c < K / c + 1 := by linarith
    have h2 : K / c + 1 = Real.exp (Real.log (K / c + 1)) :=
      (Real.exp_log (by linarith [div_pos hK hc])).symm
    have h3 : Real.exp (Real.log (K / c + 1)) < Real.exp (θ * (n : ℝ) ^ 2 - α * (n : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hcontra : K * Real.exp (-θ * (n : ℝ) ^ 2) < c * Real.exp (-α * (n : ℝ)) := by
    have h1 : K < c * Real.exp (θ * (n : ℝ) ^ 2 - α * (n : ℝ)) := by
      linarith [(div_lt_iff₀ hc).mp hexp_ratio]
    have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-θ * (n : ℝ) ^ 2))
    have h3 : c * Real.exp (θ * (n : ℝ) ^ 2 - α * (n : ℝ)) * Real.exp (-θ * (n : ℝ) ^ 2) =
        c * Real.exp (-α * (n : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith
  linarith [h (n : ℝ) hn_pos.le]

/-! ## Section 2: Concrete Intended-Domain Counterexample Witness -/

/-- Concrete 1-bearer non-degenerate NOS parameter bundle satisfying every clause of Assumption
1, `NOSArrivalAndDriftAssumptions`, stabilizing leak
$\beta = 1 / 10 < 11 / 10 = \chi$, subthreshold equilibrium $v^* = -1 < 0$, positive control delay
$\Delta = 1 / 10 > 0$, positive coupling $g = 1 / 10 > 0$ with $W = [[1 / 2]]$, positive
saturation $\alpha = 1 / 10 > 0$, positive reset increments $c = d = 1 / 10 > 0$, and strictly
positive spectral margin $\delta = \frac{31}{20} e^{-1 / 10} - \frac{1}{20} > 0$. -/
@[expose] noncomputable def counterexNOSParams : NOSParameters 1 where
  ς := 1
  α := 1 / 10
  κ := 1
  β := 1 / 10
  χ := 11 / 10
  vRef := 1 / 2
  vStar := -1
  a := 1
  b := 1 / 2
  c := 1 / 10
  d := 1 / 10
  ν := 1
  τRst := 1
  Δ := 1 / 10
  τCtrl := 1
  g := 1 / 10
  H := 1
  σEta := 1
  W := ![![1 / 2]]
  lam := fun _ ↦ 1 / 2
  μMin := fun _ ↦ 1
  xBar := fun _ ↦ 1

lemma counterexNOSParams_dBar : counterexNOSParams.dBar = -21 / 20 := by
  rw [NOSParameters.dBar_def, effectiveDamping_def, fSatDeriv_def]
  dsimp [counterexNOSParams]
  norm_num

lemma counterexNOSParams_kStar0 : counterexNOSParams.kStar0 = 31 / 20 := by
  rw [NOSParameters.kStar0_def, counterexNOSParams_dBar, kStarZero_def]
  dsimp [counterexNOSParams]
  norm_num

lemma counterexNOSParams_kStar : counterexNOSParams.kStar = (31 / 20) * Real.exp (-1 / 10) := by
  rw [NOSParameters.kStar_def, counterexNOSParams_kStar0, kStarEnvelope_def]
  dsimp [counterexNOSParams]
  norm_num

lemma counterexNOSParams_W_spectralRadius : counterexNOSParams.W.realSpectralRadius = 1 / 2 := by
  have hW : ∀ i j : Fin 1, 0 ≤ counterexNOSParams.W i j := fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    dsimp [counterexNOSParams]
    norm_num
  have hWv : Matrix.mulVec counterexNOSParams.W (fun _ : Fin 1 ↦ (1 : ℝ)) =
      (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i
    rw [Fin.eq_zero i]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hW0 : counterexNOSParams.W 0 0 = 1 / 2 := rfl
    rw [hW0, mul_one]
  have hspec :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hW (fun _ : Fin 1 ↦ zero_lt_one) hWv
  rw [Matrix.realSpectralRadius_def]
  change (spectralRadius ℂ (counterexNOSParams.W.map Complex.ofReal)).toReal = 1 / 2
  rw [hspec, ENNReal.toReal_ofReal (by norm_num)]

lemma counterexNOSParams_perronFeedbackGain :
    perronFeedbackGain counterexNOSParams.g counterexNOSParams.H counterexNOSParams.W = 1 / 20 := by
  rw [perronFeedbackGain_def, counterexNOSParams_W_spectralRadius]
  dsimp [counterexNOSParams]
  norm_num

lemma counterexNOSParams_perronFeedbackGain_lt_kStar :
    perronFeedbackGain counterexNOSParams.g counterexNOSParams.H counterexNOSParams.W <
      counterexNOSParams.kStar := by
  rw [counterexNOSParams_perronFeedbackGain, counterexNOSParams_kStar]
  have hexp : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  nlinarith

/-- `counterexNOSParams` has strictly positive spectral margin
$\delta = \frac{31}{20} e^{-1 / 10} - \frac{1}{20} > 0$. -/
theorem counterexNOSMargin_pos : 0 < counterexNOSParams.margin := by
  rw [NOSParameters.margin_def, spectralMargin_pos_iff]
  exact counterexNOSParams_perronFeedbackGain_lt_kStar

/-- `counterexNOSParams` has a strictly negative subthreshold equilibrium $v^* = -1 < 0$. -/
theorem counterexNOSParams_vStar_neg : counterexNOSParams.vStar < 0 := by
  dsimp [counterexNOSParams]
  norm_num

/-- `counterexNOSParams` satisfies all clauses of `NOSArrivalAndDriftAssumptions`. -/
theorem counterexNOSAssumptions : NOSArrivalAndDriftAssumptions counterexNOSParams where
  σEta_pos := by dsimp [counterexNOSParams]; norm_num
  α_nonneg := by dsimp [counterexNOSParams]; norm_num
  κ_pos := by dsimp [counterexNOSParams]; norm_num
  a_pos := by dsimp [counterexNOSParams]; norm_num
  b_pos := by dsimp [counterexNOSParams]; norm_num
  ν_pos := by dsimp [counterexNOSParams]; norm_num
  τRst_pos := by dsimp [counterexNOSParams]; norm_num
  ς_pos := by dsimp [counterexNOSParams]; norm_num
  H_pos := by dsimp [counterexNOSParams]; norm_num
  τCtrl_pos := by dsimp [counterexNOSParams]; norm_num
  g_nonneg := by dsimp [counterexNOSParams]; norm_num
  Δ_nonneg := by dsimp [counterexNOSParams]; norm_num
  W_nonneg := fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    dsimp [counterexNOSParams]
    norm_num
  μMin_pos := fun _ ↦ by dsimp [counterexNOSParams]; norm_num
  xBar_pos := fun _ ↦ by dsimp [counterexNOSParams]; norm_num
  xBar_le_one := fun _ ↦ by dsimp [counterexNOSParams]; norm_num
  lam_nonneg := fun _ ↦ by dsimp [counterexNOSParams]; norm_num
  load_lt_capacity := fun _ ↦ by dsimp [counterexNOSParams]; norm_num

lemma counterexNOSParams_leak : counterexNOSParams.β < counterexNOSParams.χ := by
  dsimp [counterexNOSParams]; norm_num

/-- `counterexNOSParams` satisfies the Foster–Lyapunov contraction step condition at $h = 1 / 4$. -/
theorem counterexNOSParams_smallSlotStep :
    IsSmallSlotStepForDrift counterexNOSParams (1 / 4) := by
  rw [isSmallSlotStepForDrift_iff]
  dsimp [counterexNOSParams]
  have habs : |((1 / 10 : ℝ) - 11 / 10) + 1| = 0 := by norm_num
  rw [habs]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private lemma toEuclideanCLM_norm_le_two_of_abs_le_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, |A i j| ≤ 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Real.norm_eq_abs, sq_abs]
  have h00 : (A 0 0) ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA 0 0) 2
  have h01 : (A 0 1) ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA 0 1) 2
  have h10 : (A 1 0) ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA 1 0) 2
  have h11 : (A 1 1) ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA 1 1) 2
  nlinarith [sq_nonneg (A 0 0 * x.ofLp 0 - A 0 1 * x.ofLp 1),
    sq_nonneg (A 1 0 * x.ofLp 0 - A 1 1 * x.ofLp 1),
    sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

/-- `counterexNOSParams` satisfies strict explicit-Euler DU slot admissibility at safeguard
$\varepsilon = 1$ and $h = 1 / 4 < 1 / L$. -/
theorem counterexNOSParams_admissibleDUSlotStep :
    IsAdmissibleDUSlotStep counterexNOSParams.α counterexNOSParams.κ
      counterexNOSParams.β counterexNOSParams.χ counterexNOSParams.dBar
      counterexNOSParams.a counterexNOSParams.b
      (perronFeedbackGain counterexNOSParams.g counterexNOSParams.H counterexNOSParams.W)
      1 (1 / 4) := by
  set k : ℝ := perronFeedbackGain counterexNOSParams.g counterexNOSParams.H counterexNOSParams.W
  have hk_eq : k = 1 / 20 := counterexNOSParams_perronFeedbackGain
  have hL_pos : 0 < driftLipConst counterexNOSParams.α counterexNOSParams.κ counterexNOSParams.β
      counterexNOSParams.χ counterexNOSParams.a counterexNOSParams.b :=
    counterexNOSAssumptions.lipConst_pos
  have hL_lt : driftLipConst counterexNOSParams.α counterexNOSParams.κ counterexNOSParams.β
      counterexNOSParams.χ counterexNOSParams.a counterexNOSParams.b < 4 := by
    rw [driftLipConst_apply, lSat_apply]
    dsimp [counterexNOSParams]
    have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have habs : |(1 / 10 : ℝ) - 11 / 10| = 1 := by norm_num
    rw [Real.sqrt_one, habs, max_lt_iff]
    exact ⟨by linarith, by norm_num⟩
  have hop_nonneg :=
    closedLoopOpNorm_nonneg counterexNOSParams.dBar counterexNOSParams.a counterexNOSParams.b k
  have hop_le :
      closedLoopOpNorm counterexNOSParams.dBar counterexNOSParams.a counterexNOSParams.b k ≤ 2 := by
    rw [closedLoopOpNorm_def]
    refine toEuclideanCLM_norm_le_two_of_abs_le_one fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · change |closedLoopZeroDelayMatrix counterexNOSParams.dBar counterexNOSParams.a
        counterexNOSParams.b k 0 0| ≤ 1
      rw [closedLoopZeroDelayMatrix_zero_zero, counterexNOSParams_dBar, hk_eq]
      norm_num
    · change |closedLoopZeroDelayMatrix counterexNOSParams.dBar counterexNOSParams.a
        counterexNOSParams.b k 0 1| ≤ 1
      rw [closedLoopZeroDelayMatrix_zero_one]
      norm_num
    · change |closedLoopZeroDelayMatrix counterexNOSParams.dBar counterexNOSParams.a
        counterexNOSParams.b k 1 0| ≤ 1
      rw [closedLoopZeroDelayMatrix_one_zero]
      dsimp [counterexNOSParams]
      norm_num
    · change |closedLoopZeroDelayMatrix counterexNOSParams.dBar counterexNOSParams.a
        counterexNOSParams.b k 1 1| ≤ 1
      rw [closedLoopZeroDelayMatrix_one_one]
      dsimp [counterexNOSParams]
      norm_num
  have hω_eq : omegaZero counterexNOSParams.a counterexNOSParams.b = 0 := by
    dsimp [counterexNOSParams]
    exact omegaZero_eq_zero_of_lt (by norm_num)
  refine ⟨by norm_num, ?_, fun hω ↦ ?_⟩
  · rw [duStepBound_def, lt_min_iff, lt_div_iff₀ hL_pos, lt_div_iff₀ (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [hω_eq] at hω
    exact False.elim (lt_irrefl 0 hω)

/-! ## Section 3: One-Step Lower Tail and Case-2 Disproof -/

/-- Lower bound for `nosSlotEulerV` on `counterexNOSParams` with `M = 1` and `h = 1 / 4`:
since $f_{\mathrm{sat}} \ge 0$ and $\frac{1}{4}\chi v_{\mathrm{ref}} > 0$,
$v_1 \ge \frac{3}{4} X_v(0) - \frac{1}{4} X_u(0) + \frac{1}{80} X_\xi(0, 0) + \frac{1}{4}\eta_0$. -/
private lemma counterex_nosSlotEulerV_ge (X : NOSAugmentedState 1 1) (η : Fin 1 → ℝ) :
    (3 / 4 : ℝ) * X.1 0 - (1 / 4 : ℝ) * X.2.1 0 + (1 / 80 : ℝ) * X.2.2 0 0 +
        (1 / 4 : ℝ) * η 0 ≤
      nosSlotEulerV counterexNOSParams (1 / 4) X η 0 := by
  rw [nosSlotEulerV_def, nosExcitabilityDrift_def]
  have hsum : (∑ j : Fin 1, counterexNOSParams.W 0 j * nosDelayLineDelayed X.2.2 j) =
      (1 / 2 : ℝ) * X.2.2 0 0 := by
    rw [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hW : counterexNOSParams.W 0 0 = 1 / 2 := rfl
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hW, nosDelayLineDelayed_succ, hlast]
  rw [hsum]
  have hsat : 0 ≤ fSat counterexNOSParams.α counterexNOSParams.κ (X.1 0) :=
    fSat_nonneg counterexNOSAssumptions.α_nonneg counterexNOSAssumptions.κ_pos _
  have hβ : counterexNOSParams.β = 1 / 10 := rfl
  have hχ : counterexNOSParams.χ = 11 / 10 := rfl
  have hvRef : counterexNOSParams.vRef = 1 / 2 := rfl
  have hg : counterexNOSParams.g = 1 / 10 := rfl
  have hς : counterexNOSParams.ς = 1 := rfl
  rw [hβ, hχ, hvRef, hg, hς]
  linarith

/-- Lower bound on `(nosSlotStep ... η X).1 0` after conditional soft reset for `counterexNOSParams`
whenever $v_1 \ge 1$: since $c = 1 / 10 \ge 0$ and $e^{-1} \le 1$,
$(X_{\mathrm{next}})_0 \ge e^{-1} v_1$. -/
private lemma counterex_postResetV_ge {v1 u1 : ℝ} (hv1 : 1 ≤ v1) :
    Real.exp (-1) * v1 ≤
      (nosResetState 1 counterexNOSParams.c counterexNOSParams.d counterexNOSParams.ν
        counterexNOSParams.τRst 1 0 1 v1 u1).1 := by
  have htrig : (1 : ℝ) ≤ spikeTriggerRatio 1 v1 0 1 := by
    rw [spikeTriggerRatio_apply]
    linarith
  rw [nosResetState_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h htrig)), softResetV_apply]
  dsimp [counterexNOSParams]
  have hexp_le : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp_eq : (-1 : ℝ) * 1 = -1 := by ring
  rw [hexp_eq]
  linarith

/-- On `counterexNOSParams` (`M = 1`, `h = 1 / 4`), for any state $X$ with $|X_v(0)| \le B_0$,
$|X_u(0)| \le B_0$, $|X_\xi(0, 0)| \le B_0$ ($B_0 \ge 0$), any threshold $x \ge 0$, and any arrival
jump $\eta_0$ in $[A(x), A(x) + 1]$ with $A(x) = 4 (e^1 \max(1, x) + 2 B_0)$, the next state
satisfies $x \le \mathrm{stateBacklog}\,1\,(X_{\mathrm{next}})\,0$ and
$x \le \mathrm{stateDelay}\,1\,\mu_{\min}\,\bar{x}\,(X_{\mathrm{next}})\,0$. -/
private lemma counterex_step_backlog_ge_of_arrival_mem {B0 x : ℝ} (hB0 : 0 ≤ B0) (_hx : 0 ≤ x)
    {X : NOSAugmentedState 1 1} (hXv : |X.1 0| ≤ B0) (hXu : |X.2.1 0| ≤ B0)
    (hXξ : |X.2.2 0 0| ≤ B0) {η : Fin 1 → ℝ}
    (hη : 4 * (Real.exp 1 * max 1 x + 2 * B0) ≤ η 0 ∧
      η 0 ≤ 4 * (Real.exp 1 * max 1 x + 2 * B0) + 1) :
    x ≤ stateBacklog counterexNOSParams.ς
        (nosSlotStep counterexNOSParams (1 / 4) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 η X) 0 ∧
      x ≤ stateDelay counterexNOSParams.ς counterexNOSParams.μMin counterexNOSParams.xBar
        (nosSlotStep counterexNOSParams (1 / 4) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 η X) 0 := by
  have hv1_ge : Real.exp 1 * max 1 x ≤
      nosSlotEulerV counterexNOSParams (1 / 4) X η 0 := by
    have hge := counterex_nosSlotEulerV_ge X η
    have h1 : -B0 ≤ X.1 0 := (abs_le.mp hXv).1
    have h2 : X.2.1 0 ≤ B0 := (abs_le.mp hXu).2
    have h3 : -B0 ≤ X.2.2 0 0 := (abs_le.mp hXξ).1
    linarith [hη.1]
  have hv1_ge_1 : 1 ≤ nosSlotEulerV counterexNOSParams (1 / 4) X η 0 := by
    have h1 : 1 ≤ Real.exp 1 * max 1 x :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (le_max_left 1 x)
    linarith
  have hv_next : x ≤
      (nosSlotStep counterexNOSParams (1 / 4) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 η X).1 0 := by
    have hpr := counterex_postResetV_ge
      (u1 := nosSlotEulerU counterexNOSParams (1 / 4) X 0) hv1_ge_1
    have hmul : Real.exp (-1) * (Real.exp 1 * max 1 x) ≤
        Real.exp (-1) * nosSlotEulerV counterexNOSParams (1 / 4) X η 0 :=
      mul_le_mul_of_nonneg_left hv1_ge (Real.exp_pos _).le
    have hcancel : Real.exp (-1) * (Real.exp 1 * max 1 x) = max 1 x := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    exact (le_max_right 1 x).trans (hmul.trans hpr)
  have hbacklog : x ≤ stateBacklog counterexNOSParams.ς
      (nosSlotStep counterexNOSParams (1 / 4) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 η X) 0 := by
    rw [stateBacklog_apply]
    have hς : counterexNOSParams.ς = 1 := rfl
    rw [hς, one_mul]
    exact hv_next.trans (le_max_right 0 _)
  refine ⟨hbacklog, ?_⟩
  rw [stateDelay_apply]
  have hς : counterexNOSParams.ς = 1 := rfl
  have hμ : counterexNOSParams.μMin 0 = 1 := rfl
  have hxBar : counterexNOSParams.xBar 0 = 1 := rfl
  rw [hς, hμ, hxBar, one_mul, one_mul, div_one]
  exact hv_next.trans (le_max_right 0 _)

/-- Any integrable non-negative Lyapunov weight $V \in L^1(\pi)$ with
$\int V\,\mathrm{d}\pi \le M_1$ gives at least $1 / 2$ probability mass to the sublevel set
$\{X : V(X) \le 2 M_1 + 1\}$. -/
private lemma prob_sublevel_ge_half_of_integral_le {S : Type*} [MeasurableSpace S]
    {π : Measure S} [IsProbabilityMeasure π] {V : S → ℝ} (hV_meas : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) (hV_int : Integrable V π) {M₁ : ℝ} (_hM₁ : 0 ≤ M₁)
    (hInt : ∫ x, V x ∂π ≤ M₁) :
    ENNReal.ofReal (1 / 2) ≤ π {x | V x ≤ 2 * M₁ + 1} := by
  set R₀ : ℝ := 2 * M₁ + 1
  have hR₀ : 0 < R₀ := by linarith
  have hS_meas : MeasurableSet {x : S | V x ≤ R₀} :=
    measurableSet_le hV_meas measurable_const
  have hSc_meas : MeasurableSet ({x : S | V x ≤ R₀}ᶜ) := hS_meas.compl
  have hmarkov : R₀ * π.real ({x : S | V x ≤ R₀}ᶜ) ≤ ∫ x, V x ∂π := by
    have hind_int : Integrable (({x : S | V x ≤ R₀}ᶜ).indicator fun _ ↦ R₀) π :=
      (integrable_const R₀).indicator hSc_meas
    have hpt : ∀ x : S, (({x : S | V x ≤ R₀}ᶜ).indicator fun _ ↦ R₀) x ≤ V x := by
      intro x
      by_cases hx : x ∈ ({x : S | V x ≤ R₀}ᶜ)
      · rw [Set.indicator_of_mem hx]
        have hxgt : R₀ < V x := not_le.mp hx
        exact hxgt.le
      · rw [Set.indicator_of_notMem hx]
        exact hV0 x
    have hm := integral_mono hind_int hV_int hpt
    rw [integral_indicator hSc_meas, setIntegral_const, smul_eq_mul, mul_comm] at hm
    exact hm
  have hcompl_le : π.real ({x : S | V x ≤ R₀}ᶜ) ≤ 1 / 2 := by
    have h1 : R₀ * π.real ({x : S | V x ≤ R₀}ᶜ) ≤ M₁ := hmarkov.trans hInt
    have h2 : M₁ ≤ (1 / 2 : ℝ) * R₀ := by dsimp [R₀]; linarith
    have h3 : R₀ * π.real ({x : S | V x ≤ R₀}ᶜ) ≤ R₀ * (1 / 2 : ℝ) := by linarith
    exact (mul_le_mul_iff_right₀ hR₀).mp h3
  have hunion : π.real {x : S | V x ≤ R₀} + π.real ({x : S | V x ≤ R₀}ᶜ) = 1 := by
    have hdisj : Disjoint {x : S | V x ≤ R₀} ({x : S | V x ≤ R₀}ᶜ) := disjoint_compl_right
    have hu : {x : S | V x ≤ R₀} ∪ ({x : S | V x ≤ R₀}ᶜ) = Set.univ := Set.union_compl_self _
    have hm : π ({x : S | V x ≤ R₀} ∪ ({x : S | V x ≤ R₀}ᶜ)) =
        π {x : S | V x ≤ R₀} + π ({x : S | V x ≤ R₀}ᶜ) := measure_union hdisj hSc_meas
    rw [hu, measure_univ] at hm
    have hne1 : π {x : S | V x ≤ R₀} ≠ ∞ := measure_ne_top π _
    have hne2 : π ({x : S | V x ≤ R₀}ᶜ) ≠ ∞ := measure_ne_top π _
    have hreal := congrArg ENNReal.toReal hm.symm
    rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at hreal
    exact hreal
  have hS_ge : (1 / 2 : ℝ) ≤ π.real {x : S | V x ≤ R₀} := by linarith
  rw [Measure.real_def] at hS_ge
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top π _)).mpr hS_ge

/-- Core exponential lower bound on the invariant measure `π` of `nosSlotKernel` (`M = 1`,
`h = 1 / 4`) on `counterexNOSParams` with compound-Poisson exponential arrivals
`compoundPoissonArrivals 1 2`. -/
private lemma counterex_stationary_backlog_exp_lower_bound :
    let P := counterexNOSParams
    let r : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ 2
    let arrLaw := compoundPoissonArrivals r γ
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let rBar : Fin 1 → ℝ := fun _ ↦ 0
    let κ := nosSlotKernel (M := 1) P (1 / 4) μ rBar 1 1 arrLaw
    ∃ π : Measure (NOSAugmentedState 1 1),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState 1 1), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      HasAffineBoxMinorization arrLaw ∧
      (∀ t < (2 : ℝ), Integrable (fun η : Fin 1 → ℝ ↦ Real.exp (t * η 0)) arrLaw) ∧
      (∀ i : Fin 1, ∫ η : Fin 1 → ℝ, η i ∂arrLaw = P.lam i) ∧
      ∃ c_low > 0, ∃ α_low > 0, ∀ x ≥ 0,
        c_low * Real.exp (-α_low * x) ≤ π.real {X | x ≤ stateBacklog P.ς X 0} := by
  intro P r γ arrLaw μ rBar κ
  have hr : ∀ i : Fin 1, 0 < (r i : ℝ) := fun _ ↦ zero_lt_one
  have hγ : ∀ i : Fin 1, 0 < γ i := fun _ ↦ zero_lt_two
  have hμ : ∀ i : Fin 1, 0 < μ i := fun _ ↦ zero_lt_one
  have hrBar : ∀ i : Fin 1, 0 ≤ rBar i := fun _ ↦ le_rfl
  have : IsProbabilityMeasure arrLaw := isProbabilityMeasure_compoundPoissonArrivals r hγ
  have hAff : HasAffineBoxMinorization arrLaw :=
    hasAffineBoxMinorization_compoundPoissonArrivals r hr hγ
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, _, _, _⟩ :=
    nosSlotKernel_geometric_ergodic_and_moment_bounds (M := 1) μ rBar 1 1 r γ
      counterexNOSAssumptions counterexNOSParams_leak counterexNOSParams_smallSlotStep
      hr hγ hμ hrBar zero_lt_one
  have hmom_exp : ∀ t < (2 : ℝ), Integrable (fun η : Fin 1 → ℝ ↦ Real.exp (t * η 0)) arrLaw :=
    fun t ht ↦ integrable_exp_mul_coord_compoundPoissonArrivals r hγ 0 ht
  have hmean : ∀ i : Fin 1, ∫ η : Fin 1 → ℝ, η i ∂arrLaw = P.lam i := fun i ↦ by
    rw [Fin.eq_zero i, integral_coord_compoundPoissonArrivals r hγ 0]
    norm_num [r, γ, P, counterexNOSParams]
  set cξ : ℝ := nosDelayLyapunovCoeff P 1 (1 / 4)
  have hcξ_pos : 0 < cξ :=
    nosDelayLyapunovCoeff_pos 1 (by norm_num) counterexNOSParams_leak counterexNOSAssumptions.a_pos
  have hV_meas : Measurable (nosLyapunovWeight (M := 1) P cξ) :=
    measurable_nosLyapunovWeight P cξ
  have hV0 : ∀ X : NOSAugmentedState 1 1, 0 ≤ nosLyapunovWeight P cξ X :=
    fun X ↦ nosLyapunovWeight_nonneg counterexNOSAssumptions.a_pos counterexNOSAssumptions.b_pos
      hcξ_pos.le X
  set M₁ : ℝ := max 0 (∫ X, nosLyapunovWeight P cξ X ∂π)
  have hM₁_nn : 0 ≤ M₁ := le_max_left 0 _
  have hInt_le : ∫ X, nosLyapunovWeight P cξ X ∂π ≤ M₁ := le_max_right 0 _
  set R₀ : ℝ := 2 * M₁ + 1
  have hR₀_pos : 0 < R₀ := by linarith
  set S₀ : Set (NOSAugmentedState 1 1) := {X | nosLyapunovWeight P cξ X ≤ R₀}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_le hV_meas measurable_const
  have hS₀_prob : ENNReal.ofReal (1 / 2) ≤ π S₀ :=
    prob_sublevel_ge_half_of_integral_le hV_meas hV0 hVπ hM₁_nn hInt_le
  set B₀ : ℝ := max (Real.sqrt R₀) (Real.sqrt (2 * R₀ / cξ))
  have hB₀_nn : 0 ≤ B₀ := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hS₀_bound : ∀ X ∈ S₀, |X.1 0| ≤ B₀ ∧ |X.2.1 0| ≤ B₀ ∧ |X.2.2 0 0| ≤ B₀ := by
    intro X hX
    have hV_le : nosLyapunovWeight P cξ X ≤ R₀ := hX
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt
        ((sq_stateV_le_nosLyapunovWeight counterexNOSAssumptions.a_pos
          counterexNOSAssumptions.b_pos hcξ_pos.le X 0).trans hV_le)
    · refine le_trans ?_ (le_max_left _ _)
      have hu_sq := sq_stateU_le_nosLyapunovWeight counterexNOSAssumptions.a_pos
        counterexNOSAssumptions.b_pos hcξ_pos.le X 0
      have hab_eq : P.a * P.b = 1 / 2 := by dsimp [P, counterexNOSParams]; norm_num
      rw [hab_eq] at hu_sq
      have hu_le : (X.2.1 0) ^ 2 ≤ R₀ := by
        change (stateU X 0) ^ 2 ≤ R₀
        linarith
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt hu_le
    · refine le_trans ?_ (le_max_right _ _)
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      have hdel_sq := sq_stateDelayLine_le_nosLyapunovWeight counterexNOSAssumptions.a_pos
        counterexNOSAssumptions.b_pos hcξ_pos X 0 0
      have hpow_eq : (2 : ℝ) ^ (1 : ℕ) = 2 := by norm_num
      rw [hpow_eq] at hdel_sq
      exact Real.sqrt_le_sqrt (hdel_sq.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV_le (by norm_num)) hcξ_pos.le))
  set c_cp : ℝ := (1 : ℝ) * Real.exp (-1) * (1 - Real.exp (-2))
  have hc_cp_pos : 0 < c_cp := by
    have h1 : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  set c_low : ℝ := (1 / 2) * c_cp * Real.exp (-8 * (Real.exp 1 + 2 * B₀))
  have hc_low_pos : 0 < c_low := by positivity
  set α_low : ℝ := 8 * Real.exp 1
  have hα_low_pos : 0 < α_low := by positivity
  have h_arr_Icc : ∀ u : ℝ, 0 ≤ u →
      ENNReal.ofReal (c_cp * Real.exp (-2 * u)) ≤ arrLaw {η : Fin 1 →
        ℝ | η 0 ∈ Set.Icc u (u + 1)} := by
    intro u hu
    have hinst : ∀ i : Fin 1, IsProbabilityMeasure (compoundPoissonArrivalLaw (r i) (γ i)) :=
      fun i ↦ isProbabilityMeasure_compoundPoissonArrivalLaw (r i) (hγ i)
    have hmp := @MeasureTheory.measurePreserving_eval (Fin 1) (fun _ ↦ ℝ) _ _
      (fun i ↦ compoundPoissonArrivalLaw (r i) (γ i)) hinst 0
    have hpre : {η : Fin 1 → ℝ | η 0 ∈ Set.Icc u (u + 1)} =
        (Function.eval 0) ⁻¹' (Set.Icc u (u + 1)) := rfl
    have harr_eq : arrLaw = Measure.pi fun i ↦ compoundPoissonArrivalLaw (r i) (γ i) := rfl
    rw [harr_eq, hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
    exact compoundPoissonArrivalLaw_Icc_ge (r := 1) (γ := 2) zero_lt_one zero_lt_two hu
  have h_backlog_low : ∀ x ≥ 0,
      c_low * Real.exp (-α_low * x) ≤ π.real {X | x ≤ stateBacklog P.ς X 0} := by
    intro x hx
    set E : Set (NOSAugmentedState 1 1) := {X | x ≤ stateBacklog P.ς X 0}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const (measurable_stateBacklog P.ς 0)
    have hinv_eval : π E = ∫⁻ X, κ X E ∂π := by
      have hcomp : κ ∘ₘ π = π := hπ_inv
      have hbind := Measure.bind_apply (m := π) (f := ⇑κ) hE_meas κ.aemeasurable
      calc π E = (κ ∘ₘ π) E := congrArg (fun m : Measure (NOSAugmentedState 1 1) ↦ m E) hcomp.symm
        _ = ∫⁻ X, κ X E ∂π := hbind
    set u : ℝ := 4 * (Real.exp 1 * max 1 x + 2 * B₀)
    have hu_nn : 0 ≤ u := by positivity
    have hstep_low : ∀ X ∈ S₀, ENNReal.ofReal (c_cp * Real.exp (-2 * u)) ≤ κ X E := by
      intro X hX
      obtain ⟨hXv, hXu, hXξ⟩ := hS₀_bound X hX
      have hsub : {η : Fin 1 → ℝ | η 0 ∈ Set.Icc u (u + 1)} ⊆
          (fun η ↦ nosSlotStep P (1 / 4) μ rBar 1 1 η X) ⁻¹' E := by
        intro η hη
        exact (counterex_step_backlog_ge_of_arrival_mem hB₀_nn hx hXv hXu hXξ hη).1
      have hκ_eq : κ X E = arrLaw ((fun η ↦ nosSlotStep P (1 / 4) μ rBar 1 1 η X) ⁻¹' E) := by
        rw [nosSlotKernel_apply P (1 / 4) μ rBar 1 1 arrLaw X,
          Measure.map_apply (measurable_nosSlotStep_apply P (1 / 4) μ rBar 1 1 X) hE_meas]
      rw [hκ_eq]
      exact (h_arr_Icc u hu_nn).trans (measure_mono hsub)
    have hset_int : ENNReal.ofReal (c_cp * Real.exp (-2 * u)) * π S₀ ≤ ∫⁻ X, κ X E ∂π := by
      have h1 : ENNReal.ofReal (c_cp * Real.exp (-2 * u)) * π S₀ ≤ ∫⁻ X in S₀, κ X E ∂π := by
        rw [← setLIntegral_const S₀ (ENNReal.ofReal (c_cp * Real.exp (-2 * u)))]
        exact setLIntegral_mono_ae' hS₀_meas (ae_of_all _ hstep_low)
      exact h1.trans (setLIntegral_le_lintegral _ _)
    have hprod_ge : ENNReal.ofReal (c_low * Real.exp (-α_low * x)) ≤
        ENNReal.ofReal (c_cp * Real.exp (-2 * u)) * ENNReal.ofReal (1 / 2) := by
      have hnn1 : 0 ≤ c_cp * Real.exp (-2 * u) := mul_nonneg hc_cp_pos.le (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul hnn1]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmax_le : max 1 x ≤ 1 + x := max_le (by linarith) (by linarith)
      have hexp_le : Real.exp (-8 * (Real.exp 1 + 2 * B₀)) * Real.exp (-α_low * x) ≤
          Real.exp (-2 * u) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have heq1 : -8 * (Real.exp 1 + 2 * B₀) + -α_low * x =
            -2 * (4 * (Real.exp 1 * (1 + x) + 2 * B₀)) := by
          dsimp [α_low]; ring
        rw [heq1]
        have heq2 : -2 * u = -2 * (4 * (Real.exp 1 * max 1 x + 2 * B₀)) := rfl
        rw [heq2]
        nlinarith [Real.exp_pos 1]
      have hid_low : c_low * Real.exp (-α_low * x) =
          c_cp * (Real.exp (-8 * (Real.exp 1 + 2 * B₀)) * Real.exp (-α_low * x)) * (1 / 2) := by
        dsimp [c_low]; ring
      rw [hid_low]
      nlinarith
    have hπE_ge : ENNReal.ofReal (c_low * Real.exp (-α_low * x)) ≤ π E := by
      calc ENNReal.ofReal (c_low * Real.exp (-α_low * x))
          ≤ ENNReal.ofReal (c_cp * Real.exp (-2 * u)) * ENNReal.ofReal (1 / 2) := hprod_ge
        _ ≤ ENNReal.ofReal (c_cp * Real.exp (-2 * u)) * π S₀ :=
          mul_le_mul_of_nonneg_left hS₀_prob bot_le
        _ ≤ ∫⁻ X, κ X E ∂π := hset_int
        _ = π E := hinv_eval.symm
    rw [Measure.real_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top π _)).mp hπE_ge
  exact ⟨π, hπ_prob, hπ_inv, hπ_uniq, hAff, hmom_exp, hmean, c_low, hc_low_pos, α_low,
    hα_low_pos, h_backlog_low⟩

/-- **Case-2 Refutation Witness (Theorem 1 under Compound-Poisson Arrivals)**:
for `counterexNOSParams` (`M = 1`, `h = 1 / 4`) and compound-Poisson exponential arrivals
`arrLaw = compoundPoissonArrivals (fun _ ↦ 1) (fun _ ↦ 2)` (which satisfies every clause of
Assumption 1, `NOSArrivalAndDriftAssumptions`, $0 < \delta$, $\beta < \chi$,
`IsAdmissibleDUSlotStep`, `IsSmallSlotStepForDrift`, `HasAffineBoxMinorization`, mean load
$1 / 2 < 1$, and finite exponential moments $\forall t < 2, \mathbb{E}[\exp(t \eta_0)] < \infty$):
1. `nosSlotKernel` admits a unique invariant probability measure $\pi$ and converges geometrically
   in `tvDist` and against `(1 + nosLyapunovWeight)`-bounded observables;
2. for every $\theta > 0$ and $K > 0$, $\pi$ **violates** both the sub-Gaussian backlog tail bound
   $\pi\{q_0 \ge x\} \le K \exp(-\theta x^2 / \varsigma^2)$ and the sub-Gaussian clearing-delay
   tail bound
   $\pi\{D_0 \ge \tau\} \le K \exp(-\theta (\mu_0^{\min} \bar{x}_0)^2 \tau^2 / \varsigma^2)$. -/
theorem not_subgaussian_tail_compoundPoisson_witness :
    let P := counterexNOSParams
    let r : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ 2
    let arrLaw := compoundPoissonArrivals r γ
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let rBar : Fin 1 → ℝ := fun _ ↦ 0
    let κ := nosSlotKernel (M := 1) P (1 / 4) μ rBar 1 1 arrLaw
    NOSArrivalAndDriftAssumptions P ∧
    P.β < P.χ ∧
    0 < P.margin ∧
    IsAdmissibleDUSlotStep P.α P.κ P.β P.χ P.dBar P.a P.b
      (perronFeedbackGain P.g P.H P.W) 1 (1 / 4) ∧
    IsSmallSlotStepForDrift P (1 / 4) ∧
    HasAffineBoxMinorization arrLaw ∧
    (∀ t < (2 : ℝ), Integrable (fun η : Fin 1 → ℝ ↦ Real.exp (t * η 0)) arrLaw) ∧
    (∀ i : Fin 1, ∫ η : Fin 1 → ℝ, η i ∂arrLaw = P.lam i) ∧
    (∃ π : Measure (NOSAugmentedState 1 1),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState 1 1), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      (¬ ∃ θ > 0, ∃ K > 0, ∀ x ≥ 0,
        π.real {X | x ≤ stateBacklog P.ς X 0} ≤ K * Real.exp (-θ * x ^ 2 / P.ς ^ 2)) ∧
      (¬ ∃ θ > 0, ∃ K > 0, ∀ τ ≥ 0,
        π.real {X | τ ≤ stateDelay P.ς P.μMin P.xBar X 0} ≤
          K * Real.exp (-θ * (P.μMin 0 * P.xBar 0) ^ 2 * τ ^ 2 / P.ς ^ 2))) := by
  intro P r γ arrLaw μ rBar κ
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hAff, hmom_exp, hmean, c_low, hc_low_pos, α_low,
    hα_low_pos, h_backlog_low⟩ := counterex_stationary_backlog_exp_lower_bound
  have h_delay_eq : ∀ τ : ℝ,
      {X : NOSAugmentedState 1 1 | τ ≤ stateDelay P.ς P.μMin P.xBar X 0} =
        {X : NOSAugmentedState 1 1 | τ ≤ stateBacklog P.ς X 0} := by
    intro τ
    ext X
    simp only [Set.mem_ofPred_eq, stateDelay_apply, stateBacklog_apply]
    have hς : P.ς = 1 := rfl
    have hμ : P.μMin 0 = 1 := rfl
    have hxBar : P.xBar 0 = 1 := rfl
    rw [hς, hμ, hxBar, one_mul, one_mul, div_one]
  refine ⟨counterexNOSAssumptions, counterexNOSParams_leak, counterexNOSMargin_pos,
    counterexNOSParams_admissibleDUSlotStep, counterexNOSParams_smallSlotStep, hAff, hmom_exp,
    hmean, π, hπ_prob, hπ_inv, hπ_uniq, ?_, ?_⟩
  · rintro ⟨θ, hθ, K, hK, hbound⟩
    have hθ_eq : ∀ x : ℝ, -θ * x ^ 2 / P.ς ^ 2 = -θ * x ^ 2 := fun x ↦ by
      dsimp [P, counterexNOSParams]; ring
    simp_rw [hθ_eq] at hbound
    exact not_exp_lower_le_subgaussian hc_low_pos hα_low_pos hθ hK
      (fun x hx ↦ (h_backlog_low x hx).trans (hbound x hx))
  · rintro ⟨θ, hθ, K, hK, hbound⟩
    simp_rw [h_delay_eq] at hbound
    have hθ_eq : ∀ τ : ℝ, -θ * (P.μMin 0 * P.xBar 0) ^ 2 * τ ^ 2 / P.ς ^ 2 = -θ * τ ^ 2 :=
      fun τ ↦ by dsimp [P, counterexNOSParams]; ring
    simp_rw [hθ_eq] at hbound
    exact not_exp_lower_le_subgaussian hc_low_pos hα_low_pos hθ hK
      (fun τ hτ ↦ (h_backlog_low τ hτ).trans (hbound τ hτ))

/-- **Formal Case-2 Refutation of Universal Sub-Gaussian Tails under Assumption 1**:
even when restricted to non-degenerate parameters ($M > 0, \Delta > 0, d > 0, g > 0, \alpha > 0$)
satisfying `NOSArrivalAndDriftAssumptions`, stabilizing leak $\beta < \chi$, strictly positive
spectral margin $\delta > 0$, admissible DU slot step `IsAdmissibleDUSlotStep`, small drift step
`IsSmallSlotStepForDrift`, `HasAffineBoxMinorization`, positive trigger parameters
($\mu_i > 0, \bar{r}_i \ge 0, \varepsilon > 0, v_{\mathrm{th}} > 0$), and single-slot arrivals with
finite exponential moments $\exists t > 0, \mathbb{E}[\exp(t \eta_i)] < \infty$ and aligned mean
$\mathbb{E}[\eta_i] = \lambda_i$, there exists a geometrically ergodic invariant probability measure
$\pi$ of `nosSlotKernel` violating the sub-Gaussian tail inequalities of Theorem 1
(`\label{thm:geo}`, `\label{eq:sch_qtail}`–`\label{eq:sch_tails}`). -/
theorem not_forall_thm1_subgaussian_tail_under_assumption1 :
    ¬ (∀ (N M : ℕ) [NeZero N] (P : NOSParameters N) (h : ℝ) (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
        (arrLaw : Measure (Fin N → ℝ)) [IsProbabilityMeasure arrLaw],
        NOSArrivalAndDriftAssumptions P →
        P.β < P.χ →
        0 < P.margin →
        IsAdmissibleDUSlotStep P.α P.κ P.β P.χ P.dBar P.a P.b
          (perronFeedbackGain P.g P.H P.W) ε h →
        IsSmallSlotStepForDrift P h →
        HasAffineBoxMinorization arrLaw →
        0 < M →
        0 < P.Δ →
        0 < P.d →
        0 < P.g →
        0 < P.α →
        (∀ i, 0 < μ i) →
        (∀ i, 0 ≤ rBar i) →
        0 < ε →
        0 < vTh →
        (∃ t > 0, ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ Real.exp (t * η i)) arrLaw) →
        (∀ i : Fin N, ∫ η : Fin N → ℝ, η i ∂arrLaw = P.lam i) →
        ∀ (π : Measure (NOSAugmentedState N M)) [IsProbabilityMeasure π],
          (nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw).Invariant π →
          ∃ θ > 0, ∃ K > 0, ∀ i : Fin N,
            (∀ x ≥ 0, π.real {X | x ≤ stateBacklog P.ς X i} ≤
              K * Real.exp (-θ * x ^ 2 / P.ς ^ 2)) ∧
            (∀ τ ≥ 0, π.real {X | τ ≤ stateDelay P.ς P.μMin P.xBar X i} ≤
              K * Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2))) := by
  intro hall
  obtain ⟨hAs, hLeak, hMargin, hDU, hh, hAff, hmom, hmean, π, hπ_prob, hπ_inv, _, hnot_q, _⟩ :=
    not_subgaussian_tail_compoundPoisson_witness
  have : IsProbabilityMeasure
      (compoundPoissonArrivals (fun _ : Fin 1 ↦ (1 : ℝ≥0)) (fun _ : Fin 1 ↦ (2 : ℝ))) :=
    isProbabilityMeasure_compoundPoissonArrivals _ (fun _ ↦ zero_lt_two)
  have hexp1 : ∃ t > 0, ∀ i : Fin 1,
      Integrable (fun η : Fin 1 → ℝ ↦ Real.exp (t * η i))
        (compoundPoissonArrivals (fun _ : Fin 1 ↦ (1 : ℝ≥0)) (fun _ : Fin 1 ↦ (2 : ℝ))) :=
    ⟨1, zero_lt_one, fun i ↦ by rw [Fin.eq_zero i]; exact hmom 1 (by norm_num)⟩
  have hΔ : 0 < counterexNOSParams.Δ := by dsimp [counterexNOSParams]; norm_num
  have hd : 0 < counterexNOSParams.d := by dsimp [counterexNOSParams]; norm_num
  have hg : 0 < counterexNOSParams.g := by dsimp [counterexNOSParams]; norm_num
  have hα : 0 < counterexNOSParams.α := by dsimp [counterexNOSParams]; norm_num
  obtain ⟨θ, hθ, K, hK, htails⟩ :=
    hall 1 1 counterexNOSParams (1 / 4) (fun _ ↦ 1) (fun _ ↦ 0) 1 1
      (compoundPoissonArrivals (fun _ ↦ 1) (fun _ ↦ 2))
      hAs hLeak hMargin hDU hh hAff zero_lt_one hΔ hd hg hα
      (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) zero_lt_one zero_lt_one hexp1 hmean π hπ_inv
  exact hnot_q ⟨θ, hθ, K, hK, (htails 0).1⟩

/-- **Formal Case-2 Refutation of Universal Strict Clearing-Delay Sub-Gaussian Tails under
Assumption 1**: directly refutes the strict inequality
$\Pr\{D_i > \tau\} \le K \exp(-\theta (\mu_i^{\min} \bar{x}_i)^2 \tau^2 / \varsigma^2)$
matching Equation `\label{eq:sch_tails}` of Theorem 1 under Assumption 1 alone
(even with non-degenerate $M, \Delta, d, g, \alpha, v_{\mathrm{th}} > 0$, `IsAdmissibleDUSlotStep`,
`IsSmallSlotStepForDrift`, and `HasAffineBoxMinorization`). -/
theorem not_forall_thm1_strict_delay_subgaussian_tail_under_assumption1 :
    ¬ (∀ (N M : ℕ) [NeZero N] (P : NOSParameters N) (h : ℝ) (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
        (arrLaw : Measure (Fin N → ℝ)) [IsProbabilityMeasure arrLaw],
        NOSArrivalAndDriftAssumptions P →
        P.β < P.χ →
        0 < P.margin →
        IsAdmissibleDUSlotStep P.α P.κ P.β P.χ P.dBar P.a P.b
          (perronFeedbackGain P.g P.H P.W) ε h →
        IsSmallSlotStepForDrift P h →
        HasAffineBoxMinorization arrLaw →
        0 < M →
        0 < P.Δ →
        0 < P.d →
        0 < P.g →
        0 < P.α →
        (∀ i, 0 < μ i) →
        (∀ i, 0 ≤ rBar i) →
        0 < ε →
        0 < vTh →
        (∃ t > 0, ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ Real.exp (t * η i)) arrLaw) →
        (∀ i : Fin N, ∫ η : Fin N → ℝ, η i ∂arrLaw = P.lam i) →
        ∀ (π : Measure (NOSAugmentedState N M)) [IsProbabilityMeasure π],
          (nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw).Invariant π →
          ∃ θ > 0, ∃ K > 0, ∀ i : Fin N,
            ∀ τ ≥ 0, π.real {X | τ < stateDelay P.ς P.μMin P.xBar X i} ≤
              K * Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2)) := by
  intro hall
  obtain ⟨π, hπ_prob, hπ_inv, _, hAff, hmom, hmean, c_low, hc_low_pos, α_low, hα_low_pos,
    h_backlog_low⟩ := counterex_stationary_backlog_exp_lower_bound
  have : IsProbabilityMeasure
      (compoundPoissonArrivals (fun _ : Fin 1 ↦ (1 : ℝ≥0)) (fun _ : Fin 1 ↦ (2 : ℝ))) :=
    isProbabilityMeasure_compoundPoissonArrivals _ (fun _ ↦ zero_lt_two)
  have hexp1 : ∃ t > 0, ∀ i : Fin 1,
      Integrable (fun η : Fin 1 → ℝ ↦ Real.exp (t * η i))
        (compoundPoissonArrivals (fun _ : Fin 1 ↦ (1 : ℝ≥0)) (fun _ : Fin 1 ↦ (2 : ℝ))) :=
    ⟨1, zero_lt_one, fun i ↦ by rw [Fin.eq_zero i]; exact hmom 1 (by norm_num)⟩
  have hΔ : 0 < counterexNOSParams.Δ := by dsimp [counterexNOSParams]; norm_num
  have hd : 0 < counterexNOSParams.d := by dsimp [counterexNOSParams]; norm_num
  have hg : 0 < counterexNOSParams.g := by dsimp [counterexNOSParams]; norm_num
  have hα : 0 < counterexNOSParams.α := by dsimp [counterexNOSParams]; norm_num
  obtain ⟨θ, hθ, K, hK, hdelay⟩ :=
    hall 1 1 counterexNOSParams (1 / 4) (fun _ ↦ 1) (fun _ ↦ 0) 1 1
      (compoundPoissonArrivals (fun _ ↦ 1) (fun _ ↦ 2))
      counterexNOSAssumptions counterexNOSParams_leak counterexNOSMargin_pos
      counterexNOSParams_admissibleDUSlotStep counterexNOSParams_smallSlotStep hAff zero_lt_one
      hΔ hd hg hα (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) zero_lt_one zero_lt_one hexp1 hmean π
      hπ_inv
  have hc_shift_pos : 0 < c_low * Real.exp (-α_low) := mul_pos hc_low_pos (Real.exp_pos _)
  refine not_exp_lower_le_subgaussian hc_shift_pos hα_low_pos hθ hK fun τ hτ ↦ ?_
  have hτ1 : 0 ≤ τ + 1 := by linarith
  have hsub : {X : NOSAugmentedState 1 1 | τ + 1 ≤ stateBacklog 1 X 0} ⊆
      {X : NOSAugmentedState 1 1 | τ < stateDelay 1 (fun _ ↦ 1) (fun _ ↦ 1) X 0} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, stateBacklog_apply, stateDelay_apply, one_mul, div_one] at hX ⊢
    linarith
  have hmono : π.real {X : NOSAugmentedState 1 1 | τ + 1 ≤ stateBacklog 1 X 0} ≤
      π.real {X : NOSAugmentedState 1 1 | τ < stateDelay 1 (fun _ ↦ 1) (fun _ ↦ 1) X 0} :=
    measureReal_mono hsub (measure_ne_top π _)
  have hlow_shift : (c_low * Real.exp (-α_low)) * Real.exp (-α_low * τ) ≤
      π.real {X : NOSAugmentedState 1 1 | τ + 1 ≤ stateBacklog 1 X 0} := by
    have hid : (c_low * Real.exp (-α_low)) * Real.exp (-α_low * τ) =
        c_low * Real.exp (-α_low * (τ + 1)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hid]
    exact h_backlog_low (τ + 1) hτ1
  have hup := hdelay 0 τ hτ
  have hup_eq : K * Real.exp (-θ * (counterexNOSParams.μMin 0 * counterexNOSParams.xBar 0) ^ 2 *
      τ ^ 2 / counterexNOSParams.ς ^ 2) = K * Real.exp (-θ * τ ^ 2) := by
    have hς : counterexNOSParams.ς = 1 := rfl
    have hμ : counterexNOSParams.μMin 0 = 1 := rfl
    have hxBar : counterexNOSParams.xBar 0 = 1 := rfl
    rw [hς, hμ, hxBar]
    congr 2
    ring
  rw [hup_eq] at hup
  exact hlow_shift.trans (hmono.trans hup)

end Papers.arxiv_2510_11291
