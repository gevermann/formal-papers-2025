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

public import Papers.arxiv_2510_11291.ExperimentalSetup
public import Papers.arxiv_2510_11291.MarkovProcess
public import Papers.arxiv_2510_11291.StabilityAndMargin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete 8-Cell `ring8` Intended-Domain Witness

Concrete intended-domain non-vacuity witness on the 8-cell `ring8` interference topology at
maximum control delay $\Delta = 20\,\text{ms}$ for Section V (`\label{sec:exp}`,
`References.tex:555–577`) of Muhammad Bilal and Xiaolong Xu, *"Network-Optimised Spiking Neural
Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and Delay-Tail Control"*
(`arXiv:2510.11291v2`), under standard Lean axioms.

Instantiates `NOSParameters 8`, proves all standing arrival and drift assumptions, strict positivity
of the Perron-mode spectral margin, explicit-Euler DU slotting admissibility, and end-to-end
geometric ergodicity, stationary moments, Cramér exponential tails (compound-Poisson arrivals), and
sub-Gaussian tails (non-degenerate Gaussian arrivals) of `nosSlotKernel`.

## Main declarations

* `Papers.arxiv_2510_11291.ring8NOSParams`,
  `Papers.arxiv_2510_11291.ring8NOSParams_dBar`,
  `Papers.arxiv_2510_11291.ring8NOSParams_kStar0`,
  `Papers.arxiv_2510_11291.ring8NOSParams_kStar`,
  `Papers.arxiv_2510_11291.ring8NOSAssumptions`,
  `Papers.arxiv_2510_11291.ring8NOSParams_margin`,
  `Papers.arxiv_2510_11291.ring8NOSMargin_pos`,
  `Papers.arxiv_2510_11291.ring8NOSParams_leak`,
  `Papers.arxiv_2510_11291.ring8NOSParams_operatingPoint`,
  `Papers.arxiv_2510_11291.ring8NOSParams_operatingPoint_at`,
  `Papers.arxiv_2510_11291.ring8NOSParams_omegaZero`,
  `Papers.arxiv_2510_11291.ring8NOSParams_slotStep`,
  `Papers.arxiv_2510_11291.exists_ring8NOSParams_admissibleDUSlotStep`,
  `Papers.arxiv_2510_11291.ring8NOSParams_smallSlotStep`,
  `Papers.arxiv_2510_11291.ring8NOS_compoundPoisson_ergodic_and_tails`,
  `Papers.arxiv_2510_11291.ring8NOS_gaussian_ergodic_and_tails`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory.Kernel

namespace Papers.arxiv_2510_11291

/-! ## Section 1: Concrete Intended-Domain Non-Vacuity Witness (`ring8` at $\Delta = 20\,\text{ms}$)
-/

/-- Concrete intended-domain NOS parameter bundle for the 8-cell `ring8` interference topology at
maximum control delay $\Delta = 20\,\text{ms}$ with experimental local parameters
($a = 1$, $b = 9 / 10$, $\bar{d} = 3 / 10$, $\tau_{\mathrm{ctrl}} = 10$, $w = 3 / 5$,
$\mu_{\min} = 12 / 100$, $\bar{x} = 1 / 2$, $\lambda = 1 / 20$), contractive service leak
$\beta = 1 / 10 < 1 / 5 = \chi$, and operating-point alignment
$\chi v_{\mathrm{ref}} = \mu_{\min} \bar{x} / \varsigma$. -/
@[expose] noncomputable def ring8NOSParams : NOSParameters 8 where
  ς := 1; α := 4 / 5; κ := 1; β := 1 / 10; χ := 1 / 5; vRef := 3 / 10; vStar := 1
  a := 1; b := 9 / 10; c := 1 / 5; d := 1 / 10; ν := 1 / 2; τRst := 2; Δ := 20; τCtrl := 10
  g := (1 / 3) * Real.exp (-2); H := 1; σEta := 1 / 5; W := ring8Matrix (3 / 5)
  lam := fun _ ↦ 1 / 20; μMin := fun _ ↦ 12 / 100; xBar := fun _ ↦ 1 / 2

/-- Effective local damping of `ring8NOSParams` equals $\bar{d} = 3 / 10 = 0.30$. -/
theorem ring8NOSParams_dBar : ring8NOSParams.dBar = 3 / 10 := by
  rw [NOSParameters.dBar_def, effectiveDamping_def, fSatDeriv_def]
  dsimp [ring8NOSParams]; norm_num

/-- Zero-delay critical gain of `ring8NOSParams` equals $k_\star(0) = 3 / 5 = 0.60$. -/
theorem ring8NOSParams_kStar0 : ring8NOSParams.kStar0 = 3 / 5 := by
  rw [NOSParameters.kStar0_def, ring8NOSParams_dBar]; exact kStarZero_expSetup

/-- Delay-attenuated critical gain of `ring8NOSParams` at $\Delta = 20\,\text{ms}$ and
$\tau_{\mathrm{ctrl}} = 10\,\text{ms}$ equals $\frac{3}{5} e^{-2}$. -/
theorem ring8NOSParams_kStar : ring8NOSParams.kStar = (3 / 5) * Real.exp (-2) := by
  rw [NOSParameters.kStar_def, ring8NOSParams_kStar0, kStarEnvelope_def]
  dsimp [ring8NOSParams]; norm_num

/-- `ring8NOSParams` satisfies all clauses of `NOSArrivalAndDriftAssumptions`. -/
theorem ring8NOSAssumptions : NOSArrivalAndDriftAssumptions ring8NOSParams := by
  dsimp [ring8NOSParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
      mul_nonneg (by norm_num) (Real.exp_pos _).le,
    by norm_num, ring8Matrix_nonneg (by norm_num), fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- Exact Perron-mode spectral margin of `ring8NOSParams`:
$\delta = \frac{1}{5} e^{-2} > 0$. -/
theorem ring8NOSParams_margin : ring8NOSParams.margin = (1 / 5) * Real.exp (-2) := by
  rw [NOSParameters.margin_def, ring8NOSParams_kStar, spectralMargin_def, perronFeedbackGain_def]
  change (3 / 5) * Real.exp (-2) -
    ((1 / 3) * Real.exp (-2)) * 1 * (ring8Matrix (3 / 5)).realSpectralRadius =
    (1 / 5) * Real.exp (-2)
  rw [realSpectralRadius_ring8Matrix_expSetup]; ring

/-- The Perron-mode spectral margin of `ring8NOSParams` is strictly positive. -/
theorem ring8NOSMargin_pos : 0 < ring8NOSParams.margin := by
  rw [ring8NOSParams_margin]; exact mul_pos (by norm_num) (Real.exp_pos (-2))

/-- The centered service leak gain of `ring8NOSParams` strictly dominates the linear growth rate:
$\beta = 1 / 10 < 1 / 5 = \chi$. -/
theorem ring8NOSParams_leak : ring8NOSParams.β < ring8NOSParams.χ := by
  dsimp [ring8NOSParams]; norm_num

/-- Operating-point mean alignment of `ring8NOSParams`:
$\chi v_{\mathrm{ref}} = \mu_{\min, 0} \bar{x}_0 / \varsigma$. -/
theorem ring8NOSParams_operatingPoint :
    ring8NOSParams.χ * ring8NOSParams.vRef =
      ring8NOSParams.μMin 0 * ring8NOSParams.xBar 0 / ring8NOSParams.ς := by
  dsimp [ring8NOSParams]; norm_num

/-- Operating-point mean alignment of `ring8NOSParams` across every bearer
$i \in \mathrm{Fin}\,8$. -/
theorem ring8NOSParams_operatingPoint_at (i : Fin 8) :
    ring8NOSParams.χ * ring8NOSParams.vRef =
      ring8NOSParams.μMin i * ring8NOSParams.xBar i / ring8NOSParams.ς := by
  dsimp [ring8NOSParams]; norm_num

/-- The zero-delay crossing frequency $\omega_0(a, b)$ vanishes for `ring8NOSParams` since
$b = 9 / 10 < 1 = a$. -/
theorem ring8NOSParams_omegaZero : omegaZero ring8NOSParams.a ring8NOSParams.b = 0 := by
  dsimp [ring8NOSParams]; exact omegaZero_eq_zero_of_lt (by norm_num)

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

/-- Concrete explicit-Euler DU slot length $h = 1 / 10$ (with safeguard $\varepsilon = 1 / 10$)
satisfying `IsAdmissibleDUSlotStep` for `ring8NOSParams`. -/
theorem ring8NOSParams_slotStep :
    IsAdmissibleDUSlotStep ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
      ring8NOSParams.χ ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
      (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W)
      (1 / 10) (1 / 10) := by
  set k : ℝ := perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W
  have hk_eq : k = (2 / 5) * Real.exp (-2) := by
    dsimp [k, ring8NOSParams]; rw [perronFeedbackGain_def,
      realSpectralRadius_ring8Matrix_expSetup]; ring
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  have hk_lt : k < 2 / 5 := by
    rw [hk_eq]; linarith [Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]
  have hL_pos : 0 < driftLipConst ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
      ring8NOSParams.χ ring8NOSParams.a ring8NOSParams.b := ring8NOSAssumptions.lipConst_pos
  have hL_lt : driftLipConst ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
      ring8NOSParams.χ ring8NOSParams.a ring8NOSParams.b < 2 := by
    rw [driftLipConst_apply, lSat_apply]; dsimp [ring8NOSParams]
    have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Real.sqrt_one, max_lt_iff]
    exact ⟨by have habs : |(1 / 10 : ℝ) - 1 / 5| = 1 / 10 := by norm_num
              linarith, by norm_num⟩
  have hop_nonneg := closedLoopOpNorm_nonneg ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b k
  have hop_le : closedLoopOpNorm ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b k ≤ 2 := by
    rw [closedLoopOpNorm_def]
    refine toEuclideanCLM_norm_le_two_of_abs_le_one fun i j ↦ ?_
    rw [ring8NOSParams_dBar, closedLoopZeroDelayMatrix_def, localJacobian_def, inputProjMatrix_def]
    dsimp [ring8NOSParams]
    fin_cases i <;> fin_cases j <;> simp [abs_le] <;> constructor <;> linarith
  refine ⟨by norm_num, ?_, fun hω ↦ ?_⟩
  · rw [duStepBound_def, lt_min_iff, lt_div_iff₀ hL_pos, lt_div_iff₀ (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [ring8NOSParams_omegaZero] at hω; exact False.elim (lt_irrefl 0 hω)

/-- For every DU safeguard $\varepsilon > 0$, `ring8NOSParams` admits a strictly positive
explicit-Euler DU slot length $h > 0$ satisfying `IsAdmissibleDUSlotStep`. -/
theorem exists_ring8NOSParams_admissibleDUSlotStep {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, IsAdmissibleDUSlotStep ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
      ring8NOSParams.χ ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
      (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W) ε h :=
  exists_isAdmissibleDUSlotStep ring8NOSAssumptions.α_nonneg ring8NOSAssumptions.κ_pos
    ring8NOSParams.β ring8NOSParams.χ ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
    (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W) hε

/-- Concrete slot step $h = 1 / 25$ satisfies both the Foster–Lyapunov drift condition
`IsSmallSlotStepForDrift ring8NOSParams (1 / 25)` and the DU slotting step bound
`IsAdmissibleDUSlotStep` at $\varepsilon = 1 / 10$ (as well as $h = 1 / 10$ at
$\varepsilon = 1 / 25$). -/
theorem ring8NOSParams_smallSlotStep :
    IsSmallSlotStepForDrift ring8NOSParams (1 / 25) ∧
      IsAdmissibleDUSlotStep ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
        ring8NOSParams.χ ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
        (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W)
        (1 / 25) (1 / 10) ∧
      IsAdmissibleDUSlotStep ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
        ring8NOSParams.χ ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
        (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W)
        (1 / 10) (1 / 25) := by
  have hdrift : IsSmallSlotStepForDrift ring8NOSParams (1 / 25) := by
    rw [isSmallSlotStepForDrift_iff]; dsimp [ring8NOSParams]
    have habs : |((1 / 10 : ℝ) - 1 / 5) + 1| = 9 / 10 := by norm_num
    rw [habs]; exact ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨_, hdu_lt, _⟩ := ring8NOSParams_slotStep
  have hdu_le :
      duStepBound ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
        ring8NOSParams.χ ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
        (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W) (1 / 10) ≤
      duStepBound ring8NOSParams.α ring8NOSParams.κ ring8NOSParams.β
        ring8NOSParams.χ ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
        (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W) (1 / 25) := by
    rw [duStepBound_def, duStepBound_def]
    refine min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) ?_ (by norm_num))
    linarith [closedLoopOpNorm_nonneg ring8NOSParams.dBar ring8NOSParams.a ring8NOSParams.b
      (perronFeedbackGain ring8NOSParams.g ring8NOSParams.H ring8NOSParams.W)]
  refine ⟨hdrift, ⟨by norm_num, lt_of_lt_of_le hdu_lt hdu_le, fun hω ↦ ?_⟩,
    ⟨by norm_num, lt_trans (by norm_num) hdu_lt, fun hω ↦ ?_⟩⟩
  · rw [ring8NOSParams_omegaZero] at hω; exact False.elim (lt_irrefl 0 hω)
  · rw [ring8NOSParams_omegaZero] at hω; exact False.elim (lt_irrefl 0 hω)

/-- **End-to-End Intended-Domain Witness (Compound-Poisson Arrivals)**: on the 8-cell `ring8`
topology at $\Delta = 20\,\text{ms}$ with slot step $h = 1 / 25$, compound-Poisson arrival rates
$r_i = 1 / 4$, and exponential jump rates $\gamma_i = 5$ (so $\mathbb{E}[a_i] = 1 / 20 < 3 / 50 =
\mu_i^{\min} \bar{x}_i$), the canonical NOS Markov kernel `nosSlotKernel` admits a unique invariant
probability distribution $\pi$, converges geometrically in `tvDist` and against
`(1 + nosLyapunovWeight)`-bounded observables, satisfies the stationary second-moment and
mean-backlog bounds, and exhibits Cramér exponential backlog and clearing-delay tail decay. -/
theorem ring8NOS_compoundPoisson_ergodic_and_tails (M : ℕ) :
    let μ : Fin 8 → ℝ := fun _ ↦ 12 / 100
    let rBar : Fin 8 → ℝ := fun _ ↦ 1 / 10
    let r : Fin 8 → ℝ≥0 := fun _ ↦ ⟨1 / 4, by norm_num⟩
    let γ : Fin 8 → ℝ := fun _ ↦ 5
    let cξ := nosDelayLyapunovCoeff ring8NOSParams M (1 / 25)
    let κ := nosSlotKernel (M := M) ring8NOSParams (1 / 25) μ rBar (1 / 10) 1
      (compoundPoissonArrivals r γ)
    0 < ring8NOSParams.margin ∧
    (∃ π : Measure (NOSAugmentedState 8 M),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState 8 M), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (nosLyapunovWeight ring8NOSParams cξ) π ∧
      (∃ M₂ ≥ 0, (∑ i : Fin 8, ∫ X, (stateV X i) ^ 2 ∂π) ≤ M₂ ∧
        ∀ i : Fin 8, ∫ X, stateBacklog ring8NOSParams.ς X i ∂π ≤
          ring8NOSParams.ς * Real.sqrt M₂) ∧
      (∃ C_erg > 0, ∃ ρ_erg ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (X : NOSAugmentedState 8 M) (n : ℕ),
          tvDist ((κ ^ n) X) π ≤
            C_erg * (1 + nosLyapunovWeight ring8NOSParams cξ X) * ρ_erg ^ n ∧
          ∀ (f : NOSAugmentedState 8 M → ℝ), Measurable f →
            (∀ Y, |f Y| ≤ 1 + nosLyapunovWeight ring8NOSParams cξ Y) →
            |∫ Y, f Y ∂((κ ^ n) X) - ∫ Y, f Y ∂π| ≤
              C_erg * (1 + nosLyapunovWeight ring8NOSParams cξ X) * ρ_erg ^ n) ∧
      (∃ θ > 0, ∃ K > 0, ∀ i : Fin 8,
        (∀ x ≥ 0, π.real {X | x ≤ stateBacklog ring8NOSParams.ς X i} ≤
          K * Real.exp (-θ * x / ring8NOSParams.ς)) ∧
        (∀ τ ≥ 0, π.real {X | τ ≤ stateDelay ring8NOSParams.ς ring8NOSParams.μMin
            ring8NOSParams.xBar X i} ≤
          K * Real.exp (-θ * (ring8NOSParams.μMin i * ring8NOSParams.xBar i) * τ /
            ring8NOSParams.ς)))) := by
  intro μ rBar r γ cξ κ
  have hμ : ∀ i : Fin 8, 0 < μ i := fun _ ↦ by norm_num
  have hrBar : ∀ i : Fin 8, 0 ≤ rBar i := fun _ ↦ by norm_num
  have hr : ∀ i : Fin 8, 0 < (r i : ℝ) := fun _ ↦ by change (0 : ℝ) < 1 / 4; norm_num
  have hγ : ∀ i : Fin 8, 0 < γ i := fun _ ↦ by norm_num
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, -, hmom, C_erg, hC_erg, ρ_erg, hρ_erg, hgeom⟩ :=
    nosSlotKernel_geometric_ergodic_and_moment_bounds (M := M) μ rBar (1 / 10) 1 r γ
      ring8NOSAssumptions ring8NOSParams_leak ring8NOSParams_smallSlotStep.1 hr hγ hμ hrBar
      (by norm_num)
  have hexp := nosSlotKernel_exp_tail_of_compoundPoisson (M := M) μ rBar (1 / 10) 1 r γ
    ring8NOSAssumptions ring8NOSParams_leak ring8NOSParams_smallSlotStep.1 hγ hπ_inv
  exact ⟨ring8NOSMargin_pos, π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hmom,
    ⟨C_erg, hC_erg, ρ_erg, hρ_erg, hgeom⟩, hexp⟩

/-- **End-to-End Intended-Domain Witness (Non-Degenerate Gaussian Arrivals)**: on the 8-cell
`ring8` topology at $\Delta = 20\,\text{ms}$ with slot step $h = 1 / 25$ and independent
non-degenerate Gaussian arrivals ($\mathcal{N}(1/20, 1/25)$), the canonical NOS Markov kernel
`nosSlotKernel` admits a unique invariant probability distribution $\pi$, converges geometrically in
`tvDist` and against `(1 + nosLyapunovWeight)`-bounded observables, satisfies the stationary
second-moment and mean-backlog bounds, and obeys genuine sub-Gaussian backlog and clearing-delay
tail bounds. -/
theorem ring8NOS_gaussian_ergodic_and_tails (M : ℕ) :
    let μ : Fin 8 → ℝ := fun _ ↦ 12 / 100
    let rBar : Fin 8 → ℝ := fun _ ↦ 1 / 10
    let m : Fin 8 → ℝ := fun _ ↦ 1 / 20
    let v : Fin 8 → ℝ≥0 := fun _ ↦ ⟨1 / 25, by norm_num⟩
    let cξ := nosDelayLyapunovCoeff ring8NOSParams M (1 / 25)
    let κ := nosSlotKernel (M := M) ring8NOSParams (1 / 25) μ rBar (1 / 10) 1
      (gaussianArrivals m v)
    0 < ring8NOSParams.margin ∧
    (∃ π : Measure (NOSAugmentedState 8 M),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState 8 M), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (nosLyapunovWeight ring8NOSParams cξ) π ∧
      (∃ M₂ ≥ 0, (∑ i : Fin 8, ∫ X, (stateV X i) ^ 2 ∂π) ≤ M₂ ∧
        ∀ i : Fin 8, ∫ X, stateBacklog ring8NOSParams.ς X i ∂π ≤
          ring8NOSParams.ς * Real.sqrt M₂) ∧
      (∃ C_erg > 0, ∃ ρ_erg ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (X : NOSAugmentedState 8 M) (n : ℕ),
          tvDist ((κ ^ n) X) π ≤
            C_erg * (1 + nosLyapunovWeight ring8NOSParams cξ X) * ρ_erg ^ n ∧
          ∀ (f : NOSAugmentedState 8 M → ℝ), Measurable f →
            (∀ Y, |f Y| ≤ 1 + nosLyapunovWeight ring8NOSParams cξ Y) →
            |∫ Y, f Y ∂((κ ^ n) X) - ∫ Y, f Y ∂π| ≤
              C_erg * (1 + nosLyapunovWeight ring8NOSParams cξ X) * ρ_erg ^ n) ∧
      (∃ θ > 0, ∃ K > 0, ∀ i : Fin 8,
        (∀ x ≥ 0, π.real {X | x ≤ stateBacklog ring8NOSParams.ς X i} ≤
          K * Real.exp (-θ * x ^ 2 / ring8NOSParams.ς ^ 2)) ∧
        (∀ τ ≥ 0, π.real {X | τ ≤ stateDelay ring8NOSParams.ς ring8NOSParams.μMin
            ring8NOSParams.xBar X i} ≤
          K * Real.exp (-θ * (ring8NOSParams.μMin i * ring8NOSParams.xBar i) ^ 2 * τ ^ 2 /
            ring8NOSParams.ς ^ 2)))) := by
  intro μ rBar m v cξ κ
  have hv : ∀ i : Fin 8, v i ≠ 0 := fun i h ↦ by
    have h0 : ((v i : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
    change (1 / 25 : ℝ) = 0 at h0; norm_num at h0
  have hμ : ∀ i : Fin 8, 0 < μ i := fun _ ↦ by norm_num
  have hrBar : ∀ i : Fin 8, 0 ≤ rBar i := fun _ ↦ by norm_num
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, -, hmom, hgeom, hsubg⟩ :=
    nosSlotKernel_gaussian_ergodic_and_subgaussian_tails (M := M) μ rBar (1 / 10) 1 m v
      ring8NOSAssumptions ring8NOSParams_leak ring8NOSParams_smallSlotStep.1 hv hμ hrBar
      (by norm_num)
  exact ⟨ring8NOSMargin_pos, π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hmom, hgeom, hsubg⟩

end Papers.arxiv_2510_11291
