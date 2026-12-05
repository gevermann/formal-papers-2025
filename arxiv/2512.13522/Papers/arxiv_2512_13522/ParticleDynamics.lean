module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.MonteCarlo.GaussianAcceptance
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Probability.Distributions.Cauchy

import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Collective Annealing Particle Dynamics

This module formalizes Section 2.1 of Blondeel, Pareschi, and Samaey
(*Collective Annealing by Switching Temperatures: a Boltzmann-type framework*, `arXiv:2512.13522`):

1. **Exploration candidate, Boltzmann–Gibbs acceptance, and exploration kernel**: the candidate
   step `Papers.«arxiv-2512.13522».explorationCandidate`, the Boltzmann–Gibbs acceptance probability
   `Papers.«arxiv-2512.13522».castAcceptProb` (including its identification with
   `ProbabilityTheory.mhLogAccept` and `ProbabilityTheory.targetRatioAcceptProb` and pointwise
   detailed balance), the auxiliary-uniform selection map
   `Papers.«arxiv-2512.13522».castExplorationStep`,
   and the Markov transition kernel `Papers.«arxiv-2512.13522».castExplorationKernel`, together with
   concrete Gaussian (`ProbabilityTheory.stdGaussian`) and Cauchy
   (`ProbabilityTheory.cauchyMeasure`) noise choices and negation invariance.
2. **Classical Simulated Annealing cooling schedules**: the inverse-logarithmic schedule
   `Papers.«arxiv-2512.13522».invLogSchedule`, the geometric schedule
   `Papers.«arxiv-2512.13522».geometricSchedule`, positivity, strict antitonicity, convergence to
   zero,
   and exponential-over-logarithmic ratio decay.
3. **Binary temperature interaction and viewpoints VP1/VP2**: the interaction indicator
   `Papers.«arxiv-2512.13522».castChi`, the left/right temperature updates
   `Papers.«arxiv-2512.13522».tempUpdateLeft` and `Papers.«arxiv-2512.13522».tempUpdateRight`,
   exact agreement
   of the cooling/warming viewpoint (VP1) and exchange-with-environment viewpoint (VP2), and
   temperature-sum balance and conservation at $\lambda = \mu$.
4. **Nonnegativity of post-interaction temperatures**: the sharp pointwise bound
   `Papers.«arxiv-2512.13522».tempUpdateLeft_nonneg_of_abs_le`, the uniform nonnegativity
   theorem (Lemma 2.1, Eq. (2.8))
   `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_bound`, the counterexample
   `Papers.«arxiv-2512.13522».exists_counterexample_lemma21` showing necessity of the `T` term
   inside
   the minimum and symmetry/absolute-value control of $\sigma$, and a 2-dimensional non-vacuity
   witness `Papers.«arxiv-2512.13522».exists_nonvacuity_witness_dim2`.

## Main declarations

* `Papers.«arxiv-2512.13522».explorationCandidate`, `Papers.«arxiv-2512.13522».castAcceptProb`,
  `Papers.«arxiv-2512.13522».castAcceptProb_eq_min_exp`,
  `Papers.«arxiv-2512.13522».castAcceptProb_eq_mhLogAccept`,
  `Papers.«arxiv-2512.13522».castAcceptProb_eq_min_ratio`,
  `Papers.«arxiv-2512.13522».castAcceptProb_detailed_balance`,
  `Papers.«arxiv-2512.13522».ofReal_castAcceptProb_eq_targetRatioAcceptProb`.
* `Papers.«arxiv-2512.13522».castExplorationStep`, `Papers.«arxiv-2512.13522».castProposalKernel`,
  `Papers.«arxiv-2512.13522».castExplorationKernel`,
  `Papers.«arxiv-2512.13522».isMarkovKernel_castExplorationKernel`,
  `Papers.«arxiv-2512.13522».castExplorationKernel_eq_acceptRejectKernel`.
* `Papers.«arxiv-2512.13522».gaussianNoiseScale`,
  `Papers.«arxiv-2512.13522».stdGaussian_map_neg_eq_self`,
  `Papers.«arxiv-2512.13522».cauchyPDFReal_zero_neg`,
  `Papers.«arxiv-2512.13522».cauchyMeasure_zero_map_neg`,
  `Papers.«arxiv-2512.13522».cauchyNoiseMeasure1D`,
  `Papers.«arxiv-2512.13522».cauchyNoiseMeasure1D_map_neg`.
* `Papers.«arxiv-2512.13522».invLogSchedule`, `Papers.«arxiv-2512.13522».geometricSchedule`,
  `Papers.«arxiv-2512.13522».tendsto_geometricSchedule_div_invLogSchedule`.
* `Papers.«arxiv-2512.13522».castChi`, `Papers.«arxiv-2512.13522».tempUpdateLeft`,
  `Papers.«arxiv-2512.13522».tempUpdateRight`, `Papers.«arxiv-2512.13522».tempUpdateRight_eq_swap`,
  `Papers.«arxiv-2512.13522».tempUpdateLeft_vp1_eq_vp2`,
  `Papers.«arxiv-2512.13522».tempUpdateRight_vp1_eq_vp2`,
  `Papers.«arxiv-2512.13522».tempUpdate_sum_sub_eq_of_chi`,
  `Papers.«arxiv-2512.13522».tempUpdate_sum_eq_of_eq`.
* `Papers.«arxiv-2512.13522».tempUpdateLeft_nonneg_of_abs_le`,
  `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_bound`,
  `Papers.«arxiv-2512.13522».exists_counterexample_lemma21`,
  `Papers.«arxiv-2512.13522».exists_nonvacuity_witness_dim2`.

## Source correspondence

* `main.tex` (`arXiv:2512.13522v2`, Section 2.1):
  * Eq. (2.2): `Papers.«arxiv-2512.13522».explorationCandidate`.
  * Eq. (2.3): `Papers.«arxiv-2512.13522».castAcceptProb`,
    `Papers.«arxiv-2512.13522».castExplorationStep`,
    `Papers.«arxiv-2512.13522».castExplorationKernel`.
  * Remark 2.1: `Papers.«arxiv-2512.13522».gaussianNoiseScale`,
    `Papers.«arxiv-2512.13522».stdGaussian_map_neg_eq_self`,
    `Papers.«arxiv-2512.13522».cauchyPDFReal_zero_neg`,
    `Papers.«arxiv-2512.13522».cauchyMeasure_zero_map_neg`,
    `Papers.«arxiv-2512.13522».cauchyNoiseMeasure1D`.
  * Eq. (2.5)–(2.6): `Papers.«arxiv-2512.13522».invLogSchedule`,
    `Papers.«arxiv-2512.13522».geometricSchedule`,
    `Papers.«arxiv-2512.13522».tendsto_geometricSchedule_div_invLogSchedule`.
  * Eq. (2.7): `Papers.«arxiv-2512.13522».castChi`,
    `Papers.«arxiv-2512.13522».tempUpdateLeft`, `Papers.«arxiv-2512.13522».tempUpdateRight`.
  * Example 2.1, Figure 2.1:
    `Papers.«arxiv-2512.13522».tempUpdateLeft_vp1_eq_vp2`,
    `Papers.«arxiv-2512.13522».tempUpdateRight_vp1_eq_vp2`,
    `Papers.«arxiv-2512.13522».tempUpdate_sum_sub_eq_of_chi`,
    `Papers.«arxiv-2512.13522».tempUpdate_sum_eq_of_eq`.
  * Lemma 2.1, Eq. (2.8): `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_bound`,
    `Papers.«arxiv-2512.13522».exists_counterexample_lemma21`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_13522

/-! ### Exploration candidate, acceptance probability, and exploration Markov kernel -/

section Exploration

/-- Candidate position $\tilde{X} = x + \eta(T)\,\xi$ generated in the CAST exploration phase from
current position $x \in \mathbb{R}^d$, temperature $T$, noise-scaling function $\eta$, and noise
vector $\xi \in \mathbb{R}^d$. -/
def explorationCandidate {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) (η : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + η T • ξ

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».explorationCandidate`. -/
theorem explorationCandidate_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) (η : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    explorationCandidate x T η ξ = x + η T • ξ := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».explorationCandidate`. -/
@[simp, grind =]
theorem explorationCandidate_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) (η : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    explorationCandidate x T η ξ = x + η T • ξ := rfl

/-- Measurability of `Papers.«arxiv-2512.13522».explorationCandidate` in the noise vector $\xi$. -/
@[fun_prop]
theorem measurable_explorationCandidate {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (η : ℝ → ℝ) : Measurable (explorationCandidate x T η) := by
  unfold explorationCandidate
  fun_prop

/-- Joint measurability of `Papers.«arxiv-2512.13522».explorationCandidate` in $(x, \xi)$. -/
@[fun_prop]
theorem measurable_uncurry_explorationCandidate {d : ℕ} (T : ℝ) (η : ℝ → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      explorationCandidate p.1 T η p.2) := by
  simp_rw [explorationCandidate_def]
  fun_prop

/-- Boltzmann–Gibbs acceptance probability for a move from $x$ to candidate $x'$ under objective
$\mathcal{F} : \mathbb{R}^d \to \mathbb{R}$ and temperature $T$: equal to $1$ when
$\mathcal{F}(x') < \mathcal{F}(x)$ and $\exp(-(\mathcal{F}(x') - \mathcal{F}(x)) / T)$ when
$\mathcal{F}(x) \le \mathcal{F}(x')$. -/
def castAcceptProb {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if F x' < F x then 1 else Real.exp (-((F x' - F x) / T))

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».castAcceptProb`. -/
theorem castAcceptProb_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    castAcceptProb F T x x' =
      if F x' < F x then 1 else Real.exp (-((F x' - F x) / T)) := rfl

/-- When the candidate strictly improves the objective ($\mathcal{F}(x') < \mathcal{F}(x)$),
`Papers.«arxiv-2512.13522».castAcceptProb` equals $1$. -/
@[simp, grind =]
theorem castAcceptProb_of_lt {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} (h : F x' < F x) :
    castAcceptProb F T x x' = 1 := by
  simp [castAcceptProb, h]

/-- When $\mathcal{F}(x) \le \mathcal{F}(x')$, `Papers.«arxiv-2512.13522».castAcceptProb` equals
$\exp(-(\mathcal{F}(x') - \mathcal{F}(x)) / T)$. -/
@[simp, grind =]
theorem castAcceptProb_of_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} (h : F x ≤ F x') :
    castAcceptProb F T x x' = Real.exp (-((F x' - F x) / T)) := by
  simp [castAcceptProb, not_lt.mpr h]

/-- Every self-transition candidate $x' = x$ is accepted with probability $1$. -/
@[grind =]
theorem castAcceptProb_self {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    castAcceptProb F T x x = 1 := by
  simp [castAcceptProb]

/-- `Papers.«arxiv-2512.13522».castAcceptProb` is strictly positive everywhere. -/
theorem castAcceptProb_pos {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    0 < castAcceptProb F T x x' := by
  by_cases h : F x' < F x
  · rw [castAcceptProb_of_lt h]; exact zero_lt_one
  · rw [castAcceptProb_of_le (not_lt.mp h)]; exact Real.exp_pos _

/-- `Papers.«arxiv-2512.13522».castAcceptProb` is nonnegative everywhere. -/
theorem castAcceptProb_nonneg {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ castAcceptProb F T x x' :=
  (castAcceptProb_pos F T x x').le

/-- At any positive temperature $T > 0$, `Papers.«arxiv-2512.13522».castAcceptProb` equals
$\min\bigl(1, \exp(-(\mathcal{F}(x') - \mathcal{F}(x)) / T)\bigr)$. -/
theorem castAcceptProb_eq_min_exp {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ}
    (hT : 0 < T) (x x' : EuclideanSpace ℝ (Fin d)) :
    castAcceptProb F T x x' = min 1 (Real.exp (-((F x' - F x) / T))) := by
  by_cases h : F x' < F x
  · rw [castAcceptProb_of_lt h, eq_comm, min_eq_left]
    exact Real.one_le_exp (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
      hT.le))
  · have hle : F x ≤ F x' := not_lt.mp h
    rw [castAcceptProb_of_le hle, eq_comm, min_eq_right]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hle) hT.le))

/-- At any positive temperature $T > 0$, `Papers.«arxiv-2512.13522».castAcceptProb` is bounded
above by
$1$. -/
theorem castAcceptProb_le_one {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ} (hT : 0 < T)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    castAcceptProb F T x x' ≤ 1 := by
  rw [castAcceptProb_eq_min_exp F hT x x']
  exact min_le_left _ _

/-- At any positive temperature $T > 0$, `Papers.«arxiv-2512.13522».castAcceptProb` equals
`ProbabilityTheory.mhLogAccept` evaluated at the scaled energy drop
$-(\mathcal{F}(x') - \mathcal{F}(x)) / T$. -/
theorem castAcceptProb_eq_mhLogAccept {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ}
    (hT : 0 < T) (x x' : EuclideanSpace ℝ (Fin d)) :
    castAcceptProb F T x x' = ProbabilityTheory.mhLogAccept (-((F x' - F x) / T)) := by
  rw [castAcceptProb_eq_min_exp F hT x x', ProbabilityTheory.mhLogAccept_apply]

/-- At any positive temperature $T > 0$, `Papers.«arxiv-2512.13522».castAcceptProb` equals the
truncated
Boltzmann–Gibbs density ratio $\min(1, e^{-\mathcal{F}(x') / T} / e^{-\mathcal{F}(x) / T})$. -/
theorem castAcceptProb_eq_min_ratio {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ}
    (hT : 0 < T) (x x' : EuclideanSpace ℝ (Fin d)) :
    castAcceptProb F T x x' =
      min 1 (Real.exp (-(F x' / T)) / Real.exp (-(F x / T))) := by
  rw [castAcceptProb_eq_min_exp F hT x x', ← Real.exp_sub]
  congr 2
  ring

/-- Pointwise detailed-balance flux identity for `Papers.«arxiv-2512.13522».castAcceptProb` at
positive
temperature $T > 0$:
$e^{-\mathcal{F}(x) / T}\,\alpha_T(x, x') = e^{-\mathcal{F}(x') / T}\,\alpha_T(x', x)$. -/
theorem castAcceptProb_detailed_balance {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ}
    (hT : 0 < T) (x x' : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(F x / T)) * castAcceptProb F T x x' =
      Real.exp (-(F x' / T)) * castAcceptProb F T x' x := by
  have hmul : ∀ u v : EuclideanSpace ℝ (Fin d),
      Real.exp (-(F u / T)) * castAcceptProb F T u v =
        min (Real.exp (-(F u / T))) (Real.exp (-(F v / T))) := fun u v ↦ by
    rw [castAcceptProb_eq_min_ratio F hT u v,
      (Monotone.map_min (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)),
      mul_one, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  rw [hmul x x', hmul x' x, min_comm]

/-- Identification of `ENNReal.ofReal (castAcceptProb F T x x')` with
`ProbabilityTheory.targetRatioAcceptProb` for the unnormalized Boltzmann–Gibbs density
$z \mapsto \mathrm{ofReal}(e^{-\mathcal{F}(z) / T})$ at positive temperature $T > 0$. -/
theorem ofReal_castAcceptProb_eq_targetRatioAcceptProb {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {T : ℝ} (hT : 0 < T) (x x' : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (castAcceptProb F T x x') =
      ProbabilityTheory.targetRatioAcceptProb
        (fun z ↦ ENNReal.ofReal (Real.exp (-(F z / T)))) x x' := by
  have hpos_x : 0 < Real.exp (-(F x / T)) := Real.exp_pos _
  have hne : ENNReal.ofReal (Real.exp (-(F x / T))) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hpos_x
  rw [ProbabilityTheory.targetRatioAcceptProb_of_ne_zero
    (π := fun z ↦ ENNReal.ofReal (Real.exp (-(F z / T)))) hne,
    castAcceptProb_eq_min_ratio F hT x x',
    ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hpos_x]

/-- Joint measurability of `Papers.«arxiv-2512.13522».castAcceptProb` when $\mathcal{F}$ is
measurable.
-/
@[fun_prop]
theorem measurable_castAcceptProb {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F)
    (T : ℝ) : Measurable (Function.uncurry (castAcceptProb F T)) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F p.1) :=
    hF.comp measurable_fst
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F p.2) :=
    hF.comp measurable_snd
  refine Measurable.ite (measurableSet_lt h2 h1) measurable_const ?_
  exact (((h2.sub h1).div_const T).neg).exp

/-- Deterministic exploration accept–reject selection map: given current state $x \in \mathbb{R}^d$
and a noise–uniform pair $(\xi, u) \in \mathbb{R}^d \times \mathbb{R}$, returns the candidate
$x' = x + \eta(T)\,\xi$ if $u \le \alpha_T(x, x')$ and retains $x$ otherwise. -/
def castExplorationStep {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (η : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if p.2 ≤ castAcceptProb F T x (x + η T • p.1) then x + η T • p.1 else x

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».castExplorationStep`. -/
theorem castExplorationStep_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (η : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    castExplorationStep F T η x p =
      if p.2 ≤ castAcceptProb F T x (x + η T • p.1) then x + η T • p.1 else x := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».castExplorationStep`. -/
@[simp, grind =]
theorem castExplorationStep_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (η : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    castExplorationStep F T η x p =
      if p.2 ≤ castAcceptProb F T x (x + η T • p.1) then x + η T • p.1 else x := rfl

/-- Equivalence between `Papers.«arxiv-2512.13522».castExplorationStep` and
`ProbabilityTheory.acceptRejectStep` applied to the candidate position and auxiliary uniform draw.
-/
theorem castExplorationStep_eq_acceptRejectStep {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (η : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    castExplorationStep F T η x p =
      ProbabilityTheory.acceptRejectStep (fun z z' ↦ ENNReal.ofReal (castAcceptProb F T z z')) x
        (explorationCandidate x T η p.1, p.2) := by
  rw [castExplorationStep_apply, ProbabilityTheory.acceptRejectStep_apply,
    explorationCandidate_apply]
  have hiff : ENNReal.ofReal p.2 ≤
      ENNReal.ofReal (castAcceptProb F T x (x + η T • p.1)) ↔
        p.2 ≤ castAcceptProb F T x (x + η T • p.1) := by
    by_cases hp : p.2 ≤ 0
    · simp [ENNReal.ofReal_eq_zero.mpr hp,
        hp.trans (castAcceptProb_nonneg F T x (x + η T • p.1))]
    · exact ENNReal.ofReal_le_ofReal_iff (castAcceptProb_nonneg F T x (x + η T • p.1))
  simp [hiff]

/-- Measurability of `Papers.«arxiv-2512.13522».castExplorationStep` at a fixed state $x$. -/
@[fun_prop]
theorem measurable_castExplorationStep {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable F) (T : ℝ) (η : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (castExplorationStep F T η x) := by
  have hcand : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ x + η T • p.1) :=
    measurable_const.add (measurable_fst.const_smul (η T))
  have hacc : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      castAcceptProb F T x (x + η T • p.1)) :=
    (measurable_castAcceptProb hF T).comp (measurable_const.prodMk hcand)
  exact Measurable.ite (measurableSet_le measurable_snd hacc) hcand measurable_const

/-- Joint measurability of `Papers.«arxiv-2512.13522».castExplorationStep` in $(x, (\xi, u))$. -/
@[fun_prop]
theorem measurable_uncurry_castExplorationStep {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable F) (T : ℝ) (η : ℝ → ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      castExplorationStep F T η q.1 q.2) := by
  have hcand : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      q.1 + η T • q.2.1) :=
    measurable_fst.add ((measurable_fst.comp measurable_snd).const_smul (η T))
  have hacc : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      castAcceptProb F T q.1 (q.1 + η T • q.2.1)) :=
    (measurable_castAcceptProb hF T).comp (measurable_fst.prodMk hcand)
  exact Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) hacc)
    hcand measurable_fst

/-- Candidate proposal transition kernel $x \mapsto \mathrm{map}(\nu, \xi \mapsto x + \eta(T)\xi)$
for step noise law $\nu$ and scale function $\eta$. -/
noncomputable def castProposalKernel {d : ℕ} (T : ℝ) (η : ℝ → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.Kernel.map
    (ProbabilityTheory.Kernel.id ×ₖ
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d)) ν)
    (fun q ↦ explorationCandidate q.1 T η q.2)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».castProposalKernel`. -/
theorem castProposalKernel_def {d : ℕ} (T : ℝ) (η : ℝ → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    castProposalKernel T η ν =
      ProbabilityTheory.Kernel.map
        (ProbabilityTheory.Kernel.id ×ₖ
          ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d)) ν)
        (fun q ↦ explorationCandidate q.1 T η q.2) := rfl

/-- Pointwise measure evaluation of `Papers.«arxiv-2512.13522».castProposalKernel`: at state $x$,
the
proposal law is $\nu.\mathrm{map}(\xi \mapsto x + \eta(T)\,\xi)$. -/
@[simp, grind =]
theorem castProposalKernel_apply {d : ℕ} (T : ℝ) (η : ℝ → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) :
    castProposalKernel T η ν x = ν.map (explorationCandidate x T η) := by
  have hm := measurable_uncurry_explorationCandidate (d := d) T η
  rw [castProposalKernel_def, ProbabilityTheory.Kernel.map_apply _ hm,
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
    ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

/-- `Papers.«arxiv-2512.13522».castProposalKernel` is a Markov kernel whenever the noise law $\nu$
is a
probability measure. -/
instance isMarkovKernel_castProposalKernel {d : ℕ} (T : ℝ) (η : ℝ → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ProbabilityTheory.IsMarkovKernel (castProposalKernel T η ν) :=
  ProbabilityTheory.Kernel.IsMarkovKernel.map _
    (measurable_uncurry_explorationCandidate (d := d) T η)

/-- Genuine Markov transition kernel for the CAST exploration phase with objective $\mathcal{F}$,
temperature $T$, noise scale $\eta$, and noise probability measure $\nu$, constructed by mapping
$\mathrm{id} \times_k \mathrm{const}(\nu \otimes \mathrm{Unif}(0, 1))$ through
`Papers.«arxiv-2512.13522».castExplorationStep`. -/
noncomputable def castExplorationKernel {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (_hF : Measurable F) (T : ℝ) (η : ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.Kernel.map
    (ProbabilityTheory.Kernel.id ×ₖ
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (ν.prod (TauCeti.Probability.uniformMeasure 0 1)))
    (fun q ↦ castExplorationStep F T η q.1 q.2)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».castExplorationKernel`. -/
theorem castExplorationKernel_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : Measurable F) (T : ℝ) (η : ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    castExplorationKernel F hF T η ν =
      ProbabilityTheory.Kernel.map
        (ProbabilityTheory.Kernel.id ×ₖ
          ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
            (ν.prod (TauCeti.Probability.uniformMeasure 0 1)))
        (fun q ↦ castExplorationStep F T η q.1 q.2) := rfl

/-- Pointwise measure evaluation of `Papers.«arxiv-2512.13522».castExplorationKernel`: at state
$x$, the
transition measure is $(\nu \otimes \mathrm{Unif}(0, 1)).\mathrm{map}(\mathrm{castExplorationStep}
\, F\, T\, \eta\, x)$. -/
@[simp, grind =]
theorem castExplorationKernel_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : Measurable F) (T : ℝ) (η : ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] (x : EuclideanSpace ℝ (Fin d)) :
    castExplorationKernel F hF T η ν x =
      (ν.prod (TauCeti.Probability.uniformMeasure 0 1)).map (castExplorationStep F T η x) := by
  have hm := measurable_uncurry_castExplorationStep hF T η
  rw [castExplorationKernel_def, ProbabilityTheory.Kernel.map_apply _ hm,
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
    ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

/-- `Papers.«arxiv-2512.13522».castExplorationKernel` is a Markov kernel. -/
instance isMarkovKernel_castExplorationKernel {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : Measurable F) (T : ℝ) (η : ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] :
    ProbabilityTheory.IsMarkovKernel (castExplorationKernel F hF T η ν) :=
  ProbabilityTheory.Kernel.IsMarkovKernel.map _ (measurable_uncurry_castExplorationStep hF T η)

/-- At positive temperature $T > 0$, `Papers.«arxiv-2512.13522».castExplorationKernel` coincides
with
`ProbabilityTheory.acceptRejectKernel` driven by `Papers.«arxiv-2512.13522».castProposalKernel` and
`ENNReal.ofReal ∘ castAcceptProb`. -/
theorem castExplorationKernel_eq_acceptRejectKernel {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : Measurable F) {T : ℝ} (hT : 0 < T) (η : ℝ → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    castExplorationKernel F hF T η ν =
      ProbabilityTheory.acceptRejectKernel (castProposalKernel T η ν)
        (fun x x' ↦ ENNReal.ofReal (castAcceptProb F T x x')) := by
  let α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x x' ↦ ENNReal.ofReal (castAcceptProb F T x x')
  have hα : Measurable (Function.uncurry α) :=
    ENNReal.measurable_ofReal.comp (measurable_castAcceptProb hF T)
  have hle : ∀ x x', α x x' ≤ 1 := fun x x' ↦
    ENNReal.ofReal_le_one.mpr (castAcceptProb_le_one F hT x x')
  ext x : 1
  rw [castExplorationKernel_apply,
    ← ProbabilityTheory.map_acceptRejectStep_prod_eq_acceptRejectKernel
      (castProposalKernel T η ν) hα hle x,
    castProposalKernel_apply]
  have hmap_prod :
      (ν.map (explorationCandidate x T η)).prod (TauCeti.Probability.uniformMeasure 0 1) =
        (ν.prod (TauCeti.Probability.uniformMeasure 0 1)).map
          (Prod.map (explorationCandidate x T η) id) := by
    rw [← Measure.map_prod_map ν (TauCeti.Probability.uniformMeasure 0 1)
      (measurable_explorationCandidate x T η) measurable_id, Measure.map_id]
  rw [hmap_prod, Measure.map_map (ProbabilityTheory.measurable_acceptRejectStep hα x)
    ((measurable_explorationCandidate x T η).prodMap measurable_id)]
  congr 1
  ext p : 1
  exact castExplorationStep_eq_acceptRejectStep F T η x p

end Exploration

/-! ### Concrete Gaussian and Cauchy noise choices -/

section NoiseChoices

/-- Classical Simulated Annealing / Gaussian exploration scale $\eta(T) = \sqrt{2 T}$. -/
def gaussianNoiseScale (T : ℝ) : ℝ := Real.sqrt (2 * T)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».gaussianNoiseScale`. -/
theorem gaussianNoiseScale_def (T : ℝ) : gaussianNoiseScale T = Real.sqrt (2 * T) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».gaussianNoiseScale`. -/
@[simp, grind =]
theorem gaussianNoiseScale_apply (T : ℝ) : gaussianNoiseScale T = Real.sqrt (2 * T) := rfl

/-- For nonnegative temperature $T \ge 0$, $\eta(T)^2 = 2 T$. -/
theorem gaussianNoiseScale_sq {T : ℝ} (hT : 0 ≤ T) : gaussianNoiseScale T ^ 2 = 2 * T :=
  Real.sq_sqrt (mul_nonneg zero_le_two hT)

/-- Negation invariance (central symmetry) of the multivariate standard Gaussian distribution
`ProbabilityTheory.stdGaussian` on $\mathbb{R}^d$. -/
theorem stdGaussian_map_neg_eq_self (d : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map Neg.neg =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.IsGaussian.map_neg_eq_self
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))
    ProbabilityTheory.integral_id_stdGaussian

/-- Symmetry of the centered Cauchy probability density `ProbabilityTheory.cauchyPDFReal`:
$p(-\xi, \gamma) = p(\xi, \gamma)$. -/
theorem cauchyPDFReal_zero_neg (γ : ℝ≥0) (ξ : ℝ) :
    ProbabilityTheory.cauchyPDFReal 0 γ (-ξ) = ProbabilityTheory.cauchyPDFReal 0 γ ξ := by
  rw [ProbabilityTheory.cauchyPDFReal_def, ProbabilityTheory.cauchyPDFReal_def]
  simp

/-- Explicit Lorentzian formula $p(\xi, T) = \frac{1}{\pi}\frac{T}{T^2 + \xi^2}$ for
`ProbabilityTheory.cauchyPDFReal 0 T.toNNReal ξ` when $T > 0$. -/
theorem cauchyPDFReal_zero_eq_of_pos {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    ProbabilityTheory.cauchyPDFReal 0 T.toNNReal ξ = (1 / Real.pi) * (T / (T ^ 2 + ξ ^ 2)) := by
  rw [ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal T hT.le, sub_zero]
  ring

/-- Negation invariance (central symmetry) of the centered 1-dimensional Cauchy law
`ProbabilityTheory.cauchyMeasure 0 γ` for every scale $\gamma \ge 0$. -/
theorem cauchyMeasure_zero_map_neg (γ : ℝ≥0) :
    (ProbabilityTheory.cauchyMeasure 0 γ).map Neg.neg = ProbabilityTheory.cauchyMeasure 0 γ := by
  have h := TauCeti.Probability.cauchyMeasure_map_affine 0 γ 0 (-1)
  simpa using h

/-- Centered Cauchy step-noise probability measure on $\mathbb{R}^1$ with scale parameter
$T.\mathrm{toNNReal}$, obtained by embedding `ProbabilityTheory.cauchyMeasure 0 T.toNNReal` along
`EuclideanSpace.single 0`. -/
noncomputable def cauchyNoiseMeasure1D (T : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (ProbabilityTheory.cauchyMeasure 0 T.toNNReal).map (fun ξ ↦ EuclideanSpace.single 0 ξ)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».cauchyNoiseMeasure1D`. -/
theorem cauchyNoiseMeasure1D_def (T : ℝ) :
    cauchyNoiseMeasure1D T =
      (ProbabilityTheory.cauchyMeasure 0 T.toNNReal).map
        (fun ξ ↦ EuclideanSpace.single 0 ξ) := rfl

private lemma measurable_single_fin1 :
    Measurable (fun ξ : ℝ ↦ EuclideanSpace.single (0 : Fin 1) ξ) := by
  have hlin : (fun ξ : ℝ ↦ EuclideanSpace.single (0 : Fin 1) ξ) =
      fun ξ ↦ ξ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext ξ i
    simp [Fin.eq_zero i]
  rw [hlin]
  exact measurable_id.smul_const _

/-- `Papers.«arxiv-2512.13522».cauchyNoiseMeasure1D` is a probability measure for every
$T \in \mathbb{R}$. -/
instance isProbabilityMeasure_cauchyNoiseMeasure1D (T : ℝ) :
    IsProbabilityMeasure (cauchyNoiseMeasure1D T) := by
  rw [cauchyNoiseMeasure1D_def]
  infer_instance

/-- Negation invariance (central symmetry) of `Papers.«arxiv-2512.13522».cauchyNoiseMeasure1D` on
$\mathbb{R}^1$. -/
theorem cauchyNoiseMeasure1D_map_neg (T : ℝ) :
    (cauchyNoiseMeasure1D T).map Neg.neg = cauchyNoiseMeasure1D T := by
  rw [cauchyNoiseMeasure1D_def, Measure.map_map measurable_neg measurable_single_fin1]
  have hcomm : (Neg.neg ∘ fun ξ : ℝ ↦ EuclideanSpace.single (0 : Fin 1) ξ) =
      (fun ξ : ℝ ↦ EuclideanSpace.single (0 : Fin 1) ξ) ∘ Neg.neg := by
    ext ξ i
    simp [Fin.eq_zero i]
  rw [hcomm, ← Measure.map_map measurable_single_fin1 measurable_neg, cauchyMeasure_zero_map_neg]

end NoiseChoices

/-! ### Classical Simulated Annealing cooling schedules -/

section CoolingSchedules

/-- Classical inverse-logarithmic cooling schedule $\theta_{\log}(n) = 1 / \ln(n + e)$. -/
def invLogSchedule (n : ℕ) : ℝ := 1 / Real.log ((n : ℝ) + Real.exp 1)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».invLogSchedule`. -/
theorem invLogSchedule_def (n : ℕ) :
    invLogSchedule n = 1 / Real.log ((n : ℝ) + Real.exp 1) := rfl

/-- At step $n = 0$, the inverse-logarithmic cooling schedule equals $1$. -/
@[simp, grind =]
theorem invLogSchedule_zero : invLogSchedule 0 = 1 := by
  simp [invLogSchedule_def]

/-- `Papers.«arxiv-2512.13522».invLogSchedule` is strictly positive for every $n \in \mathbb{N}$. -/
theorem invLogSchedule_pos (n : ℕ) : 0 < invLogSchedule n := by
  rw [invLogSchedule_def]
  have h1 : 1 < (n : ℝ) + Real.exp 1 := by
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact one_div_pos.mpr (Real.log_pos h1)

/-- `Papers.«arxiv-2512.13522».invLogSchedule` is bounded above by $1$ for every $n \in
\mathbb{N}$. -/
theorem invLogSchedule_le_one (n : ℕ) : invLogSchedule n ≤ 1 := by
  rw [invLogSchedule_def]
  have hge : Real.exp 1 ≤ (n : ℝ) + Real.exp 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : 1 ≤ Real.log ((n : ℝ) + Real.exp 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n : ℝ) + Real.exp 1) := Real.log_le_log (Real.exp_pos 1) hge
  exact div_le_one_of_le₀ hlog (by linarith)

/-- `Papers.«arxiv-2512.13522».invLogSchedule` is strictly decreasing. -/
theorem strictAnti_invLogSchedule : StrictAnti invLogSchedule := by
  intro m n hmn
  rw [invLogSchedule_def, invLogSchedule_def]
  have hm_pos : 0 < (m : ℝ) + Real.exp 1 := by positivity
  have hmn' : (m : ℝ) + Real.exp 1 < (n : ℝ) + Real.exp 1 := by gcongr
  have hlog_pos : 0 < Real.log ((m : ℝ) + Real.exp 1) := by
    have h1 : 1 < (m : ℝ) + Real.exp 1 := by
      have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact Real.log_pos h1
  exact one_div_lt_one_div_of_lt hlog_pos (Real.log_lt_log hm_pos hmn')

/-- The inverse-logarithmic cooling schedule tends to $0$ as $n \to \infty$. -/
theorem tendsto_invLogSchedule : Tendsto invLogSchedule atTop (𝓝 0) := by
  have hfn : invLogSchedule = fun n : ℕ ↦ (Real.log ((n : ℝ) + Real.exp 1))⁻¹ := by
    ext n
    rw [invLogSchedule_def, one_div]
  rw [hfn]
  refine tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp ?_)
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Geometric cooling schedule $\theta_{\mathrm{geom}}(\alpha, n) = \alpha^n$. -/
def geometricSchedule (α : ℝ) (n : ℕ) : ℝ := α ^ n

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».geometricSchedule`. -/
theorem geometricSchedule_def (α : ℝ) (n : ℕ) : geometricSchedule α n = α ^ n := rfl

/-- At step $n = 0$, the geometric cooling schedule equals $1$. -/
@[simp, grind =]
theorem geometricSchedule_zero (α : ℝ) : geometricSchedule α 0 = 1 := by
  rw [geometricSchedule_def, pow_zero]

/-- For $\alpha > 0$, `Papers.«arxiv-2512.13522».geometricSchedule` is strictly positive
everywhere. -/
theorem geometricSchedule_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < geometricSchedule α n := by
  rw [geometricSchedule_def]
  exact pow_pos hα n

/-- For $\alpha \in (0, 1)$, `Papers.«arxiv-2512.13522».geometricSchedule α` is strictly
decreasing. -/
theorem strictAnti_geometricSchedule {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictAnti (geometricSchedule α) :=
  fun _ _ hmn ↦ pow_lt_pow_right_of_lt_one₀ hα₀ hα₁ hmn

/-- For $\alpha \in [0, 1)$, `Papers.«arxiv-2512.13522».geometricSchedule α` tends to $0$ as
$n \to \infty$. -/
theorem tendsto_geometricSchedule {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    Tendsto (geometricSchedule α) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁

/-- Asymptotic ratio comparison: for $\alpha \in (0, 1)$, the geometric cooling schedule decays
strictly faster than the inverse-logarithmic schedule,
$\alpha^n / (1 / \ln(n + e)) \to 0$ as $n \to \infty$. -/
theorem tendsto_geometricSchedule_div_invLogSchedule {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ geometricSchedule α n / invLogSchedule n) atTop (𝓝 0) := by
  have hb : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα.1 hα.2)
  have hrew : ∀ n : ℕ, geometricSchedule α n / invLogSchedule n =
      Real.exp (-(-Real.log α) * (n : ℝ)) * Real.log ((n : ℝ) + Real.exp 1) := fun n ↦ by
    rw [geometricSchedule_def, invLogSchedule_def, div_eq_mul_inv, one_div, inv_inv,
      ← Real.rpow_natCast α n, Real.rpow_def_of_pos hα.1, neg_neg, mul_comm (Real.log α) (n : ℝ)]
  simp_rw [hrew]
  have hupper : Tendsto (fun n : ℕ ↦
      Real.exp (-(-Real.log α) * (n : ℝ)) * ((n : ℝ) + Real.exp 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-(-Real.log α) * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log α) hb
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-(-Real.log α) * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (-Real.log α) hb
    have hsum : Tendsto (fun x : ℝ ↦
        x * Real.exp (-(-Real.log α) * x) + Real.exp 1 * Real.exp (-(-Real.log α) * x))
        atTop (𝓝 0) := by
      simpa using h1.add (h2.const_mul (Real.exp 1))
    refine (hsum.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n ↦ ?_)
    (fun n ↦ ?_)
  · have hge1 : 1 ≤ (n : ℝ) + Real.exp 1 := by
      linarith [Real.one_lt_exp_iff.mpr zero_lt_one, Nat.cast_nonneg (α := ℝ) n]
    exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hge1)
  · have hpos : 0 < (n : ℝ) + Real.exp 1 := by positivity
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hpos).trans (by linarith))
      (Real.exp_pos _).le

end CoolingSchedules

/-! ### Binary temperature interaction, viewpoints VP1/VP2, and conservation -/

section BinaryInteraction

/-- Interaction-indicator function $\chi_{\mathcal{F}}(x, x', T, T') = \mathbf{1}_{\{\mathcal{F}(x)
< \mathcal{F}(x')\}} \mathbf{1}_{\{T' < T\}}$, active when particle $x$ has a strictly better
objective value and a strictly higher temperature than $x'$. -/
def castChi {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) : ℝ :=
  if F x < F x' ∧ T' < T then 1 else 0

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».castChi`. -/
theorem castChi_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    castChi F x x' T T' = if F x < F x' ∧ T' < T then 1 else 0 := rfl

/-- When $\mathcal{F}(x) < \mathcal{F}(x')$ and $T' < T$, `Papers.«arxiv-2512.13522».castChi` equals
$1$. -/
@[simp, grind =]
theorem castChi_of_lt {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} {T T' : ℝ} (hF : F x < F x') (hT : T' < T) :
    castChi F x x' T T' = 1 := by
  simp [castChi, hF, hT]

/-- When $\neg(\mathcal{F}(x) < \mathcal{F}(x') \land T' < T)$, `Papers.«arxiv-2512.13522».castChi`
equals $0$. -/
@[simp, grind =]
theorem castChi_of_not {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} {T T' : ℝ} (h : ¬ (F x < F x' ∧ T' < T)) :
    castChi F x x' T T' = 0 := by
  simp [castChi, h]

/-- `Papers.«arxiv-2512.13522».castChi` vanishes on identical particles $(x, T) = (x, T)$. -/
@[grind =]
theorem castChi_self {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    castChi F x x T T = 0 := by
  simp [castChi]

/-- Factorization of `Papers.«arxiv-2512.13522».castChi` into the product of objective and
temperature
indicators:
$\chi_{\mathcal{F}}(x, x', T, T') = \Psi(\mathcal{F}(x) < \mathcal{F}(x'))\,\Psi(T' < T)$. -/
theorem castChi_eq_mul_indicator {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    castChi F x x' T T' =
      (if F x < F x' then 1 else 0) * (if T' < T then 1 else 0) := by
  rw [castChi_def]
  split_ifs <;> simp_all

/-- Mutual exclusivity of forward and reverse interaction indicators:
$\chi_{\mathcal{F}}(x, x', T, T')\,\chi_{\mathcal{F}}(x', x, T', T) = 0$. -/
theorem castChi_mul_symm_eq_zero {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    castChi F x x' T T' * castChi F x' x T' T = 0 := by
  rw [castChi_def, castChi_def]
  split_ifs with h1 h2
  · exact absurd (h1.1.trans h2.1) (lt_irrefl _)
  · simp
  · simp
  · simp

/-- Idempotence of `Papers.«arxiv-2512.13522».castChi`. -/
@[simp, grind =]
theorem castChi_sq {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    castChi F x x' T T' ^ 2 = castChi F x x' T T' := by
  rw [castChi_def]
  split_ifs <;> norm_num

/-- `Papers.«arxiv-2512.13522».castChi` is nonnegative everywhere. -/
theorem castChi_nonneg {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    0 ≤ castChi F x x' T T' := by
  rw [castChi_def]
  split_ifs <;> norm_num

/-- `Papers.«arxiv-2512.13522».castChi` is bounded above by $1$ everywhere. -/
theorem castChi_le_one {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    castChi F x x' T T' ≤ 1 := by
  rw [castChi_def]
  split_ifs <;> norm_num

/-- Joint measurability of `Papers.«arxiv-2512.13522».castChi` in $(x, x', T, T')$ when
$\mathcal{F}$ is
measurable. -/
@[fun_prop]
theorem measurable_castChi {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
      castChi F q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hFx : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
      F q.1.1) := hF.comp (measurable_fst.comp measurable_fst)
  have hFx' : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
      F q.1.2) := hF.comp (measurable_snd.comp measurable_fst)
  have hT : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
      q.2.1) := measurable_fst.comp measurable_snd
  have hT' : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
      q.2.2) := measurable_snd.comp measurable_snd
  simp_rw [castChi_def]
  exact Measurable.ite ((measurableSet_lt hFx hFx').inter (measurableSet_lt hT' hT))
    measurable_const measurable_const

/-- Post-interaction temperature of the first particle $(x, T)$ in the binary CAST interaction with
$(x', T')$, cooling/warming parameters $\lambda, \mu$, noise intensity $\sigma$, and noise
realization $\xi$. -/
def tempUpdateLeft {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' ξ : ℝ) : ℝ :=
  T - lam * (T - T') * castChi F x x' T T' - mu * (T - T') * castChi F x' x T' T +
    σ x x' T T' * ξ

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempUpdateLeft`. -/
theorem tempUpdateLeft_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' ξ : ℝ) :
    tempUpdateLeft F lam mu σ x x' T T' ξ =
      T - lam * (T - T') * castChi F x x' T T' - mu * (T - T') * castChi F x' x T' T +
        σ x x' T T' * ξ := rfl

/-- Post-interaction temperature of the second particle $(x', T')$ in the binary CAST interaction
with $(x, T)$, cooling/warming parameters $\lambda, \mu$, noise intensity $\sigma$, and noise
realization $\xi'$. -/
def tempUpdateRight {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' ξ' : ℝ) : ℝ :=
  T' - lam * (T' - T) * castChi F x' x T' T - mu * (T' - T) * castChi F x x' T T' +
    σ x' x T' T * ξ'

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempUpdateRight`. -/
theorem tempUpdateRight_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' ξ' : ℝ) :
    tempUpdateRight F lam mu σ x x' T T' ξ' =
      T' - lam * (T' - T) * castChi F x' x T' T - mu * (T' - T) * castChi F x x' T T' +
        σ x' x T' T * ξ' := rfl

/-- Particle-swap symmetry: `Papers.«arxiv-2512.13522».tempUpdateRight` coincides with
`Papers.«arxiv-2512.13522».tempUpdateLeft` upon swapping $(x, T)$ with $(x', T')$. -/
theorem tempUpdateRight_eq_swap {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' ξ' : ℝ) :
    tempUpdateRight F lam mu σ x x' T T' ξ' =
      tempUpdateLeft F lam mu σ x' x T' T ξ' := rfl

/-- Viewpoints VP1 and VP2 for the well-performing particle $(x, T)$ when $\mathcal{F}(x) <
\mathcal{F}(x')$, $T' < T$, and noise vanishes ($\sigma = 0$): cooling by $\lambda(T - T')$
(VP1) equals exchanging $\mu T$ for $\lambda T'$ with environment loss $(\lambda - \mu)T$ (VP2). -/
theorem tempUpdateLeft_vp1_eq_vp2 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} {T T' : ℝ} (ξ : ℝ)
    (hF : F x < F x') (hT : T' < T) (hσ : σ x x' T T' = 0) :
    tempUpdateLeft F lam mu σ x x' T T' ξ = T - lam * (T - T') ∧
      T - lam * (T - T') = T - mu * T + lam * T' - (lam - mu) * T := by
  have hnot : ¬ (F x' < F x ∧ T < T') := fun h ↦ lt_asymm hF h.1
  rw [tempUpdateLeft_def, castChi_of_lt hF hT, castChi_of_not hnot, hσ]
  refine ⟨by ring, by ring⟩

/-- Viewpoints VP1 and VP2 for the poorly performing particle $(x', T')$ when $\mathcal{F}(x) <
\mathcal{F}(x')$, $T' < T$, and noise vanishes ($\sigma = 0$): warming by $\mu(T - T')$ (VP1)
equals exchanging $\lambda T'$ for $\mu T$ with environment gain $(\lambda - \mu)T'$ (VP2). -/
theorem tempUpdateRight_vp1_eq_vp2 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} {T T' : ℝ} (ξ' : ℝ)
    (hF : F x < F x') (hT : T' < T) (hσ : σ x' x T' T = 0) :
    tempUpdateRight F lam mu σ x x' T T' ξ' = T' + mu * (T - T') ∧
      T' + mu * (T - T') = T' + mu * T - lam * T' + (lam - mu) * T' := by
  have hnot : ¬ (F x' < F x ∧ T < T') := fun h ↦ lt_asymm hF h.1
  rw [tempUpdateRight_def, castChi_of_lt hF hT, castChi_of_not hnot, hσ]
  refine ⟨by ring, by ring⟩

/-- Temperature-sum change under an active noise-free interaction
($\mathcal{F}(x) < \mathcal{F}(x')$ and $T' < T$):
$(T_{\mathrm{out}} + T'_{\mathrm{out}}) - (T + T') = -(\lambda - \mu)(T - T')$. -/
theorem tempUpdate_sum_sub_eq_of_chi {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} {T T' : ℝ} (ξ ξ' : ℝ)
    (hF : F x < F x') (hT : T' < T) (hσ : σ x x' T T' = 0) (hσ' : σ x' x T' T = 0) :
    (tempUpdateLeft F lam mu σ x x' T T' ξ + tempUpdateRight F lam mu σ x x' T T' ξ') -
        (T + T') =
      -(lam - mu) * (T - T') := by
  rw [(tempUpdateLeft_vp1_eq_vp2 F lam mu ξ hF hT hσ).1,
    (tempUpdateRight_vp1_eq_vp2 F lam mu ξ' hF hT hσ').1]
  ring

/-- Unconditional conservation of total pair temperature when $\lambda = \mu$ and noise vanishes
($\sigma = 0$): $T_{\mathrm{out}} + T'_{\mathrm{out}} = T + T'$. -/
theorem tempUpdate_sum_eq_of_eq {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} {T T' : ℝ} (ξ ξ' : ℝ)
    (hσ : σ x x' T T' = 0) (hσ' : σ x' x T' T = 0) :
    tempUpdateLeft F lam lam σ x x' T T' ξ + tempUpdateRight F lam lam σ x x' T T' ξ' =
      T + T' := by
  rw [tempUpdateLeft_def, tempUpdateRight_def, hσ, hσ']
  ring

end BinaryInteraction

/-! ### Lemma 2.1 (Eq. (2.8)), sharp pointwise bound, counterexample, and non-vacuity witness -/

section Nonnegativity

/-- Sharp exact pointwise nonnegativity criterion for `Papers.«arxiv-2512.13522».tempUpdateLeft`:
whenever $|\sigma(x, x', T, T')\,\xi| \le D(x, x', T, T')$ where $D$ is the deterministic
post-interaction temperature, $T_{\mathrm{out}} \ge 0$. -/
theorem tempUpdateLeft_nonneg_of_abs_le {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' ξ : ℝ)
    (hbound : |σ x x' T T' * ξ| ≤
      T - lam * (T - T') * castChi F x x' T T' - mu * (T - T') * castChi F x' x T' T) :
    0 ≤ tempUpdateLeft F lam mu σ x x' T T' ξ := by
  rw [tempUpdateLeft_def]
  linarith [neg_abs_le (σ x x' T T' * ξ)]

private lemma min_le_tempUpdateLeft_det {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {lam mu T T' : ℝ} (hlam : lam ∈ Set.Icc 0 1) (hmu : mu ∈ Set.Icc 0 1)
    (hT : 0 ≤ T) (hT' : 0 ≤ T') (x x' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ min T (min (T * (1 - lam) + lam * T') (T * (1 - mu) + mu * T')) ∧
      min T (min (T * (1 - lam) + lam * T') (T * (1 - mu) + mu * T')) ≤
        T - lam * (T - T') * castChi F x x' T T' - mu * (T - T') * castChi F x' x T' T := by
  have h1 : 0 ≤ T * (1 - lam) + lam * T' :=
    add_nonneg (mul_nonneg hT (sub_nonneg.mpr hlam.2)) (mul_nonneg hlam.1 hT')
  have h2 : 0 ≤ T * (1 - mu) + mu * T' :=
    add_nonneg (mul_nonneg hT (sub_nonneg.mpr hmu.2)) (mul_nonneg hmu.1 hT')
  refine ⟨le_min hT (le_min h1 h2), ?_⟩
  by_cases hc1 : F x < F x' ∧ T' < T
  · have hc2 : ¬ (F x' < F x ∧ T < T') := fun h ↦ lt_asymm hc1.1 h.1
    rw [castChi_of_lt hc1.1 hc1.2, castChi_of_not hc2]
    have heq : T - lam * (T - T') * 1 - mu * (T - T') * 0 = T * (1 - lam) + lam * T' := by ring
    rw [heq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · by_cases hc2 : F x' < F x ∧ T < T'
    · rw [castChi_of_not hc1, castChi_of_lt hc2.1 hc2.2]
      have heq : T - lam * (T - T') * 0 - mu * (T - T') * 1 = T * (1 - mu) + mu * T' := by ring
      rw [heq]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [castChi_of_not hc1, castChi_of_not hc2]
      have heq : T - lam * (T - T') * 0 - mu * (T - T') * 0 = T := by ring
      rw [heq]
      exact min_le_left _ _

/-- **Lemma 2.1 (Eq. (2.8), with explicit $|\sigma|$ bound)**: if $\lambda, \mu \in [0, 1]$,
$a > 0$, $\xi, \xi' \in [-a, a]$, $T, T' \ge 0$, and the noise intensities satisfy
$|\sigma(x, x', T, T')| \le \frac{1}{a} \min\{T, T(1 - \lambda) + \lambda T',
T(1 - \mu) + \mu T'\}$ and the swapped bound for $\sigma(x', x, T', T)$, then both
post-interaction temperatures `Papers.«arxiv-2512.13522».tempUpdateLeft` and
`Papers.«arxiv-2512.13522».tempUpdateRight` remain nonnegative. -/
theorem tempUpdate_nonneg_of_bound {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {lam mu a : ℝ} (hlam : lam ∈ Set.Icc 0 1) (hmu : mu ∈ Set.Icc 0 1) (ha : 0 < a)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} {T T' ξ ξ' : ℝ}
    (hT : 0 ≤ T) (hT' : 0 ≤ T') (hξ : ξ ∈ Set.Icc (-a) a) (hξ' : ξ' ∈ Set.Icc (-a) a)
    (hσ : |σ x x' T T'| ≤
      (1 / a) * min T (min (T * (1 - lam) + lam * T') (T * (1 - mu) + mu * T')))
    (hσ' : |σ x' x T' T| ≤
      (1 / a) * min T' (min (T' * (1 - lam) + lam * T) (T' * (1 - mu) + mu * T))) :
    0 ≤ tempUpdateLeft F lam mu σ x x' T T' ξ ∧
      0 ≤ tempUpdateRight F lam mu σ x x' T T' ξ' := by
  have hsingle : ∀ (u u' : EuclideanSpace ℝ (Fin d)) (S S' ζ : ℝ),
      0 ≤ S → 0 ≤ S' → ζ ∈ Set.Icc (-a) a →
      |σ u u' S S'| ≤
        (1 / a) * min S (min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S')) →
      0 ≤ tempUpdateLeft F lam mu σ u u' S S' ζ := fun u u' S S' ζ hS hS' hζ hb ↦ by
    obtain ⟨_, hdet⟩ := min_le_tempUpdateLeft_det F hlam hmu hS hS' u u'
    have hζabs : |ζ| ≤ a := abs_le.mpr hζ
    have hmul : |σ u u' S S' * ζ| ≤
        min S (min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S')) := by
      rw [abs_mul]
      calc |σ u u' S S'| * |ζ|
          ≤ ((1 / a) * min S (min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S'))) * a :=
            mul_le_mul hb hζabs (abs_nonneg ζ) (by positivity)
        _ = min S (min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S')) := by
            field_simp [ha.ne']
    exact tempUpdateLeft_nonneg_of_abs_le F lam mu σ u u' S S' ζ (hmul.trans hdet)
  refine ⟨hsingle x x' T T' ξ hT hT' hξ hσ, ?_⟩
  rw [tempUpdateRight_eq_swap]
  exact hsingle x' x T' T ξ' hT' hT hξ' hσ'

/-- **Necessity of the $T$ branch in Eq. (2.8) of Lemma 2.1**: on $\mathbb{R}^1$ with the
strictly convex quadratic objective $\mathcal{F}(x) = \|x\|^2$ (continuous with unique global
minimizer $0$), $\lambda = 1/2$, $\mu = 1/4$, $a = 1$, and nonnegative $\sigma$ satisfying the
unguarded bound omitting $T$, $\sigma(z, z', S, S') \le \frac{1}{a} \min\{S(1 - \lambda) +
\lambda S',
S(1 - \mu) + \mu S'\}$ for all $z, z' \in \mathbb{R}^1$ and $S, S' \ge 0$, choosing $x = 0$,
$x' = e_0$, $T = 1$, $T' = 10$, $\xi = -1$, $\xi' = 0$ yields
`Papers.«arxiv-2512.13522».tempUpdateLeft` $= -9/4 < 0$. -/
theorem exists_counterexample_lemma21 :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (lam mu a : ℝ)
      (σ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ)
      (x x' : EuclideanSpace ℝ (Fin 1)) (T T' ξ ξ' : ℝ),
      Continuous F ∧ (∀ z ≠ 0, F 0 < F z) ∧
      lam ∈ Set.Icc 0 1 ∧ mu ∈ Set.Icc 0 1 ∧ 0 < a ∧
      (∀ z z' S S', 0 ≤ S → 0 ≤ S' →
        0 ≤ σ z z' S S' ∧
        σ z z' S S' ≤ (1 / a) * min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S')) ∧
      0 < T ∧ 0 < T' ∧ ξ ∈ Set.Icc (-a) a ∧ ξ' ∈ Set.Icc (-a) a ∧
      tempUpdateLeft F lam mu σ x x' T T' ξ < 0 := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2
  let lam : ℝ := 1 / 2
  let mu : ℝ := 1 / 4
  let a : ℝ := 1
  let σ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ :=
    fun _ _ S S' ↦ min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S')
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let x' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let T : ℝ := 1
  let T' : ℝ := 10
  let ξ : ℝ := -1
  let ξ' : ℝ := 0
  refine ⟨F, lam, mu, a, σ, x, x', T, T', ξ, ξ', continuous_norm.pow 2, ?_,
    by norm_num [lam], by norm_num [mu], by norm_num [a], ?_, by norm_num [T], by norm_num [T'],
    by norm_num [ξ, a], by norm_num [ξ', a], ?_⟩
  · intro z hz
    dsimp only [F]
    rw [norm_zero, zero_pow two_ne_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  · intro z z' S S' hS hS'
    dsimp only [σ, lam, mu, a]
    refine ⟨le_min (by nlinarith) (by nlinarith), ?_⟩
    norm_num
  · have hFx : F x = 0 := by simp [F, x]
    have hFx' : F x' = 1 := by simp [F, x']
    have hchi1 : castChi F x x' T T' = 0 :=
      castChi_of_not fun h ↦ by norm_num [T, T'] at h
    have hchi2 : castChi F x' x T' T = 0 :=
      castChi_of_not fun h ↦ by linarith [h.1]
    rw [tempUpdateLeft_def, hchi1, hchi2]
    dsimp only [σ, lam, mu, T, T', ξ]
    norm_num

/-- Non-vacuity witness on $\mathbb{R}^2$ demonstrating joint consistency of all hypotheses of
`Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_bound` and strict positivity of the resulting
post-interaction temperatures. -/
theorem exists_nonvacuity_witness_dim2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (lam mu a : ℝ)
      (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
      (x x' : EuclideanSpace ℝ (Fin 2)) (T T' ξ ξ' : ℝ),
      Continuous F ∧ (∀ z ≠ 0, F 0 < F z) ∧
      lam ∈ Set.Icc 0 1 ∧ mu ∈ Set.Icc 0 1 ∧ 0 < a ∧
      0 ≤ T ∧ 0 ≤ T' ∧ ξ ∈ Set.Icc (-a) a ∧ ξ' ∈ Set.Icc (-a) a ∧
      |σ x x' T T'| ≤
        (1 / a) * min T (min (T * (1 - lam) + lam * T') (T * (1 - mu) + mu * T')) ∧
      |σ x' x T' T| ≤
        (1 / a) * min T' (min (T' * (1 - lam) + lam * T) (T' * (1 - mu) + mu * T)) ∧
      0 ≤ tempUpdateLeft F lam mu σ x x' T T' ξ ∧
      0 ≤ tempUpdateRight F lam mu σ x x' T T' ξ' := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
  let lam : ℝ := 1 / 2
  let mu : ℝ := 1 / 4
  let a : ℝ := 1
  let σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
    fun _ _ S S' ↦ (1 / 2) * min S (min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S'))
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let x' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let T : ℝ := 4
  let T' : ℝ := 2
  let ξ : ℝ := -1
  let ξ' : ℝ := 1
  have hlam : lam ∈ Set.Icc 0 1 := by norm_num [lam]
  have hmu : mu ∈ Set.Icc 0 1 := by norm_num [mu]
  have ha : 0 < a := by norm_num [a]
  have hT : 0 ≤ T := by norm_num [T]
  have hT' : 0 ≤ T' := by norm_num [T']
  have hξ : ξ ∈ Set.Icc (-a) a := by norm_num [ξ, a]
  have hξ' : ξ' ∈ Set.Icc (-a) a := by norm_num [ξ', a]
  have hσ : |σ x x' T T'| ≤
      (1 / a) * min T (min (T * (1 - lam) + lam * T') (T * (1 - mu) + mu * T')) := by
    dsimp only [σ, lam, mu, a, T, T']
    norm_num
  have hσ' : |σ x' x T' T| ≤
      (1 / a) * min T' (min (T' * (1 - lam) + lam * T) (T' * (1 - mu) + mu * T)) := by
    dsimp only [σ, lam, mu, a, T, T']
    norm_num
  obtain ⟨hl, hr⟩ := tempUpdate_nonneg_of_bound F hlam hmu ha hT hT' hξ hξ' hσ hσ'
  refine ⟨F, lam, mu, a, σ, x, x', T, T', ξ, ξ', continuous_norm.pow 2, ?_,
    hlam, hmu, ha, hT, hT', hξ, hξ', hσ, hσ', hl, hr⟩
  intro z hz
  dsimp only [F]
  rw [norm_zero, zero_pow two_ne_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hz)

end Nonnegativity

end Papers.arxiv_2512_13522

end
