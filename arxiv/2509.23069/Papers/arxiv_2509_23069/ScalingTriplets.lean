module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import PaperLib.Probability.MarkovProcess.VarentropyCutoff
public import PaperLib.Probability.MixingCutoff.Basic

import PaperLib.Probability.MarkovChain.OcinneidePerturbation

/-!
# Scaling Triplets, Cutoff Profile Equivalence, and Rate-1 Poisson Uniformization

This module develops the foundational infrastructure on general and continuous cutoff profiles,
discrete- and continuous-time scaling triplets, scaling-triplet equivalence (including invariance,
uniqueness of continuous-time cutoff profiles up to equivalence, and the positive-shift erratum
disproof), finite ergodic continuous-time Markov chain generators, and rate-$1$ Poissonization of
discrete-time Markov chains.

## Main declarations

* `tvDistVec_approx_one_sub_apply`: singleton concentration bound
  $|d_{\mathrm{TV}}(\mu, \pi) - (1 - \mu(z))| \le 1 - \pi(z)$ for finite probability vectors.
* `HasDiscreteChainCutoff`, `hasDiscreteChainCutoff_iff_hasCutoff`: discrete-time floor and ceiling
  cutoff formulation and equivalence with `ProbabilityTheory.HasCutoff`.
* `IsCutoffProfile`, `IsContCutoffProfile`, `IsContCutoffProfile.isCutoffProfile`,
  `IsDiscTimeScalingTriplet`, `IsContTimeScalingTriplet`,
  `IsContTimeScalingTriplet.tendsto_time_atTop`, `IsContTimeScalingTriplet.tendsto_window_atTop`:
  general cutoff profiles $\mathcal{C}$, continuous cutoff profiles $\mathcal{D}$, discrete-time
  scaling triplets $\mathrm{DTST}$, and continuous-time scaling triplets $\mathrm{CTST}$.
* `HasCTMCCutoffProfile`, `HasCTMCCutoffProfile.hasContCutoff`, `ScalingTripletEquiv`,
  `scalingTripletEquiv_iff_mul_add`, `equivalence_scalingTripletEquiv_on_ctst`,
  `HasCTMCCutoffProfile.of_scalingTripletEquiv`, `HasCTMCCutoffProfile.scalingTripletEquiv`:
  continuous-time cutoff profiles, deduction of continuous-time cutoff, scaling-triplet equivalence,
  invariance, and uniqueness of continuous-time cutoff profiles up to equivalence.
* `ScalingTripletEquivPosShift`, `not_scalingTripletEquivPosShift_self`,
  `not_equivalence_scalingTripletEquivPosShift_on_ctst`: literal positive-shift relation
  $\alpha, \beta \in \mathbb{R}_+^*$ and disproof of reflexivity and equivalence on $\mathrm{CTST}$.
* `stepCutoffProfile`, `isCutoffProfile_stepCutoffProfile`, `not_continuous_stepCutoffProfile`,
  `isDiscTimeScalingTriplet_stepCutoffProfile`, `logisticCutoffProfile`,
  `isContCutoffProfile_logisticCutoffProfile`, `isContTimeScalingTriplet_logisticCutoffProfile`:
  explicit discontinuous witness in $\mathrm{DTST}$ and smooth logistic witness in $\mathrm{CTST}$.
* `IsIrreducibleGenerator`, `IsErgodicGenerator`,
  `IsErgodicGenerator.existsUnique_stationary_probDist`, `IsErgodicGenerator.tendsto_ctmcMaxTvDist`,
  `hasCTMCCutoffProfile_ctmcMaxTvDist_of_scalingTripletEquiv`,
  `scalingTripletEquiv_of_hasCTMCCutoffProfile_ctmcMaxTvDist`:
  finite ergodic CTMC generators, unique stationary distribution, convergence to equilibrium, and
  CTMC cutoff-profile invariance and uniqueness up to equivalence.
* `isMarkovGenerator_sub_one`, `vecMul_sub_one_eq_zero_iff`, `isIrreducibleGenerator_sub_one`,
  `isErgodicGenerator_sub_one`, `hasSum_poisson_pow_sub_one`, `ctmcMaxTvDist_sub_one_le_tsum`,
  `tsum_poisson_sub_apply_le_ctmcMaxTvDist_sub_one`, `tsum_poisson_tail_le_div_sq`:
  rate-$1$ generator $P - I$, exact Poisson series, upper and single-state lower total-variation
  bounds, and Poisson Chebyshev concentration.

## Source correspondence

`main.tex`:
* Section 1.1 (`main.tex:288-294`): `HasDiscreteChainCutoff`,
  `hasDiscreteChainCutoff_iff_hasCutoff`.
* Section 1.2 (`main.tex:304-306`): `IsContCutoffProfile`, `IsContTimeScalingTriplet`,
  `IsContTimeScalingTriplet.tendsto_time_atTop`, `IsContTimeScalingTriplet.tendsto_window_atTop`,
  `logisticCutoffProfile`, `isContCutoffProfile_logisticCutoffProfile`,
  `isContTimeScalingTriplet_logisticCutoffProfile`.
* Section 1.2 (`main.tex:308-314`): `IsIrreducibleGenerator`, `IsErgodicGenerator`,
  `IsErgodicGenerator.existsUnique_stationary_probDist`,
  `IsErgodicGenerator.tendsto_ctmcMaxTvDist`, `HasCTMCCutoffProfile`,
  `HasCTMCCutoffProfile.hasContCutoff`.
* `\label{rem: equivalence scaling triplets}` (`main.tex:316-324`):
  `ScalingTripletEquiv`, `scalingTripletEquiv_iff_mul_add`,
  `equivalence_scalingTripletEquiv_on_ctst`, `HasCTMCCutoffProfile.of_scalingTripletEquiv`,
  `HasCTMCCutoffProfile.scalingTripletEquiv`, `ScalingTripletEquivPosShift`,
  `not_scalingTripletEquivPosShift_self`, `not_equivalence_scalingTripletEquivPosShift_on_ctst`,
  `hasCTMCCutoffProfile_ctmcMaxTvDist_of_scalingTripletEquiv`,
  `scalingTripletEquiv_of_hasCTMCCutoffProfile_ctmcMaxTvDist`.
* `\label{thm: discrete time profiles intro}` (`main.tex:383-388`, `main.tex:739-744`):
  `IsCutoffProfile`, `IsContCutoffProfile.isCutoffProfile`, `IsDiscTimeScalingTriplet`,
  `stepCutoffProfile`, `isCutoffProfile_stepCutoffProfile`, `not_continuous_stepCutoffProfile`,
  `isDiscTimeScalingTriplet_stepCutoffProfile`.
* Section 3.3 (`main.tex:669-678`, singleton fruit TV approximation):
  `tvDistVec_approx_one_sub_apply`.
* Section 3.5 (`main.tex:780-803`): `isMarkovGenerator_sub_one`, `vecMul_sub_one_eq_zero_iff`,
  `isIrreducibleGenerator_sub_one`, `isErgodicGenerator_sub_one`, `hasSum_poisson_pow_sub_one`,
  `ctmcMaxTvDist_sub_one_le_tsum`, `tsum_poisson_sub_apply_le_ctmcMaxTvDist_sub_one`,
  `hasSum_poisson_variance`, `tsum_poisson_tail_le_div_sq`.

## Formalization notes

* `\label{rem: equivalence scaling triplets}` (`main.tex:317`) writes
  $\alpha, \beta \in \mathbb{R}_+^*$ for the scale and shift parameters in
  $((t_{1,n}), (w_{1,n}), p_1) \sim ((t_{2,n}), (w_{2,n}), p_2)$. Restricting $\beta > 0$
  (`ScalingTripletEquivPosShift`) violates both reflexivity ($\beta = 0$, refuted in
  `not_scalingTripletEquivPosShift_self`) and symmetry ($\beta' = -\beta / \alpha < 0$), and
  therefore fails to define an equivalence relation on $\mathrm{CTST}$
  (`not_equivalence_scalingTripletEquivPosShift_on_ctst`). Allowing $\alpha > 0$ and
  $\beta \in \mathbb{R}$ (`ScalingTripletEquiv`) yields a genuine equivalence relation on
  $\mathrm{CTST}$ (`equivalence_scalingTripletEquiv_on_ctst`) that characterizes cutoff-profile
  uniqueness (`HasCTMCCutoffProfile.of_scalingTripletEquiv` and
  `HasCTMCCutoffProfile.scalingTripletEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset Set
open scoped BigOperators Matrix Topology

/-! ### 1. Singleton TV approximation, discrete cutoff, scaling triplets, and equivalence -/

section CutoffAndScaling

open ProbabilityTheory

/-- Finite-state total-variation approximation around a distinguished state $z$: for any two
probability vectors $\mu, \pi$ on $S$,
$|d_{\mathrm{TV}}(\mu, \pi) - (1 - \mu(z))| \le 1 - \pi(z)$. -/
theorem tvDistVec_approx_one_sub_apply {S : Type*} [Fintype S] {μ π : S → ℝ}
    (hμ : IsProbDist μ) (hπ : IsProbDist π) (z : S) :
    |tvDistVec μ π - (1 - μ z)| ≤ 1 - π z := by
  classical
  have hμ_rest : ∑ x ∈ univ.erase z, μ x = 1 - μ z := by
    linarith [add_sum_erase univ μ (mem_univ z), hμ.sum_eq_one]
  have hπ_rest : ∑ x ∈ univ.erase z, π x = 1 - π z := by
    linarith [add_sum_erase univ π (mem_univ z), hπ.sum_eq_one]
  have hsplit : ∑ x : S, |μ x - π x| = |μ z - π z| + ∑ x ∈ univ.erase z, |μ x - π x| :=
    (add_sum_erase univ (fun x ↦ |μ x - π x|) (mem_univ z)).symm
  have hz_ub : |μ z - π z| ≤ (1 - μ z) + (1 - π z) :=
    abs_sub_le_iff.mpr ⟨by linarith [hμ.le_one z, hμ.nonneg z, hπ.le_one z, hπ.nonneg z],
      by linarith [hμ.le_one z, hμ.nonneg z, hπ.le_one z, hπ.nonneg z]⟩
  have hrest_ub : ∑ x ∈ univ.erase z, |μ x - π x| ≤ (1 - μ z) + (1 - π z) := by
    calc ∑ x ∈ univ.erase z, |μ x - π x|
        ≤ ∑ x ∈ univ.erase z, (μ x + π x) := sum_le_sum fun x _ ↦ (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg (hμ.nonneg x), abs_of_nonneg (hπ.nonneg x)])
      _ = (1 - μ z) + (1 - π z) := by rw [sum_add_distrib, hμ_rest, hπ_rest]
  have hz_lb : (1 - μ z) - (1 - π z) ≤ |μ z - π z| := by linarith [neg_le_abs (μ z - π z)]
  have hrest_lb : (1 - μ z) - (1 - π z) ≤ ∑ x ∈ univ.erase z, |μ x - π x| := by
    calc (1 - μ z) - (1 - π z)
        = ∑ x ∈ univ.erase z, (μ x - π x) := by rw [sum_sub_distrib, hμ_rest, hπ_rest]
      _ ≤ ∑ x ∈ univ.erase z, |μ x - π x| := sum_le_sum fun x _ ↦ le_abs_self _
  rw [tvDistVec_apply, hsplit, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Discrete-time floor and ceiling cutoff formulation at positive scale $t_n$: for every
$\varepsilon > 0$, $d_n(\lfloor (1 - \varepsilon) t_n \rfloor) \to 1$ and
$d_n(\lceil (1 + \varepsilon) t_n \rceil) \to 0$. -/
def HasDiscreteChainCutoff (d : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ n, 0 < t n) ∧
    ∀ ε > 0, Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ d n ⌈(1 + ε) * t n⌉₊) atTop (𝓝 0)

/-- Definitional unfolding of `HasDiscreteChainCutoff`. -/
lemma hasDiscreteChainCutoff_def (d : ℕ → ℕ → ℝ) (t : ℕ → ℝ) :
    HasDiscreteChainCutoff d t = ((∀ n, 0 < t n) ∧
      ∀ ε > 0, Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ d n ⌈(1 + ε) * t n⌉₊) atTop (𝓝 0)) := rfl

/-- Characterization equivalence for `HasDiscreteChainCutoff`. -/
@[simp, grind =]
lemma hasDiscreteChainCutoff_iff {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ} :
    HasDiscreteChainCutoff d t ↔ (∀ n, 0 < t n) ∧
      ∀ ε > 0, Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ d n ⌈(1 + ε) * t n⌉₊) atTop (𝓝 0) := Iff.rfl

/-- Equivalence between `HasDiscreteChainCutoff` and `ProbabilityTheory.HasCutoff` when $t_n > 0$
diverges to $\infty$ and each $d_n$ is antitone with values in $[0, 1]$. -/
theorem hasDiscreteChainCutoff_iff_hasCutoff {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (ht_pos : ∀ n, 0 < t n) (ht_top : Tendsto t atTop atTop)
    (hd_anti : ∀ n, Antitone (d n)) (hd_mem : ∀ n k, d n k ∈ Set.Icc 0 1) :
    HasDiscreteChainCutoff d t ↔ HasCutoff d t := by
  rw [hasDiscreteChainCutoff_iff, hasCutoff_iff]
  constructor
  · rintro ⟨_, hdisc⟩
    refine ⟨ht_top, fun ε hε0 _ ↦ ?_, fun ε hε0 _ ↦ (hdisc ε hε0).1⟩
    have hhalf : 0 < ε / 2 := half_pos hε0
    have hceil := (hdisc (ε / 2) hhalf).2
    have hev : ∀ᶠ n in atTop, ⌈(1 + ε / 2) * t n⌉₊ ≤ ⌊(1 + ε) * t n⌋₊ := by
      filter_upwards [ht_top.eventually (eventually_gt_atTop (2 / ε))] with n hn
      have hpos : 0 ≤ (1 + ε / 2) * t n := mul_nonneg (by linarith) (ht_pos n).le
      have h1 : (ε / 2) * t n > 1 := by
        have := mul_lt_mul_of_pos_left hn hhalf
        rwa [show ε / 2 * (2 / ε) = 1 by field_simp] at this
      have hlt : (⌈(1 + ε / 2) * t n⌉₊ : ℝ) ≤ (1 + ε) * t n :=
        (Nat.ceil_lt_add_one hpos).le.trans (by linarith)
      exact Nat.le_floor hlt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hceil
      (Eventually.of_forall fun n ↦ (hd_mem n _).1) ?_
    filter_upwards [hev] with n hn using hd_anti n hn
  · rintro ⟨_, hup, hlo⟩
    refine ⟨ht_pos, fun ε hε0 ↦ ⟨?_, ?_⟩⟩
    · by_cases hε1 : ε < 1
      · exact hlo ε hε0 hε1
      · have hlo_half := hlo (1 / 2) (by norm_num) (by norm_num)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_half tendsto_const_nhds ?_
          (Eventually.of_forall fun n ↦ (hd_mem n _).2)
        refine Eventually.of_forall fun n ↦ ?_
        have hnp : (1 - ε) * t n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (ht_pos n).le
        rw [Nat.floor_of_nonpos hnp]
        exact hd_anti n (Nat.zero_le _)
    · set η : ℝ := min (ε / 2) (1 / 2)
      have hη0 : 0 < η := lt_min (half_pos hε0) (by norm_num)
      have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hη_le : η ≤ ε := (min_le_left _ _).trans (half_le_self hε0.le)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hup η hη0 hη1)
        (Eventually.of_forall fun n ↦ (hd_mem n _).1)
        (Eventually.of_forall fun n ↦ hd_anti n ?_)
      exact (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (ht_pos n).le)).trans
        (Nat.floor_le_ceil _)

/-- A **cutoff profile** $p : \mathbb{R} \to \mathbb{R}$ (possibly discontinuous) is antitone,
takes values in $[0, 1]$, tends to $1$ at $-\infty$, and tends to $0$ at $+\infty$. -/
def IsCutoffProfile (p : ℝ → ℝ) : Prop :=
  Antitone p ∧ (∀ c, p c ∈ Set.Icc 0 1) ∧ Tendsto p atBot (𝓝 1) ∧ Tendsto p atTop (𝓝 0)

lemma isCutoffProfile_def (p : ℝ → ℝ) : IsCutoffProfile p =
    (Antitone p ∧ (∀ c, p c ∈ Set.Icc 0 1) ∧ Tendsto p atBot (𝓝 1) ∧ Tendsto p atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isCutoffProfile_iff {p : ℝ → ℝ} : IsCutoffProfile p ↔
    Antitone p ∧ (∀ c, p c ∈ Set.Icc 0 1) ∧ Tendsto p atBot (𝓝 1) ∧ Tendsto p atTop (𝓝 0) :=
  Iff.rfl

lemma IsCutoffProfile.antitone {p : ℝ → ℝ} (hp : IsCutoffProfile p) : Antitone p := hp.1
lemma IsCutoffProfile.mem_Icc {p : ℝ → ℝ} (hp : IsCutoffProfile p) (c : ℝ) :
    p c ∈ Set.Icc 0 1 := hp.2.1 c
lemma IsCutoffProfile.nonneg {p : ℝ → ℝ} (hp : IsCutoffProfile p) (c : ℝ) :
    0 ≤ p c := (hp.mem_Icc c).1
lemma IsCutoffProfile.le_one {p : ℝ → ℝ} (hp : IsCutoffProfile p) (c : ℝ) :
    p c ≤ 1 := (hp.mem_Icc c).2
lemma IsCutoffProfile.tendsto_atBot {p : ℝ → ℝ} (hp : IsCutoffProfile p) :
    Tendsto p atBot (𝓝 1) := hp.2.2.1
lemma IsCutoffProfile.tendsto_atTop {p : ℝ → ℝ} (hp : IsCutoffProfile p) :
    Tendsto p atTop (𝓝 0) := hp.2.2.2

/-- A **continuous cutoff profile** $p : \mathbb{R} \to \mathbb{R}$ is continuous, antitone,
takes values in $[0, 1]$, tends to $1$ at $-\infty$, and tends to $0$ at $+\infty$. -/
def IsContCutoffProfile (p : ℝ → ℝ) : Prop :=
  Continuous p ∧ Antitone p ∧ (∀ c, p c ∈ Set.Icc 0 1) ∧
    Tendsto p atBot (𝓝 1) ∧ Tendsto p atTop (𝓝 0)

lemma isContCutoffProfile_def (p : ℝ → ℝ) : IsContCutoffProfile p =
    (Continuous p ∧ Antitone p ∧ (∀ c, p c ∈ Set.Icc 0 1) ∧
      Tendsto p atBot (𝓝 1) ∧ Tendsto p atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isContCutoffProfile_iff {p : ℝ → ℝ} : IsContCutoffProfile p ↔
    Continuous p ∧ Antitone p ∧ (∀ c, p c ∈ Set.Icc 0 1) ∧
      Tendsto p atBot (𝓝 1) ∧ Tendsto p atTop (𝓝 0) := Iff.rfl

lemma IsContCutoffProfile.continuous {p : ℝ → ℝ} (hp : IsContCutoffProfile p) : Continuous p :=
  hp.1
lemma IsContCutoffProfile.antitone {p : ℝ → ℝ} (hp : IsContCutoffProfile p) : Antitone p := hp.2.1
lemma IsContCutoffProfile.mem_Icc {p : ℝ → ℝ} (hp : IsContCutoffProfile p) (c : ℝ) :
    p c ∈ Set.Icc 0 1 := hp.2.2.1 c
lemma IsContCutoffProfile.nonneg {p : ℝ → ℝ} (hp : IsContCutoffProfile p) (c : ℝ) :
    0 ≤ p c := (hp.mem_Icc c).1
lemma IsContCutoffProfile.le_one {p : ℝ → ℝ} (hp : IsContCutoffProfile p) (c : ℝ) :
    p c ≤ 1 := (hp.mem_Icc c).2
lemma IsContCutoffProfile.tendsto_atBot {p : ℝ → ℝ} (hp : IsContCutoffProfile p) :
    Tendsto p atBot (𝓝 1) := hp.2.2.2.1
lemma IsContCutoffProfile.tendsto_atTop {p : ℝ → ℝ} (hp : IsContCutoffProfile p) :
    Tendsto p atTop (𝓝 0) := hp.2.2.2.2

/-- Every continuous cutoff profile $p \in \mathcal{D}$ is a cutoff profile
$p \in \mathcal{C}$. -/
lemma IsContCutoffProfile.isCutoffProfile {p : ℝ → ℝ} (hp : IsContCutoffProfile p) :
    IsCutoffProfile p := hp.2

/-- A **discrete-time scaling triplet** $(t_n, w_n, p) \in \mathrm{DTST}$ consists of positive
integers $t_n \ge 1$, positive real numbers $w_n > 0$ with $w_n / t_n \to 0$, and a (not
necessarily continuous) cutoff profile $p$. -/
def IsDiscTimeScalingTriplet (t : ℕ → ℕ) (w : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ n, 1 ≤ t n) ∧ (∀ n, 0 < w n) ∧ Tendsto (fun n ↦ w n / (t n : ℝ)) atTop (𝓝 0) ∧
    IsCutoffProfile p

lemma isDiscTimeScalingTriplet_def (t : ℕ → ℕ) (w : ℕ → ℝ) (p : ℝ → ℝ) :
    IsDiscTimeScalingTriplet t w p = ((∀ n, 1 ≤ t n) ∧ (∀ n, 0 < w n) ∧
      Tendsto (fun n ↦ w n / (t n : ℝ)) atTop (𝓝 0) ∧ IsCutoffProfile p) := rfl

@[simp, grind =]
lemma isDiscTimeScalingTriplet_iff {t : ℕ → ℕ} {w : ℕ → ℝ} {p : ℝ → ℝ} :
    IsDiscTimeScalingTriplet t w p ↔ (∀ n, 1 ≤ t n) ∧ (∀ n, 0 < w n) ∧
      Tendsto (fun n ↦ w n / (t n : ℝ)) atTop (𝓝 0) ∧ IsCutoffProfile p := Iff.rfl

/-- A **continuous-time scaling triplet** $(t_n, w_n, p) \in \mathrm{CTST}$ consists of positive
sequences $t_n, w_n > 0$ satisfying $\sqrt{t_n} / w_n \to 0$ and $w_n / t_n \to 0$, together with
a continuous cutoff profile $p$. -/
def IsContTimeScalingTriplet (t w : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ n, 0 < t n) ∧ (∀ n, 0 < w n) ∧ Tendsto (fun n ↦ Real.sqrt (t n) / w n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ w n / t n) atTop (𝓝 0) ∧ IsContCutoffProfile p

lemma isContTimeScalingTriplet_def (t w : ℕ → ℝ) (p : ℝ → ℝ) :
    IsContTimeScalingTriplet t w p = ((∀ n, 0 < t n) ∧ (∀ n, 0 < w n) ∧
      Tendsto (fun n ↦ Real.sqrt (t n) / w n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ w n / t n) atTop (𝓝 0) ∧ IsContCutoffProfile p) := rfl

@[simp, grind =]
lemma isContTimeScalingTriplet_iff {t w : ℕ → ℝ} {p : ℝ → ℝ} :
    IsContTimeScalingTriplet t w p ↔ (∀ n, 0 < t n) ∧ (∀ n, 0 < w n) ∧
      Tendsto (fun n ↦ Real.sqrt (t n) / w n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ w n / t n) atTop (𝓝 0) ∧ IsContCutoffProfile p := Iff.rfl

/-- Under `IsContTimeScalingTriplet t w p`, the mixing scale diverges: $t_n \to \infty$. -/
theorem IsContTimeScalingTriplet.tendsto_time_atTop {t w : ℕ → ℝ} {p : ℝ → ℝ}
    (h : IsContTimeScalingTriplet t w p) : Tendsto t atTop atTop := by
  obtain ⟨ht, hw, hsw, hwt, -⟩ := h
  have hprod : Tendsto (fun n ↦ (Real.sqrt (t n))⁻¹) atTop (𝓝 0) := by
    have hm := hsw.mul hwt; rw [mul_zero] at hm
    refine hm.congr fun n ↦ ?_
    have htsq : Real.sqrt (t n) * Real.sqrt (t n) = t n := Real.mul_self_sqrt (ht n).le
    have hspos := (Real.sqrt_pos.mpr (ht n)).ne'; have hwpos := (hw n).ne'
    calc Real.sqrt (t n) / w n * (w n / t n)
        = Real.sqrt (t n) / (Real.sqrt (t n) * Real.sqrt (t n)) := by rw [htsq]; field_simp
      _ = (Real.sqrt (t n))⁻¹ := by field_simp
  have hnhds : Tendsto (fun n ↦ (Real.sqrt (t n))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hprod,
      Eventually.of_forall fun n ↦ inv_pos.mpr (Real.sqrt_pos.mpr (ht n))⟩
  have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (t n)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun n ↦ inv_inv (Real.sqrt (t n))
  exact (hsqrt_top.atTop_mul_atTop₀ hsqrt_top).congr fun n ↦ Real.mul_self_sqrt (ht n).le

/-- Under `IsContTimeScalingTriplet t w p`, the window scale diverges: $w_n \to \infty$. -/
theorem IsContTimeScalingTriplet.tendsto_window_atTop {t w : ℕ → ℝ} {p : ℝ → ℝ}
    (h : IsContTimeScalingTriplet t w p) : Tendsto w atTop atTop := by
  have ht_top := h.tendsto_time_atTop
  obtain ⟨_, hw, hsw, _, -⟩ := h
  have hinv_zero : Tendsto (fun n ↦ (w n)⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsw
      (Eventually.of_forall fun n ↦ inv_nonneg.mpr (hw n).le) ?_
    filter_upwards [ht_top.eventually (eventually_ge_atTop 1)] with n hn
    have h1 : (1 : ℝ) ≤ Real.sqrt (t n) := by simpa using Real.sqrt_le_sqrt hn
    simpa [one_div] using div_le_div_of_nonneg_right h1 (hw n).le
  have hnhds : Tendsto (fun n ↦ (w n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hinv_zero, Eventually.of_forall fun n ↦ inv_pos.mpr (hw n)⟩
  exact (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun n ↦ inv_inv (w n)

/-- A family of continuous-time discrepancy profiles $d_n : \mathbb{R} \to \mathbb{R}$ admits
cutoff profile $(t_n, w_n, p) \in \mathrm{CTST}$ if $d_n(t_n + c w_n) \to p(c)$ for every
$c \in \mathbb{R}$. -/
def HasCTMCCutoffProfile (d : ℕ → ℝ → ℝ) (t w : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  IsContTimeScalingTriplet t w p ∧ ∀ c : ℝ, Tendsto (fun n ↦ d n (t n + c * w n)) atTop (𝓝 (p c))

lemma hasCTMCCutoffProfile_def (d : ℕ → ℝ → ℝ) (t w : ℕ → ℝ) (p : ℝ → ℝ) :
    HasCTMCCutoffProfile d t w p = (IsContTimeScalingTriplet t w p ∧
      ∀ c : ℝ, Tendsto (fun n ↦ d n (t n + c * w n)) atTop (𝓝 (p c))) := rfl

@[simp, grind =]
lemma hasCTMCCutoffProfile_iff {d : ℕ → ℝ → ℝ} {t w : ℕ → ℝ} {p : ℝ → ℝ} :
    HasCTMCCutoffProfile d t w p ↔ IsContTimeScalingTriplet t w p ∧
      ∀ c : ℝ, Tendsto (fun n ↦ d n (t n + c * w n)) atTop (𝓝 (p c)) := Iff.rfl

/-- Admitting a cutoff profile $(t_n, w_n, p) \in \mathrm{CTST}$ implies continuous-time cutoff
`ProbabilityTheory.HasContCutoff d t` whenever each $d_n$ is antitone on $[0, \infty)$ with values
in $[0, 1]$. -/
theorem HasCTMCCutoffProfile.hasContCutoff {d : ℕ → ℝ → ℝ} {t w : ℕ → ℝ} {p : ℝ → ℝ}
    (h : HasCTMCCutoffProfile d t w p) (hd_mem : ∀ n, ∀ s ≥ 0, d n s ∈ Set.Icc 0 1)
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0)) : HasContCutoff d t := by
  have ht_top := h.1.tendsto_time_atTop
  obtain ⟨⟨ht, hw, _, hwt, hp⟩, hlim⟩ := h
  rw [hasContCutoff_iff]
  refine ⟨ht_top, fun ε hε ↦ tendsto_order.mpr ⟨?_, ?_⟩,
    fun ε hε0 hε1 ↦ tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb; refine Eventually.of_forall fun n ↦ ?_
    exact hb.trans_le (hd_mem n _ (mul_nonneg (by linarith) (ht n).le)).1
  · intro b hb
    obtain ⟨c, hc_pos, hpc⟩ : ∃ c : ℝ, 0 < c ∧ p c < b := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hp.tendsto_atTop.eventually (gt_mem_nhds hb))
      exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hM _ (le_max_left _ _)⟩
    filter_upwards [hwt.eventually (gt_mem_nhds (div_pos hε hc_pos)),
      (hlim c).eventually (gt_mem_nhds hpc)] with n hwn hdn
    have hcw : c * w n < ε * t n := by
      have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (ht n)).mp hwn) hc_pos
      rwa [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne'] at this
    have hs0 : (0 : ℝ) ≤ t n + c * w n := add_nonneg (ht n).le (mul_nonneg hc_pos.le (hw n).le)
    have hs1 : t n + c * w n ≤ (1 + ε) * t n := by linarith
    exact (hd_anti n hs0 (hs0.trans hs1) hs1).trans_lt hdn
  · intro b hb
    obtain ⟨c, hc_pos, hpc⟩ : ∃ c : ℝ, 0 < c ∧ b < p (-c) := by
      obtain ⟨M, hM⟩ := eventually_atBot.mp (hp.tendsto_atBot.eventually (lt_mem_nhds hb))
      refine ⟨max (-M) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hM (-max (-M) 1) ?_⟩
      linarith [le_max_left (-M) 1]
    filter_upwards [hwt.eventually (gt_mem_nhds (div_pos hε0 hc_pos)),
      (hlim (-c)).eventually (lt_mem_nhds hpc)] with n hwn hdn
    have hcw : c * w n < ε * t n := by
      have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (ht n)).mp hwn) hc_pos
      rwa [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne'] at this
    have hs0 : (0 : ℝ) ≤ (1 - ε) * t n := mul_nonneg (by linarith) (ht n).le
    have hs1 : (1 - ε) * t n ≤ t n + (-c) * w n := by linarith
    exact hdn.trans_le (hd_anti n hs0 (hs0.trans hs1) hs1)
  · intro b hb; refine Eventually.of_forall fun n ↦ ?_
    exact (hd_mem n _ (mul_nonneg (by linarith) (ht n).le)).2.trans_lt hb

/-- Equivalence relation on scaling triplets: $(t_n, w_n, p) \sim (\tilde{t}_n, \tilde{w}_n,
\tilde{p})$ iff there exist $\alpha > 0$ and $\beta \in \mathbb{R}$ such that
$w_n / \tilde{w}_n \to \alpha$, $(t_n - \tilde{t}_n) / \tilde{w}_n \to \beta$, and
$\tilde{p}(c) = p((c - \beta) / \alpha)$ for all $c \in \mathbb{R}$. -/
def ScalingTripletEquiv (T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)) : Prop :=
  ∃ α > 0, ∃ β : ℝ, Tendsto (fun n ↦ T₁.2.1 n / T₂.2.1 n) atTop (𝓝 α) ∧
    Tendsto (fun n ↦ (T₁.1 n - T₂.1 n) / T₂.2.1 n) atTop (𝓝 β) ∧
    ∀ c : ℝ, T₂.2.2 c = T₁.2.2 ((c - β) / α)

lemma scalingTripletEquiv_def (T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)) :
    ScalingTripletEquiv T₁ T₂ = (∃ α > 0, ∃ β : ℝ,
      Tendsto (fun n ↦ T₁.2.1 n / T₂.2.1 n) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ (T₁.1 n - T₂.1 n) / T₂.2.1 n) atTop (𝓝 β) ∧
      ∀ c : ℝ, T₂.2.2 c = T₁.2.2 ((c - β) / α)) := rfl

@[simp, grind =]
lemma scalingTripletEquiv_iff {T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)} :
    ScalingTripletEquiv T₁ T₂ ↔ ∃ α > 0, ∃ β : ℝ,
      Tendsto (fun n ↦ T₁.2.1 n / T₂.2.1 n) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ (T₁.1 n - T₂.1 n) / T₂.2.1 n) atTop (𝓝 β) ∧
      ∀ c : ℝ, T₂.2.2 c = T₁.2.2 ((c - β) / α) := Iff.rfl

/-- Equivalence of `ScalingTripletEquiv` with the affine-argument formulation
$p_2(\alpha c + \beta) = p_1(c)$ for all $c \in \mathbb{R}$. -/
theorem scalingTripletEquiv_iff_mul_add {T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)} :
    ScalingTripletEquiv T₁ T₂ ↔ ∃ α > 0, ∃ β : ℝ,
      Tendsto (fun n ↦ T₁.2.1 n / T₂.2.1 n) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ (T₁.1 n - T₂.1 n) / T₂.2.1 n) atTop (𝓝 β) ∧
      ∀ c : ℝ, T₂.2.2 (α * c + β) = T₁.2.2 c := by
  rw [scalingTripletEquiv_iff]
  refine exists_congr fun α ↦ and_congr_right fun hα ↦ exists_congr fun β ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · rw [h (α * c + β), add_sub_cancel_right, mul_div_cancel_left₀ c hα.ne']
  · rw [← h ((c - β) / α), mul_div_cancel₀ _ hα.ne', sub_add_cancel]

/-- Reflexivity of `ScalingTripletEquiv` whenever the window sequence is strictly positive. -/
theorem scalingTripletEquiv_refl {T : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)} (hw : ∀ n, 0 < T.2.1 n) :
    ScalingTripletEquiv T T :=
  ⟨1, zero_lt_one, 0, tendsto_const_nhds.congr fun n ↦ (div_self (hw n).ne').symm,
    by simp [sub_self], fun c ↦ by simp⟩

/-- Symmetry of `ScalingTripletEquiv` whenever both window sequences are strictly positive. -/
theorem ScalingTripletEquiv.symm {T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)}
    (hw₁ : ∀ n, 0 < T₁.2.1 n) (hw₂ : ∀ n, 0 < T₂.2.1 n) (h : ScalingTripletEquiv T₁ T₂) :
    ScalingTripletEquiv T₂ T₁ := by
  obtain ⟨α, hα, β, hw_lim, ht_lim, hp_eq⟩ := h
  refine ⟨α⁻¹, inv_pos.mpr hα, -β / α, (hw_lim.inv₀ hα.ne').congr fun n ↦ inv_div _ _, ?_,
    fun u ↦ ?_⟩
  · have hm := (ht_lim.neg).mul (hw_lim.inv₀ hα.ne')
    rw [show -β * α⁻¹ = -β / α by ring] at hm
    refine hm.congr fun n ↦ ?_
    have h1 := (hw₁ n).ne'; have h2 := (hw₂ n).ne'
    field_simp; ring
  · have hα_ne := hα.ne'
    have harg : ((u - -β / α) / α⁻¹ - β) / α = u := by field_simp; ring
    rw [hp_eq ((u - -β / α) / α⁻¹), harg]

/-- Transitivity of `ScalingTripletEquiv` when the intermediate window sequence is positive. -/
theorem ScalingTripletEquiv.trans {T₁ T₂ T₃ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)}
    (hw₂ : ∀ n, 0 < T₂.2.1 n)
    (h₁₂ : ScalingTripletEquiv T₁ T₂) (h₂₃ : ScalingTripletEquiv T₂ T₃) :
    ScalingTripletEquiv T₁ T₃ := by
  obtain ⟨α₁, hα₁, β₁, hw₁₂, ht₁₂, hp₁₂⟩ := h₁₂
  obtain ⟨α₂, hα₂, β₂, hw₂₃, ht₂₃, hp₂₃⟩ := h₂₃
  refine ⟨α₁ * α₂, mul_pos hα₁ hα₂, β₁ * α₂ + β₂, ?_, ?_, fun c ↦ ?_⟩
  · refine (hw₁₂.mul hw₂₃).congr fun n ↦ ?_
    have h2 := (hw₂ n).ne'; field_simp
  · refine ((ht₁₂.mul hw₂₃).add ht₂₃).congr fun n ↦ ?_
    have h2 := (hw₂ n).ne'
    by_cases h3 : T₃.2.1 n = 0
    · simp [h3]
    · field_simp; ring
  · rw [hp₂₃ c, hp₁₂ ((c - β₂) / α₂)]
    refine congrArg T₁.2.2 ?_
    rw [div_sub' hα₂.ne', div_div]
    exact (div_eq_div_iff (mul_ne_zero hα₂.ne' hα₁.ne')
      (mul_ne_zero hα₁.ne' hα₂.ne')).mpr (by ring)

/-- `ScalingTripletEquiv` is an equivalence relation on the subtype of continuous-time scaling
triplets $\mathrm{CTST}$. -/
theorem equivalence_scalingTripletEquiv_on_ctst :
    Equivalence (fun T₁ T₂ : {T : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ) //
      IsContTimeScalingTriplet T.1 T.2.1 T.2.2} ↦ ScalingTripletEquiv T₁.1 T₂.1) :=
  ⟨fun T ↦ scalingTripletEquiv_refl T.2.2.1,
    fun {T₁ T₂} h ↦ h.symm T₁.2.2.1 T₂.2.2.1,
    fun {_ T₂ _} h₁₂ h₂₃ ↦ h₁₂.trans T₂.2.2.1 h₂₃⟩

private lemma eventually_nonneg_add_mul_window {t w : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hwt : Tendsto (fun n ↦ w n / t n) atTop (𝓝 0)) (y : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ t n + y * w n := by
  have hmul : Tendsto (fun n ↦ y * (w n / t n)) atTop (𝓝 0) := by simpa using hwt.const_mul y
  filter_upwards [hmul.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn
  have h1 : -t n < y * w n := by
    have := mul_lt_mul_of_pos_right hn (ht n)
    rwa [neg_one_mul, mul_assoc, div_mul_cancel₀ _ (ht n).ne'] at this
  linarith

private lemma exists_pos_apply_add_gt {f : ℝ → ℝ} (hf : Continuous f) {x b : ℝ}
    (hb : b < f x) : ∃ δ > 0, b < f (x + δ) := by
  obtain ⟨r, hr, hpr⟩ :=
    Metric.eventually_nhds_iff.mp ((hf.tendsto x).eventually (lt_mem_nhds hb))
  refine ⟨r / 2, half_pos hr, hpr ?_⟩
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; exact half_lt_self hr

private lemma exists_pos_apply_sub_lt {f : ℝ → ℝ} (hf : Continuous f) {x b : ℝ}
    (hb : f x < b) : ∃ δ > 0, f (x - δ) < b := by
  obtain ⟨r, hr, hpr⟩ :=
    Metric.eventually_nhds_iff.mp ((hf.tendsto x).eventually (gt_mem_nhds hb))
  refine ⟨r / 2, half_pos hr, hpr ?_⟩
  rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr

/-- Invariance of `HasCTMCCutoffProfile` under `ScalingTripletEquiv` for antitone profiles on
$[0, \infty)$. -/
theorem HasCTMCCutoffProfile.of_scalingTripletEquiv {d : ℕ → ℝ → ℝ}
    {t w t' w' : ℕ → ℝ} {p p' : ℝ → ℝ}
    (h : HasCTMCCutoffProfile d t w p) (ht' : IsContTimeScalingTriplet t' w' p')
    (heq : ScalingTripletEquiv (t, w, p) (t', w', p'))
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0)) :
    HasCTMCCutoffProfile d t' w' p' := by
  refine ⟨ht', fun c ↦ ?_⟩
  obtain ⟨⟨ht_pos, hw_pos, _, hwt, hp⟩, hlim⟩ := h
  obtain ⟨ht'_pos, hw'_pos, _, hw't', -⟩ := ht'
  obtain ⟨α, hα, β, hw_rat, ht_diff, hp'_eq⟩ := heq
  dsimp only at hw_rat ht_diff hp'_eq
  set u : ℝ := (c - β) / α
  rw [hp'_eq c]
  have hu_lim : Tendsto (fun n ↦ (t' n + c * w' n - t n) / w n) atTop (𝓝 u) := by
    have hm : Tendsto (fun n ↦ (c - (t n - t' n) / w' n) / (w n / w' n)) atTop (𝓝 u) :=
      Filter.Tendsto.div (tendsto_const_nhds.sub ht_diff) hw_rat hα.ne'
    refine hm.congr fun n ↦ ?_
    have hwn := (hw_pos n).ne'; have hw'n := (hw'_pos n).ne'
    field_simp; ring
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hp_gt⟩ := exists_pos_apply_add_gt hp.continuous hb
    filter_upwards [hu_lim.eventually (gt_mem_nhds (by linarith : u < u + δ)),
      eventually_nonneg_add_mul_window ht'_pos hw't' c,
      (hlim (u + δ)).eventually (lt_mem_nhds hp_gt)] with n hun hs0 hdn
    have hle : t' n + c * w' n ≤ t n + (u + δ) * w n := by
      linarith [(div_lt_iff₀ (hw_pos n)).mp hun]
    exact hdn.trans_le (hd_anti n hs0 (hs0.trans hle) hle)
  · obtain ⟨δ, hδ_pos, hp_lt⟩ := exists_pos_apply_sub_lt hp.continuous hb
    filter_upwards [hu_lim.eventually (lt_mem_nhds (by linarith : u - δ < u)),
      eventually_nonneg_add_mul_window ht_pos hwt (u - δ),
      (hlim (u - δ)).eventually (gt_mem_nhds hp_lt)] with n hun hs0 hdn
    have hle : t n + (u - δ) * w n ≤ t' n + c * w' n := by
      linarith [(lt_div_iff₀ (hw_pos n)).mp hun]
    exact (hd_anti n hs0 (hs0.trans hle) hle).trans_lt hdn

private lemma eventually_scaled_lt_of_lt {d : ℕ → ℝ → ℝ} {t₁ w₁ t₂ w₂ : ℕ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (h₁ : HasCTMCCutoffProfile d t₁ w₁ p₁) (h₂ : HasCTMCCutoffProfile d t₂ w₂ p₂)
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0)) {c y : ℝ} (hlt : p₂ y < p₁ c) :
    ∀ᶠ n in atTop, (t₁ n + c * w₁ n - t₂ n) / w₂ n < y := by
  set μ : ℝ := (p₂ y + p₁ c) / 2
  filter_upwards [eventually_nonneg_add_mul_window h₁.1.1 h₁.1.2.2.2.1 c,
    eventually_nonneg_add_mul_window h₂.1.1 h₂.1.2.2.2.1 y,
    (h₁.2 c).eventually (lt_mem_nhds (by dsimp [μ]; linarith : μ < p₁ c)),
    (h₂.2 y).eventually (gt_mem_nhds (by dsimp [μ]; linarith : p₂ y < μ))] with n hs₁ hs₂ hd₁ hd₂
  by_contra hge
  have hle : t₂ n + y * w₂ n ≤ t₁ n + c * w₁ n := by
    linarith [(le_div_iff₀ (h₂.1.2.1 n)).mp (not_lt.mp hge)]
  linarith [hd_anti n hs₂ hs₁ hle]

private lemma eventually_lt_scaled_of_lt {d : ℕ → ℝ → ℝ} {t₁ w₁ t₂ w₂ : ℕ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (h₁ : HasCTMCCutoffProfile d t₁ w₁ p₁) (h₂ : HasCTMCCutoffProfile d t₂ w₂ p₂)
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0)) {c y : ℝ} (hlt : p₁ c < p₂ y) :
    ∀ᶠ n in atTop, y < (t₁ n + c * w₁ n - t₂ n) / w₂ n := by
  filter_upwards [eventually_scaled_lt_of_lt h₂ h₁ hd_anti hlt] with n hn
  have h1 : t₂ n + y * w₂ n - t₁ n < c * w₁ n := (div_lt_iff₀ (h₁.1.2.1 n)).mp hn
  exact (lt_div_iff₀ (h₂.1.2.1 n)).mpr (by linarith)

private lemma IsContCutoffProfile.exists_eq {p : ℝ → ℝ} (hp : IsContCutoffProfile p)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ∃ c : ℝ, p c = q := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hp.tendsto_atBot.eventually (lt_mem_nhds hq1))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hp.tendsto_atTop.eventually (gt_mem_nhds hq0))
  have hLR : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' hLR hp.continuous.continuousOn
    ⟨(hb _ (le_max_right a b)).le, (ha _ (min_le_left a b)).le⟩
  exact ⟨c, hc⟩

private lemma eventually_ratio_and_shift_le {d : ℕ → ℝ → ℝ} {t₁ w₁ t₂ w₂ : ℕ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (h₁ : HasCTMCCutoffProfile d t₁ w₁ p₁) (h₂ : HasCTMCCutoffProfile d t₂ w₂ p₂)
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0)) :
    ∃ M > 0, ∃ K > 0, ∀ᶠ n in atTop, w₁ n / w₂ n ≤ M ∧ |(t₁ n - t₂ n) / w₂ n| ≤ K := by
  have hp₁ := h₁.1.2.2.2.2; have hp₂ := h₂.1.2.2.2.2
  obtain ⟨a₁, ha₁⟩ := hp₁.exists_eq (q := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨a₂, ha₂⟩ := hp₁.exists_eq (q := 1 / 4) (by norm_num) (by norm_num)
  have ha_lt : a₁ < a₂ := by by_contra hge; linarith [hp₁.antitone (not_lt.mp hge)]
  obtain ⟨y₁, hy₁⟩ := eventually_atBot.mp
    (hp₂.tendsto_atBot.eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1)))
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.mp
    (hp₂.tendsto_atTop.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  have hy_lt : y₁ < y₂ := by
    by_contra hge; linarith [hp₂.antitone (not_lt.mp hge), hy₁ y₁ le_rfl, hy₂ y₂ le_rfl]
  set M : ℝ := (y₂ - y₁) / (a₂ - a₁)
  have hM_pos : 0 < M := div_pos (sub_pos.mpr hy_lt) (sub_pos.mpr ha_lt)
  set K : ℝ := max |y₁| |y₂| + |a₁| * M + 1
  refine ⟨M, hM_pos, K, by positivity, ?_⟩
  filter_upwards [eventually_lt_scaled_of_lt h₁ h₂ hd_anti
      (by linarith [hy₁ y₁ le_rfl] : p₁ a₁ < p₂ y₁),
    eventually_scaled_lt_of_lt h₁ h₂ hd_anti (by linarith [hy₂ y₂ le_rfl] : p₂ y₂ < p₁ a₁),
    eventually_scaled_lt_of_lt h₁ h₂ hd_anti (by linarith [hy₂ y₂ le_rfl] : p₂ y₂ < p₁ a₂)]
    with n hlo₁ hhi₁ hhi₂
  set r : ℝ := w₁ n / w₂ n; set s : ℝ := (t₁ n - t₂ n) / w₂ n
  have hr_pos : 0 < r := div_pos (h₁.1.2.1 n) (h₂.1.2.1 n)
  have hv (a : ℝ) : (t₁ n + a * w₁ n - t₂ n) / w₂ n = a * r + s := by
    dsimp [r, s]; have := (h₂.1.2.1 n).ne'; field_simp; ring
  rw [hv a₁] at hlo₁ hhi₁; rw [hv a₂] at hhi₂
  have hr_le : r ≤ M := (le_div_iff₀ (sub_pos.mpr ha_lt)).mpr (by linarith)
  refine ⟨hr_le, ?_⟩
  have habs_v : |a₁ * r + s| ≤ max |y₁| |y₂| := abs_le.mpr
    ⟨by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|],
     by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|]⟩
  have habs_ar : |a₁ * r| ≤ |a₁| * M := by
    rw [abs_mul, abs_of_pos hr_pos]; exact mul_le_mul_of_nonneg_left hr_le (abs_nonneg a₁)
  have hs_tri : |s| ≤ |a₁ * r + s| + |a₁ * r| := by
    simpa [add_comm, sub_eq_add_neg] using abs_sub (a₁ * r + s) (a₁ * r)
  dsimp [K]; linarith

private lemma apply_mul_add_eq_of_tendsto_subseq {d : ℕ → ℝ → ℝ}
    {t₁ w₁ t₂ w₂ : ℕ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (h₁ : HasCTMCCutoffProfile d t₁ w₁ p₁) (h₂ : HasCTMCCutoffProfile d t₂ w₂ p₂)
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {α β : ℝ}
    (hr : Tendsto (fun k ↦ w₁ (φ k) / w₂ (φ k)) atTop (𝓝 α))
    (hs : Tendsto (fun k ↦ (t₁ (φ k) - t₂ (φ k)) / w₂ (φ k)) atTop (𝓝 β)) (c : ℝ) :
    p₂ (α * c + β) = p₁ c := by
  have hp₂_cont : Continuous p₂ := h₂.1.2.2.2.2.continuous
  have hv_lim : Tendsto (fun k ↦ (t₁ (φ k) + c * w₁ (φ k) - t₂ (φ k)) / w₂ (φ k))
      atTop (𝓝 (α * c + β)) := by
    have hm := (hr.const_mul c).add hs; rw [mul_comm c α] at hm
    refine hm.congr fun k ↦ ?_
    have hw₂_ne := (h₂.1.2.1 (φ k)).ne'; field_simp; ring
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨δ, hδ, hp_gt⟩ := exists_pos_apply_add_gt hp₂_cont hlt
    have hev := hφ.tendsto_atTop.eventually (eventually_lt_scaled_of_lt h₁ h₂ hd_anti hp_gt)
    linarith [ge_of_tendsto hv_lim (hev.mono fun _ hk ↦ hk.le)]
  · by_contra! hlt
    obtain ⟨δ, hδ, hp_lt⟩ := exists_pos_apply_sub_lt hp₂_cont hlt
    have hev := hφ.tendsto_atTop.eventually (eventually_scaled_lt_of_lt h₁ h₂ hd_anti hp_lt)
    linarith [le_of_tendsto hv_lim (hev.mono fun _ hk ↦ hk.le)]

private lemma not_isContCutoffProfile_of_contraction {p : ℝ → ℝ} (hp : IsContCutoffProfile p)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hinv : ∀ x, p (γ * x + δ) = p x) : False := by
  set x₀ : ℝ := δ / (1 - γ)
  have hx₀ : γ * x₀ + δ = x₀ := by
    have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'; dsimp [x₀]; field_simp; ring
  have hiter (x : ℝ) (k : ℕ) : p (x₀ + γ ^ k * (x - x₀)) = p x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : x₀ + γ ^ (k + 1) * (x - x₀) = γ * (x₀ + γ ^ k * (x - x₀)) + δ := by
        calc x₀ + γ ^ (k + 1) * (x - x₀)
            = x₀ + γ * (γ ^ k * (x - x₀)) := by rw [pow_succ', mul_assoc]
          _ = (γ * x₀ + δ) + γ * (γ ^ k * (x - x₀)) := by rw [hx₀]
          _ = γ * (x₀ + γ ^ k * (x - x₀)) + δ := by ring
      rw [hstep, hinv, ih]
  have hconst (x : ℝ) : p x = p x₀ := by
    have hlim_arg : Tendsto (fun k : ℕ ↦ x₀ + γ ^ k * (x - x₀)) atTop (𝓝 x₀) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const (x - x₀))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hiter x k).symm)
      ((hp.continuous.tendsto x₀).comp hlim_arg)
  have h0 : p x₀ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun x ↦ (hconst x).symm) hp.tendsto_atTop
  have h1 : p x₀ = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun x ↦ (hconst x).symm) hp.tendsto_atBot
  linarith

private lemma eq_of_isContCutoffProfile_comp_affine {p₁ p₂ : ℝ → ℝ}
    (hp₂ : IsContCutoffProfile p₂) {α β α' β' : ℝ} (hα : 0 < α) (hα' : 0 < α')
    (h : ∀ c, p₂ (α * c + β) = p₁ c) (h' : ∀ c, p₂ (α' * c + β') = p₁ c) :
    α = α' ∧ β = β' := by
  set γ : ℝ := α' / α; set δ : ℝ := β' - γ * β
  have hγ_pos : 0 < γ := div_pos hα' hα
  have hinv (x : ℝ) : p₂ (γ * x + δ) = p₂ x := by
    have hα_ne := hα.ne'
    have h1 : γ * x + δ = α' * ((x - β) / α) + β' := by dsimp [γ, δ]; field_simp; ring
    have h2 : α * ((x - β) / α) + β = x := by field_simp; ring
    rw [h1, h', ← h ((x - β) / α), h2]
  have hγ_eq : γ = 1 := by
    rcases lt_trichotomy γ 1 with hlt | heq | hgt
    · exact False.elim (not_isContCutoffProfile_of_contraction hp₂ hγ_pos hlt hinv)
    · exact heq
    · refine False.elim (not_isContCutoffProfile_of_contraction hp₂
        (inv_pos.mpr hγ_pos) (inv_lt_one_of_one_lt₀ hgt) (δ := -δ / γ) fun y ↦ ?_)
      have hγ_ne := hγ_pos.ne'
      have harg : γ * (γ⁻¹ * y + -δ / γ) + δ = y := by field_simp; ring
      rw [← hinv (γ⁻¹ * y + -δ / γ), harg]
  refine ⟨((div_eq_one_iff_eq hα.ne').mp hγ_eq).symm, ?_⟩
  have hshift (x : ℝ) : p₂ (x + δ) = p₂ x := by simpa [hγ_eq] using hinv x
  by_contra hβ_ne
  have hδ_ne : δ ≠ 0 := by dsimp [δ]; rw [hγ_eq, one_mul]; exact sub_ne_zero.mpr (Ne.symm hβ_ne)
  set η : ℝ := |δ|
  have hη_pos : 0 < η := abs_pos.mpr hδ_ne
  have hη_shift (x : ℝ) : p₂ (x + η) = p₂ x := by
    dsimp [η]
    rcases le_or_gt 0 δ with h0 | h0
    · rw [abs_of_nonneg h0, hshift]
    · rw [abs_of_neg h0, ← sub_eq_add_neg]
      simpa only [sub_add_cancel] using (hshift (x - δ)).symm
  have hpos_iter (k : ℕ) : p₂ ((k : ℝ) * η) = p₂ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) * η = (k : ℝ) * η + η by push_cast; ring, hη_shift, ih]
  have hneg_iter (k : ℕ) : p₂ (-((k : ℝ) * η)) = p₂ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← hη_shift (-(((k + 1 : ℕ) : ℝ) * η)),
        show -(((k + 1 : ℕ) : ℝ) * η) + η = -((k : ℝ) * η) by push_cast; ring, ih]
  have htop_seq : Tendsto (fun k : ℕ ↦ (k : ℝ) * η) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hη_pos
  have hbot_seq : Tendsto (fun k : ℕ ↦ -((k : ℝ) * η)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp htop_seq
  have h0 : p₂ 0 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k ↦ (hpos_iter k).symm) (hp₂.tendsto_atTop.comp htop_seq)
  have h1 : p₂ 0 = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k ↦ (hneg_iter k).symm) (hp₂.tendsto_atBot.comp hbot_seq)
  linarith

private lemma tendsto_of_isCompact_of_subseq_unique {z : ℕ → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hev : ∀ᶠ n in atTop, z n ∈ S) {L : ℝ × ℝ}
    (huniq : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ L' ∈ S, Tendsto (z ∘ φ) atTop (𝓝 L') → L' = L) :
    Tendsto z atTop (𝓝 L) := by
  rw [(nhds_basis_opens L).tendsto_right_iff]
  rintro U ⟨hLU, hU⟩
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, z n ∈ S \ U :=
    ((Filter.not_eventually.mp hnot).and_eventually hev).mono fun _ ⟨hnU, hnS⟩ ↦ ⟨hnS, hnU⟩
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨L', hL'_mem, χ, hχ_mono, hlim⟩ := (hS.diff hU).tendsto_subseq hφ_mem
  exact hL'_mem.2 (huniq (φ ∘ χ) (hφ_mono.comp hχ_mono) L' hL'_mem.1 hlim ▸ hLU)

/-- **Uniqueness of continuous-time cutoff profiles up to scaling-triplet equivalence**: if a
family of discrepancy profiles $d_n$, antitone on $[0, \infty)$, admits continuous-time cutoff
profiles $(t_{1,n}, w_{1,n}, p_1)$ and $(t_{2,n}, w_{2,n}, p_2)$, then
$(t_{1,n}, w_{1,n}, p_1)$ and $(t_{2,n}, w_{2,n}, p_2)$ are equivalent scaling triplets. -/
theorem HasCTMCCutoffProfile.scalingTripletEquiv {d : ℕ → ℝ → ℝ}
    {t₁ w₁ t₂ w₂ : ℕ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (h₁ : HasCTMCCutoffProfile d t₁ w₁ p₁) (h₂ : HasCTMCCutoffProfile d t₂ w₂ p₂)
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0)) :
    ScalingTripletEquiv (t₁, w₁, p₁) (t₂, w₂, p₂) := by
  obtain ⟨M₁, _, K₁, _, hb₁⟩ := eventually_ratio_and_shift_le h₁ h₂ hd_anti
  obtain ⟨M₂, hM₂, _, _, hb₂⟩ := eventually_ratio_and_shift_le h₂ h₁ hd_anti
  set S : Set (ℝ × ℝ) := Set.Icc M₂⁻¹ M₁ ×ˢ Set.Icc (-K₁) K₁
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let z : ℕ → ℝ × ℝ := fun n ↦ (w₁ n / w₂ n, (t₁ n - t₂ n) / w₂ n)
  have hz_mem : ∀ᶠ n in atTop, z n ∈ S := by
    filter_upwards [hb₁, hb₂] with n ⟨hr₁, hs₁⟩ ⟨hr₂, _⟩
    have hr_lo : M₂⁻¹ ≤ w₁ n / w₂ n := by
      rwa [inv_le_comm₀ hM₂ (div_pos (h₁.1.2.1 n) (h₂.1.2.1 n)), inv_div]
    exact ⟨⟨hr_lo, hr₁⟩, abs_le.mp hs₁⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hz_mem
  have hshift_mono : StrictMono (fun k : ℕ ↦ k + N₀) := fun _ _ hab ↦ Nat.add_lt_add_right hab N₀
  obtain ⟨⟨α, β⟩, hαβ_mem, ψ, hψ_mono, hψ_lim⟩ := hS_compact.tendsto_subseq
    (x := fun k ↦ z (k + N₀)) (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left _ _))
  have hα_pos : 0 < α := (inv_pos.mpr hM₂).trans_le hαβ_mem.1.1
  have hp_eq (c : ℝ) : p₂ (α * c + β) = p₁ c :=
    apply_mul_add_eq_of_tendsto_subseq h₁ h₂ hd_anti (hshift_mono.comp hψ_mono)
      ((continuous_fst.tendsto _).comp hψ_lim) ((continuous_snd.tendsto _).comp hψ_lim) c
  have hz_lim : Tendsto z atTop (𝓝 (α, β)) := by
    refine tendsto_of_isCompact_of_subseq_unique hS_compact hz_mem ?_
    rintro φ hφ ⟨α', β'⟩ hmem' hlim'
    have hα'_pos : 0 < α' := (inv_pos.mpr hM₂).trans_le hmem'.1.1
    have hp'_eq (c : ℝ) : p₂ (α' * c + β') = p₁ c :=
      apply_mul_add_eq_of_tendsto_subseq h₁ h₂ hd_anti hφ
        ((continuous_fst.tendsto _).comp hlim') ((continuous_snd.tendsto _).comp hlim') c
    obtain ⟨rfl, rfl⟩ :=
      eq_of_isContCutoffProfile_comp_affine h₂.1.2.2.2.2 hα_pos hα'_pos hp_eq hp'_eq
    rfl
  rw [scalingTripletEquiv_iff_mul_add]
  exact ⟨α, hα_pos, β, (continuous_fst.tendsto _).comp hz_lim,
    (continuous_snd.tendsto _).comp hz_lim, hp_eq⟩

/-- The discontinuous **step cutoff profile** $\mathbf{1}_{(-\infty, 0)}(c)$, equal to $1$ for
$c < 0$ and $0$ for $c \ge 0$. -/
noncomputable def stepCutoffProfile (c : ℝ) : ℝ := if c < 0 then 1 else 0

lemma stepCutoffProfile_def : stepCutoffProfile = fun c : ℝ ↦ if c < 0 then 1 else 0 := rfl

@[simp, grind =]
lemma stepCutoffProfile_apply (c : ℝ) : stepCutoffProfile c = if c < 0 then 1 else 0 := rfl

/-- `stepCutoffProfile` is a valid cutoff profile in $\mathcal{C}$. -/
theorem isCutoffProfile_stepCutoffProfile : IsCutoffProfile stepCutoffProfile := by
  rw [isCutoffProfile_iff]
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_, ?_, ?_⟩
  · simp only [stepCutoffProfile_apply]; split_ifs with ha hb hb <;> linarith
  · simp only [stepCutoffProfile_apply, Set.mem_Icc]
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with c hc; simp [stepCutoffProfile_apply, hc]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    simp [stepCutoffProfile_apply, not_lt.mpr hc]

/-- `stepCutoffProfile` is discontinuous on $\mathbb{R}$. -/
theorem not_continuous_stepCutoffProfile : ¬ Continuous stepCutoffProfile := by
  intro hcont
  have hpos : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hpos).congr fun _ ↦ rfl
  have hseq : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hinv.neg
  have hlim : Tendsto (fun n : ℕ ↦ stepCutoffProfile (-(((n : ℝ) + 1)⁻¹))) atTop
      (𝓝 (stepCutoffProfile 0)) := (hcont.tendsto 0).comp hseq
  have h0 : stepCutoffProfile 0 = 0 := by simp
  have h1 : Tendsto (fun n : ℕ ↦ stepCutoffProfile (-(((n : ℝ) + 1)⁻¹))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hneg : -(((n : ℝ) + 1)⁻¹) < 0 := neg_neg_of_pos (inv_pos.mpr (by positivity))
    simp [stepCutoffProfile_apply, hneg]
  rw [h0] at hlim
  exact one_ne_zero (tendsto_nhds_unique h1 hlim)

/-- Intended-domain non-vacuity witness: $t_n = n + 1$, $w_n = 1$, and `stepCutoffProfile` form a
valid discrete-time scaling triplet in $\mathrm{DTST}$ with a discontinuous cutoff profile. -/
theorem isDiscTimeScalingTriplet_stepCutoffProfile :
    IsDiscTimeScalingTriplet (fun n : ℕ ↦ n + 1) (fun _ : ℕ ↦ 1) stepCutoffProfile := by
  rw [isDiscTimeScalingTriplet_iff]
  refine ⟨fun n ↦ Nat.succ_le_succ (Nat.zero_le n), fun _ ↦ zero_lt_one, ?_,
    isCutoffProfile_stepCutoffProfile⟩
  have htop : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).congr fun n ↦ by push_cast; rfl
  exact (tendsto_inv_atTop_zero.comp htop).congr fun n ↦ by simp [one_div]

/-- The standard **logistic cutoff profile** $p(c) = (1 + e^c)^{-1}$. -/
noncomputable def logisticCutoffProfile (c : ℝ) : ℝ := (1 + Real.exp c)⁻¹

lemma logisticCutoffProfile_def : logisticCutoffProfile = fun c : ℝ ↦ (1 + Real.exp c)⁻¹ := rfl

@[simp, grind =]
lemma logisticCutoffProfile_apply (c : ℝ) : logisticCutoffProfile c = (1 + Real.exp c)⁻¹ := rfl

/-- `logisticCutoffProfile` is a continuous cutoff profile. -/
theorem isContCutoffProfile_logisticCutoffProfile :
    IsContCutoffProfile logisticCutoffProfile := by
  rw [isContCutoffProfile_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).add Real.continuous_exp).inv₀
       fun c ↦ by dsimp; linarith [Real.exp_pos c]
  · intro a b hab; simp only [logisticCutoffProfile_apply]
    exact inv_anti₀ (by linarith [Real.exp_pos a]) (add_le_add_right (Real.exp_le_exp.mpr hab) 1)
  · intro c; simp only [logisticCutoffProfile_apply, Set.mem_Icc]
    exact ⟨inv_nonneg.mpr (by linarith [Real.exp_pos c]),
      inv_le_one_of_one_le₀ (by linarith [Real.exp_pos c])⟩
  · have h1 : Tendsto (fun c : ℝ ↦ 1 + Real.exp c) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add Real.tendsto_exp_atBot
    rw [add_zero] at h1
    simpa only [inv_one, logisticCutoffProfile_def] using h1.inv₀ one_ne_zero
  · have h1 : Tendsto (fun c : ℝ ↦ 1 + Real.exp c) atTop atTop :=
      tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr fun _ ↦ rfl

/-- Intended-domain non-vacuity witness: $t_n = n + 1$, $w_n = (n + 1)^{3/4}$, and
`logisticCutoffProfile` form a valid continuous-time scaling triplet in $\mathrm{CTST}$. -/
theorem isContTimeScalingTriplet_logisticCutoffProfile :
    IsContTimeScalingTriplet (fun n : ℕ ↦ (n : ℝ) + 1)
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (3 / 4 : ℝ)) logisticCutoffProfile := by
  rw [isContTimeScalingTriplet_iff]
  have hx_pos (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hx_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hx_top).congr fun n ↦ by
      dsimp; norm_num
  refine ⟨hx_pos, fun n ↦ Real.rpow_pos_of_pos (hx_pos n) _, ?_, ?_,
    isContCutoffProfile_logisticCutoffProfile⟩
  · refine hrpow.congr fun n ↦ ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (hx_pos n)]
    norm_num
  · refine hrpow.congr fun n ↦ ?_
    calc ((n : ℝ) + 1) ^ (-1 / 4 : ℝ)
        = ((n : ℝ) + 1) ^ ((3 / 4 : ℝ) - 1) := by norm_num
      _ = ((n : ℝ) + 1) ^ (3 / 4 : ℝ) / ((n : ℝ) + 1) := by
          rw [Real.rpow_sub (hx_pos n), Real.rpow_one]

/-- Unrepaired positive-shift relation on scaling triplets requiring both $\alpha > 0$ and
$\beta > 0$ in $w_{1,n} / w_{2,n} \to \alpha$, $(t_{1,n} - t_{2,n}) / w_{2,n} \to \beta$, and
$p_2(\alpha c + \beta) = p_1(c)$. -/
def ScalingTripletEquivPosShift (T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)) : Prop :=
  ∃ α > 0, ∃ β > 0,
    Tendsto (fun n ↦ T₁.2.1 n / T₂.2.1 n) atTop (𝓝 α) ∧
    Tendsto (fun n ↦ (T₁.1 n - T₂.1 n) / T₂.2.1 n) atTop (𝓝 β) ∧
    ∀ c : ℝ, T₂.2.2 (α * c + β) = T₁.2.2 c

/-- Definitional unfolding of `ScalingTripletEquivPosShift`. -/
lemma scalingTripletEquivPosShift_def (T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)) :
    ScalingTripletEquivPosShift T₁ T₂ = (∃ α > 0, ∃ β > 0,
      Tendsto (fun n ↦ T₁.2.1 n / T₂.2.1 n) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ (T₁.1 n - T₂.1 n) / T₂.2.1 n) atTop (𝓝 β) ∧
      ∀ c : ℝ, T₂.2.2 (α * c + β) = T₁.2.2 c) := rfl

/-- Characterization equivalence for `ScalingTripletEquivPosShift`. -/
@[simp, grind =]
lemma scalingTripletEquivPosShift_iff {T₁ T₂ : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)} :
    ScalingTripletEquivPosShift T₁ T₂ ↔ ∃ α > 0, ∃ β > 0,
      Tendsto (fun n ↦ T₁.2.1 n / T₂.2.1 n) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ (T₁.1 n - T₂.1 n) / T₂.2.1 n) atTop (𝓝 β) ∧
      ∀ c : ℝ, T₂.2.2 (α * c + β) = T₁.2.2 c := Iff.rfl

/-- Irreflexivity of `ScalingTripletEquivPosShift`: for any scaling triplet
$T = (t_n, w_n, p)$, $(t_n - t_n) / w_n = 0 \to 0$, contradicting $\beta > 0$. -/
theorem not_scalingTripletEquivPosShift_self {T : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ)} :
    ¬ ScalingTripletEquivPosShift T T := by
  rintro ⟨_, _, β, hβ, _, ht, _⟩
  have h0 : Tendsto (fun n ↦ (T.1 n - T.1 n) / T.2.1 n) atTop (𝓝 0) := by simp [sub_self]
  exact hβ.ne' (tendsto_nhds_unique ht h0)

/-- Erratum disproof: restricting the shift parameter to $\beta \in \mathbb{R}_+^*$ fails to
define an equivalence relation on the subtype $\mathrm{CTST}$ of continuous-time scaling
triplets. -/
theorem not_equivalence_scalingTripletEquivPosShift_on_ctst :
    ¬ Equivalence (fun T₁ T₂ : {T : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ) //
      IsContTimeScalingTriplet T.1 T.2.1 T.2.2} ↦ ScalingTripletEquivPosShift T₁.1 T₂.1) := by
  intro heq
  let T₀ : {T : (ℕ → ℝ) × (ℕ → ℝ) × (ℝ → ℝ) // IsContTimeScalingTriplet T.1 T.2.1 T.2.2} :=
    ⟨((fun n : ℕ ↦ (n : ℝ) + 1), (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (3 / 4 : ℝ)),
      logisticCutoffProfile), isContTimeScalingTriplet_logisticCutoffProfile⟩
  exact not_scalingTripletEquivPosShift_self (heq.refl T₀)

end CutoffAndScaling

/-! ### 2. Ergodic CTMC generators, rate-1 chain uniformization, and Poisson concentration -/

section ErgodicAndRateOne

open Matrix

section ErgodicGenerator

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- A finite matrix $Q$ is an **irreducible generator** if its canonical positive-rate uniformized
chain $I + (\Lambda(Q) + 1)^{-1} Q$ is irreducible. -/
def IsIrreducibleGenerator (Q : Matrix S S ℝ) : Prop :=
  (Q.uniformizedChain (Q.maxDepartureRate + 1)).IsIrreducible

lemma isIrreducibleGenerator_def (Q : Matrix S S ℝ) :
    IsIrreducibleGenerator Q = (Q.uniformizedChain (Q.maxDepartureRate + 1)).IsIrreducible := rfl

@[simp, grind =]
lemma isIrreducibleGenerator_iff {Q : Matrix S S ℝ} :
    IsIrreducibleGenerator Q ↔ (Q.uniformizedChain (Q.maxDepartureRate + 1)).IsIrreducible :=
  Iff.rfl

/-- A finite matrix $Q$ is an **ergodic CTMC generator** if it is a Markov generator and its
canonical uniformized chain is irreducible. -/
def IsErgodicGenerator (Q : Matrix S S ℝ) : Prop :=
  Q.IsMarkovGenerator ∧ IsIrreducibleGenerator Q

lemma isErgodicGenerator_def (Q : Matrix S S ℝ) :
    IsErgodicGenerator Q = (Q.IsMarkovGenerator ∧ IsIrreducibleGenerator Q) := rfl

@[simp, grind =]
lemma isErgodicGenerator_iff {Q : Matrix S S ℝ} :
    IsErgodicGenerator Q ↔ Q.IsMarkovGenerator ∧ IsIrreducibleGenerator Q := Iff.rfl

omit [Nonempty S] in
private lemma pow_entry_le_of_smul_le {A B : Matrix S S ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, c * A i j ≤ B i j) :
    ∀ k i j, c ^ k * (A ^ k) i j ≤ (B ^ k) i j
  | 0, i, j => by simp
  | k + 1, i, j => by
    have hAk : ∀ x y, 0 ≤ (A ^ k) x y := pow_apply_nonneg hA k
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    calc c ^ k * c * ((A ^ k) i l * A l j)
        = (c ^ k * (A ^ k) i l) * (c * A l j) := by ring
      _ ≤ (B ^ k) i l * B l j :=
          mul_le_mul (pow_entry_le_of_smul_le hc hA hle k i l) (hle l j)
            (mul_nonneg hc (hA l j)) ((mul_nonneg (pow_nonneg hc k) (hAk i l)).trans
              (pow_entry_le_of_smul_le hc hA hle k i l))

/-- For an ergodic generator $Q$, the uniformized chain at rate $\Lambda(Q) + 1$ is primitive
because its diagonal is uniformly bounded below by $(\Lambda(Q) + 1)^{-1} > 0$. -/
theorem IsErgodicGenerator.isPrimitive_uniformizedChain {Q : Matrix S S ℝ}
    (hQ : IsErgodicGenerator Q) :
    (Q.uniformizedChain (Q.maxDepartureRate + 1)).IsPrimitive := by
  obtain ⟨hGen, hIrr⟩ := hQ
  rw [isIrreducibleGenerator_iff] at hIrr
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛ_ge : 1 ≤ Λ := by linarith [maxDepartureRate_nonneg hGen.isMetzler]
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge
  set M : Matrix S S ℝ := Q.uniformizedChain Λ
  have hM_stoch : ProbabilityTheory.IsStochasticMatrix M :=
    isStochasticMatrix_uniformizedChain hGen hΛ_pos
      (fun i ↦ (departureRate_le_maxDepartureRate Q i).trans (by linarith))
  have h1M_prim : (1 + M).IsPrimitive := hIrr.isPrimitive_one_add
  obtain ⟨k, hk_pos, hk⟩ := h1M_prim.exists_pos_pow
  set c : ℝ := (2 * Λ)⁻¹
  have hc_pos : 0 < c := by positivity
  have hdom (i j : S) : c * (1 + M) i j ≤ M i j := by
    by_cases hij : i = j
    · subst hij
      have hMi : Λ⁻¹ ≤ M i i := by
        have hdiag : M i i = 1 - Q.departureRate i / Λ := by
          dsimp only [M]; rw [uniformizedChain_diag, hGen.diag_eq_neg_departureRate i]; ring
        have h2 : (Q.departureRate i + 1) / Λ ≤ 1 :=
          (div_le_one hΛ_pos).mpr (by dsimp [Λ]; linarith [departureRate_le_maxDepartureRate Q i])
        rw [add_div, one_div] at h2; linarith
      have hMle1 : M i i ≤ 1 := (single_le_sum (fun j _ ↦ hM_stoch.nonneg i j)
        (mem_univ i)).trans_eq (hM_stoch.row_sum i)
      have h1Mi : (1 + M) i i ≤ 2 := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq]; linarith
      calc c * (1 + M) i i ≤ c * 2 := mul_le_mul_of_nonneg_left h1Mi hc_pos.le
        _ = Λ⁻¹ := by dsimp only [c]; field_simp
        _ ≤ M i i := hMi
    · have h0 : (1 : Matrix S S ℝ) i j = 0 := Matrix.one_apply_ne hij
      have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      simp only [Matrix.add_apply, h0, zero_add]
      simpa using mul_le_mul_of_nonneg_right hc1 (hM_stoch.nonneg i j)
  refine ⟨hM_stoch.nonneg, k, hk_pos, fun i j ↦ ?_⟩
  exact (mul_pos (pow_pos hc_pos k) (hk i j)).trans_le
    (pow_entry_le_of_smul_le hc_pos.le h1M_prim.nonneg hdom k i j)

/-- Every finite ergodic CTMC generator admits a unique stationary probability distribution
$\pi$ satisfying $\pi Q = 0$. -/
theorem IsErgodicGenerator.existsUnique_stationary_probDist {Q : Matrix S S ℝ}
    (hQ : IsErgodicGenerator Q) :
    ∃! π : S → ℝ, ProbabilityTheory.IsProbDist π ∧ π ᵥ* Q = 0 := by
  obtain ⟨hGen, hIrr⟩ := hQ
  rw [isIrreducibleGenerator_iff] at hIrr
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛ_pos : 0 < Λ := by linarith [maxDepartureRate_nonneg hGen.isMetzler]
  set M : Matrix S S ℝ := Q.uniformizedChain Λ
  have hM_stoch : ProbabilityTheory.IsStochasticMatrix M :=
    isStochasticMatrix_uniformizedChain hGen hΛ_pos
      (fun i ↦ (departureRate_le_maxDepartureRate Q i).trans (by linarith))
  set Z : ℝ := ∑ s : S, treeWeightSum M s
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun s _ ↦ treeWeightSum_pos_of_isIrreducible hIrr s) ⟨s₀, mem_univ s₀⟩
  let π : S → ℝ := fun s ↦ treeWeightSum M s / Z
  have hπ_prob : ProbabilityTheory.IsProbDist π := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun s ↦ div_nonneg (ProbabilityTheory.IsStochasticMatrix.nonneg hM_stoch |>
      fun hnn ↦ ?_) hZ_pos.le, ?_⟩
    · exact (treeWeightSum_pos_of_isIrreducible hIrr s).le
    · simp only [π, ← Finset.sum_div]
      exact div_self hZ_pos.ne'
  have hπ_statM : ProbabilityTheory.IsStationaryMeasure M π := by
    have hsmul : π = Z⁻¹ • treeWeightSum M := by ext s; simp [π, div_eq_inv_mul]
    rw [ProbabilityTheory.isStationaryMeasure_iff, hsmul, smul_vecMul,
      (ProbabilityTheory.isStationaryMeasure_iff M (treeWeightSum M)).mp
        (isStationaryMeasure_treeWeightSum hM_stoch)]
  have hπ_zero : π ᵥ* Q = 0 :=
    (isStationaryMeasure_uniformizedChain_iff Q hΛ_pos.ne' π).mp hπ_statM
  refine ⟨π, ⟨hπ_prob, hπ_zero⟩, fun ν ⟨hν_prob, hν_zero⟩ ↦ ?_⟩
  have hν_statM : ProbabilityTheory.IsStationaryMeasure M ν :=
    (isStationaryMeasure_uniformizedChain_iff Q hΛ_pos.ne' ν).mpr hν_zero
  exact eq_of_isIrreducible_isStationaryMeasure_isProbDist hIrr hν_statM hν_prob hπ_statM hπ_prob

/-- For any finite ergodic CTMC generator $Q$ and its stationary probability distribution $\pi$,
the worst-case total-variation distance converges to $0$ as $t \to \infty$. -/
theorem IsErgodicGenerator.tendsto_ctmcMaxTvDist {Q : Matrix S S ℝ}
    (hQ : IsErgodicGenerator Q) {π : S → ℝ}
    (hπ_prob : ProbabilityTheory.IsProbDist π) (hπ_stat : π ᵥ* Q = 0) :
    Tendsto (Q.ctmcMaxTvDist π) atTop (𝓝 0) := by
  have hΛ_pos : 0 < Q.maxDepartureRate + 1 := by
    linarith [maxDepartureRate_nonneg hQ.1.isMetzler]
  exact tendsto_ctmcMaxTvDist_of_isPrimitive hQ.1 hΛ_pos
    (fun i ↦ (departureRate_le_maxDepartureRate Q i).trans (by linarith))
    hQ.isPrimitive_uniformizedChain hπ_stat hπ_prob

/-- CTMC specialization of scaling-triplet equivalence invariance: if a sequence of Markov
generators $Q_n$ with stationary distributions $\pi_n$ admits cutoff profile $(t_n, w_n, p)$, then
it also admits any equivalent cutoff profile $(\tilde{t}_n, \tilde{w}_n, \tilde{p}) \in
\mathrm{CTST}$. -/
theorem hasCTMCCutoffProfile_ctmcMaxTvDist_of_scalingTripletEquiv
    {S_seq : ℕ → Type*} [∀ n, Fintype (S_seq n)] [∀ n, DecidableEq (S_seq n)]
    {Q : ∀ n, Matrix (S_seq n) (S_seq n) ℝ} {π : ∀ n, S_seq n → ℝ}
    (hQ : ∀ n, (Q n).IsMarkovGenerator) (hπ : ∀ n, π n ᵥ* Q n = 0)
    {t w t' w' : ℕ → ℝ} {p p' : ℝ → ℝ}
    (h : HasCTMCCutoffProfile (fun n ↦ (Q n).ctmcMaxTvDist (π n)) t w p)
    (ht' : IsContTimeScalingTriplet t' w' p')
    (heq : ScalingTripletEquiv (t, w, p) (t', w', p')) :
    HasCTMCCutoffProfile (fun n ↦ (Q n).ctmcMaxTvDist (π n)) t' w' p' :=
  h.of_scalingTripletEquiv ht' heq fun n ↦ (ctmcMaxTvDist_antitone (hQ n) (hπ n)).antitoneOn _

/-- CTMC specialization of cutoff-profile uniqueness: if a sequence of finite Markov generators
$Q_n$ with stationary distributions $\pi_n$ admits continuous-time cutoff profiles
$(t_{1,n}, w_{1,n}, p_1)$ and $(t_{2,n}, w_{2,n}, p_2)$, then the two scaling triplets are
equivalent. -/
theorem scalingTripletEquiv_of_hasCTMCCutoffProfile_ctmcMaxTvDist
    {S_seq : ℕ → Type*} [∀ n, Fintype (S_seq n)] [∀ n, DecidableEq (S_seq n)]
    {Q : ∀ n, Matrix (S_seq n) (S_seq n) ℝ} {π : ∀ n, S_seq n → ℝ}
    (hQ : ∀ n, (Q n).IsMarkovGenerator) (hπ : ∀ n, π n ᵥ* Q n = 0)
    {t₁ w₁ t₂ w₂ : ℕ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (h₁ : HasCTMCCutoffProfile (fun n ↦ (Q n).ctmcMaxTvDist (π n)) t₁ w₁ p₁)
    (h₂ : HasCTMCCutoffProfile (fun n ↦ (Q n).ctmcMaxTvDist (π n)) t₂ w₂ p₂) :
    ScalingTripletEquiv (t₁, w₁, p₁) (t₂, w₂, p₂) :=
  h₁.scalingTripletEquiv h₂ fun n ↦ (ctmcMaxTvDist_antitone (hQ n) (hπ n)).antitoneOn _

end ErgodicGenerator

section RateOneGenerator

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a row-stochastic matrix $P$, $P - I$ is a Markov generator. -/
theorem isMarkovGenerator_sub_one {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) :
    (P - 1).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff]
  refine ⟨fun {i j} hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
    exact hP.nonneg i j
  · simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hP.row_sum i]
    have hone : ∑ j : S, (1 : Matrix S S ℝ) i j = 1 := by simp [Matrix.one_apply]
    rw [hone, sub_self]

/-- Left-annihilation of $P - I$ is equivalent to discrete-time stationarity for $P$. -/
theorem vecMul_sub_one_eq_zero_iff {P : Matrix S S ℝ} {π : S → ℝ} :
    π ᵥ* (P - 1) = 0 ↔ ProbabilityTheory.IsStationaryMeasure P π := by
  rw [ProbabilityTheory.isStationaryMeasure_iff, vecMul_sub, vecMul_one, sub_eq_zero]

/-- If $P$ is an irreducible row-stochastic matrix on a nonempty finite state space, then $P - I$
is an irreducible generator. -/
theorem isIrreducibleGenerator_sub_one [Nonempty S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsIrreducibleGenerator (P - 1) := by
  rw [isIrreducibleGenerator_iff]
  have hGen : (P - 1).IsMarkovGenerator := isMarkovGenerator_sub_one hP
  set Λ : ℝ := (P - 1).maxDepartureRate + 1
  have hΛ_ge : 1 ≤ Λ := by linarith [maxDepartureRate_nonneg hGen.isMetzler]
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge
  have hΛ_inv_le : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ_ge
  set M : Matrix S S ℝ := (P - 1).uniformizedChain Λ
  have hdom (i j : S) : Λ⁻¹ * P i j ≤ M i j := by
    dsimp only [M]
    rw [uniformizedChain_apply, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq]
      linarith
    · simp [Matrix.one_apply_ne hij]
  have hM_nn (i j : S) : 0 ≤ M i j :=
    (mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (hP.nonneg i j)).trans (hdom i j)
  rw [isIrreducible_iff_exists_pow_pos hM_nn]
  intro i j
  obtain ⟨k, hk_pos, hk⟩ := (isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr i j
  refine ⟨k, hk_pos, (mul_pos (pow_pos (inv_pos.mpr hΛ_pos) k) hk).trans_le ?_⟩
  exact pow_entry_le_of_smul_le (inv_nonneg.mpr hΛ_pos.le) hIrr.nonneg hdom k i j

/-- If $P$ is an irreducible row-stochastic matrix on a nonempty finite state space, then $P - I$
is an ergodic CTMC generator. -/
theorem isErgodicGenerator_sub_one [Nonempty S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsErgodicGenerator (P - 1) :=
  ⟨isMarkovGenerator_sub_one hP, isIrreducibleGenerator_sub_one hP hIrr⟩

omit [Fintype S] in
private lemma uniformizedChain_sub_one_one (P : Matrix S S ℝ) :
    (P - 1).uniformizedChain 1 = P := by
  rw [uniformizedChain_def, inv_one, one_smul, add_sub_cancel]

private lemma departureRate_sub_one_le_one {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (i : S) :
    (P - 1).departureRate i ≤ 1 := by
  rw [(isMarkovGenerator_sub_one hP).departureRate_eq_neg_diag i, Matrix.sub_apply,
    Matrix.one_apply_eq]
  linarith [hP.nonneg i i]

/-- **Exact Poisson uniformization series** for the rate-$1$ semigroup $\exp(s(P - I))$:
$\sum_{m=0}^\infty (e^{-s} s^m / m!) P^m = \exp(s(P - I))$. -/
theorem hasSum_poisson_pow_sub_one (P : Matrix S S ℝ) (s : ℝ) :
    HasSum (fun m : ℕ ↦ (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) • (P ^ m))
      (NormedSpace.exp (s • (P - 1))) := by
  have h := hasSum_exp_smul_uniformizedChain (P - 1) one_ne_zero s
  simpa only [one_mul, uniformizedChain_sub_one_one] using h

private lemma hasSum_poisson_real (s : ℝ) :
    HasSum (fun m : ℕ ↦ Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) 1 := by
  have hexp : HasSum (fun m : ℕ ↦ s ^ m / (m.factorial : ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) s).congr_fun fun _ ↦ by
      simp [div_eq_inv_mul]
  have hm := hexp.mul_left (Real.exp (-s))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm

private lemma poisson_nonneg {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    0 ≤ Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) :=
  mul_nonneg (Real.exp_pos (-s)).le (div_nonneg (pow_nonneg hs m) (Nat.cast_nonneg _))

/-- Summability of the Poisson-weighted discrete-time worst-case TV series for $P$. -/
theorem summable_poisson_maxTvDist_sub_one {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (π : S → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Summable fun m : ℕ ↦
      (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) * P.maxTvDist π m := by
  set C : ℝ := (1 / 2 : ℝ) * (1 + ∑ j : S, |π j|)
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (by linarith [Finset.sum_nonneg (s := univ) fun j _ ↦ abs_nonneg (π j)])
  have hbdd (m : ℕ) : P.maxTvDist π m ≤ C := maxTvDist_le_of_forall hC fun ν hν ↦ by
    have hprob := (hP.pow m).vecMul_isProbDist hν
    rw [ProbabilityTheory.tvDistVec_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ j : S, |(ν ᵥ* P ^ m) j - π j|
        ≤ ∑ j : S, ((ν ᵥ* P ^ m) j + |π j|) := Finset.sum_le_sum fun j _ ↦
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hprob.nonneg j)])
      _ = 1 + ∑ j : S, |π j| := by rw [Finset.sum_add_distrib, hprob.sum_eq_one]
  exact Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (poisson_nonneg hs m) (maxTvDist_nonneg P π m))
    (fun m ↦ mul_le_mul_of_nonneg_left (hbdd m) (poisson_nonneg hs m))
    ((hasSum_poisson_real s).summable.mul_right C)

/-- **Poissonization upper bound** for the rate-$1$ CTMC generator $P - I$: for $s \ge 0$,
$d^{\mathrm{cont}}(s) \le \sum_{m=0}^\infty (e^{-s} s^m / m!) d^{\mathrm{disc}}(m)$. -/
theorem ctmcMaxTvDist_sub_one_le_tsum {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (π : S → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (P - 1).ctmcMaxTvDist π s ≤
      ∑' m : ℕ, (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) * P.maxTvDist π m := by
  have h := ctmcMaxTvDist_le_poisson_sum (isMarkovGenerator_sub_one hP) zero_lt_one
    (departureRate_sub_one_le_one hP) hs π
  simpa only [one_mul, uniformizedChain_sub_one_one] using h

/-- Exact `HasSum` identity for the single-state difference $\pi(z) - \exp(s(P - I))(x_0, z)$. -/
theorem hasSum_poisson_sub_apply (P : Matrix S S ℝ) (π : S → ℝ) (x₀ z : S) (s : ℝ) :
    HasSum (fun m : ℕ ↦ (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) * (π z - (P ^ m) x₀ z))
      (π z - NormedSpace.exp (s • (P - 1)) x₀ z) := by
  have h1 : HasSum (fun m : ℕ ↦ (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) * π z) (π z) := by
    simpa only [one_mul] using (hasSum_poisson_real s).mul_right (π z)
  have h2 : HasSum (fun m : ℕ ↦ (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) * (P ^ m) x₀ z)
      (NormedSpace.exp (s • (P - 1)) x₀ z) := by
    have h := hasSum_exp_smul_uniformizedChain_apply (P - 1) one_ne_zero s x₀ z
    simpa only [one_mul, uniformizedChain_sub_one_one] using h
  exact (h1.sub h2).congr_fun fun m ↦ by ring

/-- Summability of the single-state Poissonized difference series. -/
theorem summable_poisson_sub_apply (P : Matrix S S ℝ) (π : S → ℝ) (x₀ z : S) (s : ℝ) :
    Summable fun m : ℕ ↦ (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) * (π z - (P ^ m) x₀ z) :=
  (hasSum_poisson_sub_apply P π x₀ z s).summable

/-- **Single-state Poissonization lower bound** (zero phase cancellation): for $s \ge 0$ and any
states $x_0, z \in S$,
$\sum_{m=0}^\infty (e^{-s} s^m / m!) (\pi(z) - P^m(x_0, z)) \le d^{\mathrm{cont}}(s)$. -/
theorem tsum_poisson_sub_apply_le_ctmcMaxTvDist_sub_one {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {π : S → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (x₀ z : S) {s : ℝ} (hs : 0 ≤ s) :
    ∑' m : ℕ, (Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) * (π z - (P ^ m) x₀ z) ≤
      (P - 1).ctmcMaxTvDist π s := by
  rw [(hasSum_poisson_sub_apply P π x₀ z s).tsum_eq]
  have hGen := isMarkovGenerator_sub_one hP
  set μ : S → ℝ := Pi.single x₀ (1 : ℝ) ᵥ* NormedSpace.exp (s • (P - 1))
  have hμ_apply (y : S) : μ y = NormedSpace.exp (s • (P - 1)) x₀ y := by simp [μ]
  have hμ_prob : ProbabilityTheory.IsProbDist μ :=
    isProbDist_vecMul_exp_smul hGen hs (ProbabilityTheory.isProbDist_pi_single x₀)
  have hev := ProbabilityTheory.abs_sum_sub_le_tvDistVec
    (hμ_prob.sum_eq_one.trans hπ.sum_eq_one.symm) {z}
  simp only [Finset.sum_singleton, hμ_apply] at hev
  have hpt : π z - NormedSpace.exp (s • (P - 1)) x₀ z ≤ ProbabilityTheory.tvDistVec μ π := by
    linarith [neg_le_abs (NormedSpace.exp (s • (P - 1)) x₀ z - π z)]
  exact hpt.trans (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P - 1) π s
    (ProbabilityTheory.isProbDist_pi_single x₀))

end RateOneGenerator

end ErgodicAndRateOne

section PoissonConcentration

open ProbabilityTheory

private lemma hasSum_poisson_mean (s : ℝ) :
    HasSum (fun m : ℕ ↦ (m : ℝ) * (Real.exp (-s) * (s ^ m / (m.factorial : ℝ)))) s := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hm := (hasSum_poisson_real s).mul_left s
  rw [mul_one] at hm
  refine hm.congr_fun fun m ↦ ?_
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

private lemma hasSum_poisson_fact_two (s : ℝ) :
    HasSum (fun m : ℕ ↦
      (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-s) * (s ^ m / (m.factorial : ℝ)))) (s ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, sub_self, mul_zero, sub_zero]
  have hm := (hasSum_poisson_real s).mul_left (s ^ 2)
  rw [mul_one] at hm
  refine hm.congr_fun fun m ↦ ?_
  have hne2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hfact : ((m + 2).factorial : ℝ) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
  rw [hsub, hfact, show s ^ (m + 2) = s ^ m * s ^ 2 by ring]
  field_simp

/-- Exact variance `HasSum` identity for the rate-$s$ Poisson weights:
$\sum_{m=0}^\infty (m - s)^2 e^{-s} s^m / m! = s$. -/
theorem hasSum_poisson_variance (s : ℝ) :
    HasSum (fun m : ℕ ↦ ((m : ℝ) - s) ^ 2 * (Real.exp (-s) * (s ^ m / (m.factorial : ℝ)))) s := by
  have hcomb := ((hasSum_poisson_fact_two s).add
    ((hasSum_poisson_mean s).mul_left (1 - 2 * s))).add
    ((hasSum_poisson_real s).mul_left (s ^ 2))
  rw [show s ^ 2 + (1 - 2 * s) * s + s ^ 2 * 1 = s by ring] at hcomb
  exact hcomb.congr_fun fun m ↦ by ring

/-- **Poisson Chebyshev tail bound**: for $s \ge 0$ and $u > 0$,
$\sum_{m : |m - s| \ge u} e^{-s} s^m / m! \le s / u^2$. -/
theorem tsum_poisson_tail_le_div_sq {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    (∑' m : ℕ, if u ≤ |(m : ℝ) - s| then Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) else 0) ≤
      s / u ^ 2 := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hw_nn (m : ℕ) : 0 ≤ Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos (-s)).le (div_nonneg (pow_nonneg hs m) (Nat.cast_nonneg _))
  have hdom (m : ℕ) :
      (if u ≤ |(m : ℝ) - s| then Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) else 0) ≤
        (((m : ℝ) - s) ^ 2 * (Real.exp (-s) * (s ^ m / (m.factorial : ℝ)))) / u ^ 2 := by
    split_ifs with hm
    · rw [le_div_iff₀ hu2, mul_comm _ (u ^ 2)]
      have hsq : u ^ 2 ≤ ((m : ℝ) - s) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hu.le hm 2
      exact mul_le_mul_of_nonneg_right hsq (hw_nn m)
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hw_nn m)) hu2.le
  have hnn (m : ℕ) :
      0 ≤ if u ≤ |(m : ℝ) - s| then Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) else 0 := by
    split_ifs <;> [exact hw_nn m; exact le_rfl]
  have hmaj : HasSum
      (fun m : ℕ ↦ (((m : ℝ) - s) ^ 2 * (Real.exp (-s) * (s ^ m / (m.factorial : ℝ)))) / u ^ 2)
      (s / u ^ 2) := (hasSum_poisson_variance s).div_const (u ^ 2)
  have hsum_tail := Summable.of_nonneg_of_le hnn hdom hmaj.summable
  exact (hsum_tail.tsum_le_tsum hdom hmaj.summable).trans_eq hmaj.tsum_eq

end PoissonConcentration

end Papers.arxiv_2509_23069
