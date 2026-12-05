module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Haim Permuter, Flavio P. Calmon, "Optimized Couplings for Watermarking
   Large Language Models", arXiv:2505.08878 (v1), https://arxiv.org/abs/2505.08878. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08878.Defs

/-!
# Optimal One-Shot Detection-Perception Trade-offs and Matrix LP Reformulation

One-shot Bayesian watermarking detection-perception trade-offs and perturbation-matrix / epigraph
linear-programming reformulations of `arXiv:2505.08878v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.08878».optDetectionProb_eq_add_mul_condHockeyStickDiv_inv`,
  `Papers.«arxiv-2505.08878».optDetectionProb_eq_add_mul_hockeyStickDiv_swap`,
  `Papers.«arxiv-2505.08878».optDetectionProb_symmetric_eq_condHockeyStickDiv`,
  `Papers.«arxiv-2505.08878».optPerceptionProb_le_optDetectionProb_half`: Bayesian detection
  $\mathsf{E}_\gamma$ identities and data-processing monotonicity ($R_p \le R_d$).
- `Papers.«arxiv-2505.08878».condHockeyStickDiv_le_max_zero_one_sub_div_card`,
  `Papers.«arxiv-2505.08878».thm_opt_cornerpoints`,
  `Papers.«arxiv-2505.08878».optDetectionProb_zero_perception_bounds_general_prior`,
  `Papers.«arxiv-2505.08878».sSup_optDetectionProb_zero_perception_singleton`,
  `Papers.«arxiv-2505.08878».exists_zero_perception_attaining_upper_bound`: zero-perception bounds
  via extreme-point decomposition, singleton lower-bound tightness, and injective attainment.
- `Papers.«arxiv-2505.08878».minTokenProb`,
  `Papers.«arxiv-2505.08878».thm_universal_ub_general_prior`,
  `Papers.«arxiv-2505.08878».thm_universal_ub_uniform_prior`: universal $Q_{\mathsf{min}}$ bounds.
- `Papers.«arxiv-2505.08878».matrixL1Norm`,
  `Papers.«arxiv-2505.08878».IsFeasiblePerturbationMatrix`,
  `Papers.«arxiv-2505.08878».sup_tvInfo_eq_sup_matrixL1Norm`,
  `Papers.«arxiv-2505.08878».IsFeasibleEpigraphPair`,
  `Papers.«arxiv-2505.08878».abs_eq_epigraph_min`,
  `Papers.«arxiv-2505.08878».sup_matrixL1Norm_eq_sup_epigraph`: matrix and epigraph reformulations.

## Source correspondence

Section 2.3 and Appendices A.2–A.4 and B of `arXiv:2505.08878v1` (`main_arxiv.tex`, `appendix.tex`):
- Proposition 1 (`\label{prop:tv_prob}`, §A.2):
  `optDetectionProb_eq_add_mul_condHockeyStickDiv_inv`,
  `optDetectionProb_eq_add_mul_hockeyStickDiv_swap`,
  `optDetectionProb_symmetric_eq_condHockeyStickDiv`,
  `hockeyStickDiv_marginalWatermarkDist_le_condHockeyStickDiv`,
  `finTvDist_marginalWatermarkDist_le_tvInfo`, `optPerceptionProb_le_optDetectionProb_half`.
- Theorem 1 (`\label{thm:opt_cornerpoints}`, `\label{eq:tv_opt_both}`, §A.3, `\label{eq:opt}`,
  `\label{eq:q_def_proof_opt}`, `\label{eq:thm1_opt}`):
  `optPerceptionProb_eq_half_iff_marginalWatermarkDist_eq`, `trivialWatermarkKernel`,
  `condHockeyStickDiv_le_max_zero_one_sub_div_card`,
  `half_one_add_condHockeyStickDiv_zero_perception_bounds`, `thm_opt_cornerpoints`,
  `optDetectionProb_zero_perception_bounds_general_prior`,
  `sSup_optDetectionProb_zero_perception_singleton`, `exists_zero_perception_attaining_upper_bound`.
- Theorem 2 (`\label{thm:universal_ub}`, §A.4): `minTokenProb`,
  `hockeyStickDiv_le_max_zero_one_sub_mul_minTokenProb`,
  `condHockeyStickDiv_le_max_zero_one_sub_mul_minTokenProb`, `thm_universal_ub_uniform_prior`,
  `exists_kernel_optDetectionProb_eq_one_sub_half_minTokenProb`, `thm_universal_ub_general_prior`,
  `exists_kernel_optDetectionProb_eq_max_general_prior`.
- Appendix B (`\label{appdx:additional_gurubi}`, `\label{eq:tv_opt_v_form}`,
  `\label{eq:tv_opt_v_form_z}`): `matrixL1Norm`, `IsFeasiblePerturbationMatrix`,
  `isDiscreteMarkovKernel_add_iff_perturbation`, `finTvDist_marginalWatermarkDist_add_eq`,
  `tvInfo_unifProbDist_add_eq_matrixL1Norm`, `sup_tvInfo_eq_sup_matrixL1Norm` (bridging unnormalized
  $\ell^1$ budget $\alpha_{\ell^1} = 2 \alpha_p$ and objective prefactor $(2 |S|)^{-1}$ to
  normalized `finTvDist`), `IsFeasibleEpigraphPair`, `abs_eq_epigraph_min`,
  `sup_matrixL1Norm_eq_sup_epigraph`.

## Formalization notes

At symmetric priors $\pi_0 = \pi_1 = 1 / 2$ ($\gamma = 1$), all formulas in `arXiv:2505.08878v1`
hold verbatim; for $\pi_0 \ne \pi_1$, two statement discrepancies are documented on
$\mathrm{Fin}\,2$:
1. **Proposition 1 (`\label{prop:tv_prob}`, `main_arxiv.tex` Eq. (2), line 263; `appendix.tex`
   lines 38–42)**: At $(\pi_0, \pi_1) = (1 / 4, 3 / 4)$ ($\gamma = 3$) with uniform $P_S, Q_X$ and
   `diagWatermarkKernelFinTwo`, `counterexample_prop_tv_prob_asymmetric` proves $R_d = 7 / 8 \ne
   3 / 4 = \pi_1 + \pi_0 \mathsf{E}_\gamma(Q_{X \mid S} P_S, Q_X P_S)$; sharp general-prior formulas
   are `optDetectionProb_eq_add_mul_condHockeyStickDiv_inv` and
   `optDetectionProb_eq_add_mul_hockeyStickDiv_swap`.
2. **Theorem 2 (`\label{thm:universal_ub}`, `main_arxiv.tex` line 305; `appendix.tex` lines
   126–136)**: On the same instance ($Q_{\mathsf{min}} = 1 / 2$, $\gamma = 3$),
   `counterexample_thm_universal_ub_asymmetric` proves $R_d = 7 / 8 > 1 / 4 =
   1 - \gamma Q_{\mathsf{min}} / 2$; sharp attainable bounds are `thm_universal_ub_uniform_prior`
   and `thm_universal_ub_general_prior`.
-/

@[expose] public section

namespace Papers.arxiv_2505_08878

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators

private lemma mul_max_zero_eq {a u : ℝ} (ha : 0 ≤ a) : a * max 0 u = max 0 (a * u) := by
  rw [mul_max_of_nonneg 0 u ha, mul_zero]
private lemma add_mul_max_zero_eq {a b u : ℝ} (hb : 0 ≤ b) :
    a + b * max 0 u = max a (a + b * u) := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_right hu, max_eq_right (le_add_of_nonneg_right (mul_nonneg hb hu))]
  · rw [max_eq_left hu, mul_zero, add_zero,
      max_eq_left (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb hu))]
private lemma add_max_zero_sub_comm (a b : ℝ) : a + max 0 (b - a) = b + max 0 (a - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
private lemma prior_cancel_sub {π₀ π₁ u : ℝ} (hπ₁ : π₁ ≠ 0) (hπ : π₀ + π₁ = 1) :
    π₀ + π₁ * (1 - π₀ / π₁ * u) = 1 - π₀ * u := by
  calc π₀ + π₁ * (1 - π₀ / π₁ * u) = (π₀ + π₁) - (π₁ * (π₀ / π₁)) * u := by ring
    _ = 1 - π₀ * u := by rw [hπ, mul_div_cancel₀ _ hπ₁]
private lemma max_zero_sum_mul_le {ι : Type*} [Fintype ι] {w u : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    max 0 (∑ i, w i * u i) ≤ ∑ i, w i * max 0 (u i) :=
  max_le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (le_max_left _ _))
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i))
private lemma marginal_sub_mul_eq {X S : Type*} [Fintype S] {PS : S → ℝ} (hPS : IsProbDist PS)
    (QXS : S → X → ℝ) (QX : X → ℝ) (c : ℝ) (x : X) :
    marginalWatermarkDist PS QXS x - c * QX x = ∑ s : S, PS s * (QXS s x - c * QX x) := by
  simp_rw [marginalWatermarkDist_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hPS.sum_eq_one, one_mul]

section BayesianDetectionAndDataProcessing
variable {X S : Type*}

/-- For $\pi_1 > 0$ and probability distributions $P_S, Q_X$, optimal Bayesian detection equals
$\pi_0 + \pi_1 \mathsf{E}_{\pi_0 / \pi_1}(Q_{X \mid S}, Q_X \mid P_S)$. -/
theorem optDetectionProb_eq_add_mul_condHockeyStickDiv_inv [Fintype X] [Fintype S]
    {π₀ π₁ : ℝ} (hπ₁ : 0 < π₁) {PS : S → ℝ} (hPS : IsProbDist PS)
    {QX : X → ℝ} (hQX : IsProbDist QX) (QXS : S → X → ℝ) :
    optDetectionProb π₀ π₁ PS QX QXS = π₀ + π₁ * condHockeyStickDiv (π₀ / π₁) PS QXS QX := by
  rw [optDetectionProb_eq_add_sum_max, (isProbDist_indepJointDist hQX hPS).sum_eq_one, mul_one,
    condHockeyStickDiv_apply, hockeyStickDiv_apply, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hne : π₁ ≠ 0 := hπ₁.ne'; rw [mul_max_zero_eq hπ₁.le]; congr 1; field_simp
/-- For $\pi_0 > 0$, probability distribution $P_S$, and Markov kernel $Q_{X \mid S}$, optimal
Bayesian detection equals $\pi_1 + \pi_0 \mathsf{E}_{\pi_1 / \pi_0}(Q_X P_S, Q_{X \mid S} P_S)$. -/
theorem optDetectionProb_eq_add_mul_hockeyStickDiv_swap [Fintype X] [Fintype S]
    {π₀ π₁ : ℝ} (hπ₀ : 0 < π₀) {PS : S → ℝ} (hPS : IsProbDist PS)
    (QX : X → ℝ) {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS) :
    optDetectionProb π₀ π₁ PS QX QXS =
      π₁ + π₀ * hockeyStickDiv (π₁ / π₀) (indepJointDist QX PS) (jointWatermarkDist PS QXS) := by
  have hne : π₀ ≠ 0 := hπ₀.ne'
  calc optDetectionProb π₀ π₁ PS QX QXS
      = ∑ p, (π₀ * indepJointDist QX PS p +
          max 0 (π₁ * jointWatermarkDist PS QXS p - π₀ * indepJointDist QX PS p)) := by
        rw [optDetectionProb_eq_add_sum_max, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ p, (π₁ * jointWatermarkDist PS QXS p +
          π₀ * max 0 (indepJointDist QX PS p - (π₁ / π₀) * jointWatermarkDist PS QXS p)) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [add_max_zero_sub_comm, mul_max_zero_eq hπ₀.le]; congr 2; field_simp
    _ = π₁ + π₀ * hockeyStickDiv (π₁ / π₀) (indepJointDist QX PS) (jointWatermarkDist PS QXS) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (isProbDist_jointWatermarkDist hPS hQXS).sum_eq_one, mul_one, hockeyStickDiv_apply]
/-- Under symmetric priors $(1 / 2, 1 / 2)$, optimal Bayesian detection equals
$\frac{1}{2} + \frac{1}{2} \mathsf{E}_1(Q_{X \mid S}, Q_X \mid P_S)$. -/
theorem optDetectionProb_symmetric_eq_condHockeyStickDiv [Fintype X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX) (QXS : S → X → ℝ) :
    optDetectionProb (1 / 2) (1 / 2) PS QX QXS =
      1 / 2 + (1 / 2 : ℝ) * condHockeyStickDiv 1 PS QXS QX := by
  rw [optDetectionProb_eq_add_mul_condHockeyStickDiv_inv (π₀ := 1 / 2) (by norm_num) hPS hQX QXS]
  norm_num
/-- Random-guessing lower bound: optimal Bayesian detection is at least $\max(\pi_0, \pi_1)$. -/
lemma le_optDetectionProb_max_prior [Fintype X] [Fintype S] {π₀ π₁ : ℝ}
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX)
    {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS) :
    max π₀ π₁ ≤ optDetectionProb π₀ π₁ PS QX QXS := by
  refine max_le ?_ ?_
  · have h0 := le_optDetectionProb_of_isBinaryTest (π₀ := π₀) (π₁ := π₁)
      (PS := PS) (QX := QX) (QXS := QXS) isBinaryTest_zero
    rw [detectionProb_apply] at h0
    simp only [sub_zero, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
      (isProbDist_indepJointDist hQX hPS).sum_eq_one] at h0; exact h0
  · have h1 := le_optDetectionProb_of_isBinaryTest (π₀ := π₀) (π₁ := π₁)
      (PS := PS) (QX := QX) (QXS := QXS) (isBinaryTest_indicator Set.univ)
    rw [detectionProb_apply] at h1
    simp only [Set.indicator_univ, Pi.one_apply, sub_self, mul_zero, Finset.sum_const_zero,
      zero_add, mul_one, (isProbDist_jointWatermarkDist hPS hQXS).sum_eq_one] at h1; exact h1
/-- Diagonal (identity) watermark kernel $Q_{X \mid S}(s, x) = \mathbf{1}_{\{x = s\}}$ on
$\mathrm{Fin}\,2$. -/
def diagWatermarkKernelFinTwo (s x : Fin 2) : ℝ := if x = s then 1 else 0
lemma diagWatermarkKernelFinTwo_def :
    diagWatermarkKernelFinTwo = fun s x : Fin 2 ↦ if x = s then 1 else 0 := rfl
@[simp, grind =] lemma diagWatermarkKernelFinTwo_apply (s x : Fin 2) :
    diagWatermarkKernelFinTwo s x = if x = s then 1 else 0 := rfl
/-- `diagWatermarkKernelFinTwo` is a valid discrete Markov kernel on $\mathrm{Fin}\,2$. -/
lemma isDiscreteMarkovKernel_diagWatermarkKernelFinTwo :
    IsDiscreteMarkovKernel diagWatermarkKernelFinTwo :=
  isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
    ⟨fun s x ↦ by rw [diagWatermarkKernelFinTwo_apply]; split_ifs <;> norm_num,
      fun s ↦ by fin_cases s <;> simp⟩
/-- Asymmetric-prior counterexample on $\mathrm{Fin}\,2$: for $(\pi_0, \pi_1) = (1 / 4, 3 / 4)$
($\gamma = 3$), uniform $P_S, Q_X$, and `diagWatermarkKernelFinTwo`, $R_d = 7 / 8 \ne 3 / 4 =
\pi_1 + \pi_0 \mathsf{E}_\gamma(Q_{X \mid S} P_S, Q_X P_S)$. -/
theorem counterexample_prop_tv_prob_asymmetric :
    optDetectionProb (1 / 4) (3 / 4) (unifProbDist (Fin 2)) (unifProbDist (Fin 2))
        diagWatermarkKernelFinTwo = 7 / 8 ∧
      (3 / 4 : ℝ) + (1 / 4 : ℝ) * condHockeyStickDiv ((3 / 4 : ℝ) / (1 / 4))
        (unifProbDist (Fin 2)) diagWatermarkKernelFinTwo (unifProbDist (Fin 2)) = 3 / 4 ∧
      optDetectionProb (1 / 4) (3 / 4) (unifProbDist (Fin 2)) (unifProbDist (Fin 2))
        diagWatermarkKernelFinTwo ≠ (3 / 4 : ℝ) + (1 / 4 : ℝ) * condHockeyStickDiv
          ((3 / 4 : ℝ) / (1 / 4)) (unifProbDist (Fin 2)) diagWatermarkKernelFinTwo
          (unifProbDist (Fin 2)) := by
  have h1 : optDetectionProb (1 / 4) (3 / 4) (unifProbDist (Fin 2)) (unifProbDist (Fin 2))
      diagWatermarkKernelFinTwo = 7 / 8 := by
    rw [optDetectionProb_eq_add_sum_max, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, indepJointDist_apply, jointWatermarkDist_apply,
      unifProbDist_apply, Fintype.card_fin, diagWatermarkKernelFinTwo_apply]; norm_num
  have h2 : (3 / 4 : ℝ) + (1 / 4 : ℝ) * condHockeyStickDiv ((3 / 4 : ℝ) / (1 / 4))
      (unifProbDist (Fin 2)) diagWatermarkKernelFinTwo (unifProbDist (Fin 2)) = 3 / 4 := by
    rw [condHockeyStickDiv_apply, hockeyStickDiv_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, jointWatermarkDist_apply, indepJointDist_apply,
      unifProbDist_apply, Fintype.card_fin, diagWatermarkKernelFinTwo_apply]; norm_num
  exact ⟨h1, h2, by linarith⟩
/-- Convexity (data-processing) inequality for $\mathsf{E}_\gamma$ divergence against $Q_X$. -/
theorem hockeyStickDiv_marginalWatermarkDist_le_condHockeyStickDiv [Fintype X] [Fintype S]
    (γ : ℝ) {PS : S → ℝ} (hPS : IsProbDist PS) (QXS : S → X → ℝ) (QX : X → ℝ) :
    hockeyStickDiv γ (marginalWatermarkDist PS QXS) QX ≤ condHockeyStickDiv γ PS QXS QX := by
  rw [hockeyStickDiv_apply, condHockeyStickDiv_eq_sum γ hPS.nonneg]
  refine le_trans (b := ∑ x : X, ∑ s : S, PS s * max 0 (QXS s x - γ * QX x))
    (Finset.sum_le_sum fun x _ ↦ ?_) (le_of_eq ?_)
  · rw [marginal_sub_mul_eq hPS QXS QX γ x]; exact max_zero_sum_mul_le hPS.nonneg
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hockeyStickDiv_apply, Finset.mul_sum]
/-- Convexity (data-processing) inequality:
$d_{\mathrm{TV}}(\bar{Q}_X, Q_X) \le \mathrm{TV}(Q_{X \mid S}, Q_X \mid P_S)$. -/
theorem finTvDist_marginalWatermarkDist_le_tvInfo [Fintype X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) (QXS : S → X → ℝ) (QX : X → ℝ) :
    finTvDist (marginalWatermarkDist PS QXS) QX ≤ tvInfo PS QXS QX := by
  rw [finTvDist_apply, tvInfo_eq_sum hPS.nonneg]
  have hsum : ∑ x : X, |marginalWatermarkDist PS QXS x - QX x| ≤
      ∑ s : S, PS s * ∑ x : X, |QXS s x - QX x| := by
    refine le_trans (b := ∑ x : X, ∑ s : S, PS s * |QXS s x - QX x|)
      (Finset.sum_le_sum fun x _ ↦ ?_) (le_of_eq ?_)
    · have hx := marginal_sub_mul_eq hPS QXS QX 1 x; rw [one_mul] at hx; rw [hx]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
        Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hPS.nonneg s)]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [finTvDist_apply]; ring
/-- Side-information monotonicity ($R_p \le R_d$) under uniform prior $(1 / 2, 1 / 2)$. -/
theorem optPerceptionProb_le_optDetectionProb_half [Fintype X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optPerceptionProb PS QX QXS ≤ optDetectionProb (1 / 2) (1 / 2) PS QX QXS := by
  rw [optPerceptionProb_def]; refine csSup_le (nonempty_isBinaryTest.image _) ?_
  rintro _ ⟨gc, hgc, rfl⟩
  refine (le_of_eq ?_).trans
    (le_optDetectionProb_of_isBinaryTest (gd := fun p ↦ gc p.1) fun p ↦ hgc p.1)
  rw [perceptionProb_apply, detectionProb_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 2 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
  · simp_rw [indepJointDist_apply, mul_right_comm (QX x) (PS _) (1 - gc x), ← Finset.mul_sum,
      hPS.sum_eq_one, mul_one]
  · simp_rw [marginalWatermarkDist_apply, jointWatermarkDist_apply, Finset.sum_mul]
end BayesianDetectionAndDataProcessing

section ZeroPerceptionBounds
variable {X S : Type*}

/-- Zero-perception characterization: optimal perception equals $1 / 2$ iff $\bar{Q}_X = Q_X$. -/
theorem optPerceptionProb_eq_half_iff_marginalWatermarkDist_eq [Fintype X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX)
    {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS) :
    optPerceptionProb PS QX QXS = 1 / 2 ↔ marginalWatermarkDist PS QXS = QX := by
  rw [optPerceptionProb_eq_half_add_finTvDist hPS hQX hQXS, ← finTvDist_eq_zero_iff]
  constructor <;> intro h <;> linarith
/-- Side-information-independent watermark kernel $s \mapsto Q_X$ leaving $Q_X$ unperturbed. -/
def trivialWatermarkKernel (S : Type*) (QX : X → ℝ) : S → X → ℝ := fun _ ↦ QX
lemma trivialWatermarkKernel_def (S : Type*) (QX : X → ℝ) :
    trivialWatermarkKernel S QX = fun _ ↦ QX := rfl
@[simp, grind =] lemma trivialWatermarkKernel_apply (QX : X → ℝ) (s : S) (x : X) :
    trivialWatermarkKernel S QX s x = QX x := rfl
lemma isDiscreteMarkovKernel_trivialWatermarkKernel [Fintype X] {QX : X → ℝ}
    (hQX : IsProbDist QX) : IsDiscreteMarkovKernel (trivialWatermarkKernel S QX) :=
  isDiscreteMarkovKernel_iff.mpr fun _ ↦ hQX
lemma marginalWatermarkDist_trivialWatermarkKernel [Fintype S] {PS : S → ℝ}
    (hPS : IsProbDist PS) (QX : X → ℝ) :
    marginalWatermarkDist PS (trivialWatermarkKernel S QX) = QX := by
  ext x; simp [← Finset.sum_mul, hPS.sum_eq_one]
lemma optPerceptionProb_trivialWatermarkKernel [Fintype X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX) :
    optPerceptionProb PS QX (trivialWatermarkKernel S QX) = 1 / 2 :=
  (optPerceptionProb_eq_half_iff_marginalWatermarkDist_eq hPS hQX
    (isDiscreteMarkovKernel_trivialWatermarkKernel hQX)).mpr
    (marginalWatermarkDist_trivialWatermarkKernel hPS QX)
/-- Under uniform priors $(1 / 2, 1 / 2)$, `trivialWatermarkKernel S QX` has detection $1 / 2$. -/
lemma optDetectionProb_half_trivialWatermarkKernel [Fintype X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX) :
    optDetectionProb (1 / 2) (1 / 2) PS QX (trivialWatermarkKernel S QX) = 1 / 2 := by
  rw [optDetectionProb_half_eq_tvInfo hPS hQX (isDiscreteMarkovKernel_trivialWatermarkKernel hQX),
    tvInfo_eq_sum hPS.nonneg]; simp [trivialWatermarkKernel_def, finTvDist_self]
private noncomputable def detKernel (f : S → X) (s : S) (x : X) : ℝ := by
  classical
  exact if x = f s then 1 else 0
private lemma isDiscreteMarkovKernel_detKernel [Fintype X] (f : S → X) :
    IsDiscreteMarkovKernel (detKernel f) := by
  classical
  exact isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
    ⟨fun s x ↦ by dsimp [detKernel]; split_ifs <;> norm_num, fun s ↦ by simp [detKernel]⟩
private lemma hockeyStickDiv_detKernel_eq [Fintype X] {γ : ℝ} (hγ : 0 ≤ γ)
    {QX : X → ℝ} (hQX : ∀ x, 0 ≤ QX x) (f : S → X) (s : S) :
    hockeyStickDiv γ (detKernel f s) QX = max 0 (1 - γ * QX (f s)) := by
  classical
  rw [hockeyStickDiv_apply]
  have hpt : ∀ x : X, max 0 (detKernel f s x - γ * QX x) =
      if x = f s then max 0 (1 - γ * QX (f s)) else 0 := fun x ↦ by
    by_cases hx : x = f s
    · subst hx; simp [detKernel]
    · simp [detKernel, hx, max_eq_left (neg_nonpos.mpr (mul_nonneg hγ (hQX x)))]
  simp_rw [hpt]; simp
private lemma kernel_eq_sum_detKernel [Fintype X] [Fintype S] [DecidableEq S]
    {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS) (s₀ : S) (x₀ : X) :
    QXS s₀ x₀ = ∑ f : S → X, (∏ s : S, QXS s (f s)) * detKernel f s₀ x₀ := by
  classical
  let g : S → X → ℝ := fun s x ↦ if s = s₀ then if x = x₀ then QXS s₀ x₀ else 0 else QXS s x
  have hlhs : ∏ s : S, ∑ x : X, g s x = QXS s₀ x₀ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), Finset.prod_eq_one fun s hs ↦ by
      simp [g, Finset.ne_of_mem_erase hs, hQXS.sum_eq_one s], mul_one]; simp [g]
  rw [← hlhs, Fintype.prod_sum g]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hf : x₀ = f s₀
  · simp only [detKernel, hf, ↓reduceIte, mul_one]
    exact Finset.prod_congr rfl fun s _ ↦ by by_cases hs : s = s₀ <;> simp [g, hs, hf.symm]
  · simp only [detKernel, hf, ↓reduceIte, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [g, Ne.symm hf])
/-- Zero-perception conditional $\mathsf{E}_\gamma$ upper bound: for uniform $P_S$ on nonempty $S$,
$\gamma \ge 0$, and Markov kernel $Q_{X \mid S}$ with $\bar{Q}_X = Q_X$,
$\mathsf{E}_\gamma(Q_{X \mid S}, Q_X \mid P_S) \le \max(0, 1 - \gamma / |S|)$. -/
theorem condHockeyStickDiv_le_max_zero_one_sub_div_card [Fintype X] [Fintype S] [Nonempty S]
    {γ : ℝ} (hγ : 0 ≤ γ) {QX : X → ℝ} {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS)
    (hzero : marginalWatermarkDist (unifProbDist S) QXS = QX) :
    condHockeyStickDiv γ (unifProbDist S) QXS QX ≤ max 0 (1 - γ / (Fintype.card S : ℝ)) := by
  classical
  let w : (S → X) → ℝ := fun f ↦ ∏ s : S, QXS s (f s)
  let qf : (S → X) → X → ℝ := fun f ↦ marginalWatermarkDist (unifProbDist S) (detKernel f)
  have hw_nn : ∀ f, 0 ≤ w f := fun f ↦ Finset.prod_nonneg fun s _ ↦ hQXS.nonneg s (f s)
  have hw_sum : ∑ f : S → X, w f = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun s _ ↦ hQXS.sum_eq_one s
  have hQX_eq : ∀ x, QX x = ∑ f : S → X, w f * qf f x := fun x ↦ by
    rw [← hzero, marginalWatermarkDist_apply]
    simp_rw [kernel_eq_sum_detKernel hQXS _ x, Finset.mul_sum, qf, marginalWatermarkDist_apply,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow_le : ∀ s : S, hockeyStickDiv γ (QXS s) QX ≤ max 0 (1 - γ / (Fintype.card S : ℝ)) := by
    intro s; rw [hockeyStickDiv_apply]
    refine le_trans (b := ∑ x : X, ∑ f : S → X, w f * max 0 (detKernel f s x - γ * qf f x))
      (Finset.sum_le_sum fun x _ ↦ ?_) ?_
    · rw [show QXS s x - γ * QX x = ∑ f : S → X, w f * (detKernel f s x - γ * qf f x) by
        rw [kernel_eq_sum_detKernel hQXS s x, hQX_eq x, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact max_zero_sum_mul_le hw_nn
    · rw [Finset.sum_comm]
      refine le_trans (b := ∑ f : S → X, w f * max 0 (1 - γ / (Fintype.card S : ℝ)))
        (Finset.sum_le_sum fun f _ ↦ ?_) (by rw [← Finset.sum_mul, hw_sum, one_mul])
      rw [← Finset.mul_sum, ← hockeyStickDiv_apply, hockeyStickDiv_detKernel_eq hγ
        (isProbDist_marginalWatermarkDist isProbDist_unifProbDist
          (isDiscreteMarkovKernel_detKernel f)).nonneg f s, div_eq_mul_inv]
      have hle : (Fintype.card S : ℝ)⁻¹ ≤ qf f (f s) := by
        simpa [qf, marginalWatermarkDist_apply, detKernel] using Finset.single_le_sum
          (f := fun s' : S ↦ unifProbDist S s' * detKernel f s' (f s)) (fun s' _ ↦ mul_nonneg
            (unifProbDist_nonneg s') ((isDiscreteMarkovKernel_detKernel f).nonneg s' (f s)))
          (Finset.mem_univ s)
      exact mul_le_mul_of_nonneg_left
        (max_le_max_left 0 (sub_le_sub_left (mul_le_mul_of_nonneg_left hle hγ) 1)) (hw_nn f)
  rw [condHockeyStickDiv_eq_sum γ unifProbDist_nonneg]
  exact (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hrow_le s)
    (unifProbDist_nonneg s)).trans_eq
    (by rw [← Finset.sum_mul, isProbDist_unifProbDist.sum_eq_one, one_mul])
/-- Bounds on $\frac{1}{2}(1 + \mathsf{E}_\gamma(Q_{X \mid S}, Q_X \mid P_S))$ for uniform $P_S$,
$\gamma \ge 0$, and zero-perception Markov kernel $Q_{X \mid S}$. -/
theorem half_one_add_condHockeyStickDiv_zero_perception_bounds
    [Fintype X] [Fintype S] [Nonempty S] {γ : ℝ} (hγ : 0 ≤ γ) {QX : X → ℝ} {QXS : S → X → ℝ}
    (hQXS : IsDiscreteMarkovKernel QXS) (hzero : marginalWatermarkDist (unifProbDist S) QXS = QX) :
    1 / 2 ≤ (1 / 2 : ℝ) * (1 + condHockeyStickDiv γ (unifProbDist S) QXS QX) ∧
      (1 / 2 : ℝ) * (1 + condHockeyStickDiv γ (unifProbDist S) QXS QX) ≤
        max (1 / 2) (1 - γ / (2 * (Fintype.card S : ℝ))) := by
  refine ⟨?_, ?_⟩
  · have hnn := hockeyStickDiv_nonneg γ (jointWatermarkDist (unifProbDist S) QXS)
      (indepJointDist QX (unifProbDist S))
    rw [condHockeyStickDiv_apply]; linarith
  · have hub := condHockeyStickDiv_le_max_zero_one_sub_div_card hγ hQXS hzero
    refine (by linarith : (1 / 2 : ℝ) * (1 + condHockeyStickDiv γ (unifProbDist S) QXS QX) ≤
      1 / 2 + (1 / 2 : ℝ) * max 0 (1 - γ / (Fintype.card S : ℝ))).trans_eq ?_
    rw [add_mul_max_zero_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; ring
/-- Zero-perception detection bounds under uniform priors $(1 / 2, 1 / 2)$ and uniform $P_S$:
$1 / 2 \le \sup R_d \le \max(1 / 2, 1 - 1 / (2 |S|)) = 1 - 1 / (2 |S|)$. -/
theorem thm_opt_cornerpoints [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ}
    (hQX : IsProbDist QX) :
    1 / 2 ≤ sSup (optDetectionProb (1 / 2) (1 / 2) (unifProbDist S) QX ''
        {QXS | IsDiscreteMarkovKernel QXS ∧ optPerceptionProb (unifProbDist S) QX QXS = 1 / 2}) ∧
      sSup (optDetectionProb (1 / 2) (1 / 2) (unifProbDist S) QX ''
        {QXS | IsDiscreteMarkovKernel QXS ∧ optPerceptionProb (unifProbDist S) QX QXS = 1 / 2}) ≤
        max (1 / 2) (1 - 1 / (2 * (Fintype.card S : ℝ))) ∧
      max (1 / 2 : ℝ) (1 - 1 / (2 * (Fintype.card S : ℝ))) =
        1 - 1 / (2 * (Fintype.card S : ℝ)) := by
  let F : Set (S → X → ℝ) :=
    {QXS | IsDiscreteMarkovKernel QXS ∧ optPerceptionProb (unifProbDist S) QX QXS = 1 / 2}
  have htriv : trivialWatermarkKernel S QX ∈ F := ⟨isDiscreteMarkovKernel_trivialWatermarkKernel
    hQX, optPerceptionProb_trivialWatermarkKernel isProbDist_unifProbDist hQX⟩
  have hpt : ∀ QXS ∈ F, optDetectionProb (1 / 2) (1 / 2) (unifProbDist S) QX QXS ≤
      max (1 / 2) (1 - 1 / (2 * (Fintype.card S : ℝ))) := fun QXS ⟨hQXS, hperc⟩ ↦ by
    have hbd := (half_one_add_condHockeyStickDiv_zero_perception_bounds (by norm_num : (0 : ℝ) ≤ 1)
      hQXS ((optPerceptionProb_eq_half_iff_marginalWatermarkDist_eq
        isProbDist_unifProbDist hQX hQXS).mp hperc)).2
    rw [optDetectionProb_symmetric_eq_condHockeyStickDiv isProbDist_unifProbDist hQX QXS]; linarith
  have hcard : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinv : 1 / (2 * (Fintype.card S : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨(optDetectionProb_half_trivialWatermarkKernel (S := S) isProbDist_unifProbDist
      hQX).symm.trans_le (le_csSup ⟨_, by rintro _ ⟨K, hK, rfl⟩; exact hpt K hK⟩
      ⟨_, htriv, rfl⟩), csSup_le ⟨_, ⟨_, htriv, rfl⟩⟩ (by rintro _ ⟨K, hK, rfl⟩; exact hpt K hK),
    max_eq_right (by linarith)⟩
/-- Sharp general-prior zero-perception bounds: for $\pi_0, \pi_1 > 0$ with $\pi_0 + \pi_1 = 1$,
uniform $P_S$, and zero-perception $Q_{X \mid S}$,
$\max(\pi_0, \pi_1) \le R_d \le \max(\pi_0, 1 - \pi_0 / |S|)$. -/
theorem optDetectionProb_zero_perception_bounds_general_prior
    [Fintype X] [Fintype S] [Nonempty S] {π₀ π₁ : ℝ} (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁)
    (hπ : π₀ + π₁ = 1) {QX : X → ℝ} (hQX : IsProbDist QX) {QXS : S → X → ℝ}
    (hQXS : IsDiscreteMarkovKernel QXS)
    (hperc : optPerceptionProb (unifProbDist S) QX QXS = 1 / 2) :
    max π₀ π₁ ≤ optDetectionProb π₀ π₁ (unifProbDist S) QX QXS ∧
      optDetectionProb π₀ π₁ (unifProbDist S) QX QXS ≤ max π₀ (1 - π₀ / (Fintype.card S : ℝ)) := by
  refine ⟨le_optDetectionProb_max_prior isProbDist_unifProbDist hQX hQXS, ?_⟩
  have hub := condHockeyStickDiv_le_max_zero_one_sub_div_card (div_nonneg hπ₀.le hπ₁.le) hQXS
    ((optPerceptionProb_eq_half_iff_marginalWatermarkDist_eq
      isProbDist_unifProbDist hQX hQXS).mp hperc)
  rw [optDetectionProb_eq_add_mul_condHockeyStickDiv_inv hπ₁ isProbDist_unifProbDist hQX QXS]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hub hπ₁.le) π₀).trans_eq ?_
  rw [add_mul_max_zero_eq hπ₁.le, div_eq_mul_inv (π₀ / π₁),
    prior_cancel_sub hπ₁.ne' hπ, ← div_eq_mul_inv]
/-- On a Dirac distribution $Q_X(x_0) = 1$, the unique zero-perception Markov kernel under uniform
$P_S$ on nonempty $S$ is `trivialWatermarkKernel S QX`. -/
theorem eq_trivialWatermarkKernel_of_singleton_zero_perception
    [Fintype X] [Fintype S] [Nonempty S] {QX : X → ℝ} (hQX : IsProbDist QX) {x₀ : X}
    (hx₀ : QX x₀ = 1) {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS)
    (hperc : optPerceptionProb (unifProbDist S) QX QXS = 1 / 2) :
    QXS = trivialWatermarkKernel S QX := by
  have hzero := (optPerceptionProb_eq_half_iff_marginalWatermarkDist_eq
    isProbDist_unifProbDist hQX hQXS).mp hperc
  have hsingle : ∀ {P : X → ℝ}, IsProbDist P → P x₀ = 1 → ∀ x ≠ x₀, P x = 0 := by
    classical
    intro P hP hp x hne; have hpair := hP.sum_finset_le_one ({x₀, x} : Finset X)
    rw [Finset.sum_pair hne.symm, hp] at hpair; linarith [hP.nonneg x]
  have hs1 : ∀ s : S, QXS s x₀ = 1 := fun s ↦ by
    have h1 : ∑ s' : S, unifProbDist S s' * QXS s' x₀ = 1 := by
      simpa [marginalWatermarkDist_apply, hx₀] using congr_fun hzero x₀
    have hm : ∑ s' : S, unifProbDist S s' * (1 - QXS s' x₀) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, isProbDist_unifProbDist.sum_eq_one, h1,
        sub_self]
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ mul_nonneg (unifProbDist_nonneg s')
      (sub_nonneg.mpr (hQXS.le_one s' x₀))).mp hm s (Finset.mem_univ s)
    linarith [(mul_eq_zero.mp hs).resolve_left (unifProbDist_pos s).ne']
  ext s x; by_cases hx : x = x₀
  · subst hx; rw [trivialWatermarkKernel_apply, hx₀, hs1 s]
  · rw [trivialWatermarkKernel_apply, hsingle (hQXS s) (hs1 s) x hx, hsingle hQX hx₀ x hx]
/-- Lower-bound tightness on a singleton distribution $Q_X(x_0) = 1$: the zero-perception detection
supremum under uniform priors equals $1 / 2$. -/
theorem sSup_optDetectionProb_zero_perception_singleton [Fintype X] [Fintype S] [Nonempty S]
    {QX : X → ℝ} (hQX : IsProbDist QX) {x₀ : X} (hx₀ : QX x₀ = 1) :
    sSup (optDetectionProb (1 / 2) (1 / 2) (unifProbDist S) QX ''
      {QXS | IsDiscreteMarkovKernel QXS ∧ optPerceptionProb (unifProbDist S) QX QXS = 1 / 2}) =
      1 / 2 := by
  rw [show optDetectionProb (1 / 2) (1 / 2) (unifProbDist S) QX ''
      {QXS | IsDiscreteMarkovKernel QXS ∧ optPerceptionProb (unifProbDist S) QX QXS = 1 / 2} =
      {1 / 2} by
    ext r; exact ⟨fun ⟨K, ⟨hK, hp⟩, hr⟩ ↦ hr ▸ by
      rw [eq_trivialWatermarkKernel_of_singleton_zero_perception hQX hx₀ hK hp,
        optDetectionProb_half_trivialWatermarkKernel isProbDist_unifProbDist hQX,
        Set.mem_singleton_iff], fun hr ↦ hr.symm ▸ ⟨trivialWatermarkKernel S QX,
        ⟨isDiscreteMarkovKernel_trivialWatermarkKernel hQX,
          optPerceptionProb_trivialWatermarkKernel isProbDist_unifProbDist hQX⟩,
        optDetectionProb_half_trivialWatermarkKernel isProbDist_unifProbDist hQX⟩⟩, csSup_singleton]
/-- Upper-bound tightness when $|S| \le |X|$: an injective deterministic kernel and its marginal
$Q_X$ achieve $R_p = 1 / 2$, $\mathsf{E}_\gamma = \max(0, 1 - \gamma / |S|)$ for all $\gamma \ge 0$,
and $R_d = 1 - 1 / (2 |S|)$ under uniform priors. -/
theorem exists_zero_perception_attaining_upper_bound
    [Fintype X] [Fintype S] [Nonempty S] (hcard : Fintype.card S ≤ Fintype.card X) :
    ∃ (QX : X → ℝ) (QXS : S → X → ℝ), IsProbDist QX ∧ IsDiscreteMarkovKernel QXS ∧
      optPerceptionProb (unifProbDist S) QX QXS = 1 / 2 ∧
      (∀ γ : ℝ, 0 ≤ γ → condHockeyStickDiv γ (unifProbDist S) QXS QX =
        max 0 (1 - γ / (Fintype.card S : ℝ))) ∧
      optDetectionProb (1 / 2) (1 / 2) (unifProbDist S) QX QXS =
        1 - 1 / (2 * (Fintype.card S : ℝ)) := by
  classical
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hQXS := isDiscreteMarkovKernel_detKernel ι
  have hQX := isProbDist_marginalWatermarkDist isProbDist_unifProbDist hQXS
  have hQX_at : ∀ s : S, marginalWatermarkDist (unifProbDist S) (detKernel ι) (ι s) =
      (Fintype.card S : ℝ)⁻¹ := fun s ↦ by
    rw [marginalWatermarkDist_apply]
    have hpt : ∀ s' : S, unifProbDist S s' * detKernel ι s' (ι s) =
        if s' = s then (Fintype.card S : ℝ)⁻¹ else 0 := fun s' ↦ by
      by_cases hs : s' = s
      · subst hs; simp [detKernel]
      · simp [detKernel, hs, Ne.symm hs]
    simp_rw [hpt]; simp
  have hdiv : ∀ γ : ℝ, 0 ≤ γ → condHockeyStickDiv γ (unifProbDist S) (detKernel ι)
      (marginalWatermarkDist (unifProbDist S) (detKernel ι)) =
      max 0 (1 - γ / (Fintype.card S : ℝ)) := fun γ hγ ↦ by
    rw [condHockeyStickDiv_eq_sum γ unifProbDist_nonneg]
    simp_rw [show ∀ s : S, hockeyStickDiv γ (detKernel ι s)
        (marginalWatermarkDist (unifProbDist S) (detKernel ι)) =
        max 0 (1 - γ / (Fintype.card S : ℝ)) from fun s ↦ by
      rw [hockeyStickDiv_detKernel_eq hγ hQX.nonneg ι s, hQX_at s, div_eq_mul_inv],
      ← Finset.sum_mul, isProbDist_unifProbDist.sum_eq_one, one_mul]
  refine ⟨_, _, hQX, hQXS, (optPerceptionProb_eq_half_iff_marginalWatermarkDist_eq
    isProbDist_unifProbDist hQX hQXS).mpr rfl, hdiv, ?_⟩
  rw [optDetectionProb_symmetric_eq_condHockeyStickDiv isProbDist_unifProbDist hQX _,
    hdiv 1 (by norm_num)]
  have hinv : 1 / (Fintype.card S : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos) (by positivity)
  rw [max_eq_right (by linarith)]; ring
end ZeroPerceptionBounds

section UniformDetectionUpperBound
variable {X S : Type*}

/-- Minimum token probability $Q_{\mathsf{min}} = \min_{x \in X} Q_X(x)$ on nonempty finite $X$. -/
noncomputable def minTokenProb [Fintype X] [Nonempty X] (QX : X → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty QX
lemma minTokenProb_def [Fintype X] [Nonempty X] (QX : X → ℝ) :
    minTokenProb QX = Finset.univ.inf' Finset.univ_nonempty QX := rfl
lemma minTokenProb_le [Fintype X] [Nonempty X] (QX : X → ℝ) (x : X) :
    minTokenProb QX ≤ QX x := Finset.inf'_le QX (Finset.mem_univ x)
/-- Existence of a least-probable token $x_{\min} \in X$ attaining `minTokenProb QX`. -/
lemma exists_eq_minTokenProb [Fintype X] [Nonempty X] (QX : X → ℝ) :
    ∃ x : X, QX x = minTokenProb QX := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty QX; exact ⟨x, hx.symm⟩
lemma minTokenProb_nonneg [Fintype X] [Nonempty X] {QX : X → ℝ} (hQX : ∀ x, 0 ≤ QX x) :
    0 ≤ minTokenProb QX := by rw [minTokenProb_def, Finset.le_inf'_iff]; exact fun x _ ↦ hQX x
lemma minTokenProb_le_inv_card [Fintype X] [Nonempty X] {QX : X → ℝ} (hQX : IsProbDist QX) :
    minTokenProb QX ≤ (Fintype.card X : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card X : ℝ) * minTokenProb QX ≤ 1 := by
    simpa [hQX.sum_eq_one] using
      Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ minTokenProb_le QX x
  exact (inv_mul_cancel_left₀ hpos.ne' (minTokenProb QX)).symm.trans_le
    (mul_le_of_le_one_right (by positivity) hsum)
lemma minTokenProb_le_one [Fintype X] [Nonempty X] {QX : X → ℝ} (hQX : IsProbDist QX) :
    minTokenProb QX ≤ 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; exact (minTokenProb_le QX x₀).trans (hQX.le_one x₀)
/-- For $\gamma \ge 0$, probability distribution $P$ on nonempty $X$, and nonnegative $Q_X$,
$\mathsf{E}_\gamma(P, Q_X) \le \max(0, 1 - \gamma Q_{\mathsf{min}})$. -/
theorem hockeyStickDiv_le_max_zero_one_sub_mul_minTokenProb [Fintype X] [Nonempty X]
    {γ : ℝ} (hγ : 0 ≤ γ) {P : X → ℝ} (hP : IsProbDist P) {QX : X → ℝ} (hQX : ∀ x, 0 ≤ QX x) :
    hockeyStickDiv γ P QX ≤ max 0 (1 - γ * minTokenProb QX) := by
  rw [hockeyStickDiv_eq_sup_finset]; refine Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hPA : ∑ x ∈ A, P x ≤ 1 := hP.sum_finset_le_one A
    have hmul := mul_le_mul_of_nonneg_left
      ((minTokenProb_le QX x₀).trans (Finset.single_le_sum (fun x _ ↦ hQX x) hx₀)) hγ
    exact (by linarith : (∑ x ∈ A, P x) - γ * ∑ x ∈ A, QX x ≤ 1 - γ * minTokenProb QX).trans
      (le_max_right _ _)
/-- Conditional hockey-stick divergence upper bound across all Markov kernels $Q_{X \mid S}$:
$\mathsf{E}_\gamma(Q_{X \mid S}, Q_X \mid P_S) \le \max(0, 1 - \gamma Q_{\mathsf{min}})$. -/
theorem condHockeyStickDiv_le_max_zero_one_sub_mul_minTokenProb
    [Fintype X] [Nonempty X] [Fintype S] {γ : ℝ} (hγ : 0 ≤ γ) {PS : S → ℝ} (hPS : IsProbDist PS)
    {QX : X → ℝ} (hQX : IsProbDist QX) {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS) :
    condHockeyStickDiv γ PS QXS QX ≤ max 0 (1 - γ * minTokenProb QX) := by
  rw [condHockeyStickDiv_eq_sum γ hPS.nonneg]
  exact (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (hockeyStickDiv_le_max_zero_one_sub_mul_minTokenProb hγ (hQXS s) hQX.nonneg)
    (hPS.nonneg s)).trans_eq (by rw [← Finset.sum_mul, hPS.sum_eq_one, one_mul])
/-- Sharp general-prior universal detection upper bound across all perception levels: for
$\pi_0, \pi_1 > 0$ with $\pi_0 + \pi_1 = 1$, $R_d \le \max(\pi_0, 1 - \pi_0 Q_{\mathsf{min}})$. -/
theorem thm_universal_ub_general_prior [Fintype X] [Nonempty X] [Fintype S]
    {π₀ π₁ : ℝ} (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hπ : π₀ + π₁ = 1)
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX)
    {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS) :
    optDetectionProb π₀ π₁ PS QX QXS ≤ max π₀ (1 - π₀ * minTokenProb QX) := by
  rw [optDetectionProb_eq_add_mul_condHockeyStickDiv_inv hπ₁ hPS hQX QXS]
  have hub := condHockeyStickDiv_le_max_zero_one_sub_mul_minTokenProb
    (div_nonneg hπ₀.le hπ₁.le) hPS hQX hQXS
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hub hπ₁.le) π₀).trans_eq ?_
  rw [add_mul_max_zero_eq hπ₁.le, prior_cancel_sub hπ₁.ne' hπ]
/-- Concentrating $Q_{X \mid S}$ on a least-probable token $x_{\min}$ attains
$R_d = \max(\pi_0, 1 - \pi_0 Q_{\mathsf{min}})$ under general priors. -/
theorem exists_kernel_optDetectionProb_eq_max_general_prior [Fintype X] [Nonempty X] [Fintype S]
    {π₀ π₁ : ℝ} (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hπ : π₀ + π₁ = 1)
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX) :
    ∃ QXS : S → X → ℝ, IsDiscreteMarkovKernel QXS ∧
      optDetectionProb π₀ π₁ PS QX QXS = max π₀ (1 - π₀ * minTokenProb QX) := by
  obtain ⟨xmin, hxmin⟩ := exists_eq_minTokenProb QX
  refine ⟨detKernel (fun _ : S ↦ xmin), isDiscreteMarkovKernel_detKernel _, ?_⟩
  rw [optDetectionProb_eq_add_mul_condHockeyStickDiv_inv hπ₁ hPS hQX _,
    condHockeyStickDiv_eq_sum (π₀ / π₁) hPS.nonneg]
  simp_rw [show ∀ s : S, hockeyStickDiv (π₀ / π₁) (detKernel (fun _ : S ↦ xmin) s) QX =
      max 0 (1 - π₀ / π₁ * minTokenProb QX) from fun s ↦ by
    rw [hockeyStickDiv_detKernel_eq (div_nonneg hπ₀.le hπ₁.le) hQX.nonneg _ s, hxmin],
    ← Finset.sum_mul, hPS.sum_eq_one, one_mul, add_mul_max_zero_eq hπ₁.le,
    prior_cancel_sub hπ₁.ne' hπ]
/-- Uniform-prior universal detection upper bound across all perception levels:
$R_d \le 1 - Q_{\mathsf{min}} / 2$. -/
theorem thm_universal_ub_uniform_prior [Fintype X] [Nonempty X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX)
    {QXS : S → X → ℝ} (hQXS : IsDiscreteMarkovKernel QXS) :
    optDetectionProb (1 / 2) (1 / 2) PS QX QXS ≤ 1 - minTokenProb QX / 2 :=
  (thm_universal_ub_general_prior (by norm_num) (by norm_num) (by norm_num) hPS hQX hQXS).trans_eq
    (by rw [max_eq_right (by linarith [minTokenProb_le_one hQX])]; ring)
/-- Concentrating $Q_{X \mid S}$ on a least-probable token $x_{\min}$ attains
$R_d = 1 - Q_{\mathsf{min}} / 2$ under uniform priors. -/
theorem exists_kernel_optDetectionProb_eq_one_sub_half_minTokenProb
    [Fintype X] [Nonempty X] [Fintype S]
    {PS : S → ℝ} (hPS : IsProbDist PS) {QX : X → ℝ} (hQX : IsProbDist QX) :
    ∃ QXS : S → X → ℝ, IsDiscreteMarkovKernel QXS ∧
      optDetectionProb (1 / 2) (1 / 2) PS QX QXS = 1 - minTokenProb QX / 2 := by
  obtain ⟨QXS, hQXS, heq⟩ := exists_kernel_optDetectionProb_eq_max_general_prior (S := S)
    (π₀ := 1 / 2) (π₁ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hPS hQX
  exact ⟨QXS, hQXS, heq.trans (by rw [max_eq_right (by linarith [minTokenProb_le_one hQX])]; ring)⟩
/-- Asymmetric-prior counterexample on $\mathrm{Fin}\,2$: for $(\pi_0, \pi_1) = (1 / 4, 3 / 4)$
($\gamma = 3$), uniform $P_S, Q_X$ ($Q_{\mathsf{min}} = 1 / 2$), and `diagWatermarkKernelFinTwo`,
$R_d = 7 / 8 > 1 / 4 = 1 - \gamma Q_{\mathsf{min}} / 2$. -/
theorem counterexample_thm_universal_ub_asymmetric :
    minTokenProb (unifProbDist (Fin 2)) = 1 / 2 ∧
      optDetectionProb (1 / 4) (3 / 4) (unifProbDist (Fin 2)) (unifProbDist (Fin 2))
        diagWatermarkKernelFinTwo = 7 / 8 ∧
      (1 : ℝ) - ((3 / 4 : ℝ) / (1 / 4)) * minTokenProb (unifProbDist (Fin 2)) / 2 = 1 / 4 ∧
      1 - ((3 / 4 : ℝ) / (1 / 4)) * minTokenProb (unifProbDist (Fin 2)) / 2 <
        optDetectionProb (1 / 4) (3 / 4) (unifProbDist (Fin 2)) (unifProbDist (Fin 2))
          diagWatermarkKernelFinTwo := by
  have hmin : minTokenProb (unifProbDist (Fin 2)) = 1 / 2 := le_antisymm
    (by simpa [unifProbDist_apply] using minTokenProb_le (unifProbDist (Fin 2)) 0)
    (by rw [minTokenProb_def, Finset.le_inf'_iff]; simp [unifProbDist_apply])
  exact ⟨hmin, counterexample_prop_tv_prob_asymmetric.1, by rw [hmin]; norm_num,
    by rw [hmin]; linarith [counterexample_prop_tv_prob_asymmetric.1]⟩
end UniformDetectionUpperBound

section MatrixAndEpigraphReformulation
variable {X S : Type*}

/-- Entrywise $\ell^1$ norm $\|V\|_{1,1} = \sum_{s \in S} \sum_{x \in X} |V(s, x)|$. -/
def matrixL1Norm [Fintype S] [Fintype X] (V : S → X → ℝ) : ℝ := ∑ s : S, ∑ x : X, |V s x|
lemma matrixL1Norm_def [Fintype S] [Fintype X] (V : S → X → ℝ) :
    matrixL1Norm V = ∑ s : S, ∑ x : X, |V s x| := rfl
@[grind =] lemma matrixL1Norm_apply [Fintype S] [Fintype X] (V : S → X → ℝ) :
    matrixL1Norm V = ∑ s : S, ∑ x : X, |V s x| := rfl
lemma matrixL1Norm_nonneg [Fintype S] [Fintype X] (V : S → X → ℝ) : 0 ≤ matrixL1Norm V :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Feasibility predicate for a perturbation matrix $V : S \to X \to \mathbb{R}$ around $Q_X$, with
$-Q_X(x) \le V(s, x) \le 1 - Q_X(x)$, $\sum_{x \in X} V(s, x) = 0$, and unnormalized $\ell^1$ column
budget $|S|^{-1} \sum_{x \in X} |\sum_{s \in S} V(s, x)| \le \alpha_{\ell^1}$. -/
def IsFeasiblePerturbationMatrix [Fintype S] [Fintype X] (QX : X → ℝ) (α_l1 : ℝ)
    (V : S → X → ℝ) : Prop :=
  (∀ s x, -QX x ≤ V s x ∧ V s x ≤ 1 - QX x) ∧ (∀ s, ∑ x : X, V s x = 0) ∧
    (1 / (Fintype.card S : ℝ)) * (∑ x : X, |∑ s : S, V s x|) ≤ α_l1
lemma isFeasiblePerturbationMatrix_def [Fintype S] [Fintype X] (QX : X → ℝ) (α_l1 : ℝ)
    (V : S → X → ℝ) : IsFeasiblePerturbationMatrix QX α_l1 V =
      ((∀ s x, -QX x ≤ V s x ∧ V s x ≤ 1 - QX x) ∧ (∀ s, ∑ x : X, V s x = 0) ∧
        (1 / (Fintype.card S : ℝ)) * (∑ x : X, |∑ s : S, V s x|) ≤ α_l1) := rfl
@[simp, grind =] lemma isFeasiblePerturbationMatrix_iff [Fintype S] [Fintype X]
    {QX : X → ℝ} {α_l1 : ℝ} {V : S → X → ℝ} : IsFeasiblePerturbationMatrix QX α_l1 V ↔
      (∀ s x, -QX x ≤ V s x ∧ V s x ≤ 1 - QX x) ∧ (∀ s, ∑ x : X, V s x = 0) ∧
        (1 / (Fintype.card S : ℝ)) * (∑ x : X, |∑ s : S, V s x|) ≤ α_l1 := Iff.rfl
/-- Given a probability distribution $Q_X$, $(s, x) \mapsto Q_X(x) + V(s, x)$ is a Markov kernel if
and only if $-Q_X(x) \le V(s, x) \le 1 - Q_X(x)$ and $\sum_{x \in X} V(s, x) = 0$. -/
theorem isDiscreteMarkovKernel_add_iff_perturbation [Fintype X] {QX : X → ℝ}
    (hQX : IsProbDist QX) {V : S → X → ℝ} :
    IsDiscreteMarkovKernel (fun s x ↦ QX x + V s x) ↔
      (∀ s x, -QX x ≤ V s x ∧ V s x ≤ 1 - QX x) ∧ ∀ s, ∑ x : X, V s x = 0 := by
  refine ⟨fun hK ↦ ⟨fun s x ↦ ⟨by linarith [hK.nonneg s x], by linarith [hK.le_one s x]⟩,
    fun s ↦ ?_⟩, fun ⟨hbnd, hrow⟩ ↦ isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
      ⟨fun s x ↦ by linarith [(hbnd s x).1],
        fun s ↦ by rw [Finset.sum_add_distrib, hQX.sum_eq_one, hrow s, add_zero]⟩⟩
  have hsum := hK.sum_eq_one s; rw [Finset.sum_add_distrib, hQX.sum_eq_one] at hsum; linarith
/-- On nonempty $S$, the perception distance of $(s, x) \mapsto Q_X(x) + V(s, x)$ under uniform
$P_S$ equals $(2 |S|)^{-1} \sum_{x \in X} |\sum_{s \in S} V(s, x)|$. -/
theorem finTvDist_marginalWatermarkDist_add_eq [Fintype S] [Nonempty S] [Fintype X]
    (QX : X → ℝ) (V : S → X → ℝ) :
    finTvDist (marginalWatermarkDist (unifProbDist S) (fun s x ↦ QX x + V s x)) QX =
      (1 / (2 * (Fintype.card S : ℝ))) * ∑ x : X, |∑ s : S, V s x| := by
  rw [finTvDist_apply]
  have hcol : ∀ x : X, |marginalWatermarkDist (unifProbDist S) (fun s x ↦ QX x + V s x) x - QX x| =
      (Fintype.card S : ℝ)⁻¹ * |∑ s : S, V s x| := fun x ↦ by
    have hdiff := marginal_sub_mul_eq (isProbDist_unifProbDist (S := S)) (fun s x ↦ QX x + V s x)
      QX 1 x
    simp_rw [one_mul, add_sub_cancel_left, unifProbDist_apply, ← Finset.mul_sum] at hdiff
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card S : ℝ)⁻¹)]
  simp_rw [hcol, ← Finset.mul_sum]; ring
/-- Under uniform $P_S$, the TV-information of $(s, x) \mapsto Q_X(x) + V(s, x)$ against $Q_X$
equals $(2 |S|)^{-1} \|V\|_{1,1}$. -/
theorem tvInfo_unifProbDist_add_eq_matrixL1Norm [Fintype S] [Fintype X]
    (QX : X → ℝ) (V : S → X → ℝ) :
    tvInfo (unifProbDist S) (fun s x ↦ QX x + V s x) QX =
      (1 / (2 * (Fintype.card S : ℝ))) * matrixL1Norm V := by
  rw [tvInfo_eq_sum unifProbDist_nonneg, matrixL1Norm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [unifProbDist_apply, finTvDist_apply]; simp_rw [add_sub_cancel_left]; ring
/-- Equivalence between `IsFeasiblePerturbationMatrix QX (2 * αp) V` and Markov-kernel feasibility
of $(s, x) \mapsto Q_X(x) + V(s, x)$ under normalized perception budget $\alpha_p$. -/
theorem isFeasiblePerturbationMatrix_iff_kernel [Fintype S] [Nonempty S] [Fintype X]
    {QX : X → ℝ} (hQX : IsProbDist QX) (αp : ℝ) (V : S → X → ℝ) :
    IsFeasiblePerturbationMatrix QX (2 * αp) V ↔
      IsDiscreteMarkovKernel (fun s x ↦ QX x + V s x) ∧
        finTvDist (marginalWatermarkDist (unifProbDist S) (fun s x ↦ QX x + V s x)) QX ≤ αp := by
  rw [isFeasiblePerturbationMatrix_iff, isDiscreteMarkovKernel_add_iff_perturbation hQX,
    finTvDist_marginalWatermarkDist_add_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show (1 / (2 * (Fintype.card S : ℝ))) * (∑ x : X, |∑ s : S, V s x|) =
    (1 / 2 : ℝ) * ((1 / (Fintype.card S : ℝ)) * ∑ x : X, |∑ s : S, V s x|) by ring]
  constructor <;> intro h <;> linarith
private lemma bddAbove_matrixL1Norm_feasible [Fintype S] [Fintype X]
    {QX : X → ℝ} (hQX : IsProbDist QX) (α_l1 : ℝ) :
    BddAbove ((fun V : S → X → ℝ ↦ matrixL1Norm V) ''
      {V | IsFeasiblePerturbationMatrix QX α_l1 V}) := by
  refine ⟨(Fintype.card S : ℝ) * (Fintype.card X : ℝ), fun _ ⟨V, hV, hr⟩ ↦ hr ▸ ?_⟩
  dsimp only; rw [matrixL1Norm_apply]
  refine le_trans (b := ∑ _ : S, ∑ _ : X, (1 : ℝ))
    (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun x _ ↦ abs_le.mpr
      ⟨by linarith [(hV.1 s x).1, hQX.le_one x], by linarith [(hV.1 s x).2, hQX.nonneg x]⟩)
    (by simp)
private lemma csSup_image_mul_pos {c : ℝ} (hc : 0 < c) {T : Set ℝ}
    (hne : T.Nonempty) (hbdd : BddAbove T) : sSup ((fun r ↦ c * r) '' T) = c * sSup T := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_img : BddAbove ((fun r ↦ c * r) '' T) :=
    ⟨c * B, by rintro _ ⟨r, hr, rfl⟩; exact mul_le_mul_of_nonneg_left (hB hr) hc.le⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨r, hr, h⟩ ↦
    h ▸ mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ hr) hc.le) ?_
  rw [← le_div_iff₀' hc]
  exact csSup_le hne fun r hr ↦ (le_div_iff₀' hc).mpr (le_csSup hbdd_img ⟨r, hr, rfl⟩)
/-- Perturbation-matrix reformulation of the symmetric-prior detection-perception problem: for
nonempty $S$, probability distribution $Q_X$, and $\alpha_p \ge 0$, the supremum of
$\mathrm{TV}(Q_{X \mid S}, Q_X \mid P_S)$ equals $(2 |S|)^{-1}$ times the supremum of $\|V\|_{1,1}$
over `IsFeasiblePerturbationMatrix QX (2 * αp) V`. -/
theorem sup_tvInfo_eq_sup_matrixL1Norm [Fintype S] [Nonempty S] [Fintype X]
    {QX : X → ℝ} (hQX : IsProbDist QX) {αp : ℝ} (hαp : 0 ≤ αp) :
    sSup ((fun QXS ↦ tvInfo (unifProbDist S) QXS QX) ''
        {QXS | IsDiscreteMarkovKernel QXS ∧
          finTvDist (marginalWatermarkDist (unifProbDist S) QXS) QX ≤ αp}) =
      (1 / (2 * (Fintype.card S : ℝ))) *
        sSup ((fun V : S → X → ℝ ↦ matrixL1Norm V) ''
          {V | IsFeasiblePerturbationMatrix QX (2 * αp) V}) := by
  let c : ℝ := 1 / (2 * (Fintype.card S : ℝ))
  have hc : 0 < c := by
    have : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos; positivity
  let M : Set (S → X → ℝ) := {V | IsFeasiblePerturbationMatrix QX (2 * αp) V}
  have hzero_mem : (fun (_ : S) (_ : X) ↦ (0 : ℝ)) ∈ M :=
    ⟨fun _ x ↦ ⟨by linarith [hQX.nonneg x], by linarith [hQX.le_one x]⟩,
      fun _ ↦ by simp, by simp [hαp]⟩
  rw [show ((fun QXS ↦ tvInfo (unifProbDist S) QXS QX) ''
      {QXS | IsDiscreteMarkovKernel QXS ∧
        finTvDist (marginalWatermarkDist (unifProbDist S) QXS) QX ≤ αp}) =
      (fun r ↦ c * r) '' ((fun V : S → X → ℝ ↦ matrixL1Norm V) '' M) by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨QXS, hK, rfl⟩
      let V : S → X → ℝ := fun s x ↦ QXS s x - QX x
      have hK_eq : QXS = fun s x ↦ QX x + V s x := by ext s x; simp [V]
      refine ⟨matrixL1Norm V, ⟨V, (isFeasiblePerturbationMatrix_iff_kernel hQX αp V).mpr
        (hK_eq ▸ hK), rfl⟩, ?_⟩
      dsimp only; rw [hK_eq, tvInfo_unifProbDist_add_eq_matrixL1Norm]
    · rintro ⟨_, ⟨V, hVM, rfl⟩, rfl⟩
      exact ⟨fun s x ↦ QX x + V s x, (isFeasiblePerturbationMatrix_iff_kernel hQX αp V).mp hVM,
        tvInfo_unifProbDist_add_eq_matrixL1Norm QX V⟩]
  exact csSup_image_mul_pos hc ⟨_, ⟨_, hzero_mem, rfl⟩⟩
    (bddAbove_matrixL1Norm_feasible hQX (2 * αp))
/-- Joint epigraph feasibility predicate for $(V, Z)$ extending `IsFeasiblePerturbationMatrix` by
$-V(s, x) \le Z(s, x)$, $V(s, x) \le Z(s, x)$, and $0 \le Z(s, x)$. -/
def IsFeasibleEpigraphPair [Fintype S] [Fintype X] (QX : X → ℝ) (α_l1 : ℝ)
    (V Z : S → X → ℝ) : Prop :=
  IsFeasiblePerturbationMatrix QX α_l1 V ∧ ∀ s x, -V s x ≤ Z s x ∧ V s x ≤ Z s x ∧ 0 ≤ Z s x
lemma isFeasibleEpigraphPair_def [Fintype S] [Fintype X] (QX : X → ℝ) (α_l1 : ℝ)
    (V Z : S → X → ℝ) : IsFeasibleEpigraphPair QX α_l1 V Z =
      (IsFeasiblePerturbationMatrix QX α_l1 V ∧
        ∀ s x, -V s x ≤ Z s x ∧ V s x ≤ Z s x ∧ 0 ≤ Z s x) := rfl
@[simp, grind =] lemma isFeasibleEpigraphPair_iff [Fintype S] [Fintype X]
    {QX : X → ℝ} {α_l1 : ℝ} {V Z : S → X → ℝ} : IsFeasibleEpigraphPair QX α_l1 V Z ↔
      IsFeasiblePerturbationMatrix QX α_l1 V ∧
        ∀ s x, -V s x ≤ Z s x ∧ V s x ≤ Z s x ∧ 0 ≤ Z s x := Iff.rfl
/-- Pointwise absolute value $Z(s, x) = |V(s, x)|$ is the componentwise minimal matrix satisfying
$-V \le Z$, $V \le Z$, $0 \le Z$, with entrywise sum equal to `matrixL1Norm V`. -/
theorem abs_eq_epigraph_min [Fintype S] [Fintype X] (V : S → X → ℝ) :
    (∀ s x, -V s x ≤ |V s x| ∧ V s x ≤ |V s x| ∧ 0 ≤ |V s x|) ∧
      (∀ Z : S → X → ℝ, (∀ s x, -V s x ≤ Z s x ∧ V s x ≤ Z s x) → ∀ s x, |V s x| ≤ Z s x) ∧
      (∑ s : S, ∑ x : X, |V s x|) = matrixL1Norm V :=
  ⟨fun s x ↦ ⟨neg_le_abs (V s x), le_abs_self (V s x), abs_nonneg (V s x)⟩,
    fun Z hZ s x ↦ abs_le.mpr ⟨by linarith [(hZ s x).1], (hZ s x).2⟩, rfl⟩
/-- Epigraph reformulation equivalence: introducing the auxiliary epigraph variable $Z$ leaves the
perturbation-matrix supremum of `matrixL1Norm` unchanged. -/
theorem sup_matrixL1Norm_eq_sup_epigraph [Fintype S] [Fintype X] (QX : X → ℝ) (α_l1 : ℝ) :
    sSup ((fun V : S → X → ℝ ↦ matrixL1Norm V) '' {V | IsFeasiblePerturbationMatrix QX α_l1 V}) =
      sSup ((fun p : (S → X → ℝ) × (S → X → ℝ) ↦ matrixL1Norm p.1) ''
        {p | IsFeasibleEpigraphPair QX α_l1 p.1 p.2}) := by
  congr 1; ext r; refine ⟨?_, ?_⟩
  · rintro ⟨V, hV, rfl⟩; exact ⟨(V, fun s x ↦ |V s x|), ⟨hV, (abs_eq_epigraph_min V).1⟩, rfl⟩
  · rintro ⟨⟨V, Z⟩, ⟨hV, _⟩, rfl⟩; exact ⟨V, hV, rfl⟩
end MatrixAndEpigraphReformulation

end Papers.arxiv_2505_08878
