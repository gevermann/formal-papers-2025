/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.DecreasingPoisson
public import Papers.arxiv_2504_19428.SingleFounderSampling

/-!
# The Infinite-Horizon ($T_1 \to \infty$) Limit of Ancestors and Coalescent Times

Formalizes the $T_1 \to \infty$ limiting population and finite-sample ancestor distributions,
marginal and joint coalescent densities, and explicit decreasing-intensity Poisson random measure
realization via `fellerInvBetaTimeChange` for the single-founder Feller branching diffusion in
Burden and Griffiths, *The Feller diffusion conditioned on a single ancestral founder*
(`arXiv:2504.19428`), proved under standard Lean axioms in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Limiting ancestor distributions and measures:
  `Papers.«arxiv-2504.19428».infT1AncestorProb`,
  `Papers.«arxiv-2504.19428».hasSum_infT1AncestorProb`,
  `Papers.«arxiv-2504.19428».infT1AncestorMeasure`,
  `Papers.«arxiv-2504.19428».infT1AncestorMeasure_singleton`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_infT1AncestorMeasure`,
  `Papers.«arxiv-2504.19428».tendsto_singleFounderAncestorProb_atTop`,
  `Papers.«arxiv-2504.19428».infT1SampleAncestorProb`,
  `Papers.«arxiv-2504.19428».infT1SampleAncestorProb_eq_kummer`,
  `Papers.«arxiv-2504.19428».sum_infT1SampleAncestorProb`,
  `Papers.«arxiv-2504.19428».tendsto_singleFounderSampleAncestorProb_atTop`.
* Limiting coalescent densities and Poisson random measure realization:
  `Papers.«arxiv-2504.19428».infT1CoalescentDensity`,
  `Papers.«arxiv-2504.19428».infT1JointCoalescentDensity`,
  `Papers.«arxiv-2504.19428».tendsto_singleFounderCoalescentDensity_atTop`,
  `Papers.«arxiv-2504.19428».tendsto_singleFounderJointCoalescentDensity_atTop`,
  `Papers.«arxiv-2504.19428».exists_infT1TimeChange`,
  `Papers.«arxiv-2504.19428».hasLaw_infT1_ancestorCount`,
  `Papers.«arxiv-2504.19428».hasLaw_infT1_coalescentTime`,
  `Papers.«arxiv-2504.19428».hasLaw_infT1_jointCoalescentTimes`,
  `Papers.«arxiv-2504.19428».integral_infT1CoalescentDensity_eq_one`,
  `Papers.«arxiv-2504.19428».integral_infT1JointCoalescentDensity_eq_one`.

## Source correspondence

* Section 4 (`\label{sec:TInfLimit}`, `\label{theorem:infT1Distribs}`):
  - `\label{numberOfAncestors}`: `infT1AncestorProb`, `hasSum_infT1AncestorProb`,
    `infT1AncestorMeasure`, `tendsto_singleFounderAncestorProb_atTop`,
    `infT1SampleAncestorProb`, `infT1SampleAncestorProb_eq_kummer`,
    `sum_infT1SampleAncestorProb`, `tendsto_singleFounderSampleAncestorProb_atTop`.
  - `\label{fTkInfT1}`, `\label{joint_fTkInfT1}`: `infT1CoalescentDensity`,
    `infT1JointCoalescentDensity`, `tendsto_singleFounderCoalescentDensity_atTop`,
    `tendsto_singleFounderJointCoalescentDensity_atTop`, `exists_infT1TimeChange`,
    `hasLaw_infT1_ancestorCount`, `hasLaw_infT1_coalescentTime`,
    `hasLaw_infT1_jointCoalescentTimes`, `integral_infT1CoalescentDensity_eq_one`,
    `integral_infT1JointCoalescentDensity_eq_one`.

-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2504_19428

/-! ### Limiting Ancestor Probabilities and Measures ($T_1 \to \infty$) -/

/-- Limiting probability that a population $X(t) = x$ descended from a single founder infinitely
far in the past has $k$ ancestors at time $s > 0$ in the past: a shifted Poisson probability
supported on $k \ge 1$ with parameter $x / \beta(s; |\alpha|)$. -/
def infT1AncestorProb (α x s : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k then
    (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-x / fellerBeta |α| s)
  else 0

/-- Definitional unfolding of `infT1AncestorProb`. -/
theorem infT1AncestorProb_def (α x s : ℝ) (k : ℕ) :
    infT1AncestorProb α x s k =
      if 1 ≤ k then
        (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-x / fellerBeta |α| s)
      else 0 := (rfl)

@[simp, grind =]
theorem infT1AncestorProb_of_pos (α x s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    infT1AncestorProb α x s k =
      (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-x / fellerBeta |α| s) := by
  simp [infT1AncestorProb_def, hk]

@[simp, grind =]
theorem infT1AncestorProb_zero (α x s : ℝ) : infT1AncestorProb α x s 0 = 0 := by
  simp [infT1AncestorProb_def]

/-- Nonnegativity of `infT1AncestorProb` for $x \ge 0$ and $s > 0$. -/
theorem infT1AncestorProb_nonneg (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (k : ℕ) :
    0 ≤ infT1AncestorProb α x s k := by
  rw [infT1AncestorProb_def]; split_ifs
  · have hβ := fellerBeta_pos |α| hs; positivity
  · exact le_rfl

/-- Normalization of `infT1AncestorProb`: for $x \ge 0$ and $s > 0$,
$\sum_{k = 0}^\infty \mathbb{P}(M_\infty(s; x) = k) = 1$. -/
theorem hasSum_infT1AncestorProb (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    HasSum (infT1AncestorProb α x s) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, infT1AncestorProb_zero, sub_zero]
  let y : ℝ≥0 := (x / fellerBeta |α| s).toNNReal
  have hy : (y : ℝ) = x / fellerBeta |α| s :=
    Real.coe_toNNReal _ (div_nonneg hx (fellerBeta_pos |α| hs).le)
  have hE : HasSum (fun j : ℕ ↦ ((y : ℝ) ^ j / (j ! : ℝ)) * Real.exp (-(y : ℝ)))
      (Real.exp (y : ℝ) * Real.exp (-(y : ℝ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (y : ℝ)).mul_right (Real.exp (-(y : ℝ)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hE
  refine hE.congr_fun fun j ↦ ?_
  rw [infT1AncestorProb_of_pos α x s (Nat.succ_le_succ (Nat.zero_le j)), Nat.succ_sub_one, hy]
  simp [neg_div]

/-- Shifted-Poisson probability measure on $\mathbb{N}$ for the limiting ancestor count
$M_\infty(s; x)$. -/
def infT1AncestorMeasure (α x s : ℝ) : Measure ℕ :=
  (poissonMeasure (Real.toNNReal (x / fellerBeta |α| s))).map (· + 1)

/-- Definitional unfolding of `infT1AncestorMeasure`. -/
theorem infT1AncestorMeasure_def (α x s : ℝ) :
    infT1AncestorMeasure α x s =
      (poissonMeasure (Real.toNNReal (x / fellerBeta |α| s))).map (· + 1) :=
  (rfl)

/-- Singleton masses of `infT1AncestorMeasure` for $x \ge 0$ and $s > 0$. -/
theorem infT1AncestorMeasure_singleton (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (k : ℕ) :
    infT1AncestorMeasure α x s {k} = ENNReal.ofReal (infT1AncestorProb α x s k) := by
  have hm : Measurable (fun n : ℕ ↦ n + 1) := measurable_id.add_const 1
  have hβ := fellerBeta_pos |α| hs
  rw [infT1AncestorMeasure_def, Measure.map_apply hm (measurableSet_singleton k)]
  cases k with
  | zero =>
    rw [show (fun n : ℕ ↦ n + 1) ⁻¹' {0} = ∅ by ext n; simp]; simp
  | succ m =>
    rw [show (fun n : ℕ ↦ n + 1) ⁻¹' {m + 1} = {m} by ext n; simp, poissonMeasure_singleton,
      infT1AncestorProb_of_pos α x s (Nat.succ_le_succ (Nat.zero_le m)), Nat.succ_sub_one,
      Real.coe_toNNReal _ (div_nonneg hx hβ.le), neg_div]
    congr 1; ring

/-- For $x \ge 0$ and $s > 0$, `infT1AncestorMeasure α x s` is a probability measure on
$\mathbb{N}$. -/
theorem isProbabilityMeasure_infT1AncestorMeasure (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    IsProbabilityMeasure (infT1AncestorMeasure α x s) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set ℕ) = ⋃ k : ℕ, {k} by ext k; simp,
    measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun k ↦ measurableSet_singleton k)]
  simp_rw [infT1AncestorMeasure_singleton α hx hs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (infT1AncestorProb_nonneg α hx hs)
      (hasSum_infT1AncestorProb α hx hs).summable,
    (hasSum_infT1AncestorProb α hx hs).tsum_eq, ENNReal.ofReal_one]

private lemma tendsto_singleFounderEta_atTop (α s : ℝ) :
    Tendsto (fun t ↦ singleFounderEta α s t) atTop (𝓝 (fellerBeta |α| s)⁻¹) := by
  have h := (tendsto_const_nhds (x := (fellerBeta |α| s)⁻¹)).sub
    (tendsto_inv_fellerBeta_abs_atTop α)
  simpa only [sub_zero, singleFounderEta_def] using h

private lemma tendsto_mul_singleFounderEta_atTop (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    Tendsto (fun t ↦ x * singleFounderEta α s t) atTop (𝓝 (x / fellerBeta |α| s)) := by
  have hx0 : Tendsto (fun t ↦ x / fellerBeta |α| t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [div_eq_mul_inv] using (tendsto_inv_fellerBeta_abs_atTop α).const_mul x
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_pos hx (fellerBeta_pos |α| ht)
  have hsub : Tendsto (fun t ↦ x / fellerBeta |α| s - x / fellerBeta |α| t) atTop
      (𝓝 (x / fellerBeta |α| s)) := by
    simpa using (tendsto_const_nhds (x := x / fellerBeta |α| s)).sub
      (hx0.mono_right nhdsWithin_le_nhds)
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop s] with t ht
  rw [singleFounderEta_eq_alpha α hs (lt_trans hs ht),
    inv_fellerBeta_sub_abs α hs (lt_trans hs ht)]
  ring

/-- Convergence as $T_1 = t \to \infty$ of the single-founder population ancestor probability to
`infT1AncestorProb`: for $\alpha \in \mathbb{R}$, $x > 0$, $s > 0$, and $k \in \mathbb{N}$,
$$\lim_{t \to \infty} \mathbb{P}(A_\infty(s) = k \mid T_1 = t, X(t) = x) =
\mathbb{P}(M_\infty(s; x) = k).$$ -/
theorem tendsto_singleFounderAncestorProb_atTop (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s)
    (k : ℕ) :
    Tendsto (fun t ↦ singleFounderAncestorProb α t x s k) atTop
      (𝓝 (infT1AncestorProb α x s k)) := by
  have hη := tendsto_mul_singleFounderEta_atTop α hx hs
  by_cases hk : 1 ≤ k
  · simp_rw [singleFounderAncestorProb_of_pos α _ x s hk]
    rw [infT1AncestorProb_of_pos α x s hk]
    have hpow := (hη.pow (k - 1)).div_const ((k - 1)! : ℝ)
    have hexp : Tendsto (fun t ↦ Real.exp (-(x * singleFounderEta α s t))) atTop
        (𝓝 (Real.exp (-(x / fellerBeta |α| s)))) :=
      (Real.continuous_exp.tendsto _).comp hη.neg
    simpa only [neg_div] using hpow.mul hexp
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-! ### Limiting Finite-Sample Ancestor Probabilities ($T_1 \to \infty$) -/

/-- Limiting finite-sample ancestor probability $\mathbb{P}(M_n(s; x) = k)$ for $1 \le k \le n$:
the sampling kernel `samplingAncestorProb` mixed against `infT1AncestorProb`. -/
def infT1SampleAncestorProb (α x s : ℝ) (n k : ℕ) : ℝ :=
  ∑' l : ℕ, samplingAncestorProb n l k * infT1AncestorProb α x s l

/-- Definitional unfolding of `infT1SampleAncestorProb`. -/
theorem infT1SampleAncestorProb_def (α x s : ℝ) (n k : ℕ) :
    infT1SampleAncestorProb α x s n k =
      ∑' l : ℕ, samplingAncestorProb n l k * infT1AncestorProb α x s l := (rfl)

/-- Kummer confluent hypergeometric closed form for `infT1SampleAncestorProb`: for $x \ge 0$,
$s > 0$, and $1 \le k \le n$,
$$\mathbb{P}(M_n(s; x) = k) = \frac{n_{[k]}}{n_{(k)} (k - 1)!}
\left(\frac{x}{\beta(s; |\alpha|)}\right)^{k - 1} e^{-x / \beta(s; |\alpha|)}
{}_1F_1\!\left(k + 1;\, k + n;\, \frac{x}{\beta(s; |\alpha|)}\right).$$ -/
theorem infT1SampleAncestorProb_eq_kummer (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    infT1SampleAncestorProb α x s n k =
      (n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
        (x / fellerBeta |α| s) ^ (k - 1) * Real.exp (-x / fellerBeta |α| s) *
        Real.kummerM (k + 1 : ℝ) (k + n : ℝ) (x / fellerBeta |α| s) := by
  let y : ℝ≥0 := (x / fellerBeta |α| s).toNNReal
  have hy : (y : ℝ) = x / fellerBeta |α| s :=
    Real.coe_toNNReal _ (div_nonneg hx (fellerBeta_pos |α| hs).le)
  rw [infT1SampleAncestorProb_def, neg_div, ← hy]
  simp_rw [infT1AncestorProb_def, neg_div, ← hy]
  exact tsum_samplingAncestorProb_shiftedPoisson hk1 hkn (y : ℝ)

/-- Nonnegativity of `infT1SampleAncestorProb` for $x \ge 0$ and $s > 0$. -/
theorem infT1SampleAncestorProb_nonneg (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (n k : ℕ) :
    0 ≤ infT1SampleAncestorProb α x s n k := by
  rw [infT1SampleAncestorProb_def]
  exact tsum_nonneg fun l ↦ mul_nonneg (samplingAncestorProb_nonneg n l k)
    (infT1AncestorProb_nonneg α hx hs l)

/-- Normalization of `infT1SampleAncestorProb`: for $x \ge 0$, $s > 0$, and $n \ge 1$,
probabilities over $k \in \{1, \ldots, n\}$ sum to $1$. -/
theorem sum_infT1SampleAncestorProb (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, infT1SampleAncestorProb α x s n k = 1 := by
  simp_rw [infT1SampleAncestorProb_def]
  rw [← Summable.tsum_finsetSum fun k hk ↦ ?_]
  · have hsum_l : ∀ l : ℕ,
        ∑ k ∈ Finset.Icc 1 n, samplingAncestorProb n l k * infT1AncestorProb α x s l =
          infT1AncestorProb α x s l := fun l ↦ by
      rw [← Finset.sum_mul]
      cases l with
      | zero => simp
      | succ m =>
        have hsum_eq : ∑ k ∈ Finset.Icc 1 n, samplingAncestorProb n (m + 1) k =
            ∑ k ∈ Finset.Icc 1 (min (m + 1) n), samplingAncestorProb n (m + 1) k := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right _ _))
            fun k hk hnot ↦ ?_
          rw [Finset.mem_Icc] at hk hnot; exact samplingAncestorProb_eq_zero_of_not_mem (by omega)
        rw [hsum_eq, sum_samplingAncestorProb hn (Nat.succ_le_succ (Nat.zero_le m)), one_mul]
    simp_rw [hsum_l]; exact (hasSum_infT1AncestorProb α hx hs).tsum_eq
  · rw [Finset.mem_Icc] at hk
    simp_rw [infT1AncestorProb_def]
    exact (hasSum_samplingAncestorProb_shiftedPoisson hk.1 hk.2
      (x / fellerBeta |α| s)).congr_fun
      (fun l ↦ by simp [neg_div]) |>.summable

/-- Convergence as $T_1 = t \to \infty$ of the single-founder finite-sample ancestor probability to
`infT1SampleAncestorProb`: for $\alpha \in \mathbb{R}$, $x > 0$, $s > 0$, and $1 \le k \le n$,
$$\lim_{t \to \infty} \mathbb{P}(A_n(s) = k \mid T_1 = t, X(t) = x) =
\mathbb{P}(M_n(s; x) = k).$$ -/
theorem tendsto_singleFounderSampleAncestorProb_atTop (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Tendsto (fun t ↦ singleFounderSampleAncestorProb α t x s n k) atTop
      (𝓝 (infT1SampleAncestorProb α x s n k)) := by
  have hev : (fun t ↦ singleFounderSampleAncestorProb α t x s n k) =ᶠ[atTop] fun t ↦
      (n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
        (x * singleFounderEta α s t) ^ (k - 1) * Real.exp (-(x * singleFounderEta α s t)) *
        Real.kummerM (k + 1 : ℝ) (k + n : ℝ) (x * singleFounderEta α s t) := by
    filter_upwards [eventually_ge_atTop s] with t hst
    exact theorem_AnSample α hx.le hs hst hk1 hkn
  refine Tendsto.congr' hev.symm ?_
  rw [infT1SampleAncestorProb_eq_kummer α hx.le hs hk1 hkn]
  have hη := tendsto_mul_singleFounderEta_atTop α hx hs
  have hpref : Tendsto (fun t ↦
      (n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
        (x * singleFounderEta α s t) ^ (k - 1) * Real.exp (-(x * singleFounderEta α s t))) atTop
      (𝓝 ((n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
        (x / fellerBeta |α| s) ^ (k - 1) * Real.exp (-(x / fellerBeta |α| s)))) :=
    (((hη.pow (k - 1)).const_mul _).mul ((Real.continuous_exp.tendsto _).comp hη.neg))
  have hK : Tendsto (fun t ↦ Real.kummerM (k + 1 : ℝ) (k + n : ℝ) (x * singleFounderEta α s t))
      atTop (𝓝 (Real.kummerM (k + 1 : ℝ) (k + n : ℝ) (x / fellerBeta |α| s))) := by
    have hcont : Continuous (fun z : ℝ ↦ Real.kummerM (k + 1 : ℝ) (k + n : ℝ) z) :=
      Real.continuous_kummerM (k + 1 : ℝ) fun m ↦ by positivity
    exact (hcont.tendsto _).comp hη
  simpa only [neg_div] using hpref.mul hK

/-! ### Limiting Coalescent Densities and Poisson Realization ($T_1 \to \infty$) -/

/-- Limiting marginal density of the $k$-th coalescent time $T_k$ ($k \ge 2$) as $T_1 \to \infty$,
supported on $s > 0$:
$$f_{T_k}^{\mathrm{inf}\,T_1}(s; x) = \frac{1}{(k - 2)!}
\left(\frac{x}{\beta(s; |\alpha|)}\right)^{k - 2} \frac{x\,\mu(s; |\alpha|)}{2\beta(s; |\alpha|)}
e^{-x / \beta(s; |\alpha|)}.$$ -/
def infT1CoalescentDensity (α x : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if 2 ≤ k ∧ 0 < s then
    (x / fellerBeta |α| s) ^ (k - 2) / ((k - 2)! : ℝ) *
      (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s)
  else 0

/-- Definitional unfolding of `infT1CoalescentDensity`. -/
theorem infT1CoalescentDensity_def (α x : ℝ) (k : ℕ) (s : ℝ) :
    infT1CoalescentDensity α x k s =
      if 2 ≤ k ∧ 0 < s then
        (x / fellerBeta |α| s) ^ (k - 2) / ((k - 2)! : ℝ) *
          (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s)
      else 0 := (rfl)

@[simp, grind =]
theorem infT1CoalescentDensity_of_mem (α x : ℝ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s) :
    infT1CoalescentDensity α x k s =
      (x / fellerBeta |α| s) ^ (k - 2) / ((k - 2)! : ℝ) *
        (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s) := by
  simp [infT1CoalescentDensity_def, hk, hs]

/-- Nonnegativity of `infT1CoalescentDensity` for $x \ge 0$. -/
theorem infT1CoalescentDensity_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (s : ℝ) :
    0 ≤ infT1CoalescentDensity α x k s := by
  rw [infT1CoalescentDensity_def]; split_ifs with h
  · have hμ := fellerMu_pos |α| h.2; have hβ := fellerBeta_pos |α| h.2; positivity
  · exact le_rfl

/-- Limiting joint density of $(T_2, \ldots, T_k)$ ($k \ge 2$) as $T_1 \to \infty$, supported on
`orderedAntiPos (k - 1)`. -/
def infT1JointCoalescentDensity (α x : ℝ) (k : ℕ) (hk : 2 ≤ k) (s : Fin (k - 1) → ℝ) : ℝ := by
  classical
  exact if s ∈ orderedAntiPos (k - 1) then
    (∏ j : Fin (k - 1), x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
      Real.exp (-x / fellerBeta |α| (s ⟨k - 2, by omega⟩))
  else 0

/-- Definitional unfolding of `infT1JointCoalescentDensity`. -/
theorem infT1JointCoalescentDensity_def (α x : ℝ) (k : ℕ) (hk : 2 ≤ k) (s : Fin (k - 1) → ℝ) :
    infT1JointCoalescentDensity α x k hk s =
      (orderedAntiPos (k - 1)).indicator
        (fun v ↦ (∏ j : Fin (k - 1), x * fellerMu |α| (v j) / (2 * fellerBeta |α| (v j))) *
          Real.exp (-x / fellerBeta |α| (v ⟨k - 2, by omega⟩))) s := by
  classical
  change (if s ∈ orderedAntiPos (k - 1) then _ else 0) = _
  rw [Set.indicator]

@[simp, grind =]
theorem infT1JointCoalescentDensity_of_mem (α x : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∈ orderedAntiPos (k - 1)) :
    infT1JointCoalescentDensity α x k hk s =
      (∏ j : Fin (k - 1), x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
        Real.exp (-x / fellerBeta |α| (s ⟨k - 2, by omega⟩)) := by
  rw [infT1JointCoalescentDensity_def, Set.indicator_of_mem hs]

/-- `infT1JointCoalescentDensity` vanishes outside `orderedAntiPos (k - 1)`. -/
theorem infT1JointCoalescentDensity_of_notMem (α x : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∉ orderedAntiPos (k - 1)) :
    infT1JointCoalescentDensity α x k hk s = 0 := by
  rw [infT1JointCoalescentDensity_def, Set.indicator_of_notMem hs]

/-- Nonnegativity of `infT1JointCoalescentDensity` for $x \ge 0$. -/
theorem infT1JointCoalescentDensity_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℝ) : 0 ≤ infT1JointCoalescentDensity α x k hk s := by
  by_cases hs : s ∈ orderedAntiPos (k - 1)
  · rw [infT1JointCoalescentDensity_of_mem α x hk hs]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Real.exp_pos _).le
    have hj := (mem_orderedAntiPos_iff.mp hs).1 j
    have hμ := fellerMu_pos |α| hj; have hβ := fellerBeta_pos |α| hj; positivity
  · rw [infT1JointCoalescentDensity_of_notMem α x hk hs]

/-- Convergence as $T_1 = t \to \infty$ of the marginal coalescent density: for $k \ge 2$ and
$s > 0$,
$$\lim_{t \to \infty} f_{T_k \mid T_1 = t, X(t) = x}(s) = f_{T_k}^{\mathrm{inf}\,T_1}(s; x).$$ -/
theorem tendsto_singleFounderCoalescentDensity_atTop (α x : ℝ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : 0 < s) :
    Tendsto (fun t ↦ singleFounderCoalescentDensity α t x k s) atTop
      (𝓝 (infT1CoalescentDensity α x k s)) := by
  have hev : (fun t ↦ singleFounderCoalescentDensity α t x k s) =ᶠ[atTop] fun t ↦
      (x * singleFounderEta α s t) ^ (k - 2) / ((k - 2)! : ℝ) *
        (x * fellerMu |α| s / (2 * fellerBeta |α| s)) *
        Real.exp (-(x * singleFounderEta α s t)) := by
    filter_upwards [eventually_gt_atTop s] with t ht
    exact singleFounderCoalescentDensity_of_mem α t x hk hs ht
  refine Tendsto.congr' hev.symm ?_
  rw [infT1CoalescentDensity_of_mem α x hk hs]
  have hη := (tendsto_singleFounderEta_atTop α s).const_mul x
  have h1 := ((hη.pow (k - 2)).div_const ((k - 2)! : ℝ)).mul_const
    (x * fellerMu |α| s / (2 * fellerBeta |α| s))
  have hexp : Tendsto (fun t ↦ Real.exp (-(x * singleFounderEta α s t))) atTop
      (𝓝 (Real.exp (-(x * (fellerBeta |α| s)⁻¹)))) :=
    (Real.continuous_exp.tendsto _).comp hη.neg
  simpa only [← div_eq_mul_inv, neg_div] using h1.mul hexp

/-- Convergence as $T_1 = t \to \infty$ of the joint coalescent density: for $k \ge 2$ and
$s \in \mathrm{orderedAntiPos}\,(k - 1)$,
$$\lim_{t \to \infty} f_{T_2, \ldots, T_k \mid T_1 = t, X(t) = x}(s) =
f_{T_2, \ldots, T_k}^{\mathrm{inf}\,T_1}(s; x).$$ -/
theorem tendsto_singleFounderJointCoalescentDensity_atTop (α x : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∈ orderedAntiPos (k - 1)) :
    Tendsto (fun t ↦ singleFounderJointCoalescentDensity α t x k hk s) atTop
      (𝓝 (infT1JointCoalescentDensity α x k hk s)) := by
  have hmem := mem_orderedAntiPos_iff.mp hs
  let i0 : Fin (k - 1) := ⟨0, by omega⟩
  let t₀ : ℝ := s i0
  have hev : (fun t ↦ singleFounderJointCoalescentDensity α t x k hk s) =ᶠ[atTop] fun t ↦
      (∏ j : Fin (k - 1), x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
        Real.exp (-(x * singleFounderEta α (s ⟨k - 2, by omega⟩) t)) := by
    filter_upwards [eventually_gt_atTop t₀] with t ht
    have hs_int : s ∈ orderedAntiInterval t (k - 1) := by
      refine mem_orderedAntiInterval_iff.mpr ⟨fun j ↦ ⟨hmem.1 j, ?_⟩, hmem.2⟩
      rcases eq_or_lt_of_le (show (i0 : Fin (k - 1)) ≤ j from Nat.zero_le _) with rfl | hj_pos
      · exact ht
      · exact (hmem.2 hj_pos).trans ht
    exact singleFounderJointCoalescentDensity_of_mem α t x hk hs_int
  refine Tendsto.congr' hev.symm ?_
  rw [infT1JointCoalescentDensity_of_mem α x hk hs]
  have hη := (tendsto_singleFounderEta_atTop α (s ⟨k - 2, by omega⟩)).const_mul x
  have hexp : Tendsto (fun t ↦ Real.exp (-(x * singleFounderEta α (s ⟨k - 2, by omega⟩) t)))
      atTop (𝓝 (Real.exp (-(x * (fellerBeta |α| (s ⟨k - 2, by omega⟩))⁻¹)))) :=
    (Real.continuous_exp.tendsto _).comp hη.neg
  simpa only [← div_eq_mul_inv, neg_div] using
    hexp.const_mul (∏ j : Fin (k - 1), x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j)))

private lemma infT1Phi_deriv (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ s > 0, HasDerivAt (fun u ↦ x / fellerBeta |α| u)
        (-(x * fellerMu |α| s / (2 * fellerBeta |α| s))) s ∧
      0 < x * fellerMu |α| s / (2 * fellerBeta |α| s) := by
  intro s hs
  have h1 : HasDerivAt (fun u ↦ x * (fellerBeta |α| u)⁻¹)
      (x * -(fellerMu |α| s / (2 * fellerBeta |α| s))) s :=
    (hasDerivAt_inv_fellerBeta |α| hs).const_mul x
  have hfun : (fun u ↦ x * (fellerBeta |α| u)⁻¹) = fun u ↦ x / fellerBeta |α| u := by
    ext u; rw [div_eq_mul_inv]
  rw [hfun] at h1
  have hderiv : x * -(fellerMu |α| s / (2 * fellerBeta |α| s)) =
      -(x * fellerMu |α| s / (2 * fellerBeta |α| s)) := by ring
  rw [hderiv] at h1
  have hμ := fellerMu_pos |α| hs; have hβ := fellerBeta_pos |α| hs
  exact ⟨h1, by positivity⟩

private lemma infT1Phi_nhdsGT_zero (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun u ↦ x / fellerBeta |α| u) (𝓝[>] 0) atTop := by
  refine ((tendsto_inv_fellerBeta_nhdsGT_zero |α|).const_mul_atTop hx).congr fun u ↦ ?_
  rw [div_eq_mul_inv, mul_comm]

private lemma infT1Phi_atTop (α : ℝ) (x : ℝ) :
    Tendsto (fun u ↦ x / fellerBeta |α| u) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_fellerBeta_abs_atTop α).const_mul x

/-- Existence of the monotone time-change $G : (0, \infty) \to (0, \infty)$ inverting
$\Phi(s) = x / \beta(s; |\alpha|)$ for the $T_1 \to \infty$ limiting coalescent process. -/
theorem exists_infT1TimeChange (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ G : ℝ → ℝ,
      Measurable G ∧ ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) ∧
      (∀ u > 0, 0 < G u) ∧ (∀ s > 0, G (x / fellerBeta |α| s) = s) ∧
      (∀ u > 0, x / fellerBeta |α| (G u) = u) :=
  ⟨fellerInvBetaTimeChange α x, measurable_fellerInvBetaTimeChange α x,
    continuousOn_fellerInvBetaTimeChange α hx, strictAntiOn_fellerInvBetaTimeChange α hx,
    fun _ hu ↦ fellerInvBetaTimeChange_pos α hx hu,
    fun _ hs ↦ fellerInvBetaTimeChange_left α hx hs,
    fun _ hu ↦ fellerInvBetaTimeChange_right α hx hu⟩

/-- Shifted-Poisson law of $M_\infty(s; x) = 1 + N((s, \infty))$ realized via the explicit
decreasing time-change `fellerInvBetaTimeChange α x` of a unit-rate Poisson random measure `M` on
`ℝ≥0`. -/
theorem hasLaw_infT1_ancestorCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    HasLaw
      (fun ω ↦ 1 +
        ⌊(((M ω).map fun u : ℝ≥0 ↦ fellerInvBetaTimeChange α x (u : ℝ)) (Ioi s)).toNNReal⌋₊)
      (infT1AncestorMeasure α x s) P := by
  have hm : Measurable (fun n : ℕ ↦ 1 + n) := measurable_const.add measurable_id
  have hcnt := hasLaw_decreasing_count_Ioi hM (infT1Phi_deriv α hx) (infT1Phi_nhdsGT_zero α hx)
    (infT1Phi_atTop α x) (measurable_fellerInvBetaTimeChange α x)
    (fun _ hu ↦ fellerInvBetaTimeChange_pos α hx hu)
    (fun _ hs' ↦ fellerInvBetaTimeChange_left α hx hs')
    (fun _ hu ↦ fellerInvBetaTimeChange_right α hx hu) hs
  have hcomp := (hasLaw_map (P := poissonMeasure (x / fellerBeta |α| s).toNNReal)
    hm.aemeasurable).comp hcnt
  rw [infT1AncestorMeasure_def]
  have hmap_eq : (poissonMeasure (x / fellerBeta |α| s).toNNReal).map (fun n ↦ 1 + n) =
      (poissonMeasure (x / fellerBeta |α| s).toNNReal).map (· + 1) := by
    congr 1; funext n; omega
  rw [← hmap_eq]
  exact hcomp

/-- Marginal density law of the limiting coalescent time
$T_k = \text{`fellerInvBetaTimeChange α x`}((M(\omega)).\text{occurrenceTime}(k - 2))$ ($k \ge 2$)
as a pushforward of a unit-rate Poisson random measure on `ℝ≥0`. -/
theorem hasLaw_infT1_coalescentTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k) :
    HasLaw (fun ω ↦ fellerInvBetaTimeChange α x ((M ω).occurrenceTime (k - 2)).toReal)
      (volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (infT1CoalescentDensity α x k s)) P := by
  have hlaw := hasLaw_decreasing_time_Ioi hM (infT1Phi_deriv α hx) (infT1Phi_nhdsGT_zero α hx)
    (infT1Phi_atTop α x) (measurable_fellerInvBetaTimeChange α x)
    (fun _ hs ↦ fellerInvBetaTimeChange_left α hx hs) (k := k - 1) (by omega)
  have heq : (fun s : ℝ ↦ ENNReal.ofReal (if 0 < s then
      (x / fellerBeta |α| s) ^ (k - 1 - 1) / ((k - 1 - 1)! : ℝ) *
        (x * fellerMu |α| s / (2 * fellerBeta |α| s)) *
        Real.exp (-(x / fellerBeta |α| s)) else 0)) =
      fun s : ℝ ↦ ENNReal.ofReal (infT1CoalescentDensity α x k s) := by
    ext s; rw [infT1CoalescentDensity_def]
    simp only [hk, true_and, show k - 1 - 1 = k - 2 by omega, neg_div]
  rw [heq] at hlaw
  simpa only [show k - 1 - 1 = k - 2 by omega] using hlaw

/-- Joint density law of $(T_2, \ldots, T_k)$ ($k \ge 2$) under $T_1 \to \infty$ as a pushforward
of a unit-rate Poisson random measure on `ℝ≥0` along `fellerInvBetaTimeChange α x`. -/
theorem hasLaw_infT1_jointCoalescentTimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k) :
    HasLaw
      (fun ω (i : Fin (k - 1)) ↦ fellerInvBetaTimeChange α x ((M ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun s : Fin (k - 1) → ℝ ↦
        ENNReal.ofReal (infT1JointCoalescentDensity α x k hk s)) P := by
  have hlaw := hasLaw_decreasing_times_joint_Ioi hM (infT1Phi_deriv α hx)
    (infT1Phi_nhdsGT_zero α hx) (infT1Phi_atTop α x) (measurable_fellerInvBetaTimeChange α x)
    (fun _ hs ↦ fellerInvBetaTimeChange_left α hx hs)
    (fun _ hu ↦ fellerInvBetaTimeChange_right α hx hu) (k := k - 1) (by omega)
  have heq : (fun s : Fin (k - 1) → ℝ ↦ ENNReal.ofReal ((orderedAntiPos (k - 1)).indicator
      (fun v ↦ (∏ j : Fin (k - 1), x * fellerMu |α| (v j) / (2 * fellerBeta |α| (v j))) *
        Real.exp (-(x / fellerBeta |α| (v ⟨k - 1 - 1, by omega⟩)))) s)) =
      fun s : Fin (k - 1) → ℝ ↦ ENNReal.ofReal (infT1JointCoalescentDensity α x k hk s) := by
    ext s; rw [infT1JointCoalescentDensity_def]
    simp only [show k - 1 - 1 = k - 2 by omega, neg_div]
  rwa [heq] at hlaw

private lemma measurable_infT1CoalescentDensity (α x : ℝ) (k : ℕ) :
    Measurable (infT1CoalescentDensity α x k) := by
  by_cases hk : 2 ≤ k
  · have hEq : infT1CoalescentDensity α x k =
        (Set.Ioi (0 : ℝ)).indicator fun s ↦
          (x / fellerBeta |α| s) ^ (k - 2) / ((k - 2)! : ℝ) *
            (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s) := by
      ext s; by_cases hs : 0 < s <;> simp [infT1CoalescentDensity_def, hk, hs]
    rw [hEq]
    have hΦ : Measurable (fun s ↦ x / fellerBeta |α| s) :=
      measurable_const.div (measurable_fellerBeta |α|)
    have hr : Measurable (fun s ↦ x * fellerMu |α| s / (2 * fellerBeta |α| s)) :=
      (measurable_const.mul (measurable_fellerMu |α|)).div
        (measurable_const.mul (measurable_fellerBeta |α|))
    exact ((((hΦ.pow_const (k - 2)).div_const _).mul hr).mul
      (Real.measurable_exp.comp (measurable_const.div (measurable_fellerBeta |α|)))).indicator
      measurableSet_Ioi
  · rw [show infT1CoalescentDensity α x k = fun _ ↦ 0 by
      ext s; simp [infT1CoalescentDensity_def, hk]]
    exact measurable_const

private lemma measurable_infT1JointCoalescentDensity (α x : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    Measurable (infT1JointCoalescentDensity α x k hk) := by
  let last : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hEq : infT1JointCoalescentDensity α x k hk =
      (orderedAntiPos (k - 1)).indicator fun s ↦
        (∏ j : Fin (k - 1), x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
          Real.exp (-x / fellerBeta |α| (s last)) := by ext s; rfl
  rw [hEq]
  refine ((Finset.measurable_prod _ fun j _ ↦ ?_).mul ?_).indicator
    (measurableSet_orderedAntiPos (k - 1))
  · exact (measurable_const.mul ((measurable_fellerMu |α|).comp (measurable_pi_apply j))).div
      (measurable_const.mul ((measurable_fellerBeta |α|).comp (measurable_pi_apply j)))
  · exact Real.measurable_exp.comp
      (measurable_const.div ((measurable_fellerBeta |α|).comp (measurable_pi_apply last)))

/-- Normalization of `infT1CoalescentDensity`: for $k \ge 2$ and $x > 0$,
$\int_0^\infty f_{T_k}^{\mathrm{inf}\,T_1}(s; x)\,ds = 1$. -/
theorem integral_infT1CoalescentDensity_eq_one (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k) :
    ∫ s in Set.Ioi (0 : ℝ), infT1CoalescentDensity α x k s = 1 := by
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  let _ := hM.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : ℝ ↦
      ENNReal.ofReal (infT1CoalescentDensity α x k s)) :=
    (hasLaw_infT1_coalescentTime hM α hx hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : ℝ, ENNReal.ofReal (infT1CoalescentDensity α x k s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  have hind : (Set.Ioi (0 : ℝ)).indicator (infT1CoalescentDensity α x k) =
      infT1CoalescentDensity α x k := by
    ext s; by_cases hs : 0 < s <;> simp [infT1CoalescentDensity_def, hk, hs]
  rw [← integral_indicator measurableSet_Ioi, hind,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ infT1CoalescentDensity_nonneg α hx.le k s)
      (measurable_infT1CoalescentDensity α x k).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-- Normalization of `infT1JointCoalescentDensity`: for $k \ge 2$ and $x > 0$, the integral of
`infT1JointCoalescentDensity α x k hk` over `orderedAntiPos (k - 1)` equals $1$. -/
theorem integral_infT1JointCoalescentDensity_eq_one (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 2 ≤ k) :
    ∫ s in orderedAntiPos (k - 1), infT1JointCoalescentDensity α x k hk s = 1 := by
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  let _ := hM.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : Fin (k - 1) → ℝ ↦
      ENNReal.ofReal (infT1JointCoalescentDensity α x k hk s)) :=
    (hasLaw_infT1_jointCoalescentTimes hM α hx hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : Fin (k - 1) → ℝ,
      ENNReal.ofReal (infT1JointCoalescentDensity α x k hk s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  have hind : (orderedAntiPos (k - 1)).indicator (infT1JointCoalescentDensity α x k hk) =
      infT1JointCoalescentDensity α x k hk := by
    ext s
    by_cases hs : s ∈ orderedAntiPos (k - 1)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, infT1JointCoalescentDensity_of_notMem α x hk hs]
  rw [← integral_indicator (measurableSet_orderedAntiPos (k - 1)), hind,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ infT1JointCoalescentDensity_nonneg α hx.le hk s)
      (measurable_infT1JointCoalescentDensity α x hk).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

end Papers.arxiv_2504_19428

end
