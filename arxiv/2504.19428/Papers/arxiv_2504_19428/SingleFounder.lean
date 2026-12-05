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

public import Papers.arxiv_2504_19428.FellerLimits
public import Papers.arxiv_2504_19428.NonHomogPoisson

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Single-Founder Feller Diffusion: Final Population, Ancestors, and Coalescent Times

Formalizes the conditioned final population law, intermediate-time population ancestor count, and
non-homogeneous Poisson coalescent process conditioned on $X(t) = x$ for a Feller branching
diffusion descended from a single ancestral founder in Burden and Griffiths, *The Feller diffusion
conditioned on a single ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms
in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Final population conditioned on non-extinction and a single founder:
  `Papers.«arxiv-2504.19428».singleFounderFinalDensity`,
  `Papers.«arxiv-2504.19428».singleFounderFinalMeasure`,
  `Papers.«arxiv-2504.19428».singleFounderFinalMeasure_eq_withDensity`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_singleFounderFinalMeasure`,
  `Papers.«arxiv-2504.19428».integral_singleFounderFinalMeasure`,
  `Papers.«arxiv-2504.19428».integral_singleFounderFinalDensity_eq_one`,
  `Papers.«arxiv-2504.19428».lemma_OConnell`.
* Intermediate-time population ancestor count conditioned on $X(t) = x$:
  `Papers.«arxiv-2504.19428».singleFounderEta`,
  `Papers.«arxiv-2504.19428».singleFounderAncestorProb`,
  `Papers.«arxiv-2504.19428».singleFounderAncestorProb_self`,
  `Papers.«arxiv-2504.19428».hasSum_singleFounderAncestorProb`,
  `Papers.«arxiv-2504.19428».singleFounderAncestorMeasure`,
  `Papers.«arxiv-2504.19428».singleFounderAncestorMeasure_singleton`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_singleFounderAncestorMeasure`,
  `Papers.«arxiv-2504.19428».lemma_intermediateAncestors`.
* Non-homogeneous Poisson coalescent process conditioned on $X(t) = x$:
  `Papers.«arxiv-2504.19428».singleFounderIntensity`,
  `Papers.«arxiv-2504.19428».singleFounderRate`,
  `Papers.«arxiv-2504.19428».singleFounderCoalescentDensity`,
  `Papers.«arxiv-2504.19428».singleFounderJointCoalescentDensity`,
  `Papers.«arxiv-2504.19428».exists_singleFounderPoissonProcess`,
  `Papers.«arxiv-2504.19428».theorem_jointCoalescentDistrib_ancestors`,
  `Papers.«arxiv-2504.19428».hasLaw_singleFounder_revAncestorCount`,
  `Papers.«arxiv-2504.19428».theorem_jointCoalescentDistrib_marginal`,
  `Papers.«arxiv-2504.19428».theorem_jointCoalescentDistrib_joint`,
  `Papers.«arxiv-2504.19428».integral_singleFounderCoalescentDensity_eq_one`,
  `Papers.«arxiv-2504.19428».integral_singleFounderJointCoalescentDensity_eq_one`,
  `Papers.«arxiv-2504.19428».nhppMarginal_printed_pos_exp_counterexample`.

## Source correspondence

* Section 3 (`\label{lemma:OConnell}`, `\label{expFromSingleAncestor}`):
  `singleFounderFinalDensity`, `singleFounderFinalMeasure`,
  `singleFounderFinalMeasure_eq_withDensity`, `lemma_OConnell`.
* Section 3.1 (`\label{lemma:IntermediateAncestors}`, `\label{ancestorsGivenT1}`):
  `singleFounderEta`, `singleFounderAncestorProb`, `singleFounderAncestorMeasure`,
  `lemma_intermediateAncestors`.
* Section 3.1 (`\label{theorem:jointCoalescentDistrib}`, `\label{densityTkGivenx}`,
  `\label{jointTkGivenx}`):
  `singleFounderIntensity`, `singleFounderRate`, `singleFounderCoalescentDensity`,
  `singleFounderJointCoalescentDensity`, `exists_singleFounderPoissonProcess`,
  `theorem_jointCoalescentDistrib_ancestors`, `theorem_jointCoalescentDistrib_marginal`,
  `theorem_jointCoalescentDistrib_joint`, `integral_singleFounderCoalescentDensity_eq_one`,
  `integral_singleFounderJointCoalescentDensity_eq_one`.

## Formalization notes

* In the proof of `\label{theorem:jointCoalescentDistrib}` (line 403 of
  `paper_SingleFounder_v56_arxiv.tex`), the generic marginal arrival density is printed with
  $e^{\Lambda(\tau)}$ instead of $e^{-\Lambda(\tau)}$; instantiated on
  `singleFounderIntensity 0 2 1` and `singleFounderRate 0 2 1` at $r = 1$ and $\tau = 1 \in (0, 2)$,
  the true marginal density is strictly smaller than the positive-exponent expression
  (`nhppMarginal_printed_pos_exp_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Final Population Size from a Single Founder -/

/-- Exponential density of the final population size $X(t)$ of a Feller diffusion descended from a
single founder at time $0$ and conditioned on non-extinction:
$\beta(t; \alpha)^{-1} e^{-x / \beta(t; \alpha)}$ for $x > 0$, and $0$ for $x \le 0$. -/
def singleFounderFinalDensity (α t x : ℝ) : ℝ :=
  if 0 < x then (fellerBeta α t)⁻¹ * Real.exp (-x / fellerBeta α t) else 0

/-- Definitional unfolding of `singleFounderFinalDensity`. -/
theorem singleFounderFinalDensity_def (α t x : ℝ) :
    singleFounderFinalDensity α t x =
      if 0 < x then (fellerBeta α t)⁻¹ * Real.exp (-x / fellerBeta α t) else 0 := (rfl)

@[simp, grind =]
theorem singleFounderFinalDensity_of_pos (α t : ℝ) {x : ℝ} (hx : 0 < x) :
    singleFounderFinalDensity α t x = (fellerBeta α t)⁻¹ * Real.exp (-x / fellerBeta α t) := by
  simp [singleFounderFinalDensity_def, hx]

/-- `singleFounderFinalDensity` vanishes on $x \le 0$. -/
theorem singleFounderFinalDensity_of_nonpos (α t : ℝ) {x : ℝ} (hx : x ≤ 0) :
    singleFounderFinalDensity α t x = 0 := by simp [singleFounderFinalDensity_def, not_lt.mpr hx]

/-- Nonnegativity of `singleFounderFinalDensity` for $t > 0$. -/
theorem singleFounderFinalDensity_nonneg (α : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ singleFounderFinalDensity α t x := by
  rw [singleFounderFinalDensity_def]; split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (fellerBeta_pos α ht).le) (Real.exp_pos _).le
  · exact le_rfl

/-- Law of the final population size $X(t)$ conditioned on a single founder and non-extinction:
the exponential distribution with rate $\beta(t; \alpha)^{-1}$. -/
def singleFounderFinalMeasure (α t : ℝ) : Measure ℝ := expMeasure (fellerBeta α t)⁻¹

/-- Definitional unfolding of `singleFounderFinalMeasure`. -/
theorem singleFounderFinalMeasure_def (α t : ℝ) :
    singleFounderFinalMeasure α t = expMeasure (fellerBeta α t)⁻¹ := (rfl)

/-- For any $\alpha, t \in \mathbb{R}$, `singleFounderFinalMeasure α t` is Lebesgue measure with
density `singleFounderFinalDensity α t` (for $t > 0$, a positive-rate exponential density). -/
theorem singleFounderFinalMeasure_eq_withDensity (α t : ℝ) :
    singleFounderFinalMeasure α t =
      volume.withDensity fun x ↦ ENNReal.ofReal (singleFounderFinalDensity α t x) := by
  rw [singleFounderFinalMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
  filter_upwards [hzero] with x hx
  have hx' : x ≠ 0 := hx
  rw [exponentialPDF_eq, singleFounderFinalDensity_def]
  have hexp : -((fellerBeta α t)⁻¹ * x) = -x / fellerBeta α t := by ring
  by_cases hpos : 0 < x
  · simp [hpos, hpos.le, hexp]
  · simp [hpos, show ¬ 0 ≤ x from fun h ↦ hpos (lt_of_le_of_ne h hx'.symm)]

/-- For $t > 0$, `singleFounderFinalMeasure α t` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_singleFounderFinalMeasure (α : ℝ) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (singleFounderFinalMeasure α t) :=
  isProbabilityMeasure_expMeasure (inv_pos.mpr (fellerBeta_pos α ht))

/-- Integration against `singleFounderFinalMeasure α t` ($t > 0$) equals the density-weighted
Lebesgue integral over $(0, \infty)$. -/
theorem integral_singleFounderFinalMeasure (α : ℝ) {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    ∫ x, g x ∂singleFounderFinalMeasure α t =
      ∫ x in Set.Ioi (0 : ℝ), g x * singleFounderFinalDensity α t x := by
  rw [singleFounderFinalMeasure_def,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr (fellerBeta_pos α ht))]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [smul_eq_mul, singleFounderFinalDensity_of_pos α t (Set.mem_Ioi.mp hx),
    show -((fellerBeta α t)⁻¹ * x) = -x / fellerBeta α t by ring, mul_comm]

/-- Normalization of `singleFounderFinalDensity`: for $t > 0$,
$\int_0^\infty f_{X(t) \mid T_1 = t}(x)\,dx = 1$. -/
theorem integral_singleFounderFinalDensity_eq_one (α : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), singleFounderFinalDensity α t x = 1 := by
  have h := integral_singleFounderFinalMeasure α ht (fun _ ↦ (1 : ℝ))
  let _ := isProbabilityMeasure_singleFounderFinalMeasure α ht
  simpa using h.symm

/-- Small-initial-population single-founder limit for the non-extinction conditioned Feller
transition density: for any drift $\alpha \in \mathbb{R}$, $x > 0$, and $t > 0$,
$$\lim_{x_0 \to 0^+} \frac{f(x_0, x; t)}{P_t(x_0, (0, \infty))} =
f_{X(t) \mid T_1 = t}(x).$$ -/
theorem lemma_OConnell (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Tendsto
      (fun x₀ ↦ fellerRegularDensity α x₀ x t /
        (fellerTransitionMeasure α x₀ t).real (Set.Ioi 0))
      (𝓝[>] 0) (𝓝 (singleFounderFinalDensity α t x)) := by
  rw [singleFounderFinalDensity_of_pos α t hx]
  refine (fellerConditionedDensity_tendsto α hx ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  have hmu := fellerMu_pos α ht
  have hle : Real.exp (-x₀ * fellerMu α t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [measureReal_def, fellerTransitionMeasure_Ioi_zero α hx₀.le ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

/-! ### Intermediate Ancestor Distribution Conditioned on $X(t) = x$ -/

/-- The single-founder shifted-Poisson intensity factor
$\eta(s, t; \alpha) = \beta(s; |\alpha|)^{-1} - \beta(t; |\alpha|)^{-1}$. -/
def singleFounderEta (α s t : ℝ) : ℝ := (fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹

/-- Definitional unfolding of `singleFounderEta`. -/
theorem singleFounderEta_def (α s t : ℝ) :
    singleFounderEta α s t = (fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹ := (rfl)

@[simp, grind =]
theorem singleFounderEta_self (α t : ℝ) : singleFounderEta α t t = 0 := by
  simp [singleFounderEta_def]

/-- Positivity of `singleFounderEta α s t` for $0 < s < t$. -/
theorem singleFounderEta_pos (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    0 < singleFounderEta α s t := inv_fellerBeta_sub_pos |α| hs hst

/-- Nonnegativity of `singleFounderEta α s t` for $0 < s \le t$. -/
theorem singleFounderEta_nonneg (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ singleFounderEta α s t := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · exact (singleFounderEta_pos α hs hlt).le

/-- Drift sign invariance of `singleFounderEta`: for $s > 0$ and $t > 0$,
$\eta(s, t; \alpha) = \beta(s; \alpha)^{-1} - \beta(t; \alpha)^{-1}$. -/
theorem singleFounderEta_eq_alpha (α : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    singleFounderEta α s t = (fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹ :=
  (inv_fellerBeta_sub_abs α hs ht).symm

/-- Conditional probability $\mathbb{P}(A_\infty(s) = k \mid T_1 = t, X(t) = x)$: a shifted
Poisson distribution supported on $k \ge 1$ with parameter $x\,\eta(s, t; \alpha)$. -/
def singleFounderAncestorProb (α t x s : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k then
    (x * singleFounderEta α s t) ^ (k - 1) / ((k - 1)! : ℝ) *
      Real.exp (-(x * singleFounderEta α s t))
  else 0

/-- Definitional unfolding of `singleFounderAncestorProb`. -/
theorem singleFounderAncestorProb_def (α t x s : ℝ) (k : ℕ) :
    singleFounderAncestorProb α t x s k =
      if 1 ≤ k then
        (x * singleFounderEta α s t) ^ (k - 1) / ((k - 1)! : ℝ) *
          Real.exp (-(x * singleFounderEta α s t))
      else 0 := (rfl)

@[simp, grind =]
theorem singleFounderAncestorProb_of_pos (α t x s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    singleFounderAncestorProb α t x s k =
      (x * singleFounderEta α s t) ^ (k - 1) / ((k - 1)! : ℝ) *
        Real.exp (-(x * singleFounderEta α s t)) := by simp [singleFounderAncestorProb_def, hk]

@[simp, grind =]
theorem singleFounderAncestorProb_zero (α t x s : ℝ) :
    singleFounderAncestorProb α t x s 0 = 0 := by simp [singleFounderAncestorProb_def]

/-- Nonnegativity of `singleFounderAncestorProb` for $x \ge 0$ and $0 < s \le t$. -/
theorem singleFounderAncestorProb_nonneg (α : ℝ) {t x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (hst : s ≤ t) (k : ℕ) : 0 ≤ singleFounderAncestorProb α t x s k := by
  rw [singleFounderAncestorProb_def]; split_ifs
  · have hη := singleFounderEta_nonneg α hs hst; positivity
  · exact le_rfl

/-- Endpoint evaluation at $s = t > 0$: the population has a single ancestor at time $0$ with
probability $1$. -/
theorem singleFounderAncestorProb_self (α : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) (k : ℕ) :
    singleFounderAncestorProb α t x t k = if k = 1 then 1 else 0 := by
  rw [singleFounderAncestorProb_def, singleFounderEta_eq_alpha α ht ht, sub_self, mul_zero,
    neg_zero, Real.exp_zero, mul_one]
  rcases eq_or_ne k 1 with rfl | hne
  · simp
  · split_ifs with hk
    · simp [zero_pow (show k - 1 ≠ 0 by omega)]
    · rfl

/-- Normalization of `singleFounderAncestorProb`: for $x \ge 0$ and $0 < s \le t$,
$\sum_{k = 0}^\infty \mathbb{P}(A_\infty(s) = k \mid T_1 = t, X(t) = x) = 1$. -/
theorem hasSum_singleFounderAncestorProb (α : ℝ) {t x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (hst : s ≤ t) : HasSum (singleFounderAncestorProb α t x s) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, singleFounderAncestorProb_zero, sub_zero]
  let y : ℝ≥0 := (x * singleFounderEta α s t).toNNReal
  have hy : (y : ℝ) = x * singleFounderEta α s t :=
    Real.coe_toNNReal _ (mul_nonneg hx (singleFounderEta_nonneg α hs hst))
  have hE : HasSum (fun j : ℕ ↦ ((y : ℝ) ^ j / (j ! : ℝ)) * Real.exp (-(y : ℝ)))
      (Real.exp (y : ℝ) * Real.exp (-(y : ℝ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (y : ℝ)).mul_right (Real.exp (-(y : ℝ)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hE
  refine hE.congr_fun fun j ↦ ?_
  rw [singleFounderAncestorProb_of_pos α t x s (Nat.succ_le_succ (Nat.zero_le j)),
    Nat.succ_sub_one, hy]

/-- Shifted-Poisson probability measure on $\mathbb{N}$ for the intermediate ancestor count
$A_\infty(s)$ given $T_1 = t$ and $X(t) = x$. -/
def singleFounderAncestorMeasure (α t x s : ℝ) : Measure ℕ :=
  (poissonMeasure (Real.toNNReal (x * singleFounderEta α s t))).map (· + 1)

/-- Definitional unfolding of `singleFounderAncestorMeasure`. -/
theorem singleFounderAncestorMeasure_def (α t x s : ℝ) :
    singleFounderAncestorMeasure α t x s =
      (poissonMeasure (Real.toNNReal (x * singleFounderEta α s t))).map (· + 1) := (rfl)

/-- Singleton masses of `singleFounderAncestorMeasure`: for $x \ge 0$ and $0 < s \le t$,
`singleFounderAncestorMeasure α t x s {k} = ENNReal.ofReal (singleFounderAncestorProb α t x s k)`.
-/
theorem singleFounderAncestorMeasure_singleton (α : ℝ) {t x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (hst : s ≤ t) (k : ℕ) :
    singleFounderAncestorMeasure α t x s {k} =
      ENNReal.ofReal (singleFounderAncestorProb α t x s k) := by
  have hm : Measurable (fun n : ℕ ↦ n + 1) := measurable_id.add_const 1
  rw [singleFounderAncestorMeasure_def, Measure.map_apply hm (measurableSet_singleton k)]
  cases k with
  | zero =>
    rw [show (fun n : ℕ ↦ n + 1) ⁻¹' {0} = ∅ by ext n; simp]; simp
  | succ m =>
    rw [show (fun n : ℕ ↦ n + 1) ⁻¹' {m + 1} = {m} by ext n; simp, poissonMeasure_singleton,
      singleFounderAncestorProb_of_pos α t x s (Nat.succ_le_succ (Nat.zero_le m)),
      Nat.succ_sub_one, Real.coe_toNNReal _ (mul_nonneg hx (singleFounderEta_nonneg α hs hst))]
    congr 1; ring

/-- For $x \ge 0$ and $0 < s \le t$, `singleFounderAncestorMeasure α t x s` is a probability
measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_singleFounderAncestorMeasure (α : ℝ) {t x s : ℝ} (hx : 0 ≤ x)
    (hs : 0 < s) (hst : s ≤ t) :
    IsProbabilityMeasure (singleFounderAncestorMeasure α t x s) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set ℕ) = ⋃ k : ℕ, {k} by ext k; simp,
    measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun k ↦ measurableSet_singleton k)]
  simp_rw [singleFounderAncestorMeasure_singleton α hx hs hst]
  rw [← ENNReal.ofReal_tsum_of_nonneg (singleFounderAncestorProb_nonneg α hx hs hst)
      (hasSum_singleFounderAncestorProb α hx hs hst).summable,
    (hasSum_singleFounderAncestorProb α hx hs hst).tsum_eq, ENNReal.ofReal_one]

/-- Small-initial-population limit for the intermediate ancestor distribution conditioned on a
single founder and current population $X(t) = x$: for $\alpha \in \mathbb{R}$, $x > 0$,
$0 < s < t$, and $k \ge 1$,
$$\lim_{x_0 \to 0^+} \frac{\int_0^\infty f(x_0, z; t - s)\,f_k(z, x; s)\,dz}{f(x_0, x; t)} =
\mathbb{P}(A_\infty(s) = k \mid T_1 = t, X(t) = x).$$ -/
theorem lemma_intermediateAncestors (α : ℝ) {x s t : ℝ} (hx : 0 < x) (hs : 0 < s) (hst : s < t)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun x₀ ↦ (∫ z in Set.Ioi (0 : ℝ), fellerRegularDensity α x₀ z (t - s) *
        fellerTerm α k z x s) / fellerRegularDensity α x₀ x t)
      (𝓝[>] 0) (𝓝 (singleFounderAncestorProb α t x s k)) := by
  rw [singleFounderAncestorProb_of_pos α t x s hk,
    show x * singleFounderEta α s t = x / fellerBeta |α| s - x / fellerBeta |α| t by
      rw [singleFounderEta_def]; ring]
  exact tendsto_intermediateAncestorProb α hs hst hx hk

/-! ### Non-Homogeneous Poisson Coalescent Process Conditioned on $X(t) = x$ -/

/-- Forward cumulative intensity of the single-founder coalescent non-homogeneous Poisson process on
$[0, t)$: $\Lambda(\tau) = x / \beta(t - \tau; |\alpha|) - x / \beta(t; |\alpha|)$. -/
def singleFounderIntensity (α t x τ : ℝ) : ℝ := x / fellerBeta |α| (t - τ) - x / fellerBeta |α| t

/-- Definitional unfolding of `singleFounderIntensity`. -/
theorem singleFounderIntensity_def (α t x τ : ℝ) :
    singleFounderIntensity α t x τ = x / fellerBeta |α| (t - τ) - x / fellerBeta |α| t := (rfl)

@[simp, grind =]
theorem singleFounderIntensity_zero (α t x : ℝ) : singleFounderIntensity α t x 0 = 0 := by
  simp [singleFounderIntensity_def]

/-- Time-reversal evaluation $\Lambda(t - s) = x\,\eta(s, t; \alpha)$. -/
theorem singleFounderIntensity_sub (α t x s : ℝ) :
    singleFounderIntensity α t x (t - s) = x * singleFounderEta α s t := by
  rw [singleFounderIntensity_def, singleFounderEta_def, sub_sub_cancel]; ring

/-- Instantaneous rate of the single-founder coalescent non-homogeneous Poisson process on $(0, t)$:
$\lambda(\tau) = \frac{x\,\mu(t - \tau; |\alpha|)}{2\beta(t - \tau; |\alpha|)}$. -/
def singleFounderRate (α t x τ : ℝ) : ℝ :=
  x * fellerMu |α| (t - τ) / (2 * fellerBeta |α| (t - τ))

/-- Definitional unfolding of `singleFounderRate`. -/
theorem singleFounderRate_def (α t x τ : ℝ) :
    singleFounderRate α t x τ = x * fellerMu |α| (t - τ) / (2 * fellerBeta |α| (t - τ)) := (rfl)

/-- Time-reversal evaluation $\lambda(t - s) = x\,\mu(s; |\alpha|) / (2\beta(s; |\alpha|))$. -/
theorem singleFounderRate_sub (α t x s : ℝ) :
    singleFounderRate α t x (t - s) = x * fellerMu |α| s / (2 * fellerBeta |α| s) := by
  rw [singleFounderRate_def, sub_sub_cancel]

private lemma singleFounderIntensity_continuousOn (α t x : ℝ) :
    ContinuousOn (singleFounderIntensity α t x) (Set.Ico 0 t) := by
  have hsub : ContinuousOn (fun τ : ℝ ↦ t - τ) (Set.Ico 0 t) :=
    continuousOn_const.sub continuousOn_id
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ t - τ) (Set.Ico 0 t) (Set.Ioi 0) :=
    fun _ hτ ↦ Set.mem_Ioi.mpr (sub_pos.mpr hτ.2)
  exact (continuousOn_const.div ((continuousOn_fellerBeta |α|).comp hsub hmaps)
    fun _ hτ ↦ fellerBeta_ne_zero |α| (sub_pos.mpr hτ.2)).sub continuousOn_const

private lemma singleFounderIntensity_hasDerivAt (α : ℝ) {t x : ℝ} (hx : 0 < x) :
    ∀ τ ∈ Set.Ioo 0 t,
      HasDerivAt (singleFounderIntensity α t x) (singleFounderRate α t x τ) τ ∧
        0 < singleFounderRate α t x τ := by
  intro τ hτ
  have hts : 0 < t - τ := sub_pos.mpr hτ.2
  have h1 : HasDerivAt (fun u : ℝ ↦ t - u) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub t
  have h3 := (((hasDerivAt_inv_fellerBeta |α| hts).comp τ h1).const_mul x).sub_const
    (x / fellerBeta |α| t)
  have hfun : (fun u : ℝ ↦ x * ((fun s ↦ (fellerBeta |α| s)⁻¹) ∘ (fun u ↦ t - u)) u -
      x / fellerBeta |α| t) = singleFounderIntensity α t x := by
    ext u; simp only [Function.comp_apply, singleFounderIntensity_def, div_eq_mul_inv]
  have hval : x * (-(fellerMu |α| (t - τ) / (2 * fellerBeta |α| (t - τ))) * -1) =
      singleFounderRate α t x τ := by rw [singleFounderRate_def]; ring
  rw [hfun, hval] at h3
  refine ⟨h3, ?_⟩
  rw [singleFounderRate_def]
  have hμ := fellerMu_pos |α| hts; have hβ := fellerBeta_pos |α| hts; positivity

private lemma singleFounderIntensity_tendsto_atTop (α : ℝ) {t x : ℝ} (hx : 0 < x) :
    Tendsto (singleFounderIntensity α t x) (𝓝[<] t) atTop := by
  have hsub : Tendsto (fun τ : ℝ ↦ t - τ) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun τ : ℝ ↦ t - τ) := continuous_const.sub continuous_id
      simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < t)
      exact Set.mem_Ioi.mpr (sub_pos.mpr hτ)
  refine (((tendsto_inv_fellerBeta_nhdsGT_zero |α|).comp hsub).const_mul_atTop hx |>.atTop_add
    (tendsto_const_nhds (x := -(x / fellerBeta |α| t)))).congr fun τ ↦ ?_
  simp only [Function.comp_apply, singleFounderIntensity_def, div_eq_mul_inv, sub_eq_add_neg]

/-- Marginal Lebesgue density of the $k$-th population coalescent time $T_k$ ($k \ge 2$) given
$T_1 = t$ and $X(t) = x$, supported on $s \in (0, t)$. -/
def singleFounderCoalescentDensity (α t x : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if 2 ≤ k ∧ 0 < s ∧ s < t then
    (x * singleFounderEta α s t) ^ (k - 2) / ((k - 2)! : ℝ) *
      (x * fellerMu |α| s / (2 * fellerBeta |α| s)) *
      Real.exp (-(x * singleFounderEta α s t))
  else 0

/-- Definitional unfolding of `singleFounderCoalescentDensity`. -/
theorem singleFounderCoalescentDensity_def (α t x : ℝ) (k : ℕ) (s : ℝ) :
    singleFounderCoalescentDensity α t x k s =
      if 2 ≤ k ∧ 0 < s ∧ s < t then
        (x * singleFounderEta α s t) ^ (k - 2) / ((k - 2)! : ℝ) *
          (x * fellerMu |α| s / (2 * fellerBeta |α| s)) *
          Real.exp (-(x * singleFounderEta α s t))
      else 0 := (rfl)

@[simp, grind =]
theorem singleFounderCoalescentDensity_of_mem (α t x : ℝ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs0 : 0 < s) (hst : s < t) :
    singleFounderCoalescentDensity α t x k s =
      (x * singleFounderEta α s t) ^ (k - 2) / ((k - 2)! : ℝ) *
        (x * fellerMu |α| s / (2 * fellerBeta |α| s)) *
        Real.exp (-(x * singleFounderEta α s t)) := by
  simp [singleFounderCoalescentDensity_def, hk, hs0, hst]

/-- Nonnegativity of `singleFounderCoalescentDensity` for $x \ge 0$. -/
theorem singleFounderCoalescentDensity_nonneg (α t : ℝ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (s : ℝ) :
    0 ≤ singleFounderCoalescentDensity α t x k s := by
  rw [singleFounderCoalescentDensity_def]; split_ifs with h
  · have hη := singleFounderEta_pos α h.2.1 h.2.2
    have hμ := fellerMu_pos |α| h.2.1; have hβ := fellerBeta_pos |α| h.2.1; positivity
  · exact le_rfl

/-- Joint Lebesgue density of the $k - 1$ population coalescent times $(T_2, \ldots, T_k)$
($k \ge 2$) given $T_1 = t$ and $X(t) = x$, supported on `orderedAntiInterval t (k - 1)`. -/
def singleFounderJointCoalescentDensity (α t x : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℝ) : ℝ :=
  (orderedAntiInterval t (k - 1)).indicator
    (fun v ↦ (∏ j : Fin (k - 1), x * fellerMu |α| (v j) / (2 * fellerBeta |α| (v j))) *
      Real.exp (-(x * singleFounderEta α (v ⟨k - 2, by omega⟩) t))) s

/-- Definitional unfolding of `singleFounderJointCoalescentDensity`. -/
theorem singleFounderJointCoalescentDensity_def (α t x : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℝ) :
    singleFounderJointCoalescentDensity α t x k hk s =
      (orderedAntiInterval t (k - 1)).indicator
        (fun v ↦ (∏ j : Fin (k - 1), x * fellerMu |α| (v j) / (2 * fellerBeta |α| (v j))) *
          Real.exp (-(x * singleFounderEta α (v ⟨k - 2, by omega⟩) t))) s := (rfl)

@[simp, grind =]
theorem singleFounderJointCoalescentDensity_of_mem (α t x : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∈ orderedAntiInterval t (k - 1)) :
    singleFounderJointCoalescentDensity α t x k hk s =
      (∏ j : Fin (k - 1), x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
        Real.exp (-(x * singleFounderEta α (s ⟨k - 2, by omega⟩) t)) := by
  rw [singleFounderJointCoalescentDensity_def, Set.indicator_of_mem hs]

/-- `singleFounderJointCoalescentDensity` vanishes outside `orderedAntiInterval t (k - 1)`. -/
theorem singleFounderJointCoalescentDensity_of_notMem (α t x : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∉ orderedAntiInterval t (k - 1)) :
    singleFounderJointCoalescentDensity α t x k hk s = 0 := by
  rw [singleFounderJointCoalescentDensity_def, Set.indicator_of_notMem hs]

/-- Nonnegativity of `singleFounderJointCoalescentDensity` for $x \ge 0$. -/
theorem singleFounderJointCoalescentDensity_nonneg (α t : ℝ) {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (hk : 2 ≤ k) (s : Fin (k - 1) → ℝ) :
    0 ≤ singleFounderJointCoalescentDensity α t x k hk s := by
  by_cases hs : s ∈ orderedAntiInterval t (k - 1)
  · rw [singleFounderJointCoalescentDensity_of_mem α t x hk hs]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Real.exp_pos _).le
    have hj := (mem_orderedAntiInterval_iff.mp hs).1 j
    have hμ := fellerMu_pos |α| hj.1; have hβ := fellerBeta_pos |α| hj.1; positivity
  · rw [singleFounderJointCoalescentDensity_of_notMem α t x hk hs]

/-- Explicit existence of a probability space and non-homogeneous Poisson random measure with
intensity measure `nhppIntensityMeasure (singleFounderRate α t x) t` for $t > 0$ and $x > 0$,
constructed via time-change of `nnvolume.poissonLaw`. -/
theorem exists_singleFounderPoissonProcess (α : ℝ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∃ (P : Measure (Measure ℝ≥0)) (N : Measure ℝ≥0 → Measure ℝ≥0),
      IsPoissonRandomMeasure P N (nhppIntensityMeasure (singleFounderRate α t x) t) := by
  obtain ⟨g, hg_cont, _, _, _, _, _, hmap⟩ := exists_nhppTimeChange ht
    (singleFounderIntensity_zero α t x) (singleFounderIntensity_continuousOn α t x)
    (singleFounderIntensity_hasDerivAt α hx) (singleFounderIntensity_tendsto_atTop α hx)
  refine ⟨nnvolume.poissonLaw, fun μ ↦ μ.map g, ?_⟩
  rw [← hmap]; exact (isPoissonRandomMeasure_poissonLaw nnvolume).map hg_cont.measurable

/-- Pointwise ancestor-count probabilities of the non-homogeneous Poisson coalescent process match
`singleFounderAncestorProb α t x s k` for $x > 0$, $0 < s < t$, and $k \ge 1$. -/
theorem theorem_jointCoalescentDistrib_ancestors {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {α t x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hst : s < t)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure (singleFounderRate α t x) t))
    {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | revAncestorCount t s (N ω) = k} = singleFounderAncestorProb α t x s k := by
  rw [revAncestorCount_law (lt_trans hs hst) (singleFounderIntensity_zero α t x)
    (singleFounderIntensity_continuousOn α t x) (singleFounderIntensity_hasDerivAt α hx)
    (singleFounderIntensity_tendsto_atTop α hx) hN hs hst hk,
    singleFounderIntensity_sub, singleFounderAncestorProb_of_pos α t x s hk]

/-- Measure-level shifted-Poisson law of `revAncestorCount t s (N ω)` for any Poisson random
measure with intensity `nhppIntensityMeasure (singleFounderRate α t x) t`, when $x > 0$ and
$0 < s < t$. -/
theorem hasLaw_singleFounder_revAncestorCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {α t x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hst : s < t)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure (singleFounderRate α t x) t)) :
    HasLaw (fun ω ↦ revAncestorCount t s (N ω)) (singleFounderAncestorMeasure α t x s) P := by
  have hm : Measurable (fun n : ℕ ↦ n + 1) := measurable_id.add_const 1
  have hcnt := hasLaw_nhpp_count (lt_trans hs hst) (singleFounderIntensity_zero α t x)
    (singleFounderIntensity_continuousOn α t x) (singleFounderIntensity_hasDerivAt α hx)
    (singleFounderIntensity_tendsto_atTop α hx) hN (sub_nonneg.mpr hst.le) (sub_lt_self t hs)
  have hcomp := (hasLaw_map (P := poissonMeasure (singleFounderIntensity α t x (t - s)).toNNReal)
    hm.aemeasurable).comp hcnt
  rw [singleFounderIntensity_sub] at hcomp; rw [singleFounderAncestorMeasure_def]
  exact hcomp.congr (Eventually.of_forall fun ω ↦ by
    simp only [Function.comp_apply, revAncestorCount_def, add_comm])

/-- Marginal density of the $k$-th population coalescent time $T_k$ ($k \ge 2$) for the
single-founder non-homogeneous Poisson coalescent process conditioned on $X(t) = x > 0$. -/
theorem theorem_jointCoalescentDistrib_marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {α t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure (singleFounderRate α t x) t))
    {k : ℕ} (hk : 2 ≤ k) :
    HasLaw (fun ω ↦ revCoalescentTime t (N ω) k)
      (volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (singleFounderCoalescentDensity α t x k s))
      P := by
  have hlaw := hasLaw_revCoalescentTime ht (singleFounderIntensity_zero α t x)
    (singleFounderIntensity_continuousOn α t x) (singleFounderIntensity_hasDerivAt α hx)
    (singleFounderIntensity_tendsto_atTop α hx) hN hk
  convert hlaw using 2; funext s; rw [singleFounderCoalescentDensity_def]
  by_cases hs : 0 < s ∧ s < t
  · simp [hk, hs.1, hs.2, singleFounderIntensity_sub, singleFounderRate_sub]
  · simp [hs]

/-- Joint density of the first $k - 1$ population coalescent times $(T_2, \ldots, T_k)$ ($k \ge 2$)
for the single-founder non-homogeneous Poisson coalescent process conditioned on $X(t) = x > 0$. -/
theorem theorem_jointCoalescentDistrib_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {α t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure (singleFounderRate α t x) t))
    {k : ℕ} (hk : 2 ≤ k) :
    HasLaw (fun ω (i : Fin (k - 1)) ↦ revCoalescentTime t (N ω) (i.1 + 2))
      (volume.withDensity fun s : Fin (k - 1) → ℝ ↦
        ENNReal.ofReal (singleFounderJointCoalescentDensity α t x k hk s)) P := by
  have hlaw := hasLaw_revCoalescentTimes_joint ht (singleFounderIntensity_zero α t x)
    (singleFounderIntensity_continuousOn α t x) (singleFounderIntensity_hasDerivAt α hx)
    (singleFounderIntensity_tendsto_atTop α hx) hN hk
  convert hlaw using 2; funext s; rw [singleFounderJointCoalescentDensity_def]; congr 1
  by_cases hs : s ∈ orderedAntiInterval t (k - 1)
  · simp only [Set.indicator_of_mem hs, singleFounderRate_sub, singleFounderIntensity_sub]
  · simp only [Set.indicator_of_notMem hs]

private lemma measurable_singleFounderCoalescentDensity (α t x : ℝ) (k : ℕ) :
    Measurable (singleFounderCoalescentDensity α t x k) := by
  by_cases hk : 2 ≤ k
  · have hEq : singleFounderCoalescentDensity α t x k =
        (Set.Ioo (0 : ℝ) t).indicator fun s ↦
          (x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) ^ (k - 2) / ((k - 2)! : ℝ) *
            (x * fellerMu |α| s / (2 * fellerBeta |α| s)) *
            Real.exp (-(x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))) := by
      ext s
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) t
      · rw [Set.indicator_of_mem hs, singleFounderCoalescentDensity_of_mem α t x hk hs.1 hs.2,
          singleFounderEta_def]
      · rw [Set.indicator_of_notMem hs, singleFounderCoalescentDensity_def]
        exact ite_eq_right_iff.mpr fun h ↦ (hs h.2).elim
    rw [hEq]
    have hη : Measurable (fun s ↦ x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) :=
      measurable_const.mul ((measurable_fellerBeta |α|).inv.sub measurable_const)
    have hr : Measurable (fun s ↦ x * fellerMu |α| s / (2 * fellerBeta |α| s)) :=
      (measurable_const.mul (measurable_fellerMu |α|)).div
        (measurable_const.mul (measurable_fellerBeta |α|))
    exact ((((hη.pow_const (k - 2)).div_const _).mul hr).mul
      (Real.measurable_exp.comp hη.neg)).indicator measurableSet_Ioo
  · rw [show singleFounderCoalescentDensity α t x k = fun _ ↦ 0 by
      ext s; rw [singleFounderCoalescentDensity_def]; simp [hk]]
    exact measurable_const

private lemma measurable_singleFounderJointCoalescentDensity (α t x : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    Measurable (singleFounderJointCoalescentDensity α t x k hk) := by
  let last : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hEq : singleFounderJointCoalescentDensity α t x k hk =
      (orderedAntiInterval t (k - 1)).indicator fun s ↦
        (∏ j : Fin (k - 1), x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
          Real.exp (-(x * ((fellerBeta |α| (s last))⁻¹ - (fellerBeta |α| t)⁻¹))) := by ext s; rfl
  rw [hEq]
  refine ((Finset.measurable_prod _ fun j _ ↦ ?_).mul ?_).indicator
    (measurableSet_orderedAntiInterval t (k - 1))
  · exact (measurable_const.mul ((measurable_fellerMu |α|).comp (measurable_pi_apply j))).div
      (measurable_const.mul ((measurable_fellerBeta |α|).comp (measurable_pi_apply j)))
  · exact Real.measurable_exp.comp ((measurable_const.mul
      (((measurable_fellerBeta |α|).comp (measurable_pi_apply last)).inv.sub
        measurable_const)).neg)

/-- Normalization of `singleFounderCoalescentDensity`: for $k \ge 2$, $t > 0$, and $x > 0$,
$\int_0^t f_{T_k \mid T_1 = t, X(t) = x}(s)\,ds = 1$. -/
theorem integral_singleFounderCoalescentDensity_eq_one (α : ℝ) {t x : ℝ} (ht : 0 < t)
    (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k) :
    ∫ s in Set.Ioo (0 : ℝ) t, singleFounderCoalescentDensity α t x k s = 1 := by
  obtain ⟨P, N, hN⟩ := exists_singleFounderPoissonProcess α ht hx
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : ℝ ↦
      ENNReal.ofReal (singleFounderCoalescentDensity α t x k s)) :=
    (theorem_jointCoalescentDistrib_marginal ht hx hN hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : ℝ, ENNReal.ofReal (singleFounderCoalescentDensity α t x k s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  have hind : (Set.Ioo (0 : ℝ) t).indicator (singleFounderCoalescentDensity α t x k) =
      singleFounderCoalescentDensity α t x k := by
    ext s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) t
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, singleFounderCoalescentDensity_def]
      exact (ite_eq_right_iff.mpr fun h ↦ (hs h.2).elim).symm
  rw [← integral_indicator measurableSet_Ioo, hind,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ singleFounderCoalescentDensity_nonneg α t hx.le k s)
      (measurable_singleFounderCoalescentDensity α t x k).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-- Normalization of `singleFounderJointCoalescentDensity`: for $k \ge 2$, $t > 0$, and $x > 0$,
the integral of $f_{T_2, \ldots, T_k \mid T_1 = t, X(t) = x}$ over `orderedAntiInterval t (k - 1)`
equals $1$. -/
theorem integral_singleFounderJointCoalescentDensity_eq_one (α : ℝ) {t x : ℝ} (ht : 0 < t)
    (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k) :
    ∫ s in orderedAntiInterval t (k - 1),
        singleFounderJointCoalescentDensity α t x k hk s = 1 := by
  obtain ⟨P, N, hN⟩ := exists_singleFounderPoissonProcess α ht hx
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : Fin (k - 1) → ℝ ↦
      ENNReal.ofReal (singleFounderJointCoalescentDensity α t x k hk s)) :=
    (theorem_jointCoalescentDistrib_joint ht hx hN hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : Fin (k - 1) → ℝ,
      ENNReal.ofReal (singleFounderJointCoalescentDensity α t x k hk s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  have hind : (orderedAntiInterval t (k - 1)).indicator
      (singleFounderJointCoalescentDensity α t x k hk) =
      singleFounderJointCoalescentDensity α t x k hk := by
    ext s
    by_cases hs : s ∈ orderedAntiInterval t (k - 1)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, singleFounderJointCoalescentDensity_of_notMem α t x hk hs]
  rw [← integral_indicator (measurableSet_orderedAntiInterval t (k - 1)), hind,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ singleFounderJointCoalescentDensity_nonneg α t hx.le hk s)
      (measurable_singleFounderJointCoalescentDensity α t x hk).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-- Concrete evaluation at $\alpha = 0$, $t = 2$, $x = 1$, event index $r = 1$, and arrival time
$\tau = 1 \in (0, 2)$ showing that `nhppMarginalDensity` for `singleFounderIntensity 0 2 1` and
`singleFounderRate 0 2 1` is strictly smaller than the corresponding expression with
$\exp(\Lambda(\tau))$ in place of $\exp(-\Lambda(\tau))$. -/
theorem nhppMarginal_printed_pos_exp_counterexample :
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 ∧
      nhppMarginalDensity (singleFounderIntensity 0 2 1) (singleFounderRate 0 2 1) 2 1 1 <
        (singleFounderIntensity 0 2 1 1) ^ (1 - 1) / ((1 - 1)! : ℝ) *
          singleFounderRate 0 2 1 1 * Real.exp (singleFounderIntensity 0 2 1 1) := by
  have hΛ : singleFounderIntensity 0 2 1 1 = 1 := by
    rw [singleFounderIntensity_def]
    norm_num [fellerBeta_zero_left]
  have hlam : singleFounderRate 0 2 1 1 = 2 := by
    rw [singleFounderRate_def]
    norm_num [fellerMu_zero_left, fellerBeta_zero_left]
  refine ⟨by norm_num, ?_⟩
  rw [nhppMarginalDensity_apply,
    ite_eq_left_iff.mpr (fun h ↦ (h ⟨by norm_num, by norm_num⟩).elim), hΛ, hlam]
  norm_num

end Papers.arxiv_2504_19428

end
