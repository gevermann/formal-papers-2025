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

public import Papers.arxiv_2504_19428.CutoffT1Posterior
public import Papers.arxiv_2504_19428.SingleFounder

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Ancestor and Marginal Coalescent Laws Under an Improper Uniform Prior on $T_1$

Formalizes the posterior population ancestor distribution, genuine Poisson ancestor probability
measure, marginal and joint coalescent densities, posterior mixture identities, and cumulative
Poisson derivative relation under an improper uniform prior on the founder initiation time $T_1$
for the Feller branching diffusion in Burden and Griffiths, *The Feller diffusion conditioned on a
single ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms in
`Papers.«arxiv-2504.19428»`. Finite-cutoff regularity bounds and posterior limit laws on $T_1$ are
established in `Papers.«arxiv-2504.19428».CutoffT1Bounds` and
`Papers.«arxiv-2504.19428».CutoffT1Posterior` (re-exported here), while the explicit decreasing
Poisson point-process realization, joint coalescent factorizations, and infinite-horizon index
shifts appear in `Papers.«arxiv-2504.19428».UnifT1Coalescent`.

## Main declarations

* Posterior Poisson ancestor distribution and measure:
  `Papers.«arxiv-2504.19428».unifT1AncestorProb`,
  `Papers.«arxiv-2504.19428».unifT1AncestorProb_def`,
  `Papers.«arxiv-2504.19428».unifT1AncestorProb_nonneg`,
  `Papers.«arxiv-2504.19428».hasSum_unifT1AncestorProb`,
  `Papers.«arxiv-2504.19428».unifT1AncestorMeasure`,
  `Papers.«arxiv-2504.19428».unifT1AncestorMeasure_def`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_unifT1AncestorMeasure`,
  `Papers.«arxiv-2504.19428».unifT1AncestorMeasure_singleton`.
* Marginal and joint coalescent densities:
  `Papers.«arxiv-2504.19428».unifT1CoalescentDensity`,
  `Papers.«arxiv-2504.19428».unifT1CoalescentDensity_def`,
  `Papers.«arxiv-2504.19428».unifT1CoalescentDensity_of_mem`,
  `Papers.«arxiv-2504.19428».unifT1CoalescentDensity_nonneg`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_def`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_of_mem`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_of_notMem`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_nonneg`.
* Posterior ancestor mixtures and marginal coalescent derivative identity:
  `Papers.«arxiv-2504.19428».theorem_unifT1_ancestors_pos`,
  `Papers.«arxiv-2504.19428».theorem_unifT1_ancestors_zero`,
  `Papers.«arxiv-2504.19428».theorem_unifT1_marginalDensity`.

## Source correspondence

* Section 5 (`\label{sec:UnifT1}`):
  - Cutoff uniform prior on $T_1$ and Lemma 4 (`\label{lemma:PosteriorT1}`,
    `\label{uniformPosteriorT1}`): re-exported from `CutoffT1Bounds` and `CutoffT1Posterior`.
  - Theorem 7 (`\label{theorem:unifT1Distribs}`, `\label{PoisAncestors}`): `unifT1AncestorProb`,
    `hasSum_unifT1AncestorProb`, `unifT1AncestorMeasure`,
    `isProbabilityMeasure_unifT1AncestorMeasure`, `unifT1AncestorMeasure_singleton`,
    `unifT1CoalescentDensity`, `unifT1JointCoalescentDensity`,
    `theorem_unifT1_ancestors_pos`, `theorem_unifT1_ancestors_zero`,
    `theorem_unifT1_marginalDensity`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Ancestor and Coalescent Distributions Under an Improper Uniform Prior on $T_1$ -/

/-- Posterior probability that a current population $X(T_1) = x$ has $k$ ancestors at time $s > 0$
in the past under an improper uniform prior on $T_1$: a $\mathrm{Poisson}(x / \beta(s; |\alpha|))$
probability mass on $k \ge 0$. -/
def unifT1AncestorProb (α x s : ℝ) (k : ℕ) : ℝ :=
  (x / fellerBeta |α| s) ^ k / (k ! : ℝ) * Real.exp (-x / fellerBeta |α| s)

/-- Definitional unfolding of `unifT1AncestorProb`. -/
theorem unifT1AncestorProb_def (α x s : ℝ) (k : ℕ) :
    unifT1AncestorProb α x s k =
      (x / fellerBeta |α| s) ^ k / (k ! : ℝ) * Real.exp (-x / fellerBeta |α| s) := (rfl)

/-- Nonnegativity of `unifT1AncestorProb` for $x \ge 0$ and $s > 0$. -/
theorem unifT1AncestorProb_nonneg (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (k : ℕ) :
    0 ≤ unifT1AncestorProb α x s k := by
  rw [unifT1AncestorProb_def]
  have hβ := fellerBeta_pos |α| hs
  positivity

/-- Unit series normalization of `unifT1AncestorProb`:
$\sum_{k = 0}^\infty \mathbb{P}^{\mathrm{unif}\,T_1}(A_\infty(s) = k \mid X(T_1) = x) = 1$. -/
theorem hasSum_unifT1AncestorProb (α x s : ℝ) :
    HasSum (unifT1AncestorProb α x s) 1 := by
  let y : ℝ := x / fellerBeta |α| s
  have hE : HasSum (fun k : ℕ ↦ (y ^ k / (k ! : ℝ)) * Real.exp (-y))
      (Real.exp y * Real.exp (-y)) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y).mul_right (Real.exp (-y))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hE
  refine hE.congr_fun fun k ↦ ?_
  rw [unifT1AncestorProb_def]
  simp [y, neg_div]

/-- Genuine Poisson probability measure on $\mathbb{N}$ for the ancestor count $A_\infty(s)$ given
$X(T_1) = x$ under an improper uniform prior on $T_1$. -/
def unifT1AncestorMeasure (α x s : ℝ) : Measure ℕ :=
  poissonMeasure (Real.toNNReal (x / fellerBeta |α| s))

/-- Definitional unfolding of `unifT1AncestorMeasure`. -/
theorem unifT1AncestorMeasure_def (α x s : ℝ) :
    unifT1AncestorMeasure α x s = poissonMeasure (Real.toNNReal (x / fellerBeta |α| s)) := (rfl)

/-- `unifT1AncestorMeasure α x s` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_unifT1AncestorMeasure (α x s : ℝ) :
    IsProbabilityMeasure (unifT1AncestorMeasure α x s) := by
  rw [unifT1AncestorMeasure_def]; infer_instance

/-- Singleton masses of `unifT1AncestorMeasure` for $x \ge 0$ and $s > 0$. -/
theorem unifT1AncestorMeasure_singleton (α : ℝ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (k : ℕ) :
    unifT1AncestorMeasure α x s {k} = ENNReal.ofReal (unifT1AncestorProb α x s k) := by
  have hβ := fellerBeta_pos |α| hs
  rw [unifT1AncestorMeasure_def, poissonMeasure_singleton, unifT1AncestorProb_def,
    Real.coe_toNNReal _ (div_nonneg hx hβ.le), neg_div]
  congr 1; ring

/-- Marginal Lebesgue density of the $k$-th coalescent time $T_k$ ($k \ge 1$) given $X(T_1) = x$
under an improper uniform prior on $T_1$, supported on $s > 0$. -/
def unifT1CoalescentDensity (α x : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if 1 ≤ k ∧ 0 < s then
    (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) *
      (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s)
  else 0

/-- Definitional unfolding of `unifT1CoalescentDensity`. -/
theorem unifT1CoalescentDensity_def (α x : ℝ) (k : ℕ) (s : ℝ) :
    unifT1CoalescentDensity α x k s =
      if 1 ≤ k ∧ 0 < s then
        (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) *
          (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s)
      else 0 := (rfl)

/-- Evaluation of `unifT1CoalescentDensity` on its support $k \ge 1$ and $s > 0$. -/
@[simp, grind =]
theorem unifT1CoalescentDensity_of_mem (α x : ℝ) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    unifT1CoalescentDensity α x k s =
      (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) *
        (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s) := by
  simp [unifT1CoalescentDensity_def, hk, hs]

/-- Nonnegativity of `unifT1CoalescentDensity` for $x \ge 0$. -/
theorem unifT1CoalescentDensity_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (s : ℝ) :
    0 ≤ unifT1CoalescentDensity α x k s := by
  rw [unifT1CoalescentDensity_def]
  split_ifs with h
  · have hμ := fellerMu_pos |α| h.2; have hβ := fellerBeta_pos |α| h.2; positivity
  · exact le_rfl

/-- Joint Lebesgue density of the $k$ population coalescent times $(T_1, \ldots, T_k)$ ($k \ge 1$)
given $X(T_1) = x$ under an improper uniform prior on $T_1$, supported on `orderedAntiPos k`. -/
def unifT1JointCoalescentDensity (α x : ℝ) (k : ℕ) (hk : 1 ≤ k) (s : Fin k → ℝ) : ℝ := by
  classical
  exact if s ∈ orderedAntiPos k then
    (∏ j : Fin k, x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
      Real.exp (-x / fellerBeta |α| (s ⟨k - 1, by omega⟩))
  else 0

/-- Definitional unfolding of `unifT1JointCoalescentDensity`. -/
theorem unifT1JointCoalescentDensity_def (α x : ℝ) (k : ℕ) (hk : 1 ≤ k) (s : Fin k → ℝ) :
    unifT1JointCoalescentDensity α x k hk s =
      (orderedAntiPos k).indicator
        (fun v ↦ (∏ j : Fin k, x * fellerMu |α| (v j) / (2 * fellerBeta |α| (v j))) *
          Real.exp (-x / fellerBeta |α| (v ⟨k - 1, by omega⟩))) s := by
  classical
  change (if s ∈ orderedAntiPos k then _ else 0) = _
  rw [Set.indicator]

/-- Evaluation of `unifT1JointCoalescentDensity` on `orderedAntiPos k`. -/
@[simp, grind =]
theorem unifT1JointCoalescentDensity_of_mem (α x : ℝ) {k : ℕ} (hk : 1 ≤ k) {s : Fin k → ℝ}
    (hs : s ∈ orderedAntiPos k) :
    unifT1JointCoalescentDensity α x k hk s =
      (∏ j : Fin k, x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
        Real.exp (-x / fellerBeta |α| (s ⟨k - 1, by omega⟩)) := by
  rw [unifT1JointCoalescentDensity_def, Set.indicator_of_mem hs]

/-- `unifT1JointCoalescentDensity` vanishes outside `orderedAntiPos k`. -/
theorem unifT1JointCoalescentDensity_of_notMem (α x : ℝ) {k : ℕ} (hk : 1 ≤ k) {s : Fin k → ℝ}
    (hs : s ∉ orderedAntiPos k) :
    unifT1JointCoalescentDensity α x k hk s = 0 := by
  rw [unifT1JointCoalescentDensity_def, Set.indicator_of_notMem hs]

/-- Nonnegativity of `unifT1JointCoalescentDensity` for $x \ge 0$. -/
theorem unifT1JointCoalescentDensity_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin k → ℝ) : 0 ≤ unifT1JointCoalescentDensity α x k hk s := by
  by_cases hs : s ∈ orderedAntiPos k
  · rw [unifT1JointCoalescentDensity_of_mem α x hk hs]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Real.exp_pos _).le
    have hj := (mem_orderedAntiPos_iff.mp hs).1 j
    have hμ := fellerMu_pos |α| hj; have hβ := fellerBeta_pos |α| hj; positivity
  · rw [unifT1JointCoalescentDensity_of_notMem α x hk hs]

/-- For $k \ge 1$, $x > 0$, and $s > 0$, mixing the conditioned single-founder ancestor probability
against `unifT1PosteriorDensity` over $(s, \infty)$ yields the Poisson mass
`unifT1AncestorProb α x s k`. -/
theorem theorem_unifT1_ancestors_pos (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ t in Set.Ioi s, singleFounderAncestorProb α t x s k * unifT1PosteriorDensity α x t =
      unifT1AncestorProb α x s k := by
  let a : ℝ := x / fellerBeta |α| s
  let g : ℝ → ℝ := fun t ↦ Real.exp (-a) * ((a - x / fellerBeta |α| t) ^ k / (k ! : ℝ))
  have hcongr : Set.EqOn
      (fun t ↦ singleFounderAncestorProb α t x s k * unifT1PosteriorDensity α x t)
      (fun t ↦ Real.exp (-a) *
        ((a - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ) *
          (x * fellerMu |α| t / (2 * fellerBeta |α| t))))
      (Set.Ioi s) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans hs ht
    dsimp only
    rw [singleFounderAncestorProb_of_pos α t x s hk, unifT1PosteriorDensity_of_pos α x ht_pos,
      singleFounderEta_def]
    have h1 : x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹) = a - x / fellerBeta |α| t := by
      dsimp only [a]; ring
    have hexp : Real.exp (-(x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))) *
        Real.exp (-x / fellerBeta |α| t) = Real.exp (-a) := by
      rw [← Real.exp_add]; dsimp only [a]; congr 1; ring
    rw [h1]
    calc
      (a - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ) *
          Real.exp (-(a - x / fellerBeta |α| t)) *
          (x / 2 * (fellerMu |α| t / fellerBeta |α| t) * Real.exp (-x / fellerBeta |α| t))
        = (Real.exp (-(x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))) *
            Real.exp (-x / fellerBeta |α| t)) *
            ((a - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ) *
              (x * fellerMu |α| t / (2 * fellerBeta |α| t))) := by rw [← h1]; ring
      _ = _ := by rw [hexp]
  have hderiv : ∀ t ∈ Set.Ici s, HasDerivAt g
      (Real.exp (-a) * ((a - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ) *
        (x * fellerMu |α| t / (2 * fellerBeta |α| t)))) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hs ht
    have hinv := hasDerivAt_inv_fellerBeta |α| ht_pos
    have hinner : HasDerivAt (fun u ↦ a - x / fellerBeta |α| u)
        (x * fellerMu |α| t / (2 * fellerBeta |α| t)) t := by
      have h1 : HasDerivAt (fun u ↦ a - x * (fellerBeta |α| u)⁻¹)
          (-(x * -(fellerMu |α| t / (2 * fellerBeta |α| t)))) t := (hinv.const_mul x).const_sub a
      have hfun : (fun u ↦ a - x * (fellerBeta |α| u)⁻¹) = fun u ↦ a - x / fellerBeta |α| u := by
        ext u; rw [div_eq_mul_inv]
      rw [hfun] at h1
      rwa [show -(x * -(fellerMu |α| t / (2 * fellerBeta |α| t))) =
        x * fellerMu |α| t / (2 * fellerBeta |α| t) by ring] at h1
    have hpow := ((hinner.pow k).div_const (k ! : ℝ)).const_mul (Real.exp (-a))
    convert hpow using 1
    have hk_eq : (k : ℝ) / (k ! : ℝ) = (((k - 1)! : ℝ))⁻¹ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.factorial_succ]
      push_cast
      have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_ne, hm1_ne]
    calc
      Real.exp (-a) * ((a - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ) *
          (x * fellerMu |α| t / (2 * fellerBeta |α| t)))
        = Real.exp (-a) * (((((k - 1)! : ℝ))⁻¹ * (a - x / fellerBeta |α| t) ^ (k - 1) *
            (x * fellerMu |α| t / (2 * fellerBeta |α| t)))) := by ring
      _ = Real.exp (-a) * (((k : ℝ) * (a - x / fellerBeta |α| t) ^ (k - 1) *
            (x * fellerMu |α| t / (2 * fellerBeta |α| t))) / (k ! : ℝ)) := by
          rw [← hk_eq]; ring
  have hnonneg : ∀ t ∈ Set.Ioi s,
      0 ≤ Real.exp (-a) * ((a - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ) *
        (x * fellerMu |α| t / (2 * fellerBeta |α| t))) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans hs ht
    have hμ := fellerMu_pos |α| ht_pos; have hβ := fellerBeta_pos |α| ht_pos
    have hsub : 0 ≤ a - x / fellerBeta |α| t := by
      have hlt := inv_fellerBeta_sub_pos |α| hs ht
      dsimp only [a]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
      exact mul_nonneg hx.le hlt.le
    positivity
  have hlim : Tendsto g atTop (𝓝 (Real.exp (-a) * (a ^ k / (k ! : ℝ)))) := by
    have hinv : Tendsto (fun t ↦ x / fellerBeta |α| t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_fellerBeta_abs_atTop α).const_mul x
    have h1 : Tendsto (fun t ↦ a - x / fellerBeta |α| t) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub hinv
    exact ((h1.pow k).div_const (k ! : ℝ)).const_mul (Real.exp (-a))
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint]
  have hs_zero : g s = 0 := by
    dsimp only [g, a]
    rw [sub_self, zero_pow (by omega : k ≠ 0), zero_div, mul_zero]
  rw [hs_zero, sub_zero, unifT1AncestorProb_def]
  dsimp only [a]
  rw [neg_div, mul_comm]

/-- For $x > 0$ and $s > 0$, the posterior probability that $A_\infty(s) = 0$ equals
$\mathbb{P}^{\mathrm{unif}\,T_1}(T_1 < s \mid X(T_1) = x) = e^{-x / \beta(s; |\alpha|)}$. -/
theorem theorem_unifT1_ancestors_zero (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ t in Set.Ioo 0 s, unifT1PosteriorDensity α x t = unifT1AncestorProb α x s 0 := by
  have hint_Ioi := integrableOn_unifT1PosteriorDensity_Ioi α hx
  have hfull := integral_unifT1PosteriorDensity_eq_one α hx
  have htail : ∫ t in Set.Ioi s, unifT1PosteriorDensity α x t =
      1 - Real.exp (-x / fellerBeta |α| s) := by
    have hderiv : ∀ t ∈ Set.Ici s, HasDerivAt (fun u ↦ Real.exp (-x / fellerBeta |α| u))
        (unifT1PosteriorDensity α x t) t := fun t ht ↦
      unifT1PosteriorDensity_hasDerivAt α x (lt_of_lt_of_le hs ht)
    have hlim : Tendsto (fun u ↦ Real.exp (-x / fellerBeta |α| u)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun u ↦ -x * (fellerBeta |α| u)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_fellerBeta_abs_atTop α).const_mul (-x)
      have hc : Tendsto (fun u ↦ Real.exp (-x * (fellerBeta |α| u)⁻¹)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          (Real.continuous_exp.tendsto 0).comp hinv
      exact hc.congr fun u ↦ by rw [div_eq_mul_inv]
    exact integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun t _ ↦ unifT1PosteriorDensity_nonneg α hx.le t) hlim
  rw [← Set.Ioc_union_Ioi_eq_Ioi hs.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
    (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hs.le)), htail] at hfull
  rw [← integral_Ioc_eq_integral_Ioo, unifT1AncestorProb_def]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  linarith

/-- For $k \ge 1$ and $s > 0$, the marginal density of the $k$-th coalescent time $T_k$ equals the
derivative of the cumulative Poisson probability
$u \mapsto \sum_{j = 0}^{k - 1} \mathbb{P}^{\mathrm{unif}\,T_1}(A_\infty(u) = j \mid X(T_1) = x)$
at $u = s$. -/
theorem theorem_unifT1_marginalDensity (α : ℝ) {x s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (fun u ↦ ∑ j ∈ Finset.range k, unifT1AncestorProb α x u j)
      (unifT1CoalescentDensity α x k s) s := by
  let Φ : ℝ → ℝ := fun u ↦ x / fellerBeta |α| u
  let ψ : ℝ := x * fellerMu |α| s / (2 * fellerBeta |α| s)
  have hΦ : HasDerivAt Φ (-ψ) s := by
    have h1 := (hasDerivAt_inv_fellerBeta |α| hs).const_mul x
    have hfun : (fun u ↦ x * (fellerBeta |α| u)⁻¹) = Φ := by
      ext u; dsimp [Φ]; rw [div_eq_mul_inv]
    rw [hfun] at h1
    convert h1 using 1
    dsimp only [ψ]; ring
  have hexp : HasDerivAt (fun u ↦ Real.exp (-Φ u)) (ψ * Real.exp (-Φ s)) s := by
    have h := hΦ.neg.exp
    convert h using 1
    simp [ψ, mul_comm]
  have hterm : ∀ j : ℕ, HasDerivAt (fun u ↦ unifT1AncestorProb α x u j)
      (((if j = 0 then (0 : ℝ) else Φ s ^ (j - 1) / ((j - 1)! : ℝ) * (-ψ)) +
        Φ s ^ j / (j ! : ℝ) * ψ) * Real.exp (-Φ s)) s := by
    intro j
    have hfun : (fun u ↦ unifT1AncestorProb α x u j) =
        fun u ↦ (Φ u ^ j / (j ! : ℝ)) * Real.exp (-Φ u) := by
      ext u; rw [unifT1AncestorProb_def]; dsimp only [Φ]; rw [neg_div]
    rw [hfun]
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte,
        zero_add]
      exact hexp
    | succ m =>
      have hpow : HasDerivAt (fun u ↦ Φ u ^ (m + 1) / ((m + 1)! : ℝ))
          ((Φ s ^ m / (m ! : ℝ)) * (-ψ)) s := by
        have h1 := (hΦ.pow (m + 1)).div_const ((m + 1)! : ℝ)
        convert h1 using 1
        have hm : (m ! : ℝ) ≠ 0 := by positivity
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.add_sub_cancel]
        push_cast
        field_simp [hm, hm1]
      have hm := hpow.mul hexp
      convert hm using 1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hsum := HasDerivAt.sum (u := Finset.range k) fun j _ ↦ hterm j
  have hsum_fn : (∑ i ∈ Finset.range k, fun u ↦ unifT1AncestorProb α x u i) =
      fun u ↦ ∑ j ∈ Finset.range k, unifT1AncestorProb α x u j := by
    ext u; simp [Finset.sum_apply]
  rw [hsum_fn] at hsum
  have hsum_val :
      (∑ j ∈ Finset.range k,
        ((if j = 0 then (0 : ℝ) else Φ s ^ (j - 1) / ((j - 1)! : ℝ) * (-ψ)) +
          Φ s ^ j / (j ! : ℝ) * ψ) * Real.exp (-Φ s)) =
      unifT1CoalescentDensity α x k s := by
    rw [← Finset.sum_mul]
    let a : ℕ → ℝ := fun j ↦ Φ s ^ j / (j ! : ℝ) * ψ
    have hsplit : ∀ j ∈ Finset.range k,
        ((if j = 0 then (0 : ℝ) else Φ s ^ (j - 1) / ((j - 1)! : ℝ) * (-ψ)) +
          Φ s ^ j / (j ! : ℝ) * ψ) =
        if j = 0 then a 0 else a j - a (j - 1) := fun j _ ↦ by
      cases j with
      | zero => simp [a]
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, a]
        ring
    rw [Finset.sum_congr rfl hsplit]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    have hind : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), (if j = 0 then a 0 else a j - a (j - 1)) = a n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp [Nat.add_eq_zero_iff]
    rw [hind m, unifT1CoalescentDensity_of_mem α x (by omega : 1 ≤ m + 1) hs]
    simp only [Nat.add_sub_cancel, a, Φ, ψ, neg_div]
  rwa [hsum_val] at hsum

end Papers.arxiv_2504_19428

end
