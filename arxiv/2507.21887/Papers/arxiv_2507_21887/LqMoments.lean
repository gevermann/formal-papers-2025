module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.VonBahrEsseen
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2507_21887.MartingaleTheorem

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex von Bahr–Esseen Inequalities, Assumption (A3), and $L^q$ Innovation Bounds

This module formalizes Subsection 2.4, the supercriticality comparison of Subsection 2.2, and the
first half of the proof of Theorem 2.3 (Section 4, lines 1020–1092) of Kolesko, Meiners, and
Tomic (`arXiv:2507.21887v1`):

1. **Complex von Bahr–Esseen inequalities (`complex_vonBahrEsseen_martingaleDifference`,
   `complex_vonBahrEsseen_indep`)**: extending `PaperLib`'s real von Bahr–Esseen bounds to
   $\mathbb{C}$-valued martingale-difference sequences and independent centered random variables
   for $1 < q \le 2$, deriving all partial-sum and component integrability facts directly.
2. **$L^q$ innovation integrability from Assumption (A3)**:
   `hasFiniteLqOffspringMoment_integrable_hsNorm_reprodY` derives
   $\mathbf{E}[\|Y_u(\lambda)\|_\mathsf{HS}^q] < \infty$ and `MemLp` in $L^q$ for every
   $u \in \mathcal{I}$ from `HasFiniteLqOffspringMoment P k q lam.re`.
3. **Exponential-matrix decay and Perron–Frobenius Neumann series bounds**:
   `exists_nodeTerm_rpow_le`, `exists_delta_gt_malthusian_of_div_lt`,
   `summable_pow_laplaceRealMatrix_of_gt_malthusian`, `exists_pos_laplaceRealMatrix_of_malthusian`,
   and `exists_strict_supercritical_entry`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Complex von Bahr–Esseen inequalities (Section 4, lines 1054–1070) -/

/-- Convexity $L^q$ triangle inequality in any seminormed group for $q \ge 1$:
$\|a + b\|^q \le 2^{q - 1} (\|a\|^q + \|b\|^q)$. -/
theorem norm_add_rpow_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) {q : ℝ}
    (hq : 1 ≤ q) :
    ‖a + b‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
  have hconv := (convexOn_rpow hq).2
    (mem_Ici.mpr (norm_nonneg a)) (mem_Ici.mpr (norm_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos q
  have hle : ‖a + b‖ ^ q ≤ (‖a‖ + ‖b‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) (by linarith)
  have hhalf : ((‖a‖ + ‖b‖) / 2) ^ q = (‖a‖ + ‖b‖) ^ q / (2 : ℝ) ^ q :=
    Real.div_rpow (add_nonneg (norm_nonneg a) (norm_nonneg b)) zero_le_two q
  rw [show (1 / 2 : ℝ) * ‖a‖ + 1 / 2 * ‖b‖ = (‖a‖ + ‖b‖) / 2 by ring, hhalf] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ q * (1 / 2 * ‖a‖ ^ q + 1 / 2 * ‖b‖ ^ q) =
      (2 : ℝ) ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hle.trans hmul

/-- For $1 < q$ and $z \in \mathbb{C}$,
$\|z\|^q \le 2^{q - 1} (|\mathrm{Re}(z)|^q + |\mathrm{Im}(z)|^q)$. -/
theorem norm_complex_rpow_le_re_add_im_rpow (z : ℂ) {q : ℝ} (hq : 1 < q) :
    ‖z‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (|z.re| ^ q + |z.im| ^ q) := by
  have hconv := (convexOn_rpow hq.le).2
    (mem_Ici.mpr (abs_nonneg z.re)) (mem_Ici.mpr (abs_nonneg z.im))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos q
  have hle : ‖z‖ ^ q ≤ (|z.re| + |z.im|) ^ q :=
    Real.rpow_le_rpow (norm_nonneg z) (Complex.norm_le_abs_re_add_abs_im z) (by linarith)
  have hhalf : ((|z.re| + |z.im|) / 2) ^ q = (|z.re| + |z.im|) ^ q / (2 : ℝ) ^ q :=
    Real.div_rpow (add_nonneg (abs_nonneg z.re) (abs_nonneg z.im)) zero_le_two q
  rw [show (1 / 2 : ℝ) * |z.re| + 1 / 2 * |z.im| = (|z.re| + |z.im|) / 2 by ring, hhalf] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ q * (1 / 2 * |z.re| ^ q + 1 / 2 * |z.im| ^ q) =
      (2 : ℝ) ^ (q - 1) * (|z.re| ^ q + |z.im| ^ q) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hle.trans hmul

/-- For $0 \le q$ and $z \in \mathbb{C}$,
$|\mathrm{Re}(z)|^q + |\mathrm{Im}(z)|^q \le 2 \|z\|^q$. -/
theorem abs_re_rpow_add_abs_im_rpow_le (z : ℂ) {q : ℝ} (hq : 0 ≤ q) :
    |z.re| ^ q + |z.im| ^ q ≤ 2 * ‖z‖ ^ q := by
  have hre : |z.re| ^ q ≤ ‖z‖ ^ q :=
    Real.rpow_le_rpow (abs_nonneg z.re) (Complex.abs_re_le_norm z) hq
  have him : |z.im| ^ q ≤ ‖z‖ ^ q :=
    Real.rpow_le_rpow (abs_nonneg z.im) (Complex.abs_im_le_norm z) hq
  linarith

private lemma integrable_rpow_sum_of_integrable_rpow {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] {f : ι → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (s : Finset ι) (hm : ∀ i ∈ s, AEStronglyMeasurable (f i) P)
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ ‖f i ω‖ ^ q) P) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, f i ω‖ ^ q) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | @insert k s hks ih =>
    have hm_k := hm k (mem_insert_self k s)
    have hm_s : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      Finset.aestronglyMeasurable_fun_sum s fun i hi ↦ hm i (mem_insert_of_mem hi)
    have hint_k := hint k (mem_insert_self k s)
    have hint_s := ih (fun i hi ↦ hm i (mem_insert_of_mem hi))
      (fun i hi ↦ hint i (mem_insert_of_mem hi))
    have hcont : Continuous (fun x : E ↦ ‖x‖ ^ q) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖∑ i ∈ insert k s, f i ω‖ ^ q) P :=
      (hcont.comp_aestronglyMeasurable (hm_k.add hm_s)).congr
        (Eventually.of_forall fun ω ↦ by simp only [Pi.add_apply, sum_insert hks])
    refine ((hint_k.add hint_s).const_mul ((2 : ℝ) ^ (q - 1))).mono' hsm ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q), sum_insert hks]
    exact norm_add_rpow_le (f k ω) (∑ i ∈ s, f i ω) hq

/-- **Complex martingale-difference von Bahr–Esseen inequality** (Section 4, Proof of Theorem 2.3,
lines 1054–1065): if $X : \mathbb{N} \to \Omega \to \mathbb{C}$ has real and imaginary parts
forming real martingale-difference sequences with respect to $(\mathcal{F}, P)$ and $1 < q \le 2$,
then $\mathbf{E}\left[\left\|\sum_{k=0}^{N-1} X_k\right\|^q\right] \le
4 \sum_{k=0}^{N-1} \mathbf{E}[\|X_k\|^q]$. -/
theorem complex_vonBahrEsseen_martingaleDifference
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℂ} {𝓕 : Filtration ℕ mΩ} [SigmaFiniteFiltration P 𝓕]
    (hre : IsMartingaleDifference (fun k ω ↦ (X k ω).re) 𝓕 P)
    (him : IsMartingaleDifference (fun k ω ↦ (X k ω).im) 𝓕 P)
    {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2) {N : ℕ}
    (hint : ∀ k < N, Integrable (fun ω ↦ ‖X k ω‖ ^ q) P) :
    ∫ ω, ‖∑ k ∈ range N, X k ω‖ ^ q ∂P ≤
      4 * ∑ k ∈ range N, ∫ ω, ‖X k ω‖ ^ q ∂P := by
  have hm_re : ∀ k, AEStronglyMeasurable (fun ω ↦ (X k ω).re) P :=
    fun k ↦ (hre.integrable k).aestronglyMeasurable
  have hm_im : ∀ k, AEStronglyMeasurable (fun ω ↦ (X k ω).im) P :=
    fun k ↦ (him.integrable k).aestronglyMeasurable
  have hm_X : ∀ k, AEStronglyMeasurable (X k) P := fun k ↦ by
    have hEq : X k = fun ω ↦ ((X k ω).re : ℂ) + Complex.I * ((X k ω).im : ℂ) := by
      ext ω; apply Complex.ext <;> simp
    rw [hEq]
    exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (hm_re k)).add
      ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (hm_im k)).const_mul Complex.I)
  have hcont_abs : Continuous (fun x : ℝ ↦ |x| ^ q) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hint_re : ∀ k < N, Integrable (fun ω ↦ |(X k ω).re| ^ q) P := fun k hk ↦ by
    refine (hint k hk).mono' (hcont_abs.comp_aestronglyMeasurable (hm_re k)) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith)
  have hint_im : ∀ k < N, Integrable (fun ω ↦ |(X k ω).im| ^ q) P := fun k hk ↦ by
    refine (hint k hk).mono' (hcont_abs.comp_aestronglyMeasurable (hm_im k)) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith)
  have hint_re_sum : Integrable (fun ω ↦ |martingaleSum (fun k ω' ↦ (X k ω').re) N ω| ^ q) P := by
    simpa [martingaleSum_def, Real.norm_eq_abs] using integrable_rpow_sum_of_integrable_rpow
      hq₁.le (range N) (fun k _ ↦ hm_re k) fun k hk ↦ hint_re k (mem_range.mp hk)
  have hint_im_sum : Integrable (fun ω ↦ |martingaleSum (fun k ω' ↦ (X k ω').im) N ω| ^ q) P := by
    simpa [martingaleSum_def, Real.norm_eq_abs] using integrable_rpow_sum_of_integrable_rpow
      hq₁.le (range N) (fun k _ ↦ hm_im k) fun k hk ↦ hint_im k (mem_range.mp hk)
  have hint_sum : Integrable (fun ω ↦ ‖∑ k ∈ range N, X k ω‖ ^ q) P :=
    integrable_rpow_sum_of_integrable_rpow hq₁.le (range N)
      (fun k _ ↦ hm_X k) fun k hk ↦ hint k (mem_range.mp hk)
  have hpt : ∀ ω, ‖∑ k ∈ range N, X k ω‖ ^ q ≤
      (2 : ℝ) ^ (q - 1) *
        (|martingaleSum (fun k ω' ↦ (X k ω').re) N ω| ^ q +
          |martingaleSum (fun k ω' ↦ (X k ω').im) N ω| ^ q) := fun ω ↦ by
    have h1 := norm_complex_rpow_le_re_add_im_rpow (∑ k ∈ range N, X k ω) hq₁
    have hre_eq : (∑ k ∈ range N, X k ω).re = martingaleSum (fun k ω' ↦ (X k ω').re) N ω := by
      simp [martingaleSum_def]
    have him_eq : (∑ k ∈ range N, X k ω).im = martingaleSum (fun k ω' ↦ (X k ω').im) N ω := by
      simp [martingaleSum_def]
    rwa [hre_eq, him_eq] at h1
  have h1 : ∫ ω, ‖∑ k ∈ range N, X k ω‖ ^ q ∂P ≤
      (2 : ℝ) ^ (q - 1) *
        (∫ ω, |martingaleSum (fun k ω' ↦ (X k ω').re) N ω| ^ q ∂P +
          ∫ ω, |martingaleSum (fun k ω' ↦ (X k ω').im) N ω| ^ q ∂P) := by
    calc
      ∫ ω, ‖∑ k ∈ range N, X k ω‖ ^ q ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (q - 1) *
            (|martingaleSum (fun k ω' ↦ (X k ω').re) N ω| ^ q +
              |martingaleSum (fun k ω' ↦ (X k ω').im) N ω| ^ q) ∂P :=
          integral_mono hint_sum ((hint_re_sum.add hint_im_sum).const_mul _) hpt
      _ = (2 : ℝ) ^ (q - 1) *
            (∫ ω, |martingaleSum (fun k ω' ↦ (X k ω').re) N ω| ^ q ∂P +
              ∫ ω, |martingaleSum (fun k ω' ↦ (X k ω').im) N ω| ^ q ∂P) := by
          rw [integral_const_mul, integral_add hint_re_sum hint_im_sum]
  have hvb_re := hre.integral_abs_martingaleSum_rpow_le hq₁ hq₂ hint_re
  have hvb_im := him.integral_abs_martingaleSum_rpow_le hq₁ hq₂ hint_im
  have h2 :
      (∑ k ∈ range N, ∫ ω, |(X k ω).re| ^ q ∂P) +
        (∑ k ∈ range N, ∫ ω, |(X k ω).im| ^ q ∂P) ≤
      2 * ∑ k ∈ range N, ∫ ω, ‖X k ω‖ ^ q ∂P := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < N := mem_range.mp hk
    rw [← integral_add (hint_re k hk_lt) (hint_im k hk_lt), ← integral_const_mul]
    exact integral_mono ((hint_re k hk_lt).add (hint_im k hk_lt)) ((hint k hk_lt).const_mul 2)
      fun ω ↦ abs_re_rpow_add_abs_im_rpow_le (X k ω) (by linarith)
  have hpow_prod : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (2 - q) * 2 = 4 := by
    rw [← Real.rpow_add two_pos, show (q - 1) + (2 - q) = (1 : ℝ) by ring, Real.rpow_one]
    norm_num
  have h2a_pos : 0 ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_nonneg zero_le_two _
  have h2b_pos : 0 ≤ (2 : ℝ) ^ (2 - q) := Real.rpow_nonneg zero_le_two _
  calc
    ∫ ω, ‖∑ k ∈ range N, X k ω‖ ^ q ∂P
      ≤ (2 : ℝ) ^ (q - 1) *
          ((2 : ℝ) ^ (2 - q) * ∑ k ∈ range N, ∫ ω, |(X k ω).re| ^ q ∂P +
            (2 : ℝ) ^ (2 - q) * ∑ k ∈ range N, ∫ ω, |(X k ω).im| ^ q ∂P) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add hvb_re hvb_im) h2a_pos)
    _ = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (2 - q) *
          ((∑ k ∈ range N, ∫ ω, |(X k ω).re| ^ q ∂P) +
            (∑ k ∈ range N, ∫ ω, |(X k ω).im| ^ q ∂P)) := by ring
    _ ≤ (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (2 - q) * (2 * ∑ k ∈ range N, ∫ ω, ‖X k ω‖ ^ q ∂P) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg h2a_pos h2b_pos)
    _ = 4 * ∑ k ∈ range N, ∫ ω, ‖X k ω‖ ^ q ∂P := by
        rw [← mul_assoc, hpow_prod]

/-- **Complex independent-sum von Bahr–Esseen inequality** (Section 4, Proof of Theorem 2.3,
lines 1031–1040 & 1068–1075): for an independent family $X : \iota \to \Omega \to \mathbb{C}$ of
centered complex random variables ($1 < q \le 2$),
$\mathbf{E}\left[\left\|\sum_{i \in s} X_i\right\|^q\right] \le
4 \sum_{i \in s} \mathbf{E}[\|X_i\|^q]$. -/
theorem complex_vonBahrEsseen_indep
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι → Ω → ℂ} {s : Finset ι}
    (hind_re : iIndepFun (fun i ω ↦ (X i ω).re) P)
    (hind_im : iIndepFun (fun i ω ↦ (X i ω).im) P)
    {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    (hmeas_re : ∀ i ∈ s, AEMeasurable (fun ω ↦ (X i ω).re) P)
    (hmeas_im : ∀ i ∈ s, AEMeasurable (fun ω ↦ (X i ω).im) P)
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ ‖X i ω‖ ^ q) P)
    (hmean_re : ∀ i ∈ s, ∫ ω, (X i ω).re ∂P = 0)
    (hmean_im : ∀ i ∈ s, ∫ ω, (X i ω).im ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ q ∂P ≤
      4 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ q ∂P := by
  have hm_re : ∀ i ∈ s, AEStronglyMeasurable (fun ω ↦ (X i ω).re) P :=
    fun i hi ↦ (hmeas_re i hi).aestronglyMeasurable
  have hm_im : ∀ i ∈ s, AEStronglyMeasurable (fun ω ↦ (X i ω).im) P :=
    fun i hi ↦ (hmeas_im i hi).aestronglyMeasurable
  have hm_X : ∀ i ∈ s, AEStronglyMeasurable (X i) P := fun i hi ↦ by
    have hEq : X i = fun ω ↦ ((X i ω).re : ℂ) + Complex.I * ((X i ω).im : ℂ) := by
      ext ω; apply Complex.ext <;> simp
    rw [hEq]
    exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (hm_re i hi)).add
      ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (hm_im i hi)).const_mul Complex.I)
  have hcont_abs : Continuous (fun x : ℝ ↦ |x| ^ q) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hint_re : ∀ i ∈ s, Integrable (fun ω ↦ |(X i ω).re| ^ q) P := fun i hi ↦ by
    refine (hint i hi).mono' (hcont_abs.comp_aestronglyMeasurable (hm_re i hi)) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith)
  have hint_im : ∀ i ∈ s, Integrable (fun ω ↦ |(X i ω).im| ^ q) P := fun i hi ↦ by
    refine (hint i hi).mono' (hcont_abs.comp_aestronglyMeasurable (hm_im i hi)) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith)
  have hint_re_sum : Integrable (fun ω ↦ |∑ i ∈ s, (X i ω).re| ^ q) P := by
    simpa [Real.norm_eq_abs] using integrable_rpow_sum_of_integrable_rpow hq₁.le s hm_re hint_re
  have hint_im_sum : Integrable (fun ω ↦ |∑ i ∈ s, (X i ω).im| ^ q) P := by
    simpa [Real.norm_eq_abs] using integrable_rpow_sum_of_integrable_rpow hq₁.le s hm_im hint_im
  have hint_sum : Integrable (fun ω ↦ ‖∑ i ∈ s, X i ω‖ ^ q) P :=
    integrable_rpow_sum_of_integrable_rpow hq₁.le s hm_X hint
  have hpt : ∀ ω, ‖∑ i ∈ s, X i ω‖ ^ q ≤
      (2 : ℝ) ^ (q - 1) * (|∑ i ∈ s, (X i ω).re| ^ q + |∑ i ∈ s, (X i ω).im| ^ q) := fun ω ↦ by
    simpa using norm_complex_rpow_le_re_add_im_rpow (∑ i ∈ s, X i ω) hq₁
  have h1 : ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ q ∂P ≤
      (2 : ℝ) ^ (q - 1) *
        (∫ ω, |∑ i ∈ s, (X i ω).re| ^ q ∂P + ∫ ω, |∑ i ∈ s, (X i ω).im| ^ q ∂P) := by
    calc
      ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ q ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (q - 1) *
            (|∑ i ∈ s, (X i ω).re| ^ q + |∑ i ∈ s, (X i ω).im| ^ q) ∂P :=
          integral_mono hint_sum ((hint_re_sum.add hint_im_sum).const_mul _) hpt
      _ = (2 : ℝ) ^ (q - 1) *
            (∫ ω, |∑ i ∈ s, (X i ω).re| ^ q ∂P + ∫ ω, |∑ i ∈ s, (X i ω).im| ^ q ∂P) := by
          rw [integral_const_mul, integral_add hint_re_sum hint_im_sum]
  have hvb_re := hind_re.integral_abs_sum_rpow_le hq₁ hq₂ hmeas_re hint_re hmean_re
  have hvb_im := hind_im.integral_abs_sum_rpow_le hq₁ hq₂ hmeas_im hint_im hmean_im
  have h2 :
      (∑ i ∈ s, ∫ ω, |(X i ω).re| ^ q ∂P) + (∑ i ∈ s, ∫ ω, |(X i ω).im| ^ q ∂P) ≤
      2 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ q ∂P := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [← integral_add (hint_re i hi) (hint_im i hi), ← integral_const_mul]
    exact integral_mono ((hint_re i hi).add (hint_im i hi)) ((hint i hi).const_mul 2)
      fun ω ↦ abs_re_rpow_add_abs_im_rpow_le (X i ω) (by linarith)
  have hpow_prod : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (2 - q) * 2 = 4 := by
    rw [← Real.rpow_add two_pos, show (q - 1) + (2 - q) = (1 : ℝ) by ring, Real.rpow_one]
    norm_num
  have h2a_pos : 0 ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_nonneg zero_le_two _
  have h2b_pos : 0 ≤ (2 : ℝ) ^ (2 - q) := Real.rpow_nonneg zero_le_two _
  calc
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ q ∂P
      ≤ (2 : ℝ) ^ (q - 1) *
          ((2 : ℝ) ^ (2 - q) * ∑ i ∈ s, ∫ ω, |(X i ω).re| ^ q ∂P +
            (2 : ℝ) ^ (2 - q) * ∑ i ∈ s, ∫ ω, |(X i ω).im| ^ q ∂P) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add hvb_re hvb_im) h2a_pos)
    _ = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (2 - q) *
          ((∑ i ∈ s, ∫ ω, |(X i ω).re| ^ q ∂P) + (∑ i ∈ s, ∫ ω, |(X i ω).im| ^ q ∂P)) := by ring
    _ ≤ (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (2 - q) * (2 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ q ∂P) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg h2a_pos h2b_pos)
    _ = 4 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ q ∂P := by
        rw [← mul_assoc, hpow_prod]

/-! ### 2. Hilbert–Schmidt bounds, Assumption (A3), and $L^q$ innovation integrability -/

/-- The selection-Kronecker matrix $E \otimes \mathsf{e}_i$ preserves the Hilbert–Schmidt norm:
$\|E \otimes \mathsf{e}_i\|_\mathsf{HS}^2 = \|E\|_\mathsf{HS}^2$. -/
@[simp, grind =]
theorem hsNormSq_kroneckerRow {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p) :
    hsNormSq (kroneckerRow E i) = hsNormSq E := by
  rw [hsNormSq_def, hsNormSq_def]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_eq_single i]
  · simp [kroneckerRow_apply]
  · intro m _ hm; simp [kroneckerRow_apply, hm]
  · intro hmem; exact (hmem (mem_univ i)).elim

/-- $\|E \otimes \mathsf{e}_i\|_\mathsf{HS} = \|E\|_\mathsf{HS}$. -/
@[simp, grind =]
theorem hsNorm_kroneckerRow {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p) :
    hsNorm (kroneckerRow E i) = hsNorm E := by
  rw [hsNorm_def, hsNorm_def, hsNormSq_kroneckerRow]

/-- Entrywise $L^q$ bound on $(E \otimes \mathsf{e}_i) M$ via submultiplicativity of `hsNorm`
(Section 4, Proof of Theorem 2.3, line 1080): for $q \ge 0$,
$\|((E \otimes \mathsf{e}_i) M)_{r, j}\|^q \le \|E\|_\mathsf{HS}^q \|M\|_\mathsf{HS}^q$. -/
theorem norm_kroneckerRow_mul_apply_rpow_le {k p : ℕ}
    (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p)
    (M : Matrix (Fin k × Fin p) (Fin p) ℂ) (r : Fin k) (j : Fin p)
    {q : ℝ} (hq : 0 ≤ q) :
    ‖(kroneckerRow E i * M) r j‖ ^ q ≤ (hsNorm E) ^ q * (hsNorm M) ^ q := by
  have h1 : ‖(kroneckerRow E i * M) r j‖ ≤ hsNorm E * hsNorm M := by
    calc
      ‖(kroneckerRow E i * M) r j‖
        ≤ hsNorm (kroneckerRow E i * M) := norm_entry_le_hsNorm _ r j
      _ ≤ hsNorm (kroneckerRow E i) * hsNorm M := hsNorm_mul_le _ _
      _ = hsNorm E * hsNorm M := by rw [hsNorm_kroneckerRow]
  calc
    ‖(kroneckerRow E i * M) r j‖ ^ q
      ≤ (hsNorm E * hsNorm M) ^ q := Real.rpow_le_rpow (norm_nonneg _) h1 hq
    _ = (hsNorm E) ^ q * (hsNorm M) ^ q := Real.mul_rpow (hsNorm_nonneg _) (hsNorm_nonneg _)

/-- Continuity of the Hilbert–Schmidt norm on finite matrices. -/
theorem continuous_hsNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun M : Matrix m n ℂ ↦ hsNorm M) := by
  rw [show (fun M : Matrix m n ℂ ↦ hsNorm M) =
      fun M ↦ Real.sqrt (∑ i : m, ∑ j : n, ‖M i j‖ ^ 2) by
    ext M; rw [hsNorm_def, hsNormSq_def]]
  refine Continuous.sqrt (continuous_finsetSum univ fun i _ ↦
    continuous_finsetSum univ fun j _ ↦ ?_)
  exact ((Continuous.matrix_elem continuous_id i j).norm).pow 2

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [sum_insert has, sum_insert has, add_sq]
    have ha : 0 ≤ f a := hf a (mem_insert_self a s)
    have hs : 0 ≤ ∑ x ∈ s, f x := sum_nonneg fun x hx ↦ hf x (mem_insert_of_mem hx)
    have ih' := ih fun x hx ↦ hf x (mem_insert_of_mem hx)
    nlinarith [mul_nonneg ha hs]

/-- Upper bound for the Hilbert–Schmidt norm by the sum of entry norms. -/
theorem hsNorm_le_sum_norm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    hsNorm M ≤ ∑ i : m, ∑ j : n, ‖M i j‖ := by
  rw [hsNorm_def, hsNormSq_def]
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  have heq : (∑ i : m, ∑ j : n, ‖M i j‖ ^ 2) = ∑ q : m × n, ‖M q.1 q.2‖ ^ 2 :=
    (Fintype.sum_prod_type fun q : m × n ↦ ‖M q.1 q.2‖ ^ 2).symm
  have heq2 : (∑ i : m, ∑ j : n, ‖M i j‖) = ∑ q : m × n, ‖M q.1 q.2‖ :=
    (Fintype.sum_prod_type fun q : m × n ↦ ‖M q.1 q.2‖).symm
  rw [heq, heq2]
  exact sum_sq_le_sq_sum univ (fun q : m × n ↦ ‖M q.1 q.2‖) fun _ _ ↦ norm_nonneg _

private lemma rpow_finset_sum_le_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ s, f i) ^ q ≤ (s.card : ℝ≥0∞) ^ q * ∑ i ∈ s, (f i) ^ q := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hq]
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hs
    have hsum_le : ∑ i ∈ s, f i ≤ (s.card : ℝ≥0∞) * f i₀ := by
      calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f i₀ := sum_le_sum fun i hi ↦ hmax i hi
        _ = (s.card : ℝ≥0∞) * f i₀ := by simp
    have hrpow : (∑ i ∈ s, f i) ^ q ≤ ((s.card : ℝ≥0∞) * f i₀) ^ q :=
      ENNReal.rpow_le_rpow hsum_le hq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le] at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i ↦ f i ^ q)
      (fun _ _ ↦ bot_le) hi₀) bot_le)

namespace MultitypeBranchingProcess

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-- For $s \ge 0$ and $l \le k - 1$, $s^l \le 1 + s^{k - 1}$
(Section 4, Proof of Theorem 2.3, line 1036). -/
theorem pow_le_one_add_pow {s : ℝ} (hs : 0 ≤ s) {l k : ℕ} (hl : l ≤ k - 1) :
    s ^ l ≤ 1 + s ^ (k - 1) := by
  by_cases hs1 : s ≤ 1
  · have h1 : s ^ l ≤ 1 := pow_le_one₀ hs hs1
    have h2 : 0 ≤ s ^ (k - 1) := pow_nonneg hs (k - 1)
    linarith
  · have hs1' : 1 < s := not_le.mp hs1
    have h1 : s ^ l ≤ s ^ (k - 1) := pow_le_pow_right₀ hs1'.le hl
    linarith

/-- Pointwise bound on each entry of `nodeExpIntegral k lam 0 (Set.Ici 0) u ω` by the
polynomial-exponential offspring weighted sum `B.offspringWeightedENNReal k lam.re u i j ω`
(Section 4, Proof of Theorem 2.3, lines 1035–1038). -/
theorem enorm_nodeExpIntegral_Ici_le_offspringWeightedENNReal (k : ℕ) (lam : ℂ) (u : List ℕ)
    (ω : Ω) (l m : Fin k) (i j : Fin p) :
    ‖B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω (l, i) (m, j)‖ₑ ≤
      B.offspringWeightedENNReal k lam.re u i j ω := by
  rw [nodeExpIntegral_apply, offspringWeightedENNReal_def]
  refine (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine setLIntegral_mono_ae (by fun_prop) ?_
  filter_upwards with s hs
  have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
  rw [zero_sub]
  have hreal : ‖expMatrix k lam (-s) l m‖ ≤ (1 + s ^ (k - 1)) * Real.exp (-lam.re * s) := by
    rw [norm_expMatrix_neg_apply lam hs0 l m]
    split_ifs with hlm
    · have hl_le : (m : ℕ) - (l : ℕ) ≤ k - 1 := by
        have hm : (m : ℕ) < k := m.2
        omega
      have hfac : (1 : ℝ) ≤ (((m : ℕ) - (l : ℕ)).factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have hdiv : s ^ ((m : ℕ) - (l : ℕ)) / (((m : ℕ) - (l : ℕ)).factorial : ℝ) ≤
          1 + s ^ (k - 1) :=
        (div_le_self (pow_nonneg hs0 _) hfac).trans (pow_le_one_add_pow hs0 hl_le)
      rw [mul_comm (Real.exp (-lam.re * s))]
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    · exact mul_nonneg (add_nonneg zero_le_one (pow_nonneg hs0 _)) (Real.exp_pos _).le
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Derivation of $L^q$-integrability of $Y_u(\lambda)$ from Assumption (A3)**
(Section 4, Proof of Theorem 2.3, lines 1022–1039):
if `B.IsIIDBranchingLaw P` and `B.HasFiniteLqOffspringMoment P k q lam.re`, then for every node
$u \in \mathcal{I}$, both `(hsNorm (B.reprodY lam A u ·)) ^ q` and `‖B.reprodY lam A u ·‖ ^ q` are
$P$-integrable, `MemLp (B.reprodY lam A u) (ENNReal.ofReal q) P` holds, and
$\mathbf{E}[\|Y_u(\lambda)\|_\mathsf{HS}^q] =
\mathbf{E}[\|Y_\varnothing(\lambda)\|_\mathsf{HS}^q]$. -/
theorem hasFiniteLqOffspringMoment_integrable_hsNorm_reprodY {P : Measure Ω} {k : ℕ}
    {lam : ℂ} {q : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA3 : B.HasFiniteLqOffspringMoment P k q lam.re)
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    Integrable (fun ω ↦ (hsNorm (B.reprodY lam A [] ω)) ^ q) P ∧
      Integrable (fun ω ↦ (hsNorm (B.reprodY lam A u ω)) ^ q) P ∧
      Integrable (fun ω ↦ ‖B.reprodY lam A u ω‖ ^ q) P ∧
      MemLp (B.reprodY lam A u) (ENNReal.ofReal q) P ∧
      ∫ ω, (hsNorm (B.reprodY lam A u ω)) ^ q ∂P =
        ∫ ω, (hsNorm (B.reprodY lam A [] ω)) ^ q ∂P := by
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨hq₁, _, hmom⟩ := (B.hasFiniteLqOffspringMoment_def P k q lam.re).mp hA3
  have hq_pos : 0 < q := zero_lt_one.trans hq₁
  let M_A : ℝ≥0∞ := ∑ m : Fin k, ∑ j' : Fin p, ∑ j : Fin p, ‖A m j' j‖ₑ
  have hMA_top : M_A < ⊤ :=
    ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.sum_lt_top.mpr fun _ _ ↦
      ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top
  have hA_le : ∀ m j' j, ‖A m j' j‖ₑ ≤ M_A := fun m j' j ↦
    (single_le_sum (f := fun j ↦ ‖A m j' j‖ₑ) (fun _ _ ↦ bot_le) (mem_univ j)).trans
      ((single_le_sum (f := fun j' ↦ ∑ j : Fin p, ‖A m j' j‖ₑ) (fun _ _ ↦ bot_le)
        (mem_univ j')).trans
        (single_le_sum (f := fun m ↦ ∑ j' : Fin p, ∑ j : Fin p, ‖A m j' j‖ₑ)
          (fun _ _ ↦ bot_le) (mem_univ m)))
  have hentry_le : ∀ (ω : Ω) (l : Fin k) (i j : Fin p),
      ‖B.reprodY lam A [] ω (l, i) j‖ₑ ≤
        M_A * (1 + ∑ m : Fin k, ∑ j' : Fin p, B.offspringWeightedENNReal k lam.re [] i j' ω) := by
    intro ω l i j
    rw [reprodY_def, Matrix.sub_apply, reprodZ_def, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsub : ‖(∑ m : Fin k, ∑ j' : Fin p,
        B.nodeExpIntegral k lam 0 (Set.Ici 0) [] ω (l, i) (m, j') *
          stackPoleMatrices A (m, j') j) - stackPoleMatrices A (l, i) j‖ₑ ≤
        (∑ m : Fin k, ∑ j' : Fin p,
          ‖B.nodeExpIntegral k lam 0 (Set.Ici 0) [] ω (l, i) (m, j')‖ₑ * ‖A m j' j‖ₑ) +
          ‖A l i j‖ₑ := by
      refine (eNorm_sub_le).trans (add_le_add ?_ (by simp [stackPoleMatrices_apply]))
      refine (eNorm_sum_le _ _).trans (sum_le_sum fun m _ ↦ (eNorm_sum_le _ _).trans
        (sum_le_sum fun j' _ ↦ by rw [stackPoleMatrices_apply, eNorm_mul]))
    refine hsub.trans ?_
    have hsum1 : (∑ m : Fin k, ∑ j' : Fin p,
        ‖B.nodeExpIntegral k lam 0 (Set.Ici 0) [] ω (l, i) (m, j')‖ₑ * ‖A m j' j‖ₑ) ≤
        M_A * ∑ m : Fin k, ∑ j' : Fin p, B.offspringWeightedENNReal k lam.re [] i j' ω := by
      rw [mul_sum]
      refine sum_le_sum fun m _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun j' _ ↦ ?_
      rw [mul_comm M_A]
      exact mul_le_mul'
        (B.enorm_nodeExpIntegral_Ici_le_offspringWeightedENNReal k lam [] ω l m i j')
        (hA_le m j' j)
    calc
      (∑ m : Fin k, ∑ j' : Fin p,
          ‖B.nodeExpIntegral k lam 0 (Set.Ici 0) [] ω (l, i) (m, j')‖ₑ * ‖A m j' j‖ₑ) +
          ‖A l i j‖ₑ
        ≤ M_A * (∑ m : Fin k, ∑ j' : Fin p, B.offspringWeightedENNReal k lam.re [] i j' ω) +
            M_A * 1 := add_le_add hsum1 (by rw [mul_one]; exact hA_le l i j)
      _ = M_A * (1 + ∑ m : Fin k, ∑ j' : Fin p,
            B.offspringWeightedENNReal k lam.re [] i j' ω) := by
          rw [mul_add, add_comm]
  let N_card : ℕ := Fintype.card ((Fin k × Fin p) × Fin p)
  let K_kp : ℕ := Fintype.card (Fin k × Fin p)
  have hhs_enorm : ∀ ω : Ω,
      ‖hsNorm (B.reprodY lam A [] ω)‖ₑ ≤
        ∑ ri : Fin k × Fin p, ∑ j : Fin p, ‖B.reprodY lam A [] ω ri j‖ₑ := fun ω ↦ by
    have h1 := hsNorm_le_sum_norm (B.reprodY lam A [] ω)
    rw [← ofReal_norm, Real.norm_of_nonneg (hsNorm_nonneg _)]
    calc ENNReal.ofReal (hsNorm (B.reprodY lam A [] ω))
        ≤ ENNReal.ofReal (∑ ri : Fin k × Fin p, ∑ j : Fin p, ‖B.reprodY lam A [] ω ri j‖) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ∑ ri : Fin k × Fin p, ∑ j : Fin p, ‖B.reprodY lam A [] ω ri j‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg
            (f := fun ri : Fin k × Fin p ↦ ∑ j : Fin p, ‖B.reprodY lam A [] ω ri j‖)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)]
          refine sum_congr rfl fun ri _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg
            (f := fun j : Fin p ↦ ‖B.reprodY lam A [] ω ri j‖)
            (fun _ _ ↦ norm_nonneg _)]
          exact sum_congr rfl fun j _ ↦ ofReal_norm _
  let C₁ : ℝ≥0∞ := (N_card : ℝ≥0∞) ^ q * M_A ^ q * (2 : ℝ≥0∞) ^ q
  let C₂ : ℝ≥0∞ := C₁ * (K_kp : ℝ≥0∞) ^ q
  have hC1_top : C₁ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq_pos.le (ENNReal.natCast_ne_top N_card))
      (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hMA_top.ne))
    (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofNat_ne_top)
  have hC2_top : C₂ < ⊤ := ENNReal.mul_lt_top hC1_top
    (ENNReal.rpow_lt_top_of_nonneg hq_pos.le (ENNReal.natCast_ne_top K_kp))
  have hhs_rpow_le : ∀ ω : Ω,
      ‖hsNorm (B.reprodY lam A [] ω)‖ₑ ^ q ≤
        (N_card : ℝ≥0∞) * (Fintype.card (Fin k) : ℝ≥0∞) * C₁ +
          C₂ * (Fintype.card (Fin k) : ℝ≥0∞) * (N_card : ℝ≥0∞) *
            ∑ i : Fin p, ∑ j' : Fin p,
              (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q := fun ω ↦ by
    have h0 : ‖hsNorm (B.reprodY lam A [] ω)‖ₑ ^ q ≤
        (N_card : ℝ≥0∞) ^ q *
          ∑ x : (Fin k × Fin p) × Fin p, ‖B.reprodY lam A [] ω x.1 x.2‖ₑ ^ q := by
      have hrp := ENNReal.rpow_le_rpow (hhs_enorm ω) hq_pos.le
      have hprod : (∑ ri : Fin k × Fin p, ∑ j : Fin p, ‖B.reprodY lam A [] ω ri j‖ₑ) =
          ∑ x : (Fin k × Fin p) × Fin p, ‖B.reprodY lam A [] ω x.1 x.2‖ₑ :=
        (Fintype.sum_prod_type fun x : (Fin k × Fin p) × Fin p ↦
          ‖B.reprodY lam A [] ω x.1 x.2‖ₑ).symm
      rw [hprod] at hrp
      exact hrp.trans (rpow_finset_sum_le_ennreal univ _ hq_pos)
    have hterm : ∀ x : (Fin k × Fin p) × Fin p,
        ‖B.reprodY lam A [] ω x.1 x.2‖ₑ ^ q ≤
          M_A ^ q * (2 : ℝ≥0∞) ^ q * (1 + (K_kp : ℝ≥0∞) ^ q *
            ∑ m : Fin k, ∑ j' : Fin p,
              (B.offspringWeightedENNReal k lam.re [] x.1.2 j' ω) ^ q) := by
      rintro ⟨⟨l, i⟩, j⟩
      have h1 := ENNReal.rpow_le_rpow (hentry_le ω l i j) hq_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le] at h1
      have hsum_pair :
          (1 + ∑ m : Fin k, ∑ j' : Fin p, B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q ≤
            (2 : ℝ≥0∞) ^ q * (1 + (K_kp : ℝ≥0∞) ^ q *
              ∑ m : Fin k, ∑ j' : Fin p,
                (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q) := by
        let g2 : Fin 2 → ℝ≥0∞ := ![1,
          ∑ m : Fin k, ∑ j' : Fin p, B.offspringWeightedENNReal k lam.re [] i j' ω]
        have hg2 := rpow_finset_sum_le_ennreal (univ : Finset (Fin 2)) g2 hq_pos
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          ENNReal.one_rpow, g2] at hg2
        have hinner := rpow_finset_sum_le_ennreal (univ : Finset (Fin k × Fin p))
          (fun mj ↦ B.offspringWeightedENNReal k lam.re [] i mj.2 ω) hq_pos
        have hrhs : (∑ mj : Fin k × Fin p,
              (B.offspringWeightedENNReal k lam.re [] i mj.2 ω) ^ q) =
            ∑ m : Fin k, ∑ j' : Fin p,
              (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q :=
          Fintype.sum_prod_type _
        rw [Fintype.sum_prod_type, hrhs] at hinner
        change (∑ m : Fin k, ∑ j' : Fin p, B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q ≤
            (K_kp : ℝ≥0∞) ^ q * ∑ m : Fin k, ∑ j' : Fin p,
              (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q at hinner
        exact hg2.trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinner) bot_le)
      refine h1.trans ((mul_le_mul_of_nonneg_left hsum_pair bot_le).trans ?_)
      rw [mul_assoc]
    calc
      ‖hsNorm (B.reprodY lam A [] ω)‖ₑ ^ q
        ≤ (N_card : ℝ≥0∞) ^ q * ∑ x : (Fin k × Fin p) × Fin p,
            M_A ^ q * (2 : ℝ≥0∞) ^ q * (1 + (K_kp : ℝ≥0∞) ^ q *
              ∑ m : Fin k, ∑ j' : Fin p,
                (B.offspringWeightedENNReal k lam.re [] x.1.2 j' ω) ^ q) :=
          h0.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hterm x) bot_le)
      _ = ∑ _x : (Fin k × Fin p) × Fin p, C₁ * (1 + (K_kp : ℝ≥0∞) ^ q *
            ∑ m : Fin k, ∑ j' : Fin p,
              (B.offspringWeightedENNReal k lam.re [] _x.1.2 j' ω) ^ q) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_; dsimp [C₁]; ring
      _ ≤ ∑ x : (Fin k × Fin p) × Fin p,
            ((Fintype.card (Fin k) : ℝ≥0∞) * C₁ + C₂ * (Fintype.card (Fin k) : ℝ≥0∞) *
              ∑ i : Fin p, ∑ j' : Fin p,
                (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q) := by
          refine sum_le_sum fun x _ ↦ ?_
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact Fin.elim0 x.1.1
          · rw [mul_add, mul_one]
            have hC1_le : C₁ ≤ (Fintype.card (Fin k) : ℝ≥0∞) * C₁ := by
              refine le_mul_of_one_le_left bot_le (Nat.one_le_cast.mpr ?_)
              rw [Fintype.card_fin]
              exact hkpos
            have hsum_ij : (∑ _m : Fin k, ∑ j' : Fin p,
                  (B.offspringWeightedENNReal k lam.re [] x.1.2 j' ω) ^ q) ≤
                (Fintype.card (Fin k) : ℝ≥0∞) * ∑ i : Fin p, ∑ j' : Fin p,
                  (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q := by
              rw [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i ↦ ∑ j' : Fin p,
                (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q)
                (fun _ _ ↦ bot_le) (mem_univ x.1.2)) bot_le
            refine add_le_add hC1_le ?_
            have hL_eq : C₁ * ((K_kp : ℝ≥0∞) ^ q * ∑ m : Fin k, ∑ j' : Fin p,
                  (B.offspringWeightedENNReal k lam.re [] x.1.2 j' ω) ^ q) =
                C₂ * ∑ m : Fin k, ∑ j' : Fin p,
                  (B.offspringWeightedENNReal k lam.re [] x.1.2 j' ω) ^ q := by
              dsimp only [C₂]; ring
            have hR_eq : C₂ * (Fintype.card (Fin k) : ℝ≥0∞) *
                  ∑ i : Fin p, ∑ j' : Fin p,
                    (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q =
                C₂ * ((Fintype.card (Fin k) : ℝ≥0∞) *
                  ∑ i : Fin p, ∑ j' : Fin p,
                    (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q) := by ring
            rw [hL_eq, hR_eq]
            exact mul_le_mul_of_nonneg_left hsum_ij bot_le
      _ = (N_card : ℝ≥0∞) * (Fintype.card (Fin k) : ℝ≥0∞) * C₁ +
            C₂ * (Fintype.card (Fin k) : ℝ≥0∞) * (N_card : ℝ≥0∞) *
              ∑ i : Fin p, ∑ j' : Fin p,
                (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q := by
          rw [sum_const, nsmul_eq_mul, card_univ, mul_add]
          dsimp [N_card]; ring
  have hY0_sm : StronglyMeasurable (B.reprodY lam A []) :=
    (B.stronglyMeasurable_reprodY_nodeSigma lam A []).mono (B.nodeSigma_le [])
  have hhs_sm : ∀ v : List ℕ, StronglyMeasurable (fun ω ↦ (hsNorm (B.reprodY lam A v ω)) ^ q) :=
    fun v ↦
      (Continuous.rpow_const continuous_hsNorm (fun _ ↦ Or.inr hq_pos.le)).comp_stronglyMeasurable
        ((B.stronglyMeasurable_reprodY_nodeSigma lam A v).mono (B.nodeSigma_le v))
  have hlint_lt : ∫⁻ ω, ‖(hsNorm (B.reprodY lam A [] ω)) ^ q‖ₑ ∂P < ⊤ := by
    have heq_enorm : (fun ω ↦ ‖(hsNorm (B.reprodY lam A [] ω)) ^ q‖ₑ) =
        fun ω ↦ ‖hsNorm (B.reprodY lam A [] ω)‖ₑ ^ q := by
      ext ω
      rw [← ofReal_norm, ← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg (hsNorm_nonneg _) q),
        Real.norm_of_nonneg (hsNorm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (hsNorm_nonneg _) hq_pos.le]
    rw [heq_enorm]
    refine (lintegral_mono hhs_rpow_le).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC2_top.ne
        (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _))]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.natCast_ne_top _).lt_top (ENNReal.natCast_ne_top _).lt_top) hC1_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC2_top
        (ENNReal.natCast_ne_top _).lt_top) (ENNReal.natCast_ne_top _).lt_top) ?_⟩
    have hm_w : ∀ i j' : Fin p, Measurable (fun ω ↦
        (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q) := fun i j' ↦ by
      have heq_w : (fun ω ↦ (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q) = fun ω ↦
          (∑' c : ℕ, if B.birthDelay [] i c ω < ⊤ ∧ B.childType [] i c ω = j'
            then ENNReal.ofReal ((1 + (B.birthDelay [] i c ω).toReal ^ (k - 1)) *
              Real.exp (-lam.re * (B.birthDelay [] i c ω).toReal)) else 0) ^ q := by
        ext ω
        rw [offspringWeightedENNReal_def]
        have hrestr : (B.offspringPointProcess [] i j' ω).restrict (Set.Ici (0 : ℝ)) =
            B.offspringPointProcess [] i j' ω := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          simp only [ae_iff, Set.mem_Ici, not_le]
          exact B.offspringPointProcess_Iio_zero [] i j' ω
        rw [hrestr, offspringPointProcess_def, lintegral_sum_measure]
        congr 1
        refine tsum_congr fun c ↦ ?_
        by_cases hc : B.birthDelay [] i c ω < ⊤ ∧ B.childType [] i c ω = j'
        · have hmem : c ∈ {c' : ℕ | B.birthDelay [] i c' ω < ⊤ ∧
              B.childType [] i c' ω = j'} := hc
          rw [Set.indicator_of_mem hmem, lintegral_dirac' _ (by fun_prop)]
          simp [hc]
        · have hnot : c ∉ {c' : ℕ | B.birthDelay [] i c' ω < ⊤ ∧
              B.childType [] i c' ω = j'} := hc
          rw [Set.indicator_of_notMem hnot, lintegral_zero_measure]
          simp [hc]
      rw [heq_w]
      have hterm_m : ∀ c : ℕ, Measurable (fun ω ↦
          ENNReal.ofReal ((1 + (B.birthDelay [] i c ω).toReal ^ (k - 1)) *
            Real.exp (-lam.re * (B.birthDelay [] i c ω).toReal))) := fun c ↦
        ENNReal.measurable_ofReal.comp
          ((measurable_const.add ((ENNReal.measurable_toReal.comp
              (B.measurable_birthDelay [] i c)).pow_const (k - 1))).mul
            (Real.measurable_exp.comp
              (measurable_const.mul (ENNReal.measurable_toReal.comp
                (B.measurable_birthDelay [] i c)))))
      refine (Measurable.tsum fun c ↦
        Measurable.ite ?_ (hterm_m c) measurable_const).pow_const q
      exact ((B.measurable_birthDelay [] i c) measurableSet_Iio).inter
        ((B.measurable_childType [] i c) (measurableSet_singleton j'))
    have hsum_fin : ∫⁻ ω, (∑ i : Fin p, ∑ j' : Fin p,
        (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q) ∂P =
        ∑ i : Fin p, ∑ j' : Fin p,
          ∫⁻ ω, (B.offspringWeightedENNReal k lam.re [] i j' ω) ^ q ∂P := by
      rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum univ fun j' _ ↦ hm_w i j']
      exact sum_congr rfl fun i _ ↦ lintegral_finsetSum _ fun j' _ ↦ hm_w i j'
    rw [hsum_fin]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun j' _ ↦ hmom i j'
  have hint_0 : Integrable (fun ω ↦ (hsNorm (B.reprodY lam A [] ω)) ^ q) P :=
    ⟨(hhs_sm []).aestronglyMeasurable, hlint_lt⟩
  have hid := (B.identDistrib_reprodY hLaw lam A u).comp
    (Continuous.rpow_const continuous_hsNorm (fun _ ↦ Or.inr hq_pos.le)).measurable
  have hint_u : Integrable (fun ω ↦ (hsNorm (B.reprodY lam A u ω)) ^ q) P :=
    hid.integrable_iff.mpr hint_0
  have hint_norm_u : Integrable (fun ω ↦ ‖B.reprodY lam A u ω‖ ^ q) P := by
    have hu_sm : StronglyMeasurable (B.reprodY lam A u) :=
      (B.stronglyMeasurable_reprodY_nodeSigma lam A u).mono (B.nodeSigma_le u)
    have hnorm_sm : StronglyMeasurable (fun ω ↦ ‖B.reprodY lam A u ω‖ ^ q) :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable hu_sm
    refine hint_u.mono' hnorm_sm.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact Real.rpow_le_rpow (norm_nonneg _) (l2_opNorm_le_hsNorm _) hq_pos.le
  have hmemLp_u : MemLp (B.reprodY lam A u) (ENNReal.ofReal q) P := by
    have hu_sm : StronglyMeasurable (B.reprodY lam A u) :=
      (B.stronglyMeasurable_reprodY_nodeSigma lam A u).mono (B.nodeSigma_le u)
    rw [← integrable_norm_rpow_iff hu_sm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top]
    simpa [ENNReal.toReal_ofReal hq_pos.le] using hint_norm_u
  exact ⟨hint_0, hint_u, hint_norm_u, hmemLp_u, hid.integral_eq⟩

/-- **Pointwise exponential-decay bound on node innovation terms** (Section 4, Proof of Theorem 2.3,
lines 1077–1081): for every $k \in \mathbb{N}$, $\lambda \in \mathbb{C}$, $q > 0$, and
$\delta > 0$, there exists $C_\delta > 0$ such that for every node $u \in \mathcal{I}$,
$\omega \in \Omega$, and coordinate $(r, j) \in \mathrm{Fin}\;k \times \mathrm{Fin}\;p$,
$\|((\exp(\lambda, -S(u)) \otimes \mathsf{e}_{\tau(u)}) Y_u(\lambda))_{r, j}\|^q \le
C_\delta e^{-q (\mathrm{Re}(\lambda) - \delta) S(u)} \|Y_u(\lambda)\|_\mathsf{HS}^q$. -/
theorem exists_nodeTerm_rpow_le (k : ℕ) (lam : ℂ) {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    ∃ C > 0, ∀ (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
      (u : List ℕ) (ω : Ω) (r : Fin k) (j : Fin p),
      ‖(kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
          B.reprodY lam A u ω) r j‖ ^ q ≤
        C * Real.exp (-q * (lam.re - δ) * (B.birthTime u ω).toReal) *
          (hsNorm (B.reprodY lam A u ω)) ^ q := by
  obtain ⟨C, hC_pos, hC⟩ := exists_hsNorm_expMatrix_neg_rpow_le k lam hq hδ
  refine ⟨C, hC_pos, fun A u ω r j ↦ ?_⟩
  have h1 := norm_kroneckerRow_mul_apply_rpow_le
    (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω)
    (B.reprodY lam A u ω) r j hq.le
  have h2 := hC (B.birthTime u ω).toReal ENNReal.toReal_nonneg
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (hsNorm_nonneg _) q))

/-- When $q > 0$ and $\alpha / q < \theta$, there exists $\delta > 0$ such that
$\alpha < q (\theta - \delta)$ (Section 4, Proof of Theorem 2.3, lines 1086–1088). -/
theorem exists_delta_gt_malthusian_of_div_lt {α q θ : ℝ} (hq : 0 < q) (hα : α / q < θ) :
    ∃ δ > 0, α < q * (θ - δ) := by
  have hqθ : α < θ * q := (div_lt_iff₀ hq).mp hα
  refine ⟨(θ - α / q) / 2, by linarith, ?_⟩
  have hcalc : q * (θ - (θ - α / q) / 2) = (θ * q + α) / 2 := by
    field_simp [hq.ne']
    ring
  rw [hcalc]
  linarith

/-- **Perron–Frobenius Neumann series summability above the Malthusian parameter**
(Section 4, Proof of Theorem 2.3, lines 1086–1092): under Standing Assumption **(A2)**
(`B.IsMalthusianParameter P α`), for every $\vartheta > \alpha$ and $i, l \in [p]$, the matrix power
series $\sum_{n=0}^\infty ((\mathcal{L}\boldsymbol{\mu}(\vartheta))^n)_{i, l}$ is summable and all
partial sums $\sum_{n=0}^{N-1} ((\mathcal{L}\boldsymbol{\mu}(\vartheta))^n)_{i, l}$ are uniformly
bounded by $\sum_{n=0}^\infty ((\mathcal{L}\boldsymbol{\mu}(\vartheta))^n)_{i, l}$. -/
theorem summable_pow_laplaceRealMatrix_of_gt_malthusian {P : Measure Ω} {α ϑ : ℝ}
    (hA2 : B.IsMalthusianParameter P α) (hϑ : α < ϑ) (i l : Fin p) :
    Summable (fun n : ℕ ↦ ((B.laplaceRealMatrix P ϑ) ^ n) i l) ∧
      ∀ N : ℕ, ∑ n ∈ range N, ((B.laplaceRealMatrix P ϑ) ^ n) i l ≤
        ∑' n : ℕ, ((B.laplaceRealMatrix P ϑ) ^ n) i l := by
  let M := B.laplaceRealMatrix P ϑ
  have hM_nn : ∀ a b : Fin p, 0 ≤ M a b := B.laplaceRealMatrix_nonneg P ϑ
  have hpow_nn : ∀ n : ℕ, ∀ a b : Fin p, 0 ≤ (M ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> positivity
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun m _ ↦ mul_nonneg (ih a m) (hM_nn m b)
  have hrho : M.perronRoot < 1 :=
    ((B.isMalthusianParameter_def P α).mp hA2).2.2.2 ϑ hϑ
  obtain ⟨C, _, r, ⟨hr_pos, hr_lt⟩, hC_bound⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hrho
  have hsum : Summable (fun n : ℕ ↦ (M ^ n) i l) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left C)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hC_bound n i l)
  refine ⟨hsum, fun N ↦ hsum.sum_le_tsum (range N) (fun n _ ↦ hpow_nn n i l)⟩

/-- **Existence of a positive entry at the Malthusian parameter** (Subsection 2.2, lines 510–511):
since $\mathcal{L}\boldsymbol{\mu}(\alpha)$ has dominant eigenvalue $\rho = 1$, it cannot be the
zero matrix, so there exists a pair $(i, j) \in [p]^2$ with $\mathcal{L}\mu^{i, j}(\alpha) > 0$. -/
theorem exists_pos_laplaceRealMatrix_of_malthusian [NeZero p] {P : Measure Ω} {α : ℝ}
    (hα : B.IsMalthusianParameter P α) :
    ∃ i j : Fin p, 0 < B.laplaceRealMatrix P α i j := by
  by_contra hnot
  push Not at hnot
  have hzero : B.laplaceRealMatrix P α = 0 := by
    ext i j
    exact le_antisymm (hnot i j) (B.laplaceRealMatrix_nonneg P α i j)
  have hperron := ((B.isMalthusianParameter_def P α).mp hα).2.2.1
  rw [hzero] at hperron
  have hlt : ((0 : Matrix (Fin p) (Fin p) ℝ).perronRoot) ^ 1 < (1 : ℝ) / 2 := by
    refine Matrix.perronRoot_lt_of_pow_rowSum_lt (A := (0 : Matrix (Fin p) (Fin p) ℝ))
      (fun _ _ ↦ le_rfl) Nat.one_pos (M := (1 : ℝ) / 2) ?_
    intro i
    simp
  rw [pow_one] at hlt
  linarith

/-- **Strict supercriticality comparison
$\mathcal{L}\mu^{i, j}(0) > \mathcal{L}\mu^{i, j}(\alpha)$**
(Subsection 2.2, lines 508–513): whenever $\alpha > 0$ and $\mu^{i, j}((0, \infty)) > 0$ with
$0 \in \mathcal{D}(\mathcal{L}\boldsymbol{\mu})$,
$\mathcal{L}\mu^{i, j}(\alpha) < \mathcal{L}\mu^{i, j}(0)$. -/
theorem exists_strict_supercritical_entry {P : Measure Ω} {α : ℝ}
    (hα_pos : 0 < α) (h0_dom : (0 : ℂ) ∈ B.laplaceDomain P)
    {i j : Fin p} (hpos : 0 < B.intensityMeasure P i j (Set.Ioi (0 : ℝ))) :
    B.laplaceRealMatrix P α i j < B.laplaceRealMatrix P 0 i j := by
  let μ := B.intensityMeasure P i j
  have hfin0 : B.laplaceIntensityENNReal P i j 0 < ⊤ :=
    (B.mem_laplaceDomain_iff.mp h0_dom) i j
  have hfinα : B.laplaceIntensityENNReal P i j α < ⊤ :=
    (B.laplaceIntensityENNReal_antitone P i j hα_pos.le).trans_lt hfin0
  rw [laplaceRealMatrix_apply, laplaceRealMatrix_apply]
  refine (ENNReal.toReal_lt_toReal hfinα.ne hfin0.ne).mpr ?_
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ici ((1 : ℝ) / ((n : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_Ioi, mem_iUnion, Set.mem_Ici]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      have hpos_div : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
  have hex : ∃ n : ℕ, 0 < μ (Set.Ici ((1 : ℝ) / ((n : ℝ) + 1))) := by
    by_contra hall
    push Not at hall
    have h0 : μ (Set.Ioi (0 : ℝ)) = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)
    exact hpos.ne' h0
  rcases hex with ⟨n, hn_pos⟩
  let δ : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let S : Set ℝ := Set.Ici δ
  have hS_sub : S ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.mpr hδ_pos.le
  have hS_fin : μ S < ⊤ := by
    have hle : μ S ≤ B.laplaceIntensityENNReal P i j 0 := by
      rw [laplaceIntensityENNReal_def]
      calc
        μ S = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂μ := by simp
        _ ≤ ∫⁻ _ in Set.Ici (0 : ℝ), (1 : ℝ≥0∞) ∂μ := lintegral_mono_set hS_sub
        _ = ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-0 * x)) ∂μ := by simp
    exact hle.trans_lt hfin0
  have hlt_S : ∫⁻ x in S, ENNReal.ofReal (Real.exp (-α * x)) ∂μ <
      ∫⁻ x in S, ENNReal.ofReal (Real.exp (-0 * x)) ∂μ := by
    have hle_exp : ∫⁻ x in S, ENNReal.ofReal (Real.exp (-α * x)) ∂μ ≤
        ENNReal.ofReal (Real.exp (-α * δ)) * μ S := by
      calc
        ∫⁻ x in S, ENNReal.ofReal (Real.exp (-α * x)) ∂μ
          ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.exp (-α * δ)) ∂μ := by
            refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_
            have hxδ : δ ≤ x := Set.mem_Ici.mp hx
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
        _ = ENNReal.ofReal (Real.exp (-α * δ)) * μ S := by simp
    have h1_S : ∫⁻ x in S, ENNReal.ofReal (Real.exp (-0 * x)) ∂μ = 1 * μ S := by simp
    rw [h1_S]
    refine hle_exp.trans_lt ?_
    rw [mul_comm, mul_comm 1]
    refine ENNReal.mul_lt_mul_right hn_pos.ne' hS_fin.ne ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hsplit (θ : ℝ) :
      B.laplaceIntensityENNReal P i j θ =
        (∫⁻ x in S, ENNReal.ofReal (Real.exp (-θ * x)) ∂μ) +
        (∫⁻ x in Set.Ici (0 : ℝ) \ S, ENNReal.ofReal (Real.exp (-θ * x)) ∂μ) := by
    rw [laplaceIntensityENNReal_def,
      ← lintegral_union (measurableSet_Ici.diff measurableSet_Ici) disjoint_sdiff_self_right,
      union_sdiff_cancel hS_sub]
  have hle_compl :
      ∫⁻ x in Set.Ici (0 : ℝ) \ S, ENNReal.ofReal (Real.exp (-α * x)) ∂μ ≤
      ∫⁻ x in Set.Ici (0 : ℝ) \ S, ENNReal.ofReal (Real.exp (-0 * x)) ∂μ := by
    refine setLIntegral_mono' (measurableSet_Ici.diff measurableSet_Ici) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx.1
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hcompl_fin :
      ∫⁻ x in Set.Ici (0 : ℝ) \ S, ENNReal.ofReal (Real.exp (-α * x)) ∂μ ≠ ⊤ := by
    have hle : ∫⁻ x in Set.Ici (0 : ℝ) \ S, ENNReal.ofReal (Real.exp (-α * x)) ∂μ ≤
        B.laplaceIntensityENNReal P i j α := by
      rw [hsplit α]; exact le_add_self
    exact (hle.trans_lt hfinα).ne
  rw [hsplit α, hsplit 0]
  exact ((ENNReal.add_lt_add_iff_right hcompl_fin).mpr hlt_S).trans_le
    (add_le_add_right hle_compl _)

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887
