module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11105.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Section 4: Optimal Quantization for an Infinite Discrete Distribution

This module formalizes Section 4 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:502–576`) of Shivam
Dubey, Mrinal Kanti Roychowdhury, and
Saurabh Verma, *"Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
function system"* (`arXiv:2503.11105v2`):

* **Infinite discrete distribution $\nu$** (lines 503–514): Support points
  $a_j = \frac{2}{5} + \frac{1}{5} \frac{2^{j-1} - 1}{2^{j-1}} = \frac{3}{5} - \frac{2}{5} 2^{-j}$
  for $j \ge 1$ (`discreteSupportPt`), support set $C = \{a_j : j \ge 1\} \subseteq [2/5, 3/5]$
  (`discreteSupportSet`), probability mass weights $2^{-j}$, Borel probability measure $\nu$
  (`discreteDistMeasure`), tail sets $A_k = \{a_j : j \ge k\}$ (`discreteTailSet`), and conditional
  expectations $b_k = E(X : X \in A_k) = \frac{3}{5} - \frac{4}{15} 2^{-k}$ (`discreteTailMean`).
* **Lemma 4.1 (`\label{lemma001}`, lines 515–523) and Note 4.2 (lines 525–527)**:
  $E(\nu) = \frac{7}{15}$, $V(\nu) = \frac{8}{1575}$, $\{7/15\}$ is an optimal set of 1-mean for
  $\nu$ of order $2$, and $V_{1,2}(\nu) = \frac{8}{1575}$.
* **Proposition 4.3 (`\label{prop1000}`, lines 529–533)**: Complete 4-part Voronoi characterization
  of optimal $n$-means of order $2$ on any finite-dimensional real inner product space:
  (i) $\mathrm{card}(\alpha) = n$ and $\mu(M(a \mid \alpha)) > 0$,
  (ii) $\mu(\partial M(a \mid \alpha)) = 0$,
  (iii) $a = E(X \mid X \in M(a \mid \alpha))$, and
  (iv) $\{M(a \mid \alpha) : a \in \alpha\}$ forms a $\mu$-almost sure Voronoi partition.
* **Lemma 4.4 (`\label{lemma0002}`, lines 534–543)**: $\{2/5, 8/15\}$ is an optimal set of 2-means
  for $\nu$ of order $2$ and $V_{2,2}(\nu) = \frac{1}{1575}$.
* **Proposition 4.5 (`\label{prop0003}`, lines 546–564)**: For all $n \ge 2$ (and $n \ge 1$),
  $\alpha_n = \{a_1, \dots, a_{n-1}, b_n\}$ (`discreteOptimalSet`) is an optimal set of $n$-means
  for $\nu$ of order $2$ and $V_{n,2}(\nu) = \frac{2^{6-3n}}{1575}$.
* **Theorem 4.6 (`\label{theo2}`, lines 570–576)**: The quantization dimension $D_2(\nu)$ exists
  and equals $0$ (`HasQuantizationDim discreteDistMeasure 2 0`), while the positive-dimension
  condition required for the quantization coefficient fails at $D_2(\nu) = 0$.
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics

/-! ### 1. Support Points, Infinite Discrete Probability Measure, and Tail Conditional Means -/

/-- Support point $a_j := \frac{2}{5} + \frac{1}{5} \frac{2^{j-1} - 1}{2^{j-1}}$ for $j \ge 1$
(Section 4, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:504`). -/
noncomputable def discreteSupportPt (j : ℕ) : ℝ :=
  2 / 5 + (1 / 5 : ℝ) * (((2 : ℝ) ^ (j - 1) - 1) / (2 : ℝ) ^ (j - 1))

theorem discreteSupportPt_def (j : ℕ) :
    discreteSupportPt j =
      2 / 5 + (1 / 5 : ℝ) * (((2 : ℝ) ^ (j - 1) - 1) / (2 : ℝ) ^ (j - 1)) := by rfl

theorem discreteSupportPt_succ (j : ℕ) :
    discreteSupportPt (j + 1) = 3 / 5 - (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ j := by
  have h2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hinv : 1 / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by rw [one_div_pow]
  unfold discreteSupportPt
  simp only [add_tsub_cancel_right]
  rw [sub_div, div_self h2, hinv]
  ring

theorem discreteSupportPt_eq {j : ℕ} (hj : 1 ≤ j) :
    discreteSupportPt j = 3 / 5 - (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [discreteSupportPt_succ, pow_succ]
  ring

@[simp] theorem discreteSupportPt_one : discreteSupportPt 1 = 2 / 5 := by
  rw [discreteSupportPt_eq le_rfl]; norm_num

@[simp] theorem discreteSupportPt_two : discreteSupportPt 2 = 1 / 2 := by
  rw [discreteSupportPt_eq (by omega)]; norm_num

@[simp] theorem discreteSupportPt_three : discreteSupportPt 3 = 11 / 20 := by
  rw [discreteSupportPt_eq (by omega)]; norm_num

@[simp] theorem discreteSupportPt_four : discreteSupportPt 4 = 23 / 40 := by
  rw [discreteSupportPt_eq (by omega)]; norm_num

theorem two_fifths_le_discreteSupportPt (j : ℕ) : 2 / 5 ≤ discreteSupportPt j := by
  unfold discreteSupportPt
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (j - 1) - 1) / (2 : ℝ) ^ (j - 1) :=
    div_nonneg (sub_nonneg.mpr h1) (by positivity)
  linarith

theorem discreteSupportPt_lt_three_fifths (j : ℕ) : discreteSupportPt j < 3 / 5 := by
  rcases j with _ | k
  · unfold discreteSupportPt; norm_num
  · rw [discreteSupportPt_succ]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith

theorem discreteSupportPt_le_three_fifths (j : ℕ) : discreteSupportPt j ≤ 3 / 5 :=
  (discreteSupportPt_lt_three_fifths j).le

theorem discreteSupportPt_mem_Icc (j : ℕ) :
    discreteSupportPt j ∈ Set.Icc (2 / 5) (3 / 5) :=
  ⟨two_fifths_le_discreteSupportPt j, discreteSupportPt_le_three_fifths j⟩

theorem discreteSupportPt_strictMono_succ :
    StrictMono (fun j : ℕ ↦ discreteSupportPt (j + 1)) := by
  intro i j hij
  dsimp only
  rw [discreteSupportPt_succ, discreteSupportPt_succ]
  have hpow : (1 / 2 : ℝ) ^ j < (1 / 2 : ℝ) ^ i :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij
  linarith

theorem discreteSupportPt_strictMonoOn :
    StrictMonoOn discreteSupportPt (Set.Ici 1) := by
  intro i hi j hj hij
  rw [discreteSupportPt_eq hi, discreteSupportPt_eq hj]
  have hpow : (1 / 2 : ℝ) ^ j < (1 / 2 : ℝ) ^ i :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij
  linarith

/-- Support set $C := \{a_j : j \ge 1\} \subseteq [2/5, 3/5]$ of the discrete distribution $\nu$
(Section 4, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:504`). -/
def discreteSupportSet : Set ℝ :=
  {x : ℝ | ∃ j ≥ 1, x = discreteSupportPt j}

theorem discreteSupportSet_def :
    discreteSupportSet = {x : ℝ | ∃ j ≥ 1, x = discreteSupportPt j} := by rfl

theorem discreteSupportSet_subset_Icc :
    discreteSupportSet ⊆ Set.Icc (2 / 5) (3 / 5) := by
  rintro _ ⟨j, -, rfl⟩; exact discreteSupportPt_mem_Icc j

/-- The infinite discrete probability distribution $\nu = \sum_{j=1}^\infty 2^{-j} \delta_{a_j}$
on $\mathbb{R}$ (Section 4, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:504–508`). -/
noncomputable def discreteDistMeasure : Measure ℝ :=
  Measure.sum (fun j : ℕ ↦
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) • Measure.dirac (discreteSupportPt (j + 1)))

theorem discreteDistMeasure_def :
    discreteDistMeasure =
      Measure.sum (fun j : ℕ ↦
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) • Measure.dirac (discreteSupportPt (j + 1))) := by
  rfl

private theorem half_pow_sq (k : ℕ) :
    ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
  calc
    ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := sq _
    _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ k := (mul_pow _ _ _).symm
    _ = (1 / 4 : ℝ) ^ k := by norm_num

private theorem half_pow_sq_mul_half_pow (k : ℕ) :
    ((1 / 2 : ℝ) ^ k) ^ 2 * (1 / 2 : ℝ) ^ k = (1 / 8 : ℝ) ^ k := by
  rw [half_pow_sq, ← mul_pow]; norm_num

private theorem hasSum_geometric_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    HasSum (fun j : ℕ ↦ r ^ (k + j)) (r ^ k * (1 - r)⁻¹) := by
  simpa only [pow_add] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ k)

private theorem hasSum_half_pow_shift (k : ℕ) :
    HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (k + j)) (2 * (1 / 2 : ℝ) ^ k) := by
  convert hasSum_geometric_shift (r := 1 / 2) (by norm_num) (by norm_num) k using 1; ring

private theorem hasSum_quarter_pow_shift (k : ℕ) :
    HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (k + j)) ((4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2) := by
  convert hasSum_geometric_shift (r := 1 / 4) (by norm_num) (by norm_num) k using 1
  rw [← half_pow_sq]; ring

private theorem hasSum_eighth_pow_shift (k : ℕ) :
    HasSum (fun j : ℕ ↦ (1 / 8 : ℝ) ^ (k + j)) ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ k) := by
  convert hasSum_geometric_shift (r := 1 / 8) (by norm_num) (by norm_num) k using 1; ring

private theorem hasSum_half_pow_succ :
    HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 := by
  have hfun : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) = (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (1 + j)) := by
    ext j; rw [Nat.add_comm]
  rw [hfun]
  convert hasSum_half_pow_shift 1 using 1; norm_num

/-- The infinite discrete distribution `discreteDistMeasure` is a probability measure on
$\mathbb{R}$. -/
instance isProbabilityMeasure_discreteDistMeasure :
    IsProbabilityMeasure discreteDistMeasure where
  measure_univ := by
    unfold discreteDistMeasure
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hasSum_half_pow_succ.summable,
      hasSum_half_pow_succ.tsum_eq, ENNReal.ofReal_one]

/-- Integral formula for the discrete distribution $\nu$ (Section 4,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:514`): $\int g \, d\nu = \sum_{j=1}^\infty g(a_j)
2^{-j}$. -/
theorem integral_discreteDistMeasure (g : ℝ → ℝ) :
    ∫ x, g x ∂discreteDistMeasure =
      ∑' j : ℕ, g (discreteSupportPt (j + 1)) * (1 / 2 : ℝ) ^ (j + 1) := by
  unfold discreteDistMeasure
  rw [MeasureTheory.integral_sum_dirac (fun j ↦ ENNReal.ofReal_ne_top)]
  refine tsum_congr fun j ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

theorem quantizationDistortion_discreteDistMeasure_two (A : Set ℝ) :
    quantizationDistortion discreteDistMeasure 2 A =
      ∑' j : ℕ,
        (Metric.infDist (discreteSupportPt (j + 1)) A) ^ (2 : ℕ) * (1 / 2 : ℝ) ^ (j + 1) := by
  rw [quantizationDistortion_def, integral_discreteDistMeasure]
  exact tsum_congr fun j ↦ by rw [Real.rpow_two]

/-- Tail set $A_k := \{a_k, a_{k+1}, a_{k+2}, \dots\}$ (Section 4,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:511`). -/
def discreteTailSet (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ j ≥ k, x = discreteSupportPt j}

theorem discreteTailSet_def (k : ℕ) :
    discreteTailSet k = {x : ℝ | ∃ j ≥ k, x = discreteSupportPt j} := by rfl

@[simp] theorem discreteTailSet_one : discreteTailSet 1 = discreteSupportSet := by rfl

/-- Conditional expectation $b_k := E(X : X \in A_k) =
\frac{\sum_{j=k}^\infty a_j 2^{-j}}{\sum_{j=k}^\infty 2^{-j}}$ on the tail set $A_k$
(Section 4, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:511–512`). -/
noncomputable def discreteTailMean (k : ℕ) : ℝ :=
  (∑' j : ℕ, discreteSupportPt (k + j) * (1 / 2 : ℝ) ^ (k + j)) /
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (k + j))

theorem discreteTailMean_def (k : ℕ) :
    discreteTailMean k =
      (∑' j : ℕ, discreteSupportPt (k + j) * (1 / 2 : ℝ) ^ (k + j)) /
        (∑' j : ℕ, (1 / 2 : ℝ) ^ (k + j)) := by rfl

private theorem hasSum_discreteSupportPt_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun j : ℕ ↦ discreteSupportPt (k + j) * (1 / 2 : ℝ) ^ (k + j))
      ((6 / 5 : ℝ) * (1 / 2 : ℝ) ^ k - (8 / 15 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2) := by
  have hsub := ((hasSum_half_pow_shift k).mul_left (3 / 5 : ℝ)).sub
    ((hasSum_quarter_pow_shift k).mul_left (2 / 5 : ℝ))
  have hfun :
      (fun j : ℕ ↦ discreteSupportPt (k + j) * (1 / 2 : ℝ) ^ (k + j)) =
        fun j : ℕ ↦
          (3 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + j) - (2 / 5 : ℝ) * (1 / 4 : ℝ) ^ (k + j) := by
    ext j
    rw [discreteSupportPt_eq (by omega : 1 ≤ k + j), ← half_pow_sq (k + j)]
    ring
  rw [hfun]
  convert hsub using 1; ring

theorem discreteTailMean_eq {k : ℕ} (hk : 1 ≤ k) :
    discreteTailMean k = 3 / 5 - (4 / 15 : ℝ) * (1 / 2 : ℝ) ^ k := by
  unfold discreteTailMean
  rw [(hasSum_discreteSupportPt_mul_pow hk).tsum_eq, (hasSum_half_pow_shift k).tsum_eq]
  have hne : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hne]; ring

@[simp] theorem discreteTailMean_one : discreteTailMean 1 = 7 / 15 := by
  rw [discreteTailMean_eq le_rfl]; norm_num

@[simp] theorem discreteTailMean_two : discreteTailMean 2 = 8 / 15 := by
  rw [discreteTailMean_eq (by omega)]; norm_num

/-- Master tail quadratic identity: for any $k \ge 1$ and $c \in \mathbb{R}$,
$\sum_{j=0}^\infty (a_{k+j} - c)^2 2^{-(k+j)} =
2 \cdot 2^{-k} (c - b_k)^2 + \frac{64}{1575} 8^{-k}$. -/
theorem hasSum_sq_sub_discreteSupportPt {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    HasSum (fun j : ℕ ↦ (discreteSupportPt (k + j) - c) ^ 2 * (1 / 2 : ℝ) ^ (k + j))
      (2 * (1 / 2 : ℝ) ^ k * (c - discreteTailMean k) ^ 2 +
        (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ k) := by
  have h1 := (hasSum_half_pow_shift k).mul_left ((3 / 5 - c) ^ 2)
  have h2 := (hasSum_quarter_pow_shift k).mul_left ((4 / 5 : ℝ) * (3 / 5 - c))
  have h3 := (hasSum_eighth_pow_shift k).mul_left (4 / 25 : ℝ)
  have hcomb := (h1.sub h2).add h3
  have hfun :
      (fun j : ℕ ↦ (discreteSupportPt (k + j) - c) ^ 2 * (1 / 2 : ℝ) ^ (k + j)) =
        fun j : ℕ ↦
          (3 / 5 - c) ^ 2 * (1 / 2 : ℝ) ^ (k + j) -
            (4 / 5 : ℝ) * (3 / 5 - c) * (1 / 4 : ℝ) ^ (k + j) +
            (4 / 25 : ℝ) * (1 / 8 : ℝ) ^ (k + j) := by
    ext j
    rw [discreteSupportPt_eq (by omega : 1 ≤ k + j), ← half_pow_sq (k + j),
      ← half_pow_sq_mul_half_pow (k + j)]
    ring
  rw [hfun]
  convert hcomb using 1
  rw [discreteTailMean_eq hk, ← half_pow_sq_mul_half_pow k]; ring

theorem tsum_sq_sub_discreteTailMean {k : ℕ} (hk : 1 ≤ k) :
    (∑' j : ℕ,
      (discreteSupportPt (k + j) - discreteTailMean k) ^ 2 * (1 / 2 : ℝ) ^ (k + j)) =
      (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ k := by
  simpa using (hasSum_sq_sub_discreteSupportPt hk (discreteTailMean k)).tsum_eq

theorem tsum_sq_sub_discreteSupportPt_ge {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ k ≤
      ∑' j : ℕ, (discreteSupportPt (k + j) - c) ^ 2 * (1 / 2 : ℝ) ^ (k + j) := by
  rw [(hasSum_sq_sub_discreteSupportPt hk c).tsum_eq]
  have hnonneg : 0 ≤ 2 * (1 / 2 : ℝ) ^ k * (c - discreteTailMean k) ^ 2 := by positivity
  linarith

private theorem sixty_four_mul_eighth_pow_eq_zpow (n : ℕ) :
    (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ n = (2 : ℝ) ^ (6 - (3 * n : ℤ)) / 1575 := by
  rw [zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num]
  have hpow : (2 : ℝ) ^ (3 * n : ℤ) = (8 : ℝ) ^ n := by
    rw [zpow_mul, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num, zpow_natCast]
  rw [hpow, one_div, inv_pow]; ring

/-! ### 2. Lemma 4.1 and Note 4.2 -/

/-- Lemma 4.1 (`\label{lemma001}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:515–523`): The
expected value of $\nu$ is $E(\nu) = \frac{7}{15}$. -/
theorem lemma001_expectedValue :
    ∫ x, x ∂discreteDistMeasure = 7 / 15 := by
  rw [integral_discreteDistMeasure]
  have h := (hasSum_discreteSupportPt_mul_pow (k := 1) le_rfl).tsum_eq
  have h1 :
      (∑' j : ℕ, discreteSupportPt (j + 1) * (1 / 2 : ℝ) ^ (j + 1)) =
        ∑' j : ℕ, discreteSupportPt (1 + j) * (1 / 2 : ℝ) ^ (1 + j) :=
    tsum_congr fun j ↦ by rw [Nat.add_comm]
  rw [h1, h]; norm_num

/-- Lemma 4.1 (`\label{lemma001}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:515–523`): The
variance of $\nu$ is $V(\nu) = \frac{8}{1575}$. -/
theorem lemma001_variance :
    ∫ x, (x - 7 / 15) ^ 2 ∂discreteDistMeasure = 8 / 1575 := by
  rw [integral_discreteDistMeasure]
  have h := tsum_sq_sub_discreteTailMean (k := 1) le_rfl
  rw [discreteTailMean_one] at h
  have h1 :
      (∑' j : ℕ, (discreteSupportPt (j + 1) - 7 / 15) ^ 2 * (1 / 2 : ℝ) ^ (j + 1)) =
        ∑' j : ℕ, (discreteSupportPt (1 + j) - 7 / 15) ^ 2 * (1 / 2 : ℝ) ^ (1 + j) :=
    tsum_congr fun j ↦ by rw [Nat.add_comm]
  rw [h1, h]; norm_num

/-- Note 4.2 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:525–527`): The 1-st quantization error of
$\nu$ of order $2$ is $V_{1,2}(\nu) = V(\nu) = \frac{8}{1575}$. -/
theorem note_quantizationError_one :
    quantizationError discreteDistMeasure 2 1 = 8 / 1575 := by
  refine le_antisymm ?_ ?_
  · have hle := quantizationError_le_of_finset discreteDistMeasure 2 (n := 1)
      (Finset.singleton_nonempty (7 / 15 : ℝ)) (by simp)
    rw [quantizationDistortion_discreteDistMeasure_two] at hle
    have hdist :
        (∑' j : ℕ,
          (Metric.infDist (discreteSupportPt (j + 1))
            (({(7 / 15 : ℝ)} : Finset ℝ) : Set ℝ)) ^ 2 *
            (1 / 2 : ℝ) ^ (j + 1)) = 8 / 1575 := by
      have h := lemma001_variance
      rw [integral_discreteDistMeasure] at h
      rw [← h]
      refine tsum_congr fun j ↦ ?_
      simp [Metric.infDist_singleton, Real.dist_eq, sq_abs]
    linarith
  · rw [le_quantizationError_iff le_rfl]
    intro A hA hcard
    have hcard1 : A.card = 1 := le_antisymm hcard (Finset.Nonempty.card_pos hA)
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [quantizationDistortion_discreteDistMeasure_two]
    have h := tsum_sq_sub_discreteSupportPt_ge (k := 1) le_rfl c
    have heq :
        (∑' j : ℕ, (discreteSupportPt (1 + j) - c) ^ 2 * (1 / 2 : ℝ) ^ (1 + j)) =
          ∑' j : ℕ,
            (Metric.infDist (discreteSupportPt (j + 1)) (({c} : Finset ℝ) : Set ℝ)) ^ 2 *
              (1 / 2 : ℝ) ^ (j + 1) := by
      refine tsum_congr fun j ↦ ?_
      simp [Nat.add_comm 1, Metric.infDist_singleton, Real.dist_eq, sq_abs]
    linarith

/-- Note 4.2 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:525–527`): The singleton $\{7 / 15\}$ is
an optimal set of 1-mean for $\nu$ of order $2$. -/
theorem note_oneMean_optimal :
    IsOptimalNMeans discreteDistMeasure 2 1 {(7 / 15 : ℝ)} := by
  rw [isOptimalNMeans_iff]
  refine ⟨Finset.singleton_nonempty _, by simp, ?_⟩
  rw [note_quantizationError_one, quantizationDistortion_discreteDistMeasure_two]
  have h := lemma001_variance
  rw [integral_discreteDistMeasure] at h
  rw [← h]
  refine tsum_congr fun j ↦ ?_
  simp [Metric.infDist_singleton, Real.dist_eq, sq_abs]

/-! ### 3. Proposition 4.3: Voronoi Properties of Optimal $n$-Means -/

/-- Proposition 4.3(iv) (`\label{prop1000}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:529–533`):
For any nonempty finite set $\alpha$, the Voronoi cells `Metric.voronoiCell (α : Set X) a` ($a \in
\alpha$) cover the space. -/
theorem prop1000_voronoi_cover {X : Type*} [PseudoMetricSpace X] {α : Finset X}
    (hα : α.Nonempty) :
    (⋃ a ∈ (α : Set X), Metric.voronoiCell (α : Set X) a) = Set.univ :=
  Metric.iUnion_voronoiCell_of_finite α.finite_toSet (by simpa using hα)

private theorem integrable_id_of_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    Integrable (fun x : E ↦ x) μ := by
  have h1 : Integrable (fun x : E ↦ (1 : ℝ) + ‖x‖ ^ 2) μ :=
    (integrable_const (1 : ℝ)).add hInt
  refine h1.mono' continuous_id.aestronglyMeasurable ?_
  filter_upwards with x
  nlinarith [sq_nonneg (‖x‖ - 1)]

private theorem integrable_infDist_rpow_two {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {A : Finset E} (hA : A.Nonempty) :
    Integrable (fun x : E ↦ (Metric.infDist x (A : Set E)) ^ (2 : ℝ)) μ := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hdom : Integrable (fun x : E ↦ 2 * ‖x‖ ^ 2 + 2 * ‖a₀‖ ^ 2) μ :=
    (hInt.const_mul 2).add (integrable_const _)
  have hmeas :
      AEStronglyMeasurable (fun x : E ↦ (Metric.infDist x (A : Set E)) ^ (2 : ℝ)) μ :=
    ((continuous_infDist_pt (s := (A : Set E))).rpow_const
      (fun _ ↦ Or.inr zero_le_two)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg 2), Real.rpow_two]
  have h1 : Metric.infDist x (A : Set E) ≤ dist x a₀ := Metric.infDist_le_dist_of_mem ha₀
  have h2 : dist x a₀ ≤ ‖x‖ + ‖a₀‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le x a₀
  have h0 : 0 ≤ Metric.infDist x (A : Set E) := Metric.infDist_nonneg
  nlinarith [sq_nonneg (‖x‖ - ‖a₀‖), h1.trans h2]

private theorem quantizationError_lt_quantizationDistortion_of_card_lt {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {β : Finset E} (hβ : β.Nonempty) (hcard : β.card < n)
    (hsupp : ∀ γ : Finset E, γ.card < n → (μ.support \ (γ : Set E)).Nonempty) :
    quantizationError μ 2 n < quantizationDistortion μ 2 (β : Set E) := by
  classical
  obtain ⟨x₀, hx₀_supp, hx₀_not⟩ := hsupp β hcard
  set γ : Finset E := insert x₀ β
  have hγ_ne : γ.Nonempty := Finset.insert_nonempty x₀ β
  have hγ_card : γ.card ≤ n := (Finset.card_insert_le x₀ β).trans (Nat.succ_le_of_lt hcard)
  obtain ⟨b₀, hb₀, hb₀_min⟩ := Finset.exists_min_image β (fun b ↦ dist x₀ b) hβ
  have hd_pos : 0 < Metric.infDist x₀ (β : Set E) := by
    have hne : x₀ ≠ b₀ := by rintro rfl; exact hx₀_not hb₀
    exact (dist_pos.mpr hne).trans_le
      ((Metric.le_infDist (Finset.coe_nonempty.mpr hβ)).mpr fun b hb ↦ hb₀_min b hb)
  set d : ℝ := Metric.infDist x₀ (β : Set E)
  set U : Set E := Metric.ball x₀ (d / 3)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hx₀_U : x₀ ∈ U := Metric.mem_ball_self (by positivity)
  have hU_pos : 0 < μ U := by
    rw [Measure.support_eq_forall_isOpen] at hx₀_supp
    exact hx₀_supp U hx₀_U hU_open
  have hU_real_pos : 0 < μ.real U :=
    ENNReal.toReal_pos hU_pos.ne' (measure_lt_top μ U).ne
  have hint_β := integrable_infDist_rpow_two hInt hβ
  have hint_γ := integrable_infDist_rpow_two hInt hγ_ne
  let f : E → ℝ := fun x ↦
    (Metric.infDist x (β : Set E)) ^ (2 : ℝ) - (Metric.infDist x (γ : Set E)) ^ (2 : ℝ)
  have hf_int : Integrable f μ := hint_β.sub hint_γ
  have hf_nonneg : ∀ x : E, 0 ≤ f x := by
    intro x
    dsimp only [f]
    rw [Real.rpow_two, Real.rpow_two]
    have hle : Metric.infDist x (γ : Set E) ≤ Metric.infDist x (β : Set E) :=
      Metric.infDist_le_infDist_of_subset (Finset.coe_subset.mpr (Finset.subset_insert x₀ β))
        (Finset.coe_nonempty.mpr hβ)
    nlinarith [Metric.infDist_nonneg (x := x) (s := (γ : Set E))]
  have hf_on_U : ∀ x ∈ U, d ^ 2 / 3 ≤ f x := by
    intro x hx
    dsimp only [f]
    rw [Real.rpow_two, Real.rpow_two]
    have hlt : dist x x₀ < d / 3 := Metric.mem_ball.mp hx
    have hγ_le : Metric.infDist x (γ : Set E) ≤ dist x x₀ :=
      Metric.infDist_le_dist_of_mem (by simp [γ])
    have hβ_ge : 2 * d / 3 ≤ Metric.infDist x (β : Set E) := by
      refine (Metric.le_infDist (Finset.coe_nonempty.mpr hβ)).mpr fun b hb ↦ ?_
      have hd_le : d ≤ dist x₀ b := Metric.infDist_le_dist_of_mem hb
      have htri : dist x₀ b ≤ dist x₀ x + dist x b := dist_triangle x₀ x b
      rw [dist_comm x₀ x] at htri
      linarith
    have h0 : 0 ≤ Metric.infDist x (γ : Set E) := Metric.infDist_nonneg
    nlinarith
  have hdiff_pos : 0 < ∫ x, f x ∂μ := by
    have hconst_pos : 0 < ∫ _ in U, (d ^ 2 / 3 : ℝ) ∂μ := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      positivity
    have hle1 : ∫ _ in U, (d ^ 2 / 3 : ℝ) ∂μ ≤ ∫ x in U, f x ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_lt_top μ U).ne)
        hf_int.integrableOn hU_open.measurableSet hf_on_U
    have hle2 : ∫ x in U, f x ∂μ ≤ ∫ x, f x ∂μ :=
      setIntegral_le_integral hf_int (ae_of_all μ hf_nonneg)
    linarith
  have hstrict :
      quantizationDistortion μ 2 (γ : Set E) < quantizationDistortion μ 2 (β : Set E) := by
    rw [quantizationDistortion_def, quantizationDistortion_def]
    have hsub := integral_sub hint_β hint_γ
    dsimp only [f] at hdiff_pos
    linarith
  exact (quantizationError_le_of_finset μ 2 hγ_ne hγ_card).trans_lt hstrict

private theorem prop1000_partitionCell_measure_pos {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans μ 2 n α)
    (hsupp : ∀ β : Finset E, β.card < n → (μ.support \ (β : Set E)).Nonempty)
    {a : E} (ha : a ∈ α) {W : Set E}
    (hW_compl : ∀ x ∉ W, ∃ b ∈ α, b ≠ a ∧ dist x b = Metric.infDist x (α : Set E)) :
    0 < μ W := by
  classical
  obtain ⟨hα_ne, hα_card, hα_eq⟩ := isOptimalNMeans_iff.mp hopt
  rw [pos_iff_ne_zero]
  intro hzero
  have hae_not : ∀ᵐ x ∂μ, x ∉ W := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hzero
  by_cases hcard1 : α.card = 1
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hac : a = c := Finset.mem_singleton.mp ha
    subst hac
    have huniv : W = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      obtain ⟨b, hb, hba, -⟩ := hW_compl x hx
      exact hba (Finset.mem_singleton.mp hb)
    rw [huniv, measure_univ] at hzero
    exact one_ne_zero hzero
  · have h_er_ne : (α.erase a).Nonempty := by
      rw [← Finset.card_pos]
      have hpos : 0 < α.card := Finset.card_pos.mpr hα_ne
      have hcard_er := Finset.card_erase_add_one ha
      omega
    have h_er_card : (α.erase a).card < n := by
      have hcard_er := Finset.card_erase_add_one ha
      omega
    have hae :
        (fun x : E ↦ (Metric.infDist x (α : Set E)) ^ (2 : ℝ)) =ᵐ[μ]
          (fun x : E ↦ (Metric.infDist x ((α.erase a : Finset E) : Set E)) ^ (2 : ℝ)) := by
      filter_upwards [hae_not] with x hx
      obtain ⟨b, hbα, hba, hbdist⟩ := hW_compl x hx
      have hb_er : b ∈ ((α.erase a : Finset E) : Set E) := by simp [hbα, hba]
      have hle1 :
          Metric.infDist x ((α.erase a : Finset E) : Set E) ≤ Metric.infDist x (α : Set E) := by
        rw [← hbdist]
        exact Metric.infDist_le_dist_of_mem hb_er
      have hle2 :
          Metric.infDist x (α : Set E) ≤ Metric.infDist x ((α.erase a : Finset E) : Set E) :=
        Metric.infDist_le_infDist_of_subset (Finset.coe_subset.mpr (Finset.erase_subset a α))
          (Finset.coe_nonempty.mpr h_er_ne)
      rw [le_antisymm hle2 hle1]
    have heq :
        quantizationDistortion μ 2 (α : Set E) =
          quantizationDistortion μ 2 ((α.erase a : Finset E) : Set E) := by
      rw [quantizationDistortion_def, quantizationDistortion_def]
      exact integral_congr_ae hae
    have hlt := quantizationError_lt_quantizationDistortion_of_card_lt hInt h_er_ne h_er_card hsupp
    rw [← heq, hα_eq] at hlt
    exact lt_irrefl _ hlt

private theorem prop1000_centroid_of_partition_cell {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans μ 2 n α)
    {a : E} (ha : a ∈ α) {W : Set E} (hW_meas : MeasurableSet W)
    (hW_pos : 0 < μ W) (hW_sub : W ⊆ Metric.voronoiCell (α : Set E) a)
    (hW_compl : ∀ x ∉ W, ∃ b ∈ α, b ≠ a ∧ dist x b = Metric.infDist x (α : Set E)) :
    a = (μ.real W)⁻¹ • ∫ x in W, x ∂μ := by
  classical
  obtain ⟨hα_ne, hα_card, hα_eq⟩ := isOptimalNMeans_iff.mp hopt
  have hW_real_pos : 0 < μ.real W :=
    ENNReal.toReal_pos hW_pos.ne' (measure_lt_top μ W).ne
  set c : E := (μ.real W)⁻¹ • ∫ x in W, x ∂μ
  set α' : Finset E := insert c (α.erase a)
  have hα'_ne : α'.Nonempty := Finset.insert_nonempty c (α.erase a)
  have hα'_card : α'.card ≤ n := by
    calc
      α'.card ≤ (α.erase a).card + 1 := Finset.card_insert_le c (α.erase a)
      _ = α.card := Finset.card_erase_add_one ha
      _ ≤ n := hα_card
  have hint_id : IntegrableOn (fun x : E ↦ x) W μ :=
    (integrable_id_of_norm_sq hInt).integrableOn
  have hint_sub : IntegrableOn (fun x : E ↦ x - c) W μ :=
    hint_id.sub (integrableOn_const (measure_lt_top μ W).ne)
  have hL_int : IntegrableOn (fun x : E ↦ inner ℝ (c - a) (x - c)) W μ :=
    (innerSL ℝ (c - a)).integrable_comp hint_sub
  let g : E → ℝ := fun x ↦ -2 * inner ℝ (c - a) (x - c) - ‖c - a‖ ^ 2
  have hg_int : IntegrableOn g W μ :=
    (hL_int.const_mul (-2)).sub (integrableOn_const (measure_lt_top μ W).ne)
  have hg_ind : Integrable (W.indicator g) μ := (integrable_indicator_iff hW_meas).mpr hg_int
  have hpt : ∀ x : E,
      (Metric.infDist x (α' : Set E)) ^ (2 : ℝ) ≤
        (Metric.infDist x (α : Set E)) ^ (2 : ℝ) + W.indicator g x := by
    intro x
    rw [Real.rpow_two, Real.rpow_two]
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx]
      have hxa : Metric.infDist x (α : Set E) = ‖x - a‖ := by
        rw [← Metric.dist_eq_infDist_of_mem_voronoiCell ha (hW_sub hx), dist_eq_norm]
      have hxc : Metric.infDist x (α' : Set E) ≤ ‖x - c‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (by simp [α'])
      have hxc_sq : (Metric.infDist x (α' : Set E)) ^ 2 ≤ ‖x - c‖ ^ 2 := by
        nlinarith [Metric.infDist_nonneg (x := x) (s := (α' : Set E))]
      have hid : ‖x - a‖ ^ 2 = ‖x - c‖ ^ 2 + 2 * inner ℝ (c - a) (x - c) + ‖c - a‖ ^ 2 := by
        have hdecomp : x - a = (x - c) + (c - a) := by abel
        rw [hdecomp, norm_add_sq_real, real_inner_comm (x - c) (c - a)]
      dsimp only [g]
      rw [hxa]
      linarith
    · rw [Set.indicator_of_notMem hx, add_zero]
      obtain ⟨b, hbα, hba, hbdist⟩ := hW_compl x hx
      have hle : Metric.infDist x (α' : Set E) ≤ Metric.infDist x (α : Set E) := by
        rw [← hbdist]
        exact Metric.infDist_le_dist_of_mem (by simp [α', hbα, hba])
      nlinarith [Metric.infDist_nonneg (x := x) (s := (α' : Set E))]
  have hint_α := integrable_infDist_rpow_two hInt hα_ne
  have hint_α' := integrable_infDist_rpow_two hInt hα'_ne
  have hint_le :
      ∫ x, (Metric.infDist x (α' : Set E)) ^ (2 : ℝ) ∂μ ≤
        ∫ x, ((Metric.infDist x (α : Set E)) ^ (2 : ℝ) + W.indicator g x) ∂μ :=
    integral_mono hint_α' (hint_α.add hg_ind) hpt
  rw [integral_add hint_α hg_ind, integral_indicator hW_meas] at hint_le
  have hsub_zero : ∫ x in W, (x - c) ∂μ = 0 := by
    rw [integral_sub hint_id (integrableOn_const (measure_lt_top μ W).ne),
      MeasureTheory.setIntegral_const]
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ hW_real_pos.ne', one_smul, sub_self]
  have hinner_zero : ∫ x in W, inner ℝ (c - a) (x - c) ∂μ = 0 := by
    have hcomm := (innerSL ℝ (c - a)).integral_comp_comm hint_sub
    simpa only [innerSL_apply_apply, hsub_zero, inner_zero_right] using hcomm
  have hg_eval : ∫ x in W, g x ∂μ = -(μ.real W * ‖c - a‖ ^ 2) := by
    dsimp only [g]
    rw [integral_sub (hL_int.const_mul (-2)) (integrableOn_const (measure_lt_top μ W).ne),
      integral_const_mul, hinner_zero, mul_zero, zero_sub,
      MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [hg_eval] at hint_le
  have hopt_le :
      quantizationDistortion μ 2 (α : Set E) ≤ quantizationDistortion μ 2 (α' : Set E) := by
    rw [hα_eq]
    exact quantizationError_le_of_finset μ 2 hα'_ne hα'_card
  rw [quantizationDistortion_def, quantizationDistortion_def] at hopt_le
  have hsq_nonpos : μ.real W * ‖c - a‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero : ‖c - a‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hW_real_pos) (sq_nonneg _)
  have hnorm_zero : ‖c - a‖ = 0 := sq_eq_zero_iff.mp hsq_zero
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- Proposition 4.3(i) (`\label{prop1000}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:529–533`):
For any probability measure $\mu$ on a normed space with finite second moment and
$|\mathrm{supp}(\mu)| \ge n$, every optimal set of $n$-means $\alpha$ of order $2$ has exact
cardinality $n$, and every Voronoi region `Metric.voronoiCell (α : Set E) a` ($a \in \alpha$) has
strictly positive $\mu$-measure. -/
theorem prop1000_voronoiCell_measure_pos {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans μ 2 n α)
    (hsupp : ∀ β : Finset E, β.card < n → (μ.support \ (β : Set E)).Nonempty) :
    α.card = n ∧ ∀ a ∈ α, 0 < μ (Metric.voronoiCell (α : Set E) a) := by
  obtain ⟨hα_ne, hα_card, hα_eq⟩ := isOptimalNMeans_iff.mp hopt
  refine ⟨?_, fun a ha ↦ ?_⟩
  · refine le_antisymm hα_card ?_
    by_contra hlt
    have hstrict := quantizationError_lt_quantizationDistortion_of_card_lt hInt hα_ne
      (not_le.mp hlt) hsupp
    rw [hα_eq] at hstrict
    exact lt_irrefl _ hstrict
  · refine prop1000_partitionCell_measure_pos hInt hopt hsupp ha fun x hx ↦ ?_
    have hcov := prop1000_voronoi_cover (α := α) hα_ne
    have hx_mem : x ∈ ⋃ b ∈ (α : Set E), Metric.voronoiCell (α : Set E) b := by
      rw [hcov]; trivial
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx_mem
    obtain ⟨b, hbα, hxb⟩ := hx_mem
    have hba : b ≠ a := by rintro rfl; exact hx hxb
    exact ⟨b, hbα, hba, Metric.dist_eq_infDist_of_mem_voronoiCell hbα hxb⟩

/-- Proposition 4.3(iv) (`\label{prop1000}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:529–533`):
For any optimal set of $n$-means $\alpha$ of order $2$ on a finite-dimensional real inner product
space (with finite second moment and $|\mathrm{supp}(\mu)| \ge n$), the Voronoi cells cover $E$ and
are pairwise $\mu$-almost surely disjoint, so $\{M(a \mid \alpha) : a \in \alpha\}$ forms a
$\mu$-almost sure Voronoi partition of $E$. -/
theorem prop1000_voronoi_ae_partition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans μ 2 n α)
    (hsupp : ∀ β : Finset E, β.card < n → (μ.support \ (β : Set E)).Nonempty) :
    (⋃ a ∈ (α : Set E), Metric.voronoiCell (α : Set E) a) = Set.univ ∧
      ∀ a ∈ α, ∀ b ∈ α, a ≠ b →
        μ (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) = 0 := by
  have hα_ne : α.Nonempty := (isOptimalNMeans_iff.mp hopt).1
  refine ⟨prop1000_voronoi_cover hα_ne, fun a ha b hb hab ↦ ?_⟩
  have hcentroid_inter :
      ∀ u ∈ α, ∀ v ∈ α, u ≠ v →
        ∫ x in Metric.voronoiCell (α : Set E) u ∩ Metric.voronoiCell (α : Set E) v, x ∂μ =
          μ.real (Metric.voronoiCell (α : Set E) u ∩ Metric.voronoiCell (α : Set E) v) • u := by
    intro u hu v hv huv
    set Vu : Set E := Metric.voronoiCell (α : Set E) u
    set Vv : Set E := Metric.voronoiCell (α : Set E) v
    have hVu_meas : MeasurableSet Vu := (Metric.isClosed_voronoiCell _ _).measurableSet
    have hVv_meas : MeasurableSet Vv := (Metric.isClosed_voronoiCell _ _).measurableSet
    have hVu_compl : ∀ x ∉ Vu, ∃ z ∈ α, z ≠ u ∧ dist x z = Metric.infDist x (α : Set E) := by
      intro x hx
      have hx_mem : x ∈ ⋃ z ∈ (α : Set E), Metric.voronoiCell (α : Set E) z := by
        rw [prop1000_voronoi_cover hα_ne]; trivial
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx_mem
      obtain ⟨z, hzα, hxz⟩ := hx_mem
      exact ⟨z, hzα, by rintro rfl; exact hx hxz, Metric.dist_eq_infDist_of_mem_voronoiCell hzα hxz⟩
    have hdiff_compl :
        ∀ x ∉ Vu \ Vv, ∃ z ∈ α, z ≠ u ∧ dist x z = Metric.infDist x (α : Set E) := by
      intro x hx
      by_cases hxu : x ∈ Vu
      · have hxv : x ∈ Vv := by
          by_contra hnv
          exact hx ⟨hxu, hnv⟩
        exact ⟨v, hv, huv.symm, Metric.dist_eq_infDist_of_mem_voronoiCell hv hxv⟩
      · exact hVu_compl x hxu
    have hVu_pos : 0 < μ Vu := (prop1000_voronoiCell_measure_pos hInt hopt hsupp).2 u hu
    have hdiff_pos : 0 < μ (Vu \ Vv) :=
      prop1000_partitionCell_measure_pos hInt hopt hsupp hu hdiff_compl
    have hu1 := prop1000_centroid_of_partition_cell hInt hopt hu hVu_meas hVu_pos Subset.rfl
      hVu_compl
    have hu2 := prop1000_centroid_of_partition_cell hInt hopt hu (hVu_meas.diff hVv_meas) hdiff_pos
      Set.sdiff_subset hdiff_compl
    have hVu_real : μ.real Vu ≠ 0 :=
      (ENNReal.toReal_pos hVu_pos.ne' (measure_lt_top μ Vu).ne).ne'
    have hdiff_real : μ.real (Vu \ Vv) ≠ 0 :=
      (ENNReal.toReal_pos hdiff_pos.ne' (measure_lt_top μ (Vu \ Vv)).ne).ne'
    have hI1 : ∫ x in Vu, x ∂μ = μ.real Vu • u := by
      rw [hu1, smul_smul, mul_inv_cancel₀ hVu_real, one_smul]
    have hI2 : ∫ x in Vu \ Vv, x ∂μ = μ.real (Vu \ Vv) • u := by
      rw [hu2, smul_smul, mul_inv_cancel₀ hdiff_real, one_smul]
    have hdisj : Disjoint (Vu \ Vv) (Vu ∩ Vv) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hunion : (Vu \ Vv) ∪ (Vu ∩ Vv) = Vu := Set.sdiff_union_inter Vu Vv
    have hint_id := integrable_id_of_norm_sq hInt
    have hI_add :
        ∫ x in Vu, x ∂μ = (∫ x in Vu \ Vv, x ∂μ) + ∫ x in Vu ∩ Vv, x ∂μ := by
      conv_lhs => rw [← hunion]
      rw [setIntegral_union hdisj (hVu_meas.inter hVv_meas)
        hint_id.integrableOn hint_id.integrableOn]
    have hμ_add : μ.real Vu = μ.real (Vu \ Vv) + μ.real (Vu ∩ Vv) := by
      conv_lhs => rw [← hunion]
      rw [measureReal_union hdisj (hVu_meas.inter hVv_meas)]
    rw [hI1, hI2, hμ_add, add_smul] at hI_add
    exact (add_left_cancel hI_add).symm
  by_contra hne
  have hB_pos : 0 < μ (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) :=
    pos_iff_ne_zero.mpr hne
  have hB_real :
      μ.real (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) ≠ 0 :=
    (ENNReal.toReal_pos hB_pos.ne' (measure_lt_top μ _).ne).ne'
  have h1 := hcentroid_inter a ha b hb hab
  have h2 := hcentroid_inter b hb a ha hab.symm
  rw [Set.inter_comm] at h2
  have hsmul :
      μ.real (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) • a =
        μ.real (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) • b :=
    h1.symm.trans h2
  exact hab (smul_right_injective E hB_real hsmul)

/-- Proposition 4.3(ii) (`\label{prop1000}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:529–533`):
For any optimal set of $n$-means $\alpha$ of order $2$ on a finite-dimensional real inner product
space (with finite second moment and $|\mathrm{supp}(\mu)| \ge n$), the topological boundary
$\partial M(a \mid \alpha)$ of every Voronoi cell has $\mu$-measure zero. -/
theorem prop1000_voronoiCell_frontier_measure_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans μ 2 n α)
    (hsupp : ∀ β : Finset E, β.card < n → (μ.support \ (β : Set E)).Nonempty) :
    ∀ a ∈ α, μ (frontier (Metric.voronoiCell (α : Set E) a)) = 0 := by
  classical
  intro a ha
  have hsub :
      frontier (Metric.voronoiCell (α : Set E) a) ⊆
        ⋃ b ∈ ((α.erase a : Finset E) : Set E),
          (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) := by
    intro x hx
    rw [(Metric.isClosed_voronoiCell (α : Set E) a).frontier_eq] at hx
    have hopen_sub :
        Metric.openVoronoiCell (α : Set E) a ⊆ interior (Metric.voronoiCell (α : Set E) a) :=
      interior_maximal (Metric.openVoronoiCell_subset_voronoiCell (α : Set E) a)
        (Metric.isOpen_openVoronoiCell_of_finite α.finite_toSet a)
    have hnot_open : x ∉ Metric.openVoronoiCell (α : Set E) a := fun h ↦ hx.2 (hopen_sub h)
    rw [Metric.mem_openVoronoiCell_iff] at hnot_open
    push Not at hnot_open
    obtain ⟨b, hbα, hba, hble⟩ := hnot_open
    have hxb : x ∈ Metric.voronoiCell (α : Set E) b := by
      rw [Metric.mem_voronoiCell_iff]
      intro z hz
      exact hble.trans (Metric.mem_voronoiCell_iff.mp hx.1 z hz)
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase]
    exact ⟨b, ⟨hba, hbα⟩, hx.1, hxb⟩
  have hnull :
      μ (⋃ b ∈ ((α.erase a : Finset E) : Set E),
          (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b)) = 0 := by
    rw [measure_biUnion_null_iff (α.erase a).countable_toSet]
    intro b hb
    simp only [Finset.mem_coe, Finset.mem_erase] at hb
    exact (prop1000_voronoi_ae_partition hInt hopt hsupp).2 a ha b hb.2 hb.1.symm
  exact measure_mono_null hsub hnull

/-- Proposition 4.3(iii) (`\label{prop1000}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:529–533`): For any optimal set of $n$-means $\alpha$ of
order $2$ on a finite-dimensional real inner product space (with finite second moment and
$|\mathrm{supp}(\mu)| \ge n$), every $a \in \alpha$ equals the conditional expectation $a =
(\mu.\mathrm{real}(M(a \mid \alpha)))^{-1} \int_{M(a \mid \alpha)} x \, d\mu(x)$ on its Voronoi cell
`Metric.voronoiCell (α : Set E) a`. -/
theorem prop1000_centroid_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans μ 2 n α)
    (hsupp : ∀ β : Finset E, β.card < n → (μ.support \ (β : Set E)).Nonempty) :
    ∀ a ∈ α,
      a = (μ.real (Metric.voronoiCell (α : Set E) a))⁻¹ •
        ∫ x in Metric.voronoiCell (α : Set E) a, x ∂μ := by
  intro a ha
  refine prop1000_centroid_of_partition_cell hInt hopt ha
    (Metric.isClosed_voronoiCell _ _).measurableSet
    ((prop1000_voronoiCell_measure_pos hInt hopt hsupp).2 a ha) Subset.rfl fun x hx ↦ ?_
  have hx_mem : x ∈ ⋃ b ∈ (α : Set E), Metric.voronoiCell (α : Set E) b := by
    rw [prop1000_voronoi_cover (isOptimalNMeans_iff.mp hopt).1]; trivial
  simp only [Set.mem_iUnion, Finset.mem_coe] at hx_mem
  obtain ⟨b, hbα, hxb⟩ := hx_mem
  exact ⟨b, hbα, by rintro rfl; exact hx hxb, Metric.dist_eq_infDist_of_mem_voronoiCell hbα hxb⟩

/-- Complete Proposition 4.3 (`\label{prop1000}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:529–533`): For any probability measure $\mu$ on a
finite-dimensional real inner product space $E$ with finite second moment and $|\mathrm{supp}(\mu)|
\ge n$, every optimal set of $n$-means $\alpha$ of order $2$ satisfies $\mathrm{card}(\alpha) = n$
together with parts (i)–(iv): (i) $\mu(M(a \mid \alpha)) > 0$, (ii) $\mu(\partial M(a \mid \alpha))
= 0$, (iii) $a = E(X \mid X \in M(a \mid \alpha))$, and (iv) $\{M(a \mid \alpha) : a \in \alpha\}$
forms a $\mu$-almost sure Voronoi partition of $E$. -/
theorem prop1000_optimalNMeans_voronoi_properties {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans μ 2 n α)
    (hsupp : ∀ β : Finset E, β.card < n → (μ.support \ (β : Set E)).Nonempty) :
    α.card = n ∧
      (∀ a ∈ α, 0 < μ (Metric.voronoiCell (α : Set E) a)) ∧
      (∀ a ∈ α, μ (frontier (Metric.voronoiCell (α : Set E) a)) = 0) ∧
      (∀ a ∈ α, a = (μ.real (Metric.voronoiCell (α : Set E) a))⁻¹ •
        ∫ x in Metric.voronoiCell (α : Set E) a, x ∂μ) ∧
      ((⋃ a ∈ (α : Set E), Metric.voronoiCell (α : Set E) a) = Set.univ ∧
        ∀ a ∈ α, ∀ b ∈ α, a ≠ b →
          μ (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) = 0) :=
  let h1 := prop1000_voronoiCell_measure_pos hInt hopt hsupp
  ⟨h1.1, h1.2, prop1000_voronoiCell_frontier_measure_zero hInt hopt hsupp,
    prop1000_centroid_eq hInt hopt hsupp, prop1000_voronoi_ae_partition hInt hopt hsupp⟩

/-! ### 4. Proposition 4.5 and Lemma 4.4 -/

/-- The two-point quadratic minimum identity from the proof of Proposition 4.5 (Section 4,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:558`): for all $\ell \ge 1$ and $c \in \mathbb{R}$,
$(a_\ell - c)^2 2^{-\ell} + (a_{\ell+1} - c)^2 2^{-(\ell+1)} \ge \frac{8^{-\ell}}{75}$. -/
theorem two_point_distortion_ge {l : ℕ} (hl : 1 ≤ l) (c : ℝ) :
    (1 / 75 : ℝ) * (1 / 8 : ℝ) ^ l ≤
      (discreteSupportPt l - c) ^ 2 * (1 / 2 : ℝ) ^ l +
        (discreteSupportPt (l + 1) - c) ^ 2 * (1 / 2 : ℝ) ^ (l + 1) := by
  rw [discreteSupportPt_eq hl, discreteSupportPt_eq (by omega), ← half_pow_sq_mul_half_pow l]
  simp only [pow_succ]
  have hid :
      (3 / 5 - 2 / 5 * (1 / 2 : ℝ) ^ l - c) ^ 2 * (1 / 2 : ℝ) ^ l +
        (3 / 5 - 2 / 5 * ((1 / 2 : ℝ) ^ l * (1 / 2)) - c) ^ 2 *
          ((1 / 2 : ℝ) ^ l * (1 / 2)) =
      (1 / 75 : ℝ) * (((1 / 2 : ℝ) ^ l) ^ 2 * (1 / 2 : ℝ) ^ l) +
        (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ l *
          (c - (3 / 5 - (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ l)) ^ 2 := by ring
  have hsq :
      0 ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ l *
        (c - (3 / 5 - (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ l)) ^ 2 := by positivity
  linarith

/-- The optimal set of $n$-means $\alpha_n := \{a_1, a_2, \dots, a_{n-1}, b_n\}$ for $\nu$
(Proposition 4.5 `\label{prop0003}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:547`). -/
noncomputable def discreteOptimalSet (n : ℕ) : Finset ℝ :=
  (Finset.Ico 1 n).image discreteSupportPt ∪ {discreteTailMean n}

theorem discreteOptimalSet_def (n : ℕ) :
    discreteOptimalSet n =
      (Finset.Ico 1 n).image discreteSupportPt ∪ {discreteTailMean n} := by rfl

theorem discreteOptimalSet_nonempty (n : ℕ) :
    (discreteOptimalSet n).Nonempty :=
  ⟨discreteTailMean n, by simp [discreteOptimalSet]⟩

theorem discreteOptimalSet_card_le {n : ℕ} (hn : 1 ≤ n) :
    (discreteOptimalSet n).card ≤ n := by
  unfold discreteOptimalSet
  calc
    ((Finset.Ico 1 n).image discreteSupportPt ∪ {discreteTailMean n}).card ≤
        ((Finset.Ico 1 n).image discreteSupportPt).card +
          ({discreteTailMean n} : Finset ℝ).card := Finset.card_union_le _ _
    _ ≤ (Finset.Ico 1 n).card + 1 := add_le_add Finset.card_image_le (by simp)
    _ = n := by rw [Nat.card_Ico]; omega

@[simp] theorem discreteOptimalSet_one :
    discreteOptimalSet 1 = {(7 / 15 : ℝ)} := by simp [discreteOptimalSet]

@[simp] theorem discreteOptimalSet_two :
    discreteOptimalSet 2 = {(2 / 5 : ℝ), 8 / 15} := by
  unfold discreteOptimalSet
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco]; simp

private theorem infDist_discreteOptimalSet_eq_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    Metric.infDist (discreteSupportPt j) (discreteOptimalSet n : Set ℝ) = 0 := by
  refine Metric.infDist_zero_of_mem ?_
  simp only [discreteOptimalSet, Finset.coe_union, Finset.coe_image, Finset.coe_Ico,
    Finset.coe_singleton, Set.mem_union, Set.mem_image, Set.mem_Ico, Set.mem_singleton_iff]
  exact Or.inl ⟨j, ⟨hj1, hjn⟩, rfl⟩

private theorem infDist_discreteOptimalSet_tail {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Metric.infDist (discreteSupportPt (n + m)) (discreteOptimalSet n : Set ℝ) =
      |discreteSupportPt (n + m) - discreteTailMean n| := by
  have hmem : discreteTailMean n ∈ (discreteOptimalSet n : Set ℝ) := by
    simp [discreteOptimalSet]
  have hvor :
      discreteSupportPt (n + m) ∈
        Metric.voronoiCell (discreteOptimalSet n : Set ℝ) (discreteTailMean n) := by
    rw [Metric.mem_voronoiCell_iff]
    intro z hz
    simp only [discreteOptimalSet, Finset.coe_union, Finset.coe_image, Finset.coe_Ico,
      Finset.coe_singleton, Set.mem_union, Set.mem_image, Set.mem_Ico,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨i, ⟨hi1, hin⟩, rfl⟩ | rfl
    · rw [Real.dist_eq, Real.dist_eq, discreteSupportPt_eq (by omega : 1 ≤ n + m),
        discreteTailMean_eq hn, discreteSupportPt_eq hi1]
      have hpow_m : (1 / 2 : ℝ) ^ (n + m) ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n m)
      have hpow_i : (2 : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ i := by
        have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (i + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hin
        rw [pow_succ] at h1; linarith
      have hpos_m : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + m) := by positivity
      have hpos_n : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      rw [abs_of_nonneg (by linarith :
        0 ≤ 3 / 5 - 2 / 5 * (1 / 2 : ℝ) ^ (n + m) - (3 / 5 - 2 / 5 * (1 / 2 : ℝ) ^ i)), abs_le]
      constructor <;> linarith
    · exact le_rfl
  rw [← Metric.dist_eq_infDist_of_mem_voronoiCell hmem hvor, Real.dist_eq]

/-- Distortion of the candidate set $\alpha_n = \{a_1, \dots, a_{n-1}, b_n\}$
(Proposition 4.5 `\label{prop0003}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:552–553`). -/
theorem quantizationDistortion_discreteOptimalSet {n : ℕ} (hn : 1 ≤ n) :
    quantizationDistortion discreteDistMeasure 2 (discreteOptimalSet n : Set ℝ) =
      (2 : ℝ) ^ (6 - (3 * n : ℤ)) / 1575 := by
  rw [quantizationDistortion_discreteDistMeasure_two, ← sixty_four_mul_eighth_pow_eq_zpow]
  let g : ℕ → ℝ := fun j ↦
    (Metric.infDist (discreteSupportPt (j + 1)) (discreteOptimalSet n : Set ℝ)) ^ 2 *
      (1 / 2 : ℝ) ^ (j + 1)
  have htail := hasSum_sq_sub_discreteSupportPt hn (discreteTailMean n)
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at htail
  have hshift : HasSum (fun m : ℕ ↦ g (m + (n - 1))) ((64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ n) := by
    have hfun :
        (fun m : ℕ ↦ (discreteSupportPt (n + m) - discreteTailMean n) ^ 2 *
          (1 / 2 : ℝ) ^ (n + m)) = (fun m : ℕ ↦ g (m + (n - 1))) := by
      ext m; dsimp only [g]
      have hidx : m + (n - 1) + 1 = n + m := by omega
      rw [hidx, infDist_discreteOptimalSet_tail hn m, sq_abs]
    rwa [← hfun]
  have hfull := (hasSum_nat_add_iff (n - 1)).mp hshift
  have hinit : (∑ i ∈ Finset.range (n - 1), g i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp only [g]
    rw [infDist_discreteOptimalSet_eq_zero (by omega) (by omega)]; ring
  rw [hinit, add_zero] at hfull
  exact hfull.tsum_eq

private noncomputable def sepPt (l : ℕ) : ℝ :=
  3 / 5 - (11 / 35 : ℝ) * (1 / 2 : ℝ) ^ l

private noncomputable def sepCell (l : ℕ) : Set ℝ :=
  if l = 1 then Set.Iic (sepPt 1) else Set.Ioc (sepPt (l - 1)) (sepPt l)

private theorem sepPt_strictMono : StrictMono sepPt := by
  intro i j hij; unfold sepPt
  have hpow : (1 / 2 : ℝ) ^ j < (1 / 2 : ℝ) ^ i :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij
  linarith

private theorem dist_ge_of_notMem_sepCell {l : ℕ} (hl : 1 ≤ l) {a : ℝ}
    (ha : a ∉ sepCell l) :
    (3 / 35 : ℝ) * (1 / 2 : ℝ) ^ l ≤ dist (discreteSupportPt l) a := by
  rw [Real.dist_eq, discreteSupportPt_eq hl]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
  unfold sepCell at ha
  by_cases hl1 : l = 1
  · subst hl1
    simp only [↓reduceIte, Set.mem_Iic, not_le, sepPt] at ha
    rw [abs_of_nonpos (by linarith)]; linarith
  · simp only [hl1, ↓reduceIte, Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    have hpred : (1 / 2 : ℝ) ^ (l - 1) = 2 * (1 / 2 : ℝ) ^ l := by
      have hl' : l = (l - 1) + 1 := by omega
      conv_rhs => rw [hl', pow_succ]
      ring
    rcases ha with ha | ha
    · unfold sepPt at ha; rw [hpred] at ha
      rw [abs_of_nonneg (by linarith)]; linarith
    · unfold sepPt at ha
      rw [abs_of_nonpos (by linarith)]; linarith

private theorem summable_infDist_sq_discreteDistMeasure (A : Set ℝ) :
    Summable (fun j : ℕ ↦
      (Metric.infDist (discreteSupportPt (j + 1)) A) ^ (2 : ℕ) * (1 / 2 : ℝ) ^ (j + 1)) := by
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hA
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      ((hasSum_half_pow_succ).summable.mul_left ((3 / 5 + |a₀|) ^ 2))
    have h1 : Metric.infDist (discreteSupportPt (j + 1)) A ≤
        dist (discreteSupportPt (j + 1)) a₀ := Metric.infDist_le_dist_of_mem ha₀
    have h2 : dist (discreteSupportPt (j + 1)) a₀ ≤ 3 / 5 + |a₀| := by
      rw [Real.dist_eq]
      have hbd := discreteSupportPt_mem_Icc (j + 1)
      have habs : |discreteSupportPt (j + 1)| ≤ 3 / 5 :=
        abs_le.mpr ⟨by linarith [hbd.1], hbd.2⟩
      exact (abs_sub _ _).trans (add_le_add habs le_rfl)
    have h3 : (Metric.infDist (discreteSupportPt (j + 1)) A) ^ 2 ≤ (3 / 5 + |a₀|) ^ 2 := by
      nlinarith [Metric.infDist_nonneg (x := discreteSupportPt (j + 1)) (s := A), h1.trans h2]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  · simp [Set.not_nonempty_iff_eq_empty.mp hA]

private theorem card_filter_gt_sepPt_le_one {n : ℕ} {A : Finset ℝ}
    (hcard : A.card ≤ n) (hmiss : ∀ l ∈ Finset.Ico 1 n, ∃ a ∈ A, a ∈ sepCell l) :
    (A.filter (fun a ↦ ¬ (a ≤ sepPt (n - 1)))).card ≤ 1 := by
  classical
  have hmiss' : ∀ l : ℕ, ∃ a : ℝ, l ∈ Finset.Ico 1 n → a ∈ A ∧ a ∈ sepCell l := by
    intro l
    by_cases hl : l ∈ Finset.Ico 1 n
    · obtain ⟨a, haA, ham⟩ := hmiss l hl
      exact ⟨a, fun _ ↦ ⟨haA, ham⟩⟩
    · exact ⟨0, fun h ↦ (hl h).elim⟩
  choose f hf using hmiss'
  have hfA : ∀ l ∈ Finset.Ico 1 n, f l ∈ A := fun l hl ↦ (hf l hl).1
  have hfmem : ∀ l ∈ Finset.Ico 1 n, f l ∈ sepCell l := fun l hl ↦ (hf l hl).2
  have hf_le : ∀ l ∈ Finset.Ico 1 n, f l ≤ sepPt (n - 1) := by
    intro l hl
    have hmem := hfmem l hl
    rw [Finset.mem_Ico] at hl
    have hmono : sepPt l ≤ sepPt (n - 1) := sepPt_strictMono.monotone (by omega)
    unfold sepCell at hmem
    by_cases hl1 : l = 1
    · subst hl1; simp only [↓reduceIte, Set.mem_Iic] at hmem; exact hmem.trans hmono
    · simp only [hl1, ↓reduceIte, Set.mem_Ioc] at hmem; exact hmem.2.trans hmono
  have hf_inj : Set.InjOn f (Finset.Ico 1 n : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    have hcell : ∀ u v : ℕ, u ∈ Finset.Ico 1 n → v ∈ Finset.Ico 1 n → u < v → f u < f v := by
      intro u v hu hv huv
      have hmu := hfmem u hu
      have hmv := hfmem v hv
      rw [Finset.mem_Ico] at hu hv
      have hfu : f u ≤ sepPt u := by
        unfold sepCell at hmu
        by_cases hu1 : u = 1
        · subst hu1; simpa using hmu
        · simp only [hu1, ↓reduceIte, Set.mem_Ioc] at hmu; exact hmu.2
      have hfv : sepPt (v - 1) < f v := by
        unfold sepCell at hmv
        have hv1 : v ≠ 1 := by omega
        simp only [hv1, ↓reduceIte, Set.mem_Ioc] at hmv; exact hmv.1
      have hsep : sepPt u ≤ sepPt (v - 1) := sepPt_strictMono.monotone (by omega)
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hcell i j hi hj hlt).ne hij
    · exact (hcell j i hj hi hgt).ne hij.symm
  have hsub_left :
      Finset.image f (Finset.Ico 1 n) ⊆ A.filter (fun a ↦ a ≤ sepPt (n - 1)) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨l, hl, rfl⟩ := ha
    exact Finset.mem_filter.mpr ⟨hfA l hl, hf_le l hl⟩
  have hcard_left : n - 1 ≤ (A.filter (fun a ↦ a ≤ sepPt (n - 1))).card := by
    calc
      n - 1 = (Finset.Ico 1 n).card := by rw [Nat.card_Ico]
      _ = (Finset.image f (Finset.Ico 1 n)).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (A.filter (fun a ↦ a ≤ sepPt (n - 1))).card := Finset.card_le_card hsub_left
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun a ↦ a ≤ sepPt (n - 1))
  omega

private theorem quantizationDistortion_ge_of_mid_point {n : ℕ} (hn : 1 ≤ n)
    {A : Finset ℝ} {c : ℝ} (hcA : c ∈ A) (hc_gt : sepPt (n - 1) < c)
    (hc_le : c ≤ 3 / 5 - (6 / 35 : ℝ) * (1 / 2 : ℝ) ^ n)
    (hc_uniq : ∀ a ∈ A, a ≠ c → a ≤ sepPt (n - 1)) :
    (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ n ≤
      ∑' j : ℕ,
        (Metric.infDist (discreteSupportPt (j + 1)) (A : Set ℝ)) ^ 2 * (1 / 2 : ℝ) ^ (j + 1) := by
  have hpred : (1 / 2 : ℝ) ^ (n - 1) = 2 * (1 / 2 : ℝ) ^ n := by
    have hn' : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn', pow_succ]
    ring
  have htail_dist : ∀ m : ℕ,
      Metric.infDist (discreteSupportPt (n + m)) (A : Set ℝ) =
        |discreteSupportPt (n + m) - c| := by
    intro m
    have hvor : discreteSupportPt (n + m) ∈ Metric.voronoiCell (A : Set ℝ) c := by
      rw [Metric.mem_voronoiCell_iff]
      intro a ha
      by_cases hac : a = c
      · subst hac; exact le_rfl
      · have ha_le := hc_uniq a ha hac
        have hac_lt : a < c := ha_le.trans_lt hc_gt
        unfold sepPt at ha_le
        rw [hpred] at ha_le
        rw [Real.dist_eq, Real.dist_eq, discreteSupportPt_eq (by omega : 1 ≤ n + m)]
        have hpow_m : (1 / 2 : ℝ) ^ (n + m) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n m)
        have hpos_m : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + m) := by positivity
        rw [abs_of_nonneg (by linarith :
          0 ≤ 3 / 5 - 2 / 5 * (1 / 2 : ℝ) ^ (n + m) - a), abs_le]
        constructor <;> linarith
    rw [← Metric.dist_eq_infDist_of_mem_voronoiCell hcA hvor, Real.dist_eq]
  let g : ℕ → ℝ := fun j ↦
    (Metric.infDist (discreteSupportPt (j + 1)) (A : Set ℝ)) ^ 2 * (1 / 2 : ℝ) ^ (j + 1)
  have htail_sum := hasSum_sq_sub_discreteSupportPt hn c
  have hshift_sum :
      HasSum (fun m : ℕ ↦ g (m + (n - 1)))
        (2 * (1 / 2 : ℝ) ^ n * (c - discreteTailMean n) ^ 2 +
          (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ n) := by
    have hfun :
        (fun m : ℕ ↦ (discreteSupportPt (n + m) - c) ^ 2 * (1 / 2 : ℝ) ^ (n + m)) =
          (fun m : ℕ ↦ g (m + (n - 1))) := by
      ext m; dsimp only [g]
      have hidx : m + (n - 1) + 1 = n + m := by omega
      rw [hidx, htail_dist m, sq_abs]
    rwa [← hfun]
  have hfull := (hasSum_nat_add_iff (n - 1)).mp hshift_sum
  rw [hfull.tsum_eq]
  have hinit_nonneg : 0 ≤ ∑ i ∈ Finset.range (n - 1), g i :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hsq_nonneg : 0 ≤ 2 * (1 / 2 : ℝ) ^ n * (c - discreteTailMean n) ^ 2 := by positivity
  linarith

private theorem quantizationDistortion_ge_of_no_mid_point {n : ℕ} (hn : 1 ≤ n)
    {A : Finset ℝ} (hA : A.Nonempty)
    (hmid : ∀ c ∈ A, sepPt (n - 1) < c → 3 / 5 - (6 / 35 : ℝ) * (1 / 2 : ℝ) ^ n < c) :
    (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ n ≤
      ∑' j : ℕ,
        (Metric.infDist (discreteSupportPt (j + 1)) (A : Set ℝ)) ^ 2 * (1 / 2 : ℝ) ^ (j + 1) := by
  have hsum := summable_infDist_sq_discreteDistMeasure (A : Set ℝ)
  have hpred : (1 / 2 : ℝ) ^ (n - 1) = 2 * (1 / 2 : ℝ) ^ n := by
    have hn' : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn', pow_succ]
    ring
  have hinf :
      (8 / 35 : ℝ) * (1 / 2 : ℝ) ^ n ≤ Metric.infDist (discreteSupportPt n) (A : Set ℝ) := by
    refine (Metric.le_infDist (by simpa using hA)).mpr fun a ha ↦ ?_
    rw [Real.dist_eq, discreteSupportPt_eq hn]
    have hpos_n : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    by_cases ha_le : a ≤ sepPt (n - 1)
    · unfold sepPt at ha_le; rw [hpred] at ha_le
      rw [abs_of_nonneg (by linarith)]; linarith
    · have ha_gt := hmid a ha (not_le.mp ha_le)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hterm :
      ((8 / 35 : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n ≤
        (Metric.infDist (discreteSupportPt n) (A : Set ℝ)) ^ 2 * (1 / 2 : ℝ) ^ n := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [show (0 : ℝ) ≤ (8 / 35 : ℝ) * (1 / 2 : ℝ) ^ n by positivity]
  have hle_tsum :
      (Metric.infDist (discreteSupportPt n) (A : Set ℝ)) ^ 2 * (1 / 2 : ℝ) ^ n ≤
        ∑' j : ℕ,
          (Metric.infDist (discreteSupportPt (j + 1)) (A : Set ℝ)) ^ 2 *
            (1 / 2 : ℝ) ^ (j + 1) := by
    have hidx : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hidx]
    exact hsum.le_tsum (n - 1) (fun j _ ↦ by positivity)
  have halg :
      ((8 / 35 : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n =
        (64 / 1225 : ℝ) * (1 / 8 : ℝ) ^ n := by
    rw [← half_pow_sq_mul_half_pow n]; ring
  have hpos_pow : (0 : ℝ) < (1 / 8 : ℝ) ^ n := by positivity
  linarith

private theorem quantizationDistortion_ge_of_finset {n : ℕ} (hn : 1 ≤ n)
    {A : Finset ℝ} (hA : A.Nonempty) (hcard : A.card ≤ n) :
    (64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ n ≤
      quantizationDistortion discreteDistMeasure 2 (A : Set ℝ) := by
  classical
  rw [quantizationDistortion_discreteDistMeasure_two]
  have hsum := summable_infDist_sq_discreteDistMeasure (A : Set ℝ)
  by_cases hmiss : ∃ l ∈ Finset.Ico 1 n, ∀ a ∈ A, a ∉ sepCell l
  · obtain ⟨l, hl, hno⟩ := hmiss
    rw [Finset.mem_Ico] at hl
    have hinf :
        (3 / 35 : ℝ) * (1 / 2 : ℝ) ^ l ≤ Metric.infDist (discreteSupportPt l) (A : Set ℝ) :=
      (Metric.le_infDist (by simpa using hA)).mpr fun a ha ↦
        dist_ge_of_notMem_sepCell hl.1 (hno a ha)
    have hterm :
        ((3 / 35 : ℝ) * (1 / 2 : ℝ) ^ l) ^ 2 * (1 / 2 : ℝ) ^ l ≤
          (Metric.infDist (discreteSupportPt l) (A : Set ℝ)) ^ 2 * (1 / 2 : ℝ) ^ l := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [show (0 : ℝ) ≤ (3 / 35 : ℝ) * (1 / 2 : ℝ) ^ l by positivity]
    have hle_tsum :
        (Metric.infDist (discreteSupportPt l) (A : Set ℝ)) ^ 2 * (1 / 2 : ℝ) ^ l ≤
          ∑' j : ℕ,
            (Metric.infDist (discreteSupportPt (j + 1)) (A : Set ℝ)) ^ 2 *
              (1 / 2 : ℝ) ^ (j + 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega]
      exact hsum.le_tsum (l - 1) (fun j _ ↦ by positivity)
    have hpow : (1 / 8 : ℝ) ^ (n - 1) ≤ (1 / 8 : ℝ) ^ l :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have halg :
        ((3 / 35 : ℝ) * (1 / 2 : ℝ) ^ l) ^ 2 * (1 / 2 : ℝ) ^ l =
          (9 / 1225 : ℝ) * (1 / 8 : ℝ) ^ l := by
      rw [← half_pow_sq_mul_half_pow l]; ring
    have hn_pow : (1 / 8 : ℝ) ^ n = (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    have hpos_n1 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (n - 1) := by positivity
    linarith
  · push Not at hmiss
    have hcard_right := card_filter_gt_sepPt_le_one hcard hmiss
    by_cases hmid :
        ∃ c ∈ A, sepPt (n - 1) < c ∧ c ≤ 3 / 5 - (6 / 35 : ℝ) * (1 / 2 : ℝ) ^ n
    · obtain ⟨c, hcA, hc_gt, hc_le⟩ := hmid
      refine quantizationDistortion_ge_of_mid_point hn hcA hc_gt hc_le fun a ha hne ↦ ?_
      by_contra hgt
      have ha_mem : a ∈ A.filter (fun x ↦ ¬ (x ≤ sepPt (n - 1))) :=
        Finset.mem_filter.mpr ⟨ha, hgt⟩
      have hc_mem : c ∈ A.filter (fun x ↦ ¬ (x ≤ sepPt (n - 1))) :=
        Finset.mem_filter.mpr ⟨hcA, not_le.mpr hc_gt⟩
      have h2 : 2 ≤ (A.filter (fun x ↦ ¬ (x ≤ sepPt (n - 1)))).card :=
        Finset.one_lt_card_iff.mpr ⟨a, c, ha_mem, hc_mem, hne⟩
      omega
    · push Not at hmid
      exact quantizationDistortion_ge_of_no_mid_point hn hA hmid

/-- Proposition 4.5 (`\label{prop0003}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:546–564`): For
all $n \ge 1$ (and in particular all $n \ge 2$), the $n$th quantization error of $\nu$ of order $2$
is $V_{n,2}(\nu) = \frac{2^{6-3n}}{1575}$. -/
theorem prop0003_quantizationError {n : ℕ} (hn : 1 ≤ n) :
    quantizationError discreteDistMeasure 2 n = (2 : ℝ) ^ (6 - (3 * n : ℤ)) / 1575 := by
  refine le_antisymm ?_ ?_
  · rw [← quantizationDistortion_discreteOptimalSet hn]
    exact quantizationError_le_of_finset discreteDistMeasure 2
      (discreteOptimalSet_nonempty n) (discreteOptimalSet_card_le hn)
  · rw [← sixty_four_mul_eighth_pow_eq_zpow, le_quantizationError_iff hn]
    intro A hA hcard
    exact quantizationDistortion_ge_of_finset hn hA hcard

/-- Proposition 4.5 (`\label{prop0003}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:546–564`): For
all $n \ge 1$ (and in particular all $n \ge 2$), $\alpha_n = \{a_1, \dots, a_{n-1}, b_n\}$
(`discreteOptimalSet n`) is an optimal set of $n$-means for $\nu$ of order $2$. -/
theorem prop0003_optimalNMeans {n : ℕ} (hn : 1 ≤ n) :
    IsOptimalNMeans discreteDistMeasure 2 n (discreteOptimalSet n) := by
  rw [isOptimalNMeans_iff]
  refine ⟨discreteOptimalSet_nonempty n, discreteOptimalSet_card_le hn, ?_⟩
  rw [quantizationDistortion_discreteOptimalSet hn, prop0003_quantizationError hn]

/-- Lemma 4.4 (`\label{lemma0002}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:534–543`): The set
$\{2/5, 8/15\}$ forms an optimal set of two means for $\nu$ of order $2$. -/
theorem lemma0002_twoMeans_optimal :
    IsOptimalNMeans discreteDistMeasure 2 2 {(2 / 5 : ℝ), 8 / 15} := by
  simpa using prop0003_optimalNMeans (n := 2) (by omega)

/-- Lemma 4.4 (`\label{lemma0002}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:534–543`): The
second quantization error of $\nu$ of order $2$ is $V_{2,2}(\nu) = \frac{1}{1575}$. -/
theorem lemma0002_quantizationError_two :
    quantizationError discreteDistMeasure 2 2 = 1 / 1575 := by
  rw [prop0003_quantizationError (n := 2) (by omega)]; norm_num

/-! ### 5. Theorem 4.6: Quantization Dimension Zero -/

/-- Theorem 4.6 (`\label{theo2}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:570–576`): The
quantization dimension $D_2(\nu)$ of the infinite discrete distribution $\nu$ exists and equals $0$.
-/
theorem theo2_hasQuantizationDim_zero :
    HasQuantizationDim discreteDistMeasure 2 0 := by
  rw [hasQuantizationDim_iff_tendsto]
  have ha : 3 * Real.log 2 ≠ 0 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hlim :=
    ((Real.tendsto_pow_log_div_mul_add_atTop (3 * Real.log 2)
      (Real.log (1575 / 64)) 1 ha).comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [Function.comp_apply, pow_one, quantizationDimRatio_apply]
  rw [prop0003_quantizationError hn, ← sixty_four_mul_eighth_pow_eq_zpow]
  have hlog :
      -Real.log ((64 / 1575 : ℝ) * (1 / 8 : ℝ) ^ n) =
        3 * Real.log 2 * (n : ℝ) + Real.log (1575 / 64) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow,
      show (64 / 1575 : ℝ) = (1575 / 64 : ℝ)⁻¹ by norm_num, Real.log_inv]
    push_cast; ring
  rw [hlog, mul_div_assoc]

/-- Corollary of Theorem 4.6: $D_2(\nu) = 0$. -/
theorem theo2_quantizationDim_eq_zero :
    quantizationDim discreteDistMeasure 2 = 0 :=
  theo2_hasQuantizationDim_zero.quantizationDim_eq

/-- Corollary of Theorem 4.6: $\underline{D}_2(\nu) = 0$. -/
theorem theo2_lowerQuantizationDim_eq_zero :
    lowerQuantizationDim discreteDistMeasure 2 = 0 :=
  theo2_hasQuantizationDim_zero.lowerQuantizationDim_eq

/-- Corollary of Theorem 4.6: $\overline{D}_2(\nu) = 0$. -/
theorem theo2_upperQuantizationDim_eq_zero :
    upperQuantizationDim discreteDistMeasure 2 = 0 :=
  theo2_hasQuantizationDim_zero.upperQuantizationDim_eq

/-- Theorem 4.6 (`\label{theo2}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:570–576`): Because
$D_2(\nu) = 0$, the positive dimension condition $\kappa > 0$ required for the $\kappa$-dimensional
quantization coefficient (Section 1, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:230–234`) does not
hold at $\kappa = D_2(\nu)$, and for every $\kappa > 0$, $\lim_{n \to \infty}
n^{2/\kappa} V_{n,2}(\nu) = 0$. -/
theorem theo2_no_pos_quantizationDim_and_coeff_zero :
    ¬ (0 < quantizationDim discreteDistMeasure 2) ∧
      ∀ κ : ℝ, 0 < κ → HasQuantizationCoeff discreteDistMeasure 2 κ 0 := by
  refine ⟨by simp [theo2_quantizationDim_eq_zero], fun κ _ ↦ ?_⟩
  rw [hasQuantizationCoeff_iff]
  have hb : 0 < 3 * Real.log 2 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hlim :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / κ) (3 * Real.log 2) hb).comp
      tendsto_natCast_atTop_atTop).const_mul (64 / 1575 : ℝ)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [Function.comp_apply, quantizationCoeffSeq_apply]
  rw [prop0003_quantizationError hn, ← sixty_four_mul_eighth_pow_eq_zpow]
  have hexp : Real.exp (-(3 * Real.log 2) * (n : ℝ)) = (1 / 8 : ℝ) ^ n := by
    have h1 : -(3 * Real.log 2) * (n : ℝ) = (n : ℝ) * Real.log (1 / 8 : ℝ) := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow]
      push_cast; ring
    rw [h1, mul_comm (n : ℝ), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [hexp]; ring

end Papers.arxiv_2503_11105
end
