module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naima Tasnim, Atefeh Gilani, Lalitha Sankar, and Oliver Kosut, "Reveal-or-Obscure: A
Differentially Private Sampling Algorithm for Discrete Distributions", arXiv:2504.14696 (v1),
https://arxiv.org/abs/2504.14696. Original paper copyright (c) 2025 Naima Tasnim, Atefeh Gilani,
Lalitha Sankar, and Oliver Kosut, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_14696.Defs

/-!
# Reveal-or-Obscure (`ROO`) Algorithm, Privacy, Accuracy, and Sample Complexity (Section 3)

Formalization of Section 3 and Appendices A–B of Naima Tasnim, Atefeh Gilani, Lalitha Sankar,
and Oliver Kosut, *Reveal-or-Obscure: A Differentially Private Sampling Algorithm for Discrete
Distributions* (`main.tex`, `arXiv:2504.14696v1`):

- **Algorithm 1**: The fixed-parameter Reveal-or-Obscure (`ROO`) discrete Markov kernel
  `rooKernel`, which outputs a uniform sample on $\mathrm{Fin}\,k$ with probability $q$ and a
  uniformly chosen entry from $x^n$ (the empirical distribution $\hat{P}_{x^n}$) with probability
  $1 - q$.
- **Theorem 1**: Pure $\varepsilon$-differential privacy with
  $\varepsilon = \log\left(1 + \frac{k(1-q)}{nq}\right)$ (Eq. (6)), $\alpha$-accuracy across all
  discrete distributions on $\mathrm{Fin}\,k$ with $\alpha = q\left(1 - \frac{1}{k}\right)$
  (Eq. (7)), and the exact sampling complexity formula
  $n = \frac{k(1-\alpha)-1}{\alpha(e^\varepsilon - 1)}$ (Eq. (8)).
- **Lemma 1**: Strict sample complexity improvement of `ROO` over both Raskhodnikova et al.
  ($n' = \frac{2k}{\alpha\varepsilon}$, Eq. (5)) and Cheu & Nayak
  ($\frac{(k-1)(1-\alpha)}{\alpha\varepsilon}$, Eq. (45)) for all $k \ge 2$, $\varepsilon > 0$,
  and $\alpha \in (0, 1 - 1/k)$.

## Main declarations

- `Papers.arxiv_2504_14696.rooKernel`,
  `Papers.arxiv_2504_14696.isDiscreteMarkovKernel_rooKernel`: Algorithm 1 transition kernel and
  Markov kernel validity.
- `Papers.arxiv_2504_14696.rooPrivacyBudget`, `Papers.arxiv_2504_14696.rooAccuracy`,
  `Papers.arxiv_2504_14696.rooSampleComplexity`,
  `Papers.arxiv_2504_14696.raskhodnikovaSampleComplexity`,
  `Papers.arxiv_2504_14696.cheuNayakSampleComplexity`: closed-form privacy, accuracy, and sample
  complexity expressions.
- `Papers.arxiv_2504_14696.rooKernel_isEpsilonDP`,
  `Papers.arxiv_2504_14696.outputMarginal_rooKernel`,
  `Papers.arxiv_2504_14696.finTvDist_outputMarginal_rooKernel`,
  `Papers.arxiv_2504_14696.rooKernel_isAccurate`,
  `Papers.arxiv_2504_14696.rooSampleComplexity_eq`,
  `Papers.arxiv_2504_14696.theorem_fixed_q`: privacy, output marginal identity, total variation
  accuracy, and sample complexity inversion (Theorem 1).
- `Papers.arxiv_2504_14696.rooSampleComplexity_lt_raskhodnikova`,
  `Papers.arxiv_2504_14696.rooSampleComplexity_lt_cheuNayak`,
  `Papers.arxiv_2504_14696.lemma_sample_complexity`: strict sample complexity comparison bounds
  (Lemma 1).
- `Papers.arxiv_2504_14696.rooBenchmark_fin3`: concrete non-vacuity instantiation on
  $\mathrm{Fin}\,3$.

## Source correspondence

Anchored to Section 3 (`main.tex:211-271`, Algorithm 1, Theorem 1, Lemma 1) and Appendices A–B
(`main.tex:419-548`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2504_14696

section Algorithm1

/-- Algorithm 1 (Section 3): Reveal-or-Obscure (`ROO`) sampling mechanism
$M_{\mathrm{ROO}}(x^n, y) = \frac{q}{k} + (1 - q)\hat{P}_{x^n}(y)$ on dataset size $n$ and alphabet
size $k$. -/
noncomputable def rooKernel (k n : ℕ) (q : ℝ) (x : Fin n → Fin k) (y : Fin k) : ℝ :=
  q * uniformDist k y + (1 - q) * empDist x y

/-- Unfolding formula for `Papers.arxiv_2504_14696.rooKernel`. -/
lemma rooKernel_def (k n : ℕ) (q : ℝ) (x : Fin n → Fin k) (y : Fin k) :
    rooKernel k n q x y = q * uniformDist k y + (1 - q) * empDist x y := rfl

/-- Evaluation formula for `Papers.arxiv_2504_14696.rooKernel`. -/
@[simp, grind =]
lemma rooKernel_apply (k n : ℕ) (q : ℝ) (x : Fin n → Fin k) (y : Fin k) :
    rooKernel k n q x y = q * uniformDist k y + (1 - q) * empDist x y := rfl

/-- Explicit coordinate formula $\frac{q}{k} + (1 - q)\hat{P}_{x^n}(y)$ (Appendix A, Eq. (20))
for `rooKernel` when $k > 0$. -/
lemma rooKernel_of_pos {k n : ℕ} (hk : 0 < k) (q : ℝ) (x : Fin n → Fin k) (y : Fin k) :
    rooKernel k n q x y = q / k + (1 - q) * empDist x y := by
  rw [rooKernel_apply, uniformDist_of_pos hk, div_eq_mul_inv]

/-- Algorithm 1 (`rooKernel`) defines a valid discrete Markov kernel whenever $k > 0$, $n > 0$,
and $q \in [0, 1]$. -/
theorem isDiscreteMarkovKernel_rooKernel {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsDiscreteMarkovKernel (rooKernel k n q) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [rooKernel_apply]
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    exact add_nonneg (mul_nonneg hq0 (uniformDist_nonneg k y))
      (mul_nonneg h1q (empDist_nonneg x y))
  · simp only [rooKernel_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_uniformDist_eq_one hk, sum_empDist_eq_one hn, mul_one]
    ring

/-- Privacy budget $\varepsilon = \log\left(1 + \frac{k(1-q)}{nq}\right)$ (Eq. (6)) of
Algorithm 1 (`ROO`). -/
noncomputable def rooPrivacyBudget (k n : ℕ) (q : ℝ) : ℝ :=
  Real.log (1 + (k : ℝ) * (1 - q) / ((n : ℝ) * q))

/-- Unfolding formula for `Papers.arxiv_2504_14696.rooPrivacyBudget`. -/
lemma rooPrivacyBudget_def (k n : ℕ) (q : ℝ) :
    rooPrivacyBudget k n q = Real.log (1 + (k : ℝ) * (1 - q) / ((n : ℝ) * q)) := rfl

/-- Accuracy bound $\alpha = q\left(1 - \frac{1}{k}\right)$ (Eq. (7)) of Algorithm 1
(`ROO`). -/
noncomputable def rooAccuracy (k : ℕ) (q : ℝ) : ℝ :=
  q * (1 - (k : ℝ)⁻¹)

/-- Unfolding formula for `Papers.arxiv_2504_14696.rooAccuracy`. -/
lemma rooAccuracy_def (k : ℕ) (q : ℝ) :
    rooAccuracy k q = q * (1 - (k : ℝ)⁻¹) := rfl

/-- Sampling complexity $n = \frac{k(1-\alpha)-1}{\alpha(e^\varepsilon - 1)}$ (Eq. (8))
of Algorithm 1 (`ROO`). -/
noncomputable def rooSampleComplexity (k : ℕ) (α ε : ℝ) : ℝ :=
  ((k : ℝ) * (1 - α) - 1) / (α * (Real.exp ε - 1))

/-- Unfolding formula for `Papers.arxiv_2504_14696.rooSampleComplexity`. -/
lemma rooSampleComplexity_def (k : ℕ) (α ε : ℝ) :
    rooSampleComplexity k α ε = ((k : ℝ) * (1 - α) - 1) / (α * (Real.exp ε - 1)) := rfl

/-- Sampling complexity $n' = \frac{2k}{\alpha\varepsilon}$ (Eq. (5)) of the Laplace
projection sampler of Raskhodnikova et al. -/
noncomputable def raskhodnikovaSampleComplexity (k : ℕ) (α ε : ℝ) : ℝ :=
  2 * (k : ℝ) / (α * ε)

/-- Unfolding formula for `Papers.arxiv_2504_14696.raskhodnikovaSampleComplexity`. -/
lemma raskhodnikovaSampleComplexity_def (k : ℕ) (α ε : ℝ) :
    raskhodnikovaSampleComplexity k α ε = 2 * (k : ℝ) / (α * ε) := rfl

/-- Sampling complexity $\frac{(k-1)(1-\alpha)}{\alpha\varepsilon}$ (Appendix B, Eq. (45)) of the
SubRR sampler of Cheu and Nayak. -/
noncomputable def cheuNayakSampleComplexity (k : ℕ) (α ε : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (1 - α) / (α * ε)

/-- Unfolding formula for `Papers.arxiv_2504_14696.cheuNayakSampleComplexity`. -/
lemma cheuNayakSampleComplexity_def (k : ℕ) (α ε : ℝ) :
    cheuNayakSampleComplexity k α ε = ((k : ℝ) - 1) * (1 - α) / (α * ε) := rfl

end Algorithm1

section Theorem1

/-- Exponential identity $e^{\varepsilon} = 1 + \frac{k(1-q)}{nq}$ (Appendix A, Eq. (28))
for `rooPrivacyBudget` when $k > 0$, $n > 0$, and $q \in (0, 1]$. -/
lemma exp_rooPrivacyBudget {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    Real.exp (rooPrivacyBudget k n q) = 1 + (k : ℝ) * (1 - q) / ((n : ℝ) * q) := by
  rw [rooPrivacyBudget_def, Real.exp_log]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  positivity

/-- Privacy part of Theorem 1 (Section 3, Eq. (6)): for any $k > 0$, $n > 0$, and $q \in (0, 1]$,
Algorithm 1 (`rooKernel k n q`) satisfies $\varepsilon$-differential privacy with
$\varepsilon = \log\left(1 + \frac{k(1-q)}{nq}\right)$. -/
theorem rooKernel_isEpsilonDP {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    IsEpsilonDP (rooKernel k n q) (rooPrivacyBudget k n q) := by
  rw [isEpsilonDP_iff_pointwise]
  intro x x' hadj y
  rw [rooKernel_of_pos hk, rooKernel_of_pos hk, exp_rooPrivacyBudget hk hn hq0 hq1]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hemp := empDist_le_add_inv_of_adjacentDatasets hn hadj y
  have hmul : (1 - q) * empDist x y ≤ (1 - q) * empDist x' y + (1 - q) / n := by
    calc
      (1 - q) * empDist x y ≤ (1 - q) * (empDist x' y + (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hemp h1q
      _ = (1 - q) * empDist x' y + (1 - q) / n := by rw [mul_add, div_eq_mul_inv]
  have hcross : (k : ℝ) * (1 - q) / ((n : ℝ) * q) * (q / k) = (1 - q) / n := by
    field_simp
  have hrem : 0 ≤ (k : ℝ) * (1 - q) / ((n : ℝ) * q) * ((1 - q) * empDist x' y) := by
    have hp := empDist_nonneg x' y
    positivity
  calc
    q / k + (1 - q) * empDist x y ≤ q / k + (1 - q) * empDist x' y + (1 - q) / n := by linarith
    _ = (q / k + (1 - q) * empDist x' y) +
          (k : ℝ) * (1 - q) / ((n : ℝ) * q) * (q / k) + 0 := by rw [hcross, add_zero]
    _ ≤ (q / k + (1 - q) * empDist x' y) +
          (k : ℝ) * (1 - q) / ((n : ℝ) * q) * (q / k) +
          (k : ℝ) * (1 - q) / ((n : ℝ) * q) * ((1 - q) * empDist x' y) :=
      add_le_add_right hrem _
    _ = (1 + (k : ℝ) * (1 - q) / ((n : ℝ) * q)) * (q / k + (1 - q) * empDist x' y) := by ring

/-- Measure-theoretic differential privacy corollary for Algorithm 1 (`rooKernel`). -/
theorem rooKernel_isDifferentiallyPrivate {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsDifferentiallyPrivate
      (isDiscreteMarkovKernel_rooKernel hk hn (le_of_lt hq0) hq1).toMeasure
      (rooPrivacyBudget k n q) 0 :=
  (rooKernel_isEpsilonDP hk hn hq0 hq1).isDifferentiallyPrivate_toMeasure
    (isDiscreteMarkovKernel_rooKernel hk hn (le_of_lt hq0) hq1)

/-- Unbiasedness of the empirical distribution under i.i.d. sampling:
$\sum_{x^n \in (\mathrm{Fin}\,k)^n} \hat{P}_{x^n}(y) \prod_{i=1}^n P(x_i) = P(y)$. -/
lemma sum_empDist_mul_prod_eq {k n : ℕ} (hn : 0 < n) {P : Fin k → ℝ} (hP : IsProbDist P)
    (y : Fin k) :
    (∑ x : Fin n → Fin k, empDist x y * ∏ i : Fin n, P (x i)) = P y := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let μP : PMF (Fin k) := hP.toPMF
  let Pprod : PMF (Fin n → Fin k) := prodPMF fun _ ↦ μP
  have hPprod_real : ∀ x : Fin n → Fin k, (Pprod x).toReal = ∏ i : Fin n, P (x i) := fun x ↦ by
    rw [toReal_prodPMF_apply]
    exact Finset.prod_congr rfl fun i _ ↦ hP.toReal_toPMF_apply (x i)
  have hcoord : ∀ i : Fin n,
      (∑ x : Fin n → Fin k, (if x i = y then (1 : ℝ) else 0) * ∏ j : Fin n, P (x j)) = P y := by
    intro i
    have hmap : ((Pprod.map fun x : Fin n → Fin k ↦ x i) y).toReal = P y := by
      rw [map_eval_prodPMF]
      exact hP.toReal_toPMF_apply y
    rw [← hmap, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by split_ifs; exacts [Pprod.apply_ne_top x, by simp]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eq_comm (a := y)]
    split_ifs with hxy
    · rw [one_mul, hPprod_real x]
    · simp
  calc
    (∑ x : Fin n → Fin k, empDist x y * ∏ i : Fin n, P (x i))
        = ∑ x : Fin n → Fin k, (n : ℝ)⁻¹ *
            ∑ i : Fin n, (if x i = y then (1 : ℝ) else 0) * ∏ j : Fin n, P (x j) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [empDist_of_pos hn, empCount_eq_count, Finset.card_eq_sum_ones, Nat.cast_sum,
            Finset.sum_filter, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹, mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ x : Fin n → Fin k,
          (if x i = y then (1 : ℝ) else 0) * ∏ j : Fin n, P (x j) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * P y) := by simp_rw [hcoord]; simp
    _ = P y := inv_mul_cancel_left₀ (ne_of_gt hnpos) _

/-- Output marginal identity (Appendix A, Eq. (32)): under $X^n \stackrel{\mathrm{i.i.d.}}{\sim} P$,
the output distribution of Algorithm 1 (`rooKernel k n q`) satisfies
$Q(y) = \frac{q}{k} + (1 - q) P(y)$ for every $y \in \mathrm{Fin}\,k$. -/
theorem outputMarginal_rooKernel {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (q : ℝ) {P : Fin k → ℝ}
    (hP : IsProbDist P) (y : Fin k) :
    outputMarginal (rooKernel k n q) P y = q * (k : ℝ)⁻¹ + (1 - q) * P y := by
  have hsum_prod : ∑ x : Fin n → Fin k, ∏ i : Fin n, P (x i) = 1 := by
    rw [← Fintype.prod_sum fun _ y ↦ P y]
    exact Finset.prod_eq_one fun _ _ ↦ hP.sum_eq_one
  calc
    outputMarginal (rooKernel k n q) P y
        = ∑ x : Fin n → Fin k,
            (q * (k : ℝ)⁻¹ * ∏ i : Fin n, P (x i) +
              (1 - q) * (empDist x y * ∏ i : Fin n, P (x i))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [rooKernel_apply, uniformDist_of_pos hk]
          ring
    _ = q * (k : ℝ)⁻¹ * (∑ x : Fin n → Fin k, ∏ i : Fin n, P (x i)) +
          (1 - q) * (∑ x : Fin n → Fin k, empDist x y * ∏ i : Fin n, P (x i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = q * (k : ℝ)⁻¹ + (1 - q) * P y := by
        rw [hsum_prod, sum_empDist_mul_prod_eq hn hP y, mul_one]

/-- Exact total variation identity (Appendix A, Eq. (34)): for $q \ge 0$, the total variation
distance between the `ROO` output distribution $Q$ and $P$ is
$d_{\mathrm{TV}}(Q, P) = q \cdot d_{\mathrm{TV}}(\mathrm{Unif}[1:k], P)$. -/
theorem finTvDist_outputMarginal_rooKernel {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {q : ℝ}
    (hq0 : 0 ≤ q) {P : Fin k → ℝ} (hP : IsProbDist P) :
    finTvDist (outputMarginal (rooKernel k n q) P) P = q * finTvDist (uniformDist k) P := by
  rw [finTvDist_apply, finTvDist_apply]
  have hterm : ∀ y : Fin k,
      |outputMarginal (rooKernel k n q) P y - P y| = q * |uniformDist k y - P y| := by
    intro y
    rw [outputMarginal_rooKernel hk hn q hP y, uniformDist_of_pos hk]
    have hdiff : q * (k : ℝ)⁻¹ + (1 - q) * P y - P y = q * ((k : ℝ)⁻¹ - P y) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hq0]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Utility part of Theorem 1 (Section 3, Eq. (7)): for any $k > 0$, $n > 0$, and $q \ge 0$,
Algorithm 1 (`rooKernel k n q`) is $\alpha$-accurate on the class of all probability distributions
on $\mathrm{Fin}\,k$ with $\alpha = q\left(1 - \frac{1}{k}\right)$. -/
theorem rooKernel_isAccurate {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q) :
    IsAccurate (rooKernel k n q) (rooAccuracy k q) := by
  intro P hP
  rw [isAccurateOn_iff, finTvDist_outputMarginal_rooKernel hk hn hq0 hP, rooAccuracy_def]
  exact mul_le_mul_of_nonneg_left (finTvDist_uniformDist_le hk hP) hq0

/-- Sample complexity inversion (Section 3, Eq. (8)): for $k \ge 2$, $n \ge 1$, and $q \in (0, 1)$,
solving $\varepsilon = \log\left(1 + \frac{k(1-q)}{nq}\right)$ and
$\alpha = q\left(1 - \frac{1}{k}\right)$ yields
$n = \frac{k(1-\alpha)-1}{\alpha(e^\varepsilon - 1)}$. -/
theorem rooSampleComplexity_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    rooSampleComplexity k (rooAccuracy k q) (rooPrivacyBudget k n q) = n := by
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  rw [rooSampleComplexity_def, rooAccuracy_def, exp_rooPrivacyBudget hkpos hn hq0 (le_of_lt hq1)]
  field_simp
  ring

/-- Converse parameterization of Theorem 1 (Section 3): given $k \ge 2$, $\varepsilon > 0$, and
$\alpha \in (0, 1 - 1/k)$, setting $q = \frac{k\alpha}{k-1}$ gives $q \in (0, 1)$,
$\alpha$-accuracy, and $\varepsilon$-differential privacy whenever
$n = \frac{k(1-\alpha)-1}{\alpha(e^\varepsilon - 1)}$. -/
theorem rooParameters_of_accuracy_privacy {k n : ℕ} (hk : 2 ≤ k) {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 - (k : ℝ)⁻¹) (hε : 0 < ε)
    (hn_eq : (n : ℝ) = rooSampleComplexity k α ε) :
    let q := (k : ℝ) * α / ((k : ℝ) - 1)
    0 < q ∧ q < 1 ∧ rooAccuracy k q = α ∧ rooPrivacyBudget k n q = ε := by
  intro q
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one hk1_pos]
    have hlt : α < ((k : ℝ) - 1) / k := by
      calc
        α < 1 - (k : ℝ)⁻¹ := hα1
        _ = ((k : ℝ) - 1) / k := by field_simp
    have hkpos : (0 : ℝ) < k := by linarith
    nlinarith [(lt_div_iff₀ hkpos).mp hlt]
  have hacc : rooAccuracy k q = α := by
    rw [rooAccuracy_def]
    dsimp [q]
    field_simp
  have hpriv : rooPrivacyBudget k n q = ε := by
    rw [rooPrivacyBudget_def, hn_eq, rooSampleComplexity_def]
    have hnum_pos : 0 < (k : ℝ) * (1 - α) - 1 := by
      have hlt : α < ((k : ℝ) - 1) / k := by
        calc
          α < 1 - (k : ℝ)⁻¹ := hα1
          _ = ((k : ℝ) - 1) / k := by field_simp
      have hkpos : (0 : ℝ) < k := by linarith
      linarith [(lt_div_iff₀ hkpos).mp hlt]
    have hinner : 1 + (k : ℝ) * (1 - q) /
        ((((k : ℝ) * (1 - α) - 1) / (α * (Real.exp ε - 1))) * q) = Real.exp ε := by
      dsimp [q]
      field_simp
      ring
    rw [hinner, Real.log_exp]
  exact ⟨hq0, hq1, hacc, hpriv⟩

/-- Combined statement of Theorem 1 (Section 3, Eqs. (6)–(8)): for $k \ge 2$, $n \ge 1$, and
$q \in (0, 1)$, Algorithm 1 (`rooKernel k n q`) is a discrete Markov kernel that is
$\varepsilon$-differentially private and $\alpha$-accurate on all distributions over
$\mathrm{Fin}\,k$, and its sample complexity satisfies
$n = \frac{k(1-\alpha)-1}{\alpha(e^\varepsilon - 1)}$. -/
theorem theorem_fixed_q {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsDiscreteMarkovKernel (rooKernel k n q) ∧
      IsEpsilonDP (rooKernel k n q) (rooPrivacyBudget k n q) ∧
      IsAccurate (rooKernel k n q) (rooAccuracy k q) ∧
      rooSampleComplexity k (rooAccuracy k q) (rooPrivacyBudget k n q) = n :=
  ⟨isDiscreteMarkovKernel_rooKernel (lt_of_lt_of_le (by norm_num) hk) hn
      (le_of_lt hq0) (le_of_lt hq1),
    rooKernel_isEpsilonDP (lt_of_lt_of_le (by norm_num) hk) hn hq0 (le_of_lt hq1),
    rooKernel_isAccurate (lt_of_lt_of_le (by norm_num) hk) hn (le_of_lt hq0),
    rooSampleComplexity_eq hk hn hq0 hq1⟩

end Theorem1

section Lemma1

/-- First bound of Lemma 1 (Section 3 & Appendix B): for any $k \ge 2$, $\alpha > 0$, and
$\varepsilon > 0$, the sampling complexity of Algorithm 1 (`ROO`) is strictly smaller than that of
Raskhodnikova et al. ($n' = \frac{2k}{\alpha\varepsilon}$). -/
theorem rooSampleComplexity_lt_raskhodnikova {k : ℕ} (hk : 2 ≤ k) {α ε : ℝ} (hα0 : 0 < α)
    (hε : 0 < ε) :
    rooSampleComplexity k α ε < raskhodnikovaSampleComplexity k α ε := by
  rw [rooSampleComplexity_def, raskhodnikovaSampleComplexity_def]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hexp_gt : ε < Real.exp ε - 1 := by linarith [Real.add_one_lt_exp (ne_of_gt hε)]
  have hden1 : 0 < α * (Real.exp ε - 1) := mul_pos hα0 (lt_trans hε hexp_gt)
  have hden2 : 0 < α * ε := mul_pos hα0 hε
  rw [div_lt_div_iff₀ hden1 hden2]
  have hnum_lt : (k : ℝ) * (1 - α) - 1 < 2 * (k : ℝ) := by
    have : (k : ℝ) * (1 - α) < k := mul_lt_of_lt_one_right hkpos (by linarith)
    linarith
  have hden_lt : α * ε < α * (Real.exp ε - 1) := mul_lt_mul_of_pos_left hexp_gt hα0
  have h1 : ((k : ℝ) * (1 - α) - 1) * (α * ε) < (2 * (k : ℝ)) * (α * ε) :=
    mul_lt_mul_of_pos_right hnum_lt hden2
  have h2 : (2 * (k : ℝ)) * (α * ε) < (2 * (k : ℝ)) * (α * (Real.exp ε - 1)) :=
    mul_lt_mul_of_pos_left hden_lt (by positivity)
  linarith

/-- Second bound of Lemma 1 (Section 3 & Appendix B, Eq. (50)): for any $k \ge 2$,
$\varepsilon > 0$, and $\alpha \in (0, 1 - 1/k)$, the sampling complexity of Algorithm 1 (`ROO`)
is strictly smaller than $\frac{(k-1)(1-\alpha)}{\alpha\varepsilon}$ (Cheu & Nayak). -/
theorem rooSampleComplexity_lt_cheuNayak {k : ℕ} (hk : 2 ≤ k) {α ε : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 - (k : ℝ)⁻¹) (hε : 0 < ε) :
    rooSampleComplexity k α ε < cheuNayakSampleComplexity k α ε := by
  rw [rooSampleComplexity_def, cheuNayakSampleComplexity_def]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hexp_gt : ε < Real.exp ε - 1 := by linarith [Real.add_one_lt_exp (ne_of_gt hε)]
  have hden1 : 0 < α * (Real.exp ε - 1) := mul_pos hα0 (lt_trans hε hexp_gt)
  have hden2 : 0 < α * ε := mul_pos hα0 hε
  rw [div_lt_div_iff₀ hden1 hden2]
  have h1α_pos : 0 < 1 - α := by
    have : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hkpos)
    linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hprod_pos : 0 < ((k : ℝ) - 1) * (1 - α) := mul_pos hk1_pos h1α_pos
  have hid : ((k : ℝ) * (1 - α) - 1) * (α * ε) - ((k : ℝ) - 1) * (1 - α) * (α * (Real.exp ε - 1)) =
      α * ((ε - (Real.exp ε - 1)) * ((k : ℝ) - 1) * (1 - α) - α * ε) := by ring
  rw [← sub_neg, hid]
  have hneg1 : (ε - (Real.exp ε - 1)) * ((k : ℝ) - 1) * (1 - α) < 0 := by
    have hsub : ε - (Real.exp ε - 1) < 0 := sub_neg.mpr hexp_gt
    nlinarith
  have hpos2 : 0 < α * ε := mul_pos hα0 hε
  nlinarith

/-- Combined statement of Lemma 1 (Section 3): for any $k \ge 2$, $\varepsilon > 0$,
and $\alpha \in (0, 1 - 1/k)$, the sampling complexity of Algorithm 1 (`ROO`) is strictly smaller
than both $\frac{2k}{\alpha\varepsilon}$ and $\frac{(k-1)(1-\alpha)}{\alpha\varepsilon}$. -/
theorem lemma_sample_complexity {k : ℕ} (hk : 2 ≤ k) {α ε : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 - (k : ℝ)⁻¹) (hε : 0 < ε) :
    rooSampleComplexity k α ε < raskhodnikovaSampleComplexity k α ε ∧
      rooSampleComplexity k α ε < cheuNayakSampleComplexity k α ε :=
  ⟨rooSampleComplexity_lt_raskhodnikova hk hα0 hε,
    rooSampleComplexity_lt_cheuNayak hk hα0 hα1 hε⟩

end Lemma1

section Benchmark

/-- Concrete intended-domain benchmark for `ROO` on $k = 3$, $n = 5$, $q = 12/17$, and
$P = (1/2, 1/3, 1/6)$: verifies Markov kernel validity, $\ln(5/4)$-differential privacy,
$(8/17)$-accuracy, and strict sample complexity improvement over both baselines. -/
theorem rooBenchmark_fin3 :
    let q : ℝ := 12 / 17
    let P : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    IsDiscreteMarkovKernel (rooKernel 3 5 q) ∧
      IsEpsilonDP (rooKernel 3 5 q) (Real.log (5 / 4)) ∧
      IsProbDist P ∧
      IsAccurateOn (rooKernel 3 5 q) P (8 / 17) ∧
      rooSampleComplexity 3 (8 / 17) (Real.log (5 / 4)) <
        raskhodnikovaSampleComplexity 3 (8 / 17) (Real.log (5 / 4)) ∧
      rooSampleComplexity 3 (8 / 17) (Real.log (5 / 4)) <
        cheuNayakSampleComplexity 3 (8 / 17) (Real.log (5 / 4)) := by
  intro q P
  have hP : IsProbDist P := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [P]
    · simp [P, Fin.sum_univ_three]
      norm_num
  have heps : rooPrivacyBudget 3 5 q = Real.log (5 / 4) := by
    rw [rooPrivacyBudget_def]
    congr 1
    norm_num [q]
  have hacc : rooAccuracy 3 q = 8 / 17 := by
    rw [rooAccuracy_def]
    norm_num [q]
  have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hth := theorem_fixed_q (k := 3) (n := 5) (by norm_num) (by norm_num)
    (q := q) (by norm_num [q]) (by norm_num [q])
  have hlm := lemma_sample_complexity (k := 3) (by norm_num)
    (α := 8 / 17) (ε := Real.log (5 / 4)) (by norm_num) (by norm_num) hlog
  refine ⟨hth.1, heps ▸ hth.2.1, hP, ?_, hlm.1, hlm.2⟩
  exact (hacc ▸ hth.2.2.1) P hP

end Benchmark

end Papers.arxiv_2504_14696
