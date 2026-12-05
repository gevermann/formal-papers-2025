module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Lan, Xin Cai, Jun Cheng, Shan Tan,
   "Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition",
   arXiv:2509.01804 (v1), https://arxiv.org/abs/2509.01804v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# Long-Tailed Class Priors, Bayes Re-Balancing, and Balanced Softmax

Formalizes the long-tailed class distribution setup (Section 3.1), the Bayes re-balancing
derivation relating training and test posteriors (Appendix A), the balanced softmax posterior
distribution, and the inverse-frequency class re-balancing weights (Section 3.2) from
Yifan Lan, Xin Cai, Jun Cheng, and Shan Tan,
*Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition*
(`arXiv:2509.01804v1`).

## Main declarations

* `Papers.arxiv_2509_01804.trainClassPrior`, `Papers.arxiv_2509_01804.testClassPrior`,
  `Papers.arxiv_2509_01804.imbalanceFactor`: empirical training class prior $n_i / N$, uniform
  test class prior $1 / K$, and dataset imbalance factor $N_{\max} / N_{\min}$.
* `Papers.arxiv_2509_01804.bayes_posterior_ratio_eq`,
  `Papers.arxiv_2509_01804.balanced_posterior_of_bayes`: exact Bayes re-balancing identity
  $p_s(y_i \mid v) = n_i p_t(y_i \mid v) / \sum_j n_j p_t(y_j \mid v)$ under class-conditional
  feature invariance across training and test distributions.
* `Papers.arxiv_2509_01804.balancedSoftmax`,
  `Papers.arxiv_2509_01804.balancedSoftmax_eq_softmax_add_log`,
  `Papers.arxiv_2509_01804.balancedSoftmax_of_test_softmax`: balanced softmax distribution
  $q_s(y_i \mid v) = n_i e^{f_i} / \sum_j n_j e^{f_j}$ and its equivalence with logit adjustment
  $\mathrm{softmax}(f + \log n)$.
* `Papers.arxiv_2509_01804.rebalanceWeight`,
  `Papers.arxiv_2509_01804.sum_rebalanceWeight`,
  `Papers.arxiv_2509_01804.rebalanceWeight_zero`: inverse-frequency class re-balancing weights
  $w_i = K (1 / d_i)^m / \sum_j (1 / d_j)^m$ and their reduction to $w_i = 1$ at $m = 0$.

## Source correspondence

* Section 3.1 (`\label{section_preliminaries}` in `main.tex`,
  lines 138–143): `trainClassPrior`, `testClassPrior`, `trainClassPrior_gt_of_gt`.
* Section 3.2 (`\label{eq:logits adjustment}` and `\label{eq:class re-balancing}` in
  `main.tex`, lines 187–203): `balancedSoftmax`,
  `rebalanceWeight`, `sum_rebalanceWeight`, `rebalanceWeight_zero`.
* Section 4.1 (`main.tex`, line 314): `imbalanceFactor`,
  `one_le_imbalanceFactor`.
* Appendix A (`\label{proof}`, Equations (17)–(22) in `main.tex`,
  lines 644–670): `bayes_posterior_ratio_eq`, `balanced_posterior_of_bayes`,
  `balancedSoftmax_of_test_softmax`, `balancedSoftmax_eq_softmax_add_log`.
* Appendix H (`main.tex`, line 854): `rebalanceWeight_zero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2509_01804

section Priors

variable {ι : Type*} [Fintype ι]

/-- Empirical training class prior $p_s(y_i) = n_i / \sum_{j} n_j$ for class sample counts $n$.
-/
@[expose] noncomputable def trainClassPrior (n : ι → ℝ) (i : ι) : ℝ :=
  n i / ∑ j : ι, n j

/-- Definitional unfolding of `trainClassPrior`. -/
lemma trainClassPrior_def (n : ι → ℝ) (i : ι) :
    trainClassPrior n i = n i / ∑ j : ι, n j :=
  rfl

/-- Uniform test class prior $p_t(y_i) = 1 / |\iota|$ across classes. -/
@[expose] noncomputable def testClassPrior (_ : ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹

/-- Definitional unfolding of `testClassPrior`. -/
lemma testClassPrior_def (i : ι) :
    testClassPrior i = (Fintype.card ι : ℝ)⁻¹ :=
  rfl

/-- Dataset imbalance factor $\mathrm{IF} = N_{\max} / N_{\min}$ defined as the ratio of the
maximum class sample count to the minimum class sample count. -/
@[expose] noncomputable def imbalanceFactor [Nonempty ι] (n : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty n / Finset.univ.inf' Finset.univ_nonempty n

/-- Definitional unfolding of `imbalanceFactor`. -/
lemma imbalanceFactor_def [Nonempty ι] (n : ι → ℝ) :
    imbalanceFactor n =
      Finset.univ.sup' Finset.univ_nonempty n / Finset.univ.inf' Finset.univ_nonempty n :=
  rfl

/-- When every class has strictly positive training count, `trainClassPrior` is strictly positive.
-/
theorem trainClassPrior_pos [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) (i : ι) :
    0 < trainClassPrior n i :=
  div_pos (hn i) (Finset.sum_pos (fun j _ ↦ hn j) Finset.univ_nonempty)

/-- When every class has strictly positive training count, `trainClassPrior` sums to `1`. -/
theorem sum_trainClassPrior [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) :
    ∑ i : ι, trainClassPrior n i = 1 := by
  have hsum : 0 < ∑ j : ι, n j := Finset.sum_pos (fun j _ ↦ hn j) Finset.univ_nonempty
  simp only [trainClassPrior_def, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- The empirical training class prior forms a simplex weight vector on `Finset.univ`. -/
theorem isSimplexWeightOn_trainClassPrior [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) :
    Finset.univ.IsSimplexWeightOn (trainClassPrior n) :=
  ⟨fun i _ ↦ (trainClassPrior_pos hn i).le, sum_trainClassPrior hn⟩

/-- Strict ordering of class counts $n_i > n_j$ implies strict ordering of training priors. -/
theorem trainClassPrior_gt_of_gt [Nonempty ι] {n : ι → ℝ} (hn : ∀ k, 0 < n k) {i j : ι}
    (hij : n j < n i) :
    trainClassPrior n j < trainClassPrior n i :=
  div_lt_div_of_pos_right hij (Finset.sum_pos (fun k _ ↦ hn k) Finset.univ_nonempty)

/-- On a nonempty finite class set, `testClassPrior` is strictly positive. -/
theorem testClassPrior_pos [Nonempty ι] (i : ι) : 0 < testClassPrior i := by
  rw [testClassPrior_def]
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- On a nonempty finite class set, `testClassPrior` sums to `1`. -/
theorem sum_testClassPrior [Nonempty ι] : ∑ i : ι, testClassPrior i = 1 := by
  simp [testClassPrior_def, Fintype.card_ne_zero]

/-- The uniform test class prior forms a simplex weight vector on `Finset.univ`. -/
theorem isSimplexWeightOn_testClassPrior [Nonempty ι] :
    Finset.univ.IsSimplexWeightOn (testClassPrior : ι → ℝ) :=
  ⟨fun i _ ↦ (testClassPrior_pos i).le, sum_testClassPrior⟩

/-- When all class counts are strictly positive, the imbalance factor is at least `1`. -/
theorem one_le_imbalanceFactor [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) :
    1 ≤ imbalanceFactor n := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty n :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hn j
  rw [imbalanceFactor_def, one_le_div hmin_pos]
  exact (Finset.inf'_le n (Finset.mem_univ i₀)).trans (Finset.le_sup' n (Finset.mem_univ i₀))

end Priors

section BayesRebalancing

variable {ι : Type*} [Fintype ι]

/-- Likelihood-ratio invariance across source and target distributions: under Bayes' rule
$p_s(y_i \mid v) p_s(v) = p_s(v \mid y_i) p_s(y_i)$ and
$p_t(y_i \mid v) p_t(v) = p_t(v \mid y_i) p_t(y_i)$, if $p_s(v) = p_t(v) > 0$,
$p_s(v \mid y_i) = p_t(v \mid y_i)$, and $n_i > 0$, then
$p_s(y_i \mid v) / p_s(y_i) = p_t(y_i \mid v) / p_t(y_i)$. -/
theorem bayes_posterior_ratio_eq [Nonempty ι] {n ps_post pt_post ps_lik pt_lik : ι → ℝ}
    {ps_marg pt_marg : ℝ} (hn : ∀ j, 0 < n j)
    (hps_marg : 0 < ps_marg) (hmarg : ps_marg = pt_marg)
    (hlik : ∀ i, ps_lik i = pt_lik i)
    (hbayes_s : ∀ i, ps_post i * ps_marg = ps_lik i * trainClassPrior n i)
    (hbayes_t : ∀ i, pt_post i * pt_marg = pt_lik i * testClassPrior i) (i : ι) :
    ps_post i / trainClassPrior n i = pt_post i / testClassPrior i := by
  have hps_prior : trainClassPrior n i ≠ 0 := (trainClassPrior_pos hn i).ne'
  have hpt_prior : testClassPrior i ≠ 0 := (testClassPrior_pos i).ne'
  have hpt_marg : 0 < pt_marg := hmarg ▸ hps_marg
  have hs1 : ps_post i / trainClassPrior n i = ps_lik i / ps_marg := by
    rw [div_eq_div_iff hps_prior hps_marg.ne']
    exact hbayes_s i
  have ht1 : pt_post i / testClassPrior i = pt_lik i / pt_marg := by
    rw [div_eq_div_iff hpt_prior hpt_marg.ne']
    exact hbayes_t i
  rw [hs1, ht1, hlik i, hmarg]

/-- Normalized Bayes re-balancing formula: under Bayes' rule on the long-tailed training
distribution ($p_s(y_i) = n_i / N$) and uniform test distribution ($p_t(y_i) = 1 / K$),
class-conditional feature invariance $p_s(v \mid y_i) = p_t(v \mid y_i)$ together with
$\sum_{j} p_s(y_j \mid v) = 1$ yields
$p_s(y_i \mid v) = n_i p_t(y_i \mid v) / \sum_{j=1}^K n_j p_t(y_j \mid v)$. -/
theorem balanced_posterior_of_bayes [Nonempty ι] {n ps_post pt_post ps_lik pt_lik : ι → ℝ}
    {ps_marg pt_marg : ℝ} (hn : ∀ j, 0 < n j)
    (hps_marg : 0 < ps_marg) (hpt_marg : 0 < pt_marg)
    (hlik : ∀ i, ps_lik i = pt_lik i)
    (hbayes_s : ∀ i, ps_post i * ps_marg = ps_lik i * trainClassPrior n i)
    (hbayes_t : ∀ i, pt_post i * pt_marg = pt_lik i * testClassPrior i)
    (hsum_ps : ∑ j : ι, ps_post j = 1)
    (hpt_nonneg : ∀ j, 0 ≤ pt_post j) (hpt_pos : ∃ j, 0 < pt_post j) (i : ι) :
    ps_post i = (n i * pt_post i) / ∑ j : ι, n j * pt_post j := by
  let N : ℝ := ∑ j : ι, n j
  let K : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Finset.sum_pos (fun j _ ↦ hn j) Finset.univ_nonempty
  have hK : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  let c : ℝ := (K * pt_marg) / (N * ps_marg)
  have hprop : ∀ j, ps_post j = c * (n j * pt_post j) := by
    intro j
    have hsj : ps_post j = (ps_lik j * n j) / (N * ps_marg) := by
      have h1 : ps_post j * ps_marg = ps_lik j * (n j / N) := hbayes_s j
      rw [eq_div_iff (mul_ne_zero hN.ne' hps_marg.ne')]
      calc ps_post j * (N * ps_marg) = (ps_post j * ps_marg) * N := by ring
        _ = (ps_lik j * (n j / N)) * N := by rw [h1]
        _ = ps_lik j * n j := by field_simp [hN.ne']
    have hlikj : ps_lik j = K * pt_post j * pt_marg := by
      have h2 : pt_post j * pt_marg = ps_lik j * K⁻¹ := by
        simpa only [testClassPrior_def, hlik j] using hbayes_t j
      calc ps_lik j = (ps_lik j * K⁻¹) * K := by field_simp [hK.ne']
        _ = (pt_post j * pt_marg) * K := by rw [← h2]
        _ = K * pt_post j * pt_marg := by ring
    rw [hsj, hlikj]
    dsimp [c]
    field_simp [hN.ne', hps_marg.ne']
  have hdenom : 0 < ∑ j : ι, n j * pt_post j := by
    obtain ⟨j₀, hj₀⟩ := hpt_pos
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hn j).le (hpt_nonneg j))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hn j₀) hj₀⟩
  have hc_sum : c * ∑ j : ι, n j * pt_post j = 1 := by
    rw [Finset.mul_sum]
    simp_rw [← hprop]
    exact hsum_ps
  have hc_eq : c = (∑ j : ι, n j * pt_post j)⁻¹ :=
    eq_inv_of_mul_eq_one_left hc_sum
  rw [hprop i, hc_eq, inv_mul_eq_div]

/-- Balanced softmax posterior distribution $q_s(y_i \mid v) = n_i e^{f_i} / \sum_{j} n_j e^{f_j}$.
-/
@[expose] noncomputable def balancedSoftmax (n : ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  (n i * Real.exp (f i)) / ∑ j : ι, n j * Real.exp (f j)

/-- Definitional unfolding of `balancedSoftmax`. -/
lemma balancedSoftmax_def (n : ι → ℝ) (f : ι → ℝ) (i : ι) :
    balancedSoftmax n f i = (n i * Real.exp (f i)) / ∑ j : ι, n j * Real.exp (f j) :=
  rfl

/-- When all class counts are strictly positive, `balancedSoftmax` is strictly positive. -/
theorem balancedSoftmax_pos [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) (f : ι → ℝ) (i : ι) :
    0 < balancedSoftmax n f i := by
  rw [balancedSoftmax_def]
  exact div_pos (mul_pos (hn i) (Real.exp_pos _))
    (Finset.sum_pos (fun j _ ↦ mul_pos (hn j) (Real.exp_pos _)) Finset.univ_nonempty)

/-- When all class counts are strictly positive, `balancedSoftmax` sums to `1`. -/
theorem sum_balancedSoftmax [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) (f : ι → ℝ) :
    ∑ i : ι, balancedSoftmax n f i = 1 := by
  have hdenom : 0 < ∑ j : ι, n j * Real.exp (f j) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hn j) (Real.exp_pos _)) Finset.univ_nonempty
  simp only [balancedSoftmax_def, ← Finset.sum_div]
  exact div_self hdenom.ne'

/-- `balancedSoftmax` defines a valid probability simplex vector on `Finset.univ`. -/
theorem isSimplexWeightOn_balancedSoftmax [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j)
    (f : ι → ℝ) :
    Finset.univ.IsSimplexWeightOn (balancedSoftmax n f) :=
  ⟨fun i _ ↦ (balancedSoftmax_pos hn f i).le, sum_balancedSoftmax hn f⟩

/-- Logit-adjustment identity: multiplying each exponential $e^{f_i}$ by class frequency
$n_i > 0$ equals standard softmax applied to the log-frequency adjusted logits
$f_i + \log n_i$. -/
theorem balancedSoftmax_eq_softmax_add_log {n : ι → ℝ} (hn : ∀ j, 0 < n j) (f : ι → ℝ) :
    balancedSoftmax n f = Finset.univ.softmax (fun j ↦ f j + Real.log (n j)) := by
  ext i
  rw [balancedSoftmax_def, Finset.softmax_apply]
  have hterm : ∀ j, Real.exp (f j + Real.log (n j)) = n j * Real.exp (f j) := by
    intro j
    rw [Real.exp_add, Real.exp_log (hn j), mul_comm]
  simp_rw [hterm]

/-- Substituting the test-time softmax classifier $q_t(y_i \mid v) = \mathrm{softmax}(f)_i$ into
the Bayes re-balancing formula $n_i q_t(y_i \mid v) / \sum_j n_j q_t(y_j \mid v)$ yields
`balancedSoftmax n f i`. -/
theorem balancedSoftmax_of_test_softmax [Nonempty ι] (n : ι → ℝ) (f : ι → ℝ) (i : ι) :
    (n i * Finset.univ.softmax f i) / ∑ j : ι, n j * Finset.univ.softmax f j =
      balancedSoftmax n f i := by
  have hZ : 0 < ∑ k : ι, Real.exp (f k) := Finset.sum_exp_pos Finset.univ_nonempty f
  simp only [Finset.softmax_apply, balancedSoftmax_def, mul_div_assoc', ← Finset.sum_div]
  exact div_div_div_cancel_right₀ hZ.ne' _ _

/-- When all classes have equal positive sample counts $n_i = c$, `balancedSoftmax` reduces to
standard `Finset.softmax`. -/
theorem balancedSoftmax_const_counts {c : ℝ} (hc : 0 < c) (f : ι → ℝ) :
    balancedSoftmax (fun _ ↦ c) f = Finset.univ.softmax f := by
  ext i
  rw [balancedSoftmax_def, Finset.softmax_apply, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

end BayesRebalancing

section ClassWeights

variable {ι : Type*} [Fintype ι]

/-- Inverse-frequency class re-balancing weight
$w_i = K \cdot (1 / d_i)^m / \sum_{j=1}^K (1 / d_j)^m$. -/
@[expose] noncomputable def rebalanceWeight (d : ι → ℝ) (m : ℝ) (i : ι) : ℝ :=
  (Fintype.card ι : ℝ) * (1 / d i) ^ m / ∑ j : ι, (1 / d j) ^ m

/-- Definitional unfolding of `rebalanceWeight`. -/
lemma rebalanceWeight_def (d : ι → ℝ) (m : ℝ) (i : ι) :
    rebalanceWeight d m i =
      (Fintype.card ι : ℝ) * (1 / d i) ^ m / ∑ j : ι, (1 / d j) ^ m :=
  rfl

/-- When all class frequencies $d_j$ are strictly positive, `rebalanceWeight` is strictly
positive. -/
theorem rebalanceWeight_pos [Nonempty ι] {d : ι → ℝ} (hd : ∀ j, 0 < d j) (m : ℝ) (i : ι) :
    0 < rebalanceWeight d m i := by
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hpow : ∀ j, 0 < (1 / d j) ^ m := fun j ↦ Real.rpow_pos_of_pos (one_div_pos.2 (hd j)) m
  rw [rebalanceWeight_def]
  exact div_pos (mul_pos hK (hpow i)) (Finset.sum_pos (fun j _ ↦ hpow j) Finset.univ_nonempty)

/-- When all class frequencies $d_j$ are strictly positive, the re-balancing weights sum to the
number of classes $K = |\iota|$. -/
theorem sum_rebalanceWeight [Nonempty ι] {d : ι → ℝ} (hd : ∀ j, 0 < d j) (m : ℝ) :
    ∑ i : ι, rebalanceWeight d m i = (Fintype.card ι : ℝ) := by
  have hpow : ∀ j, 0 < (1 / d j) ^ m := fun j ↦ Real.rpow_pos_of_pos (one_div_pos.2 (hd j)) m
  have hdenom : 0 < ∑ j : ι, (1 / d j) ^ m :=
    Finset.sum_pos (fun j _ ↦ hpow j) Finset.univ_nonempty
  simp only [rebalanceWeight_def, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ hdenom.ne'

/-- When the weighting exponent $m = 0$, every class receives unit re-balancing weight $w_i = 1$.
-/
@[simp]
theorem rebalanceWeight_zero [Nonempty ι] (d : ι → ℝ) (i : ι) :
    rebalanceWeight d 0 i = 1 := by
  rw [rebalanceWeight_def]
  simp [Fintype.card_ne_zero]

/-- When all class frequencies are equal ($d_i = c > 0$), every class receives unit weight
$w_i = 1$. -/
theorem rebalanceWeight_const_freq [Nonempty ι] {c : ℝ} (hc : 0 < c) (m : ℝ) (i : ι) :
    rebalanceWeight (fun _ ↦ c) m i = 1 := by
  have hpow : 0 < (1 / c) ^ m := Real.rpow_pos_of_pos (one_div_pos.2 hc) m
  rw [rebalanceWeight_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hpow.ne')

end ClassWeights

end Papers.arxiv_2509_01804

end
