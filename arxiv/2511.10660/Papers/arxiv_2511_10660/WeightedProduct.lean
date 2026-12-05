module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihang Zhang, Muchen Li, Ziao Wang, Renjie Liao, and Lele Wang, "Test-Time Steering for Lossless
Text Compression via Weighted Product of Experts", arXiv:2511.10660 (v1),
https://arxiv.org/abs/2511.10660, in Findings of the Association for Computational Linguistics:
EMNLP 2025, pp. 2076-2088 (https://doi.org/10.18653/v1/2025.findings-emnlp.110). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Papers.arxiv_2511_10660.Defs

/-!
# Weighted Product of Experts Model and Proposition 1

This module formalizes the Weighted Product of Experts (wPoE) autoregressive compression model from
Section 5.1, together with Proposition 1 and its supporting multi-distribution and
two-distribution weighted geometric-mean partition inequalities (Lemma 1
`\label{lemma:proof_inequality}` and Lemma 2 `\label{lemma:proof_inequality_2distribution}`) from
Appendix A.2 of *Test-Time Steering for Lossless Text Compression via Weighted Product of Experts*
(Zhang et al., `arXiv:2511.10660v1`).

## Main declarations

* `Papers.arxiv_2511_10660.rpow_le_add_mul_sub`,
  `Papers.arxiv_2511_10660.rpow_one_sub_le_add_mul_sub`,
  `Papers.arxiv_2511_10660.rpow_mul_rpow_one_sub_le`, and
  `Papers.arxiv_2511_10660.rpow_mul_rpow_one_sub_eq_iff`: pointwise weighted AM-GM inequalities
  $t^w \le (1 - w) + w t$, $t^{1 - w} \le w + (1 - w) t$, and
  $x^w y^{1 - w} \le w x + (1 - w) y$ with exact equality conditions (Appendix A.2, Lemma 2 Step 1).
* `Papers.arxiv_2511_10660.twoDistPartition`,
  `Papers.arxiv_2511_10660.twoDistPartition_le_one`,
  `Papers.arxiv_2511_10660.twoDistPartition_eq_one_iff`, and
  `Papers.arxiv_2511_10660.twoCompositeDist`: the two-distribution weighted product partition
  sum $\sum_{j=1}^D p_j^w q_j^{1 - w} \le 1$, its equality characterization
  ($p = q$ or $w \in \{0, 1\}$), and the normalized composite distribution $r_j$ from Lemma 2, plus
  `Papers.arxiv_2511_10660.exists_two_probDist_twoDistPartition_eq_zero`.
* `Papers.arxiv_2511_10660.multiDistPartition`,
  `Papers.arxiv_2511_10660.multiDistPartition_le_one`,
  `Papers.arxiv_2511_10660.multiDistPartition_eq_one_iff`,
  `Papers.arxiv_2511_10660.multiDistPartition_eq_one_iff_of_pos`, and
  `Papers.arxiv_2511_10660.multiDistPartition_eq_one_of_all_eq_or_single`: the $K$-distribution
  weighted product partition sum $\sum_{j=1}^D \prod_{k=1}^K (p^{(k)}_j)^{w_k} \le 1$ and its
  sharp support-wise equality characterization from Lemma 1, plus
  `Papers.arxiv_2511_10660.exists_three_pos_probDist_multiDistPartition_eq_one`.
* `Papers.arxiv_2511_10660.wpoePartition`, `Papers.arxiv_2511_10660.wpoeCondProb`, and
  `Papers.arxiv_2511_10660.wpoeModel`: the step-wise normalization constant
  $Z(\boldsymbol{\theta}, w, i)$, conditional distribution
  $p_{\boldsymbol{\theta}, w}(x_i \mid x_{<i})$, and bundled autoregressive wPoE model
  (Section 5.1, Eq. (1) `\label{eq:wpoe}`).
* `Papers.arxiv_2511_10660.crossEntropy_wpoeModel_eq`,
  `Papers.arxiv_2511_10660.crossEntropy_wpoeModel_le_weighted_sum`,
  `Papers.arxiv_2511_10660.crossEntropy_wpoeModel_lt_weighted_sum_of_ne`,
  `Papers.arxiv_2511_10660.sInf_crossEntropy_wpoeModel_le_expert`,
  `Papers.arxiv_2511_10660.sInf_crossEntropy_wpoeModel_le_min_expert`, and
  `Papers.arxiv_2511_10660.exists_multiDistPartition_gt_one_of_sum_lt_one`: Appendix A.2 Eq. (6),
  Proposition 1, and necessity of
  $\sum_k \alpha_k = 1$.

## Source correspondence

* Section 5.1, Eq. (1): `wpoePartition`, `wpoeCondProb`, `wpoeModel`.
* Section 5.1, Proposition 1 and Appendix A.2,
  Eq. (6)–(8): `crossEntropy_wpoeModel_eq`, `crossEntropy_wpoeModel_le_weighted_sum`,
  `bddBelow_image_crossEntropy_wpoeModel`, `sInf_crossEntropy_wpoeModel_le_expert`,
  `sInf_crossEntropy_wpoeModel_le_min_expert`.
* Section 5.1 (remark on $\sum_{k=1}^K \alpha_k < 1$):
  `exists_multiDistPartition_gt_one_of_sum_lt_one`.
* Appendix A.2, Lemma 1: `multiDistPartition`,
  `multiDistPartition_le_one`, `multiDistPartition_eq_one_iff`,
  `multiDistPartition_eq_one_iff_of_pos`, `multiDistPartition_eq_one_of_all_eq_or_single`.
* Appendix A.2, Lemma 2:
  `rpow_le_add_mul_sub`, `rpow_one_sub_le_add_mul_sub`, `rpow_mul_rpow_one_sub_le`,
  `rpow_mul_rpow_one_sub_eq_iff`, `twoDistPartition`, `twoDistPartition_le_one`,
  `twoDistPartition_eq_one_iff`, `twoDistPartition_lt_one_iff`, `twoCompositeDist`.

## Formalization Notes

* **Appendix A.2, Lemma 1 equality condition on the simplex boundary (`section/9_appendix.tex`,
  lines 66–79, 83–84, 227–232)**: for $K \ge 3$ with some boundary weights $w_k = 0$ while two or
  more weights lie in $(0, 1)$, equality holds iff all positively weighted experts agree
  (`multiDistPartition_eq_one_iff`, witnessed by
  `exists_three_pos_probDist_multiDistPartition_eq_one`).
* **Appendix A.2, Proof of Lemma 2 Step 1 (`section/9_appendix.tex`, lines 118–132)**: $t = y / x$
  yields $t^{1 - \alpha} \le \alpha + (1 - \alpha) t$ rather than
  $t^\alpha \le \alpha + (1 - \alpha) t$ (`rpow_one_sub_le_add_mul_sub`,
  `exists_rpow_gt_add_mul_sub`).
* **Appendix A.2, Inductive step of Lemma 1 (`section/9_appendix.tex`, lines 179–192)**: for general
  disjoint-support distributions $p^{(1)}, p^{(2)}$, the composite denominator
  `twoDistPartition p q w` can equal $0$ (`exists_two_probDist_twoDistPartition_eq_zero`), though
  it is strictly positive for strictly positive distributions (`twoDistPartition_pos`).
-/

public section

namespace Papers.arxiv_2511_10660

/-! ### Pointwise Weighted Geometric-Arithmetic Mean Inequalities -/

section PointwiseAMGM

/-- **Pointwise two-term weighted AM-GM inequality** (Appendix A.2, Proof of Lemma 2 Step 1):
for any $x, y \ge 0$ and weight $w \in [0, 1]$, $x^w y^{1 - w} \le w x + (1 - w) y$. -/
theorem rpow_mul_rpow_one_sub_le {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    x ^ w * y ^ (1 - w) ≤ w * x + (1 - w) * y :=
  Real.geom_mean_le_arith_mean2_weighted hw.1 (sub_nonneg.mpr hw.2) hx hy (add_sub_cancel w 1)

/-- **Equality condition for the pointwise two-term weighted AM-GM inequality** (Appendix A.2,
Proof of Lemma 2 Step 3): for $x, y \ge 0$ and $w \in [0, 1]$,
$x^w y^{1 - w} = w x + (1 - w) y$ holds if and only if $x = y$, $w = 0$, or $w = 1$. -/
theorem rpow_mul_rpow_one_sub_eq_iff {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    x ^ w * y ^ (1 - w) = w * x + (1 - w) * y ↔ x = y ∨ w = 0 ∨ w = 1 := by
  rw [Real.geom_mean_eq_arith_mean2_weighted_iff_of_nonneg hw.1 (sub_nonneg.mpr hw.2) hx hy
    (add_sub_cancel w 1)]
  rw [sub_eq_zero, @eq_comm ℝ 1 w]
  tauto

/-- **Single-variable weighted power inequality** (Appendix A.2, Proof of Lemma 2 Step 1, corrected
exponent for $t = x / y$): for $t \ge 0$ and $w \in [0, 1]$, $t^w \le (1 - w) + w t$. -/
theorem rpow_le_add_mul_sub {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    t ^ w ≤ (1 - w) + w * t := by
  have h := rpow_mul_rpow_one_sub_le ht zero_le_one hw
  rw [Real.one_rpow, mul_one, mul_one, add_comm] at h
  exact h

/-- **Equality condition for the single-variable weighted power inequality**: for $t \ge 0$ and
$w \in [0, 1]$, $t^w = (1 - w) + w t$ if and only if $t = 1$, $w = 0$, or $w = 1$. -/
theorem rpow_eq_add_mul_sub_iff {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    t ^ w = (1 - w) + w * t ↔ t = 1 ∨ w = 0 ∨ w = 1 := by
  have h := rpow_mul_rpow_one_sub_eq_iff ht zero_le_one hw
  rw [Real.one_rpow, mul_one, mul_one, add_comm] at h
  exact h

/-- **Single-variable weighted power inequality for $t = y / x$** (Appendix A.2, Proof of Lemma 2
Step 1): for $t \ge 0$ and $w \in [0, 1]$, $t^{1 - w} \le w + (1 - w) t$. -/
theorem rpow_one_sub_le_add_mul_sub {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    t ^ (1 - w) ≤ w + (1 - w) * t := by
  have h := rpow_mul_rpow_one_sub_le zero_le_one ht hw
  simpa using h

/-- **Equality condition for the $t = y / x$ single-variable power inequality**: for $t \ge 0$ and
$w \in [0, 1]$, $t^{1 - w} = w + (1 - w) t$ if and only if $t = 1$, $w = 0$, or $w = 1$. -/
theorem rpow_one_sub_eq_add_mul_sub_iff {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    t ^ (1 - w) = w + (1 - w) * t ↔ t = 1 ∨ w = 0 ∨ w = 1 := by
  have h := rpow_mul_rpow_one_sub_eq_iff zero_le_one ht hw
  simpa [@eq_comm ℝ 1 t] using h

/-- Counterexample witnessing the exponent typo in Appendix A.2, Proof of Lemma 2 Step 1
(`section/9_appendix.tex`, line 130): for $t = 4 > 0$ and $w = 3/4 \in (0, 1)$,
$w + (1 - w) t = 7/4 < 2 \le t^w$. -/
theorem exists_rpow_gt_add_mul_sub :
    ∃ t w : ℝ, 0 < t ∧ w ∈ Set.Ioo (0 : ℝ) 1 ∧ w + (1 - w) * t < t ^ w := by
  refine ⟨4, 3 / 4, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h1 : (3 / 4 : ℝ) + (1 - 3 / 4) * 4 < 2 := by norm_num
  have h2 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  linarith

end PointwiseAMGM

/-! ### Lemma 2: Two-Distribution Weighted Product Inequality -/

section TwoDistributions

variable {α : Type*} [Fintype α]

/-- The two-distribution weighted product partition sum
$\sum_{j \in \alpha} p(j)^w q(j)^{1 - w}$ from Lemma 2. -/
noncomputable def twoDistPartition (p q : α → ℝ) (w : ℝ) : ℝ :=
  ∑ j : α, (p j) ^ w * (q j) ^ (1 - w)

theorem twoDistPartition_def (p q : α → ℝ) (w : ℝ) :
    twoDistPartition p q w = ∑ j : α, (p j) ^ w * (q j) ^ (1 - w) := by
  rfl

/-- The two-distribution partition sum of non-negative functions is non-negative. -/
theorem twoDistPartition_nonneg {p q : α → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (w : ℝ) :
    0 ≤ twoDistPartition p q w := by
  rw [twoDistPartition_def]
  exact Finset.sum_nonneg (fun j _ ↦
    mul_nonneg (Real.rpow_nonneg (hp j) w) (Real.rpow_nonneg (hq j) (1 - w)))

/-- For strictly positive probability distributions $p$ and $q$, the two-distribution partition
sum is strictly positive for every weight $w \in \mathbb{R}$. -/
theorem twoDistPartition_pos {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) (w : ℝ) :
    0 < twoDistPartition p q w := by
  have : Nonempty α := hp.nonempty
  rw [twoDistPartition_def]
  exact Finset.sum_pos
    (fun j _ ↦ mul_pos
      (Real.rpow_pos_of_pos (hp_pos j) w) (Real.rpow_pos_of_pos (hq_pos j) (1 - w)))
    Finset.univ_nonempty

/-- At weight $w = 0$, the two-distribution partition sum equals $1$. -/
theorem twoDistPartition_zero {p q : α → ℝ} (hq : ProbabilityTheory.IsProbDist q) :
    twoDistPartition p q 0 = 1 := by
  rw [twoDistPartition_def]
  simp [hq.sum_eq_one]

/-- At weight $w = 1$, the two-distribution partition sum equals $1$. -/
theorem twoDistPartition_one {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    twoDistPartition p q 1 = 1 := by
  rw [twoDistPartition_def]
  simp [hp.sum_eq_one]

/-- When $p = q$ is a probability distribution and $w \in [0, 1]$, `twoDistPartition p p w = 1`. -/
theorem twoDistPartition_self {p : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    twoDistPartition p p w = 1 := by
  rw [twoDistPartition_def]
  have hterm : ∀ j : α, (p j) ^ w * (p j) ^ (1 - w) = p j := by
    intro j
    have heq := (rpow_mul_rpow_one_sub_eq_iff (hp.nonneg j) (hp.nonneg j) hw).mpr (Or.inl rfl)
    linarith
  simp_rw [hterm]
  exact hp.sum_eq_one

/-- **Lemma 2: Two-Distribution Weighted Product
Inequality** (Appendix A.2): for any two probability distributions $p, q$ and weight
$w \in [0, 1]$, $\sum_{j \in \alpha} p(j)^w q(j)^{1 - w} \le 1$. -/
theorem twoDistPartition_le_one {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    twoDistPartition p q w ≤ 1 := by
  rw [twoDistPartition_def]
  calc
    ∑ j : α, (p j) ^ w * (q j) ^ (1 - w)
      ≤ ∑ j : α, (w * p j + (1 - w) * q j) :=
        Finset.sum_le_sum (fun j _ ↦
          rpow_mul_rpow_one_sub_le (hp.nonneg j) (hq.nonneg j) hw)
    _ = w * (∑ j : α, p j) + (1 - w) * (∑ j : α, q j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by
        rw [hp.sum_eq_one, hq.sum_eq_one]
        ring

/-- **Lemma 2: Equality Characterization**
(Appendix A.2): for probability distributions $p, q$ and $w \in [0, 1]$,
$\sum_{j \in \alpha} p(j)^w q(j)^{1 - w} = 1$ if and only if $p = q$, $w = 0$, or $w = 1$. -/
theorem twoDistPartition_eq_one_iff {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    twoDistPartition p q w = 1 ↔ p = q ∨ w = 0 ∨ w = 1 := by
  constructor
  · intro heq
    have hrhs : ∑ j : α, (w * p j + (1 - w) * q j) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hp.sum_eq_one, hq.sum_eq_one]
      ring
    have hsum_eq :
        ∑ j : α, (p j) ^ w * (q j) ^ (1 - w) = ∑ j : α, (w * p j + (1 - w) * q j) := by
      rw [← twoDistPartition_def, heq, hrhs]
    have hpt := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦
      rpow_mul_rpow_one_sub_le (hp.nonneg j) (hq.nonneg j) hw)).mp hsum_eq
    by_cases hw0 : w = 0
    · exact Or.inr (Or.inl hw0)
    · by_cases hw1 : w = 1
      · exact Or.inr (Or.inr hw1)
      · refine Or.inl (funext fun j ↦ ?_)
        have hj := (rpow_mul_rpow_one_sub_eq_iff (hp.nonneg j) (hq.nonneg j) hw).mp
          (hpt j (Finset.mem_univ j))
        rcases hj with hjpq | rfl | rfl
        · exact hjpq
        · exact (hw0 rfl).elim
        · exact (hw1 rfl).elim
  · rintro (rfl | rfl | rfl)
    · exact twoDistPartition_self hp hw
    · exact twoDistPartition_zero hq
    · exact twoDistPartition_one hp

/-- **Strict Inequality in Lemma 2**: for probability distributions $p, q$ and $w \in [0, 1]$,
$\sum_{j \in \alpha} p(j)^w q(j)^{1 - w} < 1$ if and only if $p \ne q$ and $w \notin \{0, 1\}$. -/
theorem twoDistPartition_lt_one_iff {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    twoDistPartition p q w < 1 ↔ p ≠ q ∧ w ≠ 0 ∧ w ≠ 1 := by
  rw [(twoDistPartition_le_one hp hq hw).lt_iff_ne, ne_eq,
    twoDistPartition_eq_one_iff hp hq hw]
  tauto

/-- Counterexample showing that for general disjoint-support probability distributions,
`twoDistPartition p q w` can equal $0$ (Appendix A.2, Proof of Lemma 1, line 179). -/
theorem exists_two_probDist_twoDistPartition_eq_zero :
    ∃ (p q : Fin 2 → ℝ) (w : ℝ),
      ProbabilityTheory.IsProbDist p ∧
      ProbabilityTheory.IsProbDist q ∧
      w ∈ Set.Ioo (0 : ℝ) 1 ∧
      twoDistPartition p q w = 0 := by
  refine ⟨![1, 0], ![0, 1], 1 / 2, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · refine ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩
  · refine ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩
  · rw [twoDistPartition_def, Fin.sum_univ_two]
    norm_num

/-- The normalized composite distribution
$r_j = p(j)^w q(j)^{1 - w} / \sum_{i \in \alpha} p(i)^w q(i)^{1 - w}$ from the inductive step of
the proof of Lemma 1 (Appendix A.2, lines 180–193). -/
noncomputable def twoCompositeDist (p q : α → ℝ) (w : ℝ) (j : α) : ℝ :=
  ((p j) ^ w * (q j) ^ (1 - w)) / twoDistPartition p q w

theorem twoCompositeDist_def (p q : α → ℝ) (w : ℝ) (j : α) :
    twoCompositeDist p q w j = ((p j) ^ w * (q j) ^ (1 - w)) / twoDistPartition p q w := by
  rfl

/-- For strictly positive probability distributions $p$ and $q$, `twoCompositeDist p q w` is a
strictly positive probability distribution. -/
theorem twoCompositeDist_pos {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) (w : ℝ) (j : α) :
    0 < twoCompositeDist p q w j := by
  rw [twoCompositeDist_def]
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (hp_pos j) w) (Real.rpow_pos_of_pos (hq_pos j) (1 - w)))
    (twoDistPartition_pos hp hp_pos hq_pos w)

/-- For strictly positive probability distributions $p$ and $q$, `twoCompositeDist p q w` is a
probability distribution. -/
theorem isProbDist_twoCompositeDist {p q : α → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) (w : ℝ) :
    ProbabilityTheory.IsProbDist (twoCompositeDist p q w) := by
  have hZ := twoDistPartition_pos hp hp_pos hq_pos w
  refine ⟨fun j ↦ (twoCompositeDist_pos hp hp_pos hq_pos w j).le, ?_⟩
  simp_rw [twoCompositeDist_def, ← Finset.sum_div]
  exact div_self hZ.ne'

end TwoDistributions

/-! ### Lemma 1: Multi-Distribution Weighted Product Inequality -/

section MultiDistributions

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- The $K$-distribution weighted product partition sum
$\sum_{j \in \alpha} \prod_{k \in \iota} p_k(j)^{w_k}$ from Lemma 1. -/
noncomputable def multiDistPartition (p : ι → α → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ j : α, ∏ k : ι, (p k j) ^ (w k)

theorem multiDistPartition_def (p : ι → α → ℝ) (w : ι → ℝ) :
    multiDistPartition p w = ∑ j : α, ∏ k : ι, (p k j) ^ (w k) := by
  rfl

/-- The multi-distribution partition sum of non-negative functions is non-negative. -/
theorem multiDistPartition_nonneg {p : ι → α → ℝ} (hp : ∀ k j, 0 ≤ p k j) (w : ι → ℝ) :
    0 ≤ multiDistPartition p w := by
  rw [multiDistPartition_def]
  exact Finset.sum_nonneg (fun j _ ↦
    Finset.prod_nonneg (fun k _ ↦ Real.rpow_nonneg (hp k j) (w k)))

/-- On a nonempty alphabet $\alpha$, the multi-distribution partition sum of strictly positive
distributions is strictly positive for any weight vector $w$. -/
theorem multiDistPartition_pos [Nonempty α] {p : ι → α → ℝ}
    (hp_pos : ∀ k j, 0 < p k j) (w : ι → ℝ) :
    0 < multiDistPartition p w := by
  rw [multiDistPartition_def]
  exact Finset.sum_pos
    (fun j _ ↦ Finset.prod_pos (fun k _ ↦ Real.rpow_pos_of_pos (hp_pos k j) (w k)))
    Finset.univ_nonempty

/-- At a one-hot basis weight vector `Pi.single k₀ 1`, the multi-distribution partition sum equals
$1$ whenever expert $k_0$ is a probability distribution. -/
theorem multiDistPartition_pi_single [DecidableEq ι] {p : ι → α → ℝ} (k₀ : ι)
    (hp : ProbabilityTheory.IsProbDist (p k₀)) :
    multiDistPartition p (Pi.single k₀ (1 : ℝ)) = 1 := by
  rw [multiDistPartition_def]
  have hprod :
      ∀ j : α, (∏ k : ι, (p k j) ^ (Pi.single (M := fun _ ↦ ℝ) k₀ 1 k)) = p k₀ j := by
    intro j
    rw [Finset.prod_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hk₀
      exact (hk₀ (Finset.mem_univ k₀)).elim
  simp_rw [hprod]
  exact hp.sum_eq_one

/-- For two distributions on $\mathrm{Fin}\,2$ with weights `ProbabilityTheory.binaryPrior w`,
`multiDistPartition` reduces to `twoDistPartition`. -/
theorem multiDistPartition_fin_two (p q : α → ℝ) (w : ℝ) :
    multiDistPartition ![p, q] (ProbabilityTheory.binaryPrior w) = twoDistPartition p q w := by
  rw [multiDistPartition_def, twoDistPartition_def]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp [Fin.prod_univ_two, ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one]

/-- **Lemma 1: Multi-Distribution Weighted Product Inequality**
(Appendix A.2): for any family of $K$ probability distributions $p_k$ and any simplex weight vector
$w$, $\sum_{j \in \alpha} \prod_{k \in \iota} p_k(j)^{w_k} \le 1$. -/
theorem multiDistPartition_le_one {p : ι → α → ℝ} (hp : ∀ k, ProbabilityTheory.IsProbDist (p k))
    {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    multiDistPartition p w ≤ 1 := by
  rw [multiDistPartition_def]
  calc
    ∑ j : α, ∏ k : ι, (p k j) ^ (w k)
      ≤ ∑ j : α, ∑ k : ι, w k * p k j :=
        Finset.sum_le_sum (fun j _ ↦
          Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun k ↦ p k j)
            (fun k _ ↦ hw.nonneg k) hw.sum_eq_one (fun k _ ↦ (hp k).nonneg j))
    _ = ∑ k : ι, w k * (∑ j : α, p k j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [← Finset.mul_sum]
    _ = 1 := by
        simp_rw [(hp _).sum_eq_one, mul_one]
        exact hw.sum_eq_one

/-- **Lemma 1: Sharp Equality Characterization**
(Appendix A.2, corrected for boundary simplex weights): for probability distributions $p_k$ and
simplex weights $w$, $\sum_{j \in \alpha} \prod_{k \in \iota} p_k(j)^{w_k} = 1$ holds if and only
if all experts with strictly positive weight agree ($w_{k_1} > 0 \land w_{k_2} > 0 \implies
p_{k_1} = p_{k_2}$). -/
theorem multiDistPartition_eq_one_iff {p : ι → α → ℝ}
    (hp : ∀ k, ProbabilityTheory.IsProbDist (p k)) {w : ι → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) :
    multiDistPartition p w = 1 ↔ ∀ k₁ k₂ : ι, 0 < w k₁ → 0 < w k₂ → p k₁ = p k₂ := by
  have hrhs : ∑ j : α, ∑ k : ι, w k * p k j = 1 := by
    rw [Finset.sum_comm]
    have hsum : ∀ k : ι, (∑ j : α, w k * p k j) = w k := by
      intro k
      rw [← Finset.mul_sum, (hp k).sum_eq_one, mul_one]
    simp_rw [hsum]
    exact hw.sum_eq_one
  rw [multiDistPartition_def, ← hrhs]
  rw [Finset.sum_eq_sum_iff_of_le (fun j _ ↦
    Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun k ↦ p k j)
      (fun k _ ↦ hw.nonneg k) hw.sum_eq_one (fun k _ ↦ (hp k).nonneg j))]
  have hpt :
      (∀ j ∈ (Finset.univ : Finset α),
        ∏ k : ι, (p k j) ^ (w k) = ∑ k : ι, w k * p k j) ↔
      (∀ j : α, ∀ k₁ k₂ : ι, 0 < w k₁ → 0 < w k₂ → p k₁ j = p k₂ j) := by
    refine ⟨fun h j k₁ k₂ hk₁ hk₂ ↦ ?_, fun h j _ ↦ ?_⟩
    · have hj := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg Finset.univ w
        (fun k ↦ p k j) (fun k _ ↦ hw.nonneg k) hw.sum_eq_one
        (fun k _ ↦ (hp k).nonneg j)).mp (h j (Finset.mem_univ j))
      exact hj k₁ (Finset.mem_univ k₁) hk₁.ne' k₂ (Finset.mem_univ k₂) hk₂.ne'
    · refine (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg Finset.univ w
        (fun k ↦ p k j) (fun k _ ↦ hw.nonneg k) hw.sum_eq_one
        (fun k _ ↦ (hp k).nonneg j)).mpr (fun k₁ _ hk₁ k₂ _ hk₂ ↦ ?_)
      exact h j k₁ k₂ (lt_of_le_of_ne (hw.nonneg k₁) (Ne.symm hk₁))
        (lt_of_le_of_ne (hw.nonneg k₂) (Ne.symm hk₂))
  rw [hpt]
  exact ⟨fun h k₁ k₂ hk₁ hk₂ ↦ funext (fun j ↦ h j k₁ k₂ hk₁ hk₂),
    fun h j k₁ k₂ hk₁ hk₂ ↦ congrFun (h k₁ k₂ hk₁ hk₂) j⟩

/-- **Interior Simplex Equality Characterization in Lemma 1**: when all expert weights are
strictly positive ($w_k > 0$), $\sum_{j \in \alpha} \prod_{k \in \iota} p_k(j)^{w_k} = 1$ holds
if and only if all expert distributions are identical ($p_{k_1} = p_{k_2}$). -/
theorem multiDistPartition_eq_one_iff_of_pos {p : ι → α → ℝ}
    (hp : ∀ k, ProbabilityTheory.IsProbDist (p k)) {w : ι → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) (hw_pos : ∀ k, 0 < w k) :
    multiDistPartition p w = 1 ↔ ∀ k₁ k₂ : ι, p k₁ = p k₂ := by
  rw [multiDistPartition_eq_one_iff hp hw]
  exact ⟨fun h k₁ k₂ ↦ h k₁ k₂ (hw_pos k₁) (hw_pos k₂), fun h k₁ k₂ _ _ ↦ h k₁ k₂⟩

/-- **Paper's Sufficiency Condition in Lemma 1**: if all expert distributions are identical or a
single expert carries weight $1$, then
$\sum_{j \in \alpha} \prod_{k \in \iota} p_k(j)^{w_k} = 1$. -/
theorem multiDistPartition_eq_one_of_all_eq_or_single {p : ι → α → ℝ}
    (hp : ∀ k, ProbabilityTheory.IsProbDist (p k)) {w : ι → ℝ}
    (hw : ProbabilityTheory.IsProbDist w)
    (h : (∀ k₁ k₂ : ι, p k₁ = p k₂) ∨ (∃ k₀ : ι, w k₀ = 1)) :
    multiDistPartition p w = 1 := by
  rw [multiDistPartition_eq_one_iff hp hw]
  rcases h with hall | ⟨k₀, hk₀⟩
  · intro k₁ k₂ _ _
    exact hall k₁ k₂
  · intro k₁ k₂ hk₁ hk₂
    have hk₁_eq : k₁ = k₀ := by
      by_contra hne
      have hzero := eq_zero_of_isProbDist_of_eq_one hw hk₀ hne
      linarith
    have hk₂_eq : k₂ = k₀ := by
      by_contra hne
      have hzero := eq_zero_of_isProbDist_of_eq_one hw hk₀ hne
      linarith
    rw [hk₁_eq, hk₂_eq]

/-- **Boundary Counterexample to the Necessity Direction of Lemma 1 as Stated in the Paper**:
there exist $K = 3$ strictly positive probability distributions $p_0 = p_1 = (1/2, 1/2)$ and
$p_2 = (1/4, 3/4)$ on $\mathrm{Fin}\,2$ and simplex weights $w = (1/2, 1/2, 0)$ such that
`multiDistPartition p w = 1`, yet neither $p_{k_1} = p_{k_2}$ for all $k_1, k_2$ nor $w_{k_0} = 1$
for any $k_0$. -/
theorem exists_three_pos_probDist_multiDistPartition_eq_one :
    ∃ (p : Fin 3 → Fin 2 → ℝ) (w : Fin 3 → ℝ),
      (∀ k, ProbabilityTheory.IsProbDist (p k)) ∧
      (∀ k j, 0 < p k j) ∧
      ProbabilityTheory.IsProbDist w ∧
      multiDistPartition p w = 1 ∧
      ¬ (∀ k₁ k₂ : Fin 3, p k₁ = p k₂) ∧
      ¬ (∃ k₀ : Fin 3, w k₀ = 1) := by
  let p : Fin 3 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2], ![1 / 4, 3 / 4]]
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hp_pos : ∀ k j, 0 < p k j := by
    intro k j
    fin_cases k <;> fin_cases j <;> norm_num [p]
  have hp : ∀ k : Fin 3, ProbabilityTheory.IsProbDist (p k) := by
    intro k
    refine ⟨fun j ↦ (hp_pos k j).le, ?_⟩
    fin_cases k <;> (simp [Fin.sum_univ_two, p]; norm_num)
  have hw : ProbabilityTheory.IsProbDist w := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [w], ?_⟩
    simp [Fin.sum_univ_three, w]; norm_num
  refine ⟨p, w, hp, hp_pos, hw, ?_, ?_, ?_⟩
  · rw [multiDistPartition_eq_one_iff hp hw]
    intro k₁ k₂ hk₁ hk₂
    fin_cases k₁ <;> fin_cases k₂ <;> first
      | rfl
      | (exfalso; revert hk₁ hk₂; norm_num [w])
  · intro hall
    have h02 := congrFun (hall 0 2) 0
    norm_num [p] at h02
  · rintro ⟨k₀, hk₀⟩
    fin_cases k₀ <;> norm_num [w] at hk₀

end MultiDistributions

/-! ### Weighted Product of Experts (wPoE) Model & Proposition 1 -/

section WPoEModel

variable {ι α : Type*} [Fintype ι] [Fintype α] {n : ℕ}

/-- The step-wise normalization constant (partition function)
$Z(\boldsymbol{\theta}, w, i) = \sum_{a \in \alpha} \prod_{k \in \iota}
p_{\theta_k}(X_i = a \mid x_{<i})^{w_k}$ of the Weighted Product of Experts model at step $i$ and
prefix $x_{<i}$ (Section 5.1, Eq. (1) `\label{eq:wpoe}` and Appendix A.2). -/
noncomputable def wpoePartition (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) : ℝ :=
  multiDistPartition (fun k ↦ (θ k).condProb i prefixSeq) w

theorem wpoePartition_def (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    wpoePartition θ w i prefixSeq =
      multiDistPartition (fun k ↦ (θ k).condProb i prefixSeq) w := by
  rfl

/-- On a nonempty vocabulary $\alpha$, `wpoePartition θ w i prefixSeq` is strictly positive. -/
theorem wpoePartition_pos [Nonempty α] (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    0 < wpoePartition θ w i prefixSeq :=
  multiDistPartition_pos (fun k a ↦ (θ k).condProb_pos i prefixSeq a) w

/-- On a nonempty vocabulary $\alpha$, `wpoePartition θ w i prefixSeq` is non-zero. -/
theorem wpoePartition_ne_zero [Nonempty α] (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    wpoePartition θ w i prefixSeq ≠ 0 :=
  (wpoePartition_pos θ w i prefixSeq).ne'

/-- For any simplex weight vector $w$, the wPoE normalization constant satisfies
$Z(\boldsymbol{\theta}, w, i) \le 1$ (Appendix A.2, Eq. (7)). -/
theorem wpoePartition_le_one (θ : ι → AutoregressiveModel α n)
    {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w) (i : Fin n) (prefixSeq : Fin i.val → α) :
    wpoePartition θ w i prefixSeq ≤ 1 :=
  multiDistPartition_le_one (fun k ↦ (θ k).isProbDist_condProb i prefixSeq) hw

/-- For any simplex weight vector $w$ on a nonempty vocabulary $\alpha$,
$\log Z(\boldsymbol{\theta}, w, i) \le 0$. -/
theorem log_wpoePartition_le_zero [Nonempty α] (θ : ι → AutoregressiveModel α n)
    {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w) (i : Fin n) (prefixSeq : Fin i.val → α) :
    Real.log (wpoePartition θ w i prefixSeq) ≤ 0 :=
  Real.log_nonpos (wpoePartition_pos θ w i prefixSeq).le (wpoePartition_le_one θ hw i prefixSeq)

/-- For any simplex weight vector $w$, $Z(\boldsymbol{\theta}, w, i) = 1$ if and only if all
positively weighted experts have identical conditional distributions at $(i, x_{<i})$. -/
theorem wpoePartition_eq_one_iff (θ : ι → AutoregressiveModel α n)
    {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w) (i : Fin n) (prefixSeq : Fin i.val → α) :
    wpoePartition θ w i prefixSeq = 1 ↔
      ∀ k₁ k₂ : ι, 0 < w k₁ → 0 < w k₂ →
        (θ k₁).condProb i prefixSeq = (θ k₂).condProb i prefixSeq :=
  multiDistPartition_eq_one_iff (fun k ↦ (θ k).isProbDist_condProb i prefixSeq) hw

/-- On a nonempty vocabulary $\alpha$ with simplex weights $w$,
$\log Z(\boldsymbol{\theta}, w, i) = 0$ if and only if all positively weighted experts have
identical conditional distributions at $(i, x_{<i})$. -/
theorem log_wpoePartition_eq_zero_iff [Nonempty α] (θ : ι → AutoregressiveModel α n)
    {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w) (i : Fin n) (prefixSeq : Fin i.val → α) :
    Real.log (wpoePartition θ w i prefixSeq) = 0 ↔
      ∀ k₁ k₂ : ι, 0 < w k₁ → 0 < w k₂ →
        (θ k₁).condProb i prefixSeq = (θ k₂).condProb i prefixSeq := by
  have hlog :
      Real.log (wpoePartition θ w i prefixSeq) = 0 ↔ wpoePartition θ w i prefixSeq = 1 := by
    rw [← Real.log_one]
    exact Real.log_injOn_pos.eq_iff (wpoePartition_pos θ w i prefixSeq) zero_lt_one
  rw [hlog]
  exact wpoePartition_eq_one_iff θ hw i prefixSeq

/-- At a one-hot basis weight vector `Pi.single k₀ 1`, the wPoE partition function equals $1$. -/
@[simp, grind =]
theorem wpoePartition_pi_single [DecidableEq ι] (θ : ι → AutoregressiveModel α n) (k₀ : ι)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    wpoePartition θ (Pi.single k₀ (1 : ℝ)) i prefixSeq = 1 :=
  multiDistPartition_pi_single k₀ ((θ k₀).isProbDist_condProb i prefixSeq)

/-- The conditional next-token probability distribution
$p_{\boldsymbol{\theta}, w}(X_i = a \mid X_{<i} = x_{<i}) = \frac{1}{Z(\boldsymbol{\theta}, w, i)}
\prod_{k \in \iota} p_{\theta_k}(X_i = a \mid x_{<i})^{w_k}$ of the Weighted Product of Experts
model (Section 5.1, Eq. (1) `\label{eq:wpoe}`). -/
noncomputable def wpoeCondProb (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) : ℝ :=
  (∏ k : ι, ((θ k).condProb i prefixSeq a) ^ (w k)) / wpoePartition θ w i prefixSeq

theorem wpoeCondProb_def (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    wpoeCondProb θ w i prefixSeq a =
      (∏ k : ι, ((θ k).condProb i prefixSeq a) ^ (w k)) / wpoePartition θ w i prefixSeq := by
  rfl

/-- On a nonempty vocabulary $\alpha$, every conditional token probability of the wPoE model is
strictly positive. -/
theorem wpoeCondProb_pos [Nonempty α] (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    0 < wpoeCondProb θ w i prefixSeq a := by
  rw [wpoeCondProb_def]
  exact div_pos
    (Finset.prod_pos (fun k _ ↦ Real.rpow_pos_of_pos ((θ k).condProb_pos i prefixSeq a) (w k)))
    (wpoePartition_pos θ w i prefixSeq)

/-- On a nonempty vocabulary $\alpha$, the conditional token probabilities of the wPoE model sum
to $1$ at every step $i$ and prefix $x_{<i}$. -/
theorem sum_wpoeCondProb_eq_one [Nonempty α] (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    ∑ a : α, wpoeCondProb θ w i prefixSeq a = 1 := by
  simp_rw [wpoeCondProb_def, ← Finset.sum_div]
  exact div_self (wpoePartition_ne_zero θ w i prefixSeq)

/-- The bundled Weighted Product of Experts autoregressive sequence model
$p_{\boldsymbol{\theta}, w}$ over a nonempty finite vocabulary $\alpha$ of horizon $n$
(Section 5.1, Eq. (1) `\label{eq:wpoe}`). -/
noncomputable def wpoeModel [Nonempty α] (θ : ι → AutoregressiveModel α n) (w : ι → ℝ) :
    AutoregressiveModel α n where
  condProb := wpoeCondProb θ w
  condProb_pos := wpoeCondProb_pos θ w
  sum_condProb := sum_wpoeCondProb_eq_one θ w

@[simp, grind =]
theorem wpoeModel_condProb [Nonempty α] (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (wpoeModel θ w).condProb i prefixSeq a = wpoeCondProb θ w i prefixSeq a := by
  rfl

/-- At a one-hot basis weight vector `Pi.single k₀ 1`, the wPoE autoregressive model recovers the
single expert model $\theta_{k_0}$. -/
@[simp]
theorem wpoeModel_pi_single [Nonempty α] [DecidableEq ι]
    (θ : ι → AutoregressiveModel α n) (k₀ : ι) :
    wpoeModel θ (Pi.single k₀ (1 : ℝ)) = θ k₀ := by
  ext i prefixSeq a
  rw [wpoeModel_condProb, wpoeCondProb_def, wpoePartition_pi_single, div_one]
  rw [Finset.prod_eq_single k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hk₀
    exact (hk₀ (Finset.mem_univ k₀)).elim

/-- **Log-Conditional Probability Expansion of wPoE**: the log conditional probability of token $a$
under the wPoE model decomposes into the weighted sum of expert log conditional probabilities minus
$\log Z(\boldsymbol{\theta}, w, i)$. -/
theorem log_wpoeCondProb_eq [Nonempty α] (θ : ι → AutoregressiveModel α n) (w : ι → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    Real.log (wpoeCondProb θ w i prefixSeq a) =
      (∑ k : ι, w k * Real.log ((θ k).condProb i prefixSeq a)) -
        Real.log (wpoePartition θ w i prefixSeq) := by
  rw [wpoeCondProb_def]
  have hprod_ne : (∏ k : ι, ((θ k).condProb i prefixSeq a) ^ (w k)) ≠ 0 :=
    (Finset.prod_pos (fun k _ ↦
      Real.rpow_pos_of_pos ((θ k).condProb_pos i prefixSeq a) (w k))).ne'
  rw [Real.log_div hprod_ne (wpoePartition_ne_zero θ w i prefixSeq)]
  congr 1
  rw [Real.log_prod (fun k _ ↦
    (Real.rpow_pos_of_pos ((θ k).condProb_pos i prefixSeq a) (w k)).ne')]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Real.log_rpow ((θ k).condProb_pos i prefixSeq a)]

/-- **Cross-Entropy Decomposition of wPoE** (Appendix A.2, Eq. (6)): the cross-entropy between any
sequence distribution $p_{\mathrm{data}}$ and the wPoE model decomposes into the weighted sum of
individual expert cross-entropies plus the expected sum of log partition functions
$\mathbb{E}_{p_{\mathrm{data}}} \sum_{i=1}^n \log Z(\boldsymbol{\theta}, w, i)$. -/
theorem crossEntropy_wpoeModel_eq [Nonempty α] (pData : (Fin n → α) → ℝ)
    (θ : ι → AutoregressiveModel α n) (w : ι → ℝ) :
    crossEntropy pData (wpoeModel θ w).seqProb =
      (∑ k : ι, w k * crossEntropy pData (θ k).seqProb) +
        ∑ x : Fin n → α, pData x *
          ∑ i : Fin n, Real.log (wpoePartition θ w i (seqPrefix i x)) := by
  rw [crossEntropy_seqProb_eq]
  have hstep :
      ∀ x : Fin n → α,
        pData x * (∑ i : Fin n, -Real.log ((wpoeModel θ w).condProb i (seqPrefix i x) (x i))) =
          (∑ k : ι, w k * (pData x *
            ∑ i : Fin n, -Real.log ((θ k).condProb i (seqPrefix i x) (x i)))) +
          pData x * ∑ i : Fin n, Real.log (wpoePartition θ w i (seqPrefix i x)) := by
    intro x
    have hlog :
        ∀ i : Fin n,
          -Real.log ((wpoeModel θ w).condProb i (seqPrefix i x) (x i)) =
            (∑ k : ι, w k * (-Real.log ((θ k).condProb i (seqPrefix i x) (x i)))) +
              Real.log (wpoePartition θ w i (seqPrefix i x)) := by
      intro i
      rw [wpoeModel_condProb, log_wpoeCondProb_eq]
      have hneg :
          -(∑ k : ι, w k * Real.log ((θ k).condProb i (seqPrefix i x) (x i))) =
            ∑ k : ι, w k * (-Real.log ((θ k).condProb i (seqPrefix i x) (x i))) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      linarith
    simp_rw [hlog]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [← Finset.mul_sum]
    ring
  simp_rw [hstep, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [← Finset.mul_sum, ← crossEntropy_seqProb_eq]

/-- **Convex Combination Upper Bound for wPoE Cross-Entropy** (Appendix A.2, Eq. (6)–(7)): for any
sequence probability distribution $p_{\mathrm{data}}$ and simplex weight vector $w$, the
cross-entropy of the wPoE model is at most the weighted average of the individual expert
cross-entropies. -/
theorem crossEntropy_wpoeModel_le_weighted_sum [Nonempty α]
    {pData : (Fin n → α) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (θ : ι → AutoregressiveModel α n) {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    crossEntropy pData (wpoeModel θ w).seqProb ≤
      ∑ k : ι, w k * crossEntropy pData (θ k).seqProb := by
  rw [crossEntropy_wpoeModel_eq]
  have hnonpos :
      ∑ x : Fin n → α, pData x *
        ∑ i : Fin n, Real.log (wpoePartition θ w i (seqPrefix i x)) ≤ 0 := by
    refine Finset.sum_nonpos (fun x _ ↦ ?_)
    refine mul_nonpos_of_nonneg_of_nonpos (hpData.nonneg x) ?_
    exact Finset.sum_nonpos (fun i _ ↦ log_wpoePartition_le_zero θ hw i (seqPrefix i x))
  linarith

/-- **Strict Convex Combination Improvement for wPoE Cross-Entropy**: if two positively weighted
experts $k_1, k_2$ disagree at some step $i$ along a sequence $x$ with $p_{\mathrm{data}}(x) > 0$,
then the cross-entropy of the wPoE model is strictly smaller than the weighted average of the
expert cross-entropies. -/
theorem crossEntropy_wpoeModel_lt_weighted_sum_of_ne [Nonempty α]
    {pData : (Fin n → α) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (θ : ι → AutoregressiveModel α n) {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    {x : Fin n → α} (hx : 0 < pData x) {i : Fin n} {k₁ k₂ : ι}
    (hk₁ : 0 < w k₁) (hk₂ : 0 < w k₂)
    (hne : (θ k₁).condProb i (seqPrefix i x) ≠ (θ k₂).condProb i (seqPrefix i x)) :
    crossEntropy pData (wpoeModel θ w).seqProb <
      ∑ k : ι, w k * crossEntropy pData (θ k).seqProb := by
  rw [crossEntropy_wpoeModel_eq]
  have hlog_lt : Real.log (wpoePartition θ w i (seqPrefix i x)) < 0 := by
    refine lt_of_le_of_ne (log_wpoePartition_le_zero θ hw i (seqPrefix i x)) ?_
    rw [ne_eq, log_wpoePartition_eq_zero_iff θ hw i (seqPrefix i x)]
    intro hall
    exact hne (hall k₁ k₂ hk₁ hk₂)
  have hsum_i_lt :
      ∑ j : Fin n, Real.log (wpoePartition θ w j (seqPrefix j x)) < 0 := by
    calc
      ∑ j : Fin n, Real.log (wpoePartition θ w j (seqPrefix j x))
        < ∑ j : Fin n, (0 : ℝ) := by
          refine Finset.sum_lt_sum (fun j _ ↦ log_wpoePartition_le_zero θ hw j (seqPrefix j x))
            ⟨i, Finset.mem_univ i, hlog_lt⟩
      _ = 0 := Finset.sum_const_zero
  have hterm_lt :
      pData x * ∑ j : Fin n, Real.log (wpoePartition θ w j (seqPrefix j x)) < 0 :=
    mul_neg_of_pos_of_neg hx hsum_i_lt
  have hsum_x_lt :
      ∑ y : Fin n → α, pData y *
        ∑ j : Fin n, Real.log (wpoePartition θ w j (seqPrefix j y)) < 0 := by
    calc
      ∑ y : Fin n → α, pData y *
          ∑ j : Fin n, Real.log (wpoePartition θ w j (seqPrefix j y))
        < ∑ y : Fin n → α, (0 : ℝ) := by
          refine Finset.sum_lt_sum
            (fun y _ ↦ mul_nonpos_of_nonneg_of_nonpos (hpData.nonneg y)
              (Finset.sum_nonpos (fun j _ ↦ log_wpoePartition_le_zero θ hw j (seqPrefix j y))))
            ⟨x, Finset.mem_univ x, hterm_lt⟩
      _ = 0 := Finset.sum_const_zero
  linarith

/-- The set of wPoE cross-entropies $\{H(p_{\mathrm{data}}, p_{\boldsymbol{\theta}, w}) \mid
w \in \Delta\}$ over the probability simplex is bounded below (by $0$). -/
theorem bddBelow_image_crossEntropy_wpoeModel [Nonempty α]
    {pData : (Fin n → α) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (θ : ι → AutoregressiveModel α n) :
    BddBelow ((fun w : ι → ℝ ↦ crossEntropy pData (wpoeModel θ w).seqProb) ''
      {w : ι → ℝ | ProbabilityTheory.IsProbDist w}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact crossEntropy_nonneg hpData (wpoeModel θ w).isProbDist_seqProb (wpoeModel θ w).seqProb_pos

/-- **Proposition 1 (`\label{prop:wPoe_ensures_a_better_model}`, Expert-wise Bound)**: for every
expert $k \in \iota$, the infimum of the wPoE cross-entropy over the probability simplex is at most
the cross-entropy $H(p_{\mathrm{data}}, p_{\theta_k})$ of expert $k$. -/
theorem sInf_crossEntropy_wpoeModel_le_expert [Nonempty α]
    {pData : (Fin n → α) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (θ : ι → AutoregressiveModel α n) (k : ι) :
    sInf ((fun w : ι → ℝ ↦ crossEntropy pData (wpoeModel θ w).seqProb) ''
        {w : ι → ℝ | ProbabilityTheory.IsProbDist w}) ≤
      crossEntropy pData (θ k).seqProb := by
  classical
  have hmem :
      crossEntropy pData (θ k).seqProb ∈
        (fun w : ι → ℝ ↦ crossEntropy pData (wpoeModel θ w).seqProb) ''
          {w : ι → ℝ | ProbabilityTheory.IsProbDist w} := by
    refine ⟨Pi.single k (1 : ℝ), ProbabilityTheory.isProbDist_pi_single k, ?_⟩
    simp [wpoeModel_pi_single]
  exact csInf_le (bddBelow_image_crossEntropy_wpoeModel hpData θ) hmem

/-- **Proposition 1**: for any nonempty family of
expert autoregressive models $\{\theta_k\}_{k \in \iota}$ and sequence probability distribution
$p_{\mathrm{data}}$,
$\inf_{w \in \Delta} H(p_{\mathrm{data}}, p_{\boldsymbol{\theta}, w}) \le
\min_{k \in \iota} H(p_{\mathrm{data}}, p_{\theta_k})$. -/
theorem sInf_crossEntropy_wpoeModel_le_min_expert [Nonempty ι] [Nonempty α]
    {pData : (Fin n → α) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (θ : ι → AutoregressiveModel α n) :
    sInf ((fun w : ι → ℝ ↦ crossEntropy pData (wpoeModel θ w).seqProb) ''
        {w : ι → ℝ | ProbabilityTheory.IsProbDist w}) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ crossEntropy pData (θ k).seqProb) :=
  (Finset.le_inf'_iff _ _).mpr (fun k _ ↦ sInf_crossEntropy_wpoeModel_le_expert hpData θ k)

/-- **Necessity of the Simplex Normalization Constraint $\sum_k \alpha_k = 1$** (Section 5.1,
remark following Proposition 1): when $\sum_k w_k < 1$ with $w_k \ge 0$, the partition function
$Z = \sum_j \prod_k p_k(j)^{w_k}$ can strictly exceed $1$ (so $\log Z > 0$). -/
theorem exists_multiDistPartition_gt_one_of_sum_lt_one :
    ∃ (p : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      (∀ k, ProbabilityTheory.IsProbDist (p k)) ∧
      (∀ k j, 0 < p k j) ∧
      (∀ k, 0 ≤ w k) ∧
      ∑ k : Fin 2, w k < 1 ∧
      1 < multiDistPartition p w := by
  refine ⟨fun _ ↦ (PMF.uniformFintype (Fin 2)).toProbDist, fun _ ↦ 0,
    fun _ ↦ PMF.isProbDist_toProbDist (PMF.uniformFintype (Fin 2)),
    fun _ ↦ uniformFintype_toProbDist_pos,
    fun _ ↦ le_rfl,
    by simp, ?_⟩
  rw [multiDistPartition_def]
  simp

end WPoEModel

end Papers.arxiv_2511_10660
