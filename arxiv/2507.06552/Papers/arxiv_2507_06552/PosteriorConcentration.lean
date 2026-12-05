module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06552.PTLULowerBounds
public import PaperLib.Probability.Concentration.EmpiricalL1
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Joint Posterior Contraction and Section 5.2 Carriers (Lemma 2)

This module formalizes the Section 5.2 carriers, support parameters, unlabeled posteriors, and
finite-`X` posterior contraction lemma (Lemma 2 `lem:convergence rates of joint posterior`,
`sec/5EPTLU.tex:53-74`, `sec/Apdx.tex:401-445`) of Dong, Liu, and Mao (`arXiv:2507.06552v1`)
under standard Lean axioms. The downstream perturbation chain, support coverage, repaired
Theorem 5, and literal Theorem 5 counterexamples live in
`Papers.arxiv_2507_06552.FiniteToInfinite`.

## Main declarations

- `pmfProd`, `pmfTVDist`, `PairTVSpace`, `pmfHellingerSq`, `pmfMaxRatio`, `supportCard`,
  `minSupportProb`, `minInfiniteAggregatedProb`, `empiricalPMF`, `priorPairWeight`,
  `condPriorClassifierWeight`, `pairSampleMarginalWeight`, `pairPosteriorWeight`,
  `unlabeledClassifierPosteriorWeight`: Section 5.2 carriers, support parameters, and unlabeled
  posteriors.
- `posteriorClassifier_toReal_eq_unlabeled_div`,
  `posteriorClassifier_toReal_eq_unlabeled_div_supportConsistent`,
  `infinitePosteriorClassifier_toReal_eq_condPrior_div`: posterior factorization bridges under
  support coverage.
- `ggvdvNeighborhood`, `prob_pairPosterior_tvDist_gt_le_of_priorPairWeight`,
  `prob_pairPosterior_tvDist_gt_le`, `prob_pairPosterior_tvDist_gt_le_exp`: finite-`X` Lemma 2
  (`sec/Apdx.tex:418-445`).

## Formalization Notes

- `(A1)` (`sec/5EPTLU.tex:63`, `sec/Apdx.tex:430`) inverts the density ratio in Ghosal–Ghosh–van
  der Vaart (2000, Thm 2.1); `ggvdvNeighborhood` places `pmfProd p q` in the numerator.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

variable {α X Y Z : Type*} {m n : ℕ}

/-! ### 1. Discrete TV, Hellinger, Support Parameters, and Unlabeled Posteriors -/

/-- Product distribution $p \otimes q \in \Delta(X \times X)$ of two `PMF`s on `X`. -/
def pmfProd (p q : PMF X) : PMF (X × X) := p.bind fun x₁ ↦ q.map fun x₂ ↦ (x₁, x₂)

@[simp] theorem pmfProd_apply (p q : PMF X) (z : X × X) : pmfProd p q z = p z.1 * q z.2 := by
  rw [pmfProd, PMF.bind_apply, tsum_eq_single z.1 (fun _ h ↦ by simp [PMF.map_apply,
    Prod.ext_iff, h.symm]), PMF.map_apply, tsum_eq_single z.2 (fun _ h ↦ by
    simp [Prod.ext_iff, h.symm])]; simp

theorem pmfProd_toReal (p q : PMF X) (z : X × X) :
    (pmfProd p q z).toReal = (p z.1).toReal * (q z.2).toReal := by
  rw [pmfProd_apply, ENNReal.toReal_mul]

@[simp] theorem support_pmfProd (p q : PMF X) :
    (pmfProd p q).support = p.support ×ˢ q.support := by ext ⟨_, _⟩; simp [PMF.mem_support_iff]

/-- Total variation distance $d_{\mathrm{TV}}(p, q) = \frac{1}{2} \sum_x |p(x) - q(x)|$. -/
def pmfTVDist [Fintype X] (p q : PMF X) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal|

/-- Definitional unfolding of `pmfTVDist`. -/
theorem pmfTVDist_def [Fintype X] (p q : PMF X) :
    pmfTVDist p q = (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal| := by rfl

@[simp] theorem pmfTVDist_self [Fintype X] (p : PMF X) : pmfTVDist p p = 0 := by simp [pmfTVDist]

theorem pmfTVDist_comm [Fintype X] (p q : PMF X) : pmfTVDist p q = pmfTVDist q p := by
  simp only [pmfTVDist, abs_sub_comm]

theorem pmfTVDist_nonneg [Fintype X] (p q : PMF X) : 0 ≤ pmfTVDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem pmfTVDist_triangle [Fintype X] (p q r : PMF X) :
    pmfTVDist p r ≤ pmfTVDist p q + pmfTVDist q r := by
  simp only [pmfTVDist, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _) (by norm_num)

theorem pmfTVDist_eq_zero_iff [Fintype X] (p q : PMF X) : pmfTVDist p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pmfTVDist_self p⟩
  rw [pmfTVDist, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at h
  ext x
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp
    (sub_eq_zero.mp (abs_eq_zero.mp (h x (Finset.mem_univ x))))

theorem pmfTVDist_pmfProd_le [Fintype X] (p' p q' q : PMF X) :
    pmfTVDist (pmfProd p' q') (pmfProd p q) ≤ pmfTVDist p' p + pmfTVDist q' q := by
  simp only [pmfTVDist, Fintype.sum_prod_type, pmfProd_toReal]
  have h1 : (∑ x : X, ∑ y : X, |(p' x).toReal - (p x).toReal| * (q' y).toReal) =
      ∑ x : X, |(p' x).toReal - (p x).toReal| := Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
  have h2 : (∑ x : X, ∑ y : X, (p x).toReal * |(q' y).toReal - (q y).toReal|) =
      ∑ y : X, |(q' y).toReal - (q y).toReal| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  have hs : ∑ x : X, ∑ y : X, |(p' x).toReal * (q' y).toReal - (p x).toReal * (q y).toReal| ≤
      ∑ x : X, |(p' x).toReal - (p x).toReal| + ∑ y : X, |(q' y).toReal - (q y).toReal| := by
    rw [← h1, ← h2, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun y _ ↦ ?_
    have h := abs_add_le (((p' x).toReal - (p x).toReal) * (q' y).toReal)
      ((p x).toReal * ((q' y).toReal - (q y).toReal))
    rwa [show ((p' x).toReal - (p x).toReal) * (q' y).toReal + (p x).toReal *
        ((q' y).toReal - (q y).toReal) = (p' x).toReal * (q' y).toReal -
        (p x).toReal * (q y).toReal by ring, abs_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at h
  linarith

theorem pmfTVDist_left_le_pmfProd [Fintype X] (p' p q' q : PMF X) :
    pmfTVDist p' p ≤ pmfTVDist (pmfProd p' q') (pmfProd p q) := by
  simp only [pmfTVDist, Fintype.sum_prod_type, pmfProd_toReal]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  rw [show (p' x).toReal - (p x).toReal = ∑ y : X, ((p' x).toReal * (q' y).toReal -
    (p x).toReal * (q y).toReal) by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pmf_toReal, mul_one]]
  exact Finset.abs_sum_le_sum_abs _ _

theorem pmfTVDist_right_le_pmfProd [Fintype X] (p' p q' q : PMF X) :
    pmfTVDist q' q ≤ pmfTVDist (pmfProd p' q') (pmfProd p q) := by
  simp only [pmfTVDist, Fintype.sum_prod_type, pmfProd_toReal]; rw [Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
  rw [show (q' y).toReal - (q y).toReal = ∑ x : X, ((p' x).toReal * (q' y).toReal -
    (p x).toReal * (q y).toReal) by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pmf_toReal, one_mul]]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Product space $\Delta(X) \times \Delta(X)$ equipped with the product TV metric. -/
@[ext] structure PairTVSpace (X : Type*) where
  /-- Source distribution component. -/
  fst : PMF X
  /-- Target distribution component. -/
  snd : PMF X

instance instMetricSpacePairTVSpace [Fintype X] : MetricSpace (PairTVSpace X) where
  dist u v := pmfTVDist (pmfProd u.fst u.snd) (pmfProd v.fst v.snd)
  dist_self _ := pmfTVDist_self _
  dist_comm _ _ := pmfTVDist_comm _ _
  dist_triangle _ _ _ := pmfTVDist_triangle _ _ _
  eq_of_dist_eq_zero {u v} h := PairTVSpace.ext
    ((pmfTVDist_eq_zero_iff _ _).mp (le_antisymm ((pmfTVDist_left_le_pmfProd _ _ _ _).trans_eq h)
      (pmfTVDist_nonneg _ _)))
    ((pmfTVDist_eq_zero_iff _ _).mp (le_antisymm ((pmfTVDist_right_le_pmfProd _ _ _ _).trans_eq h)
      (pmfTVDist_nonneg _ _)))

/-- Squared discrete Hellinger distance
$h^2(\mu_1, \mu_2) = \frac{1}{2} \sum_z (\sqrt{\mu_1(z)} - \sqrt{\mu_2(z)})^2$. -/
def pmfHellingerSq [Fintype Z] (μ₁ μ₂ : PMF Z) : ℝ :=
  (1 / 2 : ℝ) * ∑ z : Z, (Real.sqrt (μ₁ z).toReal - Real.sqrt (μ₂ z).toReal) ^ 2

@[simp] theorem pmfHellingerSq_self [Fintype Z] (μ : PMF Z) : pmfHellingerSq μ μ = 0 := by
  simp [pmfHellingerSq]

theorem pmfHellingerSq_nonneg [Fintype Z] (μ₁ μ₂ : PMF Z) : 0 ≤ pmfHellingerSq μ₁ μ₂ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem pmfHellingerSq_eq_half_hellingerSq [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ₁ μ₂ : PMF Z) :
    pmfHellingerSq μ₁ μ₂ =
      (1 / 2 : ℝ) * InformationTheory.hellingerSq μ₁.toMeasure μ₂.toMeasure := by
  have hac (μ : PMF Z) : μ.toMeasure ≪ Measure.count := fun s hs ↦ by
    rw [Measure.count_eq_zero_iff] at hs; subst hs; simp
  rw [InformationTheory.hellingerSq_eq_integral_of_ac (hac μ₁) (hac μ₂),
    integral_countable Integrable.of_finite, tsum_fintype (L := .unconditional _)]
  simp only [pmfHellingerSq]; congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hrn (μ : PMF Z) : (μ.toMeasure.rnDeriv Measure.count z).toReal = (μ z).toReal := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by simp) (by simp), Measure.count_singleton,
      ENNReal.toReal_div, ENNReal.toReal_one, div_one,
      PMF.toMeasure_apply_singleton μ z (measurableSet_singleton z)]
  rw [hrn μ₁, hrn μ₂, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private lemma sq_sqrt_sub_x_le_sum_y [Fintype X] (p q p' q' : PMF X) (x : X) :
    (Real.sqrt (p x).toReal - Real.sqrt (p' x).toReal) ^ 2 ≤
      ∑ y : X, (Real.sqrt (pmfProd p q (x, y)).toReal -
        Real.sqrt (pmfProd p' q' (x, y)).toReal) ^ 2 := by
  have hsub (y : X) : (Real.sqrt (pmfProd p q (x, y)).toReal -
      Real.sqrt (pmfProd p' q' (x, y)).toReal) ^ 2 = (p x).toReal * (q y).toReal +
      (p' x).toReal * (q' y).toReal - 2 * Real.sqrt ((p x).toReal * (p' x).toReal) *
      Real.sqrt ((q y).toReal * (q' y).toReal) := by
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    simp only [pmfProd_toReal, Real.sqrt_mul ENNReal.toReal_nonneg]; ring
  have hcs : ∑ y : X, Real.sqrt ((q y).toReal * (q' y).toReal) ≤ 1 := by
    have hle : ∑ y : X, Real.sqrt ((q y).toReal * (q' y).toReal) ≤
        ∑ y : X, ((q y).toReal + (q' y).toReal) / 2 := Finset.sum_le_sum fun y _ ↦ by
      have hs := sq_nonneg (Real.sqrt (q y).toReal - Real.sqrt (q' y).toReal)
      rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
        mul_assoc 2, ← Real.sqrt_mul ENNReal.toReal_nonneg] at hs; linarith
    refine hle.trans_eq ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_pmf_toReal, sum_pmf_toReal]; norm_num
  simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pmf_toReal, mul_one]
  rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
    mul_assoc 2, ← Real.sqrt_mul ENNReal.toReal_nonneg]
  nlinarith [Real.sqrt_nonneg ((p x).toReal * (p' x).toReal)]

private lemma pmfHellingerSq_pmfProd_swap [Fintype X] (p q p' q' : PMF X) :
    pmfHellingerSq (pmfProd q p) (pmfProd q' p') =
      pmfHellingerSq (pmfProd p q) (pmfProd p' q') := by
  simp only [pmfHellingerSq, Fintype.sum_prod_type, pmfProd_toReal]; rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_comm]

theorem sq_sqrt_sub_le_two_mul_pmfHellingerSq_pmfProd [Fintype X] (p q p' q' : PMF X) (x : X) :
    (Real.sqrt (p x).toReal - Real.sqrt (p' x).toReal) ^ 2 ≤
      2 * pmfHellingerSq (pmfProd p q) (pmfProd p' q') := by
  rw [pmfHellingerSq, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    Fintype.sum_prod_type]
  exact (sq_sqrt_sub_x_le_sum_y p q p' q' x).trans (Finset.single_le_sum
    (f := fun x' ↦ ∑ y : X, (Real.sqrt (pmfProd p q (x', y)).toReal -
      Real.sqrt (pmfProd p' q' (x', y)).toReal) ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x))

theorem pmfHellingerSq_left_le_pmfProd [Fintype X] (p q p' q' : PMF X) :
    pmfHellingerSq p p' ≤ pmfHellingerSq (pmfProd p q) (pmfProd p' q') := by
  rw [pmfHellingerSq, pmfHellingerSq, Fintype.sum_prod_type]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ sq_sqrt_sub_x_le_sum_y p q p' q' x) (by norm_num)

theorem pmfHellingerSq_right_le_pmfProd [Fintype X] (p q p' q' : PMF X) :
    pmfHellingerSq q q' ≤ pmfHellingerSq (pmfProd p q) (pmfProd p' q') := by
  rw [← pmfHellingerSq_pmfProd_swap]; exact pmfHellingerSq_left_le_pmfProd q p q' p'

theorem sq_sqrt_sub_right_le_two_mul_pmfHellingerSq_pmfProd [Fintype X]
    (p q p' q' : PMF X) (y : X) :
    (Real.sqrt (q y).toReal - Real.sqrt (q' y).toReal) ^ 2 ≤
      2 * pmfHellingerSq (pmfProd p q) (pmfProd p' q') := by
  rw [← pmfHellingerSq_pmfProd_swap]
  exact sq_sqrt_sub_le_two_mul_pmfHellingerSq_pmfProd q p q' p' y

/-- Finite support `Finset` of a `PMF`. -/
def supportFinset [Fintype X] (p : PMF X) : Finset X :=
  by classical exact Finset.univ.filter (· ∈ p.support)

@[simp] theorem mem_supportFinset [Fintype X] {p : PMF X} {x : X} :
    x ∈ supportFinset p ↔ x ∈ p.support := by classical simp [supportFinset]

theorem supportFinset_nonempty [Fintype X] (p : PMF X) : (supportFinset p).Nonempty := by
  obtain ⟨x, hx⟩ := p.support_nonempty; exact ⟨x, mem_supportFinset.mpr hx⟩

/-- Support cardinality $N_p = |\Omega(p)|$. -/
def supportCard [Fintype X] (p : PMF X) : ℕ := (supportFinset p).card

/-- Definitional unfolding of `supportCard`. -/
theorem supportCard_def [Fintype X] (p : PMF X) :
    supportCard p = (supportFinset p).card := by rfl

theorem supportCard_pos [Fintype X] (p : PMF X) : 0 < supportCard p :=
  Finset.card_pos.mpr (supportFinset_nonempty p)

/-- Minimum positive probability mass $\alpha_p = \min_{x \in \Omega(p)} p(x)$ on $\Omega(p)$. -/
def minSupportProb [Fintype X] (p : PMF X) : ℝ :=
  (supportFinset p).inf' (supportFinset_nonempty p) (fun x ↦ (p x).toReal)

/-- Definitional unfolding of `minSupportProb`. -/
theorem minSupportProb_def [Fintype X] (p : PMF X) :
    minSupportProb p =
      (supportFinset p).inf' (supportFinset_nonempty p) (fun x ↦ (p x).toReal) := by rfl

theorem minSupportProb_pos [Fintype X] (p : PMF X) : 0 < minSupportProb p :=
  (Finset.lt_inf'_iff (supportFinset_nonempty p)).mpr fun x hx ↦
    (mem_support_iff_toReal_pos p x).mp (mem_supportFinset.mp hx)

theorem minSupportProb_le_of_mem_support [Fintype X] {p : PMF X} {x : X} (hx : x ∈ p.support) :
    minSupportProb p ≤ (p x).toReal :=
  Finset.inf'_le (fun z ↦ (p z).toReal) (mem_supportFinset.mpr hx)

/-- Maximum density ratio $\max_{z \in \Omega(\mu_1)} \mu_1(z) / \mu_2(z)$. -/
def pmfMaxRatio [Fintype Z] (μ₁ μ₂ : PMF Z) : ℝ := by
  classical
  exact Finset.univ.sup'
    (by obtain ⟨z, _⟩ := μ₁.support_nonempty; exact ⟨z, Finset.mem_univ z⟩)
    (fun z ↦ if z ∈ μ₁.support then (μ₁ z).toReal / (μ₂ z).toReal else 0)

theorem ratio_le_pmfMaxRatio [Fintype Z] {μ₁ μ₂ : PMF Z} {z : Z} (hz : z ∈ μ₁.support) :
    (μ₁ z).toReal / (μ₂ z).toReal ≤ pmfMaxRatio μ₁ μ₂ := by
  classical
  have h1 := Finset.le_sup' (fun z' ↦ if z' ∈ μ₁.support then (μ₁ z').toReal / (μ₂ z').toReal
    else 0) (Finset.mem_univ z)
  rwa [ite_eq_left hz] at h1

private lemma exists_mem_support_one_le_ratio [Finite Z] {μ₁ μ₂ : PMF Z}
    (hsub : μ₁.support ⊆ μ₂.support) :
    ∃ z₀ ∈ μ₁.support, 1 ≤ (μ₁ z₀).toReal / (μ₂ z₀).toReal := by
  have : Fintype Z := Fintype.ofFinite Z
  by_contra hlt; push Not at hlt; obtain ⟨z₀, hz₀⟩ := μ₁.support_nonempty
  have hlt' : ∀ z ∈ μ₁.support, (μ₁ z).toReal < (μ₂ z).toReal := fun z hz ↦
    (div_lt_one ((mem_support_iff_toReal_pos μ₂ z).mp (hsub hz))).mp (hlt z hz)
  have hs : ∑ z : Z, (μ₁ z).toReal < ∑ z : Z, (μ₂ z).toReal := Finset.sum_lt_sum (fun z _ ↦ by
    by_cases hz : z ∈ μ₁.support; exacts [(hlt' z hz).le,
      by rw [PMF.mem_support_iff, not_not] at hz; simp [hz, ENNReal.toReal_nonneg]])
    ⟨z₀, Finset.mem_univ z₀, hlt' z₀ hz₀⟩
  simp [sum_pmf_toReal] at hs

theorem one_le_pmfMaxRatio_of_support_subset [Fintype Z] {μ₁ μ₂ : PMF Z}
    (hsub : μ₁.support ⊆ μ₂.support) : 1 ≤ pmfMaxRatio μ₁ μ₂ := by
  obtain ⟨z₀, hz₀, h1⟩ := exists_mem_support_one_le_ratio hsub
  exact h1.trans (ratio_le_pmfMaxRatio hz₀)

/-- Minimum aggregated infinite-sample posterior label probability $\beta$. -/
def minInfiniteAggregatedProb [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (π : UDAClass α X Y) (a : α) (fp : RestrictedClassifier (π.sourceDist a) Y) : ℝ :=
  (supportFinset (π.targetDist a)).inf' (supportFinset_nonempty _) fun x ↦
    Finset.univ.inf' Finset.univ_nonempty fun y ↦
      (aggregateClassifier (infinitePosteriorClassifier π a fp) x y).toReal

/-- Definitional unfolding of `minInfiniteAggregatedProb`. -/
theorem minInfiniteAggregatedProb_def [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (π : UDAClass α X Y) (a : α) (fp : RestrictedClassifier (π.sourceDist a) Y) :
    minInfiniteAggregatedProb π a fp =
      (supportFinset (π.targetDist a)).inf' (supportFinset_nonempty _) fun x ↦
        Finset.univ.inf' Finset.univ_nonempty fun y ↦
          (aggregateClassifier (infinitePosteriorClassifier π a fp) x y).toReal := by rfl

theorem minInfiniteAggregatedProb_le [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (π : UDAClass α X Y) (a : α) (fp : RestrictedClassifier (π.sourceDist a) Y)
    {x : X} (hx : x ∈ (π.targetDist a).support) (y : Y) :
    minInfiniteAggregatedProb π a fp ≤
      (aggregateClassifier (infinitePosteriorClassifier π a fp) x y).toReal :=
  (Finset.inf'_le (f := fun x' ↦ Finset.univ.inf' Finset.univ_nonempty fun y' ↦
    (aggregateClassifier (infinitePosteriorClassifier π a fp) x' y').toReal)
    (mem_supportFinset.mpr hx)).trans (Finset.inf'_le (f := fun y' ↦
      (aggregateClassifier (infinitePosteriorClassifier π a fp) x y').toReal) (Finset.mem_univ y))

theorem minInfiniteAggregatedProb_le_one [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (π : UDAClass α X Y) (a : α) (fp : RestrictedClassifier (π.sourceDist a) Y) :
    minInfiniteAggregatedProb π a fp ≤ 1 := by
  obtain ⟨x, hx⟩ := (π.targetDist a).support_nonempty
  exact (minInfiniteAggregatedProb_le π a fp hx (Classical.arbitrary Y)).trans
    ((ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one)

/-- Empirical distribution $\hat{p}_k \in \Delta(X)$ of a finite sample `xs : Fin k → X`
(`0 < k`). -/
def empiricalPMF [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k) (xs : Fin k → X) : PMF X :=
  pmfOfRealWeights (empiricalFreq (fun i z ↦ z i) xs)
    (empiricalFreq_nonneg _ _) (sum_empiricalFreq hk _ _)

@[simp] theorem empiricalPMF_toReal [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    (xs : Fin k → X) (x : X) :
    (empiricalPMF hk xs x).toReal = empiricalFreq (fun i z ↦ z i) xs x := by simp [empiricalPMF]

/-- Marginal prior weight $\pi_{P, Q}(p_a, q_a) = \sum_f \pi_{PQF}(p_a, q_a, f)$. -/
def priorPairWeight [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (a : α) : ℝ := ∑ f : X → Y, (π.prior (a, f)).toReal

theorem priorPairWeight_nonneg [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (a : α) : 0 ≤ priorPairWeight π a :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

@[simp] theorem sum_priorPairWeight [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) : ∑ a : α, priorPairWeight π a = 1 := sum_prior_pair π

/-- Conditional prior classifier weight $\pi_{F \mid P, Q}(f \mid p_a, q_a)$. -/
def condPriorClassifierWeight [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) : ℝ :=
  (π.prior (a, f)).toReal / priorPairWeight π a

/-- Definitional unfolding of `condPriorClassifierWeight`. -/
theorem condPriorClassifierWeight_def [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) :
    condPriorClassifierWeight π a f = (π.prior (a, f)).toReal / priorPairWeight π a := by rfl

theorem condPriorClassifierWeight_nonneg [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) : 0 ≤ condPriorClassifierWeight π a f :=
  div_nonneg ENNReal.toReal_nonneg (priorPairWeight_nonneg π a)

theorem condPriorClassifierWeight_le_one [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) : condPriorClassifierWeight π a f ≤ 1 := by
  by_cases h0 : priorPairWeight π a = 0
  · simp [condPriorClassifierWeight, h0]
  · exact div_le_one_of_le₀ (Finset.single_le_sum (f := fun g : X → Y ↦ (π.prior (a, g)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ f)) (priorPairWeight_nonneg π a)

theorem priorPairWeight_mul_condPriorClassifierWeight [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) :
    priorPairWeight π a * condPriorClassifierWeight π a f = (π.prior (a, f)).toReal := by
  by_cases h0 : priorPairWeight π a = 0
  · simp [h0, (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp h0 f
      (Finset.mem_univ f)]
  · exact mul_div_cancel₀ _ h0

/-- Unlabeled marginal likelihood $\sum_{a'} \pi_{P,Q}(p_{a'}, q_{a'}) p_{a'}^m(\mathbf{x}_s)
q_{a'}^n(\mathbf{x}_t)$. -/
def pairSampleMarginalWeight [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) : ℝ :=
  ∑ a : α, priorPairWeight π a * vecProb (π.sourceDist a) xs * vecProb (π.targetDist a) xt

/-- Definitional unfolding of `pairSampleMarginalWeight`. -/
theorem pairSampleMarginalWeight_def [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) :
    pairSampleMarginalWeight π xs xt =
      ∑ a : α, priorPairWeight π a * vecProb (π.sourceDist a) xs * vecProb (π.targetDist a) xt :=
  by rfl

theorem pairSampleMarginalWeight_nonneg [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) :
    0 ≤ pairSampleMarginalWeight π xs xt :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (priorPairWeight_nonneg π a)
    (vecProb_nonneg _ _)) (vecProb_nonneg _ _)

/-- Unlabeled $(P, Q)$-posterior weight $\pi_{P, Q \mid X_s, X_t}(p_a, q_a \mid \mathbf{x}_s,
\mathbf{x}_t)$. -/
def pairPosteriorWeight [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) (a : α) : ℝ :=
  (priorPairWeight π a * vecProb (π.sourceDist a) xs * vecProb (π.targetDist a) xt) /
    pairSampleMarginalWeight π xs xt

theorem pairPosteriorWeight_nonneg [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) (a : α) :
    0 ≤ pairPosteriorWeight π xs xt a :=
  div_nonneg (mul_nonneg (mul_nonneg (priorPairWeight_nonneg π a) (vecProb_nonneg _ _))
    (vecProb_nonneg _ _)) (pairSampleMarginalWeight_nonneg π xs xt)

theorem sum_pairPosteriorWeight [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) {xs : Fin m → X} {xt : Fin n → X}
    (hm : 0 < pairSampleMarginalWeight π xs xt) : ∑ a : α, pairPosteriorWeight π xs xt a = 1 := by
  simp only [pairPosteriorWeight, ← Finset.sum_div]; exact div_self hm.ne'

/-- Unlabeled classifier posterior weight $\pi_{F \mid X_s, X_t}(f \mid \mathbf{x}_s,
\mathbf{x}_t)$. -/
def unlabeledClassifierPosteriorWeight [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) (f : X → Y) : ℝ :=
  ∑ a : α, condPriorClassifierWeight π a f * pairPosteriorWeight π xs xt a

/-- Definitional unfolding of `unlabeledClassifierPosteriorWeight`. -/
theorem unlabeledClassifierPosteriorWeight_def [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) (f : X → Y) :
    unlabeledClassifierPosteriorWeight π xs xt f =
      ∑ a : α, condPriorClassifierWeight π a f * pairPosteriorWeight π xs xt a := by rfl

theorem unlabeledClassifierPosteriorWeight_nonneg [Fintype α] [Fintype X] [DecidableEq X]
    [Fintype Y] (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) (f : X → Y) :
    0 ≤ unlabeledClassifierPosteriorWeight π xs xt f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (condPriorClassifierWeight_nonneg π a f)
    (pairPosteriorWeight_nonneg π xs xt a)

private lemma sum_jointSampleWeight_eq_unlabeled [Fintype α] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (π : UDAClass α X Y) {xs : Fin m → X} {xt : Fin n → X}
    {ys : Fin m → Y} (hm : pairSampleMarginalWeight π xs xt ≠ 0) (f : X → Y) :
    ∑ a : α, jointSampleWeight π a f (xs, xt, ys) =
      if f ∈ consistentClassifiers xs ys then
        unlabeledClassifierPosteriorWeight π xs xt f * pairSampleMarginalWeight π xs xt
      else 0 := by
  by_cases hf : f ∈ consistentClassifiers xs ys
  · have hlbl : ys = labelVec f xs :=
      funext fun i ↦ ((mem_consistentClassifiers.mp hf i).symm.trans (labelVec_apply f xs i).symm)
    rw [ite_eq_left hf, unlabeledClassifierPosteriorWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [jointSampleWeight_def, sampleProb_def, ite_eq_left hlbl, pairPosteriorWeight,
      mul_assoc (condPriorClassifierWeight π a f), div_mul_cancel₀ _ hm,
      ← priorPairWeight_mul_condPriorClassifierWeight π a f]; dsimp only; ring
  · have hlbl : ys ≠ labelVec f xs := fun h ↦
      hf (mem_consistentClassifiers.mpr fun i ↦ by rw [h, labelVec_apply])
    rw [ite_eq_right hf]; exact Finset.sum_eq_zero fun a _ ↦ by
      rw [jointSampleWeight_def, sampleProb_def, ite_eq_right hlbl, mul_zero]

theorem sampleMarginalWeight_eq_sum_consistent_mul_pairSampleMarginalWeight
    [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (π : UDAClass α X Y) (xs : Fin m → X) (xt : Fin n → X) (ys : Fin m → Y) :
    sampleMarginalWeight π (xs, xt, ys) =
      (∑ f ∈ consistentClassifiers xs ys, unlabeledClassifierPosteriorWeight π xs xt f) *
        pairSampleMarginalWeight π xs xt := by
  by_cases hm : pairSampleMarginalWeight π xs xt = 0
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ mul_nonneg (mul_nonneg
      (priorPairWeight_nonneg π a') (vecProb_nonneg _ _)) (vecProb_nonneg _ _)).mp hm
    rw [hm, mul_zero, sampleMarginalWeight_def]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun f _ ↦ ?_
    rw [jointSampleWeight_def, sampleProb_def]; dsimp only; split_ifs
    · by_cases hp : priorPairWeight π a = 0
      · simp [(Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hp f
          (Finset.mem_univ f)]
      · have hv := ha0 a (Finset.mem_univ a); rw [mul_assoc] at hv
        rw [(mul_eq_zero.mp hv).resolve_left hp, mul_zero]
    · simp
  · rw [sampleMarginalWeight_def, Finset.sum_comm]
    simp_rw [sum_jointSampleWeight_eq_unlabeled π hm, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_mul]

theorem posteriorClassifier_toReal_eq_unlabeled_div
    [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (π : UDAClass α X Y) {xs : Fin m → X} {xt : Fin n → X} {ys : Fin m → Y}
    (hm : 0 < pairSampleMarginalWeight π xs xt)
    (hs : 0 < sampleMarginalWeight π (xs, xt, ys)) (f : X → Y) :
    (posteriorClassifier π (xs, xt, ys) f).toReal =
      if f ∈ consistentClassifiers xs ys then
        unlabeledClassifierPosteriorWeight π xs xt f /
          ∑ g ∈ consistentClassifiers xs ys, unlabeledClassifierPosteriorWeight π xs xt g
      else 0 := by
  rw [posteriorClassifier_toReal_of_pos π hs, posteriorWeight_def,
    sampleMarginalWeight_eq_sum_consistent_mul_pairSampleMarginalWeight,
    sum_jointSampleWeight_eq_unlabeled π hm.ne']
  split_ifs; exacts [mul_div_mul_right _ _ hm.ne', zero_div _]

theorem posteriorClassifier_toReal_eq_unlabeled_div_supportConsistent
    [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) {xs : Fin m → X} {xt : Fin n → X}
    (hcons : consistentClassifiers xs (labelVec f xs) =
      supportConsistentClassifiers (π.sourceDist a) f)
    (hm : 0 < pairSampleMarginalWeight π xs xt)
    (hsum : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      unlabeledClassifierPosteriorWeight π xs xt g) (f' : X → Y) :
    (posteriorClassifier π (xs, xt, labelVec f xs) f').toReal =
      if f' ∈ supportConsistentClassifiers (π.sourceDist a) f then
        unlabeledClassifierPosteriorWeight π xs xt f' /
          ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
            unlabeledClassifierPosteriorWeight π xs xt g
      else 0 := by
  have hs : 0 < sampleMarginalWeight π (xs, xt, labelVec f xs) := by
    rw [sampleMarginalWeight_eq_sum_consistent_mul_pairSampleMarginalWeight, hcons]
    exact mul_pos hsum hm
  simpa only [hcons] using posteriorClassifier_toReal_eq_unlabeled_div π hm hs f'

private lemma infiniteMarginalWeight_eq_priorPairWeight_mul_sum [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (π : UDAClass α X Y) (a : α) (f : X → Y) :
    infiniteMarginalWeight π a (restrictToSupport (π.sourceDist a) f) =
      priorPairWeight π a * ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
        condPriorClassifierWeight π a g := by
  rw [infiniteMarginalWeight_def, Finset.mul_sum]
  have hij (g : X → Y) : infiniteJointWeight π a (restrictToSupport (π.sourceDist a) f) g =
      if g ∈ supportConsistentClassifiers (π.sourceDist a) f then
        priorPairWeight π a * condPriorClassifierWeight π a g else 0 := by
    by_cases hg : g ∈ supportConsistentClassifiers (π.sourceDist a) f
    · rw [ite_eq_left hg, infiniteJointWeight_of_eq π
        ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mpr hg),
        priorPairWeight_mul_condPriorClassifierWeight]
    · rw [ite_eq_right hg, infiniteJointWeight_of_ne π fun h ↦
        hg ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mp h)]
  simp_rw [hij, Finset.sum_ite_mem, Finset.univ_inter]

theorem infinitePosteriorClassifier_toReal_eq_condPrior_div
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y)
    (hs : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g) (f' : X → Y) :
    (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal =
      if f' ∈ supportConsistentClassifiers (π.sourceDist a) f then
        condPriorClassifierWeight π a f' /
          ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
            condPriorClassifierWeight π a g
      else 0 := by
  have hp_pos : 0 < priorPairWeight π a := by
    by_contra hle; simp [condPriorClassifierWeight,
      le_antisymm (not_lt.mp hle) (priorPairWeight_nonneg π a)] at hs
  have him := infiniteMarginalWeight_eq_priorPairWeight_mul_sum π a f
  rw [infinitePosteriorClassifier_toReal_of_pos π (by rw [him]; exact mul_pos hp_pos hs),
    infinitePosteriorWeight_def, him]
  by_cases hf' : f' ∈ supportConsistentClassifiers (π.sourceDist a) f
  · rw [ite_eq_left hf', infiniteJointWeight_of_eq π
      ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mpr hf'),
      ← priorPairWeight_mul_condPriorClassifierWeight]; exact mul_div_mul_left _ _ hp_pos.ne'
  · rw [ite_eq_right hf', infiniteJointWeight_of_ne π fun h ↦
      hf' ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mp h), zero_div]

/-! ### 2. Finite-`X` Lemma 2 (`lem:convergence rates of joint posterior`) -/

/-- Corrected Ghosal–Ghosh–van der Vaart (2000, Thm 2.1) neighborhood around `(p, q)` with
`pmfProd p q` in the numerator of `pmfMaxRatio`. -/
def ggvdvNeighborhood [Fintype α] [Fintype X] (π : UDAClass α X Y)
    (p q : PMF X) (ε : ℝ) : Finset α := by
  classical
  exact Finset.univ.filter fun a' ↦
    (pmfProd p q).support ⊆ (pmfProd (π.sourceDist a') (π.targetDist a')).support ∧
    pmfHellingerSq (pmfProd p q) (pmfProd (π.sourceDist a') (π.targetDist a')) *
      pmfMaxRatio (pmfProd p q) (pmfProd (π.sourceDist a') (π.targetDist a')) ≤ ε ^ 2

theorem mem_ggvdvNeighborhood [Fintype α] [Fintype X] {π : UDAClass α X Y}
    {p q : PMF X} {ε : ℝ} {a' : α} :
    a' ∈ ggvdvNeighborhood π p q ε ↔
      (pmfProd p q).support ⊆ (pmfProd (π.sourceDist a') (π.targetDist a')).support ∧
      pmfHellingerSq (pmfProd p q) (pmfProd (π.sourceDist a') (π.targetDist a')) *
        pmfMaxRatio (pmfProd p q) (pmfProd (π.sourceDist a') (π.targetDist a')) ≤ ε ^ 2 := by
  classical simp [ggvdvNeighborhood]

private lemma pmfMaxRatio_left_le_pmfProd [Fintype X] {p q p' q' : PMF X}
    (hp : p.support ⊆ p'.support) (hq : q.support ⊆ q'.support) :
    pmfMaxRatio p p' ≤ pmfMaxRatio (pmfProd p q) (pmfProd p' q') := by
  classical
  have hprod : (pmfProd p q).support ⊆ (pmfProd p' q').support := by
    rw [support_pmfProd, support_pmfProd]; exact Set.prod_mono hp hq
  obtain ⟨y₀, hy₀, h1y⟩ := exists_mem_support_one_le_ratio hq
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  by_cases hx : x ∈ p.support
  · rw [ite_eq_left hx]
    have hrat := ratio_le_pmfMaxRatio (μ₁ := pmfProd p q) (μ₂ := pmfProd p' q') (z := (x, y₀))
      (by rw [support_pmfProd]; exact Set.mk_mem_prod hx hy₀)
    rw [pmfProd_toReal, pmfProd_toReal, mul_div_mul_comm] at hrat
    exact (le_mul_of_one_le_right (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      h1y).trans hrat
  · rw [ite_eq_right hx]; exact zero_le_one.trans (one_le_pmfMaxRatio_of_support_subset hprod)

private lemma pmfMaxRatio_right_le_pmfProd [Fintype X] {p q p' q' : PMF X}
    (hp : p.support ⊆ p'.support) (hq : q.support ⊆ q'.support) :
    pmfMaxRatio q q' ≤ pmfMaxRatio (pmfProd p q) (pmfProd p' q') := by
  classical
  have hmax : pmfMaxRatio (pmfProd q p) (pmfProd q' p') ≤
      pmfMaxRatio (pmfProd p q) (pmfProd p' q') := Finset.sup'_le _ _ fun ⟨y, x⟩ _ ↦ by
    by_cases hyx : (y, x) ∈ (pmfProd q p).support
    · rw [ite_eq_left hyx, pmfProd_toReal, pmfProd_toReal, mul_comm (q y).toReal,
        mul_comm (q' y).toReal, ← pmfProd_toReal p q (x, y), ← pmfProd_toReal p' q' (x, y)]
      exact ratio_le_pmfMaxRatio (by rw [support_pmfProd] at hyx ⊢; exact ⟨hyx.2, hyx.1⟩)
    · rw [ite_eq_right hyx]; exact zero_le_one.trans (one_le_pmfMaxRatio_of_support_subset
        (by rw [support_pmfProd, support_pmfProd]; exact Set.prod_mono hp hq))
  exact (pmfMaxRatio_left_le_pmfProd hq hp).trans hmax

private lemma kl_le_eight_hellingerSq_maxRatio [Fintype Z] {μ₁ μ₂ : PMF Z}
    (hsub : μ₁.support ⊆ μ₂.support) :
    ∑ z : Z, (μ₁ z).toReal * Real.log ((μ₁ z).toReal / (μ₂ z).toReal) ≤
      8 * pmfHellingerSq μ₁ μ₂ * pmfMaxRatio μ₁ μ₂ := by
  have hR := one_le_pmfMaxRatio_of_support_subset hsub
  have hpt (z : Z) : (μ₁ z).toReal * Real.log ((μ₁ z).toReal / (μ₂ z).toReal) ≤
      ((μ₁ z).toReal - (μ₂ z).toReal) +
        4 * pmfMaxRatio μ₁ μ₂ * (Real.sqrt (μ₁ z).toReal - Real.sqrt (μ₂ z).toReal) ^ 2 := by
    set u := (μ₁ z).toReal; set v := (μ₂ z).toReal
    have ha : 0 ≤ u := ENNReal.toReal_nonneg; have hb : 0 ≤ v := ENNReal.toReal_nonneg
    have hquad : (u - v) ^ 2 ≤ 4 * max u v * (Real.sqrt u - Real.sqrt v) ^ 2 := by
      have hfact : u - v = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
        linarith [sq_sub_sq (Real.sqrt u) (Real.sqrt v), Real.sq_sqrt ha, Real.sq_sqrt hb]
      have hsum_sq : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ 4 * max u v := by
        have h := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))
          (add_le_add (Real.sqrt_le_sqrt (le_max_left u v))
            (Real.sqrt_le_sqrt (le_max_right u v))) 2
        rw [← two_mul, mul_pow, Real.sq_sqrt (le_trans ha (le_max_left _ _))] at h; linarith
      rw [hfact, mul_pow]
      exact (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)).trans_eq (by ring)
    by_cases hz : z ∈ μ₁.support
    · have h1 := (mem_support_iff_toReal_pos μ₁ z).mp hz
      have h2 := (mem_support_iff_toReal_pos μ₂ z).mp (hsub hz)
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1 h2)) h1.le
      have h12 : u * (u / v - 1) = (u - v) + (u - v) ^ 2 / v := by
        dsimp [u, v]; field_simp [h2.ne']; ring
      have hmax_rat : max u v / v ≤ pmfMaxRatio μ₁ μ₂ := by
        rcases le_total u v with hle | hle
        · rw [max_eq_right hle, div_self h2.ne']; exact hR
        · rw [max_eq_left hle]; exact ratio_le_pmfMaxRatio hz
      have hdiv : (u - v) ^ 2 / v ≤ 4 * pmfMaxRatio μ₁ μ₂ * (Real.sqrt u - Real.sqrt v) ^ 2 :=
        ((div_le_div_of_nonneg_right hquad h2.le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_rat (by norm_num))
            (sq_nonneg _))
      linarith
    · rw [PMF.mem_support_iff, not_not] at hz
      have h0 : u = 0 := by simp [u, hz]
      rw [h0, zero_mul, zero_sub, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hb]
      nlinarith [mul_le_mul_of_nonneg_right hR hb]
  refine (Finset.sum_le_sum fun z _ ↦ hpt z).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_pmf_toReal, sum_pmf_toReal,
    sub_self, zero_add, ← Finset.mul_sum, pmfHellingerSq]; ring

private lemma abs_log_ratio_le_four [Fintype X] {p g : PMF X} (hsub : p.support ⊆ g.support)
    {z : X} (hz : z ∈ p.support)
    (hz_min : (1 / 2 : ℝ) * Real.sqrt (p z).toReal ≤ Real.sqrt (g z).toReal) :
    |Real.log ((g z).toReal / (p z).toReal)| ≤
      4 * |Real.sqrt (g z).toReal - Real.sqrt (p z).toReal| / Real.sqrt (minSupportProb p) := by
  have hz_pos := (mem_support_iff_toReal_pos p z).mp hz
  have hgz_pos := (mem_support_iff_toReal_pos g z).mp (hsub hz)
  have hsq_pos := Real.sqrt_pos.mpr hz_pos
  set t := Real.sqrt ((g z).toReal / (p z).toReal)
  have ht : t = Real.sqrt (g z).toReal / Real.sqrt (p z).toReal :=
    Real.sqrt_div ENNReal.toReal_nonneg _
  have ht_ge : (1 / 2 : ℝ) ≤ t := by rw [ht, le_div_iff₀ hsq_pos]; exact hz_min
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_ge
  have hlog_t : |Real.log t| ≤ 2 * |t - 1| := by
    rcases le_or_gt 1 t with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [Real.log_le_sub_one_of_pos ht_pos]
    · rw [abs_of_nonpos (Real.log_nonpos ht_pos.le h1.le),
        abs_of_neg (sub_neg.mpr h1), ← Real.log_inv]
      have h0 : 0 ≤ (1 - t) * (2 * t - 1) / t :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) ht_pos.le
      have hid : 2 * (1 - t) - (t⁻¹ - 1) = (1 - t) * (2 * t - 1) / t := by field_simp [ht_pos.ne']
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)]
  have hlog_eq : Real.log ((g z).toReal / (p z).toReal) = 2 * Real.log t := by
    rw [show (g z).toReal / (p z).toReal = t ^ 2 from
      (Real.sq_sqrt (div_nonneg hgz_pos.le hz_pos.le)).symm, Real.log_pow, Nat.cast_ofNat]
  have ht1 : |t - 1| = |Real.sqrt (g z).toReal - Real.sqrt (p z).toReal| /
      Real.sqrt (p z).toReal := by
    rw [ht, show Real.sqrt (g z).toReal / Real.sqrt (p z).toReal - 1 =
        (Real.sqrt (g z).toReal - Real.sqrt (p z).toReal) / Real.sqrt (p z).toReal by
      field_simp [hsq_pos.ne'], abs_div, abs_of_pos hsq_pos]
  rw [hlog_eq, abs_mul, abs_of_nonneg (by norm_num)]
  refine (mul_le_mul_of_nonneg_left hlog_t (by norm_num)).trans ?_
  rw [show (2 : ℝ) * (2 * |t - 1|) = 4 * |Real.sqrt (g z).toReal - Real.sqrt (p z).toReal| /
      Real.sqrt (p z).toReal by rw [ht1]; ring]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg _))
    (Real.sqrt_pos.mpr (minSupportProb_pos p))
    (Real.sqrt_le_sqrt (minSupportProb_le_of_mem_support hz))

private lemma avg_log_ratio_props [Fintype X] (p : PMF X) {B : Finset α}
    (w : α → ℝ) (hw : ∀ a ∈ B, 0 ≤ w a) (hw1 : ∑ a ∈ B, w a = 1) (g : α → PMF X)
    (hsub : ∀ a ∈ B, p.support ⊆ (g a).support) {ε : ℝ} (hε : 0 ≤ ε)
    (hH : ∀ a ∈ B, pmfHellingerSq p (g a) ≤ ε ^ 2)
    (hKL : ∀ a ∈ B, 8 * pmfHellingerSq p (g a) * pmfMaxRatio p (g a) ≤ 8 * ε ^ 2)
    (hmin : ∀ a ∈ B, ∀ z ∈ p.support,
      (1 / 2 : ℝ) * Real.sqrt (p z).toReal ≤ Real.sqrt (g a z).toReal) :
    let f : X → ℝ := fun x ↦ by
      classical exact if x ∈ p.support then
        ∑ a ∈ B, w a * Real.log ((g a x).toReal / (p x).toReal) else 0
    (∀ x, |f x| ≤ 4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb p)) ∧
      -8 * ε ^ 2 ≤ ∑ x : X, (p x).toReal * f x := by
  classical
  intro f; refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ p.support
    · rw [show f x = ∑ a ∈ B, w a * Real.log ((g a x).toReal / (p x).toReal) from ite_eq_left hx]
      have hterm (a : α) (ha : a ∈ B) : |Real.log ((g a x).toReal / (p x).toReal)| ≤
          4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb p) := by
        have hs : (Real.sqrt (g a x).toReal - Real.sqrt (p x).toReal) ^ 2 ≤
            2 * pmfHellingerSq p (g a) := by
          rw [pmfHellingerSq, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
            show (Real.sqrt (g a x).toReal - Real.sqrt (p x).toReal) ^ 2 =
              (Real.sqrt (p x).toReal - Real.sqrt (g a x).toReal) ^ 2 by ring]
          exact Finset.single_le_sum (f := fun z' ↦ (Real.sqrt (p z').toReal -
            Real.sqrt (g a z').toReal) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)
        have habs : |Real.sqrt (g a x).toReal - Real.sqrt (p x).toReal| ≤ Real.sqrt 2 * ε := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hε), mul_pow,
            Real.sq_sqrt (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith [hH a ha])
        refine (abs_log_ratio_le_four (hsub a ha) hx (hmin a ha x hx)).trans ?_
        rw [show 4 * Real.sqrt 2 * ε = 4 * (Real.sqrt 2 * ε) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num))
          (Real.sqrt_pos.mpr (minSupportProb_pos p)).le
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun a ha ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hw1, one_mul]))
      rw [abs_mul, abs_of_nonneg (hw a ha)]
      exact mul_le_mul_of_nonneg_left (hterm a ha) (hw a ha)
    · rw [show f x = 0 from ite_eq_right hx, abs_zero]; positivity
  · have hswap : ∑ x : X, (p x).toReal * f x =
        -∑ a ∈ B, w a * ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (g a x).toReal) := by
      have hf_sum : ∑ x : X, (p x).toReal * f x = ∑ x : X, (p x).toReal *
          ∑ a ∈ B, w a * Real.log ((g a x).toReal / (p x).toReal) :=
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases hx : x ∈ p.support
          · rw [show f x = _ from ite_eq_left hx]
          · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
      rw [hf_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ p.support
      · rw [show Real.log ((g a x).toReal / (p x).toReal) =
          -Real.log ((p x).toReal / (g a x).toReal) by rw [← Real.log_inv, inv_div]]; ring
      · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
    rw [hswap]
    have hkl : ∑ a ∈ B, w a * ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (g a x).toReal) ≤
        8 * ε ^ 2 :=
      (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
        ((kl_le_eight_hellingerSq_maxRatio (hsub a ha)).trans (hKL a ha)) (hw a ha)).trans_eq
        (by rw [← Finset.sum_mul, hw1, one_mul])
    linarith

private lemma empiricalTV_tail_le [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi (fun _ : Fin k ↦ p.toMeasure)).real
        {xs : Fin k → X | δ ≤ pmfTVDist (empiricalPMF hk xs) p} ≤
      Real.exp (-(k : ℝ) * (2 * δ) ^ 2 / 2 + (Fintype.card X : ℝ) * Real.log 2) := by
  let P := Measure.pi (fun _ : Fin k ↦ p.toMeasure)
  let X_rv : Fin k → (Fin k → X) → X := fun i xs ↦ xs i
  have hlaw (i : Fin k) (x : X) : P.real {xs | X_rv i xs = x} = (p x).toReal := by
    change P.real ((fun xs ↦ xs i) ⁻¹' {x}) = (p x).toReal
    rw [Measure.real, (measurePreserving_eval (fun _ : Fin k ↦ p.toMeasure) i).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet,
      PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
  have hset : {xs : Fin k → X | δ ≤ pmfTVDist (empiricalPMF hk xs) p} =
      {xs : Fin k → X | 2 * δ ≤ empiricalL1Dist X_rv (fun x ↦ (p x).toReal) xs} := by
    ext xs; simp only [Set.mem_ofPred_eq, pmfTVDist, empiricalPMF_toReal, empiricalL1Dist_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]; exact weissman_l1_tail_le hk (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (iIndepFun_pi fun _ ↦ aemeasurable_id) hlaw (by linarith)

private lemma pi_singleton_real [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) {k : ℕ} (xs : Fin k → X) :
    (Measure.pi (fun _ : Fin k ↦ p.toMeasure)).real {xs} = vecProb p xs := by
  have hpre : ({xs} : Set (Fin k → X)) = Set.univ.pi (fun i ↦ ({xs i} : Set X)) := by
    ext x; simp [funext_iff]
  rw [Measure.real, hpre, Measure.pi_pi, ENNReal.toReal_prod, vecProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [PMF.toMeasure_apply_singleton p (xs i) (measurableSet_singleton _)]

private lemma prod_measureReal_eq_sum [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) (m n : ℕ) (S : Set ((Fin m → X) × (Fin n → X))) :
    ((Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure))).real S =
      ∑ ω : (Fin m → X) × (Fin n → X),
        S.indicator (fun z ↦ vecProb p z.1 * vecProb q z.2) ω := by
  classical
  let P := (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
    (Measure.pi (fun _ : Fin n ↦ q.toMeasure))
  have hs : S = ((Finset.univ.filter (· ∈ S) : Finset _) : Set _) := by ext ω; simp
  have hsing (ω : (Fin m → X) × (Fin n → X)) :
      (P {ω}).toReal = vecProb p ω.1 * vecProb q ω.2 := by
    rw [show ({ω} : Set _) = {ω.1} ×ˢ {ω.2} by ext z; simp [Prod.ext_iff], Measure.prod_prod,
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real, pi_singleton_real, pi_singleton_real]
  rw [Measure.real, hs, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ S <;> simp [hω, hsing]

private lemma ae_prod_vecProb_pos [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) (m n : ℕ) :
    ∀ᵐ ω : (Fin m → X) × (Fin n → X) ∂((Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure))),
      0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2 := by
  have : Fintype X := Fintype.ofFinite X
  let P := (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
    (Measure.pi (fun _ : Fin n ↦ q.toMeasure))
  have h0 : P.real {ω | ¬ (0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2)} = 0 := by
    rw [prod_measureReal_eq_sum]; refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hω : 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2
    · simp [hω]
    · rw [Set.indicator_of_mem hω]
      by_cases h1 : 0 < vecProb p ω.1
      · simp [le_antisymm (not_lt.mp fun h2 ↦ hω ⟨h1, h2⟩) (vecProb_nonneg _ _)]
      · simp [le_antisymm (not_lt.mp h1) (vecProb_nonneg _ _)]
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
  exact ae_iff.mpr (h0.resolve_right (measure_ne_top P _))

private lemma prod_emp_tail_bound [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p₁ q₁ : PMF X) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) {S : Set ((Fin m → X) × (Fin n → X))}
    (hS : S ⊆ {ω | δ / 2 ≤ pmfTVDist (pmfProd (empiricalPMF hm ω.1) (empiricalPMF hn ω.2))
      (pmfProd p₁ q₁)}) :
    ((Measure.pi (fun _ : Fin m ↦ p₁.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q₁.toMeasure))).real S ≤
      2 * Real.exp (-(min m n : ℝ) * δ ^ 2 / 8 + (Fintype.card X : ℝ) * Real.log 2) := by
  have hsub : S ⊆ ({xs | δ / 4 ≤ pmfTVDist (empiricalPMF hm xs) p₁} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {xt | δ / 4 ≤ pmfTVDist (empiricalPMF hn xt) q₁}) := fun ω hω ↦ by
    have hle := (hS hω).trans (pmfTVDist_pmfProd_le _ _ _ _)
    by_cases hx : δ / 4 ≤ pmfTVDist (empiricalPMF hm ω.1) p₁
    · exact Or.inl ⟨hx, trivial⟩
    · refine Or.inr ⟨trivial, ?_⟩
      change δ / 4 ≤ pmfTVDist (empiricalPMF hn ω.2) q₁; linarith [not_le.mp hx]
  have hside (r₁ : PMF X) {k : ℕ} (hk : 0 < k) (hk_min : (min m n : ℝ) ≤ k) :
      (Measure.pi (fun _ : Fin k ↦ r₁.toMeasure)).real
        {xs | δ / 4 ≤ pmfTVDist (empiricalPMF hk xs) r₁} ≤
        Real.exp (-(min m n : ℝ) * δ ^ 2 / 8 + (Fintype.card X : ℝ) * Real.log 2) := by
    refine (empiricalTV_tail_le r₁ hk (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    rw [show -(k : ℝ) * (2 * (δ / 4)) ^ 2 / 2 = -(k : ℝ) * δ ^ 2 / 8 by ring]
    nlinarith [sq_nonneg δ]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := hside p₁ hm (by exact_mod_cast min_le_left m n)
  have h2 := hside q₁ hn (by exact_mod_cast min_le_right m n)
  simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul]
  rw [← Measure.real, ← Measure.real]; linarith

private lemma posterior_contraction_of_denom_tail [Fintype α] [Fintype X] [DecidableEq X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] (π : UDAClass α X Y)
    (p q : PMF X) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {δ c_den t_cut : ℝ} (hδ : 0 ≤ δ)
    (hden : 0 < c_den)
    (hdenom : ((Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
        (Measure.pi (fun _ : Fin n ↦ q.toMeasure))).real
      {ω | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2 ∧
        pairSampleMarginalWeight π ω.1 ω.2 / (vecProb p ω.1 * vecProb q ω.2) < c_den} ≤
      t_cut) :
    let P := (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure))
    let A := Finset.univ.filter fun a' : α ↦
      δ < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a')) (pmfProd p q)
    let tail := 2 * Real.exp (-(min m n : ℝ) * δ ^ 2 / 8 + (Fintype.card X : ℝ) * Real.log 2)
    P.real {ω | Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ≤
      tail + Real.sqrt (tail / c_den) + t_cut := by
  intro P A tail
  let φ : (Fin m → X) × (Fin n → X) → ℝ := fun ω ↦
    if pmfTVDist (pmfProd (empiricalPMF hm ω.1) (empiricalPMF hn ω.2)) (pmfProd p q) < δ / 2
    then 0 else 1
  have hφ0 : P.real {ω | φ ω ≠ 0} ≤ tail := prod_emp_tail_bound p q hm hn hδ fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, φ] at hω ⊢
    by_contra hlt; exact hω (ite_eq_left (not_le.mp hlt))
  have hφA : ∀ a' ∈ A, ∑ ω : (Fin m → X) × (Fin n → X),
      vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2 * (1 - φ ω) ≤ tail := by
    intro a' ha'; have hpair := (Finset.mem_filter.mp ha').2
    let Pa := (Measure.pi (fun _ : Fin m ↦ (π.sourceDist a').toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ (π.targetDist a').toMeasure))
    have hsum_eq : ∑ ω : (Fin m → X) × (Fin n → X),
        vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2 * (1 - φ ω) =
        Pa.real {ω | φ ω = 0} := by
      rw [prod_measureReal_eq_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hlt : pmfTVDist (pmfProd (empiricalPMF hm ω.1) (empiricalPMF hn ω.2))
          (pmfProd p q) < δ / 2
      · have hφ : φ ω = 0 := ite_eq_left hlt
        rw [Set.indicator_of_mem (show ω ∈ {ω | φ ω = 0} from hφ), hφ]; ring
      · have hφ : φ ω = 1 := ite_eq_right hlt
        rw [Set.indicator_of_notMem (show ω ∉ {ω | φ ω = 0} by simp [hφ]), hφ]; ring
    rw [hsum_eq]
    refine prod_emp_tail_bound (π.sourceDist a') (π.targetDist a') hm hn hδ fun ω hω ↦ ?_
    have hlt : pmfTVDist (pmfProd (empiricalPMF hm ω.1) (empiricalPMF hn ω.2))
        (pmfProd p q) < δ / 2 := by
      by_contra hge; have h1 : φ ω = 1 := ite_eq_right hge; have h0 : φ ω = 0 := hω; linarith
    have htri := pmfTVDist_triangle (pmfProd (π.sourceDist a') (π.targetDist a'))
      (pmfProd (empiricalPMF hm ω.1) (empiricalPMF hn ω.2)) (pmfProd p q)
    rw [pmfTVDist_comm (pmfProd (π.sourceDist a') (π.targetDist a'))
      (pmfProd (empiricalPMF hm ω.1) (empiricalPMF hn ω.2))] at htri
    change δ / 2 ≤ pmfTVDist (pmfProd (empiricalPMF hm ω.1) (empiricalPMF hn ω.2))
      (pmfProd (π.sourceDist a') (π.targetDist a'))
    linarith [hpair, htri, hlt]
  have hφ_le1 (ω : (Fin m → X) × (Fin n → X)) : φ ω ≤ 1 := by dsimp [φ]; split_ifs <;> norm_num
  let E_good : Set ((Fin m → X) × (Fin n → X)) :=
    {ω | φ ω = 0 ∧ 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2 ∧
      c_den ≤ pairSampleMarginalWeight π ω.1 ω.2 / (vecProb p ω.1 * vecProb q ω.2)}
  let E_num := {ω | Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ∩
    E_good
  have hexp_bound : ∑ ω : (Fin m → X) × (Fin n → X), (vecProb p ω.1 * vecProb q ω.2) *
      (if ω ∈ E_good then ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a' else 0) ≤
      tail / c_den := by
    have hstep1 : ∑ ω : (Fin m → X) × (Fin n → X), (vecProb p ω.1 * vecProb q ω.2) *
          (if ω ∈ E_good then ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a' else 0) ≤
        ∑ ω : (Fin m → X) × (Fin n → X), (1 - φ ω) * c_den⁻¹ * ∑ a' ∈ A,
          priorPairWeight π a' * vecProb (π.sourceDist a') ω.1 *
            vecProb (π.targetDist a') ω.2 := Finset.sum_le_sum fun ω _ ↦ by
      by_cases hmem : ω ∈ E_good
      · obtain ⟨hφz, hp_pos, hq_pos, hden_ge⟩ := id hmem
        have hm_pos : 0 < pairSampleMarginalWeight π ω.1 ω.2 :=
          lt_of_lt_of_le (mul_pos hden (mul_pos hp_pos hq_pos))
            ((le_div_iff₀ (mul_pos hp_pos hq_pos)).mp hden_ge)
        have hm_inv : (vecProb p ω.1 * vecProb q ω.2) / pairSampleMarginalWeight π ω.1 ω.2 ≤
            c_den⁻¹ := by
          rw [div_le_iff₀ hm_pos]; rw [le_div_iff₀ (mul_pos hp_pos hq_pos)] at hden_ge
          exact (mul_le_mul_of_nonneg_left hden_ge (inv_nonneg.mpr hden.le)).trans_eq'
            (by field_simp [hden.ne'])
        rw [ite_eq_left hmem, hφz, sub_zero, one_mul]
        simp only [pairPosteriorWeight, ← Finset.sum_div]
        exact (mul_le_mul_of_nonneg_right hm_inv (Finset.sum_nonneg fun a' _ ↦ mul_nonneg
          (mul_nonneg (priorPairWeight_nonneg π a') (vecProb_nonneg _ _))
          (vecProb_nonneg _ _))).trans_eq' (by ring)
      · rw [ite_eq_right hmem, mul_zero]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hφ_le1 ω)) (inv_nonneg.mpr hden.le))
          (Finset.sum_nonneg fun a' _ ↦ mul_nonneg (mul_nonneg (priorPairWeight_nonneg π a')
            (vecProb_nonneg _ _)) (vecProb_nonneg _ _))
    refine hstep1.trans ?_
    rw [show (∑ ω : (Fin m → X) × (Fin n → X), (1 - φ ω) * c_den⁻¹ * ∑ a' ∈ A,
        priorPairWeight π a' * vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2) =
      c_den⁻¹ * ∑ a' ∈ A, priorPairWeight π a' * ∑ ω : (Fin m → X) × (Fin n → X),
        vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2 * (1 - φ ω) by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a' ha' ↦ mul_le_mul_of_nonneg_left
      (hφA a' ha') (priorPairWeight_nonneg π a')) (inv_nonneg.mpr hden.le)).trans ?_
    rw [← Finset.sum_mul]
    have hsumA : ∑ a' ∈ A, priorPairWeight π a' ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) fun a _ _ ↦ priorPairWeight_nonneg π a).trans_eq
      (sum_priorPairWeight π)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumA (by positivity))
      (inv_nonneg.mpr hden.le)).trans_eq (by ring)
  have hnum_le : P.real E_num ≤ Real.sqrt (tail / c_den) := by
    have hs_pos : 0 < Real.sqrt (tail / c_den) := Real.sqrt_pos.mpr (div_pos (by positivity) hden)
    have hsum_ind : Real.sqrt (tail / c_den) * P.real E_num ≤
        ∑ ω : (Fin m → X) × (Fin n → X), (vecProb p ω.1 * vecProb q ω.2) *
          (if ω ∈ E_good then ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a' else 0) := by
      rw [prod_measureReal_eq_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hω : ω ∈ E_num
      · have hω1 : Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a' := hω.1
        rw [Set.indicator_of_mem hω, ite_eq_left hω.2]
        nlinarith [hω1.le, mul_nonneg (vecProb_nonneg p ω.1) (vecProb_nonneg q ω.2)]
      · rw [Set.indicator_of_notMem hω, mul_zero]
        exact mul_nonneg (mul_nonneg (vecProb_nonneg _ _) (vecProb_nonneg _ _))
          (by split_ifs; exacts [Finset.sum_nonneg fun a' _ ↦ pairPosteriorWeight_nonneg _ _ _ _,
            le_rfl])
    refine ((le_div_iff₀' hs_pos).mpr (hsum_ind.trans hexp_bound)).trans_eq ?_
    rw [div_eq_iff hs_pos.ne', Real.mul_self_sqrt (div_pos (by positivity) hden).le]
  have hsplit : {ω : (Fin m → X) × (Fin n → X) |
      Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ∩
      {ω | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2} ⊆ E_num ∪ {ω | φ ω ≠ 0} ∪
      {ω | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2 ∧
        pairSampleMarginalWeight π ω.1 ω.2 / (vecProb p ω.1 * vecProb q ω.2) < c_den} := by
    rintro ω ⟨h1, hp_pos, hq_pos⟩
    by_cases hφ : φ ω = 0
    · by_cases hc : c_den ≤ pairSampleMarginalWeight π ω.1 ω.2 / (vecProb p ω.1 * vecProb q ω.2)
      · exact Or.inl (Or.inl ⟨h1, hφ, hp_pos, hq_pos, hc⟩)
      · exact Or.inr ⟨hp_pos, hq_pos, not_le.mp hc⟩
    · exact Or.inl (Or.inr hφ)
  have hP_eq : P.real {ω | Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'}
      = P.real ({ω | Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ∩
          {ω | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2}) :=
    le_antisymm (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by
      filter_upwards [ae_prod_vecProb_pos p q m n] with ω hωpos hω; exact ⟨hω, hωpos⟩)))
      (measureReal_mono Set.inter_subset_left)
  rw [hP_eq]
  exact ((measureReal_mono hsplit).trans (measureReal_union_le _ _)).trans
    ((add_le_add (measureReal_union_le _ _) hdenom).trans (by linarith))

/-- Specialization of Lemma 2 (`lem:convergence rates of joint posterior`) when the true index `a`
itself carries prior mass `priorPairWeight π a ≥ Real.exp (-C * r * ε ^ 2)`. -/
theorem prob_pairPosterior_tvDist_gt_le_of_priorPairWeight [Fintype α] [Fintype X] [DecidableEq X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] (π : UDAClass α X Y) (a : α)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {C M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hprior : Real.exp (-C * (min m n : ℝ) * ε ^ 2) ≤ priorPairWeight π a) :
    let P := (Measure.pi (fun _ : Fin m ↦ (π.sourceDist a).toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ (π.targetDist a).toMeasure))
    let r : ℝ := min m n
    let A := Finset.univ.filter fun a' : α ↦
      M * ε < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
        (pmfProd (π.sourceDist a) (π.targetDist a))
    let tail := 2 * Real.exp (-r * (M * ε) ^ 2 / 8 + (Fintype.card X : ℝ) * Real.log 2)
    P.real {ω | Real.sqrt (tail / Real.exp (-C * r * ε ^ 2)) <
        ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ≤
      tail + Real.sqrt (tail / Real.exp (-C * r * ε ^ 2)) := by
  intro P r A tail; let p := π.sourceDist a; let q := π.targetDist a
  have hempty : {ω : (Fin m → X) × (Fin n → X) | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2 ∧
      pairSampleMarginalWeight π ω.1 ω.2 / (vecProb p ω.1 * vecProb q ω.2) <
        Real.exp (-C * r * ε ^ 2)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hp hq
    have hterm : priorPairWeight π a * vecProb p ω.1 * vecProb q ω.2 ≤
        pairSampleMarginalWeight π ω.1 ω.2 := Finset.single_le_sum (f := fun a' ↦
      priorPairWeight π a' * vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2)
      (fun a' _ ↦ mul_nonneg (mul_nonneg (priorPairWeight_nonneg π a') (vecProb_nonneg _ _))
        (vecProb_nonneg _ _)) (Finset.mem_univ a)
    exact hprior.trans ((le_div_iff₀ (mul_pos hp hq)).mpr (hterm.trans_eq' (by ring)))
  exact (posterior_contraction_of_denom_tail π p q hm hn (mul_nonneg hM hε) (Real.exp_pos _)
    (by rw [hempty, measureReal_empty])).trans_eq (by dsimp [r, tail]; ring)

private lemma ggvdvNeighborhood_marginal_props [Fintype α] [Fintype X] (π : UDAClass α X Y)
    {p q : PMF X} {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : Real.sqrt 2 * ε ≤ (1 / 2 : ℝ) * min (Real.sqrt (minSupportProb p))
      (Real.sqrt (minSupportProb q)))
    {a' : α} (ha' : a' ∈ ggvdvNeighborhood π p q ε) :
    p.support ⊆ (π.sourceDist a').support ∧ q.support ⊆ (π.targetDist a').support ∧
    pmfHellingerSq p (π.sourceDist a') ≤ ε ^ 2 ∧
    pmfHellingerSq q (π.targetDist a') ≤ ε ^ 2 ∧
    8 * pmfHellingerSq p (π.sourceDist a') * pmfMaxRatio p (π.sourceDist a') ≤ 8 * ε ^ 2 ∧
    8 * pmfHellingerSq q (π.targetDist a') * pmfMaxRatio q (π.targetDist a') ≤ 8 * ε ^ 2 ∧
    (∀ z ∈ p.support, (1 / 2 : ℝ) * Real.sqrt (p z).toReal ≤
      Real.sqrt (π.sourceDist a' z).toReal) ∧
    (∀ z ∈ q.support, (1 / 2 : ℝ) * Real.sqrt (q z).toReal ≤
      Real.sqrt (π.targetDist a' z).toReal) := by
  obtain ⟨hsup, hprod_bd⟩ := mem_ggvdvNeighborhood.mp ha'
  rw [support_pmfProd, support_pmfProd] at hsup
  obtain ⟨y₀, hy₀⟩ := q.support_nonempty; obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hps : p.support ⊆ (π.sourceDist a').support := fun x hx ↦ (hsup (Set.mk_mem_prod hx hy₀)).1
  have hqs : q.support ⊆ (π.targetDist a').support := fun y hy ↦ (hsup (Set.mk_mem_prod hx₀ hy)).2
  have hR1 : 1 ≤ pmfMaxRatio (pmfProd p q) (pmfProd (π.sourceDist a') (π.targetDist a')) :=
    one_le_pmfMaxRatio_of_support_subset (by
      rw [support_pmfProd, support_pmfProd]; exact Set.prod_mono hps hqs)
  have hHp := ((pmfHellingerSq_left_le_pmfProd p q (π.sourceDist a') (π.targetDist a')).trans
    (le_mul_of_one_le_right (pmfHellingerSq_nonneg _ _) hR1)).trans hprod_bd
  have hHq := ((pmfHellingerSq_right_le_pmfProd p q (π.sourceDist a') (π.targetDist a')).trans
    (le_mul_of_one_le_right (pmfHellingerSq_nonneg _ _) hR1)).trans hprod_bd
  have hKLp : 8 * pmfHellingerSq p (π.sourceDist a') * pmfMaxRatio p (π.sourceDist a') ≤
      8 * ε ^ 2 := by
    have hm := mul_le_mul (pmfHellingerSq_left_le_pmfProd p q (π.sourceDist a') (π.targetDist a'))
      (pmfMaxRatio_left_le_pmfProd hps hqs)
      (zero_le_one.trans (one_le_pmfMaxRatio_of_support_subset hps)) (pmfHellingerSq_nonneg _ _)
    linarith
  have hKLq : 8 * pmfHellingerSq q (π.targetDist a') * pmfMaxRatio q (π.targetDist a') ≤
      8 * ε ^ 2 := by
    have hm := mul_le_mul (pmfHellingerSq_right_le_pmfProd p q (π.sourceDist a')
        (π.targetDist a')) (pmfMaxRatio_right_le_pmfProd hps hqs)
      (zero_le_one.trans (one_le_pmfMaxRatio_of_support_subset hqs)) (pmfHellingerSq_nonneg _ _)
    linarith
  have hsqrt_le : ∀ (r₁ r₂ : PMF X) (z : X),
      (Real.sqrt (r₁ z).toReal - Real.sqrt (r₂ z).toReal) ^ 2 ≤ 2 * ε ^ 2 →
      Real.sqrt 2 * ε ≤ (1 / 2 : ℝ) * Real.sqrt (r₁ z).toReal →
      (1 / 2 : ℝ) * Real.sqrt (r₁ z).toReal ≤ Real.sqrt (r₂ z).toReal := fun r₁ r₂ z hsq hmin ↦ by
    have habs : |Real.sqrt (r₁ z).toReal - Real.sqrt (r₂ z).toReal| ≤ Real.sqrt 2 * ε := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hε), mul_pow,
        Real.sq_sqrt (by norm_num)]
      exact Real.sqrt_le_sqrt hsq
    linarith [(abs_le.mp habs).2]
  refine ⟨hps, hqs, hHp, hHq, hKLp, hKLq, fun z hz ↦ hsqrt_le p (π.sourceDist a') z
    ((sq_sqrt_sub_le_two_mul_pmfHellingerSq_pmfProd p q _ _ z).trans (by
      nlinarith [le_mul_of_one_le_right (pmfHellingerSq_nonneg (pmfProd p q)
        (pmfProd (π.sourceDist a') (π.targetDist a'))) hR1, hprod_bd]))
    ((hsmall.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (minSupportProb_le_of_mem_support hz))
        (by norm_num))), fun z hz ↦ hsqrt_le q (π.targetDist a') z
    ((sq_sqrt_sub_right_le_two_mul_pmfHellingerSq_pmfProd p q _ _ z).trans (by
      nlinarith [le_mul_of_one_le_right (pmfHellingerSq_nonneg (pmfProd p q)
        (pmfProd (π.sourceDist a') (π.targetDist a'))) hR1, hprod_bd]))
    ((hsmall.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (minSupportProb_le_of_mem_support hz))
        (by norm_num)))⟩

private lemma log_vecProb_prod_ratio (π : UDAClass α X Y)
    {p q : PMF X} {B : Finset α} (w : α → ℝ)
    (hsupp : ∀ a' ∈ B,
      p.support ⊆ (π.sourceDist a').support ∧ q.support ⊆ (π.targetDist a').support)
    {ω : (Fin m → X) × (Fin n → X)} (hp : 0 < vecProb p ω.1) (hq : 0 < vecProb q ω.2) :
    (∑ j : Fin m, ∑ a' ∈ B,
        w a' * Real.log ((π.sourceDist a' (ω.1 j)).toReal / (p (ω.1 j)).toReal)) +
      (∑ k : Fin n, ∑ a' ∈ B,
        w a' * Real.log ((π.targetDist a' (ω.2 k)).toReal / (q (ω.2 k)).toReal)) =
      ∑ a' ∈ B, w a' * Real.log ((vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2) /
        (vecProb p ω.1 * vecProb q ω.2)) := by
  have h1 (j : Fin m) : 0 < (p (ω.1 j)).toReal :=
    (mem_support_iff_toReal_pos p _).mp ((vecProb_pos_iff p ω.1).mp hp j)
  have h2 (k : Fin n) : 0 < (q (ω.2 k)).toReal :=
    (mem_support_iff_toReal_pos q _).mp ((vecProb_pos_iff q ω.2).mp hq k)
  rw [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a' ha' ↦ ?_
  have h1' (j : Fin m) : 0 < (π.sourceDist a' (ω.1 j)).toReal :=
    (mem_support_iff_toReal_pos _ _).mp ((hsupp a' ha').1 ((vecProb_pos_iff p ω.1).mp hp j))
  have h2' (k : Fin n) : 0 < (π.targetDist a' (ω.2 k)).toReal :=
    (mem_support_iff_toReal_pos _ _).mp ((hsupp a' ha').2 ((vecProb_pos_iff q ω.2).mp hq k))
  simp_rw [← Finset.mul_sum, ← mul_add]; congr 1
  rw [show (vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2) /
      (vecProb p ω.1 * vecProb q ω.2) =
      (∏ j : Fin m, (π.sourceDist a' (ω.1 j)).toReal / (p (ω.1 j)).toReal) *
      (∏ k : Fin n, (π.targetDist a' (ω.2 k)).toReal / (q (ω.2 k)).toReal) by
        simp only [vecProb_def, Finset.prod_div_distrib]; ring,
    Real.log_mul (Finset.prod_pos fun j _ ↦ div_pos (h1' j) (h1 j)).ne'
      (Finset.prod_pos fun k _ ↦ div_pos (h2' k) (h2 k)).ne',
    Real.log_prod (fun j _ ↦ (div_pos (h1' j) (h1 j)).ne'),
    Real.log_prod (fun k _ ↦ (div_pos (h2' k) (h2 k)).ne')]

private lemma exp_two_mul_le_exp {x y : ℝ} (h : Real.log 2 + x ≤ y) :
    2 * Real.exp x ≤ Real.exp y := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  exact Real.exp_le_exp.mpr h

private lemma sqrt_div_exp_le {num den bound : ℝ} (h : num - den ≤ 2 * bound) :
    Real.sqrt (Real.exp num / Real.exp den) ≤ Real.exp bound := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [← Real.exp_sub, ← Real.exp_nat_mul, Nat.cast_ofNat]
  exact Real.exp_le_exp.mpr h

private lemma quarter_exp_eq_exp_sub_log_four (x : ℝ) :
    (1 / 4 : ℝ) * Real.exp x = Real.exp (x - Real.log 4) := by
  rw [Real.exp_sub, Real.exp_log (by norm_num)]; ring

private lemma sqrt_div_exp_le_quarter_exp {r_e2 C_k M B₁ X_log : ℝ}
    (hre2 : 0 ≤ r_e2) (hB₁ : 0 ≤ B₁) (hdim : X_log + Real.log 32 ≤ B₁ * r_e2)
    (hM : 4 * B₁ + C_k ≤ M ^ 2 / 8) :
    Real.sqrt (2 * Real.exp (-r_e2 * M ^ 2 / 8 + X_log) / Real.exp (-C_k * r_e2)) ≤
      (1 / 4 : ℝ) * Real.exp (-B₁ * r_e2) := by
  have hlog : Real.log 2 + Real.log 16 ≤ Real.log 32 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h1 : 2 * Real.exp (-r_e2 * M ^ 2 / 8 + X_log) ≤
      Real.exp (Real.log 2 + (-r_e2 * M ^ 2 / 8 + X_log)) :=
    exp_two_mul_le_exp le_rfl
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h1 (Real.exp_pos _).le)).trans ?_
  rw [quarter_exp_eq_exp_sub_log_four]
  refine sqrt_div_exp_le ?_
  have hlog16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hmul : 4 * (B₁ * r_e2) + C_k * r_e2 ≤ r_e2 * M ^ 2 / 8 :=
    ((mul_le_mul_of_nonneg_right hM hre2).trans_eq (by ring)).trans_eq' (by ring)
  have hB_nn : 0 ≤ B₁ * r_e2 := mul_nonneg hB₁ hre2
  linarith

private lemma two_mul_exp_le_quarter_exp {r_e2 C_k M B₁ X_log : ℝ}
    (hre2 : 0 ≤ r_e2) (hB₁ : 0 ≤ B₁) (hC_k : 0 ≤ C_k)
    (hdim : X_log + Real.log 32 ≤ B₁ * r_e2) (hM : 4 * B₁ + C_k ≤ M ^ 2 / 8) :
    2 * Real.exp (-r_e2 * M ^ 2 / 8 + X_log) ≤ (1 / 4 : ℝ) * Real.exp (-B₁ * r_e2) := by
  have hlog : Real.log 2 + Real.log 4 ≤ Real.log 32 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [quarter_exp_eq_exp_sub_log_four]
  refine exp_two_mul_le_exp ?_
  have h4B : 4 * B₁ ≤ M ^ 2 / 8 := by linarith
  have hmul : 4 * (B₁ * r_e2) ≤ r_e2 * M ^ 2 / 8 :=
    ((mul_le_mul_of_nonneg_right h4B hre2).trans_eq (by ring)).trans_eq' (by ring)
  have hB_nn : 0 ≤ B₁ * r_e2 := mul_nonneg hB₁ hre2
  linarith

private lemma cut_exp_le_quarter_exp {r_e2 α_κ B₁ X_log : ℝ}
    (hre2 : 0 ≤ r_e2) (hdim : X_log + Real.log 32 ≤ B₁ * r_e2) (hX : 0 ≤ X_log)
    (hcut : 2 * B₁ ≤ α_κ) :
    Real.exp (-r_e2 * α_κ) ≤ (1 / 4 : ℝ) * Real.exp (-B₁ * r_e2) := by
  have hlog : Real.log 4 ≤ Real.log 32 := Real.log_le_log (by norm_num) (by norm_num)
  rw [quarter_exp_eq_exp_sub_log_four]
  refine Real.exp_le_exp.mpr ?_
  have hmul : (2 * B₁) * r_e2 ≤ α_κ * r_e2 := mul_le_mul_of_nonneg_right hcut hre2
  linarith

/-- General finite-`X` Lemma 2 (`lem:convergence rates of joint posterior`): under the corrected
Ghosal–Ghosh–van der Vaart (2000, Thm 2.1) neighborhood `ggvdvNeighborhood π p q ε`. -/
theorem prob_pairPosterior_tvDist_gt_le [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] (π : UDAClass α X Y) (p q : PMF X)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {C M κ ε : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) (hκ : 0 ≤ κ)
    (hmn : (m + n : ℝ) ≤ κ * (min m n : ℝ))
    (hsmall : Real.sqrt 2 * ε ≤ (1 / 2 : ℝ) * min (Real.sqrt (minSupportProb p))
      (Real.sqrt (minSupportProb q)))
    (hprior : Real.exp (-C * (min m n : ℝ) * ε ^ 2) ≤
      ∑ a' ∈ ggvdvNeighborhood π p q ε, priorPairWeight π a') :
    let P := (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure))
    let r : ℝ := min m n
    let A := Finset.univ.filter fun a' : α ↦
      M * ε < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a')) (pmfProd p q)
    let c_den := Real.exp (-(C + 10 * κ) * r * ε ^ 2)
    let α_min := min (minSupportProb p) (minSupportProb q)
    let t_cut := Real.exp (-r * α_min * κ * ε ^ 2 / 64)
    let tail := 2 * Real.exp (-r * (M * ε) ^ 2 / 8 + (Fintype.card X : ℝ) * Real.log 2)
    P.real {ω | Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ≤
      tail + Real.sqrt (tail / c_den) + t_cut := by
  classical
  intro P r A c_den α_min t_cut tail
  let B := ggvdvNeighborhood π p q ε
  refine posterior_contraction_of_denom_tail π p q hm hn (mul_nonneg hM hε) (Real.exp_pos _) ?_
  have hB_pos : 0 < ∑ a' ∈ B, priorPairWeight π a' := lt_of_lt_of_le (Real.exp_pos _) hprior
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let S_B := ∑ a' ∈ B, priorPairWeight π a'
  let w : α → ℝ := fun a' ↦ priorPairWeight π a' / S_B
  have hw (a' : α) (_ : a' ∈ B) : 0 ≤ w a' := div_nonneg (priorPairWeight_nonneg π a') hB_pos.le
  have hw1 : ∑ a' ∈ B, w a' = 1 := by simp only [w, ← Finset.sum_div]; exact div_self hB_pos.ne'
  have hB_props (a' : α) (ha' : a' ∈ B) := ggvdvNeighborhood_marginal_props π hε hsmall ha'
  let f_s : X → ℝ := fun x ↦ if x ∈ p.support then
    ∑ a' ∈ B, w a' * Real.log ((π.sourceDist a' x).toReal / (p x).toReal) else 0
  let f_t : X → ℝ := fun x ↦ if x ∈ q.support then
    ∑ a' ∈ B, w a' * Real.log ((π.targetDist a' x).toReal / (q x).toReal) else 0
  obtain ⟨hf_s_bd, hEs⟩ := avg_log_ratio_props p w hw hw1 π.sourceDist
    (fun a' ha' ↦ (hB_props a' ha').1) hε (fun a' ha' ↦ (hB_props a' ha').2.2.1)
    (fun a' ha' ↦ (hB_props a' ha').2.2.2.2.1) fun a' ha' ↦ (hB_props a' ha').2.2.2.2.2.2.1
  obtain ⟨hf_t_bd, hEt⟩ := avg_log_ratio_props q w hw hw1 π.targetDist
    (fun a' ha' ↦ (hB_props a' ha').2.1) hε (fun a' ha' ↦ (hB_props a' ha').2.2.2.1)
    (fun a' ha' ↦ (hB_props a' ha').2.2.2.2.2.1) fun a' ha' ↦ (hB_props a' ha').2.2.2.2.2.2.2
  let g_coord : Fin m ⊕ Fin n → X → ℝ := Sum.elim (fun _ ↦ f_s) (fun _ ↦ f_t)
  let F : (Fin m ⊕ Fin n → X) → ℝ := fun z ↦ ∑ i : Fin m ⊕ Fin n, g_coord i (z i)
  let c_s : ℝ := 8 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb p)
  let c_t : ℝ := 8 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb q)
  let c : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ c_s) (fun _ ↦ c_t)
  have hbd : HasBoundedDifferences F c := hasBoundedDifferences_sum_coord fun i z z' ↦ by
    cases i with
    | inl j => change |f_s z - f_s z'| ≤ c_s; exact (abs_sub _ _).trans (by
        have h1 : |f_s z| ≤ 4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb p) := by
          simpa [f_s] using hf_s_bd z
        have h2 : |f_s z'| ≤ 4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb p) := by
          simpa [f_s] using hf_s_bd z'
        have hc : c_s = 2 * (4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb p)) := by
          dsimp [c_s]; ring
        linarith)
    | inr k => change |f_t z - f_t z'| ≤ c_t; exact (abs_sub _ _).trans (by
        have h1 : |f_t z| ≤ 4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb q) := by
          simpa [f_t] using hf_t_bd z
        have h2 : |f_t z'| ≤ 4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb q) := by
          simpa [f_t] using hf_t_bd z'
        have hc : c_t = 2 * (4 * Real.sqrt 2 * ε / Real.sqrt (minSupportProb q)) := by
          dsimp [c_t]; ring
        linarith)
  let μ : Fin m ⊕ Fin n → Measure X := Sum.elim (fun _ ↦ p.toMeasure) (fun _ ↦ q.toMeasure)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ match i with
    | .inl _ => inferInstanceAs (IsProbabilityMeasure p.toMeasure)
    | .inr _ => inferInstanceAs (IsProbabilityMeasure q.toMeasure)
  have hF_meas : Measurable F := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hInt : -9 * κ * r * ε ^ 2 ≤ ∫ z, F z ∂Measure.pi μ := by
    have hf_int (i : Fin m ⊕ Fin n) : (∫ z, g_coord i (z i) ∂Measure.pi μ) = match i with
        | .inl _ => ∑ x : X, (p x).toReal * f_s x
        | .inr _ => ∑ x : X, (q x).toReal * f_t x := by
      have hm0 : Measurable (g_coord i) := fun _ _ ↦ (Set.toFinite _).measurableSet
      rw [integral_comp_eval hm0.aestronglyMeasurable, integral_fintype Integrable.of_finite]
      cases i <;> exact Finset.sum_congr rfl fun x _ ↦ by
        first
        | (change ((p.toMeasure {x}).toReal) * f_s x = _
           rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)])
        | (change ((q.toMeasure {x}).toReal) * f_t x = _
           rw [PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)])
    rw [show (∫ z, F z ∂Measure.pi μ) =
        ∑ i : Fin m ⊕ Fin n, ∫ z, g_coord i (z i) ∂Measure.pi μ from
      integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    simp_rw [hf_int, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hEs hm_pos.le, mul_le_mul_of_nonneg_left hEt hn_pos.le,
      hmn, sq_nonneg ε]
  have hmcd := @HasBoundedDifferences.measureReal_sub_integral_le_neg_le _ _ _ _ μ hprob F hF_meas
    c hbd (κ * r * ε ^ 2) (mul_nonneg (mul_nonneg hκ hr_pos.le) (sq_nonneg ε))
  have hsum_c : ∑ i : Fin m ⊕ Fin n, c i ^ 2 = (m : ℝ) * (128 * ε ^ 2 / minSupportProb p) +
      (n : ℝ) * (128 * ε ^ 2 / minSupportProb q) := by
    rw [Fintype.sum_sum_type]; simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show c_s ^ 2 = 128 * ε ^ 2 / minSupportProb p by dsimp [c_s]; rw [div_pow, mul_pow,
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (minSupportProb_pos p).le]; norm_num,
      show c_t ^ 2 = 128 * ε ^ 2 / minSupportProb q by dsimp [c_t]; rw [div_pow, mul_pow,
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (minSupportProb_pos q).le]; norm_num]
  have hα_pos : 0 < α_min := lt_min (minSupportProb_pos p) (minSupportProb_pos q)
  have hsum_bd : ∑ i : Fin m ⊕ Fin n, c i ^ 2 ≤ 128 * κ * r * ε ^ 2 / α_min := by
    rw [hsum_c]
    have h1 := add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (show 0 ≤ 128 * ε ^ 2 by positivity)
        hα_pos (min_le_left _ _)) hm_pos.le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (show 0 ≤ 128 * ε ^ 2 by positivity)
        hα_pos (min_le_right _ _)) hn_pos.le)
    rw [← add_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hmn (by positivity)).trans_eq (by ring))
  have hexp_tail : Real.exp (-2 * (κ * r * ε ^ 2) ^ 2 / ∑ i, c i ^ 2) ≤ t_cut := by
    by_cases hsum0 : ∑ i : Fin m ⊕ Fin n, c i ^ 2 = 0
    · have hε0 : ε = 0 := by
        have h1 : (m : ℝ) * (128 * ε ^ 2 / minSupportProb p) = 0 := by
          have := minSupportProb_pos p; have := minSupportProb_pos q; rw [hsum_c] at hsum0
          linarith [show 0 ≤ (m : ℝ) * (128 * ε ^ 2 / minSupportProb p) by positivity,
            show 0 ≤ (n : ℝ) * (128 * ε ^ 2 / minSupportProb q) by positivity]
        rwa [mul_eq_zero, or_iff_right hm_pos.ne', div_eq_zero_iff,
          or_iff_left (minSupportProb_pos p).ne', mul_eq_zero, or_iff_right (by norm_num),
          sq_eq_zero_iff] at h1
      subst hε0; simp [hsum0, t_cut]
    · have hsum_pos : 0 < ∑ i : Fin m ⊕ Fin n, c i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
      refine Real.exp_le_exp.mpr ((div_le_iff₀ hsum_pos).mpr ?_)
      have h1 : (-r * α_min * κ * ε ^ 2 / 64) * (128 * κ * r * ε ^ 2 / α_min) =
          -2 * (κ * r * ε ^ 2) ^ 2 := by field_simp [hα_pos.ne']; ring
      have hnonpos : -r * α_min * κ * ε ^ 2 / 64 ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
        nlinarith [mul_nonneg (mul_nonneg hr_pos.le hα_pos.le) (mul_nonneg hκ (sq_nonneg ε))]
      nlinarith [mul_le_mul_of_nonpos_left hsum_bd hnonpos]
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ X)).symm
  have hmp : MeasurePreserving e P (Measure.pi μ) := by
    have : ∀ i : Fin m ⊕ Fin n, SigmaFinite (μ i) := fun i ↦ by cases i <;> infer_instance
    simpa [P, μ, e] using measurePreserving_sumPiEquivProdPi_symm μ
  have hsub_ev : {ω : (Fin m → X) × (Fin n → X) | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2 ∧
      pairSampleMarginalWeight π ω.1 ω.2 / (vecProb p ω.1 * vecProb q ω.2) < c_den} ⊆
      e ⁻¹' {z | F z - ∫ z', F z' ∂Measure.pi μ ≤ -(κ * r * ε ^ 2)} := by
    rintro ⟨xs, xt⟩ ⟨hp_pos, hq_pos, hden_lt⟩
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    have hB_supp : ∀ a' ∈ B, p.support ⊆ (π.sourceDist a').support ∧
        q.support ⊆ (π.targetDist a').support := fun a' ha' ↦
      ⟨(hB_props a' ha').1, (hB_props a' ha').2.1⟩
    have hF_eq : F (e (xs, xt)) = ∑ a' ∈ B, w a' *
        Real.log ((vecProb (π.sourceDist a') xs * vecProb (π.targetDist a') xt) /
          (vecProb p xs * vecProb q xt)) := by
      have h1 := (vecProb_pos_iff p xs).mp hp_pos
      have h2 := (vecProb_pos_iff q xt).mp hq_pos
      have hFe : F (e (xs, xt)) = (∑ j : Fin m, f_s (xs j)) + ∑ k : Fin n, f_t (xt k) := by
        dsimp only [F, g_coord, e]
        rw [Fintype.sum_sum_type]; rfl
      have hfs : ∑ j : Fin m, f_s (xs j) = ∑ j : Fin m, ∑ a' ∈ B,
          w a' * Real.log ((π.sourceDist a' (xs j)).toReal / (p (xs j)).toReal) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [f_s]; exact ite_eq_left (h1 j)
      have hft : ∑ k : Fin n, f_t (xt k) = ∑ k : Fin n, ∑ a' ∈ B,
          w a' * Real.log ((π.targetDist a' (xt k)).toReal / (q (xt k)).toReal) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp only [f_t]; exact ite_eq_left (h2 k)
      rw [hFe, hfs, hft]
      exact @log_vecProb_prod_ratio α X Y m n π p q B w hB_supp (xs, xt) hp_pos hq_pos
    let R := fun a' : α ↦ (vecProb (π.sourceDist a') xs * vecProb (π.targetDist a') xt) /
      (vecProb p xs * vecProb q xt)
    have hR_pos : ∀ a' ∈ B, 0 < R a' := fun a' ha' ↦ div_pos (mul_pos
      ((vecProb_pos_iff _ _).mpr fun j ↦ (hB_supp a' ha').1 ((vecProb_pos_iff p xs).mp hp_pos j))
      ((vecProb_pos_iff _ _).mpr fun k ↦ (hB_supp a' ha').2 ((vecProb_pos_iff q xt).mp hq_pos k)))
      (mul_pos hp_pos hq_pos)
    have hsum_R_pos : 0 < ∑ a' ∈ B, w a' * R a' := by
      obtain ⟨a₀, ha₀, hw₀⟩ : ∃ a₀ ∈ B, 0 < w a₀ := by
        by_contra hno; push Not at hno
        have h0 : ∑ a' ∈ B, w a' = 0 := Finset.sum_eq_zero fun a' ha' ↦
          le_antisymm (hno a' ha') (hw a' ha')
        linarith
      exact Finset.sum_pos' (fun a' ha' ↦ mul_nonneg (hw a' ha') (hR_pos a' ha').le)
        ⟨a₀, ha₀, mul_pos hw₀ (hR_pos a₀ ha₀)⟩
    have hjens : ∑ a' ∈ B, w a' * Real.log (R a') ≤ Real.log (∑ a' ∈ B, w a' * R a') := by
      simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
        (fun a' ha' ↦ hw a' ha') hw1 (fun a' ha' ↦ hR_pos a' ha')
    have hsum_R_le : ∑ a' ∈ B, w a' * R a' ≤
        (pairSampleMarginalWeight π xs xt / (vecProb p xs * vecProb q xt)) / S_B := by
      have hnum : (∑ a' ∈ B, priorPairWeight π a' * vecProb (π.sourceDist a') xs *
          vecProb (π.targetDist a') xt) ≤ pairSampleMarginalWeight π xs xt :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun a' _ _ ↦
          mul_nonneg (mul_nonneg (priorPairWeight_nonneg π a') (vecProb_nonneg _ _))
            (vecProb_nonneg _ _)
      have heq : (∑ a' ∈ B, w a' * R a') = (∑ a' ∈ B, priorPairWeight π a' *
          vecProb (π.sourceDist a') xs * vecProb (π.targetDist a') xt) /
            ((vecProb p xs * vecProb q xt) * S_B) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a' _ ↦ ?_; dsimp [w, R]; ring
      rw [heq, div_div]
      exact div_le_div_of_nonneg_right hnum (mul_pos (mul_pos hp_pos hq_pos) hB_pos).le
    have hm_pos : 0 < pairSampleMarginalWeight π xs xt / (vecProb p xs * vecProb q xt) :=
      lt_of_lt_of_le (mul_pos hsum_R_pos hB_pos) ((le_div_iff₀ hB_pos).mp hsum_R_le)
    have hB_exp : Real.exp (-C * r * ε ^ 2) ≤ S_B := by simpa [S_B, B, r] using hprior
    have hlog_bd : F (e (xs, xt)) ≤ -(C + 10 * κ) * r * ε ^ 2 + C * r * ε ^ 2 := by
      have hlog1 := (hF_eq ▸ hjens).trans (Real.log_le_log hsum_R_pos hsum_R_le)
      rw [Real.log_div hm_pos.ne' hB_pos.ne'] at hlog1
      have hlog2 : Real.log (pairSampleMarginalWeight π xs xt / (vecProb p xs * vecProb q xt)) <
          -(C + 10 * κ) * r * ε ^ 2 := by
        simpa [c_den, Real.log_exp] using Real.log_lt_log hm_pos hden_lt
      have hlog3 : -C * r * ε ^ 2 ≤ Real.log S_B := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hB_exp
      linarith
    linarith
  have hmeas_F : MeasurableSet {z : Fin m ⊕ Fin n → X |
      F z - ∫ z', F z' ∂Measure.pi μ ≤ -(κ * r * ε ^ 2)} := (Set.toFinite _).measurableSet
  refine (measureReal_mono hsub_ev).trans ?_
  rw [show ((Measure.pi fun _ : Fin m ↦ p.toMeasure).prod
      (Measure.pi fun _ : Fin n ↦ q.toMeasure)) = P from rfl]
  rw [Measure.real, hmp.measure_preimage hmeas_F.nullMeasurableSet, ← Measure.real]
  exact hmcd.trans hexp_tail

/-- Exponential form of finite-`X` Lemma 2 (`lem:convergence rates of joint posterior`): above the
explicit dimension-and-concentration threshold on $r \varepsilon^2$, the total posterior tail
probability is bounded by a single exponential $\exp(-B_1 r \varepsilon^2)$. -/
theorem prob_pairPosterior_tvDist_gt_le_exp [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] (π : UDAClass α X Y) (p q : PMF X)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {C M κ ε : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) (hκ : 0 ≤ κ)
    (hmn : (m + n : ℝ) ≤ κ * (min m n : ℝ))
    (hsmall : Real.sqrt 2 * ε ≤ (1 / 2 : ℝ) * min (Real.sqrt (minSupportProb p))
      (Real.sqrt (minSupportProb q)))
    (hprior : Real.exp (-C * (min m n : ℝ) * ε ^ 2) ≤
      ∑ a' ∈ ggvdvNeighborhood π p q ε, priorPairWeight π a')
    {B₁ B₂ : ℝ} (hB₁_pos : 0 < B₁)
    (hM_thresh : 4 * B₁ + (C + 10 * κ) ≤ M ^ 2 / 8)
    (hB₂ : 2 * B₂ + (C + 10 * κ) ≤ M ^ 2 / 8 - B₁)
    (hB₁_cut : 2 * B₁ ≤ min (minSupportProb p) (minSupportProb q) * κ / 64)
    (hdim : ((Fintype.card X : ℝ) * Real.log 2 + Real.log 32) / B₁ ≤ (min m n : ℝ) * ε ^ 2) :
    let P := (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure))
    let r : ℝ := min m n
    let A := Finset.univ.filter fun a' : α ↦
      M * ε < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a')) (pmfProd p q)
    P.real {ω | Real.exp (-B₂ * r * ε ^ 2) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ≤
      Real.exp (-B₁ * r * ε ^ 2) := by
  intro P r A
  let c_den := Real.exp (-(C + 10 * κ) * r * ε ^ 2)
  let α_min := min (minSupportProb p) (minSupportProb q)
  let t_cut := Real.exp (-r * α_min * κ * ε ^ 2 / 64)
  let tail := 2 * Real.exp (-r * (M * ε) ^ 2 / 8 + (Fintype.card X : ℝ) * Real.log 2)
  have hmain : P.real {ω | Real.sqrt (tail / c_den) <
      ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ≤
      tail + Real.sqrt (tail / c_den) + t_cut :=
    prob_pairPosterior_tvDist_gt_le π p q hm hn hε hM hκ hmn hsmall hprior
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hre2_nn : 0 ≤ r * ε ^ 2 := mul_nonneg hr_nn (sq_nonneg ε)
  have hdim_exp : (Fintype.card X : ℝ) * Real.log 2 + Real.log 32 ≤ B₁ * (r * ε ^ 2) := by
    have h := (div_le_iff₀ hB₁_pos).mp hdim; dsimp [r] at h ⊢; linarith
  have hX_nn : 0 ≤ (Fintype.card X : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hC_nn : 0 ≤ C := by
    have hB_le : ∑ a' ∈ ggvdvNeighborhood π p q ε, priorPairWeight π a' ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        priorPairWeight_nonneg _ _).trans_eq (sum_priorPairWeight π)
    by_contra hC
    have hlt : 0 < -C * r * ε ^ 2 := by
      rcases eq_or_lt_of_le hε with rfl | hε_pos
      · simp at hdim; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 32)]
      · exact mul_pos (mul_pos (neg_pos.mpr (not_le.mp hC)) (by dsimp [r]; positivity))
          (sq_pos_of_pos hε_pos)
    have h1 : 1 < Real.exp (-C * r * ε ^ 2) := Real.one_lt_exp_iff.mpr hlt
    dsimp [r] at h1; linarith
  have htail_rw : tail = 2 * Real.exp (-(r * ε ^ 2) * M ^ 2 / 8 +
      (Fintype.card X : ℝ) * Real.log 2) := by
    dsimp [tail]; ring_nf
  have hcden_rw : c_den = Real.exp (-(C + 10 * κ) * (r * ε ^ 2)) := by
    dsimp [c_den]; ring_nf
  have hsqrt_le : Real.sqrt (tail / c_den) ≤ Real.exp (-B₂ * r * ε ^ 2) := by
    rw [htail_rw, hcden_rw, show -B₂ * r * ε ^ 2 = -B₂ * (r * ε ^ 2) by ring]
    have h1 : 2 * Real.exp (-(r * ε ^ 2) * M ^ 2 / 8 + (Fintype.card X : ℝ) * Real.log 2) ≤
        Real.exp (Real.log 2 + (-(r * ε ^ 2) * M ^ 2 / 8 +
          (Fintype.card X : ℝ) * Real.log 2)) := exp_two_mul_le_exp le_rfl
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h1 (Real.exp_pos _).le)).trans ?_
    refine sqrt_div_exp_le ?_
    have hlog2 : Real.log 2 ≤ Real.log 32 := Real.log_le_log (by norm_num) (by norm_num)
    have hmul : 2 * B₂ * (r * ε ^ 2) + (C + 10 * κ) * (r * ε ^ 2) ≤
        (r * ε ^ 2) * M ^ 2 / 8 - B₁ * (r * ε ^ 2) :=
      ((mul_le_mul_of_nonneg_right hB₂ hre2_nn).trans_eq (by ring)).trans_eq' (by ring)
    have hsub1 : (C + 10 * κ) * (r * ε ^ 2) = - -((C + 10 * κ) * (r * ε ^ 2)) := by ring
    linarith
  have hsqrt_le2 : Real.sqrt (tail / c_den) ≤ (1 / 4 : ℝ) * Real.exp (-B₁ * r * ε ^ 2) := by
    rw [htail_rw, hcden_rw, show -B₁ * r * ε ^ 2 = -B₁ * (r * ε ^ 2) by ring]
    exact sqrt_div_exp_le_quarter_exp hre2_nn hB₁_pos.le hdim_exp hM_thresh
  have htail_le : tail ≤ (1 / 4 : ℝ) * Real.exp (-B₁ * r * ε ^ 2) := by
    rw [htail_rw, show -B₁ * r * ε ^ 2 = -B₁ * (r * ε ^ 2) by ring]
    exact two_mul_exp_le_quarter_exp hre2_nn hB₁_pos.le (by positivity) hdim_exp hM_thresh
  have hcut_le : t_cut ≤ (1 / 4 : ℝ) * Real.exp (-B₁ * r * ε ^ 2) := by
    rw [show t_cut = Real.exp (-(r * ε ^ 2) * (α_min * κ / 64)) by dsimp [t_cut]; ring_nf,
      show -B₁ * r * ε ^ 2 = -B₁ * (r * ε ^ 2) by ring]
    exact cut_exp_le_quarter_exp hre2_nn hdim_exp hX_nn hB₁_cut
  have hmono :
      P.real {ω | Real.exp (-B₂ * r * ε ^ 2) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} ≤
      P.real {ω | Real.sqrt (tail / c_den) < ∑ a' ∈ A, pairPosteriorWeight π ω.1 ω.2 a'} :=
    measureReal_mono fun ω hω ↦ lt_of_le_of_lt hsqrt_le hω
  exact hmono.trans (hmain.trans (by
    linarith [htail_le, hsqrt_le2, hcut_le, Real.exp_pos (-B₁ * r * ε ^ 2)]))

end Papers.arxiv_2507_06552

end
