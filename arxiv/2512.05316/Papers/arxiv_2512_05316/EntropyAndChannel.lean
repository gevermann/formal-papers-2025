module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Essaid Mohamed,
   "Foundations of information theory for coding theory", arXiv:2512.05316 (v1),
   https://arxiv.org/abs/2512.05316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Measures, Base-$r$ Shannon Entropy, and Discrete Channel Mutual Information

Formalization of Sections 1 and 2 (entropy, conditional entropy, mutual information, and channel
capacity) of El Mahdi Mouloua and Essaid Mohamed,
*Foundations of information theory for coding theory* (`arXiv:2512.05316v1`).

## Main declarations

- `Papers.«arxiv-2512.05316».IsInformationMeasure`,
  `Papers.«arxiv-2512.05316».exists_logb_eq_of_isInformationMeasure`,
  `Papers.«arxiv-2512.05316».existsUnique_logb_eq_of_isInformationMeasure`,
  `Papers.«arxiv-2512.05316».neg_logb_isInformationMeasure`,
  `Papers.«arxiv-2512.05316».antitone_information_measure_dichotomy`,
  `Papers.«arxiv-2512.05316».isInformationMeasure_of_antitone_ne_zero`: axiomatic characterization
  of continuous, strictly decreasing, multiplicative-to-additive information functions on `(0, 1]`
  as $H(x) = -\log_r(x)$ for a unique base $r > 1$, together with the weak-antitonicity dichotomy.
- `Papers.«arxiv-2512.05316».shannonEntropyBase`,
  `Papers.«arxiv-2512.05316».shannonEntropyBase_eq_sum_neg_mul_logb`,
  `Papers.«arxiv-2512.05316».shannonEntropyBase_eq_sum_ite_mul_info`,
  `Papers.«arxiv-2512.05316».shannonEntropyBase_eq_sum_mul_info`,
  `Papers.«arxiv-2512.05316».bernoulliPMF`,
  `Papers.«arxiv-2512.05316».toMeasure_bernoulliPMF`,
  `Papers.«arxiv-2512.05316».shannonEntropyBase_two_bernoulliPMF`,
  `Papers.«arxiv-2512.05316».shannonEntropyReal_bernoulliMeasure_div_log_two`: base-$r$ discrete
  Shannon entropy $H_r(X) = \sum_i p_i H(p_i) = -\sum_i p_i \log_r(p_i)$ and binary entropy $H_2(X)$
  bridged to `ProbabilityTheory.bernoulliMeasure`.
- `Papers.«arxiv-2512.05316».backwardChannel`,
  `Papers.«arxiv-2512.05316».sum_channelJointPMF_snd`,
  `Papers.«arxiv-2512.05316».sum_channelJointPMF_fst`,
  `Papers.«arxiv-2512.05316».inputEntropy`, `Papers.«arxiv-2512.05316».outputEntropy`,
  `Papers.«arxiv-2512.05316».condEntropyGivenOutput`,
  `Papers.«arxiv-2512.05316».condEntropyInGivenOut`,
  `Papers.«arxiv-2512.05316».condEntropyOutGivenIn`,
  `Papers.«arxiv-2512.05316».condEntropyInGivenOut_eq_double_sum`,
  `Papers.«arxiv-2512.05316».condEntropyOutGivenIn_eq_double_sum`,
  `Papers.«arxiv-2512.05316».condEntropyInGivenOut_two_eq_pmfCondEntropy`,
  `Papers.«arxiv-2512.05316».mutualInfoOutGivenIn`,
  `Papers.«arxiv-2512.05316».mutualInfoInGivenOut`,
  `Papers.«arxiv-2512.05316».mutualInfo_symmetry`,
  `Papers.«arxiv-2512.05316».mutualInfoOutGivenIn_eq_channelMutualInfo_mul`,
  `Papers.«arxiv-2512.05316».channelCapacityBase`,
  `Papers.«arxiv-2512.05316».isGreatest_range_mutualInfoInGivenOut`,
  `Papers.«arxiv-2512.05316».exists_max_mutualInfoInGivenOut`: Bayes backward channel, channel
  marginals, double-sum conditional entropies, `pmfCondEntropy` bridge, mutual information symmetry
  $I(R, S) = H(R) - H(R \mid S) = H(S) - H(S \mid R)$, and capacity attainment $C = \max I(S, R)$.

## Source correspondence

In `Lecture_note.tex` (`arXiv:2512.05316v1`):
- Section 1, conditions `(a)`–`(b)` (lines 37–45) & Proposition (lines 61–72):
  `IsInformationMeasure`, `exists_logb_eq_of_isInformationMeasure`,
  `existsUnique_logb_eq_of_isInformationMeasure`, `neg_logb_isInformationMeasure`,
  `antitone_information_measure_dichotomy`, `isInformationMeasure_of_antitone_ne_zero`.
- Section 1, Definition `\label{def1}` (lines 77–82) & binary entropy (lines 84–90):
  `shannonEntropyBase`, `shannonEntropyBase_eq_sum_neg_mul_logb`,
  `shannonEntropyBase_eq_sum_ite_mul_info`, `shannonEntropyBase_eq_sum_mul_info`,
  `bernoulliPMF`, `toMeasure_bernoulliPMF`, `shannonEntropyBase_two_bernoulliPMF`,
  `shannonEntropyReal_bernoulliMeasure_div_log_two`.
- Section 2, forward/backward/joint probabilities (lines 94–98), Definition (lines 99–105),
  conditional entropies (lines 107–118), mutual information (lines 119–120), and channel
  capacity (line 121): `backwardChannel`, `sum_channelJointPMF_snd`, `sum_channelJointPMF_fst`,
  `inputEntropy`, `outputEntropy`, `condEntropyGivenOutput`, `condEntropyInGivenOut`,
  `condEntropyOutGivenIn`, `condEntropyInGivenOut_eq_double_sum`,
  `condEntropyOutGivenIn_eq_double_sum`, `condEntropyInGivenOut_two_eq_pmfCondEntropy`,
  `mutualInfoOutGivenIn`, `mutualInfoInGivenOut`, `mutualInfo_symmetry`,
  `mutualInfoOutGivenIn_two_eq_channelMutualInfo`, `mutualInfoOutGivenIn_eq_channelMutualInfo_mul`,
  `channelCapacityBase`, `channelCapacityBase_two_eq_infoCapacity`,
  `isGreatest_range_mutualInfoInGivenOut`, `exists_max_mutualInfoInGivenOut`.

## Formalization notes

1. Section 1 (`Lecture_note.tex:43, 61-72`) phrases condition `(a)` as "a continuous decreasing
   function" without explicitly excluding constant zero; `IsInformationMeasure` requires strict
   antitonicity on `(0, 1]` so that the scaling constant $\lambda > 0$ yields a base $r > 1$,
   while `antitone_information_measure_dichotomy` and `isInformationMeasure_of_antitone_ne_zero`
   formalize the weak-antitonicity dichotomy.
2. Section 2 (`Lecture_note.tex:113, 117`) prints the symbol values $r_j$ and $s_j$ instead of
   the marginal probabilities $\varphi_j$ and $\phi_i$ in the sums for $H(S \mid R)$ and
   $H(R \mid S)$; `condEntropyInGivenOut` and `condEntropyOutGivenIn` weight by the marginal
   probabilities so that `mutualInfo_symmetry` holds.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2512_05316

/-! ### Axiomatic Characterization of Information Measure -/

section InformationMeasure

/-- A real-valued function `H : ℝ → ℝ` is an information measure on `(0, 1]` if it is continuous
and strictly decreasing on `(0, 1]`, vanishes at `1`, and converts multiplication of
probabilities in `(0, 1]` into addition of information: `H (u * v) = H u + H v`. -/
@[expose] def IsInformationMeasure (H : ℝ → ℝ) : Prop :=
  ContinuousOn H (Set.Ioc 0 1) ∧
    StrictAntiOn H (Set.Ioc 0 1) ∧
    H 1 = 0 ∧
    ∀ u ∈ Set.Ioc 0 1, ∀ v ∈ Set.Ioc 0 1, H (u * v) = H u + H v

/-- Definitional unfolding of `IsInformationMeasure`. -/
lemma isInformationMeasure_def (H : ℝ → ℝ) :
    IsInformationMeasure H =
      (ContinuousOn H (Set.Ioc 0 1) ∧
        StrictAntiOn H (Set.Ioc 0 1) ∧
        H 1 = 0 ∧
        ∀ u ∈ Set.Ioc 0 1, ∀ v ∈ Set.Ioc 0 1, H (u * v) = H u + H v) := rfl

/-- Equivalence characterization of `IsInformationMeasure`. -/
@[simp, grind =]
theorem isInformationMeasure_iff {H : ℝ → ℝ} :
    IsInformationMeasure H ↔
      ContinuousOn H (Set.Ioc 0 1) ∧
        StrictAntiOn H (Set.Ioc 0 1) ∧
        H 1 = 0 ∧
        ∀ u ∈ Set.Ioc 0 1, ∀ v ∈ Set.Ioc 0 1, H (u * v) = H u + H v := Iff.rfl

/-- Every information measure `H` takes nonnegative values on `(0, 1]`. -/
theorem IsInformationMeasure.nonneg {H : ℝ → ℝ} (hH : IsInformationMeasure H)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 ≤ H x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact le_of_eq hH.2.2.1.symm
  · exact le_of_lt (hH.2.2.1 ▸ hH.2.1 hx ⟨zero_lt_one, le_rfl⟩ hlt)

private lemma exp_neg_mem_Ioc {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Ioc 0 1 :=
  ⟨Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

private lemma cauchy_nonneg_nat_mul {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hgadd : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    g ((n : ℝ) * t) = (n : ℝ) * g t := by
  induction n with
  | zero => simp [hg0]
  | succ k ih =>
    have hk : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht
    rw [Nat.cast_succ, add_mul, one_mul, hgadd ((k : ℝ) * t) t hk ht, ih]
    ring

private lemma cauchy_nonneg_rat_div {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hgadd : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t)
    (m n : ℕ) (hn : 0 < n) :
    g ((m : ℝ) / (n : ℝ)) = ((m : ℝ) / (n : ℝ)) * g 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiv_nonneg : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)
  have h1 := cauchy_nonneg_nat_mul hg0 hgadd n hdiv_nonneg
  rw [mul_div_cancel₀ _ hn_ne] at h1
  have h2 := cauchy_nonneg_nat_mul hg0 hgadd m zero_le_one
  rw [mul_one] at h2
  rw [h2] at h1
  calc g ((m : ℝ) / (n : ℝ))
      = ((n : ℝ) * g ((m : ℝ) / (n : ℝ))) / (n : ℝ) := (mul_div_cancel_left₀ _ hn_ne).symm
    _ = ((m : ℝ) * g 1) / (n : ℝ) := by rw [h1]
    _ = ((m : ℝ) / (n : ℝ)) * g 1 := by ring

private lemma cauchy_nonneg_linear {g : ℝ → ℝ} (hgcont : ContinuousOn g (Set.Ici 0))
    (hg0 : g 0 = 0) (hgadd : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t)
    {t : ℝ} (ht : 0 ≤ t) :
    g t = g 1 * t := by
  let q : ℕ → ℝ := fun k ↦ (⌊((k + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hq_mem : ∀ k : ℕ, q k ∈ Set.Ici (0 : ℝ) := fun k ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq_tendsto : Filter.Tendsto q Filter.atTop (nhds t) := by
    have hlow : ∀ k : ℕ, t - 1 / ((k + 1 : ℕ) : ℝ) ≤ q k := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hfloor : ((k + 1 : ℕ) : ℝ) * t - 1 ≤ (⌊((k + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) :=
        le_of_lt (Nat.sub_one_lt_floor _)
      have hdiv := div_le_div_of_nonneg_right hfloor hk_pos.le
      rwa [sub_div, mul_div_cancel_left₀ _ hk_pos.ne'] at hdiv
    have hhigh : ∀ k : ℕ, q k ≤ t := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [div_le_iff₀ hk_pos]
      exact (Nat.floor_le (mul_nonneg hk_pos.le ht)).trans_eq (mul_comm _ _)
    have ht_sub : Filter.Tendsto (fun k : ℕ ↦ t - 1 / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds t) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_sub tendsto_const_nhds hlow hhigh
  have hgq : ∀ k : ℕ, g (q k) = g 1 * q k := fun k ↦ by
    rw [cauchy_nonneg_rat_div hg0 hgadd _ (k + 1) (Nat.succ_pos k), mul_comm]
  have hlim1 : Filter.Tendsto (fun k : ℕ ↦ g (q k)) Filter.atTop (nhds (g t)) :=
    (hgcont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tendsto
      (Filter.Eventually.of_forall hq_mem))
  have hlim2 : Filter.Tendsto (fun k : ℕ ↦ g 1 * q k) Filter.atTop (nhds (g 1 * t)) :=
    tendsto_const_nhds.mul hq_tendsto
  simp_rw [hgq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Characterization of Shannon's information measure**: every function `H : ℝ → ℝ` satisfying
`IsInformationMeasure H` on `(0, 1]` has the form `H x = -Real.logb r x` for a real base `r > 1`.
-/
theorem exists_logb_eq_of_isInformationMeasure {H : ℝ → ℝ} (hH : IsInformationMeasure H) :
    ∃ r : ℝ, 1 < r ∧ ∀ x ∈ Set.Ioc 0 1, H x = -Real.logb r x := by
  let g : ℝ → ℝ := fun t ↦ H (Real.exp (-t))
  have hgcont : ContinuousOn g (Set.Ici 0) :=
    hH.1.comp (Real.continuous_exp.comp continuous_neg).continuousOn
      (fun _ ht ↦ exp_neg_mem_Ioc ht)
  have hg0 : g 0 = 0 := by simp [g, hH.2.2.1]
  have hgadd : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t := fun s t hs ht ↦ by
    dsimp [g]
    rw [neg_add, Real.exp_add]
    exact hH.2.2.2 _ (exp_neg_mem_Ioc hs) _ (exp_neg_mem_Ioc ht)
  have hglin : ∀ t : ℝ, 0 ≤ t → g t = g 1 * t :=
    fun _ ht ↦ cauchy_nonneg_linear hgcont hg0 hgadd ht
  have hlam_pos : 0 < g 1 := by
    have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgt := hH.2.1 (exp_neg_mem_Ioc zero_le_one) ⟨zero_lt_one, le_rfl⟩ he1
    rw [hH.2.2.1] at hgt
    exact hgt
  refine ⟨Real.exp ((g 1)⁻¹), Real.one_lt_exp_iff.mpr (inv_pos.mpr hlam_pos), fun x hx ↦ ?_⟩
  have hneglog_nonneg : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  have hexp_eq : Real.exp (-(-Real.log x)) = x := by
    rw [neg_neg, Real.exp_log hx.1]
  calc H x = g (-Real.log x) := by dsimp [g]; rw [hexp_eq]
    _ = g 1 * (-Real.log x) := hglin _ hneglog_nonneg
    _ = -(Real.log x / (g 1)⁻¹) := by
      rw [div_inv_eq_mul, mul_comm, neg_mul]
    _ = -Real.logb (Real.exp ((g 1)⁻¹)) x := by
      rw [Real.logb, Real.log_exp]

/-- Conversely, for any base `r > 1`, the negative base-`r` logarithm `fun x ↦ -Real.logb r x`
is an `IsInformationMeasure` on `(0, 1]`. -/
theorem neg_logb_isInformationMeasure {r : ℝ} (hr : 1 < r) :
    IsInformationMeasure (fun x : ℝ ↦ -Real.logb r x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x / Real.log r) (Set.Ioc 0 1) :=
      (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioc 0 1) ↦ hx.1.ne').div_const _
    simpa [Real.logb] using hcont.neg
  · intro x hx y hy hxy
    dsimp only
    rw [neg_lt_neg_iff]
    exact Real.logb_lt_logb hr hx.1 hxy
  · simp [Real.logb]
  · intro u hu v hv
    dsimp only
    rw [Real.logb_mul hu.1.ne' hv.1.ne', neg_add]

private lemma exp_neg_linear_of_mul {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Set.Ioc 0 1)) (h1 : H 1 = 0)
    (hmul : ∀ u ∈ Set.Ioc 0 1, ∀ v ∈ Set.Ioc 0 1, H (u * v) = H u + H v)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    H x = H (Real.exp (-1)) * (-Real.log x) := by
  let g : ℝ → ℝ := fun t ↦ H (Real.exp (-t))
  have hgcont : ContinuousOn g (Set.Ici 0) :=
    hcont.comp (Real.continuous_exp.comp continuous_neg).continuousOn
      (fun _ ht ↦ exp_neg_mem_Ioc ht)
  have hg0 : g 0 = 0 := by simp [g, h1]
  have hgadd : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t := fun s t hs ht ↦ by
    dsimp [g]
    rw [neg_add, Real.exp_add]
    exact hmul _ (exp_neg_mem_Ioc hs) _ (exp_neg_mem_Ioc ht)
  have hneglog_nonneg : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  have hexp_eq : Real.exp (-(-Real.log x)) = x := by
    rw [neg_neg, Real.exp_log hx.1]
  calc H x = g (-Real.log x) := by dsimp [g]; rw [hexp_eq]
    _ = g 1 * (-Real.log x) := cauchy_nonneg_linear hgcont hg0 hgadd hneglog_nonneg
    _ = H (Real.exp (-1)) * (-Real.log x) := by simp [g]

/-- **Uniqueness of the logarithmic base** in Shannon's characterization: for every
`IsInformationMeasure H`, there exists a unique real base `r > 1` with `H x = -Real.logb r x`
on `(0, 1]`. -/
theorem existsUnique_logb_eq_of_isInformationMeasure {H : ℝ → ℝ} (hH : IsInformationMeasure H) :
    ∃! r : ℝ, 1 < r ∧ ∀ x ∈ Set.Ioc 0 1, H x = -Real.logb r x := by
  obtain ⟨r, hr, hHr⟩ := exists_logb_eq_of_isInformationMeasure hH
  refine ⟨r, ⟨hr, hHr⟩, fun s ⟨hs, hHs⟩ ↦ ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have heq : -Real.logb s (1 / 2) = -Real.logb r (1 / 2) := (hHs _ hhalf).symm.trans (hHr _ hhalf)
  have hlogb : Real.logb s (1 / 2) = Real.logb r (1 / 2) := neg_inj.mp heq
  rw [Real.logb, Real.logb, div_eq_div_iff (Real.log_pos hs).ne' (Real.log_pos hr).ne'] at hlogb
  have hlog_half_ne : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have hlog_eq : Real.log s = Real.log r := mul_left_cancel₀ hlog_half_ne hlogb.symm
  exact Real.log_injOn_pos (zero_lt_one.trans hs) (zero_lt_one.trans hr) hlog_eq

/-- **Weak-antitonicity dichotomy**: every continuous, weakly decreasing (`AntitoneOn`),
multiplicative-to-additive function `H : ℝ → ℝ` on `(0, 1]` with `H 1 = 0` is either identically
zero on `(0, 1]` or an `IsInformationMeasure`. -/
theorem antitone_information_measure_dichotomy {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Set.Ioc 0 1)) (hanti : AntitoneOn H (Set.Ioc 0 1))
    (h1 : H 1 = 0) (hmul : ∀ u ∈ Set.Ioc 0 1, ∀ v ∈ Set.Ioc 0 1, H (u * v) = H u + H v) :
    (∀ x ∈ Set.Ioc 0 1, H x = 0) ∨ IsInformationMeasure H := by
  have he1_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hlam_nonneg : 0 ≤ H (Real.exp (-1)) := by
    rw [← h1]
    exact hanti (exp_neg_mem_Ioc zero_le_one) ⟨zero_lt_one, le_rfl⟩ he1_le
  rcases eq_or_lt_of_le hlam_nonneg with hlam_zero | hlam_pos
  · left
    intro x hx
    rw [exp_neg_linear_of_mul hcont h1 hmul hx, ← hlam_zero, zero_mul]
  · right
    let r : ℝ := Real.exp ((H (Real.exp (-1)))⁻¹)
    have hr : 1 < r := Real.one_lt_exp_iff.mpr (inv_pos.mpr hlam_pos)
    have hHr : ∀ x ∈ Set.Ioc 0 1, H x = -Real.logb r x := fun x hx ↦ by
      calc H x = H (Real.exp (-1)) * (-Real.log x) := exp_neg_linear_of_mul hcont h1 hmul hx
        _ = -(Real.log x / (H (Real.exp (-1)))⁻¹) := by
          rw [div_inv_eq_mul, mul_comm, neg_mul]
        _ = -Real.logb r x := by
          dsimp [r]
          rw [Real.logb, Real.log_exp]
    refine ⟨hcont, ?_, h1, hmul⟩
    intro x hx y hy hxy
    rw [hHr x hx, hHr y hy]
    exact (neg_logb_isInformationMeasure hr).2.1 hx hy hxy

/-- Every continuous, weakly decreasing (`AntitoneOn`), multiplicative-to-additive function
`H : ℝ → ℝ` on `(0, 1]` with `H 1 = 0` that is not identically zero on `(0, 1]` is an
`IsInformationMeasure`. -/
theorem isInformationMeasure_of_antitone_ne_zero {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Set.Ioc 0 1)) (hanti : AntitoneOn H (Set.Ioc 0 1))
    (h1 : H 1 = 0) (hmul : ∀ u ∈ Set.Ioc 0 1, ∀ v ∈ Set.Ioc 0 1, H (u * v) = H u + H v)
    (hne : ∃ x ∈ Set.Ioc 0 1, H x ≠ 0) :
    IsInformationMeasure H := by
  rcases antitone_information_measure_dichotomy hcont hanti h1 hmul with hzero | hinfo
  · obtain ⟨x, hx, hxne⟩ := hne
    exact False.elim (hxne (hzero x hx))
  · exact hinfo

end InformationMeasure

/-! ### Base-$r$ Discrete Shannon Entropy and Binary Entropy -/

section DiscreteEntropy

variable {X : Type*}

/-- Base-`r` discrete Shannon entropy $H_r(p) = -\sum_{x \in X} p(x) \log_r p(x)$ of a finite
probability mass function `p : PMF X`. -/
@[expose] def shannonEntropyBase [Fintype X] (r : ℝ) (p : PMF X) : ℝ :=
  pmfShannonEntropyReal p / Real.log r

/-- Definitional unfolding of `shannonEntropyBase`. -/
lemma shannonEntropyBase_def [Fintype X] (r : ℝ) (p : PMF X) :
    shannonEntropyBase r p = pmfShannonEntropyReal p / Real.log r := rfl

/-- Explicit sum formula $H_r(p) = -\sum_{x \in X} p(x) \log_r p(x)$. -/
theorem shannonEntropyBase_eq_sum_neg_mul_logb [Fintype X] (r : ℝ) (p : PMF X) :
    shannonEntropyBase r p = -∑ x : X, (p x).toReal * Real.logb r (p x).toReal := by
  rw [shannonEntropyBase_def, pmfShannonEntropyReal_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  ring

/-- Definition 1.2 (`\label{def1}`) in terms of an information measure `H` satisfying
`H x = -Real.logb r x` on `(0, 1]`, guarding zero-probability outcomes:
$H_r(p) = \sum_{x \in X} \mathbf{1}_{p(x) > 0}\, p(x) H(p(x))$. -/
theorem shannonEntropyBase_eq_sum_ite_mul_info [Fintype X] (r : ℝ) (H : ℝ → ℝ)
    (hH : ∀ x ∈ Set.Ioc 0 1, H x = -Real.logb r x) (p : PMF X) :
    shannonEntropyBase r p =
      ∑ x : X, if (p x).toReal = 0 then 0 else (p x).toReal * H (p x).toReal := by
  rw [shannonEntropyBase_eq_sum_neg_mul_logb, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx0 : (p x).toReal = 0
  · simp [hx0]
  · have hx_le : (p x).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p x)
    have hx_mem : (p x).toReal ∈ Set.Ioc 0 1 :=
      ⟨lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0), hx_le⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0, hH _ hx_mem]
    ring

/-- Definition 1.2 (`\label{def1}`) on a strictly positive probability mass function
(`∀ x, p x ≠ 0`): $H_r(p) = \sum_{x \in X} p(x) H(p(x))$. -/
theorem shannonEntropyBase_eq_sum_mul_info [Fintype X] (r : ℝ) (H : ℝ → ℝ)
    (hH : ∀ x ∈ Set.Ioc 0 1, H x = -Real.logb r x) (p : PMF X) (hp : ∀ x : X, p x ≠ 0) :
    shannonEntropyBase r p = ∑ x : X, (p x).toReal * H (p x).toReal := by
  rw [shannonEntropyBase_eq_sum_ite_mul_info r H hH p]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx0 : (p x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp x, p.apply_ne_top x⟩
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0

/-- For a natural base `D : ℕ`, `shannonEntropyBase D p` agrees with `pmfEntropyBase D p`. -/
theorem shannonEntropyBase_natCast [Fintype X] (D : ℕ) (p : PMF X) :
    shannonEntropyBase (D : ℝ) p = pmfEntropyBase D p := by
  rw [shannonEntropyBase_def, pmfEntropyBase_def, pmfShannonEntropyReal_def]

/-- Base-`r` discrete Shannon entropy is nonnegative whenever `1 < r`. -/
theorem shannonEntropyBase_nonneg [Fintype X] {r : ℝ} (hr : 1 < r) (p : PMF X) :
    0 ≤ shannonEntropyBase r p :=
  div_nonneg (pmfShannonEntropyReal_nonneg p) (Real.log_pos hr).le

/-- Binary Bernoulli probability mass function on `Bool` assigning probability `p₀` to `false`
(`0`) and `1 - p₀` to `true` (`1`). -/
@[expose] def bernoulliPMF (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - p₀ else p₀))
    (by simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1])

/-- Definitional unfolding of `bernoulliPMF`. -/
lemma bernoulliPMF_def (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    bernoulliPMF p₀ hp0 hp1 =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - p₀ else p₀))
        (by simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1]) := rfl

/-- Pointwise evaluation of `bernoulliPMF`. -/
@[simp, grind =]
theorem bernoulliPMF_apply (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (b : Bool) :
    bernoulliPMF p₀ hp0 hp1 b = ENNReal.ofReal (if b then 1 - p₀ else p₀) := rfl

/-- Real-valued pointwise probability of `bernoulliPMF`. -/
theorem toReal_bernoulliPMF_apply (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (b : Bool) :
    (bernoulliPMF p₀ hp0 hp1 b).toReal = if b then 1 - p₀ else p₀ := by
  rw [bernoulliPMF_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- `(bernoulliPMF p₀ hp0 hp1).toMeasure` coincides with Mathlib's
`ProbabilityTheory.bernoulliMeasure false true ⟨p₀, hp0, hp1⟩`. -/
theorem toMeasure_bernoulliPMF (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    (bernoulliPMF p₀ hp0 hp1).toMeasure =
      ProbabilityTheory.bernoulliMeasure false true ⟨p₀, hp0, hp1⟩ := by
  refine MeasureTheory.Measure.ext_of_singleton fun b ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), bernoulliPMF_apply]
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem ⟨p₀, hp0, hp1⟩
      (measurableSet_singleton false) (Set.mem_singleton false) (by simp),
      ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), ENNReal.ofReal, ENNReal.coe_inj]
    ext
    simp [hp0]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem ⟨p₀, hp0, hp1⟩
      (measurableSet_singleton true) (by simp) (Set.mem_singleton true),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ENNReal.ofReal, ENNReal.coe_inj]
    ext
    simp [hp1]

/-- **Binary entropy formula**: for a binary source emitting `false` with probability `p₀` and
`true` with probability `1 - p₀`, the base-`2` Shannon entropy is
$H_2(X) = -p_0 \log_2(p_0) - (1 - p_0) \log_2(1 - p_0) = H_2(p_0)$. -/
theorem shannonEntropyBase_two_bernoulliPMF (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    shannonEntropyBase 2 (bernoulliPMF p₀ hp0 hp1) =
      -p₀ * Real.logb 2 p₀ - (1 - p₀) * Real.logb 2 (1 - p₀) := by
  rw [shannonEntropyBase_eq_sum_neg_mul_logb, Fintype.sum_bool]
  simp only [toReal_bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Base-`2` Shannon entropy of Mathlib's
`ProbabilityTheory.bernoulliMeasure false true ⟨p₀, hp0, hp1⟩` equals the binary entropy
`-p₀ * Real.logb 2 p₀ - (1 - p₀) * Real.logb 2 (1 - p₀)`. -/
theorem shannonEntropyReal_bernoulliMeasure_div_log_two (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    shannonEntropyReal (ProbabilityTheory.bernoulliMeasure false true ⟨p₀, hp0, hp1⟩) /
        Real.log 2 =
      -p₀ * Real.logb 2 p₀ - (1 - p₀) * Real.logb 2 (1 - p₀) := by
  rw [← toMeasure_bernoulliPMF p₀ hp0 hp1, shannonEntropyReal_toMeasure,
    ← shannonEntropyBase_def, shannonEntropyBase_two_bernoulliPMF]

/-- `shannonEntropyBase 2 (bernoulliPMF p₀ hp0 hp1)` coincides with `Real.qaryEntropyBase 2 p₀`. -/
theorem shannonEntropyBase_two_bernoulliPMF_eq_qaryEntropyBase (p₀ : ℝ) (hp0 : 0 ≤ p₀)
    (hp1 : p₀ ≤ 1) :
    shannonEntropyBase 2 (bernoulliPMF p₀ hp0 hp1) = Real.qaryEntropyBase 2 p₀ := by
  rw [shannonEntropyBase_two_bernoulliPMF, Real.qaryEntropyBase_eq_logb]
  simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one, mul_zero, zero_sub]
  ring

end DiscreteEntropy

/-! ### Forward/Backward Channel Probabilities, Conditional Entropy, and Mutual Information -/

section ChannelInformation

variable {I O : Type*}

private lemma backwardChannel_sum_eq_one [Fintype I] (ϕ : PMF I) (W : DiscreteChannel I O)
    {y : O} (hy : channelOutputPMF ϕ W y ≠ 0) :
    ∑ x : I, channelJointPMF ϕ W (x, y) / channelOutputPMF ϕ W y = 1 := by
  have hne_top : channelOutputPMF ϕ W y ≠ ⊤ := (channelOutputPMF ϕ W).apply_ne_top y
  have hsum_eq : ∑ x : I, channelJointPMF ϕ W (x, y) = channelOutputPMF ϕ W y := by
    simp_rw [channelJointPMF_apply]
    exact (channelOutputPMF_apply_fintype ϕ W y).symm
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum_eq, ENNReal.mul_inv_cancel hy hne_top]

/-- Backward channel $W^{\leftarrow} : \mathrm{DiscreteChannel}\; O\; I$ associated to input
distribution `ϕ : PMF I` and forward channel `W : DiscreteChannel I O` via Bayes' rule:
$W^{\leftarrow}(y)(x) = \phi(x) W(x)(y) / (\phi W)(y)$ when $(\phi W)(y) \ne 0$, defaulting to
`ϕ` on zero-probability outputs. -/
def backwardChannel [Fintype I] (ϕ : PMF I) (W : DiscreteChannel I O) :
    DiscreteChannel O I :=
  fun y ↦
    if hy : channelOutputPMF ϕ W y = 0 then ϕ
    else PMF.ofFintype (fun x : I ↦ channelJointPMF ϕ W (x, y) / channelOutputPMF ϕ W y)
      (backwardChannel_sum_eq_one ϕ W hy)

/-- Pointwise evaluation of `backwardChannel` on a zero-probability output `y`. -/
@[simp]
theorem backwardChannel_apply_of_eq_zero [Fintype I] (ϕ : PMF I) (W : DiscreteChannel I O)
    {y : O} (hy : channelOutputPMF ϕ W y = 0) (x : I) :
    backwardChannel ϕ W y x = ϕ x := by
  simp [backwardChannel, hy]

/-- Pointwise evaluation of `backwardChannel` on a positive-probability output `y`. -/
@[simp]
theorem backwardChannel_apply_of_ne_zero [Fintype I] (ϕ : PMF I) (W : DiscreteChannel I O)
    {y : O} (hy : channelOutputPMF ϕ W y ≠ 0) (x : I) :
    backwardChannel ϕ W y x = channelJointPMF ϕ W (x, y) / channelOutputPMF ϕ W y := by
  simp [backwardChannel, hy]

/-- **Bayes' rule for forward and backward channel probabilities**: for all `x : I` and `y : O`,
`channelOutputPMF ϕ W y * backwardChannel ϕ W y x = channelJointPMF ϕ W (x, y)`. -/
theorem channelOutput_mul_backwardChannel [Fintype I] (ϕ : PMF I) (W : DiscreteChannel I O)
    (x : I) (y : O) :
    channelOutputPMF ϕ W y * backwardChannel ϕ W y x = channelJointPMF ϕ W (x, y) := by
  by_cases hy : channelOutputPMF ϕ W y = 0
  · rw [hy, zero_mul]
    have hle : channelJointPMF ϕ W (x, y) ≤ channelOutputPMF ϕ W y := by
      rw [channelOutputPMF_apply_fintype, channelJointPMF_apply]
      exact Finset.single_le_sum (f := fun i ↦ ϕ i * W i y) (fun _ _ ↦ bot_le) (Finset.mem_univ x)
    exact (nonpos_iff_eq_zero.mp (hle.trans_eq hy)).symm
  · rw [backwardChannel_apply_of_ne_zero ϕ W hy]
    exact ENNReal.mul_div_cancel hy ((channelOutputPMF ϕ W).apply_ne_top y)

/-- Summing `channelJointPMF ϕ W (x, y)` over output symbols `y : O` recovers `ϕ x`. -/
theorem sum_channelJointPMF_snd [Fintype O] (ϕ : PMF I) (W : DiscreteChannel I O) (x : I) :
    ∑ y : O, channelJointPMF ϕ W (x, y) = ϕ x := by
  simp_rw [channelJointPMF_apply, ← Finset.mul_sum]
  have hsum : ∑ y : O, W x y = 1 := by
    rw [← (W x).tsum_coe, tsum_fintype]
  rw [hsum, mul_one]

/-- Summing `channelJointPMF ϕ W (x, y)` over input symbols `x : I` recovers
`channelOutputPMF ϕ W y`. -/
theorem sum_channelJointPMF_fst [Fintype I] (ϕ : PMF I) (W : DiscreteChannel I O) (y : O) :
    ∑ x : I, channelJointPMF ϕ W (x, y) = channelOutputPMF ϕ W y := by
  simp_rw [channelJointPMF_apply]
  exact (channelOutputPMF_apply_fintype ϕ W y).symm

/-- Input entropy $H_r(S)$ of source distribution `ϕ : PMF I` in base `r`. -/
@[expose] def inputEntropy [Fintype I] (r : ℝ) (ϕ : PMF I) : ℝ :=
  shannonEntropyBase r ϕ

/-- Definitional unfolding of `inputEntropy`. -/
lemma inputEntropy_def [Fintype I] (r : ℝ) (ϕ : PMF I) :
    inputEntropy r ϕ = shannonEntropyBase r ϕ := rfl

/-- Output entropy $H_r(R)$ of induced output distribution `channelOutputPMF ϕ W` in base `r`. -/
@[expose] def outputEntropy [Fintype O] (r : ℝ) (ϕ : PMF I) (W : DiscreteChannel I O) : ℝ :=
  shannonEntropyBase r (channelOutputPMF ϕ W)

/-- Definitional unfolding of `outputEntropy`. -/
lemma outputEntropy_def [Fintype O] (r : ℝ) (ϕ : PMF I) (W : DiscreteChannel I O) :
    outputEntropy r ϕ W = shannonEntropyBase r (channelOutputPMF ϕ W) := rfl

/-- Pointwise conditional entropy $H_r(S \mid R = y)$ given received symbol `y : O`. -/
@[expose] def condEntropyGivenOutput [Fintype I] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) (y : O) : ℝ :=
  shannonEntropyBase r (backwardChannel ϕ W y)

/-- Definitional unfolding of `condEntropyGivenOutput`. -/
lemma condEntropyGivenOutput_def [Fintype I] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) (y : O) :
    condEntropyGivenOutput r ϕ W y = shannonEntropyBase r (backwardChannel ϕ W y) := rfl

/-- Average conditional entropy $H_r(S \mid R) = \sum_{y \in O} \varphi(y) H_r(S \mid R = y)$. -/
@[expose] def condEntropyInGivenOut [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) : ℝ :=
  ∑ y : O, (channelOutputPMF ϕ W y).toReal * condEntropyGivenOutput r ϕ W y

/-- Definitional unfolding of `condEntropyInGivenOut`. -/
lemma condEntropyInGivenOut_def [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    condEntropyInGivenOut r ϕ W =
      ∑ y : O, (channelOutputPMF ϕ W y).toReal * condEntropyGivenOutput r ϕ W y := rfl

/-- Average conditional entropy $H_r(R \mid S) = \sum_{x \in I} \phi(x) H_r(R \mid S = x)$. -/
@[expose] def condEntropyOutGivenIn [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) : ℝ :=
  ∑ x : I, (ϕ x).toReal * shannonEntropyBase r (W x)

/-- Definitional unfolding of `condEntropyOutGivenIn`. -/
lemma condEntropyOutGivenIn_def [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    condEntropyOutGivenIn r ϕ W = ∑ x : I, (ϕ x).toReal * shannonEntropyBase r (W x) := rfl

/-- Double-sum formula
$H_r(S \mid R) =
  -\sum_{x \in I} \sum_{y \in O} \varphi(y) W^{\leftarrow}(y)(x) \log_r W^{\leftarrow}(y)(x)$. -/
theorem condEntropyInGivenOut_eq_double_sum [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    condEntropyInGivenOut r ϕ W =
      -∑ x : I, ∑ y : O,
        (channelOutputPMF ϕ W y).toReal * (backwardChannel ϕ W y x).toReal *
          Real.logb r (backwardChannel ϕ W y x).toReal := by
  rw [condEntropyInGivenOut_def]
  simp_rw [condEntropyGivenOutput_def, shannonEntropyBase_eq_sum_neg_mul_logb, mul_neg,
    Finset.mul_sum, Finset.sum_neg_distrib, ← mul_assoc]
  rw [Finset.sum_comm]

/-- Double-sum formula
$H_r(R \mid S) = -\sum_{x \in I} \sum_{y \in O} \phi(x) W(x)(y) \log_r W(x)(y)$. -/
theorem condEntropyOutGivenIn_eq_double_sum [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    condEntropyOutGivenIn r ϕ W =
      -∑ x : I, ∑ y : O, (ϕ x).toReal * (W x y).toReal * Real.logb r (W x y).toReal := by
  rw [condEntropyOutGivenIn_def]
  simp_rw [shannonEntropyBase_eq_sum_neg_mul_logb, mul_neg, Finset.mul_sum,
    Finset.sum_neg_distrib, ← mul_assoc]

/-- Mutual information defined from output and conditional output entropy:
$I_r(R, S) = H_r(R) - H_r(R \mid S)$. -/
@[expose] def mutualInfoOutGivenIn [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) : ℝ :=
  outputEntropy r ϕ W - condEntropyOutGivenIn r ϕ W

/-- Definitional unfolding of `mutualInfoOutGivenIn`. -/
lemma mutualInfoOutGivenIn_def [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    mutualInfoOutGivenIn r ϕ W = outputEntropy r ϕ W - condEntropyOutGivenIn r ϕ W := rfl

/-- Mutual information defined from input and conditional input entropy:
$I_r(S, R) = H_r(S) - H_r(S \mid R)$. -/
@[expose] def mutualInfoInGivenOut [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) : ℝ :=
  inputEntropy r ϕ - condEntropyInGivenOut r ϕ W

/-- Definitional unfolding of `mutualInfoInGivenOut`. -/
lemma mutualInfoInGivenOut_def [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    mutualInfoInGivenOut r ϕ W = inputEntropy r ϕ - condEntropyInGivenOut r ϕ W := rfl

/-- Chain rule relating joint entropy `H_r(S, R)` to `H_r(S) + H_r(R | S)`. -/
theorem shannonEntropyBase_channelJointPMF_left [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    shannonEntropyBase r (channelJointPMF ϕ W) =
      inputEntropy r ϕ + condEntropyOutGivenIn r ϕ W := by
  rw [shannonEntropyBase_def, inputEntropy_def, shannonEntropyBase_def, condEntropyOutGivenIn_def,
    pmfShannonEntropyReal_channelJointPMF, add_div, Finset.sum_div]
  refine congr_arg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [shannonEntropyBase_def, mul_div_assoc]

/-- Chain rule relating joint entropy `H_r(S, R)` to `H_r(R) + H_r(S | R)`. -/
theorem shannonEntropyBase_channelJointPMF_right [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    shannonEntropyBase r (channelJointPMF ϕ W) =
      outputEntropy r ϕ W + condEntropyInGivenOut r ϕ W := by
  have hjoint : shannonEntropyBase r (channelJointPMF ϕ W) =
      shannonEntropyBase r (channelJointPMF (channelOutputPMF ϕ W) (backwardChannel ϕ W)) := by
    rw [shannonEntropyBase_def, shannonEntropyBase_def]
    congr 1
    let e : I × O ≃ O × I := Equiv.prodComm I O
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← e.sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [e]
    rw [channelJointPMF_apply, channelJointPMF_apply, Prod.fst_swap, Prod.snd_swap,
      channelOutput_mul_backwardChannel, channelJointPMF_apply]
  rw [hjoint, shannonEntropyBase_channelJointPMF_left]
  rfl

/-- In base `2`, `condEntropyInGivenOut 2 ϕ W` equals
`InformationTheory.pmfCondEntropy (channelJointPMF ϕ W) / Real.log 2`. -/
theorem condEntropyInGivenOut_two_eq_pmfCondEntropy [Fintype I] [Fintype O] (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    condEntropyInGivenOut 2 ϕ W = pmfCondEntropy (channelJointPMF ϕ W) / Real.log 2 := by
  have hchain := shannonEntropyBase_channelJointPMF_right 2 ϕ W
  rw [pmfCondEntropy_def, map_snd_channelJointPMF, sub_div,
    ← shannonEntropyBase_def 2 (channelJointPMF ϕ W),
    ← shannonEntropyBase_def 2 (channelOutputPMF ϕ W), ← outputEntropy_def]
  linarith

/-- **Symmetry of mutual information**:
$I_r(R, S) = H_r(R) - H_r(R \mid S) = H_r(S) - H_r(S \mid R)$ for every base `r`, input
distribution `ϕ`, and discrete channel `W`. -/
theorem mutualInfo_symmetry [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    mutualInfoOutGivenIn r ϕ W = mutualInfoInGivenOut r ϕ W := by
  have h1 := shannonEntropyBase_channelJointPMF_left r ϕ W
  have h2 := shannonEntropyBase_channelJointPMF_right r ϕ W
  rw [mutualInfoOutGivenIn_def, mutualInfoInGivenOut_def]
  linarith

/-- In base `2`, `mutualInfoOutGivenIn 2 ϕ W` equals `InformationTheory.channelMutualInfo ϕ W`. -/
theorem mutualInfoOutGivenIn_two_eq_channelMutualInfo [Fintype I] [Fintype O] (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    mutualInfoOutGivenIn 2 ϕ W = channelMutualInfo ϕ W := by
  rw [mutualInfoOutGivenIn_def, outputEntropy_def, condEntropyOutGivenIn_def,
    channelMutualInfo_def, sub_div, Finset.sum_div]
  refine congr_arg₂ _ rfl (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [shannonEntropyBase_def, mul_div_assoc]

/-- Base-`r` mutual information scales from base-`2` `InformationTheory.channelMutualInfo` by
`Real.log 2 / Real.log r` for every `r : ℝ`. -/
theorem mutualInfoOutGivenIn_eq_channelMutualInfo_mul [Fintype I] [Fintype O] (r : ℝ) (ϕ : PMF I)
    (W : DiscreteChannel I O) :
    mutualInfoOutGivenIn r ϕ W = channelMutualInfo ϕ W * (Real.log 2 / Real.log r) := by
  rw [← mutualInfoOutGivenIn_two_eq_channelMutualInfo, mutualInfoOutGivenIn_def,
    mutualInfoOutGivenIn_def, outputEntropy_def, outputEntropy_def, condEntropyOutGivenIn_def,
    condEntropyOutGivenIn_def]
  simp_rw [shannonEntropyBase_def, ← mul_div_assoc]
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Base-`r` channel capacity $C_r(W) = \sup_{\phi : \mathrm{PMF}\; I} I_r(R, S)$. -/
@[expose] def channelCapacityBase [Fintype I] [Fintype O] (r : ℝ) (W : DiscreteChannel I O) : ℝ :=
  sSup (Set.range fun ϕ : PMF I ↦ mutualInfoOutGivenIn r ϕ W)

/-- Definitional unfolding of `channelCapacityBase`. -/
lemma channelCapacityBase_def [Fintype I] [Fintype O] (r : ℝ) (W : DiscreteChannel I O) :
    channelCapacityBase r W = sSup (Set.range fun ϕ : PMF I ↦ mutualInfoOutGivenIn r ϕ W) := rfl

/-- Base-`2` channel capacity coincides with `InformationTheory.infoCapacity W`. -/
theorem channelCapacityBase_two_eq_infoCapacity [Fintype I] [Fintype O]
    (W : DiscreteChannel I O) :
    channelCapacityBase 2 W = infoCapacity W := by
  rw [channelCapacityBase_def, infoCapacity_def]
  simp_rw [mutualInfoOutGivenIn_two_eq_channelMutualInfo]

/-- **Capacity attainment (`Lecture_note.tex:121`)**: on a nonempty finite input alphabet `I`,
`channelCapacityBase r W` (`1 < r`) is the maximum of `mutualInfoInGivenOut r ϕ W` over
`ϕ : PMF I`. -/
theorem isGreatest_range_mutualInfoInGivenOut [Fintype I] [Nonempty I] [Fintype O] {r : ℝ}
    (hr : 1 < r) (W : DiscreteChannel I O) :
    IsGreatest (Set.range fun ϕ : PMF I ↦ mutualInfoInGivenOut r ϕ W) (channelCapacityBase r W)
      := by
  have hc_nonneg : 0 ≤ Real.log 2 / Real.log r :=
    div_nonneg (Real.log_pos (by norm_num)).le (Real.log_pos hr).le
  have h2 := isGreatest_range_channelMutualInfo W
  obtain ⟨ϕ₀, hϕ₀⟩ := h2.1
  dsimp only at hϕ₀
  have hmax_out : ∀ ϕ : PMF I, mutualInfoOutGivenIn r ϕ W ≤ mutualInfoOutGivenIn r ϕ₀ W :=
    fun ϕ ↦ by
      rw [mutualInfoOutGivenIn_eq_channelMutualInfo_mul,
        mutualInfoOutGivenIn_eq_channelMutualInfo_mul]
      exact mul_le_mul_of_nonneg_right ((h2.2 ⟨ϕ, rfl⟩).trans_eq hϕ₀.symm) hc_nonneg
  have hgreat_out :
      IsGreatest (Set.range fun ϕ : PMF I ↦ mutualInfoOutGivenIn r ϕ W)
        (mutualInfoOutGivenIn r ϕ₀ W) :=
    ⟨⟨ϕ₀, rfl⟩, by rintro _ ⟨ϕ, rfl⟩; exact hmax_out ϕ⟩
  have hcap_eq : channelCapacityBase r W = mutualInfoOutGivenIn r ϕ₀ W := by
    rw [channelCapacityBase_def, hgreat_out.csSup_eq]
  have hrange_eq :
      (Set.range fun ϕ : PMF I ↦ mutualInfoInGivenOut r ϕ W) =
        Set.range fun ϕ : PMF I ↦ mutualInfoOutGivenIn r ϕ W := by
    congr 1
    funext ϕ
    exact (mutualInfo_symmetry r ϕ W).symm
  rw [hrange_eq, hcap_eq]
  exact hgreat_out

/-- Existence of a capacity-achieving input distribution maximizing `I_r(S, R)` for `1 < r`. -/
theorem exists_max_mutualInfoInGivenOut [Fintype I] [Nonempty I] [Fintype O] {r : ℝ}
    (hr : 1 < r) (W : DiscreteChannel I O) :
    ∃ ϕ : PMF I, mutualInfoInGivenOut r ϕ W = channelCapacityBase r W :=
  (isGreatest_range_mutualInfoInGivenOut hr W).1

end ChannelInformation

end Papers.arxiv_2512_05316

end

end
