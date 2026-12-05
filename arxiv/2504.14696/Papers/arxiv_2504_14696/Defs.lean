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

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Problem Setup for Differentially Private Discrete Sampling (Section 2)

Foundational definitions and structural lemmas from Section 2 of Naima Tasnim, Atefeh Gilani,
Lalitha Sankar, and Oliver Kosut, *Reveal-or-Obscure: A Differentially Private Sampling Algorithm
for Discrete Distributions* (`main.tex`, `arXiv:2504.14696v1`):

- Empirical symbol counts (`empCount`), empirical probability distributions (`empDist`) bridged to
  `TauCeti.Probability.empiricalFiniteMeasure`, and the neighboring-dataset sensitivity bound
  $|\hat{P}_{x^n}(y) - \hat{P}_{\tilde{x}^n}(y)| \le \frac{1}{n}$.
- Discrete uniform distribution (`uniformDist`) on $\mathrm{Fin}\,k$ and the simplex total
  variation bound $d_{\mathrm{TV}}(\mathrm{Unif}[1:k], P) \le 1 - \frac{1}{k}$ (with equality on
  Dirac distributions).
- Marginal output distribution `outputMarginal` of a discrete sampling mechanism under i.i.d.
  sampling $X^n \sim P^{\otimes n}$, bridged to `PMF.bind` (`ProbabilityTheory.prodPMF`) and
  `MeasureTheory.Measure.bind` (`InformationTheory.sampleMeasure`).
- Sampling accuracy (`IsAccurateOn`, `IsAccurate`) and $\varepsilon$-differential privacy
  (`IsEpsilonDP`), bridged to `MeasureTheory.tvDist`, `InformationTheory.IsPureDP`, and
  `InformationTheory.IsDifferentiallyPrivate`.

## Main declarations

- `Papers.arxiv_2504_14696.empCount`, `Papers.arxiv_2504_14696.empDist`,
  `Papers.arxiv_2504_14696.isProbDist_empDist`,
  `Papers.arxiv_2504_14696.empDist_eq_empiricalFiniteMeasure_real`,
  `Papers.arxiv_2504_14696.abs_empDist_sub_le_of_adjacentDatasets`: empirical counts, empirical
  probability distributions, and $\frac{1}{n}$-sensitivity under `AdjacentDatasets`.
- `Papers.arxiv_2504_14696.uniformDist`, `Papers.arxiv_2504_14696.isProbDist_uniformDist`,
  `Papers.arxiv_2504_14696.finTvDist_uniformDist_le`,
  `Papers.arxiv_2504_14696.finTvDist_uniformDist_single`: uniform distribution on
  $\mathrm{Fin}\,k$ and sharp total variation diameter bound $1 - \frac{1}{k}$.
- `Papers.arxiv_2504_14696.outputMarginal`,
  `Papers.arxiv_2504_14696.isProbDist_outputMarginal`,
  `Papers.arxiv_2504_14696.outputMarginal_eq_pmfBind`,
  `Papers.arxiv_2504_14696.outputMarginal_eq_sampleBind_measureReal`: induced marginal output
  distribution of a discrete mechanism under $X^n \stackrel{\mathrm{i.i.d.}}{\sim} P$.
- `Papers.arxiv_2504_14696.IsAccurateOn`, `Papers.arxiv_2504_14696.IsAccurate`,
  `Papers.arxiv_2504_14696.IsEpsilonDP`,
  `Papers.arxiv_2504_14696.IsEpsilonDP.isDifferentiallyPrivate_toMeasure`: sampling accuracy and
  $\varepsilon$-differential privacy.

## Source correspondence

Anchored to Section 2 (`main.tex:141-182`, Definitions 1–2) and Appendix A neighbor sensitivity
(`main.tex:425-432`, Eq. (22)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2504_14696

section EmpiricalDistribution

variable {n k : ℕ}

/-- Number of occurrences of symbol $y \in \mathrm{Fin}\,k$ in a dataset
$x : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$. -/
def empCount (x : Fin n → Fin k) (y : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = y).card

/-- Unfolding formula for `Papers.arxiv_2504_14696.empCount`. -/
lemma empCount_def (x : Fin n → Fin k) (y : Fin k) :
    empCount x y = (Finset.univ.filter fun i : Fin n ↦ x i = y).card := rfl

/-- Evaluation formula for `Papers.arxiv_2504_14696.empCount`. -/
@[grind =]
lemma empCount_eq_count (x : Fin n → Fin k) (y : Fin k) :
    empCount x y = (Finset.univ.filter fun i : Fin n ↦ x i = y).card := rfl

/-- The empirical symbol counts across $\mathrm{Fin}\,k$ sum to the dataset size $n$. -/
@[simp]
lemma sum_empCount (x : Fin n → Fin k) : ∑ y : Fin k, empCount x y = n := by
  simp only [empCount_eq_count]
  rw [← Finset.card_biUnion]
  · have hEq : Finset.univ.biUnion (fun y : Fin k ↦ Finset.univ.filter fun i : Fin n ↦ x i = y) =
        Finset.univ := by
      ext i
      simp
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

/-- Each symbol count is at most the dataset size $n$. -/
lemma empCount_le (x : Fin n → Fin k) (y : Fin k) : empCount x y ≤ n := by
  simpa [empCount_eq_count] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (x · = y)

/-- Under single-coordinate agreement outside index $i_0$, removing $i_0$ leaves identical filtered
index sets for `x` and `x'` on every symbol $y$. -/
lemma filter_erase_eq_of_agree_ne {x x' : Fin n → Fin k} {i₀ : Fin n}
    (heq : ∀ i : Fin n, i ≠ i₀ → x i = x' i) (y : Fin k) :
    (Finset.univ.filter fun i : Fin n ↦ x i = y).erase i₀ =
      (Finset.univ.filter fun i : Fin n ↦ x' i = y).erase i₀ := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hi ↦ by rw [heq i hi]

/-- Single-coordinate decomposition of `empCount` when `x` and `x'` agree outside index $i_0$:
both counts share the exact same off-$i_0$ count plus an indicator at $i_0$. -/
lemma empCount_eq_of_agree_ne {x x' : Fin n → Fin k} {i₀ : Fin n}
    (heq : ∀ i : Fin n, i ≠ i₀ → x i = x' i) (y : Fin k) :
    empCount x y =
        ((Finset.univ.filter fun i : Fin n ↦ x i = y).erase i₀).card +
          (if x i₀ = y then 1 else 0) ∧
      empCount x' y =
        ((Finset.univ.filter fun i : Fin n ↦ x i = y).erase i₀).card +
          (if x' i₀ = y then 1 else 0) := by
  have h1 : empCount x y =
      ((Finset.univ.filter fun i : Fin n ↦ x i = y).erase i₀).card +
        (if x i₀ = y then 1 else 0) := by
    rw [empCount_eq_count]
    split_ifs with hy
    · have hmem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ x i = y := by simp [hy]
      exact (Finset.card_erase_add_one hmem).symm
    · have hnmem : i₀ ∉ Finset.univ.filter fun i : Fin n ↦ x i = y := by simp [hy]
      rw [Finset.erase_eq_of_notMem hnmem, add_zero]
  have h2 : empCount x' y =
      ((Finset.univ.filter fun i : Fin n ↦ x i = y).erase i₀).card +
        (if x' i₀ = y then 1 else 0) := by
    rw [empCount_eq_count, filter_erase_eq_of_agree_ne heq y]
    split_ifs with hy
    · have hmem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ x' i = y := by simp [hy]
      exact (Finset.card_erase_add_one hmem).symm
    · have hnmem : i₀ ∉ Finset.univ.filter fun i : Fin n ↦ x' i = y := by simp [hy]
      rw [Finset.erase_eq_of_notMem hnmem, add_zero]
  exact ⟨h1, h2⟩

/-- For adjacent datasets `AdjacentDatasets x x'`, every symbol's count increases by at most $1$. -/
lemma empCount_le_add_one_of_adjacentDatasets {x x' : Fin n → Fin k}
    (hadj : AdjacentDatasets x x') (y : Fin k) :
    empCount x y ≤ empCount x' y + 1 := by
  rw [adjacentDatasets_iff] at hadj
  rcases hadj with ⟨i₀, heq⟩
  obtain ⟨h1, h2⟩ := empCount_eq_of_agree_ne heq y
  split_ifs at h1 h2 <;> omega

/-- Empirical probability distribution
$\hat{P}_{x^n}(y) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}(x_i = y)$ for $n > 0$ (totalized to $0$
when $n = 0$). -/
noncomputable def empDist (x : Fin n → Fin k) (y : Fin k) : ℝ :=
  if n = 0 then 0 else (empCount x y : ℝ) / n

/-- Unfolding formula for `Papers.arxiv_2504_14696.empDist`. -/
lemma empDist_def (x : Fin n → Fin k) (y : Fin k) :
    empDist x y = if n = 0 then 0 else (empCount x y : ℝ) / n := rfl

/-- Evaluation formula for `Papers.arxiv_2504_14696.empDist` when $n > 0$. -/
@[simp, grind =]
lemma empDist_of_pos (hn : 0 < n) (x : Fin n → Fin k) (y : Fin k) :
    empDist x y = (empCount x y : ℝ) / n := by
  simp [empDist_def, Nat.ne_of_gt hn]

/-- Every entry of `empDist x` is nonnegative. -/
lemma empDist_nonneg (x : Fin n → Fin k) (y : Fin k) : 0 ≤ empDist x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empDist_def]
  · rw [empDist_of_pos hn]
    positivity

/-- Every entry of `empDist x` is at most $1$. -/
lemma empDist_le_one (x : Fin n → Fin k) (y : Fin k) : empDist x y ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empDist_def]
  · rw [empDist_of_pos hn, div_le_one (by exact_mod_cast hn)]
    exact_mod_cast empCount_le x y

/-- For nonempty datasets ($n > 0$), the empirical probabilities sum to $1$. -/
lemma sum_empDist_eq_one (hn : 0 < n) (x : Fin n → Fin k) :
    ∑ y : Fin k, empDist x y = 1 := by
  simp only [empDist_of_pos hn]
  rw [← Finset.sum_div]
  have hsum : (∑ y : Fin k, (empCount x y : ℝ)) = n := by exact_mod_cast sum_empCount x
  rw [hsum, div_self (by exact_mod_cast Nat.ne_of_gt hn)]

/-- For $n > 0$, `empDist x` is a genuine finite probability distribution (`IsProbDist`). -/
lemma isProbDist_empDist (hn : 0 < n) (x : Fin n → Fin k) : IsProbDist (empDist x) :=
  isProbDist_iff.mpr ⟨empDist_nonneg x, sum_empDist_eq_one hn x⟩

/-- For $n > 0$, `empDist x y` agrees with the singleton real mass of
`TauCeti.Probability.empiricalFiniteMeasure x`. -/
lemma empDist_eq_empiricalFiniteMeasure_real (hn : 0 < n) (x : Fin n → Fin k) (y : Fin k) :
    empDist x y =
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure (Fin k)).real {y} := by
  rw [MeasureTheory.measureReal_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_singleton y)]
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hind : (∑ i : Fin n, ({y} : Set (Fin k)).indicator (1 : Fin k → ℝ≥0∞) (x i)) =
      (empCount x y : ℝ≥0∞) := by
    rw [empCount_eq_count, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hy : x i = y <;> simp [hy]
  rw [hcard, hind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, mul_comm, ← div_eq_mul_inv, empDist_of_pos hn]

/-- Neighboring-dataset sensitivity bound (Appendix A, Eq. (22)): for adjacent datasets `hadj`
of size $n > 0$, $|\hat{P}_{x^n}(y) - \hat{P}_{x'^n}(y)| \le \frac{1}{n}$. -/
lemma abs_empDist_sub_le_of_adjacentDatasets (hn : 0 < n) {x x' : Fin n → Fin k}
    (hadj : AdjacentDatasets x x') (y : Fin k) :
    |empDist x y - empDist x' y| ≤ (n : ℝ)⁻¹ := by
  rw [empDist_of_pos hn, empDist_of_pos hn, abs_sub_le_iff]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (empCount x y : ℝ) ≤ (empCount x' y : ℝ) + 1 := by
    exact_mod_cast empCount_le_add_one_of_adjacentDatasets hadj y
  have h2 : (empCount x' y : ℝ) ≤ (empCount x y : ℝ) + 1 := by
    exact_mod_cast empCount_le_add_one_of_adjacentDatasets hadj.symm y
  constructor
  · rw [div_sub_div_same, div_le_iff₀ hnpos, inv_mul_cancel₀ (ne_of_gt hnpos)]
    linarith
  · rw [div_sub_div_same, div_le_iff₀ hnpos, inv_mul_cancel₀ (ne_of_gt hnpos)]
    linarith

/-- One-sided neighboring-dataset bound: $\hat{P}_{x^n}(y) \le \hat{P}_{x'^n}(y) + \frac{1}{n}$. -/
lemma empDist_le_add_inv_of_adjacentDatasets (hn : 0 < n) {x x' : Fin n → Fin k}
    (hadj : AdjacentDatasets x x') (y : Fin k) :
    empDist x y ≤ empDist x' y + (n : ℝ)⁻¹ := by
  linarith [(abs_sub_le_iff.mp (abs_empDist_sub_le_of_adjacentDatasets hn hadj y)).1]

end EmpiricalDistribution

section UniformDistribution

/-- Discrete uniform probability distribution on $\mathrm{Fin}\,k$ for $k > 0$
(totalized to $0$ when $k = 0$). -/
noncomputable def uniformDist (k : ℕ) : Fin k → ℝ :=
  if k = 0 then 0 else fun _ ↦ (k : ℝ)⁻¹

/-- Unfolding formula for `Papers.arxiv_2504_14696.uniformDist`. -/
lemma uniformDist_def (k : ℕ) :
    uniformDist k = if k = 0 then 0 else fun _ ↦ (k : ℝ)⁻¹ := rfl

/-- Evaluation formula for `Papers.arxiv_2504_14696.uniformDist` when $k > 0$. -/
@[simp, grind =]
lemma uniformDist_of_pos {k : ℕ} (hk : 0 < k) (y : Fin k) :
    uniformDist k y = (k : ℝ)⁻¹ := by
  simp [uniformDist_def, Nat.ne_of_gt hk]

/-- Every entry of `uniformDist k` is nonnegative. -/
lemma uniformDist_nonneg (k : ℕ) (y : Fin k) : 0 ≤ uniformDist k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [uniformDist_def]
  · rw [uniformDist_of_pos hk]
    positivity

/-- For $k > 0$, the uniform probabilities on $\mathrm{Fin}\,k$ sum to $1$. -/
lemma sum_uniformDist_eq_one {k : ℕ} (hk : 0 < k) : ∑ y : Fin k, uniformDist k y = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  simp only [uniformDist_of_pos hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hk_ne]

/-- For $k > 0$, `uniformDist k` is a genuine finite probability distribution (`IsProbDist`). -/
lemma isProbDist_uniformDist {k : ℕ} (hk : 0 < k) : IsProbDist (uniformDist k) :=
  isProbDist_iff.mpr ⟨uniformDist_nonneg k, sum_uniformDist_eq_one hk⟩

/-- Simplex total variation diameter bound (Appendix A, Eq. (36)): for any distribution $P$ on
$\mathrm{Fin}\,k$ ($k > 0$), $d_{\mathrm{TV}}(\mathrm{Unif}[1:k], P) \le 1 - \frac{1}{k}$. -/
theorem finTvDist_uniformDist_le {k : ℕ} (hk : 0 < k) {P : Fin k → ℝ} (hP : IsProbDist P) :
    finTvDist (uniformDist k) P ≤ 1 - (k : ℝ)⁻¹ := by
  classical
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let Sle : Finset (Fin k) := Finset.univ.filter fun y ↦ P y ≤ (k : ℝ)⁻¹
  let Sgt : Finset (Fin k) := Finset.univ.filter fun y ↦ (k : ℝ)⁻¹ < P y
  have hdisj : Disjoint Sle Sgt := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact not_lt_of_ge (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
  have hunion : Sle ∪ Sgt = Finset.univ := by
    ext y
    simp only [Sle, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (le_or_gt (P y) (k : ℝ)⁻¹) trivial
  have hsum_unif : ∑ _y : Fin k, (k : ℝ)⁻¹ = 1 := by
    simpa [uniformDist_of_pos hk] using sum_uniformDist_eq_one hk
  have hsum_zero : ∑ y : Fin k, ((k : ℝ)⁻¹ - P y) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_unif, hP.sum_eq_one, sub_self]
  have hsplit : ∑ y ∈ Sle, ((k : ℝ)⁻¹ - P y) = ∑ y ∈ Sgt, (P y - (k : ℝ)⁻¹) := by
    have hsplit0 := hsum_zero
    rw [← hunion, Finset.sum_union hdisj] at hsplit0
    have hneg : ∑ y ∈ Sgt, ((k : ℝ)⁻¹ - P y) = - ∑ y ∈ Sgt, (P y - (k : ℝ)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    linarith
  have htv : finTvDist (uniformDist k) P = ∑ y ∈ Sle, ((k : ℝ)⁻¹ - P y) := by
    rw [finTvDist_apply, ← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ y ∈ Sle, |uniformDist k y - P y| = ∑ y ∈ Sle, ((k : ℝ)⁻¹ - P y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [uniformDist_of_pos hk, abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hy).2)]
    have hs2 : ∑ y ∈ Sgt, |uniformDist k y - P y| = ∑ y ∈ Sgt, (P y - (k : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [uniformDist_of_pos hk, abs_of_neg (sub_neg.mpr (Finset.mem_filter.mp hy).2), neg_sub]
    rw [hs1, hs2, ← hsplit]
    ring
  by_cases hgt : Sgt = ∅
  · have hsle : ∑ y ∈ Sle, ((k : ℝ)⁻¹ - P y) = 0 := by rw [hsplit, hgt, Finset.sum_empty]
    rw [htv, hsle, sub_nonneg, inv_le_one_iff₀]
    exact Or.inr (by exact_mod_cast hk)
  · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hgt
    have hy₀_not : y₀ ∉ Sle := Finset.disjoint_right.mp hdisj hy₀
    have hsub : Sle ⊆ Finset.univ.erase y₀ := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hy₀_not (hEq ▸ hy), Finset.mem_univ y⟩
    have hcard : (Sle.card : ℝ) ≤ (k : ℝ) - 1 := by
      have hc : Sle.card ≤ k - 1 := by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ y₀)] using Finset.card_le_card hsub
      have hk1 : 1 ≤ k := hk
      have hcR : (Sle.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hc
      rwa [Nat.cast_sub hk1, Nat.cast_one] at hcR
    calc
      finTvDist (uniformDist k) P = ∑ y ∈ Sle, ((k : ℝ)⁻¹ - P y) := htv
      _ ≤ ∑ _y ∈ Sle, (k : ℝ)⁻¹ :=
        Finset.sum_le_sum fun y _ ↦ sub_le_self _ (hP.nonneg y)
      _ = (Sle.card : ℝ) * (k : ℝ)⁻¹ := by simp
      _ ≤ ((k : ℝ) - 1) * (k : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr (le_of_lt hkpos))
      _ = 1 - (k : ℝ)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ (ne_of_gt hkpos), one_mul]

/-- Sharpness of `finTvDist_uniformDist_le`: on any Dirac point mass `Pi.single y₀ 1`,
$d_{\mathrm{TV}}(\mathrm{Unif}[1:k], \delta_{y_0}) = 1 - \frac{1}{k}$. -/
theorem finTvDist_uniformDist_single {k : ℕ} (hk : 0 < k) (y₀ : Fin k) :
    finTvDist (uniformDist k) (Pi.single y₀ (1 : ℝ)) = 1 - (k : ℝ)⁻¹ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hle1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  rw [finTvDist_apply]
  have hsum : ∑ y : Fin k, |uniformDist k y - (Pi.single y₀ (1 : ℝ) : Fin k → ℝ) y| =
      |(k : ℝ)⁻¹ - 1| + ∑ y ∈ Finset.univ.erase y₀, |(k : ℝ)⁻¹ - 0| := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)]
    refine congr_arg₂ (· + ·) ?_ (Finset.sum_congr rfl fun y hy ↦ ?_)
    · simp [uniformDist_of_pos hk]
    · simp [uniformDist_of_pos hk, Finset.ne_of_mem_erase hy]
  rw [hsum, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  simp only [sub_zero, abs_of_pos (inv_pos.mpr hkpos), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk1 : 1 ≤ k := hk
  rw [Nat.cast_sub hk1, Nat.cast_one]
  field_simp
  ring

end UniformDistribution

section OutputMarginalAndDP

variable {n k : ℕ}

/-- Output marginal distribution $Q(y) = \sum_{x^n \in [k]^n} M(x^n, y) \prod_{i=1}^n P(x_i)$
induced by applying discrete mechanism $M$ to $n$ i.i.d. observations from $P$. -/
noncomputable def outputMarginal (M : (Fin n → Fin k) → Fin k → ℝ) (P : Fin k → ℝ)
    (y : Fin k) : ℝ :=
  ∑ x : Fin n → Fin k, M x y * ∏ i : Fin n, P (x i)

/-- Unfolding formula for `Papers.arxiv_2504_14696.outputMarginal`. -/
lemma outputMarginal_def (M : (Fin n → Fin k) → Fin k → ℝ) (P : Fin k → ℝ) (y : Fin k) :
    outputMarginal M P y = ∑ x : Fin n → Fin k, M x y * ∏ i : Fin n, P (x i) := rfl

/-- Evaluation formula for `Papers.arxiv_2504_14696.outputMarginal`. -/
@[simp, grind =]
lemma outputMarginal_apply (M : (Fin n → Fin k) → Fin k → ℝ) (P : Fin k → ℝ) (y : Fin k) :
    outputMarginal M P y = ∑ x : Fin n → Fin k, M x y * ∏ i : Fin n, P (x i) := rfl

/-- When $M$ is a discrete Markov kernel and $P$ is a probability distribution, `outputMarginal M P`
is pointwise nonnegative. -/
lemma outputMarginal_nonneg {M : (Fin n → Fin k) → Fin k → ℝ} (hM : IsDiscreteMarkovKernel M)
    {P : Fin k → ℝ} (hP : IsProbDist P) (y : Fin k) :
    0 ≤ outputMarginal M P y :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hM.nonneg x y) (Finset.prod_nonneg fun i _ ↦ hP.nonneg (x i))

/-- When $M$ is a discrete Markov kernel and $P$ is a probability distribution, `outputMarginal M P`
sums to $1$. -/
lemma sum_outputMarginal_eq_one {M : (Fin n → Fin k) → Fin k → ℝ} (hM : IsDiscreteMarkovKernel M)
    {P : Fin k → ℝ} (hP : IsProbDist P) :
    ∑ y : Fin k, outputMarginal M P y = 1 := by
  simp only [outputMarginal_apply]
  rw [Finset.sum_comm]
  calc
    ∑ x : Fin n → Fin k, ∑ y : Fin k, M x y * ∏ i : Fin n, P (x i)
        = ∑ x : Fin n → Fin k, (∑ y : Fin k, M x y) * ∏ i : Fin n, P (x i) :=
      Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ x : Fin n → Fin k, ∏ i : Fin n, P (x i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hM.sum_eq_one x, one_mul]
    _ = ∏ _i : Fin n, ∑ y : Fin k, P y := (Fintype.prod_sum fun _ y ↦ P y).symm
    _ = 1 := Finset.prod_eq_one fun _ _ ↦ hP.sum_eq_one

/-- When $M$ is a discrete Markov kernel and $P$ is a probability distribution, `outputMarginal M P`
is a genuine probability distribution (`IsProbDist`). -/
lemma isProbDist_outputMarginal {M : (Fin n → Fin k) → Fin k → ℝ} (hM : IsDiscreteMarkovKernel M)
    {P : Fin k → ℝ} (hP : IsProbDist P) :
    IsProbDist (outputMarginal M P) :=
  isProbDist_iff.mpr ⟨outputMarginal_nonneg hM hP, sum_outputMarginal_eq_one hM hP⟩

/-- Monadic `PMF.bind` bridge: `outputMarginal M P y` equals the real mass at $y$ of binding
`ProbabilityTheory.prodPMF (fun _ ↦ hP.toPMF)` with `fun x ↦ (hM x).toPMF`. -/
lemma outputMarginal_eq_pmfBind {M : (Fin n → Fin k) → Fin k → ℝ} (hM : IsDiscreteMarkovKernel M)
    {P : Fin k → ℝ} (hP : IsProbDist P) (y : Fin k) :
    outputMarginal M P y =
      (((prodPMF fun _ : Fin n ↦ hP.toPMF).bind fun x ↦ (hM x).toPMF) y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top
      ((prodPMF fun _ : Fin n ↦ hP.toPMF).apply_ne_top x) ((hM x).toPMF.apply_ne_top y),
    outputMarginal_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_prodPMF_apply, (hM x).toReal_toPMF_apply y, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ (hP.toReal_toPMF_apply (x i)).symm

/-- Measure-theoretic `Measure.bind` bridge: `outputMarginal M P y` equals the real measure of
$\{y\}$ under `(InformationTheory.sampleMeasure hP.toPMF.toMeasure n).bind hM.toMeasure`. -/
lemma outputMarginal_eq_sampleBind_measureReal {M : (Fin n → Fin k) → Fin k → ℝ}
    (hM : IsDiscreteMarkovKernel M) {P : Fin k → ℝ} (hP : IsProbDist P) (y : Fin k) :
    outputMarginal M P y =
      ((InformationTheory.sampleMeasure hP.toPMF.toMeasure n).bind hM.toMeasure).real {y} := by
  have : IsProbabilityMeasure hP.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have : ∀ x, IsProbabilityMeasure (hM.toMeasure x) :=
    fun x ↦ hM.toMeasure_isProbabilityMeasure x
  have hmeas : AEMeasurable hM.toMeasure
      (InformationTheory.sampleMeasure hP.toPMF.toMeasure n) :=
    Measurable.of_discrete.aemeasurable
  rw [MeasureTheory.measureReal_def, Measure.bind_apply (measurableSet_singleton y) hmeas]
  simp only [lintegral_fintype, sampleMeasure_singleton]
  have hsingleton : ∀ x : Fin n → Fin k, hM.toMeasure x {y} = ENNReal.ofReal (M x y) := by
    intro x
    rw [hM.toMeasure_apply, (hM x).toMeasure_toPMF_singleton y]
  simp_rw [hsingleton]
  have hne : ∀ x : Fin n → Fin k,
      ENNReal.ofReal (M x y) * ∏ i : Fin n, hP.toPMF.toMeasure {x i} ≠ ⊤ := fun x ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _)
  rw [ENNReal.toReal_sum fun x _ ↦ hne x, outputMarginal_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hM.nonneg x y), ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← MeasureTheory.measureReal_def, hP.measureReal_toMeasure_toPMF_singleton (x i)]

/-- Definition 1 (Section 2, Eq. (3)): a discrete mechanism $M$ is $\alpha$-accurate on
distribution $P$ if $d_{\mathrm{TV}}(Q, P) \le \alpha$. -/
def IsAccurateOn (M : (Fin n → Fin k) → Fin k → ℝ) (P : Fin k → ℝ) (α : ℝ) : Prop :=
  finTvDist (outputMarginal M P) P ≤ α

/-- Unfolding formula for `Papers.arxiv_2504_14696.IsAccurateOn`. -/
lemma isAccurateOn_def (M : (Fin n → Fin k) → Fin k → ℝ) (P : Fin k → ℝ) (α : ℝ) :
    IsAccurateOn M P α = (finTvDist (outputMarginal M P) P ≤ α) := rfl

/-- Characterization of `Papers.arxiv_2504_14696.IsAccurateOn`. -/
@[simp, grind =]
lemma isAccurateOn_iff (M : (Fin n → Fin k) → Fin k → ℝ) (P : Fin k → ℝ) (α : ℝ) :
    IsAccurateOn M P α ↔ finTvDist (outputMarginal M P) P ≤ α := Iff.rfl

/-- Bridge equating `IsAccurateOn M P α` with `MeasureTheory.tvDist ≤ 2 * α` on `PMF.toMeasure`. -/
lemma isAccurateOn_iff_tvDist {M : (Fin n → Fin k) → Fin k → ℝ} (hM : IsDiscreteMarkovKernel M)
    {P : Fin k → ℝ} (hP : IsProbDist P) (α : ℝ) :
    IsAccurateOn M P α ↔
      MeasureTheory.tvDist (isProbDist_outputMarginal hM hP).toPMF.toMeasure
        hP.toPMF.toMeasure ≤ 2 * α := by
  rw [isAccurateOn_iff,
    PMF.tvDist_toMeasure_eq_two_mul_finTvDist (isProbDist_outputMarginal hM hP).toPMF hP.toPMF,
    IsProbDist.toProbDist_toPMF, IsProbDist.toProbDist_toPMF]
  constructor <;> intro h <;> linarith

/-- Definition 1 (Section 2): a discrete mechanism $M$ is $\alpha$-accurate on the class
$\mathcal{P}$ of all probability distributions on $\mathrm{Fin}\,k$ if it is $\alpha$-accurate on
every $P \in \mathcal{P}$. -/
def IsAccurate (M : (Fin n → Fin k) → Fin k → ℝ) (α : ℝ) : Prop :=
  ∀ P : Fin k → ℝ, IsProbDist P → IsAccurateOn M P α

/-- Unfolding formula for `Papers.arxiv_2504_14696.IsAccurate`. -/
lemma isAccurate_def (M : (Fin n → Fin k) → Fin k → ℝ) (α : ℝ) :
    IsAccurate M α = (∀ P : Fin k → ℝ, IsProbDist P → IsAccurateOn M P α) := rfl

/-- Characterization of `Papers.arxiv_2504_14696.IsAccurate`. -/
@[simp, grind =]
lemma isAccurate_iff (M : (Fin n → Fin k) → Fin k → ℝ) (α : ℝ) :
    IsAccurate M α ↔ ∀ P : Fin k → ℝ, IsProbDist P → IsAccurateOn M P α := Iff.rfl

/-- Definition 2 (Section 2, Eq. (4)): a discrete mechanism
$M : (\mathrm{Fin}\,n \to \mathrm{Fin}\,k) \to \mathrm{Fin}\,k \to \mathbb{R}$ is
$\varepsilon$-differentially private if it satisfies $\varepsilon$-pure differential privacy
(`InformationTheory.IsPureDP`) with respect to single-entry neighboring datasets
`InformationTheory.AdjacentDatasets`. -/
def IsEpsilonDP (M : (Fin n → Fin k) → Fin k → ℝ) (ε : ℝ) : Prop :=
  IsPureDP AdjacentDatasets M ε

/-- Unfolding formula for `Papers.arxiv_2504_14696.IsEpsilonDP`. -/
lemma isEpsilonDP_def (M : (Fin n → Fin k) → Fin k → ℝ) (ε : ℝ) :
    IsEpsilonDP M ε = IsPureDP AdjacentDatasets M ε := rfl

/-- Pointwise characterization of `Papers.arxiv_2504_14696.IsEpsilonDP`:
$\forall x \sim x', \forall y, M(x, y) \le e^\varepsilon M(x', y)$. -/
lemma isEpsilonDP_iff_pointwise (M : (Fin n → Fin k) → Fin k → ℝ) (ε : ℝ) :
    IsEpsilonDP M ε ↔
      ∀ ⦃x x' : Fin n → Fin k⦄, AdjacentDatasets x x' → ∀ y : Fin k, M x y ≤ Real.exp ε * M x' y :=
  isPureDP_iff_pointwise AdjacentDatasets M ε

/-- Measure-theoretic differential privacy bridge: any discrete Markov kernel satisfying
`IsEpsilonDP M ε` satisfies `InformationTheory.IsDifferentiallyPrivate hM.toMeasure ε 0`. -/
lemma IsEpsilonDP.isDifferentiallyPrivate_toMeasure {M : (Fin n → Fin k) → Fin k → ℝ}
    (hM : IsDiscreteMarkovKernel M) {ε : ℝ} (hDP : IsEpsilonDP M ε) :
    IsDifferentiallyPrivate hM.toMeasure ε 0 :=
  IsPureDP.isDifferentiallyPrivate_toMeasure hDP hM

end OutputMarginalAndDP

end Papers.arxiv_2504_14696
