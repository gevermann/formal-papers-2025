module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Enhancement
public import Papers.arxiv_2510_17329.Survival
import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Multiplicity of the Running Maximum of a Symmetric Finite-Range Walk

Formalizes Section 5 (equations `(5.2)`--`(5.4)`) of `paper.tex`
(`arXiv:2510.17329v1`): the nonnegative return probability `q = 1 - 1 / ℰ^2`, normalization and
mean of the shifted geometric limit law `maxMultiplicityLaw`, convergence of the running-maximum
multiplicity `ν_n` to `maxMultiplicityLaw (nonnegReturnProb hρ) k` via a three-block path
decomposition at the first and last maximizers, and the Pólya special case `⟨ν⟩ = 2`.

## Main declarations

* `Papers.«arxiv-2510.17329».nonnegReturnProb_nonneg`,
  `Papers.«arxiv-2510.17329».nonnegReturnProb_lt_one`,
  `Papers.«arxiv-2510.17329».nonnegReturnProb_eq`,
  `Papers.«arxiv-2510.17329».inv_one_sub_nonnegReturnProb`: bounds and exact formula
  `q = 1 - 1 / ℰ^2`.
* `Papers.«arxiv-2510.17329».maxMultiplicityAt_pos`,
  `Papers.«arxiv-2510.17329».maxMultiplicityAt_le`,
  `Papers.«arxiv-2510.17329».maxMultiplicityLaw_nonneg`,
  `Papers.«arxiv-2510.17329».tsum_maxMultiplicityLaw_eq_one_of_lt_one`,
  `Papers.«arxiv-2510.17329».tsum_maxMultiplicityLaw_eq_one`,
  `Papers.«arxiv-2510.17329».tsum_maxMultiplicityLaw_mul_of_lt_one`,
  `Papers.«arxiv-2510.17329».tsum_maxMultiplicityLaw_mul`: positivity, normalization, and mean
  multiplicity `⟨ν⟩ = ℰ^2`.
* `Papers.«arxiv-2510.17329».tendsto_maxMultiplicityAt`: limit distribution
  `ℙ(ν_n = k) → (1 - q) q^{k - 1}`.
* `Papers.«arxiv-2510.17329».polya_mean_multiplicity`: Pólya walk evaluation `q = 1/2`, `⟨ν⟩ = 2`.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{disc}`
  (lines 1071--1094, equations `(5.2)`--`(5.4)`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Private Canonical Walk Measure and Block-Splitting Helpers -/

private noncomputable def canonicalWalkMeasure {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (stepPMF hρ).toMeasure)

private instance instIsProbCanonicalWalk {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : IsProbabilityMeasure (canonicalWalkMeasure hρ) :=
  by dsimp [canonicalWalkMeasure]; infer_instance

private def canonicalWalkSum (u : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, u i

@[simp] private lemma canonicalWalkSum_zero (u : ℕ → ℤ) : canonicalWalkSum u 0 = 0 := by
  simp [canonicalWalkSum]

private lemma canonicalWalkSum_add (u : ℕ → ℤ) (m j : ℕ) : canonicalWalkSum u (m + j) =
    canonicalWalkSum u m + ∑ i ∈ Finset.range j, u (m + i) := by
  simp only [canonicalWalkSum, Finset.sum_range_add]

private lemma canonicalWalkSum_shift (u : ℕ → ℤ) (m j : ℕ) :
    canonicalWalkSum (fun i ↦ u (m + i)) j =
      canonicalWalkSum u (m + j) - canonicalWalkSum u m := by
  rw [canonicalWalkSum_add]; simp only [canonicalWalkSum]; ring

private lemma canonicalWalkSum_neg (u : ℕ → ℤ) (i : ℕ) :
    canonicalWalkSum (fun j ↦ -u j) i = -canonicalWalkSum u i := by
  simp [canonicalWalkSum, Finset.sum_neg_distrib]

private lemma sum_fin_lt_eq (u : ℕ → ℤ) {m j : ℕ} (hjm : j ≤ m) :
    (∑ i : Fin m, if i.1 < j then u i.1 else 0) = canonicalWalkSum u j := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < j then u i else 0) m, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext i; simp; omega) fun _ _ ↦ rfl

private lemma sum_fin_eq (u : ℕ → ℤ) (m : ℕ) : (∑ i : Fin m, u i.1) = canonicalWalkSum u m :=
  Fin.sum_univ_eq_sum_range u m

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ m ∈ Finset.range n, f (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma card_filter_range_eq_univ {n : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = (Finset.univ.filter fun i : Fin n ↦ p i.1).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun j ↦ if p j then 1 else 0) n]

private lemma measurable_canonicalWalkSum (n : ℕ) :
    Measurable (fun u : ℕ → ℤ ↦ canonicalWalkSum u n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private lemma measurable_prefix (n : ℕ) : Measurable (fun (u : ℕ → ℤ) (i : Fin n) ↦ u i.1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private lemma measurable_shift (m : ℕ) : Measurable (fun (u : ℕ → ℤ) i ↦ u (m + i)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (m + i)

private lemma measurableSet_nonnegZero (f : ℕ → (ℕ → ℤ) → ℤ) (hf : ∀ i, Measurable (f i))
    (n : ℕ) : MeasurableSet {u : ℕ → ℤ | (∀ i ≤ n, 0 ≤ f i u) ∧ f n u = 0} := by
  rw [show {u : ℕ → ℤ | (∀ i ≤ n, 0 ≤ f i u) ∧ f n u = 0} = (⋂ i ∈ Finset.range (n + 1),
      {u : ℕ → ℤ | 0 ≤ f i u}) ∩ {u : ℕ → ℤ | f n u = 0} by ext u; simp]
  exact (Finset.measurableSet_biInter _ fun i _ ↦
    measurableSet_le measurable_const (hf i)).inter ((measurableSet_singleton 0).preimage (hf n))

private lemma hasLaw_canonicalWalkSum {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    HasLaw canonicalWalkSum (walkLaw hρ) (canonicalWalkMeasure hρ) := by
  have hind : iIndepFun (fun i (u : ℕ → ℤ) ↦ u i) (canonicalWalkMeasure hρ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hlaw : ∀ i : ℕ, HasLaw (fun u : ℕ → ℤ ↦ u i) (stepPMF hρ).toMeasure
      (canonicalWalkMeasure hρ) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have h := TauCeti.Probability.hasLaw_markovChainLaw_partialSums
    (fun i ↦ measurable_pi_apply i) hind hlaw (0 : ℤ)
  rw [← walkLaw_def] at h
  convert h using 1; ext u n; simp [canonicalWalkSum]

private lemma walkLaw_real_eq_canonical {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    (walkLaw hρ).real S = (canonicalWalkMeasure hρ).real (canonicalWalkSum ⁻¹' S) := by
  have hl := hasLaw_canonicalWalkSum hρ
  rw [Measure.real_def, Measure.real_def, ← hl.map_eq,
    Measure.map_apply_of_aemeasurable hl.aemeasurable hS]

private lemma stepPMF_map_neg {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (stepPMF hρ).toMeasure.map Neg.neg = (stepPMF hρ).toMeasure := by
  classical
  ext s _
  rw [Measure.map_apply measurable_neg MeasurableSet.of_discrete,
    PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum]
  refine (tsum_congr fun b : ℤ ↦ ?_).trans
    ((Equiv.neg ℤ).tsum_eq fun b : ℤ ↦ s.indicator (stepPMF hρ) b)
  simp [Set.indicator_apply, stepPMF_apply, hρ.symm b]

private lemma canonicalWalkMeasure_map_neg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (canonicalWalkMeasure hρ).map (fun u i ↦ -u i) = canonicalWalkMeasure hρ := by
  dsimp [canonicalWalkMeasure]
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_neg), stepPMF_map_neg hρ]

private lemma canonicalWalkMeasure_preimage_neg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    (canonicalWalkMeasure hρ).real ((fun u i ↦ -u i) ⁻¹' S) =
      (canonicalWalkMeasure hρ).real S := by
  have hm : Measurable (fun (u : ℕ → ℤ) i ↦ -u i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  rw [Measure.real_def, Measure.real_def, ← Measure.map_apply hm hS,
    canonicalWalkMeasure_map_neg hρ]

private lemma survivalProbStep_zero_eq_canonical {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    survivalProbStep hρ n 0 = (canonicalWalkMeasure hρ).real
      {u : ℕ → ℤ | (∀ i ≤ n, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u n = 0} := by
  rw [survivalProbStep_def]; simp only [Nat.cast_zero]
  exact walkLaw_real_eq_canonical hρ (measurableSet_nonnegZero _ measurable_pi_apply n)

private lemma exists_first_zero_of_nonneg (f : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hnn : ∀ i ≤ n, 0 ≤ f i) (hn0 : f n = 0) :
    ∃ m ∈ Finset.Icc 1 n, f m = 0 ∧ ∀ i ∈ Finset.Ioo 0 m, 0 < f i := by
  let S := (Finset.Icc 1 n).filter fun m ↦ f m = 0
  have hS : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hn0⟩⟩
  have hm := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hmi := Finset.mem_Icc.mp hm.1
  refine ⟨S.min' hS, hm.1, hm.2, fun i hi ↦ ?_⟩
  rw [Finset.mem_Ioo] at hi
  exact lt_of_le_of_ne (hnn i (by omega)) fun hz ↦ by
    have := Finset.min'_le S i
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz.symm⟩)
    omega

private lemma canonicalWalkMeasure_prefix_inter_shift {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) (A : Set (Fin m → ℤ))
    {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    let P := canonicalWalkMeasure hρ
    P.real (((fun u (i : Fin m) ↦ u i.1) ⁻¹' A) ∩ ((fun u i ↦ u (m + i)) ⁻¹' B)) =
      P.real ((fun u (i : Fin m) ↦ u i.1) ⁻¹' A) * P.real B := by
  dsimp only; let P := canonicalWalkMeasure hρ
  have hind_set := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ (stepPMF hρ).toMeasure)
    (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun_set
    (Set.Iio m) (Set.Ici m) (Set.Iio_disjoint_Ici le_rfl) (fun i ↦ measurable_pi_apply i)
  let f : (Set.Iio m → ℤ) → (Fin m → ℤ) := fun w i ↦ w ⟨i.1, i.2⟩
  let g : (Set.Ici m → ℤ) → (ℕ → ℤ) := fun w i ↦ w ⟨m + i, Nat.le_add_right m i⟩
  have hf : Measurable f :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio m)
  have hg : Measurable g := measurable_pi_iff.mpr
    fun i ↦ measurable_pi_apply (⟨m + i, Nat.le_add_right m i⟩ : Set.Ici m)
  have hm_prod := (indepFun_iff_measure_inter_preimage_eq_mul.mp (hind_set.comp hf hg))
    A B MeasurableSet.of_discrete hB
  have hE₂ : P ((fun u i ↦ u (m + i)) ⁻¹' B) = P B := by
    rw [← Measure.map_apply (measurable_shift m) hB]
    exact congrArg (fun ν : Measure (ℕ → ℤ) ↦ ν B) (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ ↦ (stepPMF hρ).toMeasure) (add_right_injective m))
  change P (((fun u (i : Fin m) ↦ u i.1) ⁻¹' A) ∩ ((fun u i ↦ u (m + i)) ⁻¹' B)) =
    P ((fun u (i : Fin m) ↦ u i.1) ⁻¹' A) * P ((fun u i ↦ u (m + i)) ⁻¹' B) at hm_prod
  rw [Measure.real_def, hm_prod, hE₂, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

private lemma canonicalWalkMeasure_three_block_split {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (a r : ℕ) (A : Set (Fin a → ℤ))
    (B : Set (Fin r → ℤ)) {C : Set (ℕ → ℤ)} (hC : MeasurableSet C) :
    let P := canonicalWalkMeasure hρ
    P.real (((fun u (i : Fin a) ↦ u i.1) ⁻¹' A) ∩
      ((fun u (i : Fin r) ↦ u (a + i.1)) ⁻¹' B) ∩ ((fun u i ↦ u (a + r + i)) ⁻¹' C)) =
      P.real ((fun u (i : Fin a) ↦ u i.1) ⁻¹' A) *
        P.real ((fun u (i : Fin r) ↦ u i.1) ⁻¹' B) * P.real C := by
  dsimp only
  let B' : Set (ℕ → ℤ) :=
    ((fun (v : ℕ → ℤ) (i : Fin r) ↦ v i.1) ⁻¹' B) ∩ ((fun (v : ℕ → ℤ) i ↦ v (r + i)) ⁻¹' C)
  have hB'_meas : MeasurableSet B' :=
    (MeasurableSet.of_discrete.preimage (measurable_prefix r)).inter
      (hC.preimage (measurable_shift r))
  rw [show (((fun (u : ℕ → ℤ) (i : Fin a) ↦ u i.1) ⁻¹' A) ∩
        ((fun (u : ℕ → ℤ) (i : Fin r) ↦ u (a + i.1)) ⁻¹' B) ∩
        ((fun (u : ℕ → ℤ) i ↦ u (a + r + i)) ⁻¹' C)) =
        ((fun (u : ℕ → ℤ) (i : Fin a) ↦ u i.1) ⁻¹' A) ∩
          ((fun (u : ℕ → ℤ) i ↦ u (a + i)) ⁻¹' B') by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, B', Nat.add_assoc]; tauto,
    canonicalWalkMeasure_prefix_inter_shift hρ a A hB'_meas,
    canonicalWalkMeasure_prefix_inter_shift hρ r B hC, mul_assoc]

/-! ### Section 5: First Returns, Return Counts, and `q = 1 - 1 / ℰ^2` -/

private def firstNonnegReturnSet (m : ℕ) : Set (ℕ → ℤ) :=
  {ω : ℕ → ℤ | (∀ i ≤ m, 0 ≤ ω i) ∧ ω m = 0 ∧ ∀ i ∈ Finset.Ioo 0 m, 0 < ω i}

private lemma measurableSet_firstNonnegReturnSet (m : ℕ) :
    MeasurableSet (firstNonnegReturnSet m) := by
  rw [show firstNonnegReturnSet m =
      (⋂ i ∈ Finset.range (m + 1), {ω : ℕ → ℤ | 0 ≤ ω i}) ∩
        {ω : ℕ → ℤ | ω m = 0} ∩ (⋂ i ∈ Finset.Ioo 0 m, {ω : ℕ → ℤ | 0 < ω i}) by
    ext ω; simp [firstNonnegReturnSet]; tauto]
  exact ((Finset.measurableSet_biInter _ fun i _ ↦
    measurableSet_le measurable_const (measurable_pi_apply i)).inter
    ((measurableSet_singleton 0).preimage (measurable_pi_apply m))).inter
    (Finset.measurableSet_biInter _ fun i _ ↦
      measurableSet_lt measurable_const (measurable_pi_apply i))

private lemma firstNonnegReturnSet_pairwiseDisjoint :
    Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint (firstNonnegReturnSet (m₁ + 1)) (firstNonnegReturnSet (m₂ + 1)) := by
  intro m₁ m₂ hne; rw [Set.disjoint_left]; intro ω h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl 0 (h₁.2.1 ▸ h₂.2.2 (m₁ + 1) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))
  · exact lt_irrefl 0 (h₂.2.1 ▸ h₁.2.2 (m₂ + 1) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))

private lemma iUnion_firstNonnegReturnSet :
    (⋃ m : ℕ, firstNonnegReturnSet (m + 1)) =
      {ω : ℕ → ℤ | ∃ m ≥ 1, (∀ i ≤ m, 0 ≤ ω i) ∧ ω m = 0} := by
  ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, firstNonnegReturnSet]; constructor
  · rintro ⟨m, h1, hm0, _⟩; exact ⟨m + 1, by omega, h1, hm0⟩
  · rintro ⟨m, hm1, hnn, hm0⟩
    obtain ⟨m₀, hm₀_icc, hm₀_0, hpos⟩ := exists_first_zero_of_nonneg ω hm1 hnn hm0
    have hm₀_b := Finset.mem_Icc.mp hm₀_icc
    refine ⟨m₀ - 1, ?_, ?_, ?_⟩ <;> rw [Nat.sub_add_cancel hm₀_b.1]
    exacts [fun i hi ↦ hnn i (hi.trans hm₀_b.2), hm₀_0, hpos]

private noncomputable def firstReturnProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else (walkLaw hρ).real (firstNonnegReturnSet m)

@[simp] private lemma firstReturnProb_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : firstReturnProb hρ 0 = 0 := by simp [firstReturnProb]

private lemma firstReturnProb_succ {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (m : ℕ) : firstReturnProb hρ (m + 1) = (walkLaw hρ).real (firstNonnegReturnSet (m + 1)) := by
  simp [firstReturnProb]

private lemma firstReturnProb_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) : 0 ≤ firstReturnProb hρ m := by
  dsimp [firstReturnProb]; split_ifs; exacts [le_rfl, measureReal_nonneg]

private lemma summable_firstReturnProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : Summable (firstReturnProb hρ) := by
  refine summable_of_sum_range_le (firstReturnProb_nonneg hρ) (c := 1) fun N ↦ ?_
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', firstReturnProb_zero, add_zero,
      Finset.sum_congr rfl fun m _ ↦ firstReturnProb_succ hρ m,
      ← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ firstNonnegReturnSet_pairwiseDisjoint hne)
        fun m _ ↦ measurableSet_firstNonnegReturnSet (m + 1)]
    exact measureReal_le_one

private lemma tsum_firstReturnProb_eq_nonnegReturnProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (∑' m : ℕ, firstReturnProb hρ m) = nonnegReturnProb hρ := by
  rw [(summable_firstReturnProb hρ).tsum_eq_zero_add, firstReturnProb_zero, zero_add,
    show (fun m : ℕ ↦ firstReturnProb hρ (m + 1)) =
      fun m : ℕ ↦ (walkLaw hρ).real (firstNonnegReturnSet (m + 1)) from
      funext (firstReturnProb_succ hρ),
    nonnegReturnProb_def, ← iUnion_firstNonnegReturnSet, Measure.real_def,
    measure_iUnion firstNonnegReturnSet_pairwiseDisjoint
      (fun m ↦ measurableSet_firstNonnegReturnSet (m + 1)),
    ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top _ _]; rfl

private def firstReturnPrefSet (m : ℕ) : Set (Fin m → ℤ) :=
  {w | (∀ i ≤ m, 0 ≤ ∑ j : Fin m, if j.1 < i then w j else 0) ∧ (∑ j : Fin m, w j) = 0 ∧
    ∀ i ∈ Finset.Ioo 0 m, 0 < ∑ j : Fin m, if j.1 < i then w j else 0}

private lemma firstReturnPrefSet_preimage (m : ℕ) :
    (fun (u : ℕ → ℤ) (i : Fin m) ↦ u i.1) ⁻¹' firstReturnPrefSet m =
      canonicalWalkSum ⁻¹' firstNonnegReturnSet m := by
  ext u; simp only [Set.mem_preimage, firstReturnPrefSet, firstNonnegReturnSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i hi ↦ sum_fin_lt_eq u hi ▸ h1 i hi, sum_fin_eq u m ▸ h2,
      fun i hi ↦ sum_fin_lt_eq u (Finset.mem_Ioo.mp hi).2.le ▸ h3 i hi⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i hi ↦ (sum_fin_lt_eq u hi).symm ▸ h1 i hi,
      (sum_fin_eq u m).symm ▸ h2,
      fun i hi ↦ (sum_fin_lt_eq u (Finset.mem_Ioo.mp hi).2.le).symm ▸ h3 i hi⟩⟩

private lemma firstReturnProb_eq_canonical {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {m : ℕ} (hm : 1 ≤ m) : firstReturnProb hρ m =
      (canonicalWalkMeasure hρ).real ((fun u (i : Fin m) ↦ u i.1) ⁻¹' firstReturnPrefSet m) := by
  dsimp [firstReturnProb]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hm),
    firstReturnPrefSet_preimage]
  exact walkLaw_real_eq_canonical hρ (measurableSet_firstNonnegReturnSet m)

private lemma firstReturnPref_shift_disjoint (n : ℕ) (B : ℕ → Set (ℕ → ℤ)) :
    Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) fun m ↦
      ((fun (u : ℕ → ℤ) (i : Fin m) ↦ u i.1) ⁻¹' firstReturnPrefSet m) ∩
        ((fun (u : ℕ → ℤ) i ↦ u (m + i)) ⁻¹' B (n - m)) := by
  intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Set.disjoint_left]; rintro u ⟨h₁, _⟩ ⟨h₂, _⟩
  rw [firstReturnPrefSet_preimage] at h₁ h₂
  have hm₁_1 := (Finset.mem_Icc.mp hm₁).1; have hm₂_1 := (Finset.mem_Icc.mp hm₂).1
  exact Set.disjoint_left.mp (@firstNonnegReturnSet_pairwiseDisjoint (m₁ - 1) (m₂ - 1)
    (by omega)) (by rw [Nat.sub_add_cancel hm₁_1]; exact h₁)
    (by rw [Nat.sub_add_cancel hm₂_1]; exact h₂)

private def nonnegReturnCountSet (r k : ℕ) : Set (ℕ → ℤ) :=
  {ω : ℕ → ℤ | (∀ j ≤ r, 0 ≤ ω j) ∧ ω r = 0 ∧
    ((Finset.range (r + 1)).filter fun j ↦ ω j = 0).card = k}

private lemma measurableSet_nonnegReturnCountSet (r k : ℕ) :
    MeasurableSet (nonnegReturnCountSet r k) := by
  let S : Set (Fin (r + 1) → ℤ) :=
    {w | (∀ i : Fin (r + 1), 0 ≤ w i) ∧ w (Fin.last r) = 0 ∧
      (Finset.univ.filter fun i : Fin (r + 1) ↦ w i = 0).card = k}
  have heq : nonnegReturnCountSet r k = (fun (ω : ℕ → ℤ) (i : Fin (r + 1)) ↦ ω i.1) ⁻¹' S := by
    ext ω; simp only [nonnegReturnCountSet, Set.mem_ofPred_eq, Set.mem_preimage, S, Fin.val_last,
      card_filter_range_eq_univ]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ h1 i.1 (Nat.lt_succ_iff.mp i.2), h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, Nat.lt_succ_of_le hj⟩, h2, h3⟩⟩
  rw [heq]; exact MeasurableSet.of_discrete.preimage (measurable_prefix (r + 1))

private noncomputable def returnCountProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (r k : ℕ) : ℝ :=
  (walkLaw hρ).real (nonnegReturnCountSet r k)

private lemma returnCountProb_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (r k : ℕ) : 0 ≤ returnCountProb hρ r k := by
  dsimp [returnCountProb]; exact measureReal_nonneg

private lemma returnCountProb_eq_canonical {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (r k : ℕ) :
    returnCountProb hρ r k =
      (canonicalWalkMeasure hρ).real (canonicalWalkSum ⁻¹' nonnegReturnCountSet r k) :=
  walkLaw_real_eq_canonical hρ (measurableSet_nonnegReturnCountSet r k)

private lemma returnCountProb_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (r : ℕ) :
    returnCountProb hρ r 1 = if r = 0 then 1 else 0 := by
  rw [returnCountProb_eq_canonical hρ r 1]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show canonicalWalkSum ⁻¹'
      nonnegReturnCountSet 0 1 = Set.univ by
        ext u; have h0 : ({0} : Finset ℕ).filter (fun j ↦ canonicalWalkSum u j = 0) = {0} := by
          simp
        simp [nonnegReturnCountSet, h0],
      probReal_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, show canonicalWalkSum ⁻¹'
      nonnegReturnCountSet r 1 = ∅ by
        ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          nonnegReturnCountSet, Set.mem_ofPred_eq, not_and]; intro _ hr0 hcard
        have h2 : 2 ≤ ((Finset.range (r + 1)).filter fun j ↦ canonicalWalkSum u j = 0).card :=
          Finset.one_lt_card.mpr ⟨0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.zero_lt_succ r), canonicalWalkSum_zero u⟩, r,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self r), hr0⟩, hr.symm⟩
        omega, measureReal_empty]

private lemma returnCountProb_zero_of_two_le {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {k : ℕ} (hk : 2 ≤ k) :
    returnCountProb hρ 0 k = 0 := by
  rw [returnCountProb_eq_canonical hρ 0 k,
    show canonicalWalkSum ⁻¹' nonnegReturnCountSet 0 k = ∅ by
      ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        nonnegReturnCountSet, Set.mem_ofPred_eq, not_and]; intro _ _ hcard
      have hle : ((Finset.range 1).filter fun j ↦ canonicalWalkSum u j = 0).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range 1)
      rw [Nat.zero_add] at hcard; omega, measureReal_empty]

private lemma card_zero_filter_split (u : ℕ → ℤ) {m r : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r)
    (hm0 : canonicalWalkSum u m = 0) (hpos : ∀ i ∈ Finset.Ioo 0 m, 0 < canonicalWalkSum u i) :
    ((Finset.range (r + 1)).filter fun j ↦ canonicalWalkSum u j = 0).card =
      ((Finset.range (r - m + 1)).filter fun t ↦
        canonicalWalkSum (fun i ↦ u (m + i)) t = 0).card + 1 := by
  have hfilt : ((Finset.range (r + 1)).filter fun j ↦ canonicalWalkSum u j = 0) =
      insert 0 (((Finset.range (r - m + 1)).filter fun t ↦
        canonicalWalkSum (fun i ↦ u (m + i)) t = 0).image (fun t ↦ m + t)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj_lt, hj0⟩; rcases eq_or_ne j 0 with rfl | hj_ne
      · exact Or.inl rfl
      · right; have hmj : m ≤ j := by
          by_contra hlt; push Not at hlt
          exact absurd (hpos j (Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hj_ne, hlt⟩)) (by omega)
        refine ⟨j - m, ⟨by omega, ?_⟩, by omega⟩
        rw [canonicalWalkSum_shift, hm0, sub_zero, show m + (j - m) = j by omega]; exact hj0
    · rintro (rfl | ⟨t, ⟨ht_lt, ht0⟩, rfl⟩)
      · exact ⟨Nat.zero_lt_succ r, canonicalWalkSum_zero u⟩
      · refine ⟨by omega, ?_⟩; rw [canonicalWalkSum_shift, hm0, sub_zero] at ht0; exact ht0
  rw [hfilt, Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_image_of_injective _ (add_right_injective m)]

private lemma returnCountProb_succ {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    returnCountProb hρ r (k + 1) =
      ∑ m ∈ Finset.Icc 1 r, firstReturnProb hρ m * returnCountProb hρ (r - m) k := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [returnCountProb_zero_of_two_le hρ (by omega : 2 ≤ k + 1)]
  rw [returnCountProb_eq_canonical hρ r (k + 1)]
  let B : ℕ → Set (ℕ → ℤ) := fun s ↦ canonicalWalkSum ⁻¹' nonnegReturnCountSet s k
  have hB_meas (s) : MeasurableSet (B s) := (measurableSet_nonnegReturnCountSet s k).preimage
    (measurable_pi_iff.mpr measurable_canonicalWalkSum)
  have hpart : canonicalWalkSum ⁻¹' nonnegReturnCountSet r (k + 1) =
      ⋃ m ∈ Finset.Icc 1 r,
        ((fun u (i : Fin m) ↦ u i.1) ⁻¹' firstReturnPrefSet m) ∩
          ((fun u i ↦ u (m + i)) ⁻¹' B (r - m)) := by
    ext u; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc,
      exists_prop, B, firstReturnPrefSet_preimage, firstNonnegReturnSet,
      nonnegReturnCountSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnn, hr0, hcard⟩
      obtain ⟨m, hm_icc, hm0, hpos⟩ :=
        exists_first_zero_of_nonneg (canonicalWalkSum u) (Nat.pos_of_ne_zero hr) hnn hr0
      have hm_b := Finset.mem_Icc.mp hm_icc
      refine ⟨m, hm_b, ⟨fun i hi ↦ hnn i (hi.trans hm_b.2), hm0, hpos⟩, ⟨fun j hj ↦ ?_, ?_, ?_⟩⟩
      · rw [canonicalWalkSum_shift, hm0, sub_zero]; exact hnn (m + j) (by omega)
      · rw [canonicalWalkSum_shift, hm0, sub_zero, show m + (r - m) = r by omega]; exact hr0
      · have hc := card_zero_filter_split u hm_b.1 hm_b.2 hm0 hpos; omega
    · rintro ⟨m, ⟨hm1, hmr⟩, ⟨h1, hm0, hpos⟩, ⟨h2, hrm0, hcard2⟩⟩
      refine ⟨fun i hi ↦ ?_, ?_, by rw [card_zero_filter_split u hm1 hmr hm0 hpos, hcard2]⟩
      · rcases le_or_gt i m with him | hmi
        · exact h1 i him
        · have h := h2 (i - m) (by omega)
          rwa [canonicalWalkSum_shift, hm0, sub_zero, show m + (i - m) = i by omega] at h
      · rwa [canonicalWalkSum_shift, hm0, sub_zero, show m + (r - m) = r by omega] at hrm0
  rw [hpart, measureReal_biUnion_finset (firstReturnPref_shift_disjoint r B) fun m _ ↦
    (MeasurableSet.of_discrete.preimage (measurable_prefix m)).inter
      ((hB_meas (r - m)).preimage (measurable_shift m))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [canonicalWalkMeasure_prefix_inter_shift hρ m (firstReturnPrefSet m) (hB_meas (r - m)),
    ← firstReturnProb_eq_canonical hρ (Finset.mem_Icc.mp hm).1,
    ← returnCountProb_eq_canonical hρ (r - m) k]

private lemma sum_returnCountProb_eq_survivalProbStep {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {r n : ℕ} (hrn : r ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n + 1), returnCountProb hρ r k) = survivalProbStep hρ r 0 := by
  simp_rw [returnCountProb_eq_canonical hρ r]
  have hpart : {u : ℕ → ℤ | (∀ i ≤ r, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u r = 0} =
      ⋃ k ∈ Finset.Icc 1 (n + 1), canonicalWalkSum ⁻¹' nonnegReturnCountSet r k := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, nonnegReturnCountSet,
      Finset.mem_Icc, exists_prop]
    refine ⟨fun ⟨hnn, hr0⟩ ↦ ⟨_, ⟨Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ r), canonicalWalkSum_zero u⟩⟩,
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_range (r + 1))).trans (by omega)⟩,
      hnn, hr0, rfl⟩, fun ⟨_, _, hnn, hr0, _⟩ ↦ ⟨hnn, hr0⟩⟩
  rw [survivalProbStep_zero_eq_canonical hρ r, ← measureReal_biUnion_finset
    (f := fun k ↦ canonicalWalkSum ⁻¹' nonnegReturnCountSet r k)
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.2.symm.trans h2.2.2))
    (fun k _ ↦ (measurableSet_nonnegReturnCountSet r k).preimage
      (measurable_pi_iff.mpr measurable_canonicalWalkSum)), ← hpart]

private lemma survivalProbStep_zero_decomp {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    survivalProbStep hρ n 0 = (if n = 0 then 1 else 0) +
      ∑ m ∈ Finset.Icc 1 n, firstReturnProb hρ m * survivalProbStep hρ (n - m) 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [survivalProbStep_zero]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_add,
    ← sum_returnCountProb_eq_survivalProbStep hρ (le_rfl : n ≤ n),
    sum_Icc_one_eq_sum_range, Finset.sum_range_succ', Nat.zero_add,
    returnCountProb_one hρ n, ite_eq_right_iff.mpr fun h ↦ absurd h hn, add_zero,
    ← sum_Icc_one_eq_sum_range (fun k ↦ returnCountProb hρ n (k + 1)) n,
    Finset.sum_congr rfl fun k hk ↦ returnCountProb_succ hρ n (Finset.mem_Icc.mp hk).1,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hsum := sum_returnCountProb_eq_survivalProbStep hρ (show n - m ≤ n - 1 by omega)
  rw [show (n - 1) + 1 = n by omega] at hsum; rw [← Finset.mul_sum, hsum]

private lemma nonnegReturnProb_mul_survivalGreen_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    nonnegReturnProb hρ * survivalGreen hρ 0 = survivalGreen hρ 0 - 1 := by
  have hsum_q : Summable (fun m : ℕ ↦ ‖firstReturnProb hρ m‖) := by
    simpa [Real.norm_eq_abs, fun m ↦ abs_of_nonneg (firstReturnProb_nonneg hρ m)] using
      summable_firstReturnProb hρ
  have hsum_g : Summable (fun m : ℕ ↦ ‖survivalProbStep hρ m 0‖) := by
    simpa [Real.norm_eq_abs, fun m ↦ abs_of_nonneg (survivalProbStep_nonneg hρ m 0)] using
      summable_survivalProbStep hρ 0
  have hprod := (hasSum_sum_range_mul_of_summable_norm hsum_q hsum_g).tsum_eq
  rw [tsum_firstReturnProb_eq_nonnegReturnProb hρ, ← survivalGreen_def] at hprod
  have hconv : (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1),
      firstReturnProb hρ m * survivalProbStep hρ (n - m) 0) =
      fun n : ℕ ↦ if n = 0 then 0 else survivalProbStep hρ n 0 := by
    ext n; rw [Finset.sum_range_succ', Nat.sub_zero, firstReturnProb_zero, zero_mul, add_zero,
      ← sum_Icc_one_eq_sum_range (fun m ↦ firstReturnProb hρ m * survivalProbStep hρ (n - m) 0) n]
    have hdec := survivalProbStep_zero_decomp hρ n
    split_ifs with hn
    · subst hn; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_add] at hdec; exact hdec.symm
  have hsucc : (fun n : ℕ ↦ if n + 1 = 0 then (0 : ℝ) else survivalProbStep hρ (n + 1) 0) =
      fun n : ℕ ↦ survivalProbStep hρ (n + 1) 0 := funext fun n ↦ by simp
  have hsum_ite : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else survivalProbStep hρ n 0) := by
    rw [← summable_nat_add_iff 1, hsucc]
    exact (summable_nat_add_iff 1).mpr (summable_survivalProbStep hρ 0)
  have hsg : survivalGreen hρ 0 = 1 + ∑' n : ℕ, survivalProbStep hρ (n + 1) 0 := by
    rw [survivalGreen_def, (summable_survivalProbStep hρ 0).tsum_eq_zero_add,
      survivalProbStep_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [hconv, hsum_ite.tsum_eq_zero_add, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add,
    hsucc] at hprod
  rw [hsg] at hprod ⊢; linarith

/-- Nonnegativity `0 ≤ q` of the nonnegative return probability. -/
theorem nonnegReturnProb_nonneg {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    0 ≤ nonnegReturnProb hρ := by
  rw [nonnegReturnProb_def]; exact measureReal_nonneg

/-- Exact formula `q = 1 - 1 / ℰ^2` for the nonnegative return probability. -/
theorem nonnegReturnProb_eq {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    nonnegReturnProb hρ = 1 - 1 / enhancementFactor hρ ^ 2 := by
  have hmul := nonnegReturnProb_mul_survivalGreen_zero hρ; rw [survivalGreen_zero hρ] at hmul
  have hne : enhancementFactor hρ ^ 2 ≠ 0 := by
    have h1 := one_le_enhancementFactor hρ; positivity
  apply mul_right_cancel₀ hne; rw [sub_mul, one_mul, div_mul_cancel₀ _ hne]; linarith

/-- Strict upper bound `q < 1` on the nonnegative return probability. -/
theorem nonnegReturnProb_lt_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    nonnegReturnProb hρ < 1 := by
  rw [nonnegReturnProb_eq hρ]; have h1 := one_le_enhancementFactor hρ
  linarith [one_div_pos.mpr (by positivity : 0 < enhancementFactor hρ ^ 2)]

/-- Reciprocal relation `1 / (1 - q) = ℰ^2` for the nonnegative return probability. -/
theorem inv_one_sub_nonnegReturnProb {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    1 / (1 - nonnegReturnProb hρ) = enhancementFactor hρ ^ 2 := by
  rw [nonnegReturnProb_eq hρ, sub_sub_cancel, one_div_one_div]

/-! ### Section 5: Multiplicity Positivity, Normalization, and Mean -/

/-- Positivity `1 ≤ ν_n(ω)` of the running-maximum multiplicity. -/
theorem maxMultiplicityAt_pos (n : ℕ) (ω : ℕ → ℤ) : 1 ≤ maxMultiplicityAt n ω := by
  rw [maxMultiplicityAt_def, walkMaxAt_def]
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' hne ω
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hj_eq.symm⟩⟩

/-- Upper bound `ν_n(ω) ≤ n + 1` on the running-maximum multiplicity. -/
theorem maxMultiplicityAt_le (n : ℕ) (ω : ℕ → ℤ) : maxMultiplicityAt n ω ≤ n + 1 := by
  rw [maxMultiplicityAt_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))

/-- Nonnegativity of the shifted geometric limit law `maxMultiplicityLaw q k` for `0 ≤ q ≤ 1`. -/
theorem maxMultiplicityLaw_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ maxMultiplicityLaw q k := by
  rw [maxMultiplicityLaw_def]; split_ifs
  exacts [le_rfl, mul_nonneg (sub_nonneg.mpr hq1) (pow_nonneg hq0 _)]

/-- Total mass `∑' k, maxMultiplicityLaw q k = 1` for any `0 ≤ q < 1`. -/
theorem tsum_maxMultiplicityLaw_eq_one_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, maxMultiplicityLaw q k) = 1 := by
  have hsum : Summable (fun k : ℕ ↦ maxMultiplicityLaw q k) := by
    rw [← summable_nat_add_iff 1]
    simpa [maxMultiplicityLaw_def] using (summable_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
  rw [hsum.tsum_eq_zero_add, maxMultiplicityLaw_zero, zero_add,
    show (fun k : ℕ ↦ maxMultiplicityLaw q (k + 1)) = fun k : ℕ ↦ (1 - q) * q ^ k by
      ext k; simp [maxMultiplicityLaw_def],
    tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, mul_inv_cancel₀ (sub_ne_zero.mpr hq1.ne')]

/-- Total mass `∑' k, maxMultiplicityLaw (nonnegReturnProb hρ) k = 1`. -/
theorem tsum_maxMultiplicityLaw_eq_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (∑' k : ℕ, maxMultiplicityLaw (nonnegReturnProb hρ) k) = 1 :=
  tsum_maxMultiplicityLaw_eq_one_of_lt_one (nonnegReturnProb_nonneg hρ)
    (nonnegReturnProb_lt_one hρ)

/-- First moment `∑' k, k * maxMultiplicityLaw q k = 1 / (1 - q)` for any `0 ≤ q < 1`. -/
theorem tsum_maxMultiplicityLaw_mul_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, (k : ℝ) * maxMultiplicityLaw q k) = 1 / (1 - q) := by
  have hgeom : Summable (fun k : ℕ ↦ ‖q ^ k‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _)] using
      summable_geometric_of_lt_one hq0 hq1
  have hprod := hasSum_sum_range_mul_of_summable_norm hgeom hgeom
  have hconv : (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), q ^ m * q ^ (n - m)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ n := by
    ext n; rw [Finset.sum_congr rfl fun m hm ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hconv, tsum_geometric_of_lt_one hq0 hq1] at hprod
  have h1 : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * maxMultiplicityLaw q (k + 1)) =
      fun k : ℕ ↦ (1 - q) * (((k + 1 : ℕ) : ℝ) * q ^ k) := by
    ext k; simp [maxMultiplicityLaw_def]; ring
  have hsum_k : Summable (fun k : ℕ ↦ (k : ℝ) * maxMultiplicityLaw q k) := by
    rw [← summable_nat_add_iff 1, h1]; exact hprod.summable.mul_left (1 - q)
  rw [hsum_k.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add, h1, tsum_mul_left,
    hprod.tsum_eq]
  have hne := sub_ne_zero.mpr hq1.ne'; field_simp [hne]

/-- Mean multiplicity `∑' k, k * maxMultiplicityLaw (nonnegReturnProb hρ) k = ℰ^2`. -/
theorem tsum_maxMultiplicityLaw_mul {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (∑' k : ℕ, (k : ℝ) * maxMultiplicityLaw (nonnegReturnProb hρ) k) =
      enhancementFactor hρ ^ 2 := by
  rw [tsum_maxMultiplicityLaw_mul_of_lt_one (nonnegReturnProb_nonneg hρ)
    (nonnegReturnProb_lt_one hρ), inv_one_sub_nonnegReturnProb hρ]

/-- Special case of the simple Pólya walk (`K = 1`, `ρ_{±1} = 1/2`): `q = 1/2` and `⟨ν⟩ = 2`. -/
theorem polya_mean_multiplicity (hρ : IsSymmFiniteRangeStepDist 1 (simpleStepDist (1 / 2))) :
    nonnegReturnProb hρ = 1 / 2 ∧
      (∑' k : ℕ, (k : ℝ) * maxMultiplicityLaw (nonnegReturnProb hρ) k) = 2 := by
  obtain ⟨rf⟩ := exists_rootFactorization hρ
  have he := enhancementFactor_eq_rootEnhancement hρ rf
  rw [rootEnhancement_def, show (∏ a : Fin (1 - 1), rf.roots a) = 1 from Finset.prod_empty,
    Complex.one_re,
    show simpleStepDist (1 / 2) ((1 : ℕ) : ℤ) = 1 / 2 by rw [simpleStepDist_def]; norm_num]
    at he
  have hesq : enhancementFactor hρ ^ 2 = 2 := by rw [he, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨by rw [nonnegReturnProb_eq hρ, hesq]; norm_num,
    by rw [tsum_maxMultiplicityLaw_mul hρ, hesq]⟩

/-! ### Section 5: Three-Block Path Decomposition and Asymptotic Limit -/

private lemma summable_returnCountProb_and_tsum {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∀ k : ℕ, 1 ≤ k →
      Summable (fun r : ℕ ↦ returnCountProb hρ r k) ∧
        (∑' r : ℕ, returnCountProb hρ r k) = nonnegReturnProb hρ ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp_rw [returnCountProb_one hρ, Nat.sub_self, pow_zero]
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun r hr ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hr),
      by rw [tsum_eq_single 0 (fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hr),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]⟩
  | succ k hk ih =>
    rcases ih with ⟨hsum_k, htsum_k⟩
    have hprod := hasSum_sum_range_mul_of_summable_norm (f := firstReturnProb hρ)
      (g := fun r ↦ returnCountProb hρ r k)
      (by simpa [Real.norm_eq_abs, fun m ↦ abs_of_nonneg (firstReturnProb_nonneg hρ m)] using
        summable_firstReturnProb hρ)
      (by simpa [Real.norm_eq_abs, fun r ↦ abs_of_nonneg (returnCountProb_nonneg hρ r k)] using
        hsum_k)
    rw [show (fun r : ℕ ↦ ∑ m ∈ Finset.range (r + 1),
        firstReturnProb hρ m * returnCountProb hρ (r - m) k) =
        fun r ↦ returnCountProb hρ r (k + 1) by
      ext r; rw [Finset.sum_range_succ', Nat.sub_zero, firstReturnProb_zero, zero_mul, add_zero,
        returnCountProb_succ hρ r hk, sum_Icc_one_eq_sum_range]] at hprod
    refine ⟨hprod.summable, ?_⟩
    rw [hprod.tsum_eq, tsum_firstReturnProb_eq_nonnegReturnProb hρ, htsum_k, Nat.add_sub_cancel,
      mul_comm, ← pow_succ, Nat.sub_add_cancel hk]

private def strictAscentPrefSet (a : ℕ) : Set (Fin a → ℤ) :=
  {w | ∀ i : Fin a, (∑ j : Fin a, if j.1 < i.1 then w j else 0) < ∑ j : Fin a, w j}

private def nonposReturnPrefSet (r k : ℕ) : Set (Fin r → ℤ) :=
  {w | (∀ j ≤ r, (∑ i : Fin r, if i.1 < j then w i else 0) ≤ 0) ∧ (∑ i : Fin r, w i) = 0 ∧
    ((Finset.range (r + 1)).filter fun j ↦
      (∑ i : Fin r, if i.1 < j then w i else 0) = 0).card = k}

private def strictDescentEvent (c : ℕ) : Set (ℕ → ℤ) :=
  {w : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 c, canonicalWalkSum w j < 0}

private lemma measurableSet_strictDescentEvent (c : ℕ) :
    MeasurableSet (strictDescentEvent c) := by
  rw [show strictDescentEvent c = ⋂ j ∈ Finset.Icc 1 c, {w : ℕ → ℤ | canonicalWalkSum w j < 0} by
    ext w; simp [strictDescentEvent]]
  exact Finset.measurableSet_biInter _ fun j _ ↦
    measurableSet_lt (measurable_canonicalWalkSum j) measurable_const

private lemma strictAscentPrefSet_preimage (a : ℕ) :
    (fun (u : ℕ → ℤ) (i : Fin a) ↦ u i.1) ⁻¹' strictAscentPrefSet a =
      {u : ℕ → ℤ | ∀ i < a, canonicalWalkSum u i < canonicalWalkSum u a} := by
  ext u; simp only [Set.mem_preimage, strictAscentPrefSet, Set.mem_ofPred_eq]
  exact ⟨fun h i hi ↦ sum_fin_lt_eq u hi.le ▸ sum_fin_eq u a ▸ h ⟨i, hi⟩,
    fun h i ↦ (sum_fin_lt_eq u i.2.le).symm ▸ (sum_fin_eq u a).symm ▸ h i.1 i.2⟩

private lemma nonposReturnPrefSet_preimage (r k : ℕ) :
    (fun (u : ℕ → ℤ) (i : Fin r) ↦ u i.1) ⁻¹' nonposReturnPrefSet r k =
      {u : ℕ → ℤ | (∀ j ≤ r, canonicalWalkSum u j ≤ 0) ∧ canonicalWalkSum u r = 0 ∧
        ((Finset.range (r + 1)).filter fun j ↦ canonicalWalkSum u j = 0).card = k} := by
  ext u; simp only [Set.mem_preimage, nonposReturnPrefSet, Set.mem_ofPred_eq]
  have hfilt : ((Finset.range (r + 1)).filter fun j ↦
      (∑ i : Fin r, if i.1 < j then u i.1 else 0) = 0) =
      ((Finset.range (r + 1)).filter fun j ↦ canonicalWalkSum u j = 0) :=
    Finset.filter_congr fun j hj ↦ by
      rw [sum_fin_lt_eq u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hfilt]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun j hj ↦ sum_fin_lt_eq u hj ▸ h1 j hj, sum_fin_eq u r ▸ h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun j hj ↦ (sum_fin_lt_eq u hj).symm ▸ h1 j hj,
      (sum_fin_eq u r).symm ▸ h2, h3⟩⟩

private def revPrefixIdx (a i : ℕ) : ℕ := if i < a then a - 1 - i else i

private lemma revPrefixIdx_injective (a : ℕ) : Function.Injective (revPrefixIdx a) := by
  intro i j hij; dsimp [revPrefixIdx] at hij; split_ifs at hij <;> omega

private lemma canonicalWalkSum_revPrefixIdx (u : ℕ → ℤ) {a j : ℕ} (hja : j ≤ a) :
    canonicalWalkSum (fun i ↦ u (revPrefixIdx a i)) j =
      canonicalWalkSum u a - canonicalWalkSum u (a - j) := by
  rw [eq_sub_iff_add_eq', canonicalWalkSum, canonicalWalkSum, canonicalWalkSum]
  have hsplit : ∑ i ∈ Finset.range a, u i =
      (∑ i ∈ Finset.range (a - j), u i) + ∑ i ∈ Finset.range j, u ((a - j) + i) := by
    conv_lhs => rw [show a = (a - j) + j by omega, Finset.sum_range_add]
  rw [hsplit, add_left_cancel_iff, ← Finset.sum_range_reflect (fun i ↦ u ((a - j) + i)) j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i < j := Finset.mem_range.mp hi; dsimp [revPrefixIdx]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < a) h,
    show (a - j) + (j - 1 - i) = a - 1 - i by omega]

private lemma strictAscentPref_prob {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (a : ℕ) :
    let P := canonicalWalkMeasure hρ
    let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
    P.real ((fun u (i : Fin a) ↦ u i.1) ⁻¹' strictAscentPrefSet a) =
      strictSurvivalProb P X a := by
  dsimp only; let P := canonicalWalkMeasure hρ
  let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
  have hwalk (k u) : PaperLib.Probability.walkSum X k u = (canonicalWalkSum u k : ℝ) := by
    simp [PaperLib.Probability.walkSum, canonicalWalkSum, X]
  have heq_neg : {u : ℕ → ℤ | ∀ k ∈ Finset.Icc 1 a, PaperLib.Probability.walkSum X k u < 0} =
      (fun u i ↦ -u i) ⁻¹' {u : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 a, 0 < canonicalWalkSum u j} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hwalk, canonicalWalkSum_neg,
      Left.neg_pos_iff]; exact forall₂_congr fun j _ ↦ by norm_cast
  have heq_rev : {u : ℕ → ℤ | ∀ i < a, canonicalWalkSum u i < canonicalWalkSum u a} =
      (fun u i ↦ u (revPrefixIdx a i)) ⁻¹'
        {v : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 a, 0 < canonicalWalkSum v j} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_Icc]
    refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
    · rw [canonicalWalkSum_revPrefixIdx u hj.2, sub_pos]; exact h (a - j) (by omega)
    · have hpos := h (a - i) ⟨by omega, by omega⟩
      rwa [canonicalWalkSum_revPrefixIdx u (by omega), show a - (a - i) = i by omega, sub_pos]
        at hpos
  have hm_pos : MeasurableSet {v : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 a, 0 < canonicalWalkSum v j} := by
    rw [show {v : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 a, 0 < canonicalWalkSum v j} =
        ⋂ j ∈ Finset.Icc 1 a, {v : ℕ → ℤ | 0 < canonicalWalkSum v j} by ext v; simp]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt measurable_const (measurable_canonicalWalkSum j)
  rw [strictSurvivalProb_def, strictAscentPrefSet_preimage, heq_neg,
    canonicalWalkMeasure_preimage_neg hρ hm_pos, heq_rev, Measure.real_def, Measure.real_def,
    ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _) hm_pos,
    show P.map (fun u i ↦ u (revPrefixIdx a i)) = P from
      Measure.map_infinitePi_infinitePi_of_inj (revPrefixIdx_injective a)]

private lemma nonposReturnPref_prob {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (r k : ℕ) :
    (canonicalWalkMeasure hρ).real ((fun u (i : Fin r) ↦ u i.1) ⁻¹' nonposReturnPrefSet r k) =
      returnCountProb hρ r k := by
  rw [returnCountProb_eq_canonical hρ r k, nonposReturnPrefSet_preimage,
    show {u : ℕ → ℤ | (∀ j ≤ r, canonicalWalkSum u j ≤ 0) ∧ canonicalWalkSum u r = 0 ∧
        ((Finset.range (r + 1)).filter fun j ↦ canonicalWalkSum u j = 0).card = k} =
        (fun u i ↦ -u i) ⁻¹' (canonicalWalkSum ⁻¹' nonnegReturnCountSet r k) by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, nonnegReturnCountSet,
        canonicalWalkSum_neg, Left.nonneg_neg_iff, neg_eq_zero],
    canonicalWalkMeasure_preimage_neg hρ ((measurableSet_nonnegReturnCountSet r k).preimage
      (measurable_pi_iff.mpr measurable_canonicalWalkSum))]

private lemma strictDescentEvent_prob {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (c : ℕ) :
    let P := canonicalWalkMeasure hρ
    let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
    P.real (strictDescentEvent c) = strictSurvivalProb P X c := by
  dsimp only; rw [strictSurvivalProb_def, strictDescentEvent]
  congr 1; ext w; simp only [Set.mem_ofPred_eq, PaperLib.Probability.walkSum, canonicalWalkSum]
  exact forall₂_congr fun j _ ↦ by norm_cast

private def blockEvent (n k a r : ℕ) : Set (ℕ → ℤ) :=
  ((fun u (i : Fin a) ↦ u i.1) ⁻¹' strictAscentPrefSet a) ∩
    ((fun u (i : Fin r) ↦ u (a + i.1)) ⁻¹' nonposReturnPrefSet r k) ∩
    ((fun u i ↦ u (a + r + i)) ⁻¹' strictDescentEvent (n - (a + r)))

private lemma measurableSet_blockEvent (n k a r : ℕ) : MeasurableSet (blockEvent n k a r) :=
  ((MeasurableSet.of_discrete.preimage (measurable_prefix a)).inter
    (MeasurableSet.of_discrete.preimage
      (measurable_pi_iff.mpr fun i : Fin r ↦ measurable_pi_apply (a + i.1)))).inter
    ((measurableSet_strictDescentEvent _).preimage (measurable_shift (a + r)))

private lemma filter_argmax_eq_image (u : ℕ → ℤ) {n a r : ℕ} {M : ℤ} (har : a + r ≤ n)
    (ha0 : canonicalWalkSum u a = M) (h1 : ∀ i < a, canonicalWalkSum u i < M)
    (hdesc : ∀ i, a + r < i → i ≤ n → canonicalWalkSum u i < M) :
    ((Finset.range (n + 1)).filter fun i ↦ canonicalWalkSum u i = M) =
      ((Finset.range (r + 1)).filter fun j ↦
        canonicalWalkSum (fun t ↦ u (a + t)) j = 0).image (fun j ↦ a + j) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]; constructor
  · rintro ⟨hi_lt, hiM⟩
    have hai : a ≤ i := by by_contra hlt; push Not at hlt; exact ne_of_lt (h1 i hlt) hiM
    have hiar : i ≤ a + r := by
      by_contra hgt; push Not at hgt; exact ne_of_lt (hdesc i hgt (by omega)) hiM
    refine ⟨i - a, ⟨by omega, ?_⟩, by omega⟩
    rw [canonicalWalkSum_shift, ha0, show a + (i - a) = i by omega, hiM, sub_self]
  · rintro ⟨j, ⟨hj_lt, hj0⟩, rfl⟩
    refine ⟨by omega, ?_⟩; rw [canonicalWalkSum_shift, ha0, sub_eq_zero] at hj0; exact hj0

private lemma blockEvent_max_char {n k a r : ℕ} (har : a + r ≤ n) {u : ℕ → ℤ}
    (hu : u ∈ blockEvent n k a r) :
    let M := canonicalWalkSum u a
    walkMaxAt n (canonicalWalkSum u) = M ∧ (∀ i < a, canonicalWalkSum u i < M) ∧
      canonicalWalkSum u (a + r) = M ∧
      (∀ i, a + r < i → i ≤ n → canonicalWalkSum u i < M) ∧
      maxMultiplicityAt n (canonicalWalkSum u) = k := by
  rcases hu with ⟨⟨h1, h2⟩, h3⟩; rw [strictAscentPrefSet_preimage] at h1
  change (fun i ↦ u (a + i)) ∈ (fun (w : ℕ → ℤ) (i : Fin r) ↦ w i.1) ⁻¹'
    nonposReturnPrefSet r k at h2
  rw [nonposReturnPrefSet_preimage] at h2; rcases h2 with ⟨hv_le, hv_r, hv_card⟩
  rw [Set.mem_preimage, strictDescentEvent] at h3; let M := canonicalWalkSum u a
  have h_ab : canonicalWalkSum u (a + r) = M := by
    have h := canonicalWalkSum_shift u a r; linarith [h, hv_r]
  have h_desc : ∀ i, a + r < i → i ≤ n → canonicalWalkSum u i < M := fun i hi1 hi2 ↦ by
    have h := h3 (i - (a + r)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [canonicalWalkSum_shift, show a + r + (i - (a + r)) = i by omega, h_ab] at h; linarith
  have hle_M : ∀ i ≤ n, canonicalWalkSum u i ≤ M := fun i hi ↦ by
    rcases lt_or_ge i a with hia | hai
    · exact (h1 i hia).le
    · rcases le_or_gt i (a + r) with hiar | hari
      · have h := hv_le (i - a) (by omega)
        rw [canonicalWalkSum_shift, show a + (i - a) = i by omega] at h; linarith
      · exact (h_desc i hari hi).le
  have hmax_eq : walkMaxAt n (canonicalWalkSum u) = M := by
    rw [walkMaxAt_def]; exact le_antisymm
      (Finset.sup'_le _ _ fun i hi ↦ hle_M i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.le_sup' (canonicalWalkSum u) (Finset.mem_range.mpr (by omega)))
  refine ⟨hmax_eq, h1, h_ab, h_desc, ?_⟩
  rw [maxMultiplicityAt_def, hmax_eq, filter_argmax_eq_image u har rfl h1 h_desc,
    Finset.card_image_of_injective _ (add_right_injective a), hv_card]

private lemma maxMultiplicityAt_eq_biUnion (n k : ℕ) :
    let idx : Finset (ℕ × ℕ) :=
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ n
    {u : ℕ → ℤ | maxMultiplicityAt n (canonicalWalkSum u) = k} =
      ⋃ p ∈ idx, blockEvent n k p.1 p.2 := by
  intro idx; ext u
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, idx, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range]
  constructor
  · intro hmult
    let M := walkMaxAt n (canonicalWalkSum u)
    let S := (Finset.range (n + 1)).filter fun j ↦ canonicalWalkSum u j = M
    have hS : S.Nonempty := Finset.card_pos.mp (by
      have := maxMultiplicityAt_pos n (canonicalWalkSum u); rwa [maxMultiplicityAt_def] at this)
    let a := S.min' hS; let b := S.max' hS; let r := b - a
    have ha_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem.1)
    have hb_le : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_mem.1)
    have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hS)
    have hle_M : ∀ i ≤ n, canonicalWalkSum u i ≤ M := fun i hi ↦ by
      rw [show M = walkMaxAt n (canonicalWalkSum u) from rfl, walkMaxAt_def]
      exact Finset.le_sup' (canonicalWalkSum u) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have h1 : ∀ i < a, canonicalWalkSum u i < M := fun i hi ↦ lt_of_le_of_ne (hle_M i (by omega))
      fun hz ↦ by have := Finset.min'_le S i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hz⟩); omega
    have hdesc : ∀ i, a + r < i → i ≤ n → canonicalWalkSum u i < M := fun i hi1 hi2 ↦
      lt_of_le_of_ne (hle_M i hi2) fun hz ↦ by have := Finset.le_max' S i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hz⟩); omega
    refine ⟨(a, r), ⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [strictAscentPrefSet_preimage]; exact fun i hi ↦ ha_mem.2.symm ▸ h1 i hi
    · change (fun i ↦ u (a + i)) ∈ (fun (w : ℕ → ℤ) (i : Fin r) ↦ w i.1) ⁻¹'
        nonposReturnPrefSet r k
      rw [nonposReturnPrefSet_preimage]; refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
      · rw [canonicalWalkSum_shift, ha_mem.2]; exact sub_nonpos.mpr (hle_M (a + j) (by omega))
      · rw [canonicalWalkSum_shift, ha_mem.2, show a + r = b by omega, hb_mem.2, sub_self]
      · have hfilt := filter_argmax_eq_image u (by omega : a + r ≤ n) ha_mem.2 h1 hdesc
        rw [maxMultiplicityAt_def] at hmult; dsimp only [M] at hfilt
        rwa [hfilt, Finset.card_image_of_injective _ (add_right_injective a)] at hmult
    · rw [Set.mem_preimage, strictDescentEvent]; intro j hj; rw [Finset.mem_Icc] at hj
      have hlt := hdesc (b + j) (by omega) (by omega)
      rw [canonicalWalkSum_shift, show a + r = b by omega, hb_mem.2]; linarith
  · rintro ⟨⟨a, r⟩, ⟨_, har⟩, hu⟩; exact (blockEvent_max_char har hu).2.2.2.2

private lemma blockEvent_pairwiseDisjoint (n k : ℕ) :
    let idx : Finset (ℕ × ℕ) :=
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ n
    Set.PairwiseDisjoint (idx : Set (ℕ × ℕ)) fun p ↦ blockEvent n k p.1 p.2 := by
  intro idx p₁ hp₁ p₂ hp₂ hne
  rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
  rw [Function.onFun, Set.disjoint_left]; intro u hu₁ hu₂
  obtain ⟨hmax₁, hlt₁, hab₁, hdesc₁, _⟩ := blockEvent_max_char hp₁.2 hu₁
  obtain ⟨hmax₂, hlt₂, hab₂, hdesc₂, _⟩ := blockEvent_max_char hp₂.2 hu₂
  have hM : canonicalWalkSum u p₁.1 = canonicalWalkSum u p₂.1 := hmax₁.symm.trans hmax₂
  have ha_eq : p₁.1 = p₂.1 := by
    rcases lt_trichotomy p₁.1 p₂.1 with h | h | h
    · exact absurd (hlt₂ p₁.1 h) (hM ▸ lt_irrefl _)
    · exact h
    · exact absurd (hlt₁ p₂.1 h) (hM ▸ lt_irrefl _)
  have hb_eq : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by
    rcases lt_trichotomy (p₁.1 + p₁.2) (p₂.1 + p₂.2) with h | h | h
    · have := hdesc₁ _ h hp₂.2; linarith
    · exact h
    · have := hdesc₂ _ h hp₁.2; linarith
  exact hne (Prod.ext ha_eq (by omega))

private noncomputable def doubleStrictSurvival {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) : ℝ :=
  let P := canonicalWalkMeasure hρ
  let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
  ∑ a ∈ Finset.range (m + 1), strictSurvivalProb P X a * strictSurvivalProb P X (m - a)

private lemma measurableSet_maxMultiplicityAt (n k : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | maxMultiplicityAt n ω = k} := by
  let supFin : (Fin (n + 1) → ℤ) → ℤ :=
    fun w ↦ (Finset.univ : Finset (Fin (n + 1))).sup' ⟨0, Finset.mem_univ _⟩ w
  have hsup (ω : ℕ → ℤ) : walkMaxAt n ω = supFin (fun i : Fin (n + 1) ↦ ω i.1) := by
    rw [walkMaxAt_def]; exact le_antisymm
      (Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' (fun j : Fin (n + 1) ↦ ω j.1)
        (Finset.mem_univ (⟨i, Finset.mem_range.mp hi⟩ : Fin (n + 1))))
      (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' ω (Finset.mem_range.mpr i.2))
  rw [show {ω : ℕ → ℤ | maxMultiplicityAt n ω = k} =
      (fun (ω : ℕ → ℤ) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹'
        {w | (Finset.univ.filter fun i : Fin (n + 1) ↦ w i = supFin w).card = k} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, maxMultiplicityAt_def, hsup ω,
      card_filter_range_eq_univ]]
  exact MeasurableSet.of_discrete.preimage (measurable_prefix (n + 1))

private lemma prob_maxMultiplicityAt_eq_sum {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    (walkLaw hρ).real {ω : ℕ → ℤ | maxMultiplicityAt n ω = k} =
      ∑ r ∈ Finset.range (n + 1), returnCountProb hρ r k * doubleStrictSurvival hρ (n - r) := by
  let P := canonicalWalkMeasure hρ; let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
  rw [walkLaw_real_eq_canonical hρ (measurableSet_maxMultiplicityAt n k)]
  change P.real {u : ℕ → ℤ | maxMultiplicityAt n (canonicalWalkSum u) = k} = _
  rw [maxMultiplicityAt_eq_biUnion n k, measureReal_biUnion_finset
    (blockEvent_pairwiseDisjoint n k) fun p _ ↦ measurableSet_blockEvent n k p.1 p.2]
  have hterm (p : ℕ × ℕ) : P.real (blockEvent n k p.1 p.2) =
      strictSurvivalProb P X p.1 * returnCountProb hρ p.2 k *
        strictSurvivalProb P X (n - (p.1 + p.2)) := by
    dsimp [blockEvent]
    rw [canonicalWalkMeasure_three_block_split hρ p.1 p.2 (strictAscentPrefSet p.1)
      (nonposReturnPrefSet p.2 k) (measurableSet_strictDescentEvent _),
      strictAscentPref_prob hρ p.1, nonposReturnPref_prob hρ p.2 k,
      strictDescentEvent_prob hρ (n - (p.1 + p.2))]
  simp_rw [hterm]; rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); dsimp [doubleStrictSurvival]
  rw [Finset.mul_sum, ← Finset.sum_filter,
    show (Finset.range (n + 1)).filter (fun a ↦ a + r ≤ n) = Finset.range (n - r + 1) by
      ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [show n - (a + r) = n - r - a by omega]; ring

private lemma sum_survivalProbStep_mul_doubleStrictSurvival {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1),
      survivalProbStep hρ r 0 * doubleStrictSurvival hρ (n - r)) = 1 := by
  have hpart : (Set.univ : Set (ℕ → ℤ)) =
      ⋃ k ∈ Finset.Icc 1 (n + 1), {ω : ℕ → ℤ | maxMultiplicityAt n ω = k} := by
    ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, true_iff]
    exact ⟨maxMultiplicityAt n ω, ⟨maxMultiplicityAt_pos n ω, maxMultiplicityAt_le n ω⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (n + 1) : Set ℕ)
      (fun k ↦ {ω : ℕ → ℤ | maxMultiplicityAt n ω = k}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum_one : (∑ k ∈ Finset.Icc 1 (n + 1), ∑ r ∈ Finset.range (n + 1),
      returnCountProb hρ r k * doubleStrictSurvival hρ (n - r)) = 1 := by
    simp_rw [← prob_maxMultiplicityAt_eq_sum hρ n]
    rw [← measureReal_biUnion_finset hdisj fun k _ ↦ measurableSet_maxMultiplicityAt n k,
      ← hpart, probReal_univ]
  rw [Finset.sum_comm] at hsum_one; simp_rw [← Finset.sum_mul] at hsum_one
  rwa [Finset.sum_congr rfl fun r hr ↦ by
    rw [sum_returnCountProb_eq_survivalProbStep hρ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]]
    at hsum_one

private lemma doubleStrictSurvival_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) :
    doubleStrictSurvival hρ m = 1 - ∑ j ∈ Finset.Icc 1 m, firstReturnProb hρ j := by
  let u : ℕ → ℝ := fun t ↦ 1 - ∑ j ∈ Finset.Icc 1 t, firstReturnProb hρ j
  have hu_sum : ∀ n : ℕ,
      (∑ r ∈ Finset.range (n + 1), survivalProbStep hρ r 0 * u (n - r)) = 1 := by
    intro n; induction n with
    | zero => simp [u, survivalProbStep_zero]
    | succ n ih =>
      have hterm : ∀ r ∈ Finset.range (n + 1), survivalProbStep hρ r 0 * u (n + 1 - r) =
          survivalProbStep hρ r 0 * u (n - r) -
            survivalProbStep hρ r 0 * firstReturnProb hρ (n + 1 - r) := fun r hr ↦ by
        have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); dsimp [u]
        rw [show n + 1 - r = (n - r) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]; ring
      have hrefl : (∑ r ∈ Finset.range (n + 1),
          survivalProbStep hρ r 0 * firstReturnProb hρ (n + 1 - r)) =
          survivalProbStep hρ (n + 1) 0 := by
        rw [← Finset.sum_range_reflect _ (n + 1)]
        have hstep : (∑ r ∈ Finset.range (n + 1), survivalProbStep hρ (n + 1 - 1 - r) 0 *
            firstReturnProb hρ (n + 1 - (n + 1 - 1 - r))) = ∑ m ∈ Finset.Icc 1 (n + 1),
              firstReturnProb hρ m * survivalProbStep hρ (n + 1 - m) 0 := by
          rw [sum_Icc_one_eq_sum_range]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_lt := Finset.mem_range.mp hr
          rw [show n + 1 - 1 - r = n - r by omega, show n + 1 - (n - r) = r + 1 by omega,
            show n + 1 - (r + 1) = n - r by omega, mul_comm]
        have hdec := survivalProbStep_zero_decomp hρ (n + 1)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), zero_add] at hdec
        rw [hstep, ← hdec]
      rw [Finset.sum_range_succ, Nat.sub_self, show u 0 = 1 by simp [u], mul_one,
        Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ih, hrefl]; ring
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have heq := (sum_survivalProbStep_mul_doubleStrictSurvival hρ m).trans (hu_sum m).symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.sub_zero, Finset.sum_congr rfl
      fun r hr ↦ by rw [ih (m - (r + 1)) (by have := Finset.mem_range.mp hr; omega)],
      add_left_cancel_iff, survivalProbStep_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      one_mul, one_mul] at heq
    exact heq

private lemma doubleStrictSurvival_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) : 0 ≤ doubleStrictSurvival hρ m :=
  Finset.sum_nonneg fun a _ ↦
    mul_nonneg (strictSurvivalProb_nonneg _ _ a) (strictSurvivalProb_nonneg _ _ (m - a))

private lemma doubleStrictSurvival_le_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) : doubleStrictSurvival hρ m ≤ 1 := by
  rw [doubleStrictSurvival_eq hρ m]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc 1 m) ↦ firstReturnProb_nonneg hρ j]

private lemma tendsto_doubleStrictSurvival {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Tendsto (doubleStrictSurvival hρ) atTop (nhds (1 - nonnegReturnProb hρ)) := by
  have hsum_succ : Summable (fun j : ℕ ↦ firstReturnProb hρ (j + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_firstReturnProb hρ)
  have htsum_succ : (∑' j : ℕ, firstReturnProb hρ (j + 1)) = nonnegReturnProb hρ := by
    have h := tsum_firstReturnProb_eq_nonnegReturnProb hρ
    rwa [(summable_firstReturnProb hρ).tsum_eq_zero_add, firstReturnProb_zero, zero_add] at h
  rw [show doubleStrictSurvival hρ = fun m ↦ 1 - ∑ j ∈ Finset.range m, firstReturnProb hρ (j + 1)
    from funext fun m ↦ by rw [doubleStrictSurvival_eq hρ m, sum_Icc_one_eq_sum_range]]
  exact tendsto_const_nhds.sub (htsum_succ ▸ hsum_succ.hasSum.tendsto_sum_nat)

/-- Asymptotic shifted geometric distribution `ℙ(ν_n = k) → (1 - q) q^{k - 1}` for the running
maximum multiplicity. -/
theorem tendsto_maxMultiplicityAt {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (walkLaw hρ).real {ω : ℕ → ℤ | maxMultiplicityAt n ω = k})
      atTop (nhds (maxMultiplicityLaw (nonnegReturnProb hρ) k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp_rw [show ∀ n, {ω : ℕ → ℤ | maxMultiplicityAt n ω = 0} = ∅ from fun n ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := maxMultiplicityAt_pos n ω; omega, measureReal_empty, maxMultiplicityLaw_zero]
    exact tendsto_const_nhds
  · have hprob : (fun n : ℕ ↦ (walkLaw hρ).real {ω : ℕ → ℤ | maxMultiplicityAt n ω = k}) =
        fun n : ℕ ↦ ∑' r : ℕ, if r ≤ n then
          returnCountProb hρ r k * doubleStrictSurvival hρ (n - r) else 0 := by
      ext n; rw [prob_maxMultiplicityAt_eq_sum hρ n k, tsum_eq_sum (s := Finset.range (n + 1))]
      · exact Finset.sum_congr rfl fun r hr ↦ by rw [ite_eq_left_iff.mpr fun h ↦
          absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h]
      · intro r hr; rw [Finset.mem_range, not_lt] at hr
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rcases summable_returnCountProb_and_tsum hρ k hk with ⟨hsum_q, htsum_q⟩
    have hdom := tendsto_tsum_of_dominated_convergence
      (f := fun n r ↦ if r ≤ n then returnCountProb hρ r k *
        doubleStrictSurvival hρ (n - r) else 0)
      (g := fun r ↦ returnCountProb hρ r k * (1 - nonnegReturnProb hρ))
      (bound := fun r ↦ returnCountProb hρ r k) hsum_q
      (fun r ↦ (tendsto_const_nhds.mul ((tendsto_doubleStrictSurvival hρ).comp
        (tendsto_sub_atTop_nat r))).congr' (by
          filter_upwards [eventually_ge_atTop r] with n hnr
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hnr h).symm))
      (Filter.Eventually.of_forall fun n r ↦ by
        rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_of_nonneg (mul_nonneg (returnCountProb_nonneg hρ r k)
            (doubleStrictSurvival_nonneg hρ (n - r)))]
          exact mul_le_of_le_one_right (returnCountProb_nonneg hρ r k)
            (doubleStrictSurvival_le_one hρ (n - r))
        · rw [abs_zero]; exact returnCountProb_nonneg hρ r k)
    rw [← hprob] at hdom
    rwa [tsum_mul_right, htsum_q, mul_comm, show (1 - nonnegReturnProb hρ) *
        nonnegReturnProb hρ ^ (k - 1) = maxMultiplicityLaw (nonnegReturnProb hρ) k by
      rw [maxMultiplicityLaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hk)]]
      at hdom

end

end Papers.arxiv_2510_17329
