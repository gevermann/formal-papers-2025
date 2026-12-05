module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Vague Convergence of Intensity Measures and Poisson Point Process Limit (Theorem 2)

This module formalizes Section 5 and Theorem 2 (`\label{th1}`) of Davydov–Rotar
(`arXiv:2503.02473`), proving that under $\mathbf{H_1}$ and $\mathbf{H_2}$ the empirical point
processes $\zeta_n = \sum_{j=1}^n \delta_{(j/n, X_{n,j})}$ converge in distribution in the vague
topology on $[0, 1] \times \mathbb{R}_+$ to a Poisson point process $\zeta$ with intensity
measure $\mu \times \gamma$.

## Main declarations

- `Papers.«arxiv-2503.02473».limitIntensityMeasure`: the product intensity measure
  $\mu \times \gamma$ on $[0, 1] \times \mathbb{R}_+$.
- `Papers.«arxiv-2503.02473».approxIntensityMeasure`: the approximating intensity measure
  $\tau_n = \sum_{j=1}^n \frac{c_{n,j}}{d_n} (\delta_{j/n} \times Q_{n,j})$ from Section 5.
- `Papers.«arxiv-2503.02473».tendsto_approxIntensityMeasure_of_conditionH1_conditionH2`: Lemma 6
  (`\label{L}`), establishing vague convergence $\tau_n \to \mu \times \gamma$.
- `Papers.«arxiv-2503.02473».poissonPointProcessLaw`,
  `Papers.«arxiv-2503.02473».isPoissonRandomMeasure_poissonPointProcessLaw`,
  `Papers.«arxiv-2503.02473».laplace_poissonPointProcessLaw`: law of the Poisson point process on
  `LocallyFiniteMeasure (I × RPlus)` and its Laplace functional formula.
- `Papers.«arxiv-2503.02473».tendsto_laplace_empiricalPointProcess`,
  `Papers.«arxiv-2503.02473».tendsto_empiricalPointProcess_of_conditionH1_conditionH2`: Laplace
  functional convergence and Theorem 2 (`\label{th1}`).

## Source correspondence

- `main.tex`:
  - Section 2, Theorem 2 (`\label{th1}`, lines 262–271):
    `tendsto_empiricalPointProcess_of_conditionH1_conditionH2`.
  - Section 5, equations `\eqref{5.2}` and line 528 (lines 503–529):
    `approxIntensityMeasure`, `integral_approxIntensityMeasure`,
    `integral_approxIntensityMeasure_eq_sum_integral`.
  - Section 5, Lemma 6 (`\label{L}`, lines 531–564):
    `tendsto_approxIntensityMeasure_of_conditionH1_conditionH2`.
  - Section 5, equations `\eqref{pr0}`–`\eqref{pr2}` (lines 567–613):
    `tendsto_laplace_empiricalPointProcess`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. Limit and approximating intensity measures on $[0, 1] \times \mathbb{R}_+$ -/

section IntensityMeasures

private lemma isLocallyFiniteMeasure_prod_rplus
    (μ : Measure I) [IsFiniteMeasure μ] (ν : Measure RPlus) [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ.prod ν) :=
  inferInstance

/-- Product intensity measure $\mu \times \gamma$ on $[0, 1] \times \mathbb{R}_+$ (`\label{th1}`).
-/
def limitIntensityMeasure (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus) :
    LocallyFiniteMeasure (I × RPlus) :=
  ⟨(μ : Measure I).prod (γ : Measure RPlus),
    isLocallyFiniteMeasure_prod_rplus (μ : Measure I) (γ : Measure RPlus)⟩

@[simp, grind =]
theorem coe_limitIntensityMeasure (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus) :
    ((limitIntensityMeasure μ γ : LocallyFiniteMeasure (I × RPlus)) : Measure (I × RPlus)) =
      (μ : Measure I).prod (γ : Measure RPlus) :=
  LocallyFiniteMeasure.toMeasure_mk _ _

instance instSigmaFinite_limitIntensityMeasure (μ : ProbabilityMeasure I)
    (γ : LocallyFiniteMeasure RPlus) :
    SigmaFinite (limitIntensityMeasure μ γ : Measure (I × RPlus)) := by
  rw [coe_limitIntensityMeasure]
  infer_instance

private def approxIntensityTerm (c : (n : ℕ) → Fin n → ℝ)
    (P : (n : ℕ) → Fin n → Measure RPlus) [∀ n j, IsLocallyFiniteMeasure (P n j)]
    (n : ℕ) (j : Fin n) : LocallyFiniteMeasure (I × RPlus) :=
  Real.toNNReal (c n j / rowSum c n) •
    ⟨(Measure.dirac (gridPoint n j)).prod
      (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
        Measure RPlus),
      isLocallyFiniteMeasure_prod_rplus _ _⟩

private lemma toMeasure_approxIntensityTerm (c : (n : ℕ) → Fin n → ℝ)
    (P : (n : ℕ) → Fin n → Measure RPlus) [∀ n j, IsLocallyFiniteMeasure (P n j)]
    (n : ℕ) (j : Fin n) :
    (approxIntensityTerm c P n j : Measure (I × RPlus)) =
      Real.toNNReal (c n j / rowSum c n) •
        ((Measure.dirac (gridPoint n j)).prod
          (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
            Measure RPlus)) :=
  rfl

/-- Approximating intensity measure
$\tau_n = \sum_{j=1}^n \frac{c_{n,j}}{d_n} (\delta_{j/n} \times Q_{n,j})$ from Section 5
(`main.tex:528`), defaulting to `0` for `n = 0`. -/
def approxIntensityMeasure (c : (n : ℕ) → Fin n → ℝ) (_hc : ∀ n j, 0 < c n j)
    (P : (n : ℕ) → Fin n → Measure RPlus) [∀ n j, IsLocallyFiniteMeasure (P n j)]
    (n : ℕ) : LocallyFiniteMeasure (I × RPlus) :=
  if _ : 0 < n then ∑ j : Fin n, approxIntensityTerm c P n j else 0

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hrest : Integrable f (∑ i ∈ s', μ i) :=
      integrable_finsetSum_measure.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s')) hrest,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integration against `approxIntensityMeasure` expressed in terms of the scaled measures
$Q_{n,j} = (d_n / c_{n,j}) \mathcal{P}_{n,j}$ (`\eqref{l1}`). -/
theorem integral_approxIntensityMeasure {c : (n : ℕ) → Fin n → ℝ} (hc : ∀ n j, 0 < c n j)
    (P : (n : ℕ) → Fin n → Measure RPlus) [∀ n j, IsLocallyFiniteMeasure (P n j)]
    {n : ℕ} (hn : 0 < n) (h : C_c(I × RPlus, ℝ)) :
    ∫ p, h p ∂(approxIntensityMeasure c hc P n : Measure (I × RPlus)) =
      ∑ j : Fin n, (c n j / rowSum c n) *
        ∫ x, h (gridPoint n j, x) ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j)
          ⟨P n j, inferInstance⟩ : Measure RPlus) := by
  simp only [approxIntensityMeasure, hn, ↓reduceDIte, LocallyFiniteMeasure.toMeasure_sum]
  have hint_j (j : Fin n) : Integrable h (approxIntensityTerm c P n j : Measure (I × RPlus)) :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  rw [integral_finset_sum_measure Finset.univ _ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toMeasure_approxIntensityTerm, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg (hc n j).le (rowSum_pos hc hn).le)]
  congr 1
  have : IsLocallyFiniteMeasure ((Measure.dirac (gridPoint n j)).prod
      (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
        Measure RPlus)) := isLocallyFiniteMeasure_prod_rplus _ _
  have hint_prod : Integrable h ((Measure.dirac (gridPoint n j)).prod
      (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
        Measure RPlus)) :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  rw [integral_prod _ hint_prod, integral_dirac]

/-- Integration against `approxIntensityMeasure` reduces to the sum of integrals against
$\mathcal{P}_{n,j}$ (`\eqref{5.2}`, `main.tex:524`). -/
theorem integral_approxIntensityMeasure_eq_sum_integral {c : (n : ℕ) → Fin n → ℝ}
    (hc : ∀ n j, 0 < c n j) (P : (n : ℕ) → Fin n → Measure RPlus)
    [∀ n j, IsLocallyFiniteMeasure (P n j)] {n : ℕ} (hn : 0 < n) (h : C_c(I × RPlus, ℝ)) :
    ∫ p, h p ∂(approxIntensityMeasure c hc P n : Measure (I × RPlus)) =
      ∑ j : Fin n, ∫ x, h (gridPoint n j, x) ∂(P n j) := by
  rw [integral_approxIntensityMeasure hc P hn h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hscaled : (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
      Measure RPlus) = Real.toNNReal (rowSum c n / c n j) • P n j := rfl
  rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg (rowSum_pos hc hn).le (hc n j).le), ← mul_assoc]
  have hc_ne : c n j ≠ 0 := (hc n j).ne'
  have hd_ne : rowSum c n ≠ 0 := (rowSum_pos hc hn).ne'
  field_simp [hc_ne, hd_ne]

end IntensityMeasures

/-! ### 2. Section 5 Lemma 6: Vague convergence of $\tau_n$ to $\mu \times \gamma$ -/

section Lemma1

private lemma exists_pos_bound_compactlySupported {X : Type*} [TopologicalSpace X]
    (h : C_c(X, ℝ)) : ∃ B : ℝ, 0 < B ∧ ∀ x : X, |h x| ≤ B := by
  obtain ⟨M, hM⟩ := h.hasCompactSupport.exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport h
  · simpa using (hM x hx).trans (le_max_left M 1)
  · have hz : h x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hz, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

private def compactlySupportedSlice (h : C_c(I × RPlus, ℝ)) (t : I) (B : ℝ) :
    C_c(RPlus, ℝ) where
  toFun x := B⁻¹ * h (t, x)
  continuous_toFun :=
    continuous_const.mul (h.continuous.comp (continuous_const.prodMk continuous_id))
  hasCompactSupport' := by
    obtain ⟨a, ha, hsub⟩ :=
      RPlus.exists_pos_subset_univ_prod_tailSet_of_isCompact h.hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (RPlus.isCompact_tailSet ha)
      fun x hx ↦ ?_
    by_contra hnot
    have hnot' : (t, x) ∉ univ ×ˢ RPlus.tailSet a ha := fun hm ↦ hnot hm.2
    have hzero : h (t, x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot' (hsub hm)
    simp [hzero] at hx

private lemma tsupport_compactlySupportedSlice_subset (h : C_c(I × RPlus, ℝ)) {a : ℝ}
    (ha : 0 < a) (hsub : tsupport h ⊆ univ ×ˢ RPlus.tailSet a ha) (t : I) (B : ℝ) :
    tsupport (compactlySupportedSlice h t B) ⊆ RPlus.tailSet a ha := by
  refine (RPlus.isClosed_tailSet ha).closure_subset_iff.mpr fun x hx ↦ ?_
  by_contra hnot
  have hnot' : (t, x) ∉ univ ×ˢ RPlus.tailSet a ha := fun hm ↦ hnot hm.2
  have hzero : h (t, x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot' (hsub hm)
  simp [compactlySupportedSlice, hzero] at hx

private lemma norm_compactlySupportedSlice_le_one (h : C_c(I × RPlus, ℝ)) (t : I) {B : ℝ}
    (hB_pos : 0 < B) (hB : ∀ p, |h p| ≤ B) (x : RPlus) :
    |compactlySupportedSlice h t B x| ≤ 1 := by
  change |B⁻¹ * h (t, x)| ≤ 1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
  calc B⁻¹ * |h (t, x)|
      ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hB (t, x)) (inv_nonneg.mpr hB_pos.le)
    _ = 1 := inv_mul_cancel₀ hB_pos.ne'

private lemma bddAbove_uniformVagueError (c : (n : ℕ) → Fin n → ℝ)
    (P : (n : ℕ) → Fin n → Measure RPlus) [∀ n j, IsLocallyFiniteMeasure (P n j)]
    (γ : LocallyFiniteMeasure RPlus) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    BddAbove (Set.range fun f : C_c(RPlus, ℝ) ↦
      ⨆ (_ : tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1),
        ⨆ j : Fin n,
          |(rowSum c n / c n j) * ∫ x, f x ∂(P n j) - ∫ x, f x ∂(γ : Measure RPlus)|) := by
  let M : ℝ :=
    (∑ j : Fin n, |rowSum c n / c n j| * (P n j).real (RPlus.tailSet t ht)) +
      (γ : Measure RPlus).real (RPlus.tailSet t ht)
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M, ?_⟩
  rintro - ⟨f, rfl⟩
  dsimp only
  by_cases hf : tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1
  · have hcond_eq :
        (⨆ (_ : tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1),
          ⨆ j : Fin n,
            |(rowSum c n / c n j) * ∫ x, f x ∂(P n j) - ∫ x, f x ∂(γ : Measure RPlus)|) =
        ⨆ j : Fin n,
          |(rowSum c n / c n j) * ∫ x, f x ∂(P n j) - ∫ x, f x ∂(γ : Measure RPlus)| := by
      simp [hf]
    rw [hcond_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hM_nonneg]
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      refine ciSup_le fun j ↦ ?_
      have hdom (x : RPlus) : |f x| ≤ (RPlus.tailSet t ht).indicator (fun _ ↦ (1 : ℝ)) x := by
        by_cases hx : x ∈ RPlus.tailSet t ht
        · simp [hx, hf.2 x]
        · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf.1 hm)
          simp [hx, hz]
      have hintP : Integrable f (P n j) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hintγ : Integrable f (γ : Measure RPlus) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hindP : Integrable ((RPlus.tailSet t ht).indicator (fun _ ↦ (1 : ℝ))) (P n j) :=
        (integrable_indicator_iff (RPlus.measurableSet_tailSet ht)).mpr
          (integrableOn_const (hs := (RPlus.isCompact_tailSet ht).measure_lt_top.ne))
      have hindγ : Integrable ((RPlus.tailSet t ht).indicator (fun _ ↦ (1 : ℝ)))
          (γ : Measure RPlus) :=
        (integrable_indicator_iff (RPlus.measurableSet_tailSet ht)).mpr
          (integrableOn_const (hs := (RPlus.isCompact_tailSet ht).measure_lt_top.ne))
      have h1 : |∫ x, f x ∂(P n j)| ≤ (P n j).real (RPlus.tailSet t ht) := by
        calc |∫ x, f x ∂(P n j)|
            ≤ ∫ x, |f x| ∂(P n j) := abs_integral_le_integral_abs
          _ ≤ ∫ x, (RPlus.tailSet t ht).indicator (fun _ ↦ (1 : ℝ)) x ∂(P n j) :=
              integral_mono hintP.abs hindP hdom
          _ = (P n j).real (RPlus.tailSet t ht) := by
              rw [integral_indicator_const _ (RPlus.measurableSet_tailSet ht), smul_eq_mul,
                mul_one]
      have h2 :
          |∫ x, f x ∂(γ : Measure RPlus)| ≤ (γ : Measure RPlus).real (RPlus.tailSet t ht) := by
        calc |∫ x, f x ∂(γ : Measure RPlus)|
            ≤ ∫ x, |f x| ∂(γ : Measure RPlus) := abs_integral_le_integral_abs
          _ ≤ ∫ x, (RPlus.tailSet t ht).indicator (fun _ ↦ (1 : ℝ)) x ∂(γ : Measure RPlus) :=
              integral_mono hintγ.abs hindγ hdom
          _ = (γ : Measure RPlus).real (RPlus.tailSet t ht) := by
              rw [integral_indicator_const _ (RPlus.measurableSet_tailSet ht), smul_eq_mul,
                mul_one]
      have h3 : |(rowSum c n / c n j) * ∫ x, f x ∂(P n j) - ∫ x, f x ∂(γ : Measure RPlus)| ≤
          |rowSum c n / c n j| * (P n j).real (RPlus.tailSet t ht) +
            (γ : Measure RPlus).real (RPlus.tailSet t ht) := by
        calc |(rowSum c n / c n j) * ∫ x, f x ∂(P n j) - ∫ x, f x ∂(γ : Measure RPlus)|
            ≤ |(rowSum c n / c n j) * ∫ x, f x ∂(P n j)| + |∫ x, f x ∂(γ : Measure RPlus)| :=
              abs_sub _ _
          _ = |rowSum c n / c n j| * |∫ x, f x ∂(P n j)| + |∫ x, f x ∂(γ : Measure RPlus)| := by
              rw [abs_mul]
          _ ≤ |rowSum c n / c n j| * (P n j).real (RPlus.tailSet t ht) +
                (γ : Measure RPlus).real (RPlus.tailSet t ht) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
      have h4 : |rowSum c n / c n j| * (P n j).real (RPlus.tailSet t ht) ≤
          ∑ i : Fin n, |rowSum c n / c n i| * (P n i).real (RPlus.tailSet t ht) :=
        Finset.single_le_sum
          (f := fun i : Fin n ↦ |rowSum c n / c n i| * (P n i).real (RPlus.tailSet t ht))
          (fun i _ ↦ mul_nonneg (abs_nonneg _) measureReal_nonneg) (Finset.mem_univ j)
      exact h3.trans (add_le_add_left h4 _)
  · simp [hf, hM_nonneg]

private lemma abs_integral_sub_le_uniformVagueError {c : (n : ℕ) → Fin n → ℝ}
    (hc : ∀ n j, 0 < c n j) (P : (n : ℕ) → Fin n → Measure RPlus)
    [∀ n j, IsLocallyFiniteMeasure (P n j)] (γ : LocallyFiniteMeasure RPlus)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (j : Fin n)
    {g : C_c(RPlus, ℝ)} (hsupp : tsupport g ⊆ RPlus.tailSet t ht) (hnorm : ∀ x, |g x| ≤ 1) :
    |∫ x, g x ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
        Measure RPlus) - ∫ x, g x ∂(γ : Measure RPlus)| ≤
      uniformVagueError c P γ t ht n := by
  have hscaled : (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
      Measure RPlus) = Real.toNNReal (rowSum c n / c n j) • P n j := rfl
  rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg (rowSum_pos hc hn).le (hc n j).le)]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let fval : Fin n → ℝ := fun i ↦
    |(rowSum c n / c n i) * ∫ x, g x ∂(P n i) - ∫ x, g x ∂(γ : Measure RPlus)|
  have hinner : fval j ≤ ⨆ i : Fin n, fval i :=
    le_ciSup (Finite.bddAbove_range fval) j
  have hprop :
      (⨆ i : Fin n, fval i) ≤
      ⨆ (_ : tsupport g ⊆ RPlus.tailSet t ht ∧ ∀ x, |g x| ≤ 1), ⨆ i : Fin n, fval i := by
    have hcond : tsupport g ⊆ RPlus.tailSet t ht ∧ ∀ x, |g x| ≤ 1 := ⟨hsupp, hnorm⟩
    simp [hcond]
  exact (hinner.trans hprop).trans (le_ciSup (bddAbove_uniformVagueError c P γ t ht n) g)

private lemma integral_empiricalWeightMeasure_prod (c : (n : ℕ) → Fin n → ℝ)
    (hc : ∀ n j, 0 < c n j) (γ : LocallyFiniteMeasure RPlus) {n : ℕ} (hn : 0 < n)
    (h : C_c(I × RPlus, ℝ)) :
    ∫ p, h p ∂((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)) =
      ∑ j : Fin n, (c n j / rowSum c n) * ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus) := by
  have : IsLocallyFiniteMeasure
      ((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)) :=
    isLocallyFiniteMeasure_prod_rplus _ _
  have hint : Integrable h
      ((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)) :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  have hleft : Integrable (fun t ↦ ∫ x, h (t, x) ∂(γ : Measure RPlus))
      (∑ j : Fin n, ENNReal.ofReal (c n j / rowSum c n) • Measure.dirac (gridPoint n j)) := by
    have h1 := hint.integral_prod_left
    simpa [empiricalWeightMeasure, hn] using h1
  have hterm (j : Fin n) : Integrable (fun t ↦ ∫ x, h (t, x) ∂(γ : Measure RPlus))
      (ENNReal.ofReal (c n j / rowSum c n) • Measure.dirac (gridPoint n j)) := by
    have hle : ENNReal.ofReal (c n j / rowSum c n) • Measure.dirac (gridPoint n j) ≤
        ∑ i : Fin n, ENNReal.ofReal (c n i / rowSum c n) • Measure.dirac (gridPoint n i) :=
      Finset.single_le_sum
        (f := fun i : Fin n ↦ ENNReal.ofReal (c n i / rowSum c n) • Measure.dirac (gridPoint n i))
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)
    exact hleft.mono_measure hle
  rw [integral_prod _ hint]
  simp only [empiricalWeightMeasure, hn, ↓reduceDIte, ProbabilityMeasure.coe_mk]
  rw [integral_finset_sum_measure Finset.univ _ fun j _ ↦ hterm j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (hc n j).le (rowSum_pos hc hn).le)]

/-- **Lemma 6 (slice-vague form)**: under $\mathbf{H_1}$ and uniform vague convergence along every
fixed test function's horizontal slices $x \mapsto h(j/n, x)$, the approximating intensity measures
$\tau_n$ converge vaguely on $[0, 1] \times \mathbb{R}_+$ to $\mu \times \gamma$. -/
theorem tendsto_approxIntensityMeasure_of_sliceVague
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I}
    {P : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsLocallyFiniteMeasure (P n j)]
    {γ : LocallyFiniteMeasure RPlus}
    (hH1 : ConditionH1 c hc μ)
    (hslice : ∀ h : C_c(I × RPlus, ℝ),
      Tendsto (fun n ↦ ⨆ j : Fin n,
        |(rowSum c n / c n j) * ∫ x, h (gridPoint n j, x) ∂(P n j) -
          ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus)|) atTop (𝓝 0)) :
    Tendsto (approxIntensityMeasure c hc P) atTop (𝓝 (limitIntensityMeasure μ γ)) := by
  rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro h
  obtain ⟨a, ha, hsub⟩ :=
    RPlus.exists_pos_subset_univ_prod_tailSet_of_isCompact h.hasCompactSupport
  obtain ⟨B, hB_pos, hB_ge⟩ := exists_pos_bound_compactlySupported h
  -- Term 1 (`\eqref{l1}`): |∫ h dτ_n - ∫ h d(μ_n × γ)| → 0
  have hterm1 : Tendsto
      (fun n ↦ ∫ p, h p ∂(approxIntensityMeasure c hc P n : Measure (I × RPlus)) -
        ∫ p, h p ∂((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hslice h)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Real.norm_eq_abs, integral_approxIntensityMeasure hc P hn h,
      integral_empiricalWeightMeasure_prod c hc γ hn h, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin n, ((c n j / rowSum c n) *
            ∫ x, h (gridPoint n j, x) ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j)
              ⟨P n j, inferInstance⟩ : Measure RPlus) -
            (c n j / rowSum c n) * ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus))|
        ≤ ∑ j : Fin n, |(c n j / rowSum c n) *
            (∫ x, h (gridPoint n j, x) ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j)
              ⟨P n j, inferInstance⟩ : Measure RPlus) -
              ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun j _ ↦ by ring_nf
      _ ≤ ∑ j : Fin n, (c n j / rowSum c n) *
            (⨆ i : Fin n, |(rowSum c n / c n i) * ∫ x, h (gridPoint n i, x) ∂(P n i) -
              ∫ x, h (gridPoint n i, x) ∂(γ : Measure RPlus)|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_pos (div_pos (hc n j) (rowSum_pos hc hn))]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hc n j).le (rowSum_pos hc hn).le)
          have hscaled : (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
              Measure RPlus) = Real.toNNReal (rowSum c n / c n j) • P n j := rfl
          rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
            Real.coe_toNNReal _ (div_nonneg (rowSum_pos hc hn).le (hc n j).le)]
          exact le_ciSup (Finite.bddAbove_range fun i : Fin n ↦
            |(rowSum c n / c n i) * ∫ x, h (gridPoint n i, x) ∂(P n i) -
              ∫ x, h (gridPoint n i, x) ∂(γ : Measure RPlus)|) j
      _ = ⨆ i : Fin n, |(rowSum c n / c n i) * ∫ x, h (gridPoint n i, x) ∂(P n i) -
            ∫ x, h (gridPoint n i, x) ∂(γ : Measure RPlus)| := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
          change (rowSum c n / rowSum c n) * _ = _
          rw [div_self (rowSum_pos hc hn).ne', one_mul]
  -- Term 2 (`\eqref{l2}`): ∫ h d(μ_n × γ) → ∫ h d(μ × γ) by DCT
  have hterm2 : Tendsto
      (fun n ↦ ∫ p, h p ∂((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)))
      atTop (𝓝 (∫ p, h p ∂(limitIntensityMeasure μ γ : Measure (I × RPlus)))) := by
    have hint_n (n : ℕ) : Integrable h
        ((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)) := by
      have : IsLocallyFiniteMeasure
          ((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)) :=
        isLocallyFiniteMeasure_prod_rplus _ _
      exact h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
    have hint_lim : Integrable h ((μ : Measure I).prod (γ : Measure RPlus)) := by
      have : IsLocallyFiniteMeasure ((μ : Measure I).prod (γ : Measure RPlus)) :=
        isLocallyFiniteMeasure_prod_rplus _ _
      exact h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
    have hrewrite_n (n : ℕ) :
        ∫ p, h p ∂((empiricalWeightMeasure c hc n : Measure I).prod (γ : Measure RPlus)) =
          ∫ x, (∫ t, h (t, x) ∂(empiricalWeightMeasure c hc n : Measure I))
            ∂(γ : Measure RPlus) :=
      integral_prod_symm _ (hint_n n)
    have hrewrite_lim :
        ∫ p, h p ∂(limitIntensityMeasure μ γ : Measure (I × RPlus)) =
          ∫ x, (∫ t, h (t, x) ∂(μ : Measure I)) ∂(γ : Measure RPlus) := by
      rw [coe_limitIntensityMeasure]
      exact integral_prod_symm _ hint_lim
    simp_rw [hrewrite_n, hrewrite_lim]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (RPlus.tailSet a ha).indicator (fun _ ↦ B) x)
      (fun n ↦ (hint_n n).integral_prod_right.aestronglyMeasurable)
      ((integrable_indicator_iff (RPlus.measurableSet_tailSet ha)).mpr
        (integrableOn_const (hs := (RPlus.isCompact_tailSet ha).measure_lt_top.ne)
          (hC := eNorm_ne_top)))
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hx : x ∈ RPlus.tailSet a ha
      · simp only [hx, indicator_of_mem]
        calc |∫ t, h (t, x) ∂(empiricalWeightMeasure c hc n : Measure I)|
            ≤ ∫ t, |h (t, x)| ∂(empiricalWeightMeasure c hc n : Measure I) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : I, B ∂(empiricalWeightMeasure c hc n : Measure I) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun t ↦ hB_ge (t, x))
          _ = B := by simp
      · simp only [hx, not_false_eq_true, indicator_of_notMem]
        have hz (t : I) : h (t, x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub hm).2
        simp_rw [hz]
        simp
    · let hx_bcf : I →ᵇ ℝ :=
        { toFun := fun t ↦ h (t, x)
          continuous_toFun := h.continuous.comp (continuous_id.prodMk continuous_const)
          map_bounded' := ⟨2 * B, fun t₁ t₂ ↦ by
            calc dist (h (t₁, x)) (h (t₂, x))
                ≤ |h (t₁, x)| + |h (t₂, x)| := by
                  rw [Real.dist_eq]; exact abs_sub _ _
              _ ≤ B + B := add_le_add (hB_ge _) (hB_ge _)
              _ = 2 * B := by ring⟩ }
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hH1.2.2) hx_bcf
  have hsum := hterm1.add hterm2
  simp only [sub_add_cancel, zero_add] at hsum
  exact hsum

/-- **Lemma 6** (`\label{L}`, `main.tex:531-564`): under
$\mathbf{H_1}$ and $\mathbf{H_2}$, the approximating intensity measures
$\tau_n = \sum_{j=1}^n \frac{c_{n,j}}{d_n} (\delta_{j/n} \times Q_{n,j})$ converge vaguely on
$[0, 1] \times \mathbb{R}_+$ to $\mu \times \gamma$. -/
theorem tendsto_approxIntensityMeasure_of_conditionH1_conditionH2
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I}
    {P : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsLocallyFiniteMeasure (P n j)]
    {γ : LocallyFiniteMeasure RPlus}
    (hH1 : ConditionH1 c hc μ) (hH2 : ConditionH2 c P γ) :
    Tendsto (approxIntensityMeasure c hc P) atTop (𝓝 (limitIntensityMeasure μ γ)) := by
  refine tendsto_approxIntensityMeasure_of_sliceVague hH1 fun h ↦ ?_
  obtain ⟨a, ha, hsub⟩ :=
    RPlus.exists_pos_subset_univ_prod_tailSet_of_isCompact h.hasCompactSupport
  obtain ⟨B, hB_pos, hB_ge⟩ := exists_pos_bound_compactlySupported h
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_const_nhds (x := B)).mul (hH2.2.2.2 a ha))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  refine ciSup_le fun j ↦ ?_
  let gj : C_c(RPlus, ℝ) := compactlySupportedSlice h (gridPoint n j) B
  have hgj_eq (x : RPlus) : h (gridPoint n j, x) = B * gj x := by
    change h (gridPoint n j, x) = B * (B⁻¹ * h (gridPoint n j, x))
    rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
  have hdiff :
      (rowSum c n / c n j) * ∫ x, h (gridPoint n j, x) ∂(P n j) -
        ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus) =
      B * (∫ x, gj x ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
          Measure RPlus) - ∫ x, gj x ∂(γ : Measure RPlus)) := by
    have hscaled : (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨P n j, inferInstance⟩ :
        Measure RPlus) = Real.toNNReal (rowSum c n / c n j) • P n j := rfl
    rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (div_nonneg (rowSum_pos hc hn).le (hc n j).le)]
    simp_rw [hgj_eq, integral_const_mul]
    ring
  rw [hdiff, abs_mul, abs_of_pos hB_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_sub_le_uniformVagueError hc P γ ha hn j
      (tsupport_compactlySupportedSlice_subset h ha hsub (gridPoint n j) B)
      (norm_compactlySupportedSlice_le_one h (gridPoint n j) hB_pos hB_ge))
    hB_pos.le

end Lemma1

/-! ### 3. Poisson point process law on `LocallyFiniteMeasure ([0, 1] × ℝ₊)` -/

section PoissonLaw

/-- Measurable retraction from `Measure X` to `LocallyFiniteMeasure X`, sending non-locally-finite
measures to `0`. -/
def toLocallyFiniteMeasureMeasurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ξ : Measure X) : LocallyFiniteMeasure X := by
  classical
  exact if h : IsLocallyFiniteMeasure ξ then (⟨ξ, h⟩ : LocallyFiniteMeasure X) else 0

/-- Coercion of `toLocallyFiniteMeasureMeasurable ξ` back to `Measure X` when `ξ` is locally
finite. -/
theorem toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ξ : Measure X} (hξ : IsLocallyFiniteMeasure ξ) :
    (toLocallyFiniteMeasureMeasurable ξ : Measure X) = ξ := by
  simp [toLocallyFiniteMeasureMeasurable, hξ]
  rfl

private lemma toMeasure_toLocallyFiniteMeasureMeasurable_of_not_isLocallyFinite
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ξ : Measure X} (hξ : ¬ IsLocallyFiniteMeasure ξ) :
    (toLocallyFiniteMeasureMeasurable ξ : Measure X) = 0 := by
  simp [toLocallyFiniteMeasureMeasurable, hξ]

@[fun_prop]
theorem measurable_toLocallyFiniteMeasureMeasurable :
    Measurable (toLocallyFiniteMeasureMeasurable (X := I × RPlus)) := by
  classical
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  let K := CompactExhaustion.choice (I × RPlus)
  have hset :
      { ξ : Measure (I × RPlus) | IsLocallyFiniteMeasure ξ } =
        ⋂ m : ℕ, { ξ : Measure (I × RPlus) | ξ (K m) < ∞ } := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iInter]
    exact K.isLocallyFiniteMeasure_iff ξ
  have hmeas_set : MeasurableSet { ξ : Measure (I × RPlus) | IsLocallyFiniteMeasure ξ } := by
    rw [hset]
    refine MeasurableSet.iInter fun m ↦ ?_
    exact measurableSet_lt (Measure.measurable_coe (K.isCompact m).measurableSet) measurable_const
  have hfun : (fun ξ : Measure (I × RPlus) ↦
      (toLocallyFiniteMeasureMeasurable ξ : Measure (I × RPlus))) =
      fun ξ ↦ if IsLocallyFiniteMeasure ξ then ξ else 0 := by
    ext ξ
    by_cases hξ : IsLocallyFiniteMeasure ξ
    · simp only [hξ, ↓reduceIte, toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite hξ]
    · simp only [hξ, ↓reduceIte,
        toMeasure_toLocallyFiniteMeasureMeasurable_of_not_isLocallyFinite hξ]
  rw [hfun]
  exact measurable_id.ite hmeas_set measurable_const

/-- Law on `LocallyFiniteMeasure ([0, 1] × ℝ₊)` of the Poisson point process $\zeta$ with
intensity measure $\mu \times \gamma$ (`\label{th1}`). -/
def poissonPointProcessLaw (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus) :
    ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus)) :=
  ProbabilityMeasure.map
    ⟨(limitIntensityMeasure μ γ : Measure (I × RPlus)).poissonLaw, inferInstance⟩
    toLocallyFiniteMeasureMeasurable

/-- Underlying measure of `poissonPointProcessLaw μ γ` as the pushforward of `poissonLaw`. -/
theorem toMeasure_poissonPointProcessLaw (μ : ProbabilityMeasure I)
    (γ : LocallyFiniteMeasure RPlus) :
    (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))) =
      (limitIntensityMeasure μ γ : Measure (I × RPlus)).poissonLaw.map
        toLocallyFiniteMeasureMeasurable :=
  ProbabilityMeasure.toMeasure_map
    ⟨(limitIntensityMeasure μ γ : Measure (I × RPlus)).poissonLaw, inferInstance⟩

/-- Under `poissonPointProcessLaw μ γ`, the canonical inclusion `LocallyFiniteMeasure.toMeasure`
is a Poisson random measure with intensity `limitIntensityMeasure μ γ`. -/
theorem isPoissonRandomMeasure_poissonPointProcessLaw (μ : ProbabilityMeasure I)
    (γ : LocallyFiniteMeasure RPlus) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus)))
      LocallyFiniteMeasure.toMeasure
      (limitIntensityMeasure μ γ : Measure (I × RPlus)) := by
  let Λ : Measure (I × RPlus) := (limitIntensityMeasure μ γ : Measure (I × RPlus))
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hae : ∀ᵐ ξ ∂Λ.poissonLaw, IsLocallyFiniteMeasure ξ :=
    hprm.ae_isLocallyFiniteMeasure
  have hae_eq : (LocallyFiniteMeasure.toMeasure ∘
      toLocallyFiniteMeasureMeasurable (X := I × RPlus)) =ᵐ[Λ.poissonLaw] id := by
    filter_upwards [hae] with ξ hξ
    exact toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite hξ
  have hident : IdentDistrib id LocallyFiniteMeasure.toMeasure Λ.poissonLaw
      (Λ.poissonLaw.map toLocallyFiniteMeasureMeasurable) :=
    { aemeasurable_fst := aemeasurable_id
      aemeasurable_snd := LocallyFiniteMeasure.measurable_toMeasure.aemeasurable
      map_eq := by
        rw [Measure.map_id,
          Measure.map_map LocallyFiniteMeasure.measurable_toMeasure
            measurable_toLocallyFiniteMeasureMeasurable,
          Measure.map_congr hae_eq, Measure.map_id] }
  exact hprm.of_identDistrib LocallyFiniteMeasure.measurable_toMeasure hident

/-- Laplace functional formula (`\eqref{5.3}`, `main.tex:511`) for `poissonPointProcessLaw μ γ`
against nonnegative compactly supported continuous test functions `f : C_c(I × RPlus, ℝ)`. -/
theorem laplace_poissonPointProcessLaw (μ : ProbabilityMeasure I)
    (γ : LocallyFiniteMeasure RPlus) (f : C_c(I × RPlus, ℝ)) (hf : ∀ p, 0 ≤ f p) :
    ∫ η, Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus)))
      ∂(poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))) =
      Real.exp (- ∫ p, (1 - Real.exp (- f p))
        ∂(limitIntensityMeasure μ γ : Measure (I × RPlus))) := by
  let Λ : Measure (I × RPlus) := (limitIntensityMeasure μ γ : Measure (I × RPlus))
  let fpos : I × RPlus → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f p)
  have hfpos : Measurable fpos := ENNReal.measurable_ofReal.comp f.continuous.measurable
  have hlap := Measure.laplaceFunctional_poissonLaw Λ hfpos
  rw [Measure.laplaceFunctional_def] at hlap
  simp only [id_eq] at hlap
  have hexp_ofReal (r : ℝ) (hr : 0 ≤ r) :
      (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (- r)) := by
    have hcoe : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := rfl
    rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal r hr, ENNReal.ofReal]
  have hcont_lap : Continuous (fun η : LocallyFiniteMeasure (I × RPlus) ↦
      Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus)))) :=
    Real.continuous_exp.comp ((LocallyFiniteMeasure.continuous_integral f).neg)
  have hint_lhs : Integrable (fun η : LocallyFiniteMeasure (I × RPlus) ↦
      Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus))))
      (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))) := by
    refine Integrable.of_bound hcont_lap.aestronglyMeasurable 1 (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact integral_nonneg hf
  have hlhs_enn :
      ENNReal.ofReal (∫ η, Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus)))
        ∂(poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus)))) =
        ∫⁻ ξ, (ENNReal.expNeg (∫⁻ p, fpos p ∂ξ) : ℝ≥0∞) ∂Λ.poissonLaw := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    change ∫⁻ η, ENNReal.ofReal (Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus))))
      ∂(Λ.poissonLaw.map toLocallyFiniteMeasureMeasurable) = _
    rw [lintegral_map
      (f := fun η : LocallyFiniteMeasure (I × RPlus) ↦
        ENNReal.ofReal (Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus)))))
      (ENNReal.measurable_ofReal.comp hcont_lap.measurable)
      measurable_toLocallyFiniteMeasureMeasurable]
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ ξ ∂Λ.poissonLaw, IsLocallyFiniteMeasure ξ :=
      (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).ae_isLocallyFiniteMeasure
    filter_upwards [hae] with ξ hξ
    rw [toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite hξ]
    have hint_f : Integrable f ξ :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hlint_f : ENNReal.ofReal (∫ p, f p ∂ξ) = ∫⁻ p, fpos p ∂ξ :=
      ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ hf)
    rw [← hlint_f, hexp_ofReal _ (integral_nonneg hf)]
  let φ : C_c(I × RPlus, ℝ) :=
    { toFun := fun p ↦ 1 - Real.exp (- f p)
      continuous_toFun := continuous_const.sub (Real.continuous_exp.comp f.continuous.neg)
      hasCompactSupport' := by
        refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun p hp ↦ ?_
        by_contra hnot
        have hz : f p = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [hz] at hp }
  have hφ_nonneg (p : I × RPlus) : 0 ≤ φ p := by
    change 0 ≤ 1 - Real.exp (- f p)
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf p))]
  have hint_φ : Integrable φ Λ :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hlint_φ :
      ∫⁻ p, 1 - (ENNReal.expNeg (fpos p) : ℝ≥0∞) ∂Λ =
        ENNReal.ofReal (∫ p, (1 - Real.exp (- f p)) ∂Λ) := by
    have hpt : (fun p ↦ 1 - (ENNReal.expNeg (fpos p) : ℝ≥0∞)) = fun p ↦ ENNReal.ofReal (φ p) := by
      ext p
      dsimp [fpos, φ]
      rw [hexp_ofReal (f p) (hf p), ← ENNReal.ofReal_one,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint_φ (ae_of_all _ hφ_nonneg)]
    rfl
  have hrhs_enn :
      (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg (fpos p) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (- ∫ p, (1 - Real.exp (- f p)) ∂Λ)) := by
    rw [hlint_φ]
    exact hexp_ofReal _ (integral_nonneg hφ_nonneg)
  have heq_enn :
      ENNReal.ofReal (∫ η, Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus)))
        ∂(poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus)))) =
      ENNReal.ofReal (Real.exp (- ∫ p, (1 - Real.exp (- f p)) ∂Λ)) := by
    rw [hlhs_enn, hlap, hrhs_enn]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp heq_enn

end PoissonLaw

/-! ### 4. Section 5 Laplace calculation and Theorem 2 (`\label{th1}`) -/

section Theorem1

private lemma abs_neg_log_one_sub_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |- Real.log (1 - u) - u| ≤ 2 * u ^ 2 := by
  have h1u_pos : 0 < 1 - u := by linarith
  have hlower : u ≤ - Real.log (1 - u) := by
    have hlog := Real.log_le_sub_one_of_pos h1u_pos
    linarith
  have hpoly_pos : 0 < 1 + u + 2 * u ^ 2 := by nlinarith
  have hprod_ge : 1 ≤ (1 - u) * (1 + u + 2 * u ^ 2) := by
    have heq : (1 - u) * (1 + u + 2 * u ^ 2) = 1 + u ^ 2 * (1 - 2 * u) := by ring
    rw [heq]
    nlinarith
  have hupper : - Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
    have hlog0 : 0 ≤ Real.log ((1 - u) * (1 + u + 2 * u ^ 2)) := Real.log_nonneg hprod_ge
    rw [Real.log_mul h1u_pos.ne' hpoly_pos.ne'] at hlog0
    have hlog2 := Real.log_le_sub_one_of_pos hpoly_pos
    linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma laplace_empiricalPointProcess_eq_prod
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    (f : C_c(I × RPlus, ℝ)) (hf : ∀ p, 0 ≤ f p) (n : ℕ) :
    (∫ ω, Real.exp (- ∫ p, f p ∂(empiricalPointProcess n X ω : Measure (I × RPlus))) ∂(P n)) =
      ∏ j : Fin n, (1 - ∫ x, (1 - Real.exp (- f (gridPoint n j, x))) ∂(Q n j)) := by
  have hint_pt (ω : Ω n) :
      ∫ p, f p ∂(empiricalPointProcess n X ω : Measure (I × RPlus)) =
        ∑ j : Fin n, f (gridPoint n j, X n j ω) := by
    rw [toMeasure_empiricalPointProcess]
    have hdir (j : Fin n) : Integrable f (Measure.dirac (gridPoint n j, X n j ω)) :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    rw [integral_finset_sum_measure Finset.univ _ fun j _ ↦ hdir j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_dirac]
  have hexp_pt (ω : Ω n) :
      Real.exp (- ∫ p, f p ∂(empiricalPointProcess n X ω : Measure (I × RPlus))) =
        ∏ j : Fin n, Real.exp (- f (gridPoint n j, X n j ω)) := by
    rw [hint_pt ω, Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_neg]
  simp_rw [hexp_pt]
  have hcomp_meas (j : Fin n) :
      AEStronglyMeasurable (fun x : RPlus ↦ Real.exp (- f (gridPoint n j, x)))
        ((P n).map (X n j)) :=
    (Real.continuous_exp.comp
      (f.continuous.comp (continuous_const.prodMk continuous_id)).neg).aestronglyMeasurable
  rw [(hind n).integral_fun_prod_comp (fun j ↦ (hlaw n j).aemeasurable) hcomp_meas]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcont_j : Continuous (fun x : RPlus ↦ Real.exp (- f (gridPoint n j, x))) :=
    Real.continuous_exp.comp (f.continuous.comp (continuous_const.prodMk continuous_id)).neg
  change ∫ ω, ((fun x : RPlus ↦ Real.exp (- f (gridPoint n j, x))) ∘ X n j) ω ∂(P n) = _
  rw [(hlaw n j).integral_comp hcont_j.aestronglyMeasurable]
  have hint1 : Integrable (fun _ : RPlus ↦ (1 : ℝ)) (Q n j) := integrable_const 1
  have hint2 : Integrable (fun x : RPlus ↦ Real.exp (- f (gridPoint n j, x))) (Q n j) := by
    refine Integrable.of_bound hcont_j.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact hf (gridPoint n j, x)
  rw [integral_sub hint1 hint2, integral_const, probReal_univ, one_smul, sub_sub_cancel]

/-- **Section 5 Laplace convergence (slice-vague form)**: under $\mathbf{H_1}$ and uniform
vague convergence along every fixed test function's horizontal slices $x \mapsto h(j/n, x)$, the
Laplace functionals of the empirical point processes $\zeta_n$ converge to the Poisson Laplace
functional $\exp(-\iint (1 - e^{-f})\,d(\mu \times \gamma))$ for every nonnegative
$f \in C_c([0, 1] \times \mathbb{R}_+, \mathbb{R})$. -/
theorem tendsto_laplace_empiricalPointProcess_of_sliceVague
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hH1 : ConditionH1 c hc μ)
    (hslice : ∀ h : C_c(I × RPlus, ℝ),
      Tendsto (fun n ↦ ⨆ j : Fin n,
        |(rowSum c n / c n j) * ∫ x, h (gridPoint n j, x) ∂(Q n j) -
          ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus)|) atTop (𝓝 0))
    (f : C_c(I × RPlus, ℝ)) (hf : ∀ p, 0 ≤ f p) :
    Tendsto
      (fun n ↦ ∫ ω, Real.exp (- ∫ p, f p ∂(empiricalPointProcess n X ω : Measure (I × RPlus)))
        ∂(P n))
      atTop
      (𝓝 (Real.exp (- ∫ p, (1 - Real.exp (- f p))
        ∂(limitIntensityMeasure μ γ : Measure (I × RPlus))))) := by
  let φ : C_c(I × RPlus, ℝ) :=
    { toFun := fun p ↦ 1 - Real.exp (- f p)
      continuous_toFun := continuous_const.sub (Real.continuous_exp.comp f.continuous.neg)
      hasCompactSupport' := by
        refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun p hp ↦ ?_
        by_contra hnot
        have hz : f p = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [hz] at hp }
  have hφ_nonneg (p : I × RPlus) : 0 ≤ φ p := by
    change 0 ≤ 1 - Real.exp (- f p)
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf p))]
  have hφ_le_one (p : I × RPlus) : φ p ≤ 1 := by
    change 1 - Real.exp (- f p) ≤ 1
    linarith [Real.exp_pos (- f p)]
  obtain ⟨a, ha, hsub_f⟩ :=
    RPlus.exists_pos_subset_univ_prod_tailSet_of_isCompact f.hasCompactSupport
  have hsub_φ : tsupport φ ⊆ Set.univ ×ˢ RPlus.tailSet a ha := by
    refine Subset.trans ?_ hsub_f
    refine f.hasCompactSupport.isClosed.closure_subset_iff.mpr fun p hp ↦ ?_
    by_contra hnot
    have hz : f p = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [φ, hz] at hp
  let u : (n : ℕ) → Fin n → ℝ := fun n j ↦ ∫ x, φ (gridPoint n j, x) ∂(Q n j)
  let sumU : ℕ → ℝ := fun n ↦ ∑ j : Fin n, u n j
  -- `\eqref{pr0}`: Σ_n → ∫ φ d(μ × γ) by Lemma 6
  have hSum_tendsto : Tendsto sumU atTop
      (𝓝 (∫ p, φ p ∂(limitIntensityMeasure μ γ : Measure (I × RPlus)))) := by
    have hlem1 := (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_approxIntensityMeasure_of_sliceVague hH1 hslice)) φ
    refine hlem1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact integral_approxIntensityMeasure_eq_sum_integral hc Q hn φ
  -- Uniform bound on u_{n,j} (`\eqref{pr1}`): u_{n,j} ≤ C₁ * (M_n / d_n)
  let C₁ : ℝ := (γ : Measure RPlus).real (RPlus.tailSet a ha) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hslice_small : ∀ᶠ n : ℕ in atTop,
      (⨆ j : Fin n, |(rowSum c n / c n j) * ∫ x, φ (gridPoint n j, x) ∂(Q n j) -
        ∫ x, φ (gridPoint n j, x) ∂(γ : Measure RPlus)|) ≤ 1 :=
    (hslice φ).eventually_le_const (by norm_num)
  have hMd_small : ∀ᶠ n : ℕ in atTop, C₁ * (rowMax c n / rowSum c n) ≤ 1 / 2 :=
    ((tendsto_const_nhds (x := C₁)).mul hH1.2.1).eventually_le_const (by norm_num)
  have hu_bound : ∀ᶠ n : ℕ in atTop,
      0 < n ∧ (∀ j : Fin n, 0 ≤ u n j ∧ u n j ≤ C₁ * (rowMax c n / rowSum c n)) ∧
        (∀ j : Fin n, u n j ≤ 1 / 2) := by
    filter_upwards [eventually_gt_atTop 0, hslice_small, hMd_small] with n hn hΔ hMd
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hu_le (j : Fin n) : u n j ≤ C₁ * (rowMax c n / rowSum c n) := by
      have hu_eq : u n j = (c n j / rowSum c n) *
          ∫ x, φ (gridPoint n j, x) ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j)
            ⟨Q n j, inferInstance⟩ : Measure RPlus) := by
        have hscaled : (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨Q n j, inferInstance⟩ :
            Measure RPlus) = Real.toNNReal (rowSum c n / c n j) • Q n j := rfl
        rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
          Real.coe_toNNReal _ (div_nonneg (rowSum_pos hc hn).le (hc n j).le),
          ← mul_assoc]
        field_simp [(hc n j).ne', (rowSum_pos hc hn).ne']
        rfl
      have hdiff_le :
          |∫ x, φ (gridPoint n j, x) ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j)
              ⟨Q n j, inferInstance⟩ : Measure RPlus) -
            ∫ x, φ (gridPoint n j, x) ∂(γ : Measure RPlus)| ≤ 1 := by
        have hscaled : (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨Q n j, inferInstance⟩ :
            Measure RPlus) = Real.toNNReal (rowSum c n / c n j) • Q n j := rfl
        rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
          Real.coe_toNNReal _ (div_nonneg (rowSum_pos hc hn).le (hc n j).le)]
        exact (le_ciSup (Finite.bddAbove_range _) j).trans hΔ
      have hγ_le : ∫ x, φ (gridPoint n j, x) ∂(γ : Measure RPlus) ≤
          (γ : Measure RPlus).real (RPlus.tailSet a ha) := by
        have hint_slice : Integrable (fun x ↦ φ (gridPoint n j, x)) (γ : Measure RPlus) :=
          (φ.continuous.comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (RPlus.isCompact_tailSet ha)
              fun x hx ↦ by
                by_contra hnot
                have hz : φ (gridPoint n j, x) = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hsub_φ hm).2
                simp [hz] at hx)
        have hind_γ : Integrable ((RPlus.tailSet a ha).indicator (fun _ ↦ (1 : ℝ)))
            (γ : Measure RPlus) :=
          (integrable_indicator_iff (RPlus.measurableSet_tailSet ha)).mpr
            (integrableOn_const (hs := (RPlus.isCompact_tailSet ha).measure_lt_top.ne)
              (hC := eNorm_ne_top))
        calc ∫ x, φ (gridPoint n j, x) ∂(γ : Measure RPlus)
            ≤ ∫ x, (RPlus.tailSet a ha).indicator (fun _ ↦ (1 : ℝ)) x ∂(γ : Measure RPlus) := by
              refine integral_mono hint_slice hind_γ fun x ↦ ?_
              by_cases hx : x ∈ RPlus.tailSet a ha
              · simp [hx, hφ_le_one _]
              · have hz : φ (gridPoint n j, x) = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub_φ hm).2
                simp [hx, hz]
          _ = (γ : Measure RPlus).real (RPlus.tailSet a ha) := by
              rw [integral_indicator_const _ (RPlus.measurableSet_tailSet ha), smul_eq_mul,
                mul_one]
      have hQ_le : ∫ x, φ (gridPoint n j, x) ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j)
          ⟨Q n j, inferInstance⟩ : Measure RPlus) ≤ C₁ := by
        have h1 := (le_abs_self _).trans hdiff_le
        dsimp [C₁]
        linarith
      have hratio_le : c n j / rowSum c n ≤ rowMax c n / rowSum c n :=
        div_le_div_of_nonneg_right (le_rowMax j) (rowSum_pos hc hn).le
      rw [hu_eq]
      calc (c n j / rowSum c n) *
              ∫ x, φ (gridPoint n j, x) ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j)
                ⟨Q n j, inferInstance⟩ : Measure RPlus)
          ≤ (c n j / rowSum c n) * C₁ :=
            mul_le_mul_of_nonneg_left hQ_le (div_nonneg (hc n j).le (rowSum_pos hc hn).le)
        _ = C₁ * (c n j / rowSum c n) := mul_comm _ _
        _ ≤ C₁ * (rowMax c n / rowSum c n) :=
            mul_le_mul_of_nonneg_left hratio_le hC₁_pos.le
    exact ⟨hn, fun j ↦ ⟨integral_nonneg fun _ ↦ hφ_nonneg _, hu_le j⟩,
      fun j ↦ (hu_le j).trans hMd⟩
  -- `\eqref{pr2}`: -log Ψ_n(f) - Σ_n → 0
  have hlog_diff : Tendsto
      (fun n ↦ (- Real.log (∏ j : Fin n, (1 - u n j))) - sumU n) atTop (𝓝 0) := by
    have hrhs_tendsto :
        Tendsto (fun n ↦ (2 * C₁ * (rowMax c n / rowSum c n)) * sumU n) atTop
          (𝓝 ((2 * C₁ * 0) * ∫ p, φ p ∂(limitIntensityMeasure μ γ : Measure (I × RPlus)))) :=
      (((tendsto_const_nhds (x := 2 * C₁)).mul hH1.2.1).mul hSum_tendsto)
    rw [mul_zero, zero_mul] at hrhs_tendsto
    refine squeeze_zero_norm' ?_ hrhs_tendsto
    filter_upwards [hu_bound] with n ⟨_, hu_nn, hu_half⟩
    rw [Real.norm_eq_abs]
    have hprod_ne : ∀ j ∈ Finset.univ, 1 - u n j ≠ 0 := fun j _ ↦ by
      have := hu_half j
      linarith
    rw [Real.log_prod hprod_ne, ← Finset.sum_neg_distrib]
    dsimp [sumU]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin n, (- Real.log (1 - u n j) - u n j)|
        ≤ ∑ j : Fin n, |- Real.log (1 - u n j) - u n j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, 2 * (u n j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ abs_neg_log_one_sub_sub_le (hu_nn j).1 (hu_half j)
      _ ≤ ∑ j : Fin n, (2 * C₁ * (rowMax c n / rowSum c n)) * u n j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsq : (u n j) ^ 2 ≤ (C₁ * (rowMax c n / rowSum c n)) * u n j := by
            rw [sq, mul_comm (u n j)]
            exact mul_le_mul_of_nonneg_right (hu_nn j).2 (hu_nn j).1
          linarith
      _ = (2 * C₁ * (rowMax c n / rowSum c n)) * ∑ j : Fin n, u n j := by
          rw [Finset.mul_sum]
  have hlog_tendsto : Tendsto (fun n ↦ - Real.log (∏ j : Fin n, (1 - u n j))) atTop
      (𝓝 (∫ p, φ p ∂(limitIntensityMeasure μ γ : Measure (I × RPlus)))) := by
    have h1 := hlog_diff.add hSum_tendsto
    simp only [sub_add_cancel, zero_add] at h1
    exact h1
  have hexp_tendsto : Tendsto (fun n ↦ ∏ j : Fin n, (1 - u n j)) atTop
      (𝓝 (Real.exp (- ∫ p, φ p ∂(limitIntensityMeasure μ γ : Measure (I × RPlus))))) := by
    have hcont : Tendsto (fun n ↦ Real.exp (- (- Real.log (∏ j : Fin n, (1 - u n j))))) atTop
        (𝓝 (Real.exp (- ∫ p, φ p ∂(limitIntensityMeasure μ γ : Measure (I × RPlus))))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hlog_tendsto
    refine hcont.congr' ?_
    filter_upwards [hu_bound] with n ⟨_, _, hu_half⟩
    have hpos : 0 < ∏ j : Fin n, (1 - u n j) :=
      Finset.prod_pos fun j _ ↦ by linarith [hu_half j]
    rw [neg_neg, Real.exp_log hpos]
  simp_rw [laplace_empiricalPointProcess_eq_prod hind hlaw f hf]
  exact hexp_tendsto

private lemma sliceVague_of_conditionH2
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsLocallyFiniteMeasure (Q n j)]
    {γ : LocallyFiniteMeasure RPlus} (hH2 : ConditionH2 c Q γ)
    (h : C_c(I × RPlus, ℝ)) :
    Tendsto (fun n ↦ ⨆ j : Fin n,
      |(rowSum c n / c n j) * ∫ x, h (gridPoint n j, x) ∂(Q n j) -
        ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus)|) atTop (𝓝 0) := by
  obtain ⟨a, ha, hsub⟩ :=
    RPlus.exists_pos_subset_univ_prod_tailSet_of_isCompact h.hasCompactSupport
  obtain ⟨B, hB_pos, hB_ge⟩ := exists_pos_bound_compactlySupported h
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_const_nhds (x := B)).mul (hH2.2.2.2 a ha))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  refine ciSup_le fun j ↦ ?_
  let gj : C_c(RPlus, ℝ) := compactlySupportedSlice h (gridPoint n j) B
  have hgj_eq (x : RPlus) : h (gridPoint n j, x) = B * gj x := by
    change h (gridPoint n j, x) = B * (B⁻¹ * h (gridPoint n j, x))
    rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
  have hdiff :
      (rowSum c n / c n j) * ∫ x, h (gridPoint n j, x) ∂(Q n j) -
        ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus) =
      B * (∫ x, gj x ∂(scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨Q n j, inferInstance⟩ :
          Measure RPlus) - ∫ x, gj x ∂(γ : Measure RPlus)) := by
    have hscaled : (scaledLocallyFiniteMeasure (rowSum c n / c n j) ⟨Q n j, inferInstance⟩ :
        Measure RPlus) = Real.toNNReal (rowSum c n / c n j) • Q n j := rfl
    rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (div_nonneg (rowSum_pos hc hn).le (hc n j).le)]
    simp_rw [hgj_eq, integral_const_mul]
    ring
  rw [hdiff, abs_mul, abs_of_pos hB_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_sub_le_uniformVagueError hc Q γ ha hn j
      (tsupport_compactlySupportedSlice_subset h ha hsub (gridPoint n j) B)
      (norm_compactlySupportedSlice_le_one h (gridPoint n j) hB_pos hB_ge))
    hB_pos.le

/-- **Section 5 Laplace convergence** (`\eqref{pr0}`–`\eqref{pr2}`,
`main.tex:567-613`): under $\mathbf{H_1}$ and $\mathbf{H_2}$, the
Laplace functionals of the empirical point processes $\zeta_n$ converge to the Poisson Laplace
functional $\exp(-\iint (1 - e^{-f})\,d(\mu \times \gamma))$ for every nonnegative
$f \in C_c([0, 1] \times \mathbb{R}_+, \mathbb{R})$. -/
theorem tendsto_laplace_empiricalPointProcess
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hH1 : ConditionH1 c hc μ) (hH2 : ConditionH2 c Q γ)
    (f : C_c(I × RPlus, ℝ)) (hf : ∀ p, 0 ≤ f p) :
    Tendsto
      (fun n ↦ ∫ ω, Real.exp (- ∫ p, f p ∂(empiricalPointProcess n X ω : Measure (I × RPlus)))
        ∂(P n))
      atTop
      (𝓝 (Real.exp (- ∫ p, (1 - Real.exp (- f p))
        ∂(limitIntensityMeasure μ γ : Measure (I × RPlus))))) :=
  tendsto_laplace_empiricalPointProcess_of_sliceVague hind hlaw hH1
    (sliceVague_of_conditionH2 (hc := hc) hH2) f hf

/-- **Theorem 2 (slice-vague form)**: under $\mathbf{H_1}$ and uniform vague convergence along
every fixed test function's horizontal slices $x \mapsto h(j/n, x)$, the empirical point
processes $\zeta_n$ converge in distribution in the vague topology on
`LocallyFiniteMeasure ([0, 1] × ℝ₊)` to `poissonPointProcessLaw μ γ`. -/
theorem tendsto_empiricalPointProcess_of_sliceVague
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hH1 : ConditionH1 c hc μ)
    (hslice : ∀ h : C_c(I × RPlus, ℝ),
      Tendsto (fun n ↦ ⨆ j : Fin n,
        |(rowSum c n / c n j) * ∫ x, h (gridPoint n j, x) ∂(Q n j) -
          ∫ x, h (gridPoint n j, x) ∂(γ : Measure RPlus)|) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (empiricalPointProcess n X) :
        ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus))))
      atTop
      (𝓝 (poissonPointProcessLaw μ γ)) := by
  have hiff :=
    ProbabilityTheory.tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
      (P := P) (P' := (limitIntensityMeasure μ γ : Measure (I × RPlus)).poissonLaw)
      (fun n ↦ measurable_empiricalPointProcess n (hX n))
      measurable_toLocallyFiniteMeasureMeasurable
  rw [poissonPointProcessLaw, hiff]
  intro f hf
  have hcont_lap : Continuous (fun η : LocallyFiniteMeasure (I × RPlus) ↦
      Real.exp (- ∫ p, f p ∂(η : Measure (I × RPlus)))) :=
    Real.continuous_exp.comp ((LocallyFiniteMeasure.continuous_integral f).neg)
  have hlim := laplace_poissonPointProcessLaw μ γ f hf
  have hmap :
      (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))) =
        (limitIntensityMeasure μ γ : Measure (I × RPlus)).poissonLaw.map
          toLocallyFiniteMeasureMeasurable :=
    ProbabilityMeasure.toMeasure_map
      (⟨(limitIntensityMeasure μ γ : Measure (I × RPlus)).poissonLaw, inferInstance⟩ :
        ProbabilityMeasure (Measure (I × RPlus)))
  rw [hmap, integral_map measurable_toLocallyFiniteMeasureMeasurable.aemeasurable
    hcont_lap.aestronglyMeasurable] at hlim
  rw [hlim]
  exact tendsto_laplace_empiricalPointProcess_of_sliceVague hind hlaw hH1 hslice f hf

/-- **Theorem 2** (`\label{th1}`, `main.tex:262-271`):
under $\mathbf{H_1}$ and $\mathbf{H_2}$, the empirical point processes
$\zeta_n = \sum_{j=1}^n \delta_{(j/n, X_{n,j})}$ converge in distribution in the vague topology on
`LocallyFiniteMeasure ([0, 1] × ℝ₊)` to a Poisson point process $\zeta$ with intensity measure
$\mu \times \gamma$. -/
theorem tendsto_empiricalPointProcess_of_conditionH1_conditionH2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hH1 : ConditionH1 c hc μ) (hH2 : ConditionH2 c Q γ) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (empiricalPointProcess n X) :
        ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus))))
      atTop
      (𝓝 (poissonPointProcessLaw μ γ)) :=
  tendsto_empiricalPointProcess_of_sliceVague hX hind hlaw hH1
    (sliceVague_of_conditionH2 (hc := hc) hH2)

end Theorem1

end Papers.arxiv_2503_02473
