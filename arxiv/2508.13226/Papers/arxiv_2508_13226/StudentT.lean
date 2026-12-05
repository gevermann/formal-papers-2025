module

public import PaperLib.Probability.Moments.StudentStatistic
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.MeasureTheory.Group.Measure
public import Papers.arxiv_2508_13226.Definitions
public import Papers.arxiv_2508_13226.Equalisation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Relationship to the Student T-Statistic and Self-Standardised Sums

Formalization of Section 3 (`lines 168–180`) of David Edelman's *Worst-case Nonparametric Bounds for
the Student T-statistic* (`arXiv:2508.13226v4`) under standard Lean axioms:

- Self-standardised sum `selfStandardisedSum x = (∑ i, x i) / √(∑ i, x i ^ 2)` and one-sample
  Student `T`-statistic `studentTStat x`, defined transparently via the canonical `PaperLib`
  carriers `ProbabilityTheory.selfNormalizedSum` and `ProbabilityTheory.studentTStatistic` from
  `PaperLib.Probability.Moments.StudentStatistic` (and reconciled with
  `ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleSumSqDev`).
- Exact algebraic bijection `studentTFromS` (`T = S * √((n - 1) / (n - S^2))`) and rescaled inverse
  `sFromStudentT` (`S_0 = T / √((n - 1) + T^2) = S / √n`), together with strict monotonicity on
  `[0, √n)`.
- Conditional sign-permutation equivalence (`selfStandardisedSum_sign_perm_eq_midTail`),
  unconditional sign-conditioning representation for independent symmetric random variables
  `X_1, …, X_n` (`symm_rademacher_pi_eq`, `selfStandardisedSum_indep_symm_eq_integral_midTail`,
  `selfStandardisedSum_indep_symm_hoeffding`, `selfStandardisedSum_indep_symm_dim1`,
  `selfStandardisedSum_indep_symm_dim2`), and atomless tail coincidence
  (`midTail_eq_strictTail_of_atomless`).

## Main declarations

- `Papers.«arxiv-2508.13226».selfStandardisedSum`,
  `Papers.«arxiv-2508.13226».studentTStat`,
  `Papers.«arxiv-2508.13226».studentTStat_eq_studentTStatistic`,
  `Papers.«arxiv-2508.13226».studentTFromS`,
  `Papers.«arxiv-2508.13226».sFromStudentT`, `Papers.«arxiv-2508.13226».normMagWeights`.
- `Papers.«arxiv-2508.13226».isUnitNonnegWeight_normMagWeights`,
  `Papers.«arxiv-2508.13226».selfStandardisedSum_rademacherSign_abs`,
  `Papers.«arxiv-2508.13226».selfStandardisedSum_sign_perm_eq_midTail`,
  `Papers.«arxiv-2508.13226».symm_rademacher_pi_eq`,
  `Papers.«arxiv-2508.13226».selfStandardisedSum_indep_symm_eq_integral_midTail`,
  `Papers.«arxiv-2508.13226».selfStandardisedSum_indep_symm_hoeffding`,
  `Papers.«arxiv-2508.13226».selfStandardisedSum_indep_symm_dim1`,
  `Papers.«arxiv-2508.13226».selfStandardisedSum_indep_symm_dim2`,
  `Papers.«arxiv-2508.13226».studentTStat_eq_studentTFromS`,
  `Papers.«arxiv-2508.13226».sFromStudentT_studentTFromS`,
  `Papers.«arxiv-2508.13226».abs_sqrt_mul_sFromStudentT_lt`,
  `Papers.«arxiv-2508.13226».studentTFromS_sFromStudentT`,
  `Papers.«arxiv-2508.13226».studentTFromS_le_iff`,
  `Papers.«arxiv-2508.13226».studentTStat_gt_iff_selfStandardisedSum_gt`,
  `Papers.«arxiv-2508.13226».studentTStat_ge_iff_selfStandardisedSum_ge`,
  `Papers.«arxiv-2508.13226».midTail_eq_strictTail_of_atomless`,
  `Papers.«arxiv-2508.13226».studentT_dim2_joint_witness`.

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - Section 3 (`lines 168–180`): `selfStandardisedSum`, `studentTStat`, `studentTFromS`,
    `sFromStudentT`, `normMagWeights`, `studentTStat_eq_studentTFromS`,
    `sFromStudentT_studentTFromS`, `abs_sqrt_mul_sFromStudentT_lt`,
    `studentTFromS_sFromStudentT`, `studentTFromS_le_iff`,
    `studentTStat_gt_iff_selfStandardisedSum_gt`,
    `studentTStat_ge_iff_selfStandardisedSum_ge`,
    `selfStandardisedSum_sign_perm_eq_midTail`, `symm_rademacher_pi_eq`,
    `selfStandardisedSum_indep_symm_eq_integral_midTail`,
    `selfStandardisedSum_indep_symm_hoeffding`, `midTail_eq_strictTail_of_atomless`,
    `studentT_dim2_joint_witness`.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2508_13226

/-! ### Section 3: Relationship to the Student T-statistic -/

section StudentTStatistic

/-- Self-standardised sum `S(x) = (∑ i, x_i) / √(∑ i, x_i^2)` (Section 3 of
`arXiv:2508.13226v4`), defined transparently as `ProbabilityTheory.selfNormalizedSum Finset.univ`.
-/
noncomputable abbrev selfStandardisedSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.selfNormalizedSum Finset.univ x

/-- Unfolding formula for `selfStandardisedSum`. -/
theorem selfStandardisedSum_def {n : ℕ} (x : Fin n → ℝ) :
    selfStandardisedSum x = (∑ i, x i) / Real.sqrt (∑ i, x i ^ 2) := rfl

/-- One-sample Student `T`-statistic (Section 3 of `arXiv:2508.13226v4`), defined transparently as
the canonical `PaperLib` carrier `ProbabilityTheory.studentTStatistic Finset.univ`. -/
noncomputable abbrev studentTStat {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.studentTStatistic Finset.univ x

/-- Definitional identification of `studentTStat` with `ProbabilityTheory.studentTStatistic`. -/
theorem studentTStat_eq_studentTStatistic {n : ℕ} (x : Fin n → ℝ) :
    studentTStat x = ProbabilityTheory.studentTStatistic Finset.univ x := rfl

/-- Unfolding formula for `studentTStat` in terms of `ProbabilityTheory.sampleMean` and
`ProbabilityTheory.sampleSumSqDev`. -/
theorem studentTStat_def {n : ℕ} (x : Fin n → ℝ) :
    studentTStat x =
      ProbabilityTheory.sampleMean x /
        Real.sqrt (ProbabilityTheory.sampleSumSqDev x / ((n - 1 : ℝ) * n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [studentTStat_eq_studentTStatistic,
      ProbabilityTheory.studentTStatistic_eq_zero_of_card_le_one (by simp)]
    simp
  · by_cases hn1 : n = 1
    · subst hn1
      rw [studentTStat_eq_studentTStatistic,
        ProbabilityTheory.studentTStatistic_eq_zero_of_card_le_one (by simp)]
      simp
    · have hn2 : 2 ≤ n := by omega
      have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hmean : ProbabilityTheory.finsetSampleMean (Finset.univ : Finset (Fin n)) x =
          ProbabilityTheory.sampleMean x :=
        (ProbabilityTheory.sampleMean_eq_finsetSampleMean_univ x).symm
      have hvar : ProbabilityTheory.besselSampleVariance (Finset.univ : Finset (Fin n)) x =
          ProbabilityTheory.sampleSumSqDev x / ((n : ℝ) - 1) := by
        rw [ProbabilityTheory.besselSampleVariance_def, ProbabilityTheory.sampleSumSqDev_apply,
          Finset.card_univ, Fintype.card_fin, hmean]
      have hdiv_nonneg : 0 ≤ ProbabilityTheory.sampleSumSqDev x / ((n : ℝ) - 1) :=
        div_nonneg (ProbabilityTheory.sampleSumSqDev_nonneg x) hn1_nonneg
      rw [studentTStat_eq_studentTStatistic, ProbabilityTheory.studentTStatistic_def,
        Finset.card_univ, Fintype.card_fin, hmean, hvar, ← div_div,
        Real.sqrt_div hdiv_nonneg (n : ℝ), div_div_eq_mul_div, mul_comm]

/-- Conversion `T = S * √((n - 1) / (n - S^2))` from the self-standardised sum `S` to the
one-sample Student `T`-statistic (Section 3 of `arXiv:2508.13226v4`). -/
@[expose] noncomputable def studentTFromS (n : ℕ) (s : ℝ) : ℝ :=
  s * Real.sqrt ((n - 1 : ℝ) / (n - s ^ 2))

/-- Unfolding formula for `studentTFromS`. -/
theorem studentTFromS_def (n : ℕ) (s : ℝ) :
    studentTFromS n s = s * Real.sqrt ((n - 1 : ℝ) / (n - s ^ 2)) := rfl

/-- Rescaled inverse conversion `S_0 = T / √((n - 1) + T^2) = S / √n` from Student `T`. -/
@[expose] noncomputable def sFromStudentT (n : ℕ) (t : ℝ) : ℝ :=
  t / Real.sqrt ((n - 1 : ℝ) + t ^ 2)

/-- Unfolding formula for `sFromStudentT`. -/
theorem sFromStudentT_def (n : ℕ) (t : ℝ) :
    sFromStudentT n t = t / Real.sqrt ((n - 1 : ℝ) + t ^ 2) := rfl

/-- Normalised magnitude weight vector `w_i = |x_i| / √(∑ j, x_j^2)` in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def normMagWeights {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ |x i| / Real.sqrt (∑ j, x j ^ 2)

/-- Coordinate evaluation for `normMagWeights`. -/
@[simp, grind =]
theorem normMagWeights_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    normMagWeights x i = |x i| / Real.sqrt (∑ j, x j ^ 2) := rfl

/-- For any sample `x` with at least one nonzero entry, `normMagWeights x` is a unit nonnegative
weight vector (`IsUnitNonnegWeight`). -/
theorem isUnitNonnegWeight_normMagWeights {n : ℕ} {x : Fin n → ℝ} (hx : ∃ i : Fin n, x i ≠ 0) :
    IsUnitNonnegWeight (normMagWeights x) := by
  rw [isUnitNonnegWeight_iff]
  obtain ⟨i₀, hi₀⟩ := hx
  have hsum_pos : 0 < ∑ j : Fin n, x j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i₀))
  refine ⟨fun i ↦ by rw [normMagWeights_apply]; positivity, ?_⟩
  have hsq : ∑ i : Fin n, (normMagWeights x i) ^ 2 =
      (∑ i : Fin n, x i ^ 2) / (∑ j : Fin n, x j ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [normMagWeights_apply, div_pow, sq_abs, Real.sq_sqrt hsum_pos.le]
  rw [hsq, div_self hsum_pos.ne']

/-- Pointwise identity `selfStandardisedSum (fun i ↦ rademacherSign (b i) * |x i|) =
cubeSum (normMagWeights x) b`. -/
theorem selfStandardisedSum_rademacherSign_abs {n : ℕ} (x : Fin n → ℝ) (b : Fin n → Bool) :
    selfStandardisedSum (fun i ↦ rademacherSign (b i) * |x i|) = cubeSum (normMagWeights x) b := by
  rw [selfStandardisedSum_def, cubeSum_def]
  have hden : ∑ i : Fin n, (rademacherSign (b i) * |x i|) ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases b i <;> simp [sq_abs]
  rw [hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normMagWeights_apply]
  ring

/-- Conditional on the magnitudes `|x_1|, …, |x_n|`, the sign-permutation mid-tail probability
of `selfStandardisedSum` on `(Fin n → Bool, uniformBoolCubeMeasure (Fin n))` equals
`midTail (normMagWeights x) t`. -/
theorem selfStandardisedSum_sign_perm_eq_midTail {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (uniformBoolCubeMeasure (Fin n)).real
        {b : Fin n → Bool | t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |x i|)} +
      (1 / 2 : ℝ) * (uniformBoolCubeMeasure (Fin n)).real
        {b : Fin n → Bool | selfStandardisedSum (fun i ↦ rademacherSign (b i) * |x i|) = t} =
      midTail (normMagWeights x) t := by
  simp_rw [selfStandardisedSum_rademacherSign_abs]
  rw [midTail_def]

private lemma fin_prod_bool_sum : ∀ {n : ℕ} (g : Fin n → Bool → ℝ≥0∞),
    (∑ b : Fin n → Bool, ∏ i : Fin n, g i (b i)) = ∏ i : Fin n, (g i true + g i false)
  | 0, _ => by simp
  | n + 1, g => by
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← Fintype.sum_equiv e
      (fun p : Bool × (Fin n → Bool) ↦ ∏ i : Fin (n + 1), g i (e p i))
      (fun b : Fin (n + 1) → Bool ↦ ∏ i : Fin (n + 1), g i (b i))
      (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hstep : ∀ c : Bool,
        (∑ b' : Fin n → Bool, ∏ i : Fin (n + 1), g i (e (c, b') i)) =
          g 0 c * ∏ i : Fin n, (g i.succ true + g i.succ false) := by
      intro c
      have hprod : ∀ b' : Fin n → Bool,
          (∏ i : Fin (n + 1), g i (e (c, b') i)) =
            g 0 c * ∏ i : Fin n, g i.succ (b' i) := by
        intro b'
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hprod]
      rw [← Finset.mul_sum, fin_prod_bool_sum]
    rw [Fintype.sum_bool, hstep true, hstep false, ← add_mul, Fin.prod_univ_succ]

private lemma negInvariant_abs_rademacher_add {μ : Measure ℝ} [μ.IsNegInvariant]
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ {y : ℝ | rademacherSign true * |y| ∈ s} +
        μ {y : ℝ | rademacherSign false * |y| ∈ s} =
      2 * μ s := by
  have hpos : {y : ℝ | rademacherSign true * |y| ∈ s} =
      (s ∩ Set.Ici 0) ∪ ((-s) ∩ Set.Iio 0) := by
    ext y
    simp only [rademacherSign_true, one_mul, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ici, Set.mem_Iio, Set.mem_neg]
    rcases le_or_gt 0 y with hy | hy
    · simp [abs_of_nonneg hy, hy, not_lt.mpr hy]
    · simp [abs_of_neg hy, hy, not_le.mpr hy]
  have hneg : {y : ℝ | rademacherSign false * |y| ∈ s} =
      ((-s) ∩ Set.Ici 0) ∪ (s ∩ Set.Iio 0) := by
    ext y
    simp only [rademacherSign_false, neg_one_mul, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_neg]
    rcases le_or_gt 0 y with hy | hy
    · simp [abs_of_nonneg hy, hy, not_lt.mpr hy]
    · simp [abs_of_neg hy, hy, not_le.mpr hy]
  have hdisj1 : Disjoint (s ∩ Set.Ici 0) ((-s) ∩ Set.Iio 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (Set.mem_Ici.mp h1.2) (Set.mem_Iio.mp h2.2)
  have hdisj2 : Disjoint ((-s) ∩ Set.Ici 0) (s ∩ Set.Iio 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (Set.mem_Ici.mp h1.2) (Set.mem_Iio.mp h2.2)
  have hdisj_s : Disjoint (s ∩ Set.Ici 0) (s ∩ Set.Iio 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (Set.mem_Ici.mp h1.2) (Set.mem_Iio.mp h2.2)
  have hdisj_ns : Disjoint ((-s) ∩ Set.Ici 0) ((-s) ∩ Set.Iio 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (Set.mem_Ici.mp h1.2) (Set.mem_Iio.mp h2.2)
  have hunion1 : (s ∩ Set.Ici 0) ∪ (s ∩ Set.Iio 0) = s := by
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
    rcases le_or_gt 0 y with hy | hy <;> simp [hy, not_lt.mpr, not_le.mpr]
  have hunion2 : ((-s) ∩ Set.Ici 0) ∪ ((-s) ∩ Set.Iio 0) = -s := by
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
    rcases le_or_gt 0 y with hy | hy <;> simp [hy, not_lt.mpr, not_le.mpr]
  rw [hpos, hneg,
    measure_union hdisj1 (hs.neg.inter measurableSet_Iio),
    measure_union hdisj2 (hs.inter measurableSet_Iio)]
  have hsum1 : μ (s ∩ Set.Ici 0) + μ (s ∩ Set.Iio 0) = μ s := by
    rw [← measure_union hdisj_s (hs.inter measurableSet_Iio), hunion1]
  have hsum2 : μ ((-s) ∩ Set.Ici 0) + μ ((-s) ∩ Set.Iio 0) = μ (-s) := by
    rw [← measure_union hdisj_ns (hs.neg.inter measurableSet_Iio), hunion2]
  have hrearr :
      (μ (s ∩ Set.Ici 0) + μ ((-s) ∩ Set.Iio 0)) +
        (μ ((-s) ∩ Set.Ici 0) + μ (s ∩ Set.Iio 0)) =
      (μ (s ∩ Set.Ici 0) + μ (s ∩ Set.Iio 0)) +
        (μ ((-s) ∩ Set.Ici 0) + μ ((-s) ∩ Set.Iio 0)) := by
    ac_rfl
  rw [hrearr, hsum1, hsum2, Measure.measure_neg, two_mul]

/-- Sign-randomization invariance for independent symmetric product laws (Section 3 of
`arXiv:2508.13226v4`): if `μ : Fin n → Measure ℝ` are symmetric (`IsNegInvariant`) probability
measures, then multiplying `|Y_i|` by independent Rademacher signs recovers `Measure.pi μ`. -/
theorem symm_rademacher_pi_eq {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsNegInvariant] :
    ((uniformBoolCubeMeasure (Fin n)).prod (Measure.pi μ)).map
        (fun (p : (Fin n → Bool) × (Fin n → ℝ)) (i : Fin n) ↦
          rademacherSign (p.1 i) * |p.2 i|) =
      Measure.pi μ := by
  classical
  let Φ : (Fin n → Bool) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i ↦ rademacherSign (p.1 i) * |p.2 i|
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun i ↦ ?_
    have h1 : Measurable fun p : (Fin n → Bool) × (Fin n → ℝ) ↦ rademacherSign (p.1 i) :=
      Measurable.of_discrete.comp ((measurable_pi_apply i).comp measurable_fst)
    have h2 : Measurable fun p : (Fin n → Bool) × (Fin n → ℝ) ↦ |p.2 i| :=
      ((measurable_pi_apply i).comp measurable_snd).norm
    exact h1.mul h2
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hΦ (MeasurableSet.univ_pi hs))]
  have hsec : ∀ b : Fin n → Bool,
      Measure.pi μ (Prod.mk b ⁻¹' (Φ ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin n, μ i {y : ℝ | rademacherSign (b i) * |y| ∈ s i} := by
    intro b
    have hpre : Prod.mk b ⁻¹' (Φ ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i : Fin n ↦ {y : ℝ | rademacherSign (b i) * |y| ∈ s i} := by
      ext y
      simp [Φ, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
  simp_rw [hsec]
  rw [lintegral_fintype]
  simp_rw [uniformBoolCubeMeasure_singleton, Fintype.card_fin]
  rw [← Finset.sum_mul,
    fin_prod_bool_sum (fun i c ↦ μ i {y : ℝ | rademacherSign c * |y| ∈ s i})]
  have hinv_prod : ((2 : ℝ≥0∞) ^ n)⁻¹ = ∏ _i : Fin n, (2 : ℝ≥0∞)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [negInvariant_abs_rademacher_add (hs i), mul_assoc, mul_comm (μ i (s i)), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]

private lemma measurable_selfStandardisedSum (n : ℕ) :
    Measurable (fun y : Fin n → ℝ ↦ selfStandardisedSum y) :=
  ProbabilityTheory.measurable_selfNormalizedSum (s := Finset.univ) fun i _ ↦ measurable_pi_apply i

private lemma integrable_finset_sum_indicator_comp {Ω α : Type*} {n : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset α)
    {Xvec : Ω → Fin n → ℝ} (hX : AEMeasurable Xvec P)
    {S : α → Set (Fin n → ℝ)} (hS : ∀ a ∈ s, MeasurableSet (S a)) :
    Integrable (fun ω ↦ ∑ a ∈ s, (S a).indicator (fun _ ↦ (1 : ℝ)) (Xvec ω)) P := by
  classical
  let Y : Ω → Fin n → ℝ := hX.mk Xvec
  have hY_meas : Measurable Y := hX.measurable_mk
  have hY_ae : Xvec =ᵐ[P] Y := hX.ae_eq_mk
  have hint_Y : Integrable (fun ω ↦ ∑ a ∈ s, (Y ⁻¹' S a).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : Integrable (fun ω ↦ (Y ⁻¹' S a).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
        (integrable_const (1 : ℝ)).indicator (hY_meas (hS a (Finset.mem_insert_self a s)))
      have h2 : Integrable (fun ω ↦ ∑ b ∈ s, (Y ⁻¹' S b).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
        ih fun b hb ↦ hS b (Finset.mem_insert_of_mem hb)
      have hadd := h1.add h2
      simp only [Finset.sum_insert ha]
      exact hadd
  refine hint_Y.congr ?_
  filter_upwards [hY_ae] with ω hω
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Set.indicator_apply, hω]

/-- Unconditional sign-conditioning identity for independent symmetric random variables
`X_1, …, X_n` (Section 3 of `arXiv:2508.13226v4`, `lines 170–174`): for any independent
`AEMeasurable` sequence `X : Fin n → Ω → ℝ` with symmetric laws `(P.map (X i)).IsNegInvariant`,
the unconditional mid-tail probability of `selfStandardisedSum (fun i ↦ X i ω)` equals the
expectation `∫ ω, midTail (normMagWeights (fun i ↦ X i ω)) t ∂P`. -/
theorem selfStandardisedSum_indep_symm_eq_integral_midTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hsymm : ∀ i : Fin n, (P.map (X i)).IsNegInvariant) (t : ℝ) :
    P.real {ω | t < selfStandardisedSum (fun i ↦ X i ω)} +
        (1 / 2 : ℝ) * P.real {ω | selfStandardisedSum (fun i ↦ X i ω) = t} =
      ∫ ω, midTail (normMagWeights (fun i ↦ X i ω)) t ∂P := by
  classical
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let μ : Fin n → Measure ℝ := fun i ↦ P.map (X i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas i) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : ∀ i, (μ i).IsNegInvariant := hsymm
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi μ) P :=
    hind.hasLaw_pi fun i ↦ hasLaw_map (hmeas i)
  have hmeas_sum : Measurable (fun y : Fin n → ℝ ↦ selfStandardisedSum y) :=
    measurable_selfStandardisedSum n
  let Φ : (Fin n → Bool) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i ↦ rademacherSign (p.1 i) * |p.2 i|
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun i ↦ ?_
    exact (Measurable.of_discrete.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd).norm
  have hset_avg : ∀ E : Set (Fin n → ℝ), MeasurableSet E →
      P.real ((fun ω i ↦ X i ω) ⁻¹' E) =
        ∫ ω, ((2 : ℝ) ^ n)⁻¹ *
          ∑ b : Fin n → Bool,
            ({y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E}).indicator
              (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) ∂P := by
    intro E hE
    rw [show P.real ((fun ω i ↦ X i ω) ⁻¹' E) = (Measure.pi μ).real E from hpi.measureReal_eq hE,
      ← symm_rademacher_pi_eq μ]
    have hmap :
        (((uniformBoolCubeMeasure (Fin n)).prod (Measure.pi μ)).map Φ) E =
          ∑ b : Fin n → Bool,
            P {ω | (fun i ↦ rademacherSign (b i) * |X i ω|) ∈ E} *
              (2 ^ n : ℝ≥0∞)⁻¹ := by
      rw [Measure.map_apply hΦ hE, Measure.prod_apply (hΦ hE), lintegral_fintype]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [uniformBoolCubeMeasure_singleton, Fintype.card_fin]
      congr 1
      have hsec : Prod.mk b ⁻¹' (Φ ⁻¹' E) =
          {y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E} := rfl
      have hmeas_sec : MeasurableSet
          {y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E} := by
        have hm_b : Measurable fun y : Fin n → ℝ ↦ fun i ↦ rademacherSign (b i) * |y i| :=
          Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm
        exact hm_b hE
      rw [hsec, hpi.measure_eq hmeas_sec]
    have hreal :
        (((uniformBoolCubeMeasure (Fin n)).prod (Measure.pi μ)).map Φ).real E =
          ∑ b : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ *
            P.real {ω | (fun i ↦ rademacherSign (b i) * |X i ω|) ∈ E} := by
      rw [Measure.real, hmap, ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top
        (measure_ne_top P _) (ENNReal.inv_ne_top.mpr (by positivity)))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        mul_comm, Measure.real]
    rw [hreal]
    let Y : Ω → Fin n → ℝ := hpi.aemeasurable.mk (fun ω i ↦ X i ω)
    have hY_meas : Measurable Y := hpi.aemeasurable.measurable_mk
    have hY_ae : (fun ω i ↦ X i ω) =ᵐ[P] Y := hpi.aemeasurable.ae_eq_mk
    have hint_b : ∀ b : Fin n → Bool,
        P.real {ω | (fun i ↦ rademacherSign (b i) * |X i ω|) ∈ E} =
          ∫ ω, ({y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E}).indicator
            (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) ∂P := by
      intro b
      let Sb : Set (Fin n → ℝ) := {y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E}
      have hm_b : Measurable fun y : Fin n → ℝ ↦ fun i ↦ rademacherSign (b i) * |y i| :=
        Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm
      have hSb_meas : MeasurableSet Sb := hm_b hE
      have hset_ae : {ω | (fun i ↦ rademacherSign (b i) * |X i ω|) ∈ E} =ᵐ[P] Y ⁻¹' Sb := by
        filter_upwards [hY_ae] with ω hω
        dsimp only [Set.mem_preimage, Sb]
        simp_rw [congr_fun hω]
        rfl
      rw [measureReal_congr hset_ae, ← integral_indicator_one (hY_meas hSb_meas)]
      refine integral_congr_ae ?_
      filter_upwards [hY_ae] with ω hω
      simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
      dsimp only [Sb]
      simp_rw [congr_fun hω]
    simp_rw [hint_b, ← Finset.mul_sum, integral_const_mul]
    congr 1
    have hsum_int : ∀ (s : Finset (Fin n → Bool)),
        (∫ ω, ∑ b ∈ s,
          ({y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E}).indicator
            (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) ∂P) =
        ∑ b ∈ s, ∫ ω,
          ({y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E}).indicator
            (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) ∂P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha_int : Integrable (fun ω ↦
            ({y : Fin n → ℝ | (fun i ↦ rademacherSign (a i) * |y i|) ∈ E}).indicator
              (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω)) P := by
          simpa using integrable_finset_sum_indicator_comp ({a} : Finset (Fin n → Bool))
            hpi.aemeasurable
            (S := fun b ↦ {y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E})
            fun b _ ↦ by
              have hm_b : Measurable fun y : Fin n → ℝ ↦
                  fun i ↦ rademacherSign (b i) * |y i| :=
                Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm
              exact hm_b hE
        have hs_int : Integrable (fun ω ↦ ∑ b ∈ s,
            ({y : Fin n → ℝ | (fun i ↦ rademacherSign (b i) * |y i|) ∈ E}).indicator
              (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω)) P :=
          integrable_finset_sum_indicator_comp s hpi.aemeasurable fun b _ ↦ by
            have hm_b : Measurable fun y : Fin n → ℝ ↦ fun i ↦ rademacherSign (b i) * |y i| :=
              Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm
            exact hm_b hE
        simp only [Finset.sum_insert ha]
        rw [integral_add ha_int hs_int, ih]
    exact (hsum_int Finset.univ).symm
  have hgt := hset_avg {y : Fin n → ℝ | t < selfStandardisedSum y} (hmeas_sum measurableSet_Ioi)
  have heq := hset_avg {y : Fin n → ℝ | selfStandardisedSum y = t}
    (hmeas_sum (measurableSet_singleton t))
  simp only [Set.mem_ofPred_eq] at hgt heq
  have hint_gt : Integrable (fun ω ↦ ((2 : ℝ) ^ n)⁻¹ *
      ∑ b : Fin n → Bool,
        ({y : Fin n → ℝ | t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|)}).indicator
          (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω)) P := by
    refine (integrable_finset_sum_indicator_comp
        Finset.univ hpi.aemeasurable fun b _ ↦ ?_).const_mul _
    have hm_b : Measurable fun y : Fin n → ℝ ↦
        selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) :=
      hmeas_sum.comp (Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm)
    exact hm_b measurableSet_Ioi
  have hint_eq : Integrable (fun ω ↦ ((2 : ℝ) ^ n)⁻¹ *
      ∑ b : Fin n → Bool,
        ({y : Fin n → ℝ | selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) = t}).indicator
          (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω)) P := by
    refine (integrable_finset_sum_indicator_comp
        Finset.univ hpi.aemeasurable fun b _ ↦ ?_).const_mul _
    have hm_b : Measurable fun y : Fin n → ℝ ↦
        selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) :=
      hmeas_sum.comp (Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm)
    exact hm_b (measurableSet_singleton t)
  change P.real ((fun ω i ↦ X i ω) ⁻¹' {y : Fin n → ℝ | t < selfStandardisedSum y}) +
      (1 / 2 : ℝ) *
        P.real ((fun ω i ↦ X i ω) ⁻¹' {y : Fin n → ℝ | selfStandardisedSum y = t}) =
    ∫ ω, midTail (normMagWeights (fun i ↦ X i ω)) t ∂P
  rw [hgt, heq, ← integral_const_mul, ← integral_add hint_gt (hint_eq.const_mul (1 / 2 : ℝ))]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← selfStandardisedSum_sign_perm_eq_midTail (fun i ↦ X i ω) t,
    uniformBoolCubeMeasure_real_apply, uniformBoolCubeMeasure_real_apply, Fintype.card_fin]
  have hncard_gt :
      ({b : Fin n → Bool |
          t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|)}.ncard : ℝ) =
        ∑ b : Fin n → Bool,
          ({y : Fin n → ℝ |
            t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|)}).indicator
            (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) := by
    have hset : {b : Fin n → Bool |
        t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|)} =
        (Finset.univ.filter (fun b : Fin n → Bool ↦
          t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|)) :
          Set (Fin n → Bool)) := by
      ext b; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) <;>
      simp [hb]
  have hncard_eq :
      ({b : Fin n → Bool |
          selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t}.ncard : ℝ) =
        ∑ b : Fin n → Bool,
          ({y : Fin n → ℝ |
            selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) = t}).indicator
            (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) := by
    have hset : {b : Fin n → Bool |
        selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t} =
        (Finset.univ.filter (fun b : Fin n → Bool ↦
          selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t) :
          Set (Fin n → Bool)) := by
      ext b; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t <;>
      simp [hb]
  rw [hncard_gt, hncard_eq, div_eq_inv_mul, div_eq_inv_mul]
  ring

private lemma integrable_midTail_normMagWeights {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i : Fin n, AEMeasurable (X i) P) (t : ℝ) :
    Integrable (fun ω ↦ midTail (normMagWeights (fun i ↦ X i ω)) t) P := by
  classical
  have hpi : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hmeas
  have hmeas_sum : Measurable (fun y : Fin n → ℝ ↦ selfStandardisedSum y) :=
    measurable_selfStandardisedSum n
  have hunfold : (fun ω ↦ midTail (normMagWeights (fun i ↦ X i ω)) t) =
      fun ω ↦ ((2 : ℝ) ^ n)⁻¹ *
        ∑ b : Fin n → Bool,
          ({y : Fin n → ℝ |
            t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|)}).indicator
            (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) +
        (1 / 2 : ℝ) * (((2 : ℝ) ^ n)⁻¹ *
        ∑ b : Fin n → Bool,
          ({y : Fin n → ℝ |
            selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) = t}).indicator
            (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω)) := by
    ext ω
    rw [← selfStandardisedSum_sign_perm_eq_midTail (fun i ↦ X i ω) t,
      uniformBoolCubeMeasure_real_apply, uniformBoolCubeMeasure_real_apply, Fintype.card_fin]
    have hnc1 :
        ({b : Fin n → Bool |
            t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|)}.ncard : ℝ) =
          ∑ b : Fin n → Bool,
            ({y : Fin n → ℝ |
              t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|)}).indicator
              (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) := by
      have hset : {b : Fin n → Bool |
          t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|)} =
          (Finset.univ.filter (fun b : Fin n → Bool ↦
            t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|)) :
            Set (Fin n → Bool)) := by
        ext b; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : t < selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) <;>
        simp [hb]
    have hnc2 :
        ({b : Fin n → Bool |
            selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t}.ncard : ℝ) =
          ∑ b : Fin n → Bool,
            ({y : Fin n → ℝ |
              selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) = t}).indicator
              (fun _ ↦ (1 : ℝ)) (fun i ↦ X i ω) := by
      have hset : {b : Fin n → Bool |
          selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t} =
          (Finset.univ.filter (fun b : Fin n → Bool ↦
            selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t) :
            Set (Fin n → Bool)) := by
        ext b; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : selfStandardisedSum (fun i ↦ rademacherSign (b i) * |X i ω|) = t <;>
        simp [hb]
    rw [hnc1, hnc2, div_eq_inv_mul, div_eq_inv_mul]
    ring
  rw [hunfold]
  refine Integrable.add ?_ ?_
  · refine (integrable_finset_sum_indicator_comp Finset.univ hpi fun b _ ↦ ?_).const_mul _
    have hm_b : Measurable fun y : Fin n → ℝ ↦
        selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) :=
      hmeas_sum.comp (Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm)
    exact hm_b measurableSet_Ioi
  · refine ((integrable_finset_sum_indicator_comp Finset.univ hpi fun b _ ↦ ?_).const_mul
        _).const_mul _
    have hm_b : Measurable fun y : Fin n → ℝ ↦
        selfStandardisedSum (fun i ↦ rademacherSign (b i) * |y i|) :=
      hmeas_sum.comp (Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i).norm)
    exact hm_b (measurableSet_singleton t)

/-- Unconditional Hoeffding bound for the self-standardised sum of independent symmetric random
variables (Section 3 of `arXiv:2508.13226v4`): when `X_1, …, X_n` are independent,
`AEMeasurable`, symmetric (`(P.map (X i)).IsNegInvariant`), and almost surely not all zero,
the unconditional mid-tail probability at any `t ≥ 0` is at most `exp (-t^2 / 2)`. -/
theorem selfStandardisedSum_indep_symm_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hsymm : ∀ i : Fin n, (P.map (X i)).IsNegInvariant)
    (hnonzero : ∀ᵐ ω ∂P, ∃ i : Fin n, X i ω ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < selfStandardisedSum (fun i ↦ X i ω)} +
        (1 / 2 : ℝ) * P.real {ω | selfStandardisedSum (fun i ↦ X i ω) = t} ≤
      Real.exp (-t ^ 2 / 2) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [selfStandardisedSum_indep_symm_eq_integral_midTail hind hmeas hsymm t]
  have hae_le : (fun ω ↦ midTail (normMagWeights (fun i ↦ X i ω)) t) ≤ᵐ[P]
      fun _ ↦ Real.exp (-t ^ 2 / 2) := by
    filter_upwards [hnonzero] with ω hω
    exact (hoeffding_bound (isUnitNonnegWeight_normMagWeights hω).2 ht).2
  calc ∫ ω, midTail (normMagWeights (fun i ↦ X i ω)) t ∂P
      ≤ ∫ _ω : Ω, Real.exp (-t ^ 2 / 2) ∂P :=
          integral_mono_ae (integrable_midTail_normMagWeights hmeas t) (integrable_const _) hae_le
    _ = Real.exp (-t ^ 2 / 2) := by simp

/-- Unconditional dimension-`1` envelope bound for the self-standardised sum of a symmetric
nonzero random variable `X_0` (Sections 2–3 of `arXiv:2508.13226v4`). -/
theorem selfStandardisedSum_indep_symm_dim1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin 1 → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin 1, AEMeasurable (X i) P)
    (hsymm : ∀ i : Fin 1, (P.map (X i)).IsNegInvariant)
    (hnonzero : ∀ᵐ ω ∂P, ∃ i : Fin 1, X i ω ≠ 0) (t : ℝ) :
    P.real {ω | t < selfStandardisedSum (fun i ↦ X i ω)} +
        (1 / 2 : ℝ) * P.real {ω | selfStandardisedSum (fun i ↦ X i ω) = t} ≤
      maxEqualWeightMidTail 1 t := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [selfStandardisedSum_indep_symm_eq_integral_midTail hind hmeas hsymm t]
  have hae_le : (fun ω ↦ midTail (normMagWeights (fun i ↦ X i ω)) t) ≤ᵐ[P]
      fun _ ↦ maxEqualWeightMidTail 1 t := by
    filter_upwards [hnonzero] with ω hω
    exact thm_main_dim1 _ (isUnitNonnegWeight_normMagWeights hω) t
  calc ∫ ω, midTail (normMagWeights (fun i ↦ X i ω)) t ∂P
      ≤ ∫ _ω : Ω, maxEqualWeightMidTail 1 t ∂P :=
          integral_mono_ae (integrable_midTail_normMagWeights hmeas t) (integrable_const _) hae_le
    _ = maxEqualWeightMidTail 1 t := by simp

/-- Unconditional dimension-`2` envelope bound for the self-standardised sum of two independent
symmetric random variables `X_0, X_1` (Sections 2–3 of `arXiv:2508.13226v4`). -/
theorem selfStandardisedSum_indep_symm_dim2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin 2 → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin 2, AEMeasurable (X i) P)
    (hsymm : ∀ i : Fin 2, (P.map (X i)).IsNegInvariant)
    (hnonzero : ∀ᵐ ω ∂P, ∃ i : Fin 2, X i ω ≠ 0) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < selfStandardisedSum (fun i ↦ X i ω)} +
        (1 / 2 : ℝ) * P.real {ω | selfStandardisedSum (fun i ↦ X i ω) = t} ≤
      maxEqualWeightMidTail 2 t := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [selfStandardisedSum_indep_symm_eq_integral_midTail hind hmeas hsymm t]
  have hae_le : (fun ω ↦ midTail (normMagWeights (fun i ↦ X i ω)) t) ≤ᵐ[P]
      fun _ ↦ maxEqualWeightMidTail 2 t := by
    filter_upwards [hnonzero] with ω hω
    exact thm_main_dim2 _ (isUnitNonnegWeight_normMagWeights hω) ht
  calc ∫ ω, midTail (normMagWeights (fun i ↦ X i ω)) t ∂P
      ≤ ∫ _ω : Ω, maxEqualWeightMidTail 2 t ∂P :=
          integral_mono_ae (integrable_midTail_normMagWeights hmeas t) (integrable_const _) hae_le
    _ = maxEqualWeightMidTail 2 t := by simp

/-- Exact algebraic identity `studentTStat x = studentTFromS n (selfStandardisedSum x)`
(Section 3 of `arXiv:2508.13226v4`), derived directly from
`ProbabilityTheory.studentTStatistic_eq_selfNormalizedSum_mul_sqrt`. -/
theorem studentTStat_eq_studentTFromS {n : ℕ} (x : Fin n → ℝ) :
    studentTStat x = studentTFromS n (selfStandardisedSum x) := by
  simpa [studentTFromS_def, Finset.card_univ, Fintype.card_fin] using
    ProbabilityTheory.studentTStatistic_eq_selfNormalizedSum_mul_sqrt Finset.univ x

private lemma sq_lt_of_nonneg_lt_sqrt {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (han : a < Real.sqrt n) :
    a ^ 2 < n := by
  have h := mul_self_lt_mul_self ha han
  rwa [← sq, Real.mul_self_sqrt (Nat.cast_nonneg n)] at h

/-- Exact inversion identity `√n * sFromStudentT n (studentTFromS n s) = s` for `2 ≤ n` and
`|s| < √n`. -/
theorem sFromStudentT_studentTFromS {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : |s| < Real.sqrt n) :
    Real.sqrt n * sFromStudentT n (studentTFromS n s) = s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs2_lt : s ^ 2 < n := by
    simpa [sq_abs] using sq_lt_of_nonneg_lt_sqrt (abs_nonneg s) hs
  have hrem_pos : 0 < (n : ℝ) - s ^ 2 := by linarith
  have ht_sq : (studentTFromS n s) ^ 2 = s ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - s ^ 2)) := by
    rw [studentTFromS_def, mul_pow, Real.sq_sqrt (div_nonneg hn1_pos.le hrem_pos.le)]
  have hden_eq : (n : ℝ) - 1 + (studentTFromS n s) ^ 2 =
      (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) - s ^ 2)) := by
    rw [ht_sq]; field_simp [hrem_pos.ne']; ring
  have hsqrt_den : Real.sqrt ((n : ℝ) - 1 + (studentTFromS n s) ^ 2) =
      Real.sqrt n * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - s ^ 2)) := by
    rw [hden_eq, Real.sqrt_mul hn_pos.le]
  rw [sFromStudentT_def, hsqrt_den, studentTFromS_def]
  have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqr_ne : Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - s ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hn1_pos hrem_pos)).ne'
  field_simp [hsqn_ne, hsqr_ne]

/-- Strict order equivalence `studentTFromS n t₁ ≤ studentTFromS n t₂ ↔ t₁ ≤ t₂` on `[0, √n)` for
`2 ≤ n`. -/
theorem studentTFromS_le_iff {n : ℕ} {t₁ t₂ : ℝ} (hn : 2 ≤ n)
    (ht1 : 0 ≤ t₁) (ht1n : t₁ < Real.sqrt n)
    (ht2 : 0 ≤ t₂) (ht2n : t₂ < Real.sqrt n) :
    studentTFromS n t₁ ≤ studentTFromS n t₂ ↔ t₁ ≤ t₂ := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a < Real.sqrt n → 0 ≤ b → b < Real.sqrt n →
      a ≤ b → studentTFromS n a ≤ studentTFromS n b := by
    intro a b ha _ hb hbn hab
    have hb2_lt : b ^ 2 < n := sq_lt_of_nonneg_lt_sqrt hb hbn
    have ha2_le : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hdiv_le : ((n : ℝ) - 1) / ((n : ℝ) - a ^ 2) ≤ ((n : ℝ) - 1) / ((n : ℝ) - b ^ 2) :=
      div_le_div_of_nonneg_left hn1_pos.le (by linarith) (by linarith)
    rw [studentTFromS_def, studentTFromS_def]
    exact mul_le_mul hab (Real.sqrt_le_sqrt hdiv_le) (Real.sqrt_nonneg _) hb
  constructor
  · intro hle
    by_contra hlt
    have hba : t₂ < t₁ := not_le.mp hlt
    have ht1_sq : t₁ ^ 2 < n := sq_lt_of_nonneg_lt_sqrt ht1 ht1n
    have ht2_sq : t₂ ^ 2 < t₁ ^ 2 := by nlinarith
    have hrem1 : 0 < (n : ℝ) - t₁ ^ 2 := by linarith
    have hrem2 : 0 < (n : ℝ) - t₂ ^ 2 := by linarith
    have hdiv_lt : ((n : ℝ) - 1) / ((n : ℝ) - t₂ ^ 2) < ((n : ℝ) - 1) / ((n : ℝ) - t₁ ^ 2) :=
      div_lt_div_of_pos_left hn1_pos hrem1 (by linarith)
    have hsq_lt : (studentTFromS n t₂) ^ 2 < (studentTFromS n t₁) ^ 2 := by
      rw [studentTFromS_def, studentTFromS_def, mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg hn1_pos.le hrem2.le),
        Real.sq_sqrt (div_nonneg hn1_pos.le hrem1.le)]
      nlinarith [sq_nonneg t₂, div_pos hn1_pos hrem2]
    have ht1_pos : 0 < studentTFromS n t₁ := by
      rw [studentTFromS_def]
      exact mul_pos (lt_of_le_of_lt ht2 hba) (Real.sqrt_pos.mpr (div_pos hn1_pos hrem1))
    nlinarith
  · exact hmono ht1 ht1n ht2 ht2n

/-- For `2 ≤ n` and any `t : ℝ`, `|√n * sFromStudentT n t| < √n`. -/
theorem abs_sqrt_mul_sFromStudentT_lt {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    |Real.sqrt n * sFromStudentT n t| < Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < (n - 1 : ℝ) + t ^ 2 := by positivity
  have habs_lt : |t| < Real.sqrt ((n - 1 : ℝ) + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have hdiv_lt : |t| / Real.sqrt ((n - 1 : ℝ) + t ^ 2) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr hden_pos)).mpr habs_lt
  rw [sFromStudentT_def, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg n),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_lt_of_lt_one_right (Real.sqrt_pos.mpr hn_pos) hdiv_lt

/-- Exact reverse inversion identity `studentTFromS n (√n * sFromStudentT n t) = t` for `2 ≤ n`
and any `t : ℝ`. -/
theorem studentTFromS_sFromStudentT {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    studentTFromS n (Real.sqrt n * sFromStudentT n t) = t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < (n - 1 : ℝ) + t ^ 2 := by positivity
  let s : ℝ := Real.sqrt n * sFromStudentT n t
  have hs_eq : s = Real.sqrt n * t / Real.sqrt ((n - 1 : ℝ) + t ^ 2) := by
    dsimp only [s]
    rw [sFromStudentT_def, mul_div_assoc']
  have hs_sq : s ^ 2 = (n : ℝ) * t ^ 2 / ((n - 1 : ℝ) + t ^ 2) := by
    rw [hs_eq, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hden_pos.le]
  have hn_sub : (n : ℝ) - s ^ 2 = (n : ℝ) * (n - 1 : ℝ) / ((n - 1 : ℝ) + t ^ 2) := by
    rw [hs_sq]
    field_simp [hden_pos.ne']
    ring
  have hdiv_eq : (n - 1 : ℝ) / ((n : ℝ) - s ^ 2) = ((n - 1 : ℝ) + t ^ 2) / (n : ℝ) := by
    rw [hn_sub]
    field_simp [hn_pos.ne', hn1_pos.ne', hden_pos.ne']
  have hsqrt_eq : Real.sqrt ((n - 1 : ℝ) / ((n : ℝ) - s ^ 2)) =
      Real.sqrt ((n - 1 : ℝ) + t ^ 2) / Real.sqrt n := by
    rw [hdiv_eq, Real.sqrt_div hden_pos.le]
  change s * Real.sqrt ((n - 1 : ℝ) / ((n : ℝ) - s ^ 2)) = t
  rw [hsqrt_eq, hs_eq]
  have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqd_ne : Real.sqrt ((n - 1 : ℝ) + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  field_simp [hsqn_ne, hsqd_ne]

private lemma abs_selfStandardisedSum_lt_sqrt {n : ℕ} (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hvar : (∑ i, x i) ^ 2 < (n : ℝ) * ∑ i, x i ^ 2) :
    |selfStandardisedSum x| < Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hB_pos : 0 < ∑ i, x i ^ 2 := by nlinarith [sq_nonneg (∑ i, x i)]
  have hs_sq : (selfStandardisedSum x) ^ 2 < n := by
    rw [selfStandardisedSum_def, div_pow, Real.sq_sqrt hB_pos.le]
    exact (div_lt_iff₀ hB_pos).mpr hvar
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hs_sq

/-- Strict order-transfer equivalence
`studentTFromS n s₀ < studentTStat x ↔ s₀ < selfStandardisedSum x` for `2 ≤ n`, non-constant
sample `x`, and `0 ≤ s₀ < √n`. -/
theorem studentTStat_gt_iff_selfStandardisedSum_gt {n : ℕ} (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hvar : (∑ i, x i) ^ 2 < (n : ℝ) * ∑ i, x i ^ 2)
    {s₀ : ℝ} (hs0_nn : 0 ≤ s₀) (hs0_lt : s₀ < Real.sqrt n) :
    studentTFromS n s₀ < studentTStat x ↔ s₀ < selfStandardisedSum x := by
  rw [studentTStat_eq_studentTFromS x]
  have hs_abs : |selfStandardisedSum x| < Real.sqrt n :=
    abs_selfStandardisedSum_lt_sqrt x hn hvar
  rcases le_or_gt 0 (selfStandardisedSum x) with hs_nn | hs_neg
  · have hs_lt : selfStandardisedSum x < Real.sqrt n := by
      rwa [abs_of_nonneg hs_nn] at hs_abs
    rw [← not_le, ← not_le]
    exact not_congr (studentTFromS_le_iff hn hs_nn hs_lt hs0_nn hs0_lt)
  · have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hs_sq : (selfStandardisedSum x) ^ 2 < n := by
      simpa [sq_abs] using sq_lt_of_nonneg_lt_sqrt (abs_nonneg _) hs_abs
    have ht_neg : studentTFromS n (selfStandardisedSum x) < 0 := by
      rw [studentTFromS_def]
      exact mul_neg_of_neg_of_pos hs_neg (Real.sqrt_pos.mpr (div_pos hn1_pos (by linarith)))
    have ht0_nn : 0 ≤ studentTFromS n s₀ := by
      rw [studentTFromS_def]
      exact mul_nonneg hs0_nn (Real.sqrt_nonneg _)
    exact iff_of_false (by linarith) (by linarith)

/-- Order-transfer equivalence
`studentTFromS n s₀ ≤ studentTStat x ↔ s₀ ≤ selfStandardisedSum x` for `2 ≤ n`, non-constant
sample `x`, and `0 ≤ s₀ < √n`. -/
theorem studentTStat_ge_iff_selfStandardisedSum_ge {n : ℕ} (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hvar : (∑ i, x i) ^ 2 < (n : ℝ) * ∑ i, x i ^ 2)
    {s₀ : ℝ} (hs0_nn : 0 ≤ s₀) (hs0_lt : s₀ < Real.sqrt n) :
    studentTFromS n s₀ ≤ studentTStat x ↔ s₀ ≤ selfStandardisedSum x := by
  rw [studentTStat_eq_studentTFromS x]
  have hs_abs : |selfStandardisedSum x| < Real.sqrt n :=
    abs_selfStandardisedSum_lt_sqrt x hn hvar
  rcases le_or_gt 0 (selfStandardisedSum x) with hs_nn | hs_neg
  · have hs_lt : selfStandardisedSum x < Real.sqrt n := by
      rwa [abs_of_nonneg hs_nn] at hs_abs
    exact studentTFromS_le_iff hn hs0_nn hs0_lt hs_nn hs_lt
  · have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hs_sq : (selfStandardisedSum x) ^ 2 < n := by
      simpa [sq_abs] using sq_lt_of_nonneg_lt_sqrt (abs_nonneg _) hs_abs
    have ht_neg : studentTFromS n (selfStandardisedSum x) < 0 := by
      rw [studentTFromS_def]
      exact mul_neg_of_neg_of_pos hs_neg (Real.sqrt_pos.mpr (div_pos hn1_pos (by linarith)))
    have ht0_nn : 0 ≤ studentTFromS n s₀ := by
      rw [studentTFromS_def]
      exact mul_nonneg hs0_nn (Real.sqrt_nonneg _)
    exact iff_of_false (by linarith) (by linarith)

/-- When `P {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} = 0` (the continuous / atomless
threshold case in Section 3 of `arXiv:2508.13226v4`), the strict, mid-, and non-strict upper-tail
probabilities on `(Ω, P)` coincide. -/
theorem midTail_eq_strictTail_of_atomless {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (ε : Fin n → Ω → ℝ) (t : ℝ)
    (hatom : P {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} = 0) :
    P.real {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} +
        (1 / 2 : ℝ) * P.real {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} =
      P.real {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} ∧
      P.real {ω | t ≤ weightedRademacherSum w (fun i ↦ ε i ω)} =
        P.real {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} := by
  have hatom_real : P.real {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} = 0 := by
    simp [Measure.real, hatom]
  have hunion : {ω | t ≤ weightedRademacherSum w (fun i ↦ ε i ω)} =
      {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} ∪
        {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} := by
    ext ω
    simp [le_iff_lt_or_eq, eq_comm]
  refine ⟨by rw [hatom_real]; ring, ?_⟩
  rw [hunion, Measure.real, Measure.real]
  congr 1
  refine le_antisymm ?_ (measure_mono Set.subset_union_left)
  exact (measure_union_le _ _).trans (by simp [hatom])

/-- Non-degenerate `n = 2` joint-hypothesis witness for the Student `T`-statistic algebraic
conversion and independent symmetric Rademacher sum hypotheses (Section 3 of
`arXiv:2508.13226v4`). -/
theorem studentT_dim2_joint_witness :
    let x : Fin 2 → ℝ := ![3, 1]
    let X : Fin 2 → (Fin 2 → Bool) → ℝ :=
      fun i b ↦ rademacherSign (b i) * (if i = 0 then 3 else 1)
    2 ≤ (2 : ℕ) ∧
      (∑ i : Fin 2, x i) ^ 2 < (2 : ℝ) * ∑ i : Fin 2, x i ^ 2 ∧
      IsUnitNonnegWeight (normMagWeights x) ∧
      studentTStat x = studentTFromS 2 (selfStandardisedSum x) ∧
      Real.sqrt 2 * sFromStudentT 2 (studentTStat x) = selfStandardisedSum x ∧
      0 < studentTStat x ∧
      iIndepFun X (uniformBoolCubeMeasure (Fin 2)) ∧
      (∀ i, AEMeasurable (X i) (uniformBoolCubeMeasure (Fin 2))) ∧
      (∀ i, ((uniformBoolCubeMeasure (Fin 2)).map (X i)).IsNegInvariant) ∧
      (∀ᵐ b ∂uniformBoolCubeMeasure (Fin 2), ∃ i, X i b ≠ 0) := by
  intro x X
  have hvar : (∑ i : Fin 2, x i) ^ 2 < (2 : ℝ) * ∑ i : Fin 2, x i ^ 2 := by
    simp only [x, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hunit : IsUnitNonnegWeight (normMagWeights x) :=
    isUnitNonnegWeight_normMagWeights ⟨0, by simp [x]⟩
  have ht_eq : studentTStat x = studentTFromS 2 (selfStandardisedSum x) :=
    studentTStat_eq_studentTFromS x
  have hs_inv : Real.sqrt 2 * sFromStudentT 2 (studentTStat x) = selfStandardisedSum x := by
    rw [ht_eq]
    exact sFromStudentT_studentTFromS le_rfl (abs_selfStandardisedSum_lt_sqrt x le_rfl hvar)
  have ht_pos : 0 < studentTStat x := by
    have hs_pos : 0 < selfStandardisedSum x := by
      rw [selfStandardisedSum_def]
      simp only [x, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      positivity
    have h0_eq : studentTFromS 2 0 = 0 := by simp [studentTFromS_def]
    rw [← h0_eq]
    exact (studentTStat_gt_iff_selfStandardisedSum_gt x le_rfl hvar le_rfl
      (Real.sqrt_pos.mpr (by norm_num))).mpr hs_pos
  have hind : iIndepFun X (uniformBoolCubeMeasure (Fin 2)) :=
    Kernel.iIndepFun.comp (iIndepFun_eval_uniformBoolCubeMeasure (Fin 2))
      (fun i z ↦ rademacherSign z * (if i = 0 then (3 : ℝ) else 1))
      fun _ ↦ Measurable.of_discrete.mul measurable_const
  have hmeas : ∀ i, AEMeasurable (X i) (uniformBoolCubeMeasure (Fin 2)) := fun i ↦
    ((Measurable.of_discrete.comp (measurable_pi_apply i)).mul measurable_const).aemeasurable
  have hsymm : ∀ i, ((uniformBoolCubeMeasure (Fin 2)).map (X i)).IsNegInvariant := by
    intro i
    refine ⟨Measure.ext fun s hs ↦ ?_⟩
    have hXi_meas : Measurable (X i) :=
      (Measurable.of_discrete.comp (measurable_pi_apply i)).mul measurable_const
    rw [Measure.neg_apply, Measure.map_apply hXi_meas hs.neg, Measure.map_apply hXi_meas hs]
    let flip : (Fin 2 → Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun b j ↦ !b j
        invFun := fun b j ↦ !b j
        left_inv := fun b ↦ by ext j; simp
        right_inv := fun b ↦ by ext j; simp }
    have hflip_X : ∀ b : Fin 2 → Bool, X i (flip b) = -X i b := by
      intro b
      by_cases hi : i = 0 <;> simp [X, flip, hi, rademacherSign_not]
    have hpre : X i ⁻¹' (-s) = flip '' (X i ⁻¹' s) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_neg, Set.mem_image]
      constructor
      · intro hb
        refine ⟨flip b, ?_, flip.right_inv b⟩
        simpa [hflip_X] using hb
      · rintro ⟨b', hb', rfl⟩
        simpa [hflip_X] using hb'
    rw [uniformBoolCubeMeasure_apply, uniformBoolCubeMeasure_apply, hpre,
      Set.ncard_image_of_injective _ flip.injective]
  have hnonzero : ∀ᵐ b ∂uniformBoolCubeMeasure (Fin 2), ∃ i, X i b ≠ 0 := by
    refine Filter.Eventually.of_forall fun b ↦ ⟨0, ?_⟩
    simp only [X, ↓reduceIte, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, or_false]
    cases b 0 <;> simp
  exact ⟨le_rfl, hvar, hunit, ht_eq, hs_inv, ht_pos, hind, hmeas, hsymm, hnonzero⟩

end StudentTStatistic

end Papers.arxiv_2508_13226
