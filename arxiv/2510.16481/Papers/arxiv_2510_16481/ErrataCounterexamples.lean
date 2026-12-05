module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Saraf, Narmada Varadarajan,
   "Integer points in dilates of polytopes", arXiv:2510.16481, https://arxiv.org/abs/2510.16481v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16481.HadamardPolytope
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.PointProcess.SimplexUniform
public import TauCeti.Probability.Distributions.Uniform.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Errata Counterexamples and Continuous-Cube Packing Upper Bound

Formalization of the volume-packing upper bound on integer points in dilates of the Hadamard
polytope and verified counterexamples to two errata in `arXiv:2510.16481`
(`main.tex`, lines 200–211 and 386–443):

1. **Continuous-cube Hoeffding and Hadamard volume-packing upper bound**:
   Assigning to each lattice point `x ∈ hadamardProjIntPoints m d` its shifted unit half-open box
   `x + [-1/2, 1/2)^{2^m - 1}` produces pairwise disjoint unit cubes. Using
   `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le` on the uniform
   cube measure, at least half of each box's volume lies inside `(d + t) • P_0` for
   `t = √(2^m log 2^{m+1})`. Lifting `[d + t, d + t + 1] × ((d + t) • P_0)` to `ℝ^{2^m}` via
   `liftWithCoordZero`, transforming by `(hadamardOrthonormalBasis m).repr`, and packing into
   `ProbabilityTheory.closedSimplex` yields `hadamardIntCard_upper_bound`.
2. **Asymptotic and concrete counterexamples to Case 3b (`main.tex`, line 208)**:
   For every `ε ∈ (0, 1/2)` and all sufficiently large `m`
   (`erratum_case3b_asymptotic_counterexample`), and explicitly for `(m, d, ε) = (18, 1048576, 2/5)`
   (`erratum_case3b_concrete_counterexample`), there exists `d` satisfying both the `logb 2` and
   `log` range hypotheses of Case 3b while strictly violating the claimed lower bound
   `(d ^ (2 * ε) / 4) ^ (2 ^ m)`.
3. **Concrete counterexample to the missing-square Hoeffding step (`main.tex`, lines 400, 404)**:
   At `m = 4` (`n = 16`), `c = 4`, `D = 15`, `d = 40`, and `v = hadamardProjVertex 4 0`, every
   standing and local assumption (`1 ≤ D ≤ d`, `(log n)^(3/2) ≤ d < n log n`, and
   `2 c D ≤ d^2 / (2 log n)`) holds while the uniform product law on
   `S → ([-15, 15] ∩ ℤ) \ {0}` assigns tail probability `≥ 1 / 1296`, strictly exceeding both
   `2 * exp (-40^2 / (2 * 4 * 15))` and `2 * 2^4 * exp (-40^2 / (2 * 4 * 15))`
   (`erratum_hoeffding_missing_square_counterexample`).

## Main declarations

- `Papers.arxiv_2510_16481.hadamardIntCard_upper_bound`
- `Papers.arxiv_2510_16481.erratum_case3b_asymptotic_counterexample`
- `Papers.arxiv_2510_16481.erratum_case3b_concrete_counterexample`
- `Papers.arxiv_2510_16481.erratum_hoeffding_missing_square_counterexample`
- `Papers.arxiv_2510_16481.erratum_hoeffding_missing_square_counterexample_ambient`

## Source correspondence

- `main.tex`, lines 200–211 (`\label{thm1}`, Case 3b) and lines
  386–443 (Hoeffding inequality and Case 3b proof).

## Formalization Notes

1. `main.tex`, line 400: Hoeffding's inequality for independent coordinates in `[-D, D] \ {0}` has
   exponent `-d^2 / (2 c D^2)` rather than `-d^2 / (2 c D)` (missing square on `D`).
2. `main.tex`, lines 208 and 425–441 (Case 3b): the claimed lower bound `(d^{2ε} / 4)^n` fails for
   `(n log n)^{1/2 + ε} ≤ d < n log n` (both asymptotically for every `0 < ε < 1/2` and concretely
   at `m = 18, d = 1048576, ε = 2/5`), because `hadamardIntCard m d` is bounded above by
   `2 * (e * (d + √(n log(2n)) + 1) / √n)^n`.
-/

@[expose] public section

namespace Papers.arxiv_2510_16481

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Pointwise InnerProductSpace ENNReal

/-! ### Continuous-cube Hoeffding and Hadamard volume-packing upper bound -/

section VolumePackingUpperBound

private noncomputable def unitCube (m : ℕ) : Set (PuncturedF2 m → ℝ) :=
  Set.pi Set.univ fun _ : PuncturedF2 m ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)

private noncomputable def shiftedBox (m : ℕ) (x : EuclideanSpace ℝ (PuncturedF2 m)) :
    Set (PuncturedF2 m → ℝ) :=
  (fun a ↦ x a) +ᵥ unitCube m

private lemma measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma measurableSet_shiftedBox (m : ℕ) (x : EuclideanSpace ℝ (PuncturedF2 m)) :
    MeasurableSet (shiftedBox m x) := by
  change MeasurableSet ((fun y : PuncturedF2 m → ℝ ↦ (fun a ↦ x a) + y) '' unitCube m)
  rw [Set.image_add_left]
  exact (measurable_const_add (-(fun a ↦ x a))) (measurableSet_unitCube m)

private lemma pairwiseDisjoint_shiftedBox (m d : ℕ) :
    (hadamardProjIntPoints m d).PairwiseDisjoint (shiftedBox m) := by
  intro x₁ hx₁ x₂ hx₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro u ⟨y₁, hy₁, hy₁_eq⟩ ⟨y₂, hy₂, hy₂_eq⟩
  apply hne
  ext a
  have hu₁ : x₁ a + y₁ a = u a := congrFun hy₁_eq a
  have hu₂ : x₂ a + y₂ a = u a := congrFun hy₂_eq a
  have hy₁a : -1 / 2 ≤ y₁ a ∧ y₁ a < 1 / 2 := hy₁ a (Set.mem_univ a)
  have hy₂a : -1 / 2 ≤ y₂ a ∧ y₂ a < 1 / 2 := hy₂ a (Set.mem_univ a)
  have hlt : |x₁ a - x₂ a| < 1 := by
    rw [show x₁ a - x₂ a = y₂ a - y₁ a by linarith, abs_lt]
    constructor <;> linarith
  obtain ⟨k₁, hk₁⟩ := (mem_hadamardProjIntPoints_iff.mp hx₁).2 a
  obtain ⟨k₂, hk₂⟩ := (mem_hadamardProjIntPoints_iff.mp hx₂).2 a
  rw [hk₁, hk₂] at hlt ⊢
  have hk_lt : |(k₁ - k₂ : ℤ)| < 1 := by exact_mod_cast hlt
  rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp hk_lt)]

private noncomputable def clampHalf (u : ℝ) : ℝ := max (-1 / 2 : ℝ) (min (1 / 2) u)

private lemma continuous_clampHalf : Continuous clampHalf :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampHalf_mem_Icc (u : ℝ) : clampHalf u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampHalf_eq_of_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)) :
    clampHalf u = u := by
  rw [clampHalf, min_eq_right hu.2.le, max_eq_right hu.1]

private noncomputable def cubeProbMeasure (m : ℕ) : Measure (PuncturedF2 m → ℝ) :=
  Measure.pi fun _ : PuncturedF2 m ↦ volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))

private lemma isProbabilityMeasure_cubeFactor :
    IsProbabilityMeasure (volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

private lemma isProbabilityMeasure_cubeProbMeasure (m : ℕ) :
    IsProbabilityMeasure (cubeProbMeasure m) := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) :=
    isProbabilityMeasure_cubeFactor
  exact Measure.pi.instIsProbabilityMeasure _

private lemma cubeProbMeasure_eq_volume_restrict (m : ℕ) :
    cubeProbMeasure m = volume.restrict (unitCube m) := by
  rw [cubeProbMeasure, unitCube, ← Measure.restrict_pi_pi]
  rfl

private lemma integral_clampHalf_eq_zero :
    ∫ u : ℝ, clampHalf u ∂(volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) = 0 := by
  have hcongr :
      ∫ u : ℝ, clampHalf u ∂(volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) =
        ∫ u : ℝ, u ∂(volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) :=
    setIntegral_congr_fun measurableSet_Ico fun _ hu ↦ clampHalf_eq_of_mem_Ico hu
  rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  simp [integral_id]
  norm_num

private lemma card_puncturedF2 (m : ℕ) : Fintype.card (PuncturedF2 m) = 2 ^ m - 1 := by
  have hcompl := Fintype.card_subtype_compl (fun a : Fin m → ZMod 2 ↦ a ≠ 0)
  have hzero : Fintype.card {a : Fin m → ZMod 2 // ¬(a ≠ 0)} = 1 := by
    have e : {a : Fin m → ZMod 2 // ¬(a ≠ 0)} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨0, not_not.mpr rfl⟩,
        fun ⟨_, ha⟩ ↦ Subtype.ext (not_not.mp ha).symm, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_unit]
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  have hle : Fintype.card {a : Fin m → ZMod 2 // a ≠ 0} ≤ 2 ^ m := by
    rw [← hcard]; exact Fintype.card_subtype_le _
  rw [hzero, hcard] at hcompl
  change Fintype.card {a : Fin m → ZMod 2 // a ≠ 0} = 2 ^ m - 1
  omega

private lemma volume_box_inter_polytope_ge {m d : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (PuncturedF2 m)} (hx : x ∈ hadamardProjIntPoints m d) :
    ENNReal.ofReal (1 / 2) ≤
      volume (shiftedBox m x ∩
        WithLp.ofLp '' (((d : ℝ) + Real.sqrt ((2 ^ m : ℝ) * Real.log (2 ^ (m + 1)))) •
          hadamardProjPolytope m)) := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) :=
    isProbabilityMeasure_cubeFactor
  let _ : IsProbabilityMeasure (cubeProbMeasure m) := isProbabilityMeasure_cubeProbMeasure m
  let μ : PuncturedF2 m → Measure ℝ := fun _ ↦ volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))
  let t : ℝ := Real.sqrt ((2 ^ m : ℝ) * Real.log (2 ^ (m + 1)))
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  let g : (Fin m → ZMod 2) → (PuncturedF2 m → ℝ) → ℝ :=
    fun c y ↦ ∑ a : PuncturedF2 m, hadamardProjVertex m c a * clampHalf (y a)
  have hg_meas : ∀ c, Measurable (g c) := fun c ↦
    Finset.measurable_sum _ fun a _ ↦
      measurable_const.mul (continuous_clampHalf.measurable.comp (measurable_pi_apply a))
  have hg_bd : ∀ c, HasBoundedDifferences (g c) (fun _ : PuncturedF2 m ↦ (1 : ℝ)) := fun c ↦ by
    refine hasBoundedDifferences_sum_coord
      (g := fun a : PuncturedF2 m ↦ fun y : ℝ ↦ hadamardProjVertex m c a * clampHalf y)
      fun a y y' ↦ ?_
    rw [← mul_sub, abs_mul, hadamardProjVertex_apply, abs_hadamardEntry, one_mul]
    have hy := clampHalf_mem_Icc y
    have hy' := clampHalf_mem_Icc y'
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
  have hg_int : ∀ c, ∫ y, g c y ∂Measure.pi μ = 0 := fun c ↦ by
    have hterm_int : ∀ a : PuncturedF2 m,
        Integrable (fun y : PuncturedF2 m → ℝ ↦ hadamardProjVertex m c a * clampHalf (y a))
          (Measure.pi μ) := fun a ↦ by
      refine (integrable_const (1 / 2 : ℝ)).mono'
        ((measurable_const.mul
          (continuous_clampHalf.measurable.comp (measurable_pi_apply a))).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, hadamardProjVertex_apply, abs_hadamardEntry, one_mul]
      have hy := clampHalf_mem_Icc (y a)
      exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hsum : ∫ y, g c y ∂Measure.pi μ =
        ∑ a : PuncturedF2 m,
          ∫ y : PuncturedF2 m → ℝ, hadamardProjVertex m c a * clampHalf (y a) ∂Measure.pi μ :=
      integral_finsetSum _ fun a _ ↦ hterm_int a
    rw [hsum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_const_mul]
    have hcomp : ∫ y : PuncturedF2 m → ℝ, clampHalf (y a) ∂Measure.pi μ =
        ∫ u : ℝ, clampHalf u ∂μ a := by
      rw [← (measurePreserving_eval μ a).map_eq,
        integral_map (measurable_pi_apply a).aemeasurable continuous_clampHalf.aestronglyMeasurable]
    rw [hcomp, integral_clampHalf_eq_zero, mul_zero]
  have htail : ∀ c, (Measure.pi μ).real {y | g c y < -t} ≤ (2 ^ (m + 1) : ℝ)⁻¹ := fun c ↦ by
    have hsub : {y : PuncturedF2 m → ℝ | g c y < -t} ⊆
        {y | g c y - ∫ z, g c z ∂Measure.pi μ ≤ -t} := fun y hy ↦ by
      rw [Set.mem_ofPred_eq] at hy ⊢; rw [hg_int c, sub_zero]; exact hy.le
    refine (measureReal_mono hsub).trans ?_
    refine ((hg_bd c).measureReal_sub_integral_le_neg_le μ (hg_meas c) ht_nonneg).trans ?_
    have hcard_pos : (0 : ℝ) < (2 ^ m : ℝ) - 1 := by
      have h2m : (2 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
      linarith
    have hsum_sq : (∑ _ : PuncturedF2 m, (1 : ℝ) ^ 2) = (2 ^ m : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_puncturedF2, nsmul_eq_mul, one_pow, mul_one,
        Nat.cast_sub (Nat.one_le_pow m 2 (by norm_num))]
      simp
    have hlog_nn : 0 ≤ Real.log (2 ^ (m + 1)) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (m + 1) 2 (by norm_num))
    have ht_sq : t ^ 2 = (2 ^ m : ℝ) * Real.log (2 ^ (m + 1)) := by
      dsimp only [t]; exact Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)
    have hexp_le : -2 * t ^ 2 / (∑ _ : PuncturedF2 m, (1 : ℝ) ^ 2) ≤ -Real.log (2 ^ (m + 1)) := by
      rw [hsum_sq, ht_sq]
      have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have h1 : 2 * ((2 ^ m : ℝ) * Real.log (2 ^ (m + 1))) / (2 ^ m : ℝ) ≤
          2 * ((2 ^ m : ℝ) * Real.log (2 ^ (m + 1))) / ((2 ^ m : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by positivity) hcard_pos (by linarith)
      have h2 : 2 * ((2 ^ m : ℝ) * Real.log (2 ^ (m + 1))) / (2 ^ m : ℝ) =
          2 * Real.log (2 ^ (m + 1)) := by field_simp [h2m_pos.ne']
      rw [neg_mul, neg_div]
      linarith [h1, h2, hlog_nn]
    calc Real.exp (-2 * t ^ 2 / ∑ _ : PuncturedF2 m, (1 : ℝ) ^ 2)
        ≤ Real.exp (-Real.log (2 ^ (m + 1))) := Real.exp_le_exp.mpr hexp_le
      _ = (2 ^ (m + 1) : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  let bad : Set (PuncturedF2 m → ℝ) := ⋃ c : Fin m → ZMod 2, {y | g c y < -t}
  have hbad_meas : MeasurableSet bad :=
    MeasurableSet.iUnion fun c ↦ measurableSet_lt (hg_meas c) measurable_const
  have hbad : (Measure.pi μ).real bad ≤ 1 / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ c : Fin m → ZMod 2, (Measure.pi μ).real {y | g c y < -t}
        ≤ ∑ _ : Fin m → ZMod 2, (2 ^ (m + 1) : ℝ)⁻¹ := Finset.sum_le_sum fun c _ ↦ htail c
      _ = (2 ^ m : ℝ) * (2 ^ (m + 1) : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin m → ZMod 2) = 2 ^ m by
            simp [ZMod.card], nsmul_eq_mul]
          norm_cast
      _ = 1 / 2 := by
          rw [pow_succ]; have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
          field_simp [h2m_pos.ne']
  have hgood_real : 1 / 2 ≤ (Measure.pi μ).real badᶜ := by
    rw [probReal_compl_eq_one_sub hbad_meas]; linarith
  have hgood_enn : ENNReal.ofReal (1 / 2) ≤ (Measure.pi μ) badᶜ := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hgood_real
  have hgood_eq : badᶜ = {y : PuncturedF2 m → ℝ | ∀ c : Fin m → ZMod 2, -t ≤ g c y} := by
    ext y; simp [bad]
  rw [hgood_eq] at hgood_enn
  change ENNReal.ofReal (1 / 2) ≤
    (cubeProbMeasure m) {y : PuncturedF2 m → ℝ | ∀ c : Fin m → ZMod 2, -t ≤ g c y} at hgood_enn
  have hgood_meas : MeasurableSet {y : PuncturedF2 m → ℝ | ∀ c : Fin m → ZMod 2, -t ≤ g c y} := by
    rw [show {y : PuncturedF2 m → ℝ | ∀ c : Fin m → ZMod 2, -t ≤ g c y} =
        ⋂ c : Fin m → ZMod 2, {y | -t ≤ g c y} by ext y; simp]
    exact MeasurableSet.iInter fun c ↦ measurableSet_le measurable_const (hg_meas c)
  rw [cubeProbMeasure_eq_volume_restrict, Measure.restrict_apply' (measurableSet_unitCube m)]
    at hgood_enn
  have hsub_box :
      {y : PuncturedF2 m → ℝ | ∀ c : Fin m → ZMod 2, -t ≤ g c y} ∩ unitCube m ⊆
        (fun y : PuncturedF2 m → ℝ ↦ (fun a ↦ x a) + y) ⁻¹'
          (shiftedBox m x ∩ WithLp.ofLp '' (((d : ℝ) + t) • hadamardProjPolytope m)) := by
    rintro y ⟨hy_g, hy_cube⟩
    refine ⟨⟨y, hy_cube, rfl⟩, ⟨x + WithLp.toLp 2 y, ?_, by ext a; simp⟩⟩
    rw [mem_smul_hadamardProjPolytope_iff (add_nonneg (Nat.cast_nonneg d) ht_nonneg)]
    intro c
    have hxc : -(d : ℝ) ≤ ⟪x, hadamardProjVertex m c⟫_ℝ :=
      (mem_smul_hadamardProjPolytope_iff (Nat.cast_nonneg d)).mp
        (mem_hadamardProjIntPoints_iff.mp hx).1 c
    have hyc : ⟪WithLp.toLp 2 y, hadamardProjVertex m c⟫_ℝ = g c y := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, g]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [clampHalf_eq_of_mem_Ico (hy_cube a (Set.mem_univ a)), mul_comm]
    rw [inner_add_left, hyc]
    linarith [hy_g c]
  exact hgood_enn.trans ((volume.mono hsub_box).trans_eq (measure_preimage_add volume _ _))

private lemma inner_liftWithCoordZero_hadamardCol (m : ℕ) (r : ℝ)
    (x : EuclideanSpace ℝ (PuncturedF2 m)) (c : Fin m → ZMod 2) :
    ⟪liftWithCoordZero m r x, hadamardCol m c⟫_ℝ = r + ⟪x, hadamardProjVertex m c⟫_ℝ := by
  have hsplit : (∑ a : Fin m → ZMod 2, hadamardCol m c a * liftWithCoordZero m r x a) =
      hadamardCol m c 0 * liftWithCoordZero m r x 0 +
        ∑ a : PuncturedF2 m, hadamardCol m c a.1 * liftWithCoordZero m r x a.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m → ZMod 2))]
    congr 1
    refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, Subtype.eta a a.2⟩)
      (fun _ _ ↦ rfl)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hsplit, hadamardCol_apply_zero, liftWithCoordZero_apply_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [liftWithCoordZero_apply_subtype, hadamardProjVertex_apply, hadamardCol_apply]

private noncomputable def liftCoordEquiv (m : ℕ) :
    ℝ × EuclideanSpace ℝ (PuncturedF2 m) ≃ᵐ EuclideanSpace ℝ (Fin m → ZMod 2) :=
  (MeasurableEquiv.refl ℝ |>.prodCongr (MeasurableEquiv.toLp 2 (PuncturedF2 m → ℝ)).symm).trans <|
    ((MeasurableEquiv.funUnique {a : Fin m → ZMod 2 // a = 0} ℝ).symm.prodCongr
      (MeasurableEquiv.refl (PuncturedF2 m → ℝ))).trans <|
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m → ZMod 2 ↦ ℝ)
        (fun a ↦ a = 0)).symm.trans <|
        MeasurableEquiv.toLp 2 ((Fin m → ZMod 2) → ℝ)

private lemma liftCoordEquiv_apply (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (PuncturedF2 m)) :
    liftCoordEquiv m (r, x) = liftWithCoordZero m r x := by
  ext a
  simp only [liftCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
    MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, liftWithCoordZero_apply]
  split_ifs <;> rfl

private lemma measurePreserving_liftCoordEquiv (m : ℕ) :
    MeasurePreserving (liftCoordEquiv m) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.refl ℝ |>.prodCongr (MeasurableEquiv.toLp 2 (PuncturedF2 m → ℝ)).symm)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (μ := volume)).prod (PiLp.volume_preserving_ofLp (PuncturedF2 m))
  have h2 : MeasurePreserving
      ((MeasurableEquiv.funUnique {a : Fin m → ZMod 2 // a = 0} ℝ).symm.prodCongr
        (MeasurableEquiv.refl (PuncturedF2 m → ℝ))) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (volume_preserving_funUnique {a : Fin m → ZMod 2 // a = 0} ℝ).symm.prod
      (MeasurePreserving.id (μ := volume))
  have h3 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m → ZMod 2 ↦ ℝ) (fun a ↦ a = 0)).symm
      volume volume := by
    convert (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m → ZMod 2 ↦ ℝ)
      (fun a ↦ a = 0)).symm
  exact (PiLp.volume_preserving_toLp (Fin m → ZMod 2)).comp (h3.comp (h2.comp h1))

private lemma volume_smul_hadamardProjPolytope_le {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (WithLp.ofLp '' (R • hadamardProjPolytope m)) ≤
      ENNReal.ofReal
        (((2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1)) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ)) := by
  let K : Set (EuclideanSpace ℝ (PuncturedF2 m)) := R • hadamardProjPolytope m
  have hK_cpt : IsCompact K := by
    have hP_cpt : IsCompact (hadamardProjPolytope m) := by
      rw [hadamardProjPolytope_def]
      exact (isCompact_hadamardPolytope m).image (projZero m).continuous_of_finiteDimensional
    exact hP_cpt.smul R
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hofLp : volume (WithLp.ofLp '' K) = volume K := by
    have himg : WithLp.ofLp '' K = (WithLp.toLp 2 (V := PuncturedF2 m → ℝ)) ⁻¹' K := by
      ext y
      exact ⟨fun ⟨z, hz, hy⟩ ↦ by subst hy; exact hz, fun hy ↦ ⟨WithLp.toLp 2 y, hy, rfl⟩⟩
    rw [himg, (PiLp.volume_preserving_toLp (PuncturedF2 m)).measure_preimage
      hK_meas.nullMeasurableSet]
  let I : Set ℝ := Set.Icc R (R + 1)
  have hIK : volume (I ×ˢ K) = volume K := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  let Φ : ℝ × EuclideanSpace ℝ (PuncturedF2 m) ≃ᵐ (Fin (2 ^ m) → ℝ) :=
    (liftCoordEquiv m).trans <|
      (hadamardOrthonormalBasis m).measurableEquiv.trans <|
        (MeasurableEquiv.toLp 2 ((Fin m → ZMod 2) → ℝ)).symm.trans <|
          MeasurableEquiv.piCongrLeft (fun _ : Fin (2 ^ m) ↦ ℝ) (coordEquivFin m)
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    refine (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (coordEquivFin m)).comp ?_
    refine (PiLp.volume_preserving_ofLp (Fin m → ZMod 2)).comp ?_
    exact (hadamardOrthonormalBasis m).measurePreserving_repr.comp
      (measurePreserving_liftCoordEquiv m)
  have hΦ_img : volume (I ×ˢ K) = volume (Φ '' (I ×ˢ K)) := by
    have hpre : Φ ⁻¹' (Φ '' (I ×ˢ K)) = I ×ˢ K := Φ.injective.preimage_image _
    have himg_meas : MeasurableSet (Φ '' (I ×ˢ K)) :=
      Φ.measurableSet_image.mpr (measurableSet_Icc.prod hK_meas)
    rw [← hΦ_mp.measure_preimage himg_meas.nullMeasurableSet, hpre]
  let s : ℝ := (2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1)
  have hsub : Φ '' (I ×ˢ K) ⊆ closedSimplex (2 ^ m) s := by
    rintro _ ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
    have hr_le : R ≤ r ∧ r ≤ R + 1 := hr
    let v : EuclideanSpace ℝ (Fin m → ZMod 2) := liftWithCoordZero m r z
    have hrepr : ∀ c : Fin m → ZMod 2,
        (hadamardOrthonormalBasis m).repr v c =
          (2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) * (r + ⟪z, hadamardProjVertex m c⟫_ℝ) := fun c ↦ by
      rw [OrthonormalBasis.repr_apply_apply, hadamardOrthonormalBasis_apply, inner_smul_left,
        RCLike.conj_to_real, real_inner_comm, inner_liftWithCoordZero_hadamardCol]
    have hcoord_nn : ∀ c : Fin m → ZMod 2,
        0 ≤ (hadamardOrthonormalBasis m).repr v c := fun c ↦ by
      rw [hrepr c]
      exact mul_nonneg (by positivity)
        (by linarith [hr_le.1, (mem_smul_hadamardProjPolytope_iff hR).mp hz c])
    have hcoeff : ∀ c : Fin m → ZMod 2,
        (hadamardOrthonormalBasis m).repr v c =
          (2 ^ m : ℝ) ^ (1 / 2 : ℝ) * vertexCoeff m v c := fun c ↦ by
      rw [OrthonormalBasis.repr_apply_apply, hadamardOrthonormalBasis_apply, inner_smul_left,
        RCLike.conj_to_real, real_inner_comm, vertexCoeff_def]
      have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      calc (2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) * ⟪v, hadamardCol m c⟫_ℝ
          = ((2 ^ m : ℝ) ^ (-(1 / 2 : ℝ)) * (2 ^ m : ℝ)) *
              (⟪v, hadamardCol m c⟫_ℝ / (2 ^ m : ℝ)) := by field_simp [h2m.ne']
        _ = (2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (⟪v, hadamardCol m c⟫_ℝ / (2 ^ m : ℝ)) := by
            congr 1; conv_lhs => rhs; rw [← Real.rpow_one (2 ^ m : ℝ)]
            rw [← Real.rpow_add h2m]; norm_num
    have hsum_repr : ∑ c : Fin m → ZMod 2, (hadamardOrthonormalBasis m).repr v c ≤ s := by
      simp_rw [hcoeff]
      rw [← Finset.mul_sum, sum_vertexCoeff_eq_apply_zero, liftWithCoordZero_apply_zero]
      exact mul_le_mul_of_nonneg_left hr_le.2 (by positivity)
    rw [mem_closedSimplex_iff]
    have heval : ∀ j : Fin (2 ^ m),
        Φ (r, z) j = (hadamardOrthonormalBasis m).repr v ((coordEquivFin m).symm j) := fun j ↦ by
      simp only [Φ, MeasurableEquiv.trans_apply, liftCoordEquiv_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
        MeasurableEquiv.coe_toLp_symm]
      rfl
    constructor
    · intro j; rw [heval j]; exact hcoord_nn _
    · simp_rw [heval]
      rw [(coordEquivFin m).symm.sum_comp fun c ↦ (hadamardOrthonormalBasis m).repr v c]
      exact hsum_repr
  rw [hofLp, ← hIK, hΦ_img]
  exact (volume.mono hsub).trans_eq (volume_closedSimplex (by positivity))

/-- Continuous-cube Hoeffding and Hadamard volume-packing upper bound on the number of integer
points in `d • hadamardPolytope m`: for every `m ≥ 1` and `d : ℕ`,
`(hadamardIntCard m d : ℝ) ≤ 2 * (e * (d + √(2^m log(2^{m+1})) + 1) / (2^m)^{1/2})^{2^m}`. -/
theorem hadamardIntCard_upper_bound {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    (hadamardIntCard m d : ℝ) ≤
      2 * (Real.exp 1 *
        ((d : ℝ) + Real.sqrt ((2 ^ m : ℝ) * Real.log (2 ^ (m + 1))) + 1) /
          (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 ^ m) := by
  let t : ℝ := Real.sqrt ((2 ^ m : ℝ) * Real.log (2 ^ (m + 1)))
  let R : ℝ := (d : ℝ) + t
  have hR_nn : 0 ≤ R := add_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _)
  let S : Finset (EuclideanSpace ℝ (PuncturedF2 m)) := (finite_hadamardProjIntPoints m d).toFinset
  let A : Set (PuncturedF2 m → ℝ) := WithLp.ofLp '' (R • hadamardProjPolytope m)
  have hdisj : (S : Set (EuclideanSpace ℝ (PuncturedF2 m))).PairwiseDisjoint
      fun x ↦ shiftedBox m x ∩ A := by
    intro x₁ hx₁ x₂ hx₂ hne
    exact (pairwiseDisjoint_shiftedBox m d ((Set.Finite.mem_toFinset _).mp hx₁)
      ((Set.Finite.mem_toFinset _).mp hx₂) hne).mono Set.inter_subset_left Set.inter_subset_left
  have hA_meas : MeasurableSet A := by
    have hP_cpt : IsCompact (hadamardProjPolytope m) := by
      rw [hadamardProjPolytope_def]
      exact (isCompact_hadamardPolytope m).image (projZero m).continuous_of_finiteDimensional
    exact ((hP_cpt.smul R).image
      (PiLp.continuous_ofLp (p := 2) (β := fun _ : PuncturedF2 m ↦ ℝ))).isClosed.measurableSet
  have hpack : (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ volume A := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _ ∈ S, ENNReal.ofReal (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, volume (shiftedBox m x ∩ A) :=
          Finset.sum_le_sum fun x hx ↦
            volume_box_inter_polytope_ge hm ((Set.Finite.mem_toFinset _).mp hx)
      _ = volume (⋃ x ∈ S, shiftedBox m x ∩ A) :=
          (measure_biUnion_finset hdisj fun x _ ↦
            (measurableSet_shiftedBox m x).inter hA_meas).symm
      _ ≤ volume A := volume.mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
  have hvol_le : (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal
        (((2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1)) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ)) :=
    hpack.trans (volume_smul_hadamardProjPolytope_le hR_nn)
  have hcard_eq : (hadamardIntCard m d : ℝ) = (S.card : ℝ) := by
    rw [hadamardIntCard_eq_proj, Set.ncard_eq_toFinset_card _ (finite_hadamardProjIntPoints m d)]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
  have hreal_le : (S.card : ℝ) * (1 / 2 : ℝ) ≤
      ((2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1)) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg (pow_nonneg (by positivity) _)
      (Nat.cast_nonneg _))).mp hvol_le
  rw [hcard_eq]
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq_half : (2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (2 ^ m : ℝ) ^ (1 / 2 : ℝ) = (2 ^ m : ℝ) := by
    rw [← Real.rpow_add h2m_pos]; norm_num
  have hfact : ((2 ^ m : ℕ) : ℝ) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ) ≤ (Real.exp 1) ^ (2 ^ m) := by
    have h := Real.pow_div_factorial_le_exp (x := ((2 ^ m : ℕ) : ℝ)) (by positivity) (2 ^ m)
    rw [show ((2 ^ m : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul] at h
    simpa using h
  have hsplit : ((2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1)) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ) =
      ((R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 ^ m) *
        (((2 ^ m : ℕ) : ℝ) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ)) := by
    have hhalf_ne : (2 ^ m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have hbase : (2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1) =
        ((R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) * ((2 ^ m : ℕ) : ℝ) := by
      calc (2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1)
          = ((R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) *
              ((2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [hhalf_ne]
        _ = ((R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) * ((2 ^ m : ℕ) : ℝ) := by
            rw [hsq_half]; push_cast; rfl
    rw [hbase, mul_pow, mul_div_assoc]
  have hsimp : ((2 ^ m : ℝ) ^ (1 / 2 : ℝ) * (R + 1)) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ) ≤
      (Real.exp 1 * (R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 ^ m) := by
    rw [hsplit]
    calc ((R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 ^ m) *
          (((2 ^ m : ℕ) : ℝ) ^ (2 ^ m) / ((2 ^ m).factorial : ℝ))
        ≤ ((R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 ^ m) * (Real.exp 1) ^ (2 ^ m) :=
          mul_le_mul_of_nonneg_left hfact (pow_nonneg (by positivity) _)
      _ = (Real.exp 1 * (R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 ^ m) := by
          rw [← mul_pow]; congr 1; ring
  have hfin : (S.card : ℝ) ≤
      2 * (Real.exp 1 * (R + 1) / (2 ^ m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 ^ m) := by
    linarith [hreal_le.trans hsimp]
  simpa [R, t, add_assoc] using hfin

end VolumePackingUpperBound

/-! ### Asymptotic and concrete counterexamples to Case 3b (`main.tex`, line 208) -/

section Case3bCounterexamples

private lemma logb_two_pow_nat (m : ℕ) : Real.logb 2 (2 ^ m) = (m : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma rpow_pow_nat_comm {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (m : ℕ) :
    (a ^ m) ^ x = (a ^ x) ^ m := by
  rw [← Real.rpow_natCast a m, ← Real.rpow_mul ha, mul_comm (m : ℝ) x,
    Real.rpow_mul ha, Real.rpow_natCast]

private lemma two_lt_two_pow_two_pow {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) < (2 : ℝ) ^ (2 ^ m) := by
  have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  calc (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ (2 ^ m) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2m

private lemma lt_two_rpow_pow_of_gt {C a : ℝ} (ha : 0 < a) {M m : ℕ}
    (hM : (C - 1) / ((2 : ℝ) ^ a - 1) < (M : ℝ)) (hm : M ≤ m) :
    C < ((2 : ℝ) ^ a) ^ m := by
  have hδ : 0 < (2 : ℝ) ^ a - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)
  have h1 : (C - 1) / ((2 : ℝ) ^ a - 1) < (m : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hm)
  have h2 : C < 1 + (m : ℝ) * ((2 : ℝ) ^ a - 1) := by
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (2 : ℝ) ^ a - 1) m
  rw [add_sub_cancel] at hbern
  exact h2.trans_le hbern

/-- Asymptotic counterexample to Case 3b (`main.tex`, line 208): for every `ε ∈ (0, 1/2)` and
all sufficiently large `m : ℕ`, there exists `d : ℕ` satisfying both the `logb 2` and `log`
range hypotheses while strictly violating
`(hadamardIntCard m d : ℝ) ≥ (d ^ (2 * ε) / 4) ^ (2 ^ m)`. -/
theorem erratum_case3b_asymptotic_counterexample {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∀ᶠ m : ℕ in atTop, ∃ d : ℕ,
      ((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ) ∧
        (d : ℝ) < (2 ^ m : ℝ) * Real.logb 2 (2 ^ m) ∧
      ((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ) ∧
        (d : ℝ) < (2 ^ m : ℝ) * Real.log (2 ^ m) ∧
      (hadamardIntCard m d : ℝ) < ((d : ℝ) ^ (2 * ε) / 4) ^ (2 ^ m) := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hδ₃_pos : 0 < (2 : ℝ) ^ (2 * ε ^ 2) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((2 / Real.log 2 - 1) / ((2 : ℝ) ^ (1 / 2 - ε) - 1))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((2 - 1) / ((2 : ℝ) ^ (2 * ε) - 1))
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt (192 * Real.exp 1 / ((2 : ℝ) ^ (2 * ε ^ 2) - 1) ^ 2)
  refine eventually_atTop.mpr ⟨max 2 (max M₁ (max M₂ M₃)), fun m hm ↦ ?_⟩
  have hm₂ : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hm₁ : 1 ≤ m := by omega
  have hmM₁ : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmM₂ : M₂ ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hmM₃ : M₃ ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  let N : ℝ := (2 ^ m : ℝ)
  let B : ℝ := (N * (m : ℝ)) ^ (1 / 2 + ε)
  let d : ℕ := Nat.ceil B
  have hBm_pos : 0 < N * (m : ℝ) := by positivity
  have hB_ge_one : 1 ≤ B := by
    refine Real.one_le_rpow ?_ (by linarith)
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₁
    have hN_ge : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
    nlinarith
  have hd_ge_B : B ≤ (d : ℝ) := Nat.le_ceil B
  have hd_lt : (d : ℝ) < 2 * B := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ B by positivity)]
  have hlog_le_logb : N * Real.log (2 ^ m) ≤ N * Real.logb 2 (2 ^ m) := by
    rw [Real.log_pow, logb_two_pow_nat]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg m) hlog2_lt.le)
      (by positivity)
  have hlt_log : (d : ℝ) < N * Real.log (2 ^ m) := by
    have hpow_ber := lt_two_rpow_pow_of_gt (by linarith : 0 < 1 / 2 - ε) hM₁ hmM₁
    have hNm_pow : ((2 : ℝ) ^ (1 / 2 - ε)) ^ m ≤ (N * (m : ℝ)) ^ (1 / 2 - ε) := by
      rw [← rpow_pow_nat_comm (by norm_num) (1 / 2 - ε) m]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm₁)
    rw [Real.log_pow]
    have hsplit : N * (m : ℝ) = (N * (m : ℝ)) ^ (1 / 2 + ε) * (N * (m : ℝ)) ^ (1 / 2 - ε) := by
      rw [← Real.rpow_add hBm_pos]; norm_num
    have h2_lt : 2 < (N * (m : ℝ)) ^ (1 / 2 - ε) * Real.log 2 := by
      have h := mul_lt_mul_of_pos_right (hpow_ber.trans_le hNm_pow) hlog2_pos
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h
    calc (d : ℝ) < 2 * B := hd_lt
      _ < ((N * (m : ℝ)) ^ (1 / 2 - ε) * Real.log 2) * B :=
          mul_lt_mul_of_pos_right h2_lt (by positivity)
      _ = N * ((m : ℝ) * Real.log 2) := by
          rw [mul_comm ((N * (m : ℝ)) ^ (1 / 2 - ε) * Real.log 2), ← mul_assoc]
          dsimp only [B]
          rw [← hsplit, mul_assoc]
  refine ⟨d, by simpa [N, B, d, logb_two_pow_nat] using hd_ge_B,
    hlt_log.trans_le hlog_le_logb, ?_, hlt_log, ?_⟩
  · have hlog_nn : 0 ≤ (2 ^ m : ℝ) * Real.log (2 ^ m) := by rw [Real.log_pow]; positivity
    exact (Real.rpow_le_rpow hlog_nn hlog_le_logb (by linarith)).trans
      (by simpa [N, B, d, logb_two_pow_nat] using hd_ge_B)
  · let t : ℝ := Real.sqrt (N * Real.log (2 ^ (m + 1)))
    let x : ℝ := Real.exp 1 * ((d : ℝ) + t + 1) / N ^ (1 / 2 : ℝ)
    let y : ℝ := (d : ℝ) ^ (2 * ε) / 4
    have hup := hadamardIntCard_upper_bound hm₁ d
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := hB_ge_one.trans hd_ge_B
    have ht_le_d : t ≤ (d : ℝ) := by
      have h2_lt := lt_two_rpow_pow_of_gt (by positivity : 0 < 2 * ε) hM₂ hmM₂
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₁
      have h2eps_le : ((2 : ℝ) ^ (2 * ε)) ^ m ≤ (N * (m : ℝ)) ^ (2 * ε) := by
        rw [← rpow_pow_nat_comm (by norm_num) (2 * ε) m]
        exact Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hm_ge)
          (by positivity)
      have hlog_nn : 0 ≤ Real.log (2 ^ (m + 1)) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (m + 1) 2 (by norm_num))
      have ht_sq_le : t ^ 2 ≤ 2 * (N * (m : ℝ)) := by
        have hlog_mp : Real.log (2 ^ (m + 1)) ≤ 2 * (m : ℝ) := by
          rw [Real.log_pow]
          exact (mul_le_of_le_one_right (by positivity) hlog2_lt.le).trans
            (by push_cast; linarith)
        calc t ^ 2 = N * Real.log (2 ^ (m + 1)) :=
              Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)
          _ ≤ N * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_mp (by positivity)
          _ = 2 * (N * (m : ℝ)) := by ring
      have hd_sq_ge : 2 * (N * (m : ℝ)) ≤ (d : ℝ) ^ 2 := by
        have hB2 : B ^ 2 = (N * (m : ℝ)) ^ (2 * ε) * (N * (m : ℝ)) := by
          dsimp only [B]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          have hexp : (1 / 2 + ε) * (2 : ℕ) = 2 * ε + 1 := by norm_num; ring
          rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]
        have h2Nm : 2 * (N * (m : ℝ)) ≤ B ^ 2 := by
          rw [hB2]
          exact mul_le_mul_of_nonneg_right (h2_lt.le.trans h2eps_le) (by positivity)
        exact h2Nm.trans (pow_le_pow_left₀ (by positivity) hd_ge_B 2)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)]
      exact ht_sq_le.trans hd_sq_ge
    have h2x_le_y : 2 * x ≤ y := by
      have hx_le : 2 * x ≤ 6 * Real.exp 1 * (d : ℝ) / N ^ (1 / 2 : ℝ) := by
        have hsum : (d : ℝ) + t + 1 ≤ 3 * (d : ℝ) := by linarith
        dsimp only [x]
        have hN_half : 0 < N ^ (1 / 2 : ℝ) := by positivity
        calc 2 * (Real.exp 1 * ((d : ℝ) + t + 1) / N ^ (1 / 2 : ℝ))
            ≤ 2 * (Real.exp 1 * (3 * (d : ℝ)) / N ^ (1 / 2 : ℝ)) := by gcongr
          _ = 6 * Real.exp 1 * (d : ℝ) / N ^ (1 / 2 : ℝ) := by ring
      have hcomb : 24 * Real.exp 1 ≤ N ^ (1 / 2 : ℝ) * (d : ℝ) ^ (2 * ε - 1) := by
        have hd_pow_ge : (2 * B) ^ (2 * ε - 1) ≤ (d : ℝ) ^ (2 * ε - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hd_lt.le (by linarith)
        have h2_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 * ε - 1) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hB_pow : (2 * B) ^ (2 * ε - 1) =
            (2 : ℝ) ^ (2 * ε - 1) * (N ^ (2 * ε ^ 2 - 1 / 2) * (m : ℝ) ^ (2 * ε ^ 2 - 1 / 2)) := by
          dsimp only [B]
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity),
            show (1 / 2 + ε) * (2 * ε - 1) = 2 * ε ^ 2 - 1 / 2 by ring,
            Real.mul_rpow (by positivity) (by positivity)]
        have hm_pow : (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (2 * ε ^ 2 - 1 / 2) := by
          rw [← Real.rpow_neg_one (m : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm₁) (by linarith [sq_nonneg ε])
        have hN_combine : N ^ (1 / 2 : ℝ) * N ^ (2 * ε ^ 2 - 1 / 2) =
            ((2 : ℝ) ^ (2 * ε ^ 2)) ^ m := by
          rw [← Real.rpow_add (by positivity),
            show (1 / 2 : ℝ) + (2 * ε ^ 2 - 1 / 2) = 2 * ε ^ 2 by ring,
            rpow_pow_nat_comm (by norm_num)]
        have hber_sq : ((m : ℝ) ^ 2 / 4) * ((2 : ℝ) ^ (2 * ε ^ 2) - 1) ^ 2 ≤
            ((2 : ℝ) ^ (2 * ε ^ 2)) ^ m := by
          have hbin : ((m.choose 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * ε ^ 2) - 1) ^ 2 ≤
              (((2 : ℝ) ^ (2 * ε ^ 2) - 1) + 1) ^ m := by
            rw [add_pow]
            refine (Finset.single_le_sum (fun k _ ↦ by positivity)
              (Finset.mem_range.mpr (by omega : 2 < m + 1))).trans_eq' ?_
            simp [mul_comm]
          rw [sub_add_cancel] at hbin
          have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₂
          have hchoose : (m : ℝ) ^ 2 / 4 ≤ ((m.choose 2 : ℕ) : ℝ) := by
            rw [Nat.choose_two_right]
            have hdiv : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
            rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul,
              Nat.cast_sub hm₁, Nat.cast_one, Nat.cast_two]
            nlinarith
          exact (mul_le_mul_of_nonneg_right hchoose (sq_nonneg _)).trans hbin
        have hm_large : 192 * Real.exp 1 ≤ (m : ℝ) * ((2 : ℝ) ^ (2 * ε ^ 2) - 1) ^ 2 := by
          have h1 : 192 * Real.exp 1 / ((2 : ℝ) ^ (2 * ε ^ 2) - 1) ^ 2 < (m : ℝ) :=
            lt_of_lt_of_le hM₃ (by exact_mod_cast hmM₃)
          exact ((div_lt_iff₀ (sq_pos_of_pos hδ₃_pos)).mp h1).le
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        calc 24 * Real.exp 1
            = (1 / 8) * (192 * Real.exp 1) := by ring
          _ ≤ (1 / 8) * ((m : ℝ) * ((2 : ℝ) ^ (2 * ε ^ 2) - 1) ^ 2) := by gcongr
          _ = (1 / 2) * (((m : ℝ) ^ 2 / 4) * ((2 : ℝ) ^ (2 * ε ^ 2) - 1) ^ 2 * (m : ℝ)⁻¹) := by
              field_simp [hm_pos.ne']; ring
          _ ≤ (1 / 2) * (((2 : ℝ) ^ (2 * ε ^ 2)) ^ m * (m : ℝ)⁻¹) := by gcongr
          _ ≤ (2 : ℝ) ^ (2 * ε - 1) *
                (N ^ (1 / 2 : ℝ) * N ^ (2 * ε ^ 2 - 1 / 2) * (m : ℝ) ^ (2 * ε ^ 2 - 1 / 2)) := by
              rw [hN_combine]
              exact mul_le_mul h2_ge (mul_le_mul_of_nonneg_left hm_pow (by positivity))
                (by positivity) (by positivity)
          _ = N ^ (1 / 2 : ℝ) * (2 * B) ^ (2 * ε - 1) := by rw [hB_pow]; ring
          _ ≤ N ^ (1 / 2 : ℝ) * (d : ℝ) ^ (2 * ε - 1) := by gcongr
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hN_half_pos : (0 : ℝ) < N ^ (1 / 2 : ℝ) := by positivity
      have hmult : 24 * Real.exp 1 * (d : ℝ) ≤
          N ^ (1 / 2 : ℝ) * ((d : ℝ) ^ (2 * ε - 1) * (d : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hcomb hd_pos.le]
      have hd_pow_add : (d : ℝ) ^ (2 * ε - 1) * (d : ℝ) = (d : ℝ) ^ (2 * ε) := by
        conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; ring_nf
      rw [hd_pow_add] at hmult
      have hdiv : 6 * Real.exp 1 * (d : ℝ) / N ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (2 * ε) / 4 := by
        rw [div_le_div_iff₀ hN_half_pos (by norm_num)]; linarith
      exact hx_le.trans hdiv
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    calc (hadamardIntCard m d : ℝ)
        ≤ 2 * x ^ (2 ^ m) := hup
      _ < (2 : ℝ) ^ (2 ^ m) * x ^ (2 ^ m) :=
          mul_lt_mul_of_pos_right (two_lt_two_pow_two_pow hm₁) (pow_pos hx_pos _)
      _ = (2 * x) ^ (2 ^ m) := (mul_pow 2 x (2 ^ m)).symm
      _ ≤ y ^ (2 ^ m) := pow_le_pow_left₀ (by positivity) h2x_le_y (2 ^ m)

/-- Concrete counterexample to Case 3b (`main.tex`, line 208) at `m = 18`, `d = 1048576`, and
`ε = 2 / 5`: both the `logb 2` and `log` range hypotheses hold while
`(hadamardIntCard 18 1048576 : ℝ) < ((1048576 : ℝ) ^ (2 * (2 / 5 : ℝ)) / 4) ^ (2 ^ 18)`. -/
theorem erratum_case3b_concrete_counterexample :
    (0 : ℝ) < (2 / 5 : ℝ) ∧ (2 / 5 : ℝ) < 1 / 2 ∧
      ((2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18)) ^ (1 / 2 + (2 / 5 : ℝ)) ≤ (1048576 : ℝ) ∧
      (1048576 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) ∧
      ((2 ^ 18 : ℝ) * Real.log (2 ^ 18)) ^ (1 / 2 + (2 / 5 : ℝ)) ≤ (1048576 : ℝ) ∧
      (1048576 : ℝ) < (2 ^ 18 : ℝ) * Real.log (2 ^ 18) ∧
      (hadamardIntCard 18 1048576 : ℝ) < ((1048576 : ℝ) ^ (2 * (2 / 5 : ℝ)) / 4) ^ (2 ^ 18) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogb18 : Real.logb 2 (2 ^ 18) = 18 := by
    rw [show (2 ^ 18 : ℝ) = (2 : ℝ) ^ (18 : ℕ) by norm_num, logb_two_pow_nat]; norm_num
  have hlog18 : Real.log (2 ^ 18) = 18 * Real.log 2 := by
    rw [show (2 ^ 18 : ℝ) = (2 : ℝ) ^ (18 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlogb_lb : ((2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18)) ^ (1 / 2 + (2 / 5 : ℝ)) ≤ 1048576 := by
    rw [hlogb18, show (1 / 2 + (2 / 5 : ℝ)) = 9 / 10 by norm_num,
      ← pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1048576)
        (show 10 ≠ 0 by norm_num),
      ← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog_ub : (1048576 : ℝ) < (2 ^ 18 : ℝ) * Real.log (2 ^ 18) := by
    rw [hlog18]; nlinarith [hlog2_gt]
  have hlog_le_logb : (2 ^ 18 : ℝ) * Real.log (2 ^ 18) ≤ (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) := by
    rw [hlog18, hlogb18]; nlinarith [hlog2_lt]
  refine ⟨by norm_num, by norm_num, hlogb_lb, hlog_ub.trans_le hlog_le_logb, ?_, hlog_ub, ?_⟩
  · exact (Real.rpow_le_rpow (by rw [hlog18]; positivity) hlog_le_logb (by norm_num)).trans
      hlogb_lb
  · let x : ℝ := Real.exp 1 * ((1048576 : ℝ) +
        Real.sqrt ((2 ^ 18 : ℝ) * Real.log (2 ^ (18 + 1))) + 1) / (2 ^ 18 : ℝ) ^ (1 / 2 : ℝ)
    have hup : (hadamardIntCard 18 1048576 : ℝ) ≤ 2 * x ^ (2 ^ 18) := by
      simpa [x] using hadamardIntCard_upper_bound (by norm_num : 1 ≤ 18) 1048576
    have hhalf : (2 ^ 18 : ℝ) ^ (1 / 2 : ℝ) = 512 := by
      rw [show (2 ^ 18 : ℝ) = (512 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 512 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsqrt_le : Real.sqrt ((2 ^ 18 : ℝ) * Real.log (2 ^ (18 + 1))) ≤ 2560 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hlog19 : Real.log (2 ^ (18 + 1)) = 19 * Real.log 2 := by
        rw [show (2 ^ (18 + 1) : ℝ) = (2 : ℝ) ^ (19 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog19]; nlinarith [hlog2_lt]
    have h2x_le : 2 * x ≤ 16384 := by
      dsimp only [x]; rw [hhalf]
      have hsqrt_nn : 0 ≤ Real.sqrt ((2 ^ 18 : ℝ) * Real.log (2 ^ (18 + 1))) := Real.sqrt_nonneg _
      have hexp_le : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      calc 2 * (Real.exp 1 * ((1048576 : ℝ) +
              Real.sqrt ((2 ^ 18 : ℝ) * Real.log (2 ^ (18 + 1))) + 1) / 512)
          ≤ 2 * (3 * ((1048576 : ℝ) + 2560 + 1) / 512) := by gcongr
        _ ≤ 16384 := by norm_num
    have hrhs_eq : (1048576 : ℝ) ^ (2 * (2 / 5 : ℝ)) / 4 = 16384 := by
      rw [show (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) by norm_num,
        show (2 * (2 / 5 : ℝ)) = 4 / 5 by norm_num, ← Real.rpow_natCast 2 20,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hx_pos : 0 < x := by
      dsimp only [x]
      have hlog_nn : 0 ≤ Real.log (2 ^ (18 + 1)) := Real.log_nonneg (by norm_num)
      positivity
    rw [hrhs_eq]
    calc (hadamardIntCard 18 1048576 : ℝ)
        ≤ 2 * x ^ (2 ^ 18) := hup
      _ < (2 : ℝ) ^ (2 ^ 18) * x ^ (2 ^ 18) :=
          mul_lt_mul_of_pos_right (two_lt_two_pow_two_pow (by norm_num : 1 ≤ 18)) (pow_pos hx_pos _)
      _ = (2 * x) ^ (2 ^ 18) := (mul_pow 2 x (2 ^ 18)).symm
      _ ≤ (16384 : ℝ) ^ (2 ^ 18) := pow_le_pow_left₀ (by positivity) h2x_le (2 ^ 18)

end Case3bCounterexamples

/-! ### Counterexample to the missing-square Hoeffding bound (`main.tex`, lines 400, 404) -/

section HoeffdingCounterexample

private lemma card_puncturedF2_four : Fintype.card (PuncturedF2 4) = 15 := by
  rw [card_puncturedF2]
  norm_num

private lemma erratum_hoeffding_box_card_eq :
    ((Finset.Icc (-15 : ℤ) 15).erase 0).card = 30 ∧
      (((Finset.Icc (-15 : ℤ) 15).erase 0).filter
        fun k : ℤ ↦ 11 ≤ k ∧ k ≤ 15).card = 5 := by
  let A_D : Finset ℤ := (Finset.Icc (-15 : ℤ) 15).erase 0
  have h0 : (0 : ℤ) ∈ Finset.Icc (-15 : ℤ) 15 := by norm_num
  have hcard : A_D.card = 30 := by
    rw [Finset.card_erase_of_mem h0, Int.card_Icc]; norm_num
  have hfilt : A_D.filter (fun k : ℤ ↦ 11 ≤ k ∧ k ≤ 15) = Finset.Icc (11 : ℤ) 15 := by
    ext k
    simp only [A_D, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hfilt_card : (A_D.filter (fun k : ℤ ↦ 11 ≤ k ∧ k ≤ 15)).card = 5 := by
    rw [hfilt, Int.card_Icc]; norm_num
  exact ⟨hcard, hfilt_card⟩

private lemma erratum_hoeffding_side_conditions :
    (1 : ℕ) ≤ 15 ∧ (15 : ℕ) ≤ 40 ∧
      (Real.logb 2 (2 ^ 4)) ^ (3 / 2 : ℝ) ≤ (40 : ℝ) ∧
        (40 : ℝ) < (2 ^ 4 : ℝ) * Real.logb 2 (2 ^ 4) ∧
      (Real.log (2 ^ 4)) ^ (3 / 2 : ℝ) ≤ (40 : ℝ) ∧
        (40 : ℝ) < (2 ^ 4 : ℝ) * Real.log (2 ^ 4) ∧
      2 * (4 : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ 4)) ∧
      2 * (4 : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.log (2 ^ 4)) ∧
      2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (4 : ℝ) * 15)) < 1 / 1296 := by
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogb4 : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
    rw [logb_two_pow_nat]; norm_num
  have hlog4 : Real.log ((2 : ℝ) ^ (4 : ℕ)) = 4 * Real.log 2 := by
    rw [← Nat.cast_ofNat (n := 2), Real.log_pow]; norm_num
  have hrpow_logb : (Real.logb 2 ((2 : ℝ) ^ (4 : ℕ))) ^ (3 / 2 : ℝ) ≤ 40 := by
    rw [hlogb4, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrpow_log : (Real.log ((2 : ℝ) ^ (4 : ℕ))) ^ (3 / 2 : ℝ) ≤ 40 := by
    have hlog_le_4 : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ 4 := by rw [hlog4]; linarith
    have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [hlog4]; positivity
    exact (Real.rpow_le_rpow hlog_nn hlog_le_4 (by norm_num)).trans
      (by simpa [hlogb4] using hrpow_logb)
  have hcond_logb : 2 * (4 : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.logb 2 ((2 : ℝ) ^ (4 : ℕ))) := by
    rw [hlogb4]; norm_num
  have hcond_log : 2 * (4 : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.log ((2 : ℝ) ^ (4 : ℕ))) := by
    rw [hlog4, le_div_iff₀ (by positivity)]
    nlinarith [hlog2_hi]
  have hexp_lt : 2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (4 : ℝ) * 15)) < 1 / 1296 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he13 : (2.7 : ℝ) ^ 13 < Real.exp 13 := by
      rw [show (13 : ℝ) = (13 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp_le : Real.exp (-(40 : ℝ) ^ 2 / (2 * (4 : ℝ) * 15)) ≤ Real.exp (-13) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hexp_neg13 : Real.exp (-13) < ((2.7 : ℝ) ^ 13)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by positivity) he13
    have hnum : 2 * (2 ^ 4 : ℝ) * ((2.7 : ℝ) ^ 13)⁻¹ < 1 / 1296 := by norm_num
    nlinarith [hexp_le.trans_lt hexp_neg13]
  refine ⟨by norm_num, by norm_num, hrpow_logb, ?_, hrpow_log, ?_, hcond_logb, hcond_log, hexp_lt⟩
  · rw [hlogb4]; norm_num
  · rw [hlog4]; nlinarith [hlog2_lo]

/-- Concrete counterexample to the missing-square Hoeffding bound (`main.tex`, lines 400, 404–406):
at `m = 4` (`n = 16`), `c = 4 ≤ 2^4 - 1`, `D = 15`, `d = 40`, and `v = hadamardProjVertex 4 0`,
all standing and local assumptions (`1 ≤ D ≤ d`, `(log n)^(3/2) ≤ d < n log n`, and
`2 c D ≤ d^2 / (2 log n)`) hold in both `logb 2` and `log` forms, while the uniform product law
over `S → ([-15, 15] ∩ ℤ) \ {0}` assigns tail probability at least `1 / 1296`, strictly
exceeding both `2 * exp (-40^2 / (2 * 4 * 15))` and `2 * 2^4 * exp (-40^2 / (2 * 4 * 15))`. -/
theorem erratum_hoeffding_missing_square_counterexample :
    ∃ S : Finset (PuncturedF2 4), S.card = 4 ∧
      (1 : ℕ) ≤ 15 ∧ (15 : ℕ) ≤ 40 ∧
      (Real.logb 2 (2 ^ 4)) ^ (3 / 2 : ℝ) ≤ (40 : ℝ) ∧
        (40 : ℝ) < (2 ^ 4 : ℝ) * Real.logb 2 (2 ^ 4) ∧
      (Real.log (2 ^ 4)) ^ (3 / 2 : ℝ) ≤ (40 : ℝ) ∧
        (40 : ℝ) < (2 ^ 4 : ℝ) * Real.log (2 ^ 4) ∧
      2 * (S.card : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ 4)) ∧
      2 * (S.card : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.log (2 ^ 4)) ∧
      let A_D : Finset ℤ := (Finset.Icc (-15 : ℤ) 15).erase 0
      let v : EuclideanSpace ℝ (PuncturedF2 4) := hadamardProjVertex 4 0
      let μ : Measure (S → A_D) := Measure.pi fun _ : S ↦ uniformOn (Set.univ : Set A_D)
      2 * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) <
        μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * ((ω i : ℤ) : ℝ)|} ∧
      2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) <
        μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * ((ω i : ℤ) : ℝ)|} := by
  have h15 : 4 ≤ (Finset.univ : Finset (PuncturedF2 4)).card := by
    rw [Finset.card_univ, card_puncturedF2_four]; norm_num
  obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq h15
  obtain ⟨hD1, hDd, hrb1, hrb2, hr1, hr2, hcb, hcr, hexp⟩ := erratum_hoeffding_side_conditions
  let A_D : Finset ℤ := (Finset.Icc (-15 : ℤ) 15).erase 0
  let v : EuclideanSpace ℝ (PuncturedF2 4) := hadamardProjVertex 4 0
  let μ : Measure (S → A_D) := Measure.pi fun _ : S ↦ uniformOn (Set.univ : Set A_D)
  let B : Finset A_D := Finset.univ.filter fun k : A_D ↦ 11 ≤ k.1 ∧ k.1 ≤ 15
  let E : Set (S → A_D) := Set.univ.pi fun _ : S ↦ (B : Set A_D)
  have hB_card : B.card = 5 := by
    have hbij : B.card = (A_D.filter fun k : ℤ ↦ 11 ≤ k ∧ k ≤ 15).card := by
      refine Finset.card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ?_)
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_filter.mpr ⟨k.2, hk⟩
      · obtain ⟨hkA, hkB⟩ := Finset.mem_filter.mp hk
        exact ⟨⟨k, hkA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkB⟩, rfl⟩
    rw [hbij]; exact erratum_hoeffding_box_card_eq.2
  have hAD_card : Fintype.card A_D = 30 := by
    rw [Fintype.card_coe]; exact erratum_hoeffding_box_card_eq.1
  have hE_sub : E ⊆ {ω : S → A_D | (40 : ℝ) < |∑ i : S, v i.1 * ((ω i : ℤ) : ℝ)|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq]
    have hcoord : ∀ i : S, (11 : ℝ) ≤ v i.1 * ((ω i : ℤ) : ℝ) := fun i ↦ by
      have hi : ω i ∈ B := hω i (Set.mem_univ i)
      have hlo : (11 : ℤ) ≤ (ω i : ℤ) := (Finset.mem_filter.mp hi).2.1
      have hv1 : v i.1 = 1 := by simp [v, hadamardProjVertex_apply]
      rw [hv1, one_mul]
      exact_mod_cast hlo
    have hsum_ge : (44 : ℝ) ≤ ∑ i : S, v i.1 * ((ω i : ℤ) : ℝ) := by
      calc (44 : ℝ) = ∑ _i : S, (11 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS_card, nsmul_eq_mul]
            norm_num
        _ ≤ ∑ i : S, v i.1 * ((ω i : ℤ) : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
    exact (by linarith : (40 : ℝ) < ∑ i : S, v i.1 * ((ω i : ℤ) : ℝ)).trans_le (le_abs_self _)
  have hμE : μ.real E = 1 / 1296 := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, Finset.uniformOn_univ_real_finset, hB_card, hAD_card]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS_card]
    norm_num
  have hprob_ge : (1 / 1296 : ℝ) ≤
      μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * ((ω i : ℤ) : ℝ)|} :=
    hμE ▸ measureReal_mono hE_sub
  have h_le_16 : 2 * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) ≤
      2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) := by
    gcongr; norm_num
  have hlt16 : 2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) <
      μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * ((ω i : ℤ) : ℝ)|} := by
    rw [hS_card, Nat.cast_ofNat]
    exact hexp.trans_le hprob_ge
  refine ⟨S, hS_card, hD1, hDd, hrb1, hrb2, hr1, hr2, ?_, ?_, h_le_16.trans_lt hlt16, hlt16⟩
  · simpa [hS_card] using hcb
  · simpa [hS_card] using hcr

/-- Ambient-coordinate form of `erratum_hoeffding_missing_square_counterexample` on
`PuncturedF2 4 → ℤ` equipped with `Measure.pi (fun _ ↦ uniformOn (A_D : Set ℤ))`. -/
theorem erratum_hoeffding_missing_square_counterexample_ambient :
    ∃ S : Finset (PuncturedF2 4), S.card = 4 ∧
      (1 : ℕ) ≤ 15 ∧ (15 : ℕ) ≤ 40 ∧
      (Real.logb 2 (2 ^ 4)) ^ (3 / 2 : ℝ) ≤ (40 : ℝ) ∧
        (40 : ℝ) < (2 ^ 4 : ℝ) * Real.logb 2 (2 ^ 4) ∧
      (Real.log (2 ^ 4)) ^ (3 / 2 : ℝ) ≤ (40 : ℝ) ∧
        (40 : ℝ) < (2 ^ 4 : ℝ) * Real.log (2 ^ 4) ∧
      2 * (S.card : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ 4)) ∧
      2 * (S.card : ℝ) * 15 ≤ (40 : ℝ) ^ 2 / (2 * Real.log (2 ^ 4)) ∧
      let A_D : Finset ℤ := (Finset.Icc (-15 : ℤ) 15).erase 0
      let v : EuclideanSpace ℝ (PuncturedF2 4) := hadamardProjVertex 4 0
      let μ : Measure (PuncturedF2 4 → ℤ) := Measure.pi fun _ ↦ uniformOn (A_D : Set ℤ)
      2 * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) <
        μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * (ω i.1 : ℝ)|} ∧
      2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) <
        μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * (ω i.1 : ℝ)|} := by
  have h15 : 4 ≤ (Finset.univ : Finset (PuncturedF2 4)).card := by
    rw [Finset.card_univ, card_puncturedF2_four]; norm_num
  obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq h15
  obtain ⟨hD1, hDd, hrb1, hrb2, hr1, hr2, hcb, hcr, hexp⟩ := erratum_hoeffding_side_conditions
  let A_D : Finset ℤ := (Finset.Icc (-15 : ℤ) 15).erase 0
  let v : EuclideanSpace ℝ (PuncturedF2 4) := hadamardProjVertex 4 0
  let μ : Measure (PuncturedF2 4 → ℤ) := Measure.pi fun _ ↦ uniformOn (A_D : Set ℤ)
  let T : Set ℤ := {k : ℤ | 11 ≤ k ∧ k ≤ 15}
  let E : Set (PuncturedF2 4 → ℤ) :=
    Set.univ.pi fun a : PuncturedF2 4 ↦ if a ∈ S then T else Set.univ
  have hE_sub : E ⊆ {ω : PuncturedF2 4 → ℤ | (40 : ℝ) < |∑ i : S, v i.1 * (ω i.1 : ℝ)|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq]
    have hcoord : ∀ i : S, (11 : ℝ) ≤ v i.1 * (ω i.1 : ℝ) := fun i ↦ by
      have hi : ω i.1 ∈ if i.1 ∈ S then T else Set.univ := hω i.1 (Set.mem_univ i.1)
      simp only [i.2, ↓reduceIte, T, Set.mem_ofPred_eq] at hi
      have hv1 : v i.1 = 1 := by simp [v, hadamardProjVertex_apply]
      rw [hv1, one_mul]
      exact_mod_cast hi.1
    have hsum_ge : (44 : ℝ) ≤ ∑ i : S, v i.1 * (ω i.1 : ℝ) := by
      calc (44 : ℝ) = ∑ _i : S, (11 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS_card, nsmul_eq_mul]
            norm_num
        _ ≤ ∑ i : S, v i.1 * (ω i.1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
    exact (by linarith : (40 : ℝ) < ∑ i : S, v i.1 * (ω i.1 : ℝ)).trans_le (le_abs_self _)
  have hT_real : (uniformOn (A_D : Set ℤ)).real T = 1 / 6 := by
    rw [← Measure.map_id (μ := uniformOn (A_D : Set ℤ)),
      Finset.measureReal_map_uniformOn_finset_apply A_D id MeasurableSet.of_discrete]
    simp only [id_eq, T, Set.mem_ofPred_eq]
    rw [erratum_hoeffding_box_card_eq.1, erratum_hoeffding_box_card_eq.2]
    norm_num
  have hU_real : (uniformOn (A_D : Set ℤ)).real Set.univ = 1 := by
    have hne : A_D ≠ ∅ :=
      (Finset.card_ne_zero.mp (by rw [erratum_hoeffding_box_card_eq.1]; norm_num)).ne_empty
    rw [← Measure.map_id (μ := uniformOn (A_D : Set ℤ)),
      Finset.measureReal_map_uniformOn_finset_apply A_D id MeasurableSet.univ]
    simp [hne]
  have hμE : μ.real E = 1 / 1296 := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    have hprod : (∏ a : PuncturedF2 4,
          (uniformOn (A_D : Set ℤ)).real (if a ∈ S then T else Set.univ)) =
        ∏ a : PuncturedF2 4, if a ∈ S then (1 / 6 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      split_ifs <;> [exact hT_real; exact hU_real]
    rw [hprod, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS_card]
    norm_num
  have hprob_ge : (1 / 1296 : ℝ) ≤ μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * (ω i.1 : ℝ)|} :=
    hμE ▸ measureReal_mono hE_sub
  have h_le_16 : 2 * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) ≤
      2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) := by
    gcongr; norm_num
  have hlt16 : 2 * (2 ^ 4 : ℝ) * Real.exp (-(40 : ℝ) ^ 2 / (2 * (S.card : ℝ) * 15)) <
      μ.real {ω | (40 : ℝ) < |∑ i : S, v i.1 * (ω i.1 : ℝ)|} := by
    rw [hS_card, Nat.cast_ofNat]
    exact hexp.trans_le hprob_ge
  refine ⟨S, hS_card, hD1, hDd, hrb1, hrb2, hr1, hr2, ?_, ?_, h_le_16.trans_lt hlt16, hlt16⟩
  · simpa [hS_card] using hcb
  · simpa [hS_card] using hcr

end HoeffdingCounterexample

end Papers.arxiv_2510_16481
