module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Independence.InfinitePi

/-!
# Heavy-Tailed Counterexample for Sample Matrix Inverse Tightness

A zero-mean, finite-first-moment, symmetric heavy-tailed i.i.d. `1 × 1` random matrix sequence
whose expectation is the invertible identity matrix `1 : Matrix (Fin 1) (Fin 1) ℝ`, yet for every
scale `n = 8 ^ m`, with probability at least `1 / 8` the sample mean is strictly invertible and
`‖√n • (Ā_n⁻¹ - A⁻¹)‖ ≥ √(2 ^ m) / 2`. Consequently, `‖√n • (Ā_n⁻¹ - A⁻¹)‖` is not `O_P(1)`,
showing that Lemma 3 (Section S3) fails without a finite
second-moment assumption.

## Main declarations

* `Papers.arxiv_2510_22464.heavyTailMeasure`: symmetric discrete probability measure on `ℝ`
  placing weight `(7 / 16) * (1 / 8) ^ k` at each of `± 4 ^ k`.
* `Papers.arxiv_2510_22464.heavyTailSeqMeasure`: countably infinite product measure
  `Measure.infinitePi (Function.const ℕ heavyTailMeasure)` on `ℕ → ℝ`.
* `Papers.arxiv_2510_22464.heavyTailMatrixSeq`: i.i.d. `1 × 1` random matrix sequence
  `Matrix.of fun _ _ ↦ 1 + ω l`.
* `Papers.arxiv_2510_22464.heavyTail_matrixInv_counterexample`: bundles all stated hypotheses of
  Lemma 3 plus invertibility of `1`, the `≥ 1 / 8`
  invertible-event lower bound at `n = 8 ^ m`, and `¬ ProbabilityTheory.IsBigOInProbability ...`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{prop:tight-matrix-inv}` (Lemma 3, Section S3; cited as Proposition 3 at
  `arxiv.tex:1320`): `heavyTail_matrixInv_counterexample` demonstrates that the finite
  second-moment hypothesis in `isBigOInProbability_sqrt_mul_matrix_inv_sub` cannot be omitted.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`): Lemma 3
(`\label{prop:tight-matrix-inv}`, Section S3) as stated omits the finite second-moment condition
needed for the matrix CLT step.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

/-! ### 1. Symmetric Heavy-Tailed Marginal Law -/

/-- Discrete symmetric heavy-tailed probability measure on `ℝ` assigning mass
`(7 / 16) * (1 / 8) ^ k` to each of `4 ^ k` and `-(4 ^ k)` for `k : ℕ`. -/
noncomputable def heavyTailMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) •
      (Measure.dirac ((4 : ℝ) ^ k) + Measure.dirac (-((4 : ℝ) ^ k)))

/-- Unfolding lemma for `heavyTailMeasure`. -/
theorem heavyTailMeasure_def :
    heavyTailMeasure =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) •
          (Measure.dirac ((4 : ℝ) ^ k) + Measure.dirac (-((4 : ℝ) ^ k))) := by rfl

private lemma heavyTailMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    heavyTailMeasure s =
      ∑' k : ℕ, ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) *
        (s.indicator 1 ((4 : ℝ) ^ k) + s.indicator 1 (-((4 : ℝ) ^ k))) := by
  rw [heavyTailMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun k ↦ ?_
  rw [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, mul_add]

private lemma tsum_seven_eighths_geom :
    ∑' k : ℕ, (7 / 8 : ℝ) * (1 / 8 : ℝ) ^ k = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma summable_seven_eighths_geom :
    Summable fun k : ℕ ↦ (7 / 8 : ℝ) * (1 / 8 : ℝ) ^ k :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

/-- `heavyTailMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_heavyTailMeasure : IsProbabilityMeasure heavyTailMeasure := by
  constructor
  rw [heavyTailMeasure_apply MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) *
        (Set.univ.indicator (1 : ℝ → ℝ≥0∞) ((4 : ℝ) ^ k) +
          Set.univ.indicator (1 : ℝ → ℝ≥0∞) (-((4 : ℝ) ^ k))) =
      ENNReal.ofReal ((7 / 8 : ℝ) * (1 / 8 : ℝ) ^ k) := fun k ↦ by
    simp only [Set.indicator_univ, Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_seven_eighths_geom,
    tsum_seven_eighths_geom, ENNReal.ofReal_one]

private lemma heavyTailMeasure_map_neg :
    heavyTailMeasure.map Neg.neg = heavyTailMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    heavyTailMeasure_apply (measurable_neg hs), heavyTailMeasure_apply hs]
  refine tsum_congr fun k ↦ ?_
  congr 1
  by_cases h1 : (4 : ℝ) ^ k ∈ s <;> by_cases h2 : -((4 : ℝ) ^ k) ∈ s <;>
    simp [Set.indicator, h1, h2, add_comm]

private lemma integrable_id_heavyTailMeasure : Integrable (id : ℝ → ℝ) heavyTailMeasure := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, heavyTailMeasure_def, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      ∫⁻ z, ‖id z‖ₑ ∂(ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) •
        (Measure.dirac ((4 : ℝ) ^ k) + Measure.dirac (-((4 : ℝ) ^ k)))) =
      ENNReal.ofReal ((7 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) := fun k ↦ by
    rw [lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _ measurable_id.eNorm, lintegral_dirac' _ measurable_id.eNorm]
    simp only [id_eq, smul_eq_mul, eNorm_neg,
      Real.eNorm_eq_ofReal (by positivity : 0 ≤ (4 : ℝ) ^ k)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (1 / 8 : ℝ) ^ k * ((4 : ℝ) ^ k + (4 : ℝ) ^ k) = 2 * (1 / 2 : ℝ) ^ k := by
      calc
        (1 / 8 : ℝ) ^ k * ((4 : ℝ) ^ k + (4 : ℝ) ^ k)
          = 2 * ((1 / 8 : ℝ) * 4) ^ k := by rw [mul_pow]; ring
        _ = 2 * (1 / 2 : ℝ) ^ k := by norm_num
    linarith
  simp_rw [hterm]
  have hsum : Summable fun k : ℕ ↦ (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private lemma integral_id_heavyTailMeasure : ∫ z, z ∂heavyTailMeasure = 0 := by
  have hsym : ∫ z, z ∂heavyTailMeasure = ∫ z, -z ∂heavyTailMeasure := by
    calc
      ∫ z, z ∂heavyTailMeasure
        = ∫ z, z ∂(heavyTailMeasure.map Neg.neg) := by rw [heavyTailMeasure_map_neg]
      _ = ∫ z, -z ∂heavyTailMeasure :=
          integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
  rw [integral_neg] at hsym
  linarith

private lemma heavyTailMeasure_tail_ge (m : ℕ) :
    ENNReal.ofReal ((1 / 8 : ℝ) ^ m) ≤ heavyTailMeasure {z : ℝ | (4 : ℝ) ^ m ≤ |z|} := by
  have hmeas : MeasurableSet {z : ℝ | (4 : ℝ) ^ m ≤ |z|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [heavyTailMeasure_apply hmeas]
  have hshift :
      ∑' k : ℕ, ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ (k + m)) *
          ({z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator 1 ((4 : ℝ) ^ (k + m)) +
            {z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator 1 (-((4 : ℝ) ^ (k + m)))) ≤
        ∑' k : ℕ, ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) *
          ({z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator 1 ((4 : ℝ) ^ k) +
            {z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator 1 (-((4 : ℝ) ^ k))) :=
    tsum_comp_le_tsum_of_injective (add_left_injective m)
      (fun k ↦ ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) *
        ({z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator 1 ((4 : ℝ) ^ k) +
          {z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator 1 (-((4 : ℝ) ^ k))))
  refine le_trans ?_ hshift
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((7 / 16 : ℝ) * (1 / 8 : ℝ) ^ (k + m)) *
        ({z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator (1 : ℝ → ℝ≥0∞) ((4 : ℝ) ^ (k + m)) +
          {z : ℝ | (4 : ℝ) ^ m ≤ |z|}.indicator (1 : ℝ → ℝ≥0∞) (-((4 : ℝ) ^ (k + m)))) =
      ENNReal.ofReal ((1 / 8 : ℝ) ^ m * ((7 / 8 : ℝ) * (1 / 8 : ℝ) ^ k)) := fun k ↦ by
    have hpow : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (k + m) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left m k)
    have hmem1 : (4 : ℝ) ^ (k + m) ∈ {z : ℝ | (4 : ℝ) ^ m ≤ |z|} := by
      simp only [Set.mem_ofPred_eq, abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ (k + m))]
      exact hpow
    have hmem2 : -((4 : ℝ) ^ (k + m)) ∈ {z : ℝ | (4 : ℝ) ^ m ≤ |z|} := by
      simp only [Set.mem_ofPred_eq, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ (k + m))]
      exact hpow
    simp only [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_add]
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
    (summable_seven_eighths_geom.mul_left _),
    tsum_mul_left, tsum_seven_eighths_geom, mul_one]

/-! ### 2. Countable Product Space, Symmetry, and Matrix Sequence -/

/-- Countable product probability measure on `ℕ → ℝ` with i.i.d. `heavyTailMeasure` coordinates. -/
noncomputable def heavyTailSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (Function.const ℕ heavyTailMeasure)

/-- Unfolding lemma for `heavyTailSeqMeasure`. -/
theorem heavyTailSeqMeasure_def :
    heavyTailSeqMeasure = Measure.infinitePi (Function.const ℕ heavyTailMeasure) := by rfl

/-- I.i.d. `1 × 1` heavy-tailed random matrix sequence with entries `1 + ω l`. -/
def heavyTailMatrixSeq (l : ℕ) (ω : ℕ → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 + ω l

/-- Unfolding lemma for `heavyTailMatrixSeq`. -/
theorem heavyTailMatrixSeq_def (l : ℕ) (ω : ℕ → ℝ) :
    heavyTailMatrixSeq l ω = Matrix.of fun _ _ ↦ 1 + ω l := by rfl

private lemma isProbabilityMeasure_heavyTailSeqMeasure :
    IsProbabilityMeasure heavyTailSeqMeasure := by
  have : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ heavyTailMeasure i) :=
    fun _ ↦ isProbabilityMeasure_heavyTailMeasure
  rw [heavyTailSeqMeasure_def]
  infer_instance

private lemma measurePreserving_piMap_heavyTail (f : ℕ → ℝ → ℝ)
    (hf : ∀ i, MeasurePreserving (f i) heavyTailMeasure heavyTailMeasure) :
    MeasurePreserving (fun (ω : ℕ → ℝ) i ↦ f i (ω i)) heavyTailSeqMeasure heavyTailSeqMeasure := by
  have : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ heavyTailMeasure i) :=
    fun _ ↦ isProbabilityMeasure_heavyTailMeasure
  have hmeas : Measurable fun (ω : ℕ → ℝ) i ↦ f i (ω i) :=
    Measurable.of_eval fun i ↦ (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  rw [heavyTailSeqMeasure_def,
    Measure.infinitePi_map_pi (Function.const ℕ heavyTailMeasure) (fun i ↦ (hf i).measurable)]
  congr 1
  ext i s
  exact congrArg (fun μ ↦ μ s) (hf i).map_eq

private lemma measurePreserving_flipCoord (l : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ Function.update ω l (-ω l))
      heavyTailSeqMeasure heavyTailSeqMeasure := by
  have hfn : (fun ω : ℕ → ℝ ↦ Function.update ω l (-ω l)) =
      fun ω i ↦ (if i = l then Neg.neg else id) (ω i) := by
    ext ω i
    by_cases hi : i = l
    · subst hi; simp
    · simp [hi]
  rw [hfn]
  refine measurePreserving_piMap_heavyTail _ fun i ↦ ?_
  split_ifs
  · exact ⟨measurable_neg, heavyTailMeasure_map_neg⟩
  · exact MeasurePreserving.id heavyTailMeasure

private lemma measurePreserving_flipAll :
    MeasurePreserving (fun (ω : ℕ → ℝ) i ↦ -ω i)
      heavyTailSeqMeasure heavyTailSeqMeasure :=
  measurePreserving_piMap_heavyTail (fun _ ↦ Neg.neg)
    fun _ ↦ ⟨measurable_neg, heavyTailMeasure_map_neg⟩

private lemma heavyTailMatrixSeq_hypotheses :
    IsProbabilityMeasure heavyTailSeqMeasure ∧
      iIndepFun heavyTailMatrixSeq heavyTailSeqMeasure ∧
      (∀ l, IdentDistrib (heavyTailMatrixSeq l) (heavyTailMatrixSeq 0)
        heavyTailSeqMeasure heavyTailSeqMeasure) ∧
      (∀ l u v, Measurable fun ω ↦ heavyTailMatrixSeq l ω u v) ∧
      (∀ u v, Integrable (fun ω ↦ heavyTailMatrixSeq 0 ω u v) heavyTailSeqMeasure) ∧
      (∀ u v, ∫ ω, heavyTailMatrixSeq 0 ω u v ∂heavyTailSeqMeasure =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) u v) ∧
      IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ heavyTailMeasure i) :=
    fun _ ↦ isProbabilityMeasure_heavyTailMeasure
  have : IsProbabilityMeasure heavyTailSeqMeasure := isProbabilityMeasure_heavyTailSeqMeasure
  let φ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ Matrix.of fun _ _ ↦ 1 + x
  have hφ_meas : Measurable φ :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_const.add measurable_id
  have hseq_eq : ∀ l, heavyTailMatrixSeq l = φ ∘ fun ω : ℕ → ℝ ↦ ω l := fun l ↦ by
    ext ω u v
    simp [heavyTailMatrixSeq_def, φ]
  have hindep_coord : iIndepFun (fun l (ω : ℕ → ℝ) ↦ ω l) heavyTailSeqMeasure :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (Function.const ℕ heavyTailMeasure)
  have hindep : iIndepFun heavyTailMatrixSeq heavyTailSeqMeasure := by
    have hcomp := hindep_coord.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    convert hcomp using 1
    ext l ω u v
    simp [hseq_eq]
  have hmp_eval : ∀ l, MeasurePreserving (Function.eval l) heavyTailSeqMeasure heavyTailMeasure :=
    fun l ↦ measurePreserving_eval_infinitePi (Function.const ℕ heavyTailMeasure) l
  have hident : ∀ l, IdentDistrib (heavyTailMatrixSeq l) (heavyTailMatrixSeq 0)
      heavyTailSeqMeasure heavyTailSeqMeasure := fun l ↦ by
    have hcoord : IdentDistrib (fun ω : ℕ → ℝ ↦ ω l) (fun ω : ℕ → ℝ ↦ ω 0)
        heavyTailSeqMeasure heavyTailSeqMeasure :=
      ⟨(measurable_pi_apply l).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [(hmp_eval l).map_eq, (hmp_eval 0).map_eq]⟩
    simpa only [hseq_eq] using hcoord.comp hφ_meas
  have hmeas : ∀ l u v, Measurable fun ω ↦ heavyTailMatrixSeq l ω u v := fun l u v ↦ by
    simp only [heavyTailMatrixSeq_def, Matrix.of_apply]
    exact measurable_const.add (measurable_pi_apply l)
  have hint_coord : Integrable (fun ω : ℕ → ℝ ↦ ω 0) heavyTailSeqMeasure :=
    (hmp_eval 0).integrable_comp_of_integrable integrable_id_heavyTailMeasure
  have hint : ∀ u v, Integrable (fun ω ↦ heavyTailMatrixSeq 0 ω u v) heavyTailSeqMeasure :=
    fun u v ↦ by
      simp only [heavyTailMatrixSeq_def, Matrix.of_apply]
      exact (integrable_const (1 : ℝ)).add hint_coord
  have hmean : ∀ u v, ∫ ω, heavyTailMatrixSeq 0 ω u v ∂heavyTailSeqMeasure =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) u v := fun u v ↦ by
    have hu : u = 0 := Fin.eq_zero u
    have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    simp only [heavyTailMatrixSeq_def, Matrix.of_apply, Matrix.one_apply_eq]
    rw [integral_add (integrable_const (1 : ℝ)) hint_coord, integral_const,
      probReal_univ, one_smul]
    have hzero : ∫ ω, ω 0 ∂heavyTailSeqMeasure = 0 := by
      have hmap : ∫ z, z ∂(heavyTailSeqMeasure.map (Function.eval 0)) =
          ∫ ω, ω 0 ∂heavyTailSeqMeasure :=
        integral_map (measurable_pi_apply 0).aemeasurable measurable_id.aestronglyMeasurable
      rw [(hmp_eval 0).map_eq] at hmap
      rw [← hmap, integral_id_heavyTailMeasure]
    linarith
  exact ⟨isProbabilityMeasure_heavyTailSeqMeasure, hindep, hident, hmeas, hint, hmean, isUnit_one⟩

/-! ### 3. Symmetrization Lower Bound on Partial Sums -/

private lemma partialSum_tail_prob_ge (m : ℕ) :
    (1 / 8 : ℝ) ≤ heavyTailSeqMeasure.real
      {ω : ℕ → ℝ | (4 : ℝ) ^ m ≤ ∑ i ∈ Finset.range (8 ^ m), ω i} := by
  have : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ heavyTailMeasure i) :=
    fun _ ↦ isProbabilityMeasure_heavyTailMeasure
  have : IsProbabilityMeasure heavyTailMeasure := isProbabilityMeasure_heavyTailMeasure
  have : IsProbabilityMeasure heavyTailSeqMeasure := isProbabilityMeasure_heavyTailSeqMeasure
  let n : ℕ := 8 ^ m
  let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, ω i
  let E : ℕ → Set (ℕ → ℝ) := fun l ↦ {ω | (∀ i < l, |ω i| < (4 : ℝ) ^ m) ∧ (4 : ℝ) ^ m ≤ |ω l|}
  let A : Set (ℕ → ℝ) := {ω | (4 : ℝ) ^ m ≤ |S ω|}
  let B : Set (ℕ → ℝ) := {ω | (4 : ℝ) ^ m ≤ S ω}
  let U : Set (ℕ → ℝ) := {ω | ∃ i < n, (4 : ℝ) ^ m ≤ |ω i|}
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hS_meas)
  have hB_meas : MeasurableSet B := measurableSet_le measurable_const hS_meas
  have hE_meas : ∀ l, MeasurableSet (E l) := fun l ↦ by
    have h1 : MeasurableSet {ω : ℕ → ℝ | ∀ i < l, |ω i| < (4 : ℝ) ^ m} := by
      have heq : {ω : ℕ → ℝ | ∀ i < l, |ω i| < (4 : ℝ) ^ m} =
          ⋂ i ∈ Finset.range l, {ω : ℕ → ℝ | |ω i| < (4 : ℝ) ^ m} := by
        ext ω; simp [Finset.mem_range]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
    exact h1.inter
      (measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply l)))
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) E := by
    intro l₁ _ l₂ _ hne
    change Disjoint (E l₁) (E l₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_le_of_gt (h2.1 l₁ hlt) h1.2
    · exact not_le_of_gt (h1.1 l₂ hgt) h2.2
  have hU_eq : ⋃ l ∈ Finset.range n, E l = U := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, E, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl, _, hge⟩
      exact ⟨l, hl, hge⟩
    · intro hex
      classical
      have hex' : ∃ i, (4 : ℝ) ^ m ≤ |ω i| := let ⟨i, _, hi⟩ := hex; ⟨i, hi⟩
      let l := Nat.find hex'
      have hl_spec : (4 : ℝ) ^ m ≤ |ω l| := Nat.find_spec hex'
      have hl_lt : l < n := by
        rcases hex with ⟨i, hi_lt, hi_ge⟩
        exact lt_of_le_of_lt (Nat.find_min' hex' hi_ge) hi_lt
      refine ⟨l, hl_lt, fun i hi ↦ ?_, hl_spec⟩
      exact lt_of_not_ge (Nat.find_min hex' hi)
  have hU_meas : MeasurableSet U := by
    rw [← hU_eq]
    exact Finset.measurableSet_biUnion _ fun l _ ↦ hE_meas l
  have hflip_bound : ∀ l ∈ Finset.range n,
      heavyTailSeqMeasure (E l) ≤ 2 * heavyTailSeqMeasure (E l ∩ A) := fun l hl ↦ by
    let φ : (ℕ → ℝ) → (ℕ → ℝ) := fun ω ↦ Function.update ω l (-ω l)
    have hsub : E l ⊆ (E l ∩ A) ∪ (φ ⁻¹' (E l ∩ A)) := by
      intro ω hω
      have hφE : φ ω ∈ E l := by
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · simpa [φ, ne_of_lt hi] using hω.1 i hi
        · simpa [φ] using hω.2
      have hdiff : S ω - S (φ ω) = 2 * ω l := by
        simp only [S, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single l]
        · simp [φ]; ring
        · intro i _ hil
          simp [φ, hil]
        · intro hl_abs
          exact absurd hl hl_abs
      have htri : 2 * (4 : ℝ) ^ m ≤ |S ω| + |S (φ ω)| := by
        calc
          2 * (4 : ℝ) ^ m ≤ 2 * |ω l| := by linarith [hω.2]
          _ = |2 * ω l| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = |S ω - S (φ ω)| := by rw [hdiff]
          _ ≤ |S ω| + |S (φ ω)| := abs_sub _ _
      by_cases hA : (4 : ℝ) ^ m ≤ |S ω|
      · exact Or.inl ⟨hω, hA⟩
      · refine Or.inr ⟨hφE, ?_⟩
        change (4 : ℝ) ^ m ≤ |S (φ ω)|
        linarith
    calc
      heavyTailSeqMeasure (E l)
        ≤ heavyTailSeqMeasure ((E l ∩ A) ∪ (φ ⁻¹' (E l ∩ A))) := measure_mono hsub
      _ ≤ heavyTailSeqMeasure (E l ∩ A) + heavyTailSeqMeasure (φ ⁻¹' (E l ∩ A)) :=
          measure_union_le _ _
      _ = heavyTailSeqMeasure (E l ∩ A) + heavyTailSeqMeasure (E l ∩ A) := by
          rw [(measurePreserving_flipCoord l).measure_preimage
            ((hE_meas l).inter hA_meas).nullMeasurableSet]
      _ = 2 * heavyTailSeqMeasure (E l ∩ A) := by rw [two_mul]
  have hU_le_A : heavyTailSeqMeasure U ≤ 2 * heavyTailSeqMeasure A := by
    rw [← hU_eq, measure_biUnion_finset hE_disj (fun l _ ↦ hE_meas l)]
    have hEA_disj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun l ↦ E l ∩ A) :=
      fun l₁ h1 l₂ h2 hne ↦ (hE_disj h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
    calc
      ∑ l ∈ Finset.range n, heavyTailSeqMeasure (E l)
        ≤ ∑ l ∈ Finset.range n, 2 * heavyTailSeqMeasure (E l ∩ A) :=
          Finset.sum_le_sum hflip_bound
      _ = 2 * ∑ l ∈ Finset.range n, heavyTailSeqMeasure (E l ∩ A) := by
          rw [← Finset.mul_sum]
      _ = 2 * heavyTailSeqMeasure (⋃ l ∈ Finset.range n, (E l ∩ A)) := by
          rw [measure_biUnion_finset hEA_disj (fun l _ ↦ (hE_meas l).inter hA_meas)]
      _ ≤ 2 * heavyTailSeqMeasure A := by
          gcongr
          exact Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hA_le_B : heavyTailSeqMeasure A ≤ 2 * heavyTailSeqMeasure B := by
    let ψ : (ℕ → ℝ) → (ℕ → ℝ) := fun ω i ↦ -ω i
    have hsub : A ⊆ B ∪ ψ ⁻¹' B := by
      intro ω hω
      by_cases hnonneg : 0 ≤ S ω
      · left
        simpa [A, B, abs_of_nonneg hnonneg] using hω
      · right
        have hSneg : S (ψ ω) = -S ω := by simp [S, ψ, Finset.sum_neg_distrib]
        have habs : |S ω| = -S ω := abs_of_neg (lt_of_not_ge hnonneg)
        simpa [A, B, hSneg, habs] using hω
    calc
      heavyTailSeqMeasure A
        ≤ heavyTailSeqMeasure (B ∪ ψ ⁻¹' B) := measure_mono hsub
      _ ≤ heavyTailSeqMeasure B + heavyTailSeqMeasure (ψ ⁻¹' B) := measure_union_le _ _
      _ = heavyTailSeqMeasure B + heavyTailSeqMeasure B := by
          rw [measurePreserving_flipAll.measure_preimage hB_meas.nullMeasurableSet]
      _ = 2 * heavyTailSeqMeasure B := by rw [two_mul]
  have hU_compl : heavyTailSeqMeasure Uᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    let T : Set ℝ := {z : ℝ | (4 : ℝ) ^ m ≤ |z|}
    have hT_meas : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
    have hUc_eq : Uᶜ = Set.pi (↑(Finset.range n)) (fun _ ↦ Tᶜ) := by
      ext ω
      simp [U, T, Set.mem_pi]
    rw [hUc_eq, heavyTailSeqMeasure_def,
      Measure.infinitePi_pi (Function.const ℕ heavyTailMeasure) (fun _ _ ↦ hT_meas.compl)]
    have hfactor : heavyTailMeasure Tᶜ ≤ ENNReal.ofReal (1 - (1 / 8 : ℝ) ^ m) := by
      rw [measure_compl hT_meas (measure_ne_top _ _), measure_univ]
      have htail := heavyTailMeasure_tail_ge m
      have h1 : ENNReal.ofReal (1 - (1 / 8 : ℝ) ^ m) = 1 - ENNReal.ofReal ((1 / 8 : ℝ) ^ m) := by
        rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
      rw [h1]
      exact tsub_le_tsub_left htail 1
    calc
      ∏ _i ∈ Finset.range n, heavyTailMeasure Tᶜ
        ≤ (ENNReal.ofReal (1 - (1 / 8 : ℝ) ^ m)) ^ n := by
          rw [Finset.prod_const, Finset.card_range]
          exact pow_le_pow_left' hfactor n
      _ = ENNReal.ofReal ((1 - (1 / 8 : ℝ) ^ m) ^ n) := by
          rw [ENNReal.ofReal_pow (by
            have : (1 / 8 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            linarith)]
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hbase_nonneg : 0 ≤ 1 - (1 / 8 : ℝ) ^ m := by
            have : (1 / 8 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            linarith
          have hbase_le : 1 - (1 / 8 : ℝ) ^ m ≤ Real.exp (-(n : ℝ)⁻¹) := by
            have hinv : (1 / 8 : ℝ) ^ m = (n : ℝ)⁻¹ := by
              simp [n, one_div, inv_pow]
            rw [hinv]
            linarith [Real.add_one_le_exp (-(n : ℝ)⁻¹)]
          have hpow_le : (1 - (1 / 8 : ℝ) ^ m) ^ n ≤ Real.exp (-1) := by
            calc
              (1 - (1 / 8 : ℝ) ^ m) ^ n
                ≤ (Real.exp (-(n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ hbase_nonneg hbase_le n
              _ = Real.exp ((n : ℝ) * (-(n : ℝ)⁻¹)) := by rw [← Real.exp_nat_mul]
              _ = Real.exp (-1) := by
                  congr 1
                  field_simp [hn_pos.ne']
          have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
          exact hpow_le.trans hexp_half
  have hU_real : (1 / 2 : ℝ) ≤ heavyTailSeqMeasure.real U := by
    have hcompl_real : heavyTailSeqMeasure.real Uᶜ ≤ 1 / 2 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_compl
    have hsum_real : heavyTailSeqMeasure.real U + heavyTailSeqMeasure.real Uᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hU_meas.compl, Set.union_compl_self,
        probReal_univ]
    linarith
  have hU_le_four_B : heavyTailSeqMeasure U ≤ 4 * heavyTailSeqMeasure B := by
    calc
      heavyTailSeqMeasure U ≤ 2 * heavyTailSeqMeasure A := hU_le_A
      _ ≤ 2 * (2 * heavyTailSeqMeasure B) := by gcongr
      _ = 4 * heavyTailSeqMeasure B := by rw [← mul_assoc]; norm_num
  have hreal_le : heavyTailSeqMeasure.real U ≤ 4 * heavyTailSeqMeasure.real B := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
      hU_le_four_B
    simpa [Measure.real, ENNReal.toReal_mul] using h1
  linarith

/-! ### 4. Spectral-Norm Lower Bound and Counterexample Theorem -/

private lemma abs_entry_le_l2OpNorm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    |M 0 0| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hle := Matrix.l2_opNorm_mulVec M e
  have hcoord : |M 0 0| ≤ ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (M.mulVec e.ofLp)‖ := by
    have h1 :=
      PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 1) ℝ).symm (M.mulVec e.ofLp)) (0 : Fin 1)
    have h2 : ((EuclideanSpace.equiv (Fin 1) ℝ).symm (M.mulVec e.ofLp)) 0 = M 0 0 := by
      simp [e]
    rw [h2, Real.norm_eq_abs] at h1
    exact h1
  calc
    |M 0 0| ≤ ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (M.mulVec e.ofLp)‖ := hcoord
    _ ≤ ‖M‖ * ‖e‖ := hle
    _ = ‖M‖ := by rw [he, mul_one]

private lemma heavyTail_event_pointwise (m : ℕ) {ω : ℕ → ℝ}
    (hω : (4 : ℝ) ^ m ≤ ∑ l ∈ Finset.range (8 ^ m), ω l) :
    IsUnit ((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω) ∧
      Real.sqrt (2 ^ m) / 2 ≤
        ‖Real.sqrt (8 ^ m : ℝ) •
          (((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω)⁻¹ -
            (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖ := by
  let A_bar : Matrix (Fin 1) (Fin 1) ℝ :=
    (8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω
  let x : ℝ := (8 ^ m : ℝ)⁻¹ * ∑ l ∈ Finset.range (8 ^ m), ω l
  have h8_pos : (0 : ℝ) < (8 : ℝ) ^ m := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hA_entry : A_bar 0 0 = 1 + x := by
    simp only [A_bar, Matrix.smul_apply, Matrix.sum_apply, heavyTailMatrixSeq_def, Matrix.of_apply,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, mul_add]
    have hcard : ((8 ^ m : ℕ) : ℝ) = (8 : ℝ) ^ m := by push_cast; rfl
    rw [hcard, inv_mul_cancel₀ h8_pos.ne']
  have hx_ge : ((2 : ℝ) ^ m)⁻¹ ≤ x := by
    calc
      ((2 : ℝ) ^ m)⁻¹ = (8 ^ m : ℝ)⁻¹ * (4 : ℝ) ^ m := by
        have h8 : (8 : ℝ) ^ m = (2 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        rw [h8, mul_inv]
        field_simp [h2_pos.ne']
      _ ≤ (8 ^ m : ℝ)⁻¹ * ∑ l ∈ Finset.range (8 ^ m), ω l :=
        mul_le_mul_of_nonneg_left hω (by positivity)
  have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr h2_pos) hx_ge
  have h1x_pos : 0 < 1 + x := by linarith
  have hunit : IsUnit A_bar := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, hA_entry]
    exact h1x_pos.ne'.isUnit
  have hinv_entry : A_bar⁻¹ 0 0 = (1 + x)⁻¹ := by
    have hmul : A_bar⁻¹ * A_bar = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have h00 : (A_bar⁻¹ * A_bar) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by rw [hmul]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq, hA_entry] at h00
    exact eq_inv_of_mul_eq_one_left h00
  have hdiff_abs : x / (1 + x) = |A_bar⁻¹ 0 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ 0 0| := by
    rw [hinv_entry, inv_one, Matrix.one_apply_eq]
    have heq : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by
      field_simp [h1x_pos.ne']
      ring
    rw [heq, abs_neg, abs_of_pos (div_pos hx_pos h1x_pos)]
  have hfrac_ge : (2 * (2 : ℝ) ^ m)⁻¹ ≤ x / (1 + x) := by
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hinv_le : x⁻¹ ≤ (2 : ℝ) ^ m := by
      have := inv_anti₀ (inv_pos.mpr h2_pos) hx_ge
      simpa using this
    have hdenom : 1 + x⁻¹ ≤ 2 * (2 : ℝ) ^ m := by linarith
    have heq : x / (1 + x) = (1 + x⁻¹)⁻¹ := by
      field_simp [hx_pos.ne', h1x_pos.ne']
      ring
    rw [heq]
    exact inv_anti₀ (by positivity) hdenom
  have hsqrt8 : Real.sqrt (8 ^ m : ℝ) = Real.sqrt (2 ^ m) * (2 : ℝ) ^ m := by
    have h8 : (8 ^ m : ℝ) = (2 ^ m : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, ← pow_mul]
      congr 1
      ring
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq h2_pos.le]
  refine ⟨hunit, ?_⟩
  have hnorm_ge : Real.sqrt (8 ^ m : ℝ) * (x / (1 + x)) ≤
      ‖Real.sqrt (8 ^ m : ℝ) • (A_bar⁻¹ - (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖ := by
    have hentry := abs_entry_le_l2OpNorm_fin1
      (Real.sqrt (8 ^ m : ℝ) • (A_bar⁻¹ - (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹))
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), ← hdiff_abs] at hentry
    exact hentry
  calc
    Real.sqrt (2 ^ m) / 2
      = Real.sqrt (8 ^ m : ℝ) * (2 * (2 : ℝ) ^ m)⁻¹ := by
        rw [hsqrt8]
        field_simp [h2_pos.ne']
    _ ≤ Real.sqrt (8 ^ m : ℝ) * (x / (1 + x)) :=
        mul_le_mul_of_nonneg_left hfrac_ge (Real.sqrt_nonneg _)
    _ ≤ ‖Real.sqrt (8 ^ m : ℝ) • (A_bar⁻¹ - (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖ := hnorm_ge

/-- Sharp counterexample to sample-matrix-inverse `O_P(1)` tightness without a finite second-moment
hypothesis: `heavyTailMatrixSeq` is an i.i.d. integrable `1 × 1` matrix sequence with invertible
expectation `1`, yet at every `n = 8 ^ m` an event of probability at least `1 / 8` has strictly
invertible sample mean and `‖√n • (Ā_n⁻¹ - 1⁻¹)‖ ≥ √(2 ^ m) / 2`, so `‖√n • (Ā_n⁻¹ - 1⁻¹)‖` is
not `O_P(1)`. -/
theorem heavyTail_matrixInv_counterexample :
    IsProbabilityMeasure heavyTailSeqMeasure ∧
      iIndepFun heavyTailMatrixSeq heavyTailSeqMeasure ∧
      (∀ l, IdentDistrib (heavyTailMatrixSeq l) (heavyTailMatrixSeq 0)
        heavyTailSeqMeasure heavyTailSeqMeasure) ∧
      (∀ l u v, Measurable fun ω ↦ heavyTailMatrixSeq l ω u v) ∧
      (∀ u v, Integrable (fun ω ↦ heavyTailMatrixSeq 0 ω u v) heavyTailSeqMeasure) ∧
      (∀ u v, ∫ ω, heavyTailMatrixSeq 0 ω u v ∂heavyTailSeqMeasure =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) u v) ∧
      IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (∀ m : ℕ, (1 / 8 : ℝ) ≤ heavyTailSeqMeasure.real
        {ω | IsUnit ((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω) ∧
          Real.sqrt (2 ^ m) / 2 ≤
            ‖Real.sqrt (8 ^ m : ℝ) •
              (((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω)⁻¹ -
                (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖}) ∧
      ¬ ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ heavyTailSeqMeasure)
        (fun (n : ℕ) ω ↦
          ‖Real.sqrt (n : ℝ) •
            (((n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, heavyTailMatrixSeq l ω)⁻¹ -
              (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖)
        (fun _ ↦ 1) := by
  have : IsProbabilityMeasure heavyTailSeqMeasure := isProbabilityMeasure_heavyTailSeqMeasure
  rcases heavyTailMatrixSeq_hypotheses with ⟨hprob, hindep, hident, hmeas, hint, hmean, hunit⟩
  have hlower : ∀ m : ℕ, (1 / 8 : ℝ) ≤ heavyTailSeqMeasure.real
      {ω | IsUnit ((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω) ∧
        Real.sqrt (2 ^ m) / 2 ≤
          ‖Real.sqrt (8 ^ m : ℝ) •
            (((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω)⁻¹ -
              (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖} := fun m ↦
    (partialSum_tail_prob_ge m).trans
      (measureReal_mono (fun _ hω ↦ heavyTail_event_pointwise m hω) (measure_ne_top _ _))
  refine ⟨hprob, hindep, hident, hmeas, hint, hmean, hunit, hlower, ?_⟩
  intro hbigO
  rw [ProbabilityTheory.isBigOInProbability_def] at hbigO
  obtain ⟨M, hM_pos, hM_tail⟩ := hbigO (1 / 16 : ℝ) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * M) ^ 2)
  have h2m_gt : (2 * M) ^ 2 < (2 : ℝ) ^ m := by
    have hnat : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    exact hm.trans hnat
  have hM_lt : M < Real.sqrt (2 ^ m) / 2 := by
    have h2M : 2 * M < Real.sqrt (2 ^ m) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * M)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h2m_gt
    linarith
  have htail := hM_tail (8 ^ m)
  have hsub :
      {ω | IsUnit ((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω) ∧
        Real.sqrt (2 ^ m) / 2 ≤
          ‖Real.sqrt (8 ^ m : ℝ) •
            (((8 ^ m : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω)⁻¹ -
              (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖} ⊆
      {ω | M * |(1 : ℝ)| <
        |‖Real.sqrt ((8 ^ m : ℕ) : ℝ) •
          ((((8 ^ m : ℕ) : ℝ)⁻¹ • ∑ l ∈ Finset.range (8 ^ m), heavyTailMatrixSeq l ω)⁻¹ -
            (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, abs_norm]
    have hcast : ((8 ^ m : ℕ) : ℝ) = (8 ^ m : ℝ) := by push_cast; rfl
    rw [hcast]
    exact lt_of_lt_of_le hM_lt hω.2
  have h1 : (1 / 8 : ℝ) ≤ 1 / 16 :=
    (hlower m).trans ((measureReal_mono hsub (measure_ne_top _ _)).trans htail)
  linarith

end Papers.arxiv_2510_22464
