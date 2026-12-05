module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Multinomial Finite-Reads Noise Model on the Standard Simplex

Formalization of Proposition `prop:finite-reads` (`arXiv:2505.04168v2`,
`main.tex:188-194, 913-933, 2170-2221`) on the canonical Euclidean `L²` standard simplex
`Optimization.stdSimplex (Fin d)` under standard Lean axioms:
1. Multinomial finite-reads sampling (`multinomialReadMeasure`, `multinomialReadKernel`,
   `multinomialReadBlockKernel`) and exact Euclidean `L²`/`L¹` variance bounds
   (`integral_dist_sq_multinomialReadMeasure_eq`, `integral_dist_sq_multinomialReadMeasure_le`,
   `integral_dist_multinomialReadMeasure_le`).
2. Uniform low-read tail concentration for balanced deterministic reads
   (`balancedReads_tendsto_zero`) and multinomial uniform cell reads
   (`multinomialUniformReads_tendsto_zero`).
-/

public section

namespace Papers.arxiv_2505_04168

open Convexity Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Multinomial Finite-Reads Sampling on the Standard Simplex -/

section MultinomialReads

/-- Exact squared Euclidean `L²` distance on `Optimization.stdSimplex (Fin d)`. -/
theorem dist_sq_stdSimplex_eq {d : ℕ} (w v : Optimization.stdSimplex (Fin d)) :
    dist w v ^ 2 = ∑ i : Fin d, (w.1 i - v.1 i) ^ 2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Diameter bound on the Euclidean simplex `Optimization.stdSimplex (Fin d)`:
`dist w v ≤ √2`. -/
theorem dist_stdSimplex_le_sqrt_two {d : ℕ} (w v : Optimization.stdSimplex (Fin d)) :
    dist w v ≤ Real.sqrt 2 := by
  have hw := Optimization.mem_stdSimplex_iff.1 w.2
  have hv := Optimization.mem_stdSimplex_iff.1 v.2
  have hsq : dist w v ^ 2 ≤ 2 := by
    rw [dist_sq_stdSimplex_eq]
    calc ∑ i : Fin d, (w.1 i - v.1 i) ^ 2
        ≤ ∑ i : Fin d, (w.1 i + v.1 i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hw1 : w.1 i ≤ 1 :=
            (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
          have hv1 : v.1 i ≤ 1 :=
            (Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)).trans_eq hv.2
          nlinarith [hw.1 i, hv.1 i]
      _ = (∑ i : Fin d, w.1 i) + ∑ i : Fin d, v.1 i := Finset.sum_add_distrib
      _ = 2 := by rw [hw.2, hv.2]; norm_num
  exact Real.le_sqrt_of_sq_le hsq

/-- Standard basis vertex `EuclideanSpace.single i 1` lies in `Optimization.stdSimplex (Fin d)`. -/
theorem single_mem_stdSimplex {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ Optimization.stdSimplex (Fin d) := by
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num
  · simp [EuclideanSpace.single, PiLp.single_apply]

/-- View a point `v` of `Optimization.stdSimplex (Fin d)` as a
`Convexity.StdSimplex NNReal (Fin d)` weight vector for
`TauCeti.Probability.multinomialMeasure`. -/
noncomputable def toStdSimplexNNReal {d : ℕ} (v : Optimization.stdSimplex (Fin d)) :
    Convexity.StdSimplex NNReal (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    NNReal.mk (v.1 i) ((Optimization.mem_stdSimplex_iff.1 v.2).1 i)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one]
    exact (Optimization.mem_stdSimplex_iff.1 v.2).2

/-- Definitional unfolding of `toStdSimplexNNReal`. -/
theorem toStdSimplexNNReal_def {d : ℕ} (v : Optimization.stdSimplex (Fin d)) :
    (toStdSimplexNNReal v).weights = Finsupp.equivFunOnFinite.symm fun i ↦
      NNReal.mk (v.1 i) ((Optimization.mem_stdSimplex_iff.1 v.2).1 i) := by rfl

/-- Coordinate coercion of `toStdSimplexNNReal`. -/
@[simp]
theorem coe_toStdSimplexNNReal {d : ℕ} (v : Optimization.stdSimplex (Fin d)) (i : Fin d) :
    ((toStdSimplexNNReal v).weights i : ℝ) = v.1 i := by rfl

/-- Normalize a multinomial read-count vector `k : Fin d → ℕ` into
`Optimization.stdSimplex (Fin d)` by `WithLp.toLp 2 (fun i ↦ (k i : ℝ) / r)` when `0 < r` and
`∑ i, k i = r`, and the `0`-th vertex `EuclideanSpace.single 0 1` otherwise. -/
noncomputable def normalizeCounts {d : ℕ} [NeZero d] (r : ℕ) (k : Fin d → ℕ) :
    Optimization.stdSimplex (Fin d) :=
  if h : 0 < r ∧ ∑ i, k i = r then
    ⟨WithLp.toLp 2 fun i ↦ (k i : ℝ) / r, Optimization.mem_stdSimplex_iff.2 ⟨fun _ ↦ by
      positivity, by
      change ∑ i : Fin d, (k i : ℝ) / (r : ℝ) = 1
      rw [← Finset.sum_div, ← Nat.cast_sum, h.2, div_self (Nat.cast_ne_zero.2 h.1.ne')]⟩⟩
  else
    ⟨EuclideanSpace.single (0 : Fin d) (1 : ℝ), single_mem_stdSimplex 0⟩

/-- Definitional unfolding of `normalizeCounts`. -/
theorem normalizeCounts_def {d : ℕ} [NeZero d] (r : ℕ) (k : Fin d → ℕ) :
    normalizeCounts r k =
      if h : 0 < r ∧ ∑ i, k i = r then
        ⟨WithLp.toLp 2 fun i ↦ (k i : ℝ) / r, Optimization.mem_stdSimplex_iff.2 ⟨fun _ ↦ by
          positivity, by
          change ∑ i : Fin d, (k i : ℝ) / (r : ℝ) = 1
          rw [← Finset.sum_div, ← Nat.cast_sum, h.2, div_self (Nat.cast_ne_zero.2 h.1.ne')]⟩⟩
      else
        ⟨EuclideanSpace.single (0 : Fin d) (1 : ℝ), single_mem_stdSimplex 0⟩ := by rfl

/-- Coordinate evaluation of `normalizeCounts` when `0 < r` and `∑ i, k i = r`. -/
@[simp]
theorem normalizeCounts_apply_of_sum_eq {d : ℕ} [NeZero d] {r : ℕ} (hr : 0 < r)
    {k : Fin d → ℕ} (hk : ∑ i, k i = r) (i : Fin d) :
    (normalizeCounts r k).1 i = (k i : ℝ) / r := by
  rw [normalizeCounts_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hr, hk⟩ h

/-- `normalizeCounts r` is measurable since `(Fin d → ℕ)` has the discrete σ-algebra. -/
theorem measurable_normalizeCounts {d : ℕ} [NeZero d] (r : ℕ) :
    Measurable (normalizeCounts (d := d) r) :=
  Measurable.of_discrete

/-- Distribution of a noisy finite-reads cell profile `k / r` where `k ~ Multinomial(r, v)`. -/
noncomputable def multinomialReadMeasure {d : ℕ} [NeZero d] (r : ℕ)
    (v : Optimization.stdSimplex (Fin d)) :
    ProbabilityMeasure (Optimization.stdSimplex (Fin d)) :=
  ⟨(TauCeti.Probability.multinomialMeasure r (toStdSimplexNNReal v)).map (normalizeCounts r),
    have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure r (toStdSimplexNNReal v)
    (Measure.isProbabilityMeasure_map_iff (measurable_normalizeCounts r).aemeasurable).2
      inferInstance⟩

/-- Definitional unfolding of `multinomialReadMeasure`. -/
theorem multinomialReadMeasure_def {d : ℕ} [NeZero d] (r : ℕ)
    (v : Optimization.stdSimplex (Fin d)) :
    multinomialReadMeasure r v =
      ⟨(TauCeti.Probability.multinomialMeasure r (toStdSimplexNNReal v)).map (normalizeCounts r),
        have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure r
          (toStdSimplexNNReal v)
        (Measure.isProbabilityMeasure_map_iff (measurable_normalizeCounts r).aemeasurable).2
          inferInstance⟩ := by rfl

/-- Underlying measure of `multinomialReadMeasure r v`. -/
theorem multinomialReadMeasure_toMeasure {d : ℕ} [NeZero d] (r : ℕ)
    (v : Optimization.stdSimplex (Fin d)) :
    (multinomialReadMeasure r v : Measure (Optimization.stdSimplex (Fin d))) =
      (TauCeti.Probability.multinomialMeasure r (toStdSimplexNNReal v)).map
        (normalizeCounts r) := by rfl

/-- Measurability of `v ↦ multinomialReadMeasure r v` for fixed read count `r`. -/
theorem measurable_multinomialReadMeasure_fixed {d : ℕ} [NeZero d] (r : ℕ) :
    Measurable (multinomialReadMeasure (d := d) r) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
  change Measurable fun v : Optimization.stdSimplex (Fin d) ↦
    (multinomialReadMeasure r v : Measure _) s
  simp_rw [multinomialReadMeasure_toMeasure, Measure.map_apply (measurable_normalizeCounts r) hs,
    multinomialMeasure_def, _root_.sum_apply, smul_apply, smul_eq_mul, multinomialWeight_def]
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.mul_const (Measurable.const_mul ?_ _) _
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hwt (v : Optimization.stdSimplex (Fin d)) :
      ((toStdSimplexNNReal v).weights i : ℝ≥0∞) = ENNReal.ofReal (v.1 i) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_toStdSimplexNNReal]
  simp_rw [hwt]
  exact (Measurable.ennreal_ofReal
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      continuous_subtype_val).measurable)).pow_const (k i)

/-- Joint measurability of `(r, v) ↦ multinomialReadMeasure r v`. -/
theorem measurable_multinomialReadMeasure {d : ℕ} [NeZero d] :
    Measurable (fun p : ℕ × Optimization.stdSimplex (Fin d) ↦
      multinomialReadMeasure p.1 p.2) := by
  intro s hs
  have hpre :
      (fun p : ℕ × Optimization.stdSimplex (Fin d) ↦ multinomialReadMeasure p.1 p.2) ⁻¹' s =
        ⋃ r : ℕ, ({r} : Set ℕ) ×ˢ (multinomialReadMeasure r ⁻¹' s) := by
    ext ⟨r, v⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun r ↦
    (MeasurableSet.singleton r).prod ((measurable_multinomialReadMeasure_fixed r) hs)

/-- Markov kernel `(r, v) ↦ multinomialReadMeasure r v` on
`ℕ × Optimization.stdSimplex (Fin d)`. -/
noncomputable def multinomialReadKernel {d : ℕ} [NeZero d] :
    Kernel (ℕ × Optimization.stdSimplex (Fin d)) (Optimization.stdSimplex (Fin d)) where
  toFun p := (multinomialReadMeasure p.1 p.2).toMeasure
  measurable' := measurable_subtype_coe.comp measurable_multinomialReadMeasure

/-- Definitional unfolding of `multinomialReadKernel`. -/
theorem multinomialReadKernel_def {d : ℕ} [NeZero d] :
    (multinomialReadKernel (d := d) :
        Kernel (ℕ × Optimization.stdSimplex (Fin d)) (Optimization.stdSimplex (Fin d))) =
      ⟨fun p ↦ (multinomialReadMeasure p.1 p.2).toMeasure,
        measurable_subtype_coe.comp measurable_multinomialReadMeasure⟩ := by rfl

/-- Evaluation of `multinomialReadKernel`. -/
@[simp]
theorem multinomialReadKernel_apply {d : ℕ} [NeZero d]
    (p : ℕ × Optimization.stdSimplex (Fin d)) :
    multinomialReadKernel p = (multinomialReadMeasure p.1 p.2).toMeasure := by rfl

scoped instance isMarkovKernel_multinomialReadKernel {d : ℕ} [NeZero d] :
    IsMarkovKernel (multinomialReadKernel (d := d)) :=
  ⟨fun p ↦ (inferInstance : IsProbabilityMeasure (multinomialReadMeasure p.1 p.2).toMeasure)⟩

/-- Measurability of the finite-block product measure
`(r, v) ↦ Measure.pi (fun m ↦ multinomialReadMeasure (r m) (v m))`. -/
theorem measurable_multinomialReadBlockMeasure {d : ℕ} [NeZero d] (k : ℕ) :
    Measurable (fun p : (Fin k → ℕ) × (Fin k → Optimization.stdSimplex (Fin d)) ↦
      Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure) := by
  have hfun :
      (fun p : (Fin k → ℕ) × (Fin k → Optimization.stdSimplex (Fin d)) ↦
        Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure) =
      fun p ↦ Measure.infinitePi fun m : Fin k ↦
        (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure :=
    funext fun p ↦ (Measure.infinitePi_eq_pi (fun m : Fin k ↦
      (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure)).symm
  rw [hfun]
  exact TauCeti.MeasureTheory.measurable_infinitePi.comp <|
    Measurable.of_eval fun m : Fin k ↦
      measurable_multinomialReadMeasure.comp
        (f := fun c : (Fin k → ℕ) × (Fin k → Optimization.stdSimplex (Fin d)) ↦ (c.1 m, c.2 m))
        (((measurable_pi_apply m).comp measurable_fst).prodMk
          ((measurable_pi_apply m).comp measurable_snd))

/-- Conditional block Markov kernel
`(r, v) ↦ ⨂_{m : Fin k} multinomialReadMeasure (r m) (v m)` for conditionally independent
multinomial reads across a batch of `k` cells. -/
noncomputable def multinomialReadBlockKernel {d : ℕ} [NeZero d] (k : ℕ) :
    Kernel ((Fin k → ℕ) × (Fin k → Optimization.stdSimplex (Fin d)))
      (Fin k → Optimization.stdSimplex (Fin d)) where
  toFun p := Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure
  measurable' := measurable_multinomialReadBlockMeasure k

/-- Definitional unfolding of `multinomialReadBlockKernel`. -/
theorem multinomialReadBlockKernel_def {d : ℕ} [NeZero d] (k : ℕ) :
    (multinomialReadBlockKernel (d := d) k :
        Kernel ((Fin k → ℕ) × (Fin k → Optimization.stdSimplex (Fin d)))
          (Fin k → Optimization.stdSimplex (Fin d))) =
      ⟨fun p ↦ Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure,
        measurable_multinomialReadBlockMeasure k⟩ := by rfl

/-- Evaluation of `multinomialReadBlockKernel`. -/
@[simp]
theorem multinomialReadBlockKernel_apply {d : ℕ} [NeZero d] (k : ℕ)
    (p : (Fin k → ℕ) × (Fin k → Optimization.stdSimplex (Fin d))) :
    multinomialReadBlockKernel k p =
      Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure := by rfl

scoped instance isMarkovKernel_multinomialReadBlockKernel {d : ℕ} [NeZero d] (k : ℕ) :
    IsMarkovKernel (multinomialReadBlockKernel (d := d) k) :=
  ⟨fun p ↦ (inferInstance : IsProbabilityMeasure
    (Measure.pi fun m : Fin k ↦ (multinomialReadMeasure (p.1 m) (p.2 m)).toMeasure))⟩

/-- Exact Euclidean `L²` multinomial read-noise variance identity on
`Optimization.stdSimplex (Fin d)`:
`𝔼[dist(k/r, v)²] = (1 - ∑ i, (v i)²) / r` for `0 < r`. -/
theorem integral_dist_sq_multinomialReadMeasure_eq {d : ℕ} [NeZero d] {r : ℕ} (hr : 0 < r)
    (v : Optimization.stdSimplex (Fin d)) :
    ∫ w, dist w v ^ 2 ∂(multinomialReadMeasure r v : Measure (Optimization.stdSimplex (Fin d))) =
      (1 - ∑ i : Fin d, v.1 i ^ 2) / (r : ℝ) := by
  let p := toStdSimplexNNReal v
  let μ := TauCeti.Probability.multinomialMeasure r p
  have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure r p
  have hmap : ∫ w, dist w v ^ 2 ∂(multinomialReadMeasure r v : Measure _) =
      ∫ k, dist (normalizeCounts r k) v ^ 2 ∂μ := by
    rw [multinomialReadMeasure_toMeasure]
    exact integral_map (measurable_normalizeCounts r).aemeasurable
      ((continuous_id.dist continuous_const).pow 2).measurable.aestronglyMeasurable
  rw [hmap]
  have hae_sum : ∀ᵐ k ∂μ, ∑ i, k i = r := by
    rw [ae_iff]
    change μ {k : Fin d → ℕ | ∑ i, k i = r}ᶜ = 0
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top μ _),
      TauCeti.Probability.multinomialMeasure_sum_eq, measure_univ, tsub_self]
  have heq : ∫ k, dist (normalizeCounts r k) v ^ 2 ∂μ =
      ∫ k, ∑ i : Fin d, ((k i : ℝ) / r - v.1 i) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_sum] with k hk
    rw [dist_sq_stdSimplex_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [normalizeCounts_apply_of_sum_eq hr hk i]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    TauCeti.Probability.integrable_multinomialMeasure _ r p]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hcoord (i : Fin d) :
      ∫ k, ((k i : ℝ) / r - v.1 i) ^ 2 ∂μ = v.1 i * (1 - v.1 i) / r := by
    have hint : ∫ k, (r : ℝ)⁻¹ * (k i : ℝ) ∂μ = v.1 i := by
      rw [integral_const_mul, TauCeti.Probability.integral_cast_apply_multinomialMeasure,
        coe_toStdSimplexNNReal, inv_mul_cancel_left₀ hr_pos.ne']
    have hvar : Var[fun k : Fin d → ℕ ↦ (r : ℝ)⁻¹ * (k i : ℝ); μ] =
        ((r : ℝ)⁻¹) ^ 2 * Var[fun k : Fin d → ℕ ↦ (k i : ℝ); μ] :=
      ProbabilityTheory.variance_const_mul (r : ℝ)⁻¹ _ μ
    have hvar_k : Var[fun k : Fin d → ℕ ↦ (k i : ℝ); μ] =
        (r : ℝ) * v.1 i * (1 - v.1 i) := by
      have hm := TauCeti.Probability.variance_eval_map_multinomialToEuclidean_multinomialMeasure
        r p i
      rw [ProbabilityTheory.variance_map (by fun_prop)
        TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable] at hm
      simp only [Function.comp_def, TauCeti.Probability.multinomialToEuclidean_apply] at hm
      rw [coe_toStdSimplexNNReal] at hm
      exact hm
    rw [variance_eq_integral (Measurable.of_discrete.aemeasurable), hint] at hvar
    simp only [div_eq_inv_mul] at hvar ⊢
    rw [hvar, hvar_k]
    field_simp [hr_pos.ne']
  simp_rw [hcoord, ← Finset.sum_div]
  congr 1
  have hsub : ∑ i : Fin d, v.1 i * (1 - v.1 i) =
      (∑ i : Fin d, v.1 i) - ∑ i : Fin d, v.1 i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub, (Optimization.mem_stdSimplex_iff.1 v.2).2]

/-- Euclidean `L²` multinomial read-noise bound on `Optimization.stdSimplex (Fin d)`:
`𝔼[dist(k/r, v)²] ≤ 1 / r` for `0 < r`. -/
theorem integral_dist_sq_multinomialReadMeasure_le {d : ℕ} [NeZero d] {r : ℕ} (hr : 0 < r)
    (v : Optimization.stdSimplex (Fin d)) :
    ∫ w, dist w v ^ 2 ∂(multinomialReadMeasure r v : Measure (Optimization.stdSimplex (Fin d))) ≤
      1 / (r : ℝ) := by
  rw [integral_dist_sq_multinomialReadMeasure_eq hr v]
  have hsum_nn : 0 ≤ ∑ i : Fin d, v.1 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg r)

/-- Euclidean `L¹` multinomial read-noise bound on `Optimization.stdSimplex (Fin d)`:
`𝔼[dist(k/r, v)] ≤ 1 / √r` for `0 < r`. -/
theorem integral_dist_multinomialReadMeasure_le {d : ℕ} [NeZero d] {r : ℕ} (hr : 0 < r)
    (v : Optimization.stdSimplex (Fin d)) :
    ∫ w, dist w v ∂(multinomialReadMeasure r v : Measure (Optimization.stdSimplex (Fin d))) ≤
      1 / Real.sqrt r := by
  let ν := (multinomialReadMeasure r v : Measure (Optimization.stdSimplex (Fin d)))
  have hf_meas : Measurable (fun w : Optimization.stdSimplex (Fin d) ↦ dist w v) :=
    (continuous_id.dist continuous_const).measurable
  have hf_mem : MemLp (fun w : Optimization.stdSimplex (Fin d) ↦ dist w v) 2 ν :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (Real.sqrt 2) (ae_of_all ν fun w ↦ by
      rw [Real.norm_of_nonneg dist_nonneg]
      exact dist_stdSimplex_le_sqrt_two w v)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one] at hcs
  have hsq : (∫ w, dist w v ∂ν) ^ 2 ≤ 1 / (r : ℝ) :=
    hcs.trans (integral_dist_sq_multinomialReadMeasure_le hr v)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ dist_nonneg), Real.sqrt_div zero_le_one,
    Real.sqrt_one] at hsqrt
  exact hsqrt

end MultinomialReads

/-! ### 2. Approximately Uniform Read-Count Regimes -/

section UniformReads

/-- **Balanced deterministic read-count regime**: if `RTotal N / M N ≤ R N n ω m`, then the
uniform low-read tail probability vanishes (in fact is eventually `0`) whenever
`M N / RTotal N → 0`. -/
theorem balancedReads_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0))
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hbal : ∀ N n ω m, RTotal N / M N ≤ R N n ω m) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
        P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))})
      atTop (𝓝 0) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hev : ∀ᶠ N in atTop,
      (⨆ n : Fin N, ⨆ m : Fin (M N),
        P.real {ω | (R N n ω m : ℝ) ≤ (1 / 2 : ℝ) * ((RTotal N : ℝ) / (M N : ℝ))}) = 0 := by
    refine (hMR_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun N hN ↦ ?_
    have hM_pos : (0 : ℝ) < M N := Nat.cast_pos.2 (hM N)
    have hR_pos : (0 : ℝ) < RTotal N := Nat.cast_pos.2 (hRTotal N)
    have hratio : 2 ≤ (RTotal N : ℝ) / (M N : ℝ) := by
      have hpos : (0 : ℝ) < (M N : ℝ) / (RTotal N : ℝ) := div_pos hM_pos hR_pos
      have hinv := one_div_le_one_div_of_le hpos hN
      simpa [one_div_div] using hinv
    have hempty (n : Fin N) (m : Fin (M N)) :
        {ω | (R N n ω m : ℝ) ≤ (1 / 2 : ℝ) * ((RTotal N : ℝ) / (M N : ℝ))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hdiv : RTotal N < (RTotal N / M N + 1) * M N := by
        have hlt := Nat.lt_div_mul_add (hM N) (a := RTotal N)
        linarith
      have hdiv_r : (RTotal N : ℝ) / (M N : ℝ) < ((RTotal N / M N : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hM_pos]
        exact_mod_cast hdiv
      have hbal_r : ((RTotal N / M N : ℕ) : ℝ) ≤ (R N n ω m : ℝ) :=
        Nat.cast_le.2 (hbal N n ω m)
      linarith
    simp only [one_div] at hempty
    simp [hempty]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Multinomial uniform cell-read regime**: if each batch's read vector
`R N n` follows `multinomialMeasure (RTotal N) (p N)` for uniform cell weights
`(p N).weights m = (M N)⁻¹`, then Chebyshev's inequality yields
`P(R_{N,n,m} ≤ (1/2) RTotal_N / M_N) ≤ 4 M_N / RTotal_N → 0`. -/
theorem multinomialUniformReads_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0))
    (p : ∀ N, Convexity.StdSimplex ℝ≥0 (Fin (M N)))
    (hp : ∀ N (m : Fin (M N)), (p N).weights m = (M N : ℝ≥0)⁻¹)
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hR_law : ∀ N, 0 < N → ∀ n : Fin N,
      HasLaw (fun ω ↦ R N n ω)
        (TauCeti.Probability.multinomialMeasure (RTotal N) (p N)) P) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
        P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))})
      atTop (𝓝 0) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hbound (N : ℕ) :
      (⨆ n : Fin N, ⨆ m : Fin (M N),
        P.real {ω | (R N n ω m : ℝ) ≤ (1 / 2 : ℝ) * ((RTotal N : ℝ) / (M N : ℝ))}) ≤
        4 * ((M N : ℝ) / (RTotal N : ℝ)) := by
    by_cases hN : 0 < N
    · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
      have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
      refine ciSup_le fun n ↦ ciSup_le fun m ↦ ?_
      let q := (p N).multinomialCellProbability m
      have hq_real : (q : ℝ) = (M N : ℝ)⁻¹ := by
        simp [q, Convexity.StdSimplex.coe_multinomialCellProbability, hp N m]
      have hlaw_nat : HasLaw (fun ω ↦ R N n ω m) Bin(RTotal N, q) P := by
        have h0 := hR_law N hN n
        have hm : HasLaw (fun k : Fin (M N) → ℕ ↦ k m) Bin(RTotal N, q)
            (TauCeti.Probability.multinomialMeasure (RTotal N) (p N)) :=
          ⟨(measurable_pi_apply m).aemeasurable,
            TauCeti.Probability.map_eval_multinomialMeasure (RTotal N) (p N) m⟩
        exact hm.comp h0
      have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, RTotal N, q) Bin(RTotal N, q) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      have hlaw_real : HasLaw (fun ω ↦ (R N n ω m : ℝ)) Bin(ℝ, RTotal N, q) P :=
        hcast.comp hlaw_nat
      have hX_mem : MemLp (fun ω ↦ (R N n ω m : ℝ)) 2 P := by
        have hbin : MemLp id 2 Bin(ℝ, RTotal N, q) :=
          (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
            (ProbabilityTheory.integrable_map_cast_binomial (fun x : ℝ ↦ x ^ 2))
        rw [← hlaw_real.map_eq] at hbin
        exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw_real.aemeasurable).1 hbin
      have hmean : P[fun ω ↦ (R N n ω m : ℝ)] = (RTotal N : ℝ) / (M N : ℝ) := by
        rw [ProbabilityTheory.integral_of_hasLaw_binomial hlaw_real, hq_real, div_eq_inv_mul]
      have hvar : Var[fun ω ↦ (R N n ω m : ℝ); P] ≤ (RTotal N : ℝ) / (M N : ℝ) := by
        rw [TauCeti.Probability.variance_of_hasLaw_binomial hlaw_real, hq_real]
        have hM_pos : (0 : ℝ) < M N := Nat.cast_pos.2 (hM N)
        have h1 : 1 - (M N : ℝ)⁻¹ ≤ 1 := sub_le_self _ (by positivity)
        have h2 : (M N : ℝ)⁻¹ * (1 - (M N : ℝ)⁻¹) * (RTotal N : ℝ) ≤
            (M N : ℝ)⁻¹ * 1 * (RTotal N : ℝ) := by
          gcongr
        simpa [div_eq_inv_mul] using h2
      let t : ℝ := (1 / 2 : ℝ) * ((RTotal N : ℝ) / (M N : ℝ))
      have hM_pos : (0 : ℝ) < M N := Nat.cast_pos.2 (hM N)
      have hR_pos : (0 : ℝ) < RTotal N := Nat.cast_pos.2 (hRTotal N)
      have ht_pos : 0 < t := by positivity
      have hsub : {ω | (R N n ω m : ℝ) ≤ t} ⊆
          {ω | t ≤ |(R N n ω m : ℝ) - P[fun ω ↦ (R N n ω m : ℝ)]|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [hmean]
        have hle : t ≤ -((R N n ω m : ℝ) - (RTotal N : ℝ) / (M N : ℝ)) := by
          dsimp only [t] at hω ⊢
          linarith
        exact hle.trans (neg_le_abs _)
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX_mem ht_pos
      have hreal : P.real {ω | (R N n ω m : ℝ) ≤ t} ≤
          Var[fun ω ↦ (R N n ω m : ℝ); P] / t ^ 2 := by
        refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal
          (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg t)) hcheb
      refine hreal.trans ?_
      calc Var[fun ω ↦ (R N n ω m : ℝ); P] / t ^ 2
          ≤ ((RTotal N : ℝ) / (M N : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right hvar (sq_nonneg t)
        _ = 4 * ((M N : ℝ) / (RTotal N : ℝ)) := by
            dsimp only [t]
            field_simp [hM_pos.ne', hR_pos.ne']
            ring
    · have h0 : N = 0 := Nat.eq_zero_of_not_pos hN
      subst h0
      simp only [Real.iSup_of_isEmpty]
      positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hMR_lim.const_mul 4) (Eventually.of_forall fun N ↦ ?_)
    (Eventually.of_forall hbound)
  by_cases hN : 0 < N
  · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
    exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hN⟩ <|
      le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hM N⟩ measureReal_nonneg
  · have h0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst h0
    simp

end UniformReads

end Papers.arxiv_2505_04168
