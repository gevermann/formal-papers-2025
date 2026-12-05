module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.AsymptoticEquivalencePartOne

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Asymptotic Equivalence of Empirical and Helping Stein Processes (Lemma 2.1, `s_n`-Centered)

Formalizes Part 2 and the combined `s_n`-centered statement of Lemma 2.1 (`\label{lem:asy_equiv}`,
`main.tex`, lines 294–398) of Bruno Ebner and Daniel Hlubinka,
*A goodness-of-fit test for the Zeta distribution with unknown parameter* (`arXiv:2512.24128v1`),
under standard Lean axioms:

* `tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_centered` &
  `tendsto_prob_norm_empiricalSteinLp_sub_hatSteinLp_centered`:
  `‖\widetilde{Z}_n(·; s_n) - \widehat{Z}_n(·; s_n)‖_{L^2_w} = o_{\mathbb{P}}(1)` and
  `‖Z_n(·; \widehat{s}_n) - \widehat{Z}_n(·; s_n)‖_{L^2_w} = o_{\mathbb{P}}(1)` unconditionally
  along any triangular array `s_n → s_0 > 1`.

See `Papers.arxiv_2512_24128.AsymptoticEquivalenceFixedCenter` for the fixed-center (`s_0`)
counterpart under `√n (s_n - s_0)^2 → 0`, sharpness (`iff`), and the slow-drift divergence
counterexample (`README.md#formalization-notes`, §3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Hilbert-Space LLN for `G_n` and `\widetilde{Z}_n - \widehat{Z}_n = o_P(1)` -/

section PartTwo

/-- Sample average `n⁻¹ ∑_{j=1}^n g_{s_c}(X_j, ·)` in `L^2_w([0, 1])`. -/
def sampleMeanSteinKernelDerivLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ) (s_c : ℝ)
    (X : Fin n → ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, steinKernelDerivLp w hw_int s_c (X j)

/-- Definitional formula for `sampleMeanSteinKernelDerivLp`. -/
theorem sampleMeanSteinKernelDerivLp_def (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ) (s_c : ℝ)
    (X : Fin n → ℕ) :
    sampleMeanSteinKernelDerivLp w hw_int n s_c X =
      (n : ℝ)⁻¹ • ∑ j : Fin n, steinKernelDerivLp w hw_int s_c (X j) := rfl

private lemma norm_steinKernelDerivLp_le (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s_c : ℝ) (x : ℕ) :
    ‖steinKernelDerivLp w hw_int s_c x‖ ≤
      √((unitIntervalWeightMeasure w).real Set.univ) * (Real.log 2 * 2 ^ max s_c 0) :=
  norm_toLp_le_of_bound hw_int (memLp_steinKernelDeriv w hw_int s_c x)
    (mul_nonneg (Real.log_pos one_lt_two).le (Real.rpow_nonneg zero_le_two _))
    fun _ ht ↦ abs_steinKernelDeriv_le s_c x ht

/-- Uniform `L^2_w` norm bound for `sampleMeanSteinKernelDerivLp`. -/
theorem norm_sampleMeanSteinKernelDerivLp_le (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {n : ℕ} (hn : 0 < n) (s_c : ℝ)
    (X : Fin n → ℕ) :
    ‖sampleMeanSteinKernelDerivLp w hw_int n s_c X‖ ≤
      √((unitIntervalWeightMeasure w).real Set.univ) * (Real.log 2 * 2 ^ max s_c 0) := by
  rw [sampleMeanSteinKernelDerivLp_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, steinKernelDerivLp w hw_int s_c (X j)‖
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖steinKernelDerivLp w hw_int s_c (X j)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, √((unitIntervalWeightMeasure w).real Set.univ) *
          (Real.log 2 * 2 ^ max s_c 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          norm_steinKernelDerivLp_le w hw_int s_c (X j)) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = √((unitIntervalWeightMeasure w).real Set.univ) * (Real.log 2 * 2 ^ max s_c 0) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]

/-- Cross-parameter expectation `E_r[g_{s_c}(X, t)]` under `Zeta(r)`. -/
def crossExpectedSteinDeriv (r s_c t : ℝ) : ℝ :=
  ∫ x : ℕ, steinKernelDeriv s_c x t ∂zipfMeasure r

/-- Definitional formula for `crossExpectedSteinDeriv`. -/
theorem crossExpectedSteinDeriv_def (r s_c t : ℝ) :
    crossExpectedSteinDeriv r s_c t =
      ∫ x : ℕ, steinKernelDeriv s_c x t ∂zipfMeasure r := rfl

private lemma abs_crossExpectedSteinDeriv_le {r : ℝ} (hr : 1 < r) (s_c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |crossExpectedSteinDeriv r s_c t| ≤ Real.log 2 * 2 ^ max s_c 0 := by
  have _ := isProbabilityMeasure_zipfMeasure hr
  rw [crossExpectedSteinDeriv_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (fun x : ℕ ↦ steinKernelDeriv s_c x t)).trans ?_
  calc ∫ x : ℕ, ‖steinKernelDeriv s_c x t‖ ∂zipfMeasure r
      ≤ ∫ _ : ℕ, Real.log 2 * 2 ^ max s_c 0 ∂zipfMeasure r :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ by
            simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s_c x ht)
    _ = Real.log 2 * 2 ^ max s_c 0 := by simp

/-- `MemLp` membership of `crossExpectedSteinDeriv r s_c` in `L^2_w([0, 1])`. -/
theorem memLp_crossExpectedSteinDeriv (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {r : ℝ} (hr : 1 < r) (s_c : ℝ) :
    MemLp (crossExpectedSteinDeriv r s_c) 2 (unitIntervalWeightMeasure w) := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have _ := isProbabilityMeasure_zipfMeasure hr
  refine MemLp.of_bound ?_ (Real.log 2 * 2 ^ max s_c 0) ?_
  · rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_unitIntervalWeightMeasure w)]
    refine (continuousOn_of_dominated (F := fun t x ↦ steinKernelDeriv s_c x t)
      (bound := fun _ ↦ Real.log 2 * 2 ^ max s_c 0)
      (fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable)
      (fun _ ht ↦ Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s_c x ht)
      (integrable_const _)
      (Eventually.of_forall fun x ↦
        (continuous_steinKernelDeriv s_c x).continuousOn)).aestronglyMeasurable
      measurableSet_Icc
  · filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
    simpa only [Real.norm_eq_abs] using abs_crossExpectedSteinDeriv_le hr s_c ht

/-- `L^2_w` element representing `crossExpectedSteinDeriv r s_c`. -/
def crossExpectedSteinDerivLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {r : ℝ} (hr : 1 < r) (s_c : ℝ) :
    Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (memLp_crossExpectedSteinDeriv w hw_int hr s_c).toLp (crossExpectedSteinDeriv r s_c)

/-- Definitional formula for `crossExpectedSteinDerivLp`. -/
theorem crossExpectedSteinDerivLp_def (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {r : ℝ} (hr : 1 < r) (s_c : ℝ) :
    crossExpectedSteinDerivLp w hw_int hr s_c =
      (memLp_crossExpectedSteinDeriv w hw_int hr s_c).toLp (crossExpectedSteinDeriv r s_c) := rfl

private lemma integral_steinKernelDerivLp_zipfMeasure (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {r : ℝ} (hr : 1 < r) (s_c : ℝ) :
    ∫ x : ℕ, steinKernelDerivLp w hw_int s_c x ∂zipfMeasure r =
      crossExpectedSteinDerivLp w hw_int hr s_c := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have _ := isProbabilityMeasure_zipfMeasure hr
  let ν := unitIntervalWeightMeasure w
  let Cg := √(ν.real Set.univ) * (Real.log 2 * 2 ^ max s_c 0)
  have hint_lp : Integrable (fun x : ℕ ↦ steinKernelDerivLp w hw_int s_c x) (zipfMeasure r) :=
    Integrable.of_bound continuous_of_discreteTopology.aestronglyMeasurable Cg
      (Eventually.of_forall fun x ↦ norm_steinKernelDerivLp_le w hw_int s_c x)
  refine ext_inner_left ℝ fun φ ↦ ?_
  change (innerSL ℝ φ) (∫ x : ℕ, steinKernelDerivLp w hw_int s_c x ∂zipfMeasure r) = _
  rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ φ) hint_lp]
  simp only [innerSL_apply_apply]
  have hinner_x (x : ℕ) :
      inner ℝ φ (steinKernelDerivLp w hw_int s_c x) =
        ∫ t, φ t * steinKernelDeriv s_c x t ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_steinKernelDerivLp w hw_int s_c x] with t ht
    simp [ht, mul_comm]
  simp_rw [hinner_x]
  have hprod_int :
      Integrable (Function.uncurry fun x : ℕ ↦ fun t : ℝ ↦ φ t * steinKernelDeriv s_c x t)
        ((zipfMeasure r).prod ν) := by
    refine ⟨?_, ?_⟩
    · have hmeas2 : Measurable (fun p : ℕ × ℝ ↦ steinKernelDeriv s_c p.1 p.2) :=
        measurable_from_prod_countable_right fun x ↦ (continuous_steinKernelDeriv s_c x).measurable
      exact ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul hmeas2.aestronglyMeasurable
    · have hdom : Integrable (fun p : ℕ × ℝ ↦ ‖φ p.2‖ * (Real.log 2 * 2 ^ max s_c 0))
          ((zipfMeasure r).prod ν) :=
        (((Lp.memLp φ).integrable one_le_two).norm.mul_const (Real.log 2 * 2 ^ max s_c 0)).comp_snd
          (μ := zipfMeasure r)
      refine hdom.hasFiniteIntegral.mono' ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_mem_Icc_unitIntervalWeightMeasure w)] with p hp
      dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_steinKernelDeriv_le s_c p.1 hp) (abs_nonneg _)
  rw [integral_integral_swap hprod_int]
  have hinner_rhs :
      inner ℝ φ (crossExpectedSteinDerivLp w hw_int hr s_c) =
        ∫ t, φ t * crossExpectedSteinDeriv r s_c t ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_crossExpectedSteinDeriv w hw_int hr s_c).coeFn_toLp] with t ht
    rw [crossExpectedSteinDerivLp_def]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [ht, mul_comm]
  rw [hinner_rhs]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [crossExpectedSteinDeriv_def, integral_const_mul]

private lemma crossExpectedSteinDerivLp_self (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    crossExpectedSteinDerivLp w hw_int hs₀ s₀ = expectedSteinDerivLp w hw_int s₀ := rfl

private lemma integral_norm_sq_sum_eq_of_orth {H Ω₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {n : ℕ} {Y : ℕ → Ω₀ → ℕ} (hY_meas : ∀ j < n, AEMeasurable (Y j) P₀)
    {f : ℕ → H} {B : ℝ} (hB : 0 ≤ B) (hf_norm : ∀ x : ℕ, ‖f x‖ ≤ B)
    (horth : ∀ i j : Fin n, i ≠ j → ∫ ω, inner ℝ (f (Y i.1 ω)) (f (Y j.1 ω)) ∂P₀ = 0)
    (S : Finset (Fin n)) :
    ∫ ω, ‖∑ j ∈ S, f (Y j.1 ω)‖ ^ 2 ∂P₀ = ∑ j ∈ S, ∫ ω, ‖f (Y j.1 ω)‖ ^ 2 ∂P₀ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha, norm_add_sq_real]
    have hint_a : Integrable (fun ω ↦ ‖f (Y a.1 ω)‖ ^ 2) P₀ :=
      Integrable.of_bound ((continuous_of_discreteTopology.aestronglyMeasurable.comp_aemeasurable
        (hY_meas a.1 a.2)).norm.pow 2) (B ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hf_norm _) 2)
    have hint_S : Integrable (fun ω ↦ ‖∑ j ∈ S, f (Y j.1 ω)‖ ^ 2) P₀ := by
      have haes_S : AEStronglyMeasurable (fun ω ↦ ∑ j ∈ S, f (Y j.1 ω)) P₀ :=
        Finset.aestronglyMeasurable_fun_sum S fun j _ ↦
          (continuous_of_discreteTopology.aestronglyMeasurable.comp_aemeasurable
            (hY_meas j.1 j.2) : AEStronglyMeasurable (fun ω ↦ f (Y j.1 ω)) P₀)
      refine Integrable.of_bound (haes_S.norm.pow 2) (((S.card : ℝ) * B) ^ 2)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
      calc ∑ j ∈ S, ‖f (Y j.1 ω)‖ ≤ ∑ _j ∈ S, B := Finset.sum_le_sum fun j _ ↦ hf_norm _
        _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hint_in : Integrable (fun ω ↦ 2 * inner ℝ (f (Y a.1 ω)) (∑ j ∈ S, f (Y j.1 ω))) P₀ := by
      have haes_in : AEStronglyMeasurable
          (fun ω ↦ (2 : ℝ) * inner ℝ (f (Y a.1 ω)) (∑ j ∈ S, f (Y j.1 ω))) P₀ := by
        simp_rw [inner_sum]
        refine (Finset.aestronglyMeasurable_fun_sum S fun j _ ↦ ?_).const_mul (2 : ℝ)
        exact ((Measurable.of_discrete
          (f := fun p : ℕ × ℕ ↦ inner ℝ (f p.1) (f p.2))).comp_aemeasurable
          ((hY_meas a.1 a.2).prodMk (hY_meas j.1 j.2))).aestronglyMeasurable
      refine Integrable.of_bound haes_in (2 * (B * ((S.card : ℝ) * B)))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf_norm _) ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
          (by positivity))) zero_le_two
      calc ∑ j ∈ S, ‖f (Y j.1 ω)‖ ≤ ∑ _j ∈ S, B := Finset.sum_le_sum fun j _ ↦ hf_norm _
        _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [integral_add
        (f := fun ω ↦ ‖f (Y a.1 ω)‖ ^ 2 + 2 * inner ℝ (f (Y a.1 ω)) (∑ j ∈ S, f (Y j.1 ω)))
        (g := fun ω ↦ ‖∑ j ∈ S, f (Y j.1 ω)‖ ^ 2) (hint_a.add hint_in) hint_S,
      integral_add (f := fun ω ↦ ‖f (Y a.1 ω)‖ ^ 2)
        (g := fun ω ↦ 2 * inner ℝ (f (Y a.1 ω)) (∑ j ∈ S, f (Y j.1 ω))) hint_a hint_in, ih]
    have hcross : ∫ ω, 2 * inner ℝ (f (Y a.1 ω)) (∑ j ∈ S, f (Y j.1 ω)) ∂P₀ = 0 := by
      simp_rw [inner_sum]
      rw [integral_const_mul,
        integral_finsetSum S (f := fun j ω ↦ inner ℝ (f (Y a.1 ω)) (f (Y j.1 ω))) fun j _ ↦
          Integrable.of_bound (((Measurable.of_discrete
            (f := fun p : ℕ × ℕ ↦ inner ℝ (f p.1) (f p.2))).comp_aemeasurable
              ((hY_meas a.1 a.2).prodMk (hY_meas j.1 j.2))).aestronglyMeasurable)
            (B * B) (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul (hf_norm _) (hf_norm _) (norm_nonneg _) hB))]
      rw [Finset.sum_eq_zero fun j hj ↦ horth a j (fun h ↦ ha (h ▸ hj)), mul_zero]
    linarith

private lemma integral_norm_sq_sampleMean_steinKernelDerivLp_sub_le
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : 1 < r) (s_c : ℝ) {n : ℕ} (hn : 0 < n) {Y : ℕ → Ω₀ → ℕ}
    (hindep : iIndepFun ((Finset.range n).restrict Y) P₀)
    (hY_law : ∀ j < n, HasLaw (Y j) (zipfMeasure r) P₀) :
    ∫ ω, ‖sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) -
        crossExpectedSteinDerivLp w hw_int hr s_c‖ ^ 2 ∂P₀ ≤
      (2 * (√((unitIntervalWeightMeasure w).real Set.univ) *
        (Real.log 2 * 2 ^ max s_c 0))) ^ 2 / (n : ℝ) := by
  have _ := isProbabilityMeasure_zipfMeasure hr
  let μ := crossExpectedSteinDerivLp w hw_int hr s_c
  let Cg := √((unitIntervalWeightMeasure w).real Set.univ) * (Real.log 2 * 2 ^ max s_c 0)
  let f : ℕ → Lp ℝ 2 (unitIntervalWeightMeasure w) := fun x ↦
    steinKernelDerivLp w hw_int s_c x - μ
  have hf_norm (x : ℕ) : ‖f x‖ ≤ 2 * Cg := by
    have hμ_norm : ‖μ‖ ≤ Cg :=
      norm_toLp_le_of_bound hw_int (memLp_crossExpectedSteinDeriv w hw_int hr s_c)
        (mul_nonneg (Real.log_pos one_lt_two).le (Real.rpow_nonneg zero_le_two _))
        fun _ ht ↦ abs_crossExpectedSteinDeriv_le hr s_c ht
    calc ‖steinKernelDerivLp w hw_int s_c x - μ‖
        ≤ ‖steinKernelDerivLp w hw_int s_c x‖ + ‖μ‖ := norm_sub_le _ _
      _ ≤ Cg + Cg := add_le_add (norm_steinKernelDerivLp_le w hw_int s_c x) hμ_norm
      _ = 2 * Cg := by ring
  have hf_mean : ∫ x : ℕ, f x ∂zipfMeasure r = 0 := by
    have hint1 : Integrable (fun x : ℕ ↦ steinKernelDerivLp w hw_int s_c x) (zipfMeasure r) :=
      Integrable.of_bound continuous_of_discreteTopology.aestronglyMeasurable Cg
        (Eventually.of_forall fun x ↦ norm_steinKernelDerivLp_le w hw_int s_c x)
    dsimp only [f]
    rw [integral_sub hint1 (integrable_const μ),
      integral_steinKernelDerivLp_zipfMeasure w hw_int hr s_c]
    simp [μ]
  have horth (i j : Fin n) (hij : i ≠ j) :
      ∫ ω, inner ℝ (f (Y i.1 ω)) (f (Y j.1 ω)) ∂P₀ = 0 := by
    have hXi := (hY_law i.1 i.2).aemeasurable
    have hXj := (hY_law j.1 j.2).aemeasurable
    have hpair_indep : Y i.1 ⟂ᵢ[P₀] Y j.1 :=
      hindep.indepFun (show (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range n) ≠
        ⟨j.1, Finset.mem_range.mpr j.2⟩ from fun h ↦ hij (Fin.ext (congrArg Subtype.val h)))
    have hmap_prod : P₀.map (fun ω ↦ (Y i.1 ω, Y j.1 ω)) =
        (zipfMeasure r).prod (zipfMeasure r) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hXi hXj).mp hpair_indep,
        (hY_law i.1 i.2).map_eq, (hY_law j.1 j.2).map_eq]
    have hinner_meas : Measurable (fun p : ℕ × ℕ ↦ inner ℝ (f p.1) (f p.2)) :=
      Measurable.of_discrete
    rw [← integral_map (hXi.prodMk hXj) hinner_meas.aestronglyMeasurable, hmap_prod]
    have hprod_int : Integrable (Function.uncurry fun x : ℕ ↦ fun y : ℕ ↦ inner ℝ (f x) (f y))
        ((zipfMeasure r).prod (zipfMeasure r)) :=
      Integrable.of_bound hinner_meas.aestronglyMeasurable ((2 * Cg) * (2 * Cg))
        (Eventually.of_forall fun p ↦ by
          simp only [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hf_norm p.1) (hf_norm p.2) (norm_nonneg _) (by positivity)))
    rw [integral_prod (fun p : ℕ × ℕ ↦ inner ℝ (f p.1) (f p.2)) hprod_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    have hf_int : Integrable f (zipfMeasure r) :=
      Integrable.of_bound continuous_of_discreteTopology.aestronglyMeasurable (2 * Cg)
        (Eventually.of_forall hf_norm)
    have hcomp := ContinuousLinearMap.integral_comp_comm (innerSL ℝ (f x)) hf_int
    dsimp only [innerSL_apply_apply] at hcomp
    change ∫ y : ℕ, ⟪f x, f y⟫ ∂zipfMeasure r = 0
    rw [hcomp, hf_mean, inner_zero_right]
  have hsum_orth := integral_norm_sq_sum_eq_of_orth
    (fun j hj ↦ (hY_law j hj).aemeasurable) (by positivity) hf_norm horth Finset.univ
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hdiff_eq (ω : Ω₀) :
      ‖sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) - μ‖ ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin n, f (Y j.1 ω)‖ ^ 2 := by
    have hvec : sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) - μ =
        (n : ℝ)⁻¹ • ∑ j : Fin n, f (Y j.1 ω) := by
      rw [sampleMeanSteinKernelDerivLp_def, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n μ, smul_sub, ← mul_smul,
        inv_mul_cancel₀ hn_ne, one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      mul_pow]
  have hsum_eq :
      ∫ ω, ‖sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) - μ‖ ^ 2 ∂P₀ =
        ∫ ω, ((n : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin n, f (Y j.1 ω)‖ ^ 2 ∂P₀ :=
    integral_congr_ae (Eventually.of_forall hdiff_eq)
  rw [hsum_eq, integral_const_mul, hsum_orth]
  have hsum_le : ∑ j : Fin n, ∫ ω, ‖f (Y j.1 ω)‖ ^ 2 ∂P₀ ≤ (n : ℝ) * (2 * Cg) ^ 2 := by
    calc ∑ j : Fin n, ∫ ω, ‖f (Y j.1 ω)‖ ^ 2 ∂P₀
        ≤ ∑ _j : Fin n, ∫ _ : Ω₀, (2 * Cg) ^ 2 ∂P₀ :=
          Finset.sum_le_sum fun j _ ↦ integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
            (Eventually.of_forall fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_norm _) 2)
      _ = (n : ℝ) * (2 * Cg) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ((n : ℝ)⁻¹) ^ 2 * ∑ j : Fin n, ∫ ω, ‖f (Y j.1 ω)‖ ^ 2 ∂P₀
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (2 * Cg) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (2 * Cg) ^ 2 / (n : ℝ) := by field_simp [hn_ne]

/-- Hilbert-space Chebyshev tail bound for `sampleMeanSteinKernelDerivLp`. -/
theorem prob_norm_sampleMean_steinKernelDerivLp_sub_ge_le
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : 1 < r) (s_c : ℝ) {n : ℕ} (hn : 0 < n) {Y : ℕ → Ω₀ → ℕ}
    (hindep : iIndepFun ((Finset.range n).restrict Y) P₀)
    (hY_law : ∀ j < n, HasLaw (Y j) (zipfMeasure r) P₀) {ε : ℝ} (hε : 0 < ε) :
    (P₀).real {ω | ε ≤ ‖sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) -
        crossExpectedSteinDerivLp w hw_int hr s_c‖} ≤
      (2 * (√((unitIntervalWeightMeasure w).real Set.univ) *
        (Real.log 2 * 2 ^ max s_c 0))) ^ 2 / ((n : ℝ) * ε ^ 2) := by
  let μ := crossExpectedSteinDerivLp w hw_int hr s_c
  let Cg := √((unitIntervalWeightMeasure w).real Set.univ) * (Real.log 2 * 2 ^ max s_c 0)
  have haes_sum : AEStronglyMeasurable
      (fun ω : Ω₀ ↦ ∑ j : Fin n, steinKernelDerivLp w hw_int s_c (Y j.1 ω)) P₀ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (continuous_of_discreteTopology
        (f := fun x : ℕ ↦ steinKernelDerivLp w hw_int s_c x)).aestronglyMeasurable.comp_aemeasurable
        (hY_law j.1 j.2).aemeasurable
  have haes : AEStronglyMeasurable
      (fun ω : Ω₀ ↦ sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω)) P₀ :=
    haes_sum.const_smul (n : ℝ)⁻¹
  have hint : Integrable (fun ω ↦ ‖sampleMeanSteinKernelDerivLp w hw_int n s_c
      (fun j ↦ Y j.1 ω) - μ‖ ^ 2) P₀ :=
    Integrable.of_bound ((haes.sub aestronglyMeasurable_const).norm.pow 2) ((2 * Cg) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        have hμ_norm : ‖μ‖ ≤ Cg :=
          norm_toLp_le_of_bound hw_int (memLp_crossExpectedSteinDeriv w hw_int hr s_c)
            (mul_nonneg (Real.log_pos one_lt_two).le (Real.rpow_nonneg zero_le_two _))
            fun _ ht ↦ abs_crossExpectedSteinDeriv_le hr s_c ht
        linarith [norm_sampleMeanSteinKernelDerivLp_le w hw_int hn s_c (fun j ↦ Y j.1 ω)])
  have hcheb := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint (ε ^ 2)
  have hset :
      {ω | ε ^ 2 ≤ ‖sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) - μ‖ ^ 2} =
      {ω | ε ≤ ‖sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) - μ‖} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ pow_le_pow_left₀ hε.le h 2⟩
    by_contra! hlt
    have hsq : ‖sampleMeanSteinKernelDerivLp w hw_int n s_c (fun j ↦ Y j.1 ω) - μ‖ ^ 2 < ε ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hε]; exact hlt)
    linarith
  rw [hset] at hcheb
  have hvar := integral_norm_sq_sampleMean_steinKernelDerivLp_sub_le hw_int hr s_c hn hindep hY_law
  have hreal : ε ^ 2 * P₀.real {ω | ε ≤ ‖sampleMeanSteinKernelDerivLp w hw_int n s_c
      (fun j ↦ Y j.1 ω) - μ‖} ≤ (2 * Cg) ^ 2 / (n : ℝ) := hcheb.trans hvar
  rw [← div_div]; exact (le_div_iff₀' (sq_pos_of_pos hε)).mpr hreal

private lemma tildeSteinLp_sub_hatSteinLp_norm_le (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {n : ℕ} (hn : 0 < n)
    (s_c s_hat : ℝ) (X : Fin n → ℕ) :
    ‖tildeSteinLp w hw_int n s_c s_hat X - hatSteinLp w hw_int n s_c X‖ ≤
      |√(n : ℝ) * (s_hat - s_c) -
          (zetaFisherInfo s_c)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s_c (X j)| *
        ‖sampleMeanSteinKernelDerivLp w hw_int n s_c X‖ +
      |(zetaFisherInfo s_c)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s_c (X j)| *
        ‖sampleMeanSteinKernelDerivLp w hw_int n s_c X - expectedSteinDerivLp w hw_int s_c‖ := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsqrt_mul : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hterm1 : (√(n : ℝ))⁻¹ • ∑ j : Fin n, (s_hat - s_c) • steinKernelDerivLp w hw_int s_c (X j) =
      (√(n : ℝ) * (s_hat - s_c)) • sampleMeanSteinKernelDerivLp w hw_int n s_c X := by
    rw [sampleMeanSteinKernelDerivLp_def, ← Finset.smul_sum, ← mul_smul, ← mul_smul]
    congr 1; have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    calc (√(n : ℝ))⁻¹ * (s_hat - s_c)
        = ((√(n : ℝ))⁻¹ * (n : ℝ)) * (s_hat - s_c) * (n : ℝ)⁻¹ := by field_simp [hn_ne]
      _ = √(n : ℝ) * (s_hat - s_c) * (n : ℝ)⁻¹ := by rw [hsqrt_mul]
  have hterm2 : (√(n : ℝ))⁻¹ • ∑ j : Fin n,
        ((zetaFisherInfo s_c)⁻¹ * zetaScore s_c (X j)) • expectedSteinDerivLp w hw_int s_c =
      ((zetaFisherInfo s_c)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s_c (X j)) •
        expectedSteinDerivLp w hw_int s_c := by
    rw [← Finset.sum_smul, ← mul_smul]; congr 1; simp_rw [← Finset.mul_sum]; ring
  have heq : tildeSteinLp w hw_int n s_c s_hat X - hatSteinLp w hw_int n s_c X =
      (√(n : ℝ) * (s_hat - s_c) -
          (zetaFisherInfo s_c)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s_c (X j)) •
        sampleMeanSteinKernelDerivLp w hw_int n s_c X +
      ((zetaFisherInfo s_c)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s_c (X j)) •
        (sampleMeanSteinKernelDerivLp w hw_int n s_c X - expectedSteinDerivLp w hw_int s_c) := by
    calc tildeSteinLp w hw_int n s_c s_hat X - hatSteinLp w hw_int n s_c X
        = (√(n : ℝ))⁻¹ • ∑ j : Fin n,
            (s_hat - s_c) • steinKernelDerivLp w hw_int s_c (X j) -
          (√(n : ℝ))⁻¹ • ∑ j : Fin n,
            ((zetaFisherInfo s_c)⁻¹ * zetaScore s_c (X j)) • expectedSteinDerivLp w hw_int s_c := by
          rw [tildeSteinLp_def, hatSteinLp_def, ← smul_sub, ← Finset.sum_sub_distrib]
          simp only [add_sub_add_left_eq_sub, Finset.sum_sub_distrib, smul_sub]
      _ = _ := by rw [hterm1, hterm2, sub_smul, smul_sub]; abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Stochastic boundedness (`O_P(1)`) of `‖sampleMeanSteinKernelDerivLp‖` when `s_c` is bounded
above. -/
theorem bounded_prob_sampleMeanSteinKernelDerivLp
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    (X : (n : ℕ) → ℕ → Ω n → ℕ) (s_c : ℕ → ℝ) {B : ℝ}
    (hs_bdd : ∀ᶠ n in atTop, s_c n ≤ B) :
    ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ ‖sampleMeanSteinKernelDerivLp w hw_int n (s_c n)
        (fun j ↦ X n j.1 ω)‖} ≤ η := by
  let Cg : ℝ := max (√((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 * 2 ^ max B 0)) 1
  intro η hη; refine ⟨Cg + 1, by positivity, ?_⟩
  filter_upwards [hs_bdd, eventually_ge_atTop 1] with n hsn_le hn_ge
  have hpow : (2 : ℝ) ^ max (s_c n) 0 ≤ (2 : ℝ) ^ max B 0 :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hsn_le)
  have hnorm : ∀ ω, ‖sampleMeanSteinKernelDerivLp w hw_int n (s_c n) (fun j ↦ X n j.1 ω)‖ ≤ Cg :=
    fun ω ↦ (norm_sampleMeanSteinKernelDerivLp_le w hw_int hn_ge (s_c n) _).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
        (Real.log_pos one_lt_two).le) (Real.sqrt_nonneg _)).trans (le_max_left _ _))
  have hemp : {ω : Ω n | Cg + 1 ≤
      ‖sampleMeanSteinKernelDerivLp w hw_int n (s_c n) (fun j ↦ X n j.1 ω)‖} = ∅ := by
    ext ω; simp [not_le.mpr (lt_of_le_of_lt (hnorm ω) (lt_add_one Cg))]
  simp [hemp, measureReal_def, hη.le]

/-- Weak law of large numbers in `L^2_w` for `sampleMeanSteinKernelDerivLp`. -/
theorem tendsto_prob_sampleMeanSteinKernelDerivLp_sub
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} (hs_gt : ∀ n, 1 < s n) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n))
    (s_c : ℕ → ℝ) {B : ℝ} (hs_bdd : ∀ᶠ n in atTop, s_c n ≤ B) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤
        ‖sampleMeanSteinKernelDerivLp w hw_int n (s_c n) (fun j ↦ X n j.1 ω) -
          crossExpectedSteinDerivLp w hw_int (hs_gt n) (s_c n)‖}) atTop (𝓝 0) := by
  let Cg : ℝ := max (√((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 * 2 ^ max B 0)) 1
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * Cg) ^ 2 / ((n : ℝ) * δ ^ 2)))
        atTop (𝓝 0) by
      simpa only [ENNReal.ofReal_zero, mul_zero, div_eq_mul_inv, Pi.inv_apply] using
        ENNReal.tendsto_ofReal
          ((tendsto_natCast_atTop_atTop.atTop_mul_const
            (sq_pos_of_pos hδ)).inv_tendsto_atTop.const_mul ((2 * Cg) ^ 2)))
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hs_bdd, eventually_ge_atTop 1] with n hsn_le hn_ge
  have hpow : (2 : ℝ) ^ max (s_c n) 0 ≤ (2 : ℝ) ^ max B 0 :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hsn_le)
  have hcg_le : √((unitIntervalWeightMeasure w).real Set.univ) *
      (Real.log 2 * 2 ^ max (s_c n) 0) ≤ Cg :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
      (Real.log_pos one_lt_two).le) (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) _), ← Measure.real]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (prob_norm_sampleMean_steinKernelDerivLp_sub_ge_le hw_int (hs_gt n) (s_c n) hn_ge
    (hindep n) (hX_law n) hδ).trans ?_
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hcg_le zero_le_two) 2)
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ))

/-- **Lemma 2.1, Part 2 (`s_n`-centered)**:
`‖\widetilde{Z}_n(·; s_n) - \widehat{Z}_n(·; s_n)‖_{L^2_w} = o_{\mathbb{P}}(1)` unconditionally
along any triangular array `s_n → s_0 > 1`. -/
theorem tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_centered
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖tildeSteinLp w hw_int n (s n) (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          hatSteinLp w hw_int n (s n) (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0) := by
  have hbah := (bahadur_zetaMLE_centered hs_gt hs_lim hs₀ hindep hX_law).1
  have hscore_bdd := bounded_prob_normalized_zetaScore_sum hs_gt hs_lim hs₀ hindep hX_law
  have hI_lim : Tendsto (fun n ↦ (zetaFisherInfo (s n))⁻¹) atTop
      (𝓝 (zetaFisherInfo s₀)⁻¹) :=
    ((contDiffOn_zetaFisherInfo.continuousOn.continuousAt
      (Ioi_mem_nhds hs₀)).tendsto.comp hs_lim).inv₀ (zetaFisherInfo_pos hs₀).ne'
  have hI_bdd : ∀ᶠ n in atTop, |(zetaFisherInfo (s n))⁻¹| ≤ (zetaFisherInfo s₀)⁻¹ + 1 := by
    filter_upwards [hI_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    rw [abs_of_nonneg (inv_nonneg.mpr (zetaFisherInfo_pos (hs_gt n)).le)]; linarith [hn.2]
  have hI₀_pos : 0 < (zetaFisherInfo s₀)⁻¹ + 1 := by
    linarith [inv_nonneg.mpr (zetaFisherInfo_pos hs₀).le]
  have hs_bdd : ∀ᶠ n in atTop, s n ≤ s₀ + 1 := by
    filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ zero_lt_one)] with n hsn
    rw [Real.dist_eq, abs_lt] at hsn; linarith [hsn.2]
  have hG_lln : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤
      ‖sampleMeanSteinKernelDerivLp w hw_int n (s n) (fun j ↦ X n j.1 ω) -
        expectedSteinDerivLp w hw_int (s n)‖}) atTop (𝓝 0) := by
    intro δ hδ
    simpa only [crossExpectedSteinDerivLp_self w hw_int (hs_gt _)] using
      tendsto_prob_sampleMeanSteinKernelDerivLp_sub hw_int hs_gt hindep hX_law s hs_bdd δ hδ
  have hterm1 := tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n ω ↦ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
      (zetaFisherInfo (s n))⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|)
    (fun n ω ↦ ‖sampleMeanSteinKernelDerivLp w hw_int n (s n) (fun j ↦ X n j.1 ω)‖)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (fun δ hδ ↦ by simpa only [mul_assoc] using hbah δ hδ)
    (bounded_prob_sampleMeanSteinKernelDerivLp (P := P) hw_int X s hs_bdd)
  have hterm2 := tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n ω ↦ ‖sampleMeanSteinKernelDerivLp w hw_int n (s n) (fun j ↦ X n j.1 ω) -
      expectedSteinDerivLp w hw_int (s n)‖)
    (fun n ω ↦ |(zetaFisherInfo (s n))⁻¹ * ((√(n : ℝ))⁻¹ *
      ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))|)
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ abs_nonneg _) hG_lln
    (bounded_prob_const_mul hI₀_pos hI_bdd hscore_bdd)
  refine tendsto_prob_add_of_tendsto_zero _ _ _ hterm1 hterm2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn_ge ω
  refine (tildeSteinLp_sub_hatSteinLp_norm_le w hw_int hn_ge _ _ _).trans_eq ?_
  rw [mul_comm ‖sampleMeanSteinKernelDerivLp w hw_int n (s n) (fun j ↦ X n j.1 ω) -
    expectedSteinDerivLp w hw_int (s n)‖]
  simp only [mul_assoc]

end PartTwo

/-! ### 2. Combined Lemma 2.1 (`\label{lem:asy_equiv}`, `s_n`-Centered) -/

section CombinedLemma

/-- **Lemma 2.1 (`\label{lem:asy_equiv}`, `s_n`-centered)**:
`‖Z_n(·; \widehat{s}_n) - \widehat{Z}_n(·; s_n)‖_{L^2_w} = o_{\mathbb{P}}(1)` unconditionally along
any triangular array `s_n → s_0 > 1`. -/
theorem tendsto_prob_norm_empiricalSteinLp_sub_hatSteinLp_centered
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          hatSteinLp w hw_int n (s n) (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0) :=
  tendsto_prob_add_of_tendsto_zero _ _ _
    (tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_centered hw_int hs_gt hs_lim hs₀
      hindep hX_law)
    (tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_centered hw_int hs_gt hs_lim hs₀
      hindep hX_law)
    (Eventually.of_forall fun _ _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _)

end CombinedLemma

end Papers.arxiv_2512_24128
