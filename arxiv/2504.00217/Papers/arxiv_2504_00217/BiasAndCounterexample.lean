module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.SupportingLemmas
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Spectrum Estimator Bias Bounds (Proposition 1) and Welch Counterexample

Formalizes Proposition 1 (`prop:bias`, Section 3.2) of Zheng and Lamperski (`arXiv:2504.00217v2`)
together with a counterexample to the uncomplemented Welch autocorrelation weight:
- `Papers.arxiv_2504_00217.norm_autocovarianceMat_le`: Frobenius norm decay
  $\|R[k]\|_F \le 2 M_q(\mathbf{y}) \gamma_2(|k|, \mathbf{y})$ for $q \ge 2$.
- `Papers.arxiv_2504_00217.summable_autocovarianceMat` and
  `Papers.arxiv_2504_00217.expectedSegmentSpectrum_eq_lag_sum`: absolute summability of the
  power spectral density series and finite-lag expansion of $\bar{\Phi}(s)$.
- `Papers.arxiv_2504_00217.proposition_bias_bartlett` and
  `Papers.arxiv_2504_00217.proposition_bias_bartlett_opNorm`: Proposition 1, Bullet 1
  (Bartlett bias bound in Frobenius and $\ell_2 \to \ell_2$ operator norms).
- `Papers.arxiv_2504_00217.proposition_bias_welch_repaired` and
  `Papers.arxiv_2504_00217.proposition_bias_welch_repaired_opNorm`: Proposition 1, Bullet 2
  (repaired Welch bias bound with $1 - \sum_{i=|k|}^{M-1} v_{i-|k|} v_i / \|v\|_2^2$).
- `Papers.arxiv_2504_00217.proposition_bias_welch_literal_false` and
  `Papers.arxiv_2504_00217.proposition_bias_welch_literal_opNorm_false`: stationary $1$-dependent
  Rademacher moving-average counterexample falsifying the literal second bullet of `prop:bias` in
  both Frobenius and $\ell_2 \to \ell_2$ operator norms.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

/-- Local `ContinuousENorm` instance on matrix spaces for conditional expectation integrability. -/
noncomputable local instance instContinuousENormMatrix {m k α : Type*} [Fintype m] [Fintype k]
    [SeminormedAddCommGroup α] : ContinuousENorm (Matrix m k α) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

section AutocovarianceBounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}

/-- Frobenius norm identity $\|u v^\top\|_F = \|u\|_2 \|v\|_2$ for real Euclidean vectors. -/
lemma norm_outerReal (u v : EuclideanSpace ℝ (Fin n)) :
    ‖outerReal u v‖ = ‖u‖ * ‖v‖ := by
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_eq_rpow]
  congr 1
  simp only [outerReal_apply, norm_mul, mul_pow, Real.rpow_two, Finset.sum_mul_sum]

/-- Transpose identity $(u v^\top)^\top = v u^\top$ for real Euclidean vectors. -/
lemma outerReal_transpose (u v : EuclideanSpace ℝ (Fin n)) :
    (outerReal u v)ᵀ = outerReal v u := by
  ext i j; simp [Matrix.transpose_apply, outerReal_apply, mul_comm]

/-- Transpose invariance of the Frobenius norm on real matrices. -/
lemma frobenius_norm_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simp only [Matrix.frobenius_norm_def, Matrix.transpose_apply]
  congr 1; exact Finset.sum_comm

private lemma integral_transpose (μ : Measure Ω) (f : Ω → Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, (f ω)ᵀ ∂μ = (∫ ω, f ω ∂μ)ᵀ := by
  let T : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun c A ↦ Matrix.transpose_smul c A }
  by_cases hf : Integrable f μ
  · exact T.integral_comp_comm hf
  · have hTf : ¬ Integrable (fun ω ↦ (f ω)ᵀ) μ := fun h ↦ hf <| by
      have hTT : (fun ω ↦ T (T (f ω))) = f := funext fun ω ↦ by
        ext i j; simp [T]
      rw [← hTT]; exact T.integrable_comp h
    rw [integral_undef hf, integral_undef hTf, Matrix.transpose_zero]

/-- Negative-lag autocovariance transpose symmetry $R[-k] = R[k]^\top$. -/
lemma autocovarianceMat_neg (μ : Measure Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    autocovarianceMat μ Y (-k) = (autocovarianceMat μ Y k)ᵀ := by
  rw [autocovarianceMat_def, autocovarianceMat_def]
  dsimp only
  have hi : ((- -k).toNat : ℤ) + (-k) = ((-k).toNat : ℤ) := by omega
  have hj : ((-k).toNat : ℤ) + k = ((- -k).toNat : ℤ) := by omega
  rw [hi, hj, ← integral_transpose]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (outerReal_transpose _ _).symm

/-- Monotonicity of $M_p(\mathbf{y})$ in the exponent $1 \le p \le q$. -/
lemma momentBound_mono {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {p q : ℝ≥0} (hp : 1 ≤ p) (hpq : p ≤ q) :
    momentBound μ Y p ≤ momentBound μ Y q := by
  have hq : 1 ≤ q := hp.trans hpq
  have hpq' : (p : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hpq
  refine momentBound_le_of_bound (momentBound_nonneg μ Y q) (fun k ↦ ?_)
    (fun k ↦ hY.eLpNorm_ne_top hp k)
  exact (ENNReal.toReal_mono (hY.eLpNorm_ne_top hq k)
    (eLpNorm_le_eLpNorm_of_exponent_le hpq')).trans (hY.eLpNorm_le_momentBound hq k)

private lemma integral_mul_le_eLpNorm_two {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω| * |g ω| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  have hrep : ∀ {h : Ω → ℝ}, MemLp h 2 μ →
      (eLpNorm h 2 μ).toReal = ((∫⁻ ω, ‖h ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))).toReal ∧
      (∫⁻ ω, ‖h ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≠ ⊤ := fun {h} hh ↦ by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := h) (p := 2)
      (by norm_num) (by norm_num) hh.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat] at he
    refine ⟨congrArg ENNReal.toReal he, fun htop ↦ hh.eLpNorm_ne_top ?_⟩
    rw [he, htop]
  have heq_lint : ∫ ω, |f ω| * |g ω| ∂μ = (∫⁻ ω, ‖f ω‖ₑ * ‖g ω‖ₑ ∂μ).toReal := by
    have hnn : 0 ≤ᶠ[ae μ] fun ω ↦ ‖f ω‖ * ‖g ω‖ :=
      Eventually.of_forall fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simp_rw [← Real.norm_eq_abs]
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      (hf.norm.integrable_mul hg.norm).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [heq_lint, (hrep hf).1, (hrep hg).1, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hrep hf).2 (hrep hg).2) hhol

private noncomputable def matrixEntryProj (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change |A a b| ≤ 1 * ‖A‖
      rw [one_mul]
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm A a b)

private lemma integrable_outerReal_of_memLp_two {μ : Measure Ω}
    {f g : Ω → EuclideanSpace ℝ (Fin n)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ outerReal (f ω) (g ω)) μ := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ outerReal u v
            map_add' := fun v₁ v₂ ↦ by ext i j; simp [outerReal_apply, mul_add]
            map_smul' := fun c v ↦ by ext i j; simp [outerReal_apply]; ring }
        map_add' := fun u₁ u₂ ↦ by ext v i j; simp [outerReal_apply, add_mul]
        map_smul' := fun c u ↦ by ext v i j; simp [outerReal_apply]; ring }
  exact (hf.norm.integrable_mul hg.norm).mono'
    (B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ by rw [norm_outerReal]; exact le_rfl)

private lemma integral_outerReal_condExp_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (m : ℕ) :
    ∫ ω, outerReal ((μ[fun ω' ↦ Y m ω' - processMean μ Y | 𝒢 0]) ω)
      (Y 0 ω - processMean μ Y) ∂μ = 0 := by
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ Y k ω - processMean μ Y
  have hYc : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  have hmem_m : MemLp (Yc m) 2 μ := hYc.memLp (by norm_num) m
  have hmem_0 : MemLp (Yc 0) 2 μ := hYc.memLp (by norm_num) 0
  have hint_outer : Integrable (fun ω ↦ outerReal ((μ[Yc m | 𝒢 0]) ω) (Yc 0 ω)) μ :=
    integrable_outerReal_of_memLp_two (hmem_m.condExp (by norm_num)) hmem_0
  ext a b
  let projA : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) a
  let projB : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) b
  have hcomm_int : (matrixEntryProj (n := n) a b)
      (∫ ω, outerReal ((μ[Yc m | 𝒢 0]) ω) (Yc 0 ω) ∂μ) =
      ∫ ω, matrixEntryProj (n := n) a b (outerReal ((μ[Yc m | 𝒢 0]) ω) (Yc 0 ω)) ∂μ :=
    ((matrixEntryProj (n := n) a b).integral_comp_comm hint_outer).symm
  change (matrixEntryProj (n := n) a b) (∫ ω, outerReal ((μ[Yc m | 𝒢 0]) ω) (Yc 0 ω) ∂μ) = 0
  refine hcomm_int.trans ?_
  let fa : Ω → ℝ := fun ω ↦ Yc m ω a
  let gb : Ω → ℝ := fun ω ↦ Yc 0 ω b
  have hfa_mem : MemLp fa 2 μ := projA.comp_memLp' hmem_m
  have hgb_mem : MemLp gb 2 μ := projB.comp_memLp' hmem_0
  have hae_prod : (fun ω ↦ matrixEntryProj a b (outerReal ((μ[Yc m | 𝒢 0]) ω) (Yc 0 ω))) =ᵐ[μ]
      ((μ[fa | 𝒢 0]) * gb) := by
    filter_upwards [projA.comp_condExp_comm (hYc.integrable m)] with ω hω
    have hproj : projA ((μ[Yc m | 𝒢 0]) ω) = (μ[fa | 𝒢 0]) ω := hω
    calc matrixEntryProj a b (outerReal ((μ[Yc m | 𝒢 0]) ω) (Yc 0 ω))
        = ((μ[Yc m | 𝒢 0]) ω) a * Yc 0 ω b := by
          change outerReal ((μ[Yc m | 𝒢 0]) ω) (Yc 0 ω) a b = _
          rw [outerReal_apply]
      _ = (μ[fa | 𝒢 0]) ω * gb ω := by
          have hproj' : ((μ[Yc m | 𝒢 0]) ω) a = (μ[fa | 𝒢 0]) ω := hproj
          rw [hproj']
  refine (integral_congr_ae hae_prod).trans ?_
  have hgb_int0 : ∫ ω, gb ω ∂μ = 0 := by
    change ∫ ω, projB (Yc 0 ω) ∂μ = 0
    rw [projB.integral_comp_comm (hYc.integrable 0)]
    have hYc0_int : ∫ ω, Yc 0 ω ∂μ = 0 := by
      simp only [Yc, processMean_def]
      rw [integral_sub (hY.integrable 0) (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self]
    rw [hYc0_int, map_zero]
  have hgb_cond : μ[gb | 𝒢 0] =ᵐ[μ] 0 := by
    filter_upwards [condExp_indep_eq (hY.pastFuture.past_le 0) (hY.pastFuture.future_le 0)
      (projB.continuous.comp_stronglyMeasurable (hYc.stronglyMeasurable 0))
      (hY.pastFuture.indep 0)] with ω hω
    have hω' : μ[gb | 𝒢 0] ω = ∫ ω', gb ω' ∂μ := hω
    rw [hω', hgb_int0, Pi.zero_apply]
  have hpull := condExp_mul_of_stronglyMeasurable_left (f := μ[fa | 𝒢 0]) (g := gb)
    (m := 𝒢 0) stronglyMeasurable_condExp
    ((hfa_mem.condExp (by norm_num)).integrable_mul hgb_mem) (hgb_mem.integrable (by norm_num))
  rw [← integral_condExp (hY.pastFuture.future_le 0)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, hgb_cond] with ω h1 h2
  have h1' : μ[μ[fa | 𝒢 0] * gb | 𝒢 0] ω = μ[fa | 𝒢 0] ω * μ[gb | 𝒢 0] ω := h1
  have h2' : μ[gb | 𝒢 0] ω = 0 := h2
  change μ[μ[fa | 𝒢 0] * gb | 𝒢 0] ω = 0
  rw [h1', h2', mul_zero]

private lemma norm_autocovarianceMat_nat_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (m : ℕ) :
    ‖autocovarianceMat μ Y (m : ℤ)‖ ≤ 2 * momentBound μ Y 2 * mixingCoeff μ 𝒢 Y 2 m := by
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ Y k ω - processMean μ Y
  have hYc : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  have hmem_m : MemLp (Yc m) 2 μ := hYc.memLp (by norm_num) m
  have hmem_0 : MemLp (Yc 0) 2 μ := hYc.memLp (by norm_num) 0
  have hmem_cond : MemLp (μ[Yc m | 𝒢 0]) 2 μ := hmem_m.condExp (by norm_num)
  have hmat : autocovarianceMat μ Y (m : ℤ) =
      ∫ ω, outerReal (Yc m ω - (μ[Yc m | 𝒢 0]) ω) (Yc 0 ω) ∂μ := by
    have h0 : autocovarianceMat μ Y (m : ℤ) = ∫ ω, outerReal (Yc m ω) (Yc 0 ω) ∂μ := by
      rw [autocovarianceMat_def]; dsimp only
      rw [show (-(m : ℤ)).toNat = 0 by omega, show (((0 : ℕ) : ℤ) + (m : ℤ)).toNat = m by omega]
    rw [h0, ← sub_zero (∫ ω, outerReal (Yc m ω) (Yc 0 ω) ∂μ),
      ← integral_outerReal_condExp_zero hY m,
      ← integral_sub (integrable_outerReal_of_memLp_two hmem_m hmem_0)
        (integrable_outerReal_of_memLp_two hmem_cond hmem_0)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    ext i j; simp [outerReal_apply, PiLp.sub_apply, sub_mul]
  have hae_diff : (fun ω ↦ Yc m ω - (μ[Yc m | 𝒢 0]) ω) =ᵐ[μ]
      fun ω ↦ Y m ω - (μ[Y m | 𝒢 (m - m)]) ω := by
    rw [Nat.sub_self m]
    have hsub := condExp_sub (hY.integrable m) (integrable_const (processMean μ Y)) (𝒢 0)
    have hc := condExp_const (μ := μ) (hY.pastFuture.future_le 0) (processMean μ Y)
    filter_upwards [hsub] with ω hω
    change (Y m ω - processMean μ Y) - (μ[Y m - fun _ ↦ processMean μ Y | 𝒢 0]) ω = _
    rw [hω, Pi.sub_apply, hc]; abel
  have hdiff_mem : MemLp (fun ω ↦ Yc m ω - (μ[Yc m | 𝒢 0]) ω) 2 μ := hmem_m.sub hmem_cond
  have hdiff_norm : (eLpNorm (fun ω ↦ ‖Yc m ω - (μ[Yc m | 𝒢 0]) ω‖) 2 μ).toReal ≤
      mixingCoeff μ 𝒢 Y 2 m := by
    rw [eLpNorm_norm _ hdiff_mem.aestronglyMeasurable, eLpNorm_congr_ae hae_diff]
    exact hY.eLpNorm_sub_condExp_le_mixingCoeff (by norm_num) le_rfl
  have h0_norm : (eLpNorm (fun ω ↦ ‖Yc 0 ω‖) 2 μ).toReal ≤ 2 * momentBound μ Y 2 := by
    rw [eLpNorm_norm _ hmem_0.aestronglyMeasurable]
    have h2 := momentBound_sub_mean_le hY (hq := show (1 : ℝ≥0) ≤ 2 by norm_num)
    have heq : (fun k ω ↦ Y k ω - ∫ ω', Y 0 ω' ∂μ) = Yc := by
      ext k ω; simp only [Yc, processMean_def]
    rw [heq] at h2
    exact (hYc.eLpNorm_le_momentBound (by norm_num) 0).trans h2
  calc ‖autocovarianceMat μ Y (m : ℤ)‖
      ≤ ∫ ω, ‖outerReal (Yc m ω - (μ[Yc m | 𝒢 0]) ω) (Yc 0 ω)‖ ∂μ := by
          rw [hmat]; exact norm_integral_le_integral_norm _
    _ = ∫ ω, |‖Yc m ω - (μ[Yc m | 𝒢 0]) ω‖| * |‖Yc 0 ω‖| ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [norm_outerReal, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    _ ≤ (eLpNorm (fun ω ↦ ‖Yc m ω - (μ[Yc m | 𝒢 0]) ω‖) 2 μ).toReal *
          (eLpNorm (fun ω ↦ ‖Yc 0 ω‖) 2 μ).toReal :=
          integral_mul_le_eLpNorm_two hdiff_mem.norm hmem_0.norm
    _ ≤ mixingCoeff μ 𝒢 Y 2 m * (2 * momentBound μ Y 2) :=
          mul_le_mul hdiff_norm h0_norm ENNReal.toReal_nonneg (mixingCoeff_nonneg μ 𝒢 Y 2 m)
    _ = 2 * momentBound μ Y 2 * mixingCoeff μ 𝒢 Y 2 m := by ring

/-- Frobenius norm bound $\|R[k]\|_F \le 2 M_q(\mathbf{y}) \gamma_2(|k|, \mathbf{y})$ for all
$k \in \mathbb{Z}$ and $q \ge 2$ (`prop:bias`). -/
theorem norm_autocovarianceMat_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 2 ≤ q) (k : ℤ) :
    ‖autocovarianceMat μ Y k‖ ≤ 2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 k.natAbs := by
  have h2 : ‖autocovarianceMat μ Y k‖ ≤ 2 * momentBound μ Y 2 * mixingCoeff μ 𝒢 Y 2 k.natAbs := by
    by_cases hk : 0 ≤ k
    · rw [← Int.natAbs_of_nonneg hk]; exact norm_autocovarianceMat_nat_le hY k.natAbs
    · have hk' : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
      rw [← neg_neg k, autocovarianceMat_neg, frobenius_norm_transpose, ← hk', Int.natAbs_neg]
      exact norm_autocovarianceMat_nat_le hY k.natAbs
  exact h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (momentBound_mono hY (by norm_num) hq) (by norm_num))
    (mixingCoeff_nonneg μ 𝒢 Y 2 k.natAbs))

end AutocovarianceBounds

section LagDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

private lemma norm_map_ofReal_matrix (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  simp only [Matrix.frobenius_norm_def, Matrix.map_apply, Complex.norm_real]

private lemma norm_exp_neg_two_pi_int_mul_I (s : ℝ) (k : ℤ) :
    ‖Complex.exp (-2 * Real.pi * s * k * Complex.I)‖ = 1 := by
  have h : (-2 * Real.pi * (s : ℂ) * (k : ℂ) * Complex.I) =
      ((-2 * Real.pi * s * k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Absolute summability of the power spectral density series
$\sum_{k=-\infty}^\infty e^{-j 2\pi s k} R[k]$. -/
theorem summable_autocovarianceMat {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (s : ℝ) :
    Summable (fun k : ℤ ↦ Complex.exp (-2 * Real.pi * s * k * Complex.I) •
      (autocovarianceMat μ Y k).map Complex.ofReal) := by
  have hg_nat : Summable (fun m : ℕ ↦ 2 * momentBound μ Y 2 * mixingCoeff μ 𝒢 Y 2 m) :=
    (hY.summable_mixingCoeff (by norm_num)).mul_left _
  have hg : Summable (fun k : ℤ ↦ 2 * momentBound μ Y 2 * mixingCoeff μ 𝒢 Y 2 k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hg_nat, by simpa using hg_nat⟩
  refine Summable.of_norm_bounded hg fun k ↦ ?_
  rw [norm_smul, norm_exp_neg_two_pi_int_mul_I s k, one_mul, norm_map_ofReal_matrix]
  exact norm_autocovarianceMat_le hY le_rfl k

private lemma outerComplex_toComplexVec_smul (z₁ z₂ : ℂ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    outerComplex (z₁ • toComplexVec u) (z₂ • toComplexVec v) =
      (z₁ * star z₂) • (outerReal u v).map Complex.ofReal := by
  ext i j
  simp only [outerComplex_apply, PiLp.smul_apply, toComplexVec_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, Matrix.map_apply, outerReal_apply,
    Complex.ofReal_mul]
  ring

private lemma weight_mul_star_exp (u : ℕ → ℝ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ j s, w j s = (u j : ℂ) * Complex.exp (-2 * Real.pi * j * s * Complex.I))
    (i j : ℕ) (s : ℝ) :
    w i s * star (w j s) =
      ((u i * u j : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * s * ((i : ℤ) - (j : ℤ)) * Complex.I) := by
  rw [hw i s, hw j s]
  have hstar : starRingEnd ℂ (Complex.exp (-2 * Real.pi * (j : ℂ) * (s : ℂ) * Complex.I)) =
      Complex.exp (2 * Real.pi * (j : ℂ) * (s : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
      Complex.conj_I]
    ring
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, hstar]
  calc ((u i : ℂ) * Complex.exp (-2 * Real.pi * i * s * Complex.I)) *
        ((u j : ℂ) * Complex.exp (2 * Real.pi * j * s * Complex.I))
      = ((u i : ℂ) * (u j : ℂ)) *
          (Complex.exp (-2 * Real.pi * i * s * Complex.I) *
            Complex.exp (2 * Real.pi * j * s * Complex.I)) := by ring
    _ = ((u i * u j : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * s * ((i : ℤ) - (j : ℤ)) * Complex.I) := by
          rw [← Complex.exp_add, Complex.ofReal_mul]; congr 2; push_cast; ring

private lemma integrable_sum_finset {ι E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Finite-lag expansion of the expected segment spectrum $\bar{\Phi}(s)$ for a real taper `u`. -/
theorem expectedSegmentSpectrum_eq_lag_sum {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (M K : ℕ) (u : ℕ → ℝ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ j s, w j s = (u j : ℂ) * Complex.exp (-2 * Real.pi * j * s * Complex.I))
    (s : ℝ) :
    expectedSegmentSpectrum μ M K w Y s =
      ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        ((∑ i ∈ Finset.Ico k.natAbs M, u (i - k.natAbs) * u i : ℝ) : ℂ) •
          (Complex.exp (-2 * Real.pi * s * k * Complex.I) •
            (autocovarianceMat μ Y k).map Complex.ofReal) := by
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun j ω ↦ Y j ω - processMean μ Y
  have hYc : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  let mapC : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.map Complex.ofReal
        map_add' := fun A B ↦ by ext i j; simp
        map_smul' := fun c A ↦ by ext i j; simp [Complex.real_smul] }
  have hint_pair : ∀ i j : ℕ,
      Integrable (fun ω ↦ outerComplex (w i s • toComplexVec (Yc i ω))
        (w j s • toComplexVec (Yc j ω))) μ := fun i j ↦ by
    have h1 := integrable_outerReal_of_memLp_two
      (hYc.memLp (by norm_num) i) (hYc.memLp (by norm_num) j)
    have h2 : (fun ω ↦ outerComplex (w i s • toComplexVec (Yc i ω))
        (w j s • toComplexVec (Yc j ω))) =
        fun ω ↦ (w i s * star (w j s)) • mapC (outerReal (Yc i ω) (Yc j ω)) :=
      funext fun ω ↦ outerComplex_toComplexVec_smul _ _ _ _
    rw [h2]; exact (mapC.integrable_comp h1).smul (w i s * star (w j s))
  have hexpand : expectedSegmentSpectrum μ M K w Y s =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (w i s * star (w j s)) •
          (autocovarianceMat μ Y ((i : ℤ) - (j : ℤ))).map Complex.ofReal := by
    rw [expectedSegmentSpectrum_def]
    have hsum_ω : (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y 0 s ω)
        (centeredSegmentFourier μ M K w Y 0 s ω)) =
        fun ω ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          outerComplex (w i s • toComplexVec (Yc i ω)) (w j s • toComplexVec (Yc j ω)) := by
      funext ω; rw [centeredSegmentFourier_eq_sum]; ext a b; dsimp only [Yc]
      simp only [zero_mul, zero_add, outerComplex_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, toComplexVec_apply, smul_eq_mul, star_sum, star_mul',
        Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply]
      exact Finset.sum_comm
    rw [hsum_ω, integral_sum_finset _ _ fun i _ ↦
      integrable_sum_finset _ _ fun j _ ↦ hint_pair i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset _ _ fun j _ ↦ hint_pair i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (fun ω ↦ outerComplex (w i s • toComplexVec (Yc i ω))
        (w j s • toComplexVec (Yc j ω))) =
        fun ω ↦ (w i s * star (w j s)) • mapC (outerReal (Yc i ω) (Yc j ω)) :=
      funext fun ω ↦ outerComplex_toComplexVec_smul _ _ _ _
    rw [hterm, integral_smul]
    refine congrArg ((w i s * star (w j s)) • ·) ((mapC.integral_comp_comm
      (integrable_outerReal_of_memLp_two (hYc.memLp (by norm_num) i)
        (hYc.memLp (by norm_num) j))).trans (congrArg mapC ?_))
    let k : ℤ := (i : ℤ) - (j : ℤ)
    let a₀ : ℕ := (-k).toNat
    have hi_eq : ((j : ℤ) + k).toNat = i := by omega
    have hstat_eq := ((isSecondOrderStationary_def μ Y).mp hstat).2 j a₀ k (by omega) (by omega)
    rw [autocovarianceMat_def]; dsimp only
    change ∫ ω, outerReal (Yc i ω) (Yc j ω) ∂μ =
      ∫ ω, outerReal (Yc ((a₀ : ℤ) + k).toNat ω) (Yc a₀ ω) ∂μ
    rw [← hi_eq]; exact hstat_eq
  rw [hexpand, ← Finset.sum_product']
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
  let lag : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  have hmaps : ∀ p ∈ S, lag p ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ) := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2; rw [Finset.mem_Ioo]; dsimp only [lag]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ioo] at hk
  let embed : ℕ → ℕ × ℕ := fun r ↦ if 0 ≤ k then (r, r - k.natAbs) else (r - k.natAbs, r)
  have hbij : ∑ p ∈ S with lag p = k,
      (w p.1 s * star (w p.2 s)) • (autocovarianceMat μ Y (lag p)).map Complex.ofReal =
      ∑ r ∈ Finset.Ico k.natAbs M,
        ((u (r - k.natAbs) * u r : ℝ) : ℂ) •
          (Complex.exp (-2 * Real.pi * s * k * Complex.I) •
            (autocovarianceMat μ Y k).map Complex.ofReal) := by
    refine (Finset.sum_bij (fun r _ ↦ embed r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun p hp ↦ ?_) (fun r hr ↦ ?_)).symm
    · rw [Finset.mem_Ico] at hr
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only [embed, lag]; split_ifs with hkn <;> omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; dsimp only [embed] at h
      split_ifs at h with hkn
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rcases hp with ⟨⟨hp1, hp2⟩, hlag⟩; dsimp only [lag] at hlag
      by_cases hkn : 0 ≤ k
      · refine ⟨p.1, Finset.mem_Ico.mpr ⟨by omega, hp1⟩, ?_⟩
        dsimp only [embed]; simp only [hkn, ↓reduceIte]
        exact Prod.ext rfl (by omega)
      · refine ⟨p.2, Finset.mem_Ico.mpr ⟨by omega, hp2⟩, ?_⟩
        dsimp only [embed]; simp only [hkn, ↓reduceIte]
        exact Prod.ext (by omega) rfl
    · rw [Finset.mem_Ico] at hr; dsimp only [embed, lag]
      split_ifs with hkn
      · have hlag_eq : (r : ℤ) - ((r - k.natAbs : ℕ) : ℤ) = k := by omega
        have hcast : (((r : ℤ) : ℂ) - (((r - k.natAbs : ℕ) : ℤ) : ℂ)) = (k : ℂ) := by
          exact_mod_cast hlag_eq
        rw [hlag_eq, weight_mul_star_exp u w hw r (r - k.natAbs) s, hcast]
        simp only [mul_comm (u r) (u (r - k.natAbs)), smul_smul]
      · have hlag_eq : ((r - k.natAbs : ℕ) : ℤ) - (r : ℤ) = k := by omega
        have hcast : ((((r - k.natAbs : ℕ) : ℤ) : ℂ) - ((r : ℤ) : ℂ)) = (k : ℂ) := by
          exact_mod_cast hlag_eq
        rw [hlag_eq, weight_mul_star_exp u w hw (r - k.natAbs) r s, hcast]
        simp only [smul_smul]
  rw [hbij, ← Finset.sum_smul, ← Complex.ofReal_sum]

end LagDecomposition

section BiasBounds

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

private lemma bias_bound_of_lag_weights {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} (u : ℕ → ℝ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ j s, w j s = (u j : ℂ) * Complex.exp (-2 * Real.pi * j * s * Complex.I))
    {q : ℝ≥0} (hq : 2 ≤ q) (s : ℝ) :
    ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M K w Y s‖ ≤
      2 * momentBound μ Y q *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      2 * momentBound μ Y q *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          mixingCoeff μ 𝒢 Y 2 k.natAbs *
            |1 - ∑ i ∈ Finset.Ico k.natAbs M, u (i - k.natAbs) * u i| := by
  let term : ℤ → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    Complex.exp (-2 * Real.pi * s * k * Complex.I) •
      (autocovarianceMat μ Y k).map Complex.ofReal
  let I : Finset ℤ := Finset.Ioo (-(M : ℤ)) (M : ℤ)
  have hsplit : ∑' k : ℤ, term k =
      (∑ k ∈ I, term k) + ∑' k : ℤ, if M ≤ k.natAbs then term k else 0 := by
    rw [← (summable_autocovarianceMat hY s).sum_add_tsum_compl (s := I),
      tsum_subtype (Iᶜ : Set ℤ) term]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hmem : k ∈ (Iᶜ : Set ℤ) ↔ M ≤ k.natAbs := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, I, Finset.mem_Ioo]; omega
    by_cases hk : M ≤ k.natAbs
    · simp [Set.indicator, hmem.mpr hk, hk]
    · simp [Set.indicator, show k ∉ (Iᶜ : Set ℤ) from fun h ↦ hk (hmem.mp h), hk]
  have hdiff : powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M K w Y s =
      (∑' k : ℤ, if M ≤ k.natAbs then term k else 0) +
      ∑ k ∈ I, ((1 - ∑ i ∈ Finset.Ico k.natAbs M, u (i - k.natAbs) * u i : ℝ) : ℂ) • term k := by
    rw [powerSpectralDensity_def, expectedSegmentSpectrum_eq_lag_sum hY hstat M K u w hw s]
    change (∑' k : ℤ, term k) - _ = _
    rw [hsplit, add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hterm_norm : ∀ k : ℤ,
      ‖term k‖ ≤ 2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 k.natAbs := fun k ↦ by
    dsimp only [term]
    rw [norm_smul, norm_exp_neg_two_pi_int_mul_I s k, one_mul, norm_map_ofReal_matrix]
    exact norm_autocovarianceMat_le hY hq k
  have hnn_term : ∀ k : ℤ, 0 ≤ 2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 k.natAbs := fun k ↦
    mul_nonneg (mul_nonneg (by norm_num) (momentBound_nonneg μ Y q))
      (mixingCoeff_nonneg μ 𝒢 Y 2 k.natAbs)
  have htail_sum : Summable (fun k : ℤ ↦
      if M ≤ k.natAbs then 2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) := by
    have hg_nat : Summable (fun m : ℕ ↦ 2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 m) :=
      (hY.summable_mixingCoeff (by norm_num)).mul_left _
    have hg : Summable (fun k : ℤ ↦ 2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 k.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]; exact ⟨hg_nat, by simpa using hg_nat⟩
    exact hg.of_nonneg_of_le (fun k ↦ by split_ifs; exacts [hnn_term k, le_rfl])
      (fun k ↦ by split_ifs; exacts [le_rfl, hnn_term k])
  have hnorm_bound : ∀ k : ℤ, ‖if M ≤ k.natAbs then term k else 0‖ ≤
      if M ≤ k.natAbs then 2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 k.natAbs else 0 :=
    fun k ↦ by split_ifs <;> simp [hterm_norm k]
  have htail_le : ‖∑' k : ℤ, if M ≤ k.natAbs then term k else 0‖ ≤
      2 * momentBound μ Y q *
        ∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0 := by
    have hs1 := htail_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_bound
    have h3 : (∑' k : ℤ, if M ≤ k.natAbs then
        2 * momentBound μ Y q * mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) =
        2 * momentBound μ Y q *
          ∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0 := by
      rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; split_ifs <;> ring
    exact (norm_tsum_le_tsum_norm hs1).trans ((hs1.tsum_le_tsum hnorm_bound htail_sum).trans_eq h3)
  have hhead_le : ‖∑ k ∈ I, ((1 - ∑ i ∈ Finset.Ico k.natAbs M, u (i - k.natAbs) * u i : ℝ) : ℂ) •
      term k‖ ≤
      2 * momentBound μ Y q * ∑ k ∈ I, mixingCoeff μ 𝒢 Y 2 k.natAbs *
        |1 - ∑ i ∈ Finset.Ico k.natAbs M, u (i - k.natAbs) * u i| := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hterm_norm k) (abs_nonneg _)).trans_eq (by ring)
  rw [hdiff]
  exact (norm_add_le _ _).trans (add_le_add htail_le hhead_le)

/-- Spectral/operator norm dominance $\|A\|_2 \le \|A\|_F$ for complex square matrices acting on
`EuclideanSpace ℂ (Fin n)`. -/
lemma opNorm_toEuclideanLin_le (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have hnormA : ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnormx : ‖x‖ ^ 2 = ∑ j : Fin n, ‖x j‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hnormAx : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 =
      ∑ i : Fin n, ‖∑ j : Fin n, A i j * x j‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x)), mul_pow,
    hnormAx, hnormA, hnormx, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin n ↦ ‖A i j‖)
    (fun j : Fin n ↦ ‖x j‖)
  calc ‖∑ j : Fin n, A i j * x j‖ ^ 2
      ≤ (∑ j : Fin n, ‖A i j‖ * ‖x j‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    _ ≤ (Real.sqrt (∑ j : Fin n, ‖A i j‖ ^ 2) * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2)) ^ 2 := by
          gcongr
    _ = (∑ j : Fin n, ‖A i j‖ ^ 2) * (∑ j : Fin n, ‖x j‖ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Proposition 1, Bullet 1 (`prop:bias`): Bartlett spectrum estimator bias bound
$\|\Phi(s) - \bar{\Phi}(s)\|_F \le 2 M_q(\mathbf{y})\sum_{|k|\ge M}\gamma_2(|k|,\mathbf{y}) +
\frac{2 M_q(\mathbf{y})}{M}\sum_{|k|<M}|k|\gamma_2(|k|,\mathbf{y})$ for $q \ge 2$. -/
theorem proposition_bias_bartlett {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M : ℕ} (hM : 1 ≤ M) {q : ℝ≥0} (hq : 2 ≤ q) (s : ℝ) :
    ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M M (bartlettWindow M) Y s‖ ≤
      2 * momentBound μ Y q *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      (2 * momentBound μ Y q / M) *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          (k.natAbs : ℝ) * mixingCoeff μ 𝒢 Y 2 k.natAbs := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hw : ∀ j s, bartlettWindow M j s =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * j * s * Complex.I) :=
    fun j s ↦ by rw [bartlettWindow_def, Complex.real_smul]
  refine (bias_bound_of_lag_weights hY hstat (M := M) (K := M)
    (fun _ ↦ (Real.sqrt M)⁻¹) (bartlettWindow M) hw hq s).trans_eq ?_
  congr 1
  have hterm : ∀ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
      mixingCoeff μ 𝒢 Y 2 k.natAbs *
        |1 - ∑ _ ∈ Finset.Ico k.natAbs M, (Real.sqrt M)⁻¹ * (Real.sqrt M)⁻¹| =
      (M : ℝ)⁻¹ * ((k.natAbs : ℝ) * mixingCoeff μ 𝒢 Y 2 k.natAbs) := fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk
    have hkM : k.natAbs ≤ M := by omega
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← sq, inv_pow, Real.sq_sqrt hMp.le,
      Nat.cast_sub hkM]
    have hsub : 1 - ((M : ℝ) - (k.natAbs : ℝ)) * (M : ℝ)⁻¹ = (k.natAbs : ℝ) * (M : ℝ)⁻¹ := by
      field_simp [hMp.ne']; ring
    rw [hsub, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hMp.le))]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

/-- Operator-norm corollary of `proposition_bias_bartlett` matching the $\ell_2 \to \ell_2$
operator norm notation $\|\Phi(s) - \bar{\Phi}(s)\|_2$ in `prop:bias`. -/
theorem proposition_bias_bartlett_opNorm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M : ℕ} (hM : 1 ≤ M) {q : ℝ≥0} (hq : 2 ≤ q) (s : ℝ) :
    ‖(Matrix.toEuclideanLin
      (powerSpectralDensity μ Y s -
        expectedSegmentSpectrum μ M M (bartlettWindow M) Y s)).toContinuousLinearMap‖ ≤
      2 * momentBound μ Y q *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      (2 * momentBound μ Y q / M) *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          (k.natAbs : ℝ) * mixingCoeff μ 𝒢 Y 2 k.natAbs :=
  (opNorm_toEuclideanLin_le _).trans (proposition_bias_bartlett hY hstat hM hq s)

private lemma sum_shift_taper_sq_le {M d : ℕ} (v : EuclideanSpace ℝ (Fin M)) (hdM : d ≤ M)
    (s : ℕ) (hs : s ≤ d) :
    ∑ i ∈ Finset.Ico d M, |(if h : i - s < M then v ⟨i - s, h⟩ else 0)| ^ 2 ≤ ‖v‖ ^ 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    let emb : ℕ → Fin M := fun i ↦ if h : i - s < M then ⟨i - s, h⟩ else ⟨0, hMpos⟩
    have hinj : Set.InjOn emb ↑(Finset.Ico d M) := fun i₁ hi₁ i₂ hi₂ h ↦ by
      rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂
      have h1 : i₁ - s < M := by omega
      have h2 : i₂ - s < M := by omega
      simp only [emb, dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_left_of_eq_true (eq_true h2), Fin.mk.injEq] at h
      omega
    have hmap : ∑ i ∈ Finset.Ico d M, |(if h : i - s < M then v ⟨i - s, h⟩ else 0)| ^ 2 =
        ∑ j ∈ (Finset.Ico d M).image emb, ‖v j‖ ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have h1 : i - s < M := by omega
      simp [emb, dite_eq_left_of_eq_true (eq_true h1), Real.norm_eq_abs]
    rw [hmap, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Proposition 1, Bullet 2 (repaired, `prop:bias`): Welch spectrum estimator bias bound with
the complemented autocorrelation factor $1 - \sum_{i=|k|}^{M-1} v_{i-|k|} v_i / \|v\|_2^2$. -/
theorem proposition_bias_welch_repaired {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} (v : EuclideanSpace ℝ (Fin M)) (hv : v ≠ 0)
    {q : ℝ≥0} (hq : 2 ≤ q) (s : ℝ) :
    ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M K (welchWindow M v) Y s‖ ≤
      2 * momentBound μ Y q *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      2 * momentBound μ Y q *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          mixingCoeff μ 𝒢 Y 2 k.natAbs *
            (1 - ∑ i ∈ Finset.Ico k.natAbs M,
              (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
                (if h2 : i < M then v ⟨i, h2⟩ else 0) / ‖v‖ ^ 2) := by
  let u : ℕ → ℝ := fun i ↦ if hi : i < M then v ⟨i, hi⟩ / ‖v‖ else 0
  have hw : ∀ j s, welchWindow M v j s =
      (u j : ℂ) * Complex.exp (-2 * Real.pi * j * s * Complex.I) := fun j s ↦ by
    rw [welchWindow_def]; dsimp only [u]; split_ifs <;> simp
  refine (bias_bound_of_lag_weights hY hstat (M := M) (K := K)
    u (welchWindow M v) hw hq s).trans_eq ?_
  congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ioo] at hk
  have hkM : k.natAbs ≤ M := by omega
  have hsum_eq : ∑ i ∈ Finset.Ico k.natAbs M, u (i - k.natAbs) * u i =
      ∑ i ∈ Finset.Ico k.natAbs M,
        (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
          (if h2 : i < M then v ⟨i, h2⟩ else 0) / ‖v‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have h1 : i - k.natAbs < M := by omega
    simp only [u, dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hi.2)]
    ring
  rw [hsum_eq]; congr 1
  refine abs_of_nonneg (sub_nonneg.mpr ?_)
  rw [← Finset.sum_div, div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hv))]
  have ha := sum_shift_taper_sq_le v hkM k.natAbs le_rfl
  have hb := sum_shift_taper_sq_le v hkM 0 (Nat.zero_le _)
  simp only [Nat.sub_zero] at hb
  calc ∑ i ∈ Finset.Ico k.natAbs M,
        (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
          (if h2 : i < M then v ⟨i, h2⟩ else 0)
      ≤ ∑ i ∈ Finset.Ico k.natAbs M,
          |(if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0)| *
            |(if h2 : i < M then v ⟨i, h2⟩ else 0)| :=
          Finset.sum_le_sum fun _ _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ Real.sqrt (∑ i ∈ Finset.Ico k.natAbs M,
          |(if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0)| ^ 2) *
        Real.sqrt (∑ i ∈ Finset.Ico k.natAbs M, |(if h2 : i < M then v ⟨i, h2⟩ else 0)| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (‖v‖ ^ 2) * Real.sqrt (‖v‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ‖v‖ ^ 2 := Real.mul_self_sqrt (sq_nonneg _)

/-- Operator-norm corollary of `proposition_bias_welch_repaired` matching the $\ell_2 \to \ell_2$
operator norm notation $\|\Phi(s) - \bar{\Phi}(s)\|_2$ in `prop:bias`. -/
theorem proposition_bias_welch_repaired_opNorm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} (v : EuclideanSpace ℝ (Fin M)) (hv : v ≠ 0)
    {q : ℝ≥0} (hq : 2 ≤ q) (s : ℝ) :
    ‖(Matrix.toEuclideanLin
      (powerSpectralDensity μ Y s -
        expectedSegmentSpectrum μ M K (welchWindow M v) Y s)).toContinuousLinearMap‖ ≤
      2 * momentBound μ Y q *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      2 * momentBound μ Y q *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          mixingCoeff μ 𝒢 Y 2 k.natAbs *
            (1 - ∑ i ∈ Finset.Ico k.natAbs M,
              (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
                (if h2 : i < M then v ⟨i, h2⟩ else 0) / ‖v‖ ^ 2) :=
  (opNorm_toEuclideanLin_le _).trans (proposition_bias_welch_repaired hY hstat v hv hq s)

end BiasBounds

section WelchCounterexample

/-- Fair Bernoulli coin measure on `Bool` for the Welch bias counterexample. -/
noncomputable def counterexampleCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

lemma counterexampleCoinMeasure_def :
    counterexampleCoinMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by rfl

private instance instIsProbabilityMeasure_coin :
    IsProbabilityMeasure counterexampleCoinMeasure := by
  refine ⟨?_⟩; rw [counterexampleCoinMeasure_def]; simp [ENNReal.inv_two_add_inv_two]

/-- Product probability space
$(\Omega, \mu) = (\{0, 1\}^{\mathbb{N}}, \mathrm{Bern}(1/2)^{\otimes \mathbb{N}})$. -/
noncomputable def counterexampleMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ counterexampleCoinMeasure

lemma counterexampleMeasure_def :
    counterexampleMeasure = Measure.infinitePi fun _ : ℕ ↦ counterexampleCoinMeasure := by rfl

private instance instIsProbabilityMeasure_counterexample :
    IsProbabilityMeasure counterexampleMeasure := by
  rw [counterexampleMeasure_def]; infer_instance

/-- Rademacher sign $\varepsilon_k(\omega) \in \{\pm 1\}$ at coordinate $k \in \mathbb{N}$. -/
def counterexampleEps (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then 1 else -1

lemma counterexampleEps_def (k : ℕ) (ω : ℕ → Bool) :
    counterexampleEps k ω = if ω k then 1 else -1 := by rfl

/-- Past $\sigma$-algebra $\mathcal{F}_k = \sigma(\varepsilon_0, \dots, \varepsilon_{k+1})$. -/
@[instance_reducible]
def counterexamplePast (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Iic (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance

/-- Future $\sigma$-algebra
$\mathcal{G}_k = \sigma(\varepsilon_{k+2}, \varepsilon_{k+3}, \dots)$. -/
@[instance_reducible]
def counterexampleFuture (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Ioi (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance

/-- Stationary $1$-dependent Rademacher moving-average process
$Y_k(\omega) = \varepsilon_{k+1}(\omega) + \varepsilon_k(\omega) \in \mathbb{R}^1$. -/
def counterexampleProcess (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ counterexampleEps (k + 1) ω + counterexampleEps k ω

lemma counterexampleProcess_def (k : ℕ) (ω : ℕ → Bool) :
    counterexampleProcess k ω =
      WithLp.toLp 2 fun _ : Fin 1 ↦ counterexampleEps (k + 1) ω + counterexampleEps k ω := by rfl

private lemma measurable_eps (k : ℕ) : Measurable (counterexampleEps k) :=
  (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply k)

private lemma integrable_eps (k : ℕ) : Integrable (counterexampleEps k) counterexampleMeasure :=
  Integrable.of_bound (measurable_eps k).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      simp only [counterexampleEps_def, Real.norm_eq_abs]; split_ifs <;> norm_num)

private lemma integrable_eps_mul (c d : ℕ) :
    Integrable (fun ω ↦ counterexampleEps c ω * counterexampleEps d ω) counterexampleMeasure :=
  Integrable.of_bound ((measurable_eps c).mul (measurable_eps d)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      simp only [counterexampleEps_def, Real.norm_eq_abs]; split_ifs <;> norm_num)

private lemma stronglyMeasurable_eps_comap (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
      (counterexampleEps k) :=
  ((measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
    (comap_measurable (fun ω : ℕ → Bool ↦ ω k))).stronglyMeasurable

private lemma iIndepFun_coords :
    iIndepFun (fun (j : ℕ) (ω : ℕ → Bool) ↦ ω j) counterexampleMeasure := by
  rw [counterexampleMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)

private lemma isDiscretePastFuturePair_counterexample :
    IsDiscretePastFuturePair counterexampleMeasure counterexamplePast counterexampleFuture := by
  rw [isDiscretePastFuturePair_def]
  refine ⟨fun k ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le,
    fun k ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le,
    fun k₁ k₂ hk ↦ iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ∈ Set.Iic (k₂ + 1)) ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) j
      (Set.mem_Iic.mpr (by simp only [Set.mem_Iic] at hj; omega)),
    fun k₁ k₂ hk ↦ iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ∈ Set.Ioi (k₁ + 1)) ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) j
      (Set.mem_Ioi.mpr (by simp only [Set.mem_Ioi] at hj; omega)),
    fun k ↦ indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le)
      iIndepFun_coords (Set.Iic_disjoint_Ioi le_rfl)⟩

private lemma integral_eps_zero (k : ℕ) :
    ∫ ω, counterexampleEps k ω ∂counterexampleMeasure = 0 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hfin : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  change ∫ ω, f (ω k) ∂counterexampleMeasure = 0
  rw [← integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,
    counterexampleMeasure_def, Measure.infinitePi_map_eval, counterexampleCoinMeasure_def,
    integral_add_measure (.of_finite) (.of_finite), integral_smul_measure, integral_smul_measure]
  simp [f]

private lemma eps_sq (k : ℕ) (ω : ℕ → Bool) :
    counterexampleEps k ω * counterexampleEps k ω = 1 := by
  simp only [counterexampleEps_def]; split_ifs <;> norm_num

private lemma integral_eps_mul_eps {j k : ℕ} (hjk : j ≠ k) :
    ∫ ω, counterexampleEps j ω * counterexampleEps k ω ∂counterexampleMeasure = 0 := by
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance)
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance) counterexampleMeasure :=
    iIndepFun_coords.indepFun hjk
  have hce : counterexampleMeasure[counterexampleEps j |
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
      =ᵐ[counterexampleMeasure] 0 := by
    filter_upwards [condExp_indep_eq (measurable_pi_apply j).comap_le
      (measurable_pi_apply k).comap_le (stronglyMeasurable_eps_comap j) hind] with ω hω
    rw [hω, integral_eps_zero j, Pi.zero_apply]
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (f := counterexampleEps k) (g := counterexampleEps j)
    (m := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance)
    (stronglyMeasurable_eps_comap k) (integrable_eps_mul k j) (integrable_eps j)
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm (counterexampleEps j ω) _),
    ← integral_condExp (measurable_pi_apply k).comap_le]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, hce] with ω h1 h2
  have h1' : counterexampleMeasure[counterexampleEps k * counterexampleEps j |
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω =
      counterexampleEps k ω * counterexampleMeasure[counterexampleEps j |
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω := h1
  have h2' : counterexampleMeasure[counterexampleEps j |
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω = 0 := h2
  change counterexampleMeasure[counterexampleEps k * counterexampleEps j |
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance] ω = 0
  rw [h1', h2', mul_zero]

private lemma condExp_eps_of_le {j k : ℕ} (hjk : j ≤ k + 1) :
    counterexampleMeasure[counterexampleEps j | counterexampleFuture k]
      =ᵐ[counterexampleMeasure] 0 := by
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance)
      (counterexampleFuture k) counterexampleMeasure := by
    have hdisj : Disjoint ({j} : Set ℕ) (Set.Ioi (k + 1)) :=
      Set.disjoint_singleton_left.mpr (by simp only [Set.mem_Ioi]; omega)
    simpa [counterexampleFuture] using indep_iSup_of_disjoint
      (fun i ↦ (measurable_pi_apply i).comap_le) iIndepFun_coords hdisj
  filter_upwards [condExp_indep_eq (measurable_pi_apply j).comap_le
    (isDiscretePastFuturePair_counterexample.future_le k)
    (stronglyMeasurable_eps_comap j) hind] with ω hω
  rw [hω, integral_eps_zero j, Pi.zero_apply]

private lemma condExp_eps_of_gt {j k : ℕ} (hjk : k + 1 < j) :
    counterexampleMeasure[counterexampleEps j | counterexampleFuture k] = counterexampleEps j :=
  condExp_of_stronglyMeasurable (isDiscretePastFuturePair_counterexample.future_le k)
    ((stronglyMeasurable_eps_comap j).mono
      (le_iSup₂ (f := fun i (_ : i ∈ Set.Ioi (k + 1)) ↦
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) j hjk))
    (integrable_eps j)

private noncomputable def toFin1L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    1 (fun x ↦ by simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs])

private lemma norm_toFin1L (x : ℝ) : ‖toFin1L x‖ = |x| := by
  change ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ x : EuclideanSpace ℝ (Fin 1))‖ = |x|
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma aesm_counterexampleProcess (k : ℕ) :
    AEStronglyMeasurable (counterexampleProcess k) counterexampleMeasure :=
  toFin1L.continuous.comp_aestronglyMeasurable
    ((measurable_eps (k + 1)).add (measurable_eps k)).aestronglyMeasurable

private lemma norm_counterexampleProcess_le_two (k : ℕ) (ω : ℕ → Bool) :
    ‖counterexampleProcess k ω‖ ≤ 2 := by
  change ‖toFin1L (counterexampleEps (k + 1) ω + counterexampleEps k ω)‖ ≤ 2
  rw [norm_toFin1L]
  have h1 : |counterexampleEps (k + 1) ω| = 1 := by
    simp only [counterexampleEps_def]; split_ifs <;> norm_num
  have h2 : |counterexampleEps k ω| = 1 := by
    simp only [counterexampleEps_def]; split_ifs <;> norm_num
  linarith [abs_add_le (counterexampleEps (k + 1) ω) (counterexampleEps k ω)]

private lemma eLpNorm_toFin1L_two (f : (ℕ → Bool) → ℝ)
    (hf : AEStronglyMeasurable f counterexampleMeasure) :
    eLpNorm (fun ω ↦ toFin1L (f ω)) 2 counterexampleMeasure = eLpNorm f 2 counterexampleMeasure :=
  eLpNorm_congr_norm_ae (toFin1L.continuous.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun ω ↦ norm_toFin1L (f ω))

private lemma eLpNorm_eps_two (k : ℕ) :
    eLpNorm (counterexampleEps k) 2 counterexampleMeasure = 1 := by
  have hnorm : ∀ ω, ‖counterexampleEps k ω‖ = ‖(1 : ℝ)‖ := fun ω ↦ by
    simp only [counterexampleEps_def, Real.norm_eq_abs]; split_ifs <;> norm_num
  rw [eLpNorm_congr_norm_ae (measurable_eps k).aestronglyMeasurable
      aestronglyMeasurable_const (Eventually.of_forall hnorm),
    eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero counterexampleMeasure)]
  simp

private lemma eLpNorm_process_two (k : ℕ) :
    (eLpNorm (counterexampleProcess k) 2 counterexampleMeasure).toReal = Real.sqrt 2 := by
  have hmeas := aesm_counterexampleProcess k
  have hsq : ∫ ω, ‖counterexampleProcess k ω‖ ^ 2 ∂counterexampleMeasure = 2 := by
    have hfun : (fun ω ↦ ‖counterexampleProcess k ω‖ ^ 2) =
        fun ω ↦ 2 + 2 * (counterexampleEps (k + 1) ω * counterexampleEps k ω) := by
      ext ω
      change ‖toFin1L (counterexampleEps (k + 1) ω + counterexampleEps k ω)‖ ^ 2 = _
      rw [norm_toFin1L, sq_abs]
      calc (counterexampleEps (k + 1) ω + counterexampleEps k ω) ^ 2
          = counterexampleEps (k + 1) ω * counterexampleEps (k + 1) ω +
              counterexampleEps k ω * counterexampleEps k ω +
              2 * (counterexampleEps (k + 1) ω * counterexampleEps k ω) := by ring
        _ = 2 + 2 * (counterexampleEps (k + 1) ω * counterexampleEps k ω) := by
              rw [eps_sq (k + 1) ω, eps_sq k ω]; ring
    rw [hfun, integral_add (integrable_const _) ((integrable_eps_mul (k + 1) k).const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_eps_mul_eps (by omega), mul_zero, add_zero]
  have h2_eq : (eLpNorm (counterexampleProcess k) 2 counterexampleMeasure).toReal ^ 2 =
      ∫ ω, ‖counterexampleProcess k ω‖ ^ 2 ∂counterexampleMeasure := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat]
    have hexp : (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hexp, ENNReal.rpow_one]
    have hnn : 0 ≤ᶠ[ae counterexampleMeasure] fun ω ↦ ‖counterexampleProcess k ω‖ ^ 2 :=
      Eventually.of_forall fun _ ↦ sq_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hnn (hmeas.norm.pow 2)]
    congr 1; refine lintegral_congr fun ω ↦ ?_
    have hpow : (‖counterexampleProcess k ω‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (‖counterexampleProcess k ω‖ ^ 2) := by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact hpow
  rw [hsq] at h2_eq
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (counterexampleProcess k) 2 counterexampleMeasure),
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

private lemma sub_condExp_process_of_two_le {τ k : ℕ} (hτ : 2 ≤ τ) (hτk : τ ≤ k) :
    (fun ω ↦ counterexampleProcess k ω -
      (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω)
      =ᵐ[counterexampleMeasure] 0 := by
  have hproc : counterexampleProcess k =
      ⇑toFin1L ∘ (counterexampleEps (k + 1) + counterexampleEps k) := rfl
  have hcomm := toFin1L.comp_condExp_comm
    (m := counterexampleFuture (k - τ)) ((integrable_eps (k + 1)).add (integrable_eps k))
  have hadd := condExp_add (integrable_eps (k + 1)) (integrable_eps k)
    (counterexampleFuture (k - τ))
  filter_upwards [hcomm, hadd] with ω h1 h2
  rw [hproc, ← h1]; dsimp only [Function.comp_apply, Pi.add_apply]
  rw [h2, Pi.add_apply, condExp_eps_of_gt (j := k + 1) (k := k - τ) (by omega),
    condExp_eps_of_gt (j := k) (k := k - τ) (by omega), Pi.zero_apply]
  exact sub_self _

private lemma eLpNorm_sub_condExp_counterexample {τ k : ℕ} (hτk : τ ≤ k) :
    eLpNorm (fun ω ↦ counterexampleProcess k ω -
        (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω)
      2 counterexampleMeasure =
      if τ = 0 then ENNReal.ofReal (Real.sqrt 2) else if τ = 1 then 1 else 0 := by
  have hproc : counterexampleProcess k =
      ⇑toFin1L ∘ (counterexampleEps (k + 1) + counterexampleEps k) := rfl
  by_cases hτ0 : τ = 0
  · subst hτ0; simp only [Nat.sub_zero, ↓reduceIte]
    have hcomm := toFin1L.comp_condExp_comm
      (m := counterexampleFuture k) ((integrable_eps (k + 1)).add (integrable_eps k))
    have hadd := condExp_add (integrable_eps (k + 1)) (integrable_eps k) (counterexampleFuture k)
    have hae : (fun ω ↦ counterexampleProcess k ω -
        (counterexampleMeasure[counterexampleProcess k | counterexampleFuture k]) ω)
        =ᵐ[counterexampleMeasure] counterexampleProcess k := by
      filter_upwards [hcomm, hadd, condExp_eps_of_le (j := k + 1) (k := k) le_rfl,
        condExp_eps_of_le (j := k) (k := k) (by omega)] with ω h1 h2 h3 h4
      rw [hproc, ← h1]; dsimp only [Function.comp_apply, Pi.add_apply]
      rw [h2, Pi.add_apply, h3, h4, Pi.zero_apply, add_zero, map_zero, sub_zero]
    rw [eLpNorm_congr_ae hae]
    have h2_eq := eLpNorm_process_two k
    have hne : eLpNorm (counterexampleProcess k) 2 counterexampleMeasure ≠ ⊤ := by
      intro htop; rw [htop, ENNReal.toReal_top] at h2_eq
      linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    rw [← ENNReal.ofReal_toReal hne, h2_eq]
  · by_cases hτ1 : τ = 1
    · subst hτ1; simp only [one_ne_zero, ↓reduceIte]
      have hcomm := toFin1L.comp_condExp_comm
        (m := counterexampleFuture (k - 1)) ((integrable_eps (k + 1)).add (integrable_eps k))
      have hadd := condExp_add (integrable_eps (k + 1)) (integrable_eps k)
        (counterexampleFuture (k - 1))
      have hae : (fun ω ↦ counterexampleProcess k ω -
          (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - 1)]) ω)
          =ᵐ[counterexampleMeasure] fun ω ↦ toFin1L (counterexampleEps k ω) := by
        filter_upwards [hcomm, hadd,
          condExp_eps_of_le (j := k) (k := k - 1) (by omega)] with ω h1 h2 h3
        rw [hproc, ← h1]; dsimp only [Function.comp_apply, Pi.add_apply]
        rw [h2, Pi.add_apply, condExp_eps_of_gt (j := k + 1) (k := k - 1) (by omega), h3,
          Pi.zero_apply, add_zero, map_add, add_sub_cancel_left]
      rw [eLpNorm_congr_ae hae, eLpNorm_toFin1L_two _ (measurable_eps k).aestronglyMeasurable,
        eLpNorm_eps_two k]
    · simp only [hτ0, hτ1, ↓reduceIte]
      rw [eLpNorm_congr_ae (sub_condExp_process_of_two_le (by omega) hτk), eLpNorm_zero]

/-- The $1$-dependent Rademacher moving-average process is discrete-time $L$-mixing. -/
theorem isDiscreteLMixing_counterexample :
    IsDiscreteLMixing counterexampleMeasure counterexamplePast counterexampleFuture
      counterexampleProcess := by
  rw [isDiscreteLMixing_def]
  refine ⟨isDiscretePastFuturePair_counterexample, fun k ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hm1 := ((stronglyMeasurable_eps_comap (k + 1)).mono
      (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic (k + 1)) ↦
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) (k + 1)
        (Set.mem_Iic.mpr le_rfl))).measurable
    have hm0 := ((stronglyMeasurable_eps_comap k).mono
      (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic (k + 1)) ↦
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) k
        (Set.mem_Iic.mpr (by omega)))).measurable
    exact toFin1L.continuous.comp_stronglyMeasurable (hm1.add hm0).stronglyMeasurable
  · have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hq).ne'
    refine (iSup_le fun k ↦ ?_).trans_lt (show (2 : ℝ≥0∞) < ⊤ by norm_num)
    refine (eLpNorm_mono_ae_real (aesm_counterexampleProcess k)
      (Eventually.of_forall (norm_counterexampleProcess_le_two k))).trans ?_
    rw [eLpNorm_const (2 : ℝ) hq0 (IsProbabilityMeasure.ne_zero counterexampleMeasure)]
    simp [Real.eNorm_eq_ofReal]
  · have htail : ∀ τ : ℕ, 2 ≤ τ →
        (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
          eLpNorm (fun ω ↦ counterexampleProcess k ω -
            (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω)
            q counterexampleMeasure) = 0 := fun τ hτ ↦
      le_antisymm (iSup₂_le fun k hk ↦ by
        rw [eLpNorm_congr_ae (sub_condExp_process_of_two_le hτ hk), eLpNorm_zero]) bot_le
    rw [tsum_eq_sum (s := Finset.range 2) (fun τ hτ ↦ htail τ (by simp at hτ; omega))]
    refine ENNReal.sum_lt_top.mpr fun τ _ ↦ ?_
    refine (iSup₂_le fun k _ ↦ ?_).trans_lt (show (4 : ℝ≥0∞) < ⊤ by norm_num)
    have hmeas : AEStronglyMeasurable (fun ω ↦ counterexampleProcess k ω -
        (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω)
        counterexampleMeasure :=
      (aesm_counterexampleProcess k).sub (stronglyMeasurable_condExp.mono
        (isDiscretePastFuturePair_counterexample.future_le _)).aestronglyMeasurable
    have hbdd : ∀ᵐ ω ∂counterexampleMeasure,
        ‖counterexampleProcess k ω -
          (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω‖ ≤
          (4 : ℝ) := by
      filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm
        (Eventually.of_forall (norm_counterexampleProcess_le_two k))] with ω hω
      linarith [norm_sub_le (counterexampleProcess k ω)
        ((counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω),
        norm_counterexampleProcess_le_two k ω]
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hq).ne'
    refine (eLpNorm_mono_ae_real hmeas hbdd).trans ?_
    rw [eLpNorm_const (4 : ℝ) hq0 (IsProbabilityMeasure.ne_zero counterexampleMeasure)]
    simp [Real.eNorm_eq_ofReal]

private lemma integral_outerReal_counterexample (r m : ℕ) :
    ∫ ω, outerReal (counterexampleProcess r ω) (counterexampleProcess m ω)
      ∂counterexampleMeasure =
    Matrix.of fun _ _ : Fin 1 ↦
      if r = m then (2 : ℝ) else if r = m + 1 ∨ m = r + 1 then 1 else 0 := by
  have hint_m : Integrable (fun ω ↦ outerReal (counterexampleProcess r ω)
      (counterexampleProcess m ω)) counterexampleMeasure :=
    integrable_outerReal_of_memLp_two
      (isDiscreteLMixing_counterexample.memLp (by norm_num) r)
      (isDiscreteLMixing_counterexample.memLp (by norm_num) m)
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp only [Matrix.of_apply]
  have hcomm_int : (matrixEntryProj (n := 1) 0 0) (∫ ω, outerReal (counterexampleProcess r ω)
      (counterexampleProcess m ω) ∂counterexampleMeasure) =
      ∫ ω, matrixEntryProj (n := 1) 0 0 (outerReal (counterexampleProcess r ω)
        (counterexampleProcess m ω)) ∂counterexampleMeasure :=
    ((matrixEntryProj (n := 1) 0 0).integral_comp_comm hint_m).symm
  change (matrixEntryProj (n := 1) 0 0) (∫ ω, outerReal (counterexampleProcess r ω)
    (counterexampleProcess m ω) ∂counterexampleMeasure) = _
  refine hcomm_int.trans ?_
  have hfun : ∀ ω, matrixEntryProj (n := 1) 0 0 (outerReal (counterexampleProcess r ω)
      (counterexampleProcess m ω)) =
      counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω +
        counterexampleEps (r + 1) ω * counterexampleEps m ω +
        counterexampleEps r ω * counterexampleEps (m + 1) ω +
        counterexampleEps r ω * counterexampleEps m ω := fun ω ↦ by
    have hp : ∀ j, (counterexampleProcess j ω) 0 =
        counterexampleEps (j + 1) ω + counterexampleEps j ω := fun j ↦ by
      rw [counterexampleProcess_def]
    change outerReal (counterexampleProcess r ω) (counterexampleProcess m ω) 0 0 = _
    rw [outerReal_apply, hp r, hp m]; ring
  refine (integral_congr_ae (Eventually.of_forall hfun)).trans ?_
  have hsplit :
      ∫ ω, (counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω +
        counterexampleEps (r + 1) ω * counterexampleEps m ω +
        counterexampleEps r ω * counterexampleEps (m + 1) ω +
        counterexampleEps r ω * counterexampleEps m ω) ∂counterexampleMeasure =
      ∫ ω, counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω ∂counterexampleMeasure +
      ∫ ω, counterexampleEps (r + 1) ω * counterexampleEps m ω ∂counterexampleMeasure +
      ∫ ω, counterexampleEps r ω * counterexampleEps (m + 1) ω ∂counterexampleMeasure +
      ∫ ω, counterexampleEps r ω * counterexampleEps m ω ∂counterexampleMeasure := by
    have hi1 := integrable_eps_mul (r + 1) (m + 1)
    have hi2 := integrable_eps_mul (r + 1) m
    have hi3 := integrable_eps_mul r (m + 1)
    have hi4 := integrable_eps_mul r m
    have h123 : Integrable (fun ω ↦
        counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω +
        counterexampleEps (r + 1) ω * counterexampleEps m ω +
        counterexampleEps r ω * counterexampleEps (m + 1) ω) counterexampleMeasure :=
      (hi1.add hi2).add hi3
    have h12 : Integrable (fun ω ↦
        counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω +
        counterexampleEps (r + 1) ω * counterexampleEps m ω) counterexampleMeasure :=
      hi1.add hi2
    rw [integral_add (f := fun ω ↦
        counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω +
        counterexampleEps (r + 1) ω * counterexampleEps m ω +
        counterexampleEps r ω * counterexampleEps (m + 1) ω)
        (g := fun ω ↦ counterexampleEps r ω * counterexampleEps m ω) h123 hi4,
      integral_add (f := fun ω ↦
        counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω +
        counterexampleEps (r + 1) ω * counterexampleEps m ω)
        (g := fun ω ↦ counterexampleEps r ω * counterexampleEps (m + 1) ω) h12 hi3,
      integral_add (f := fun ω ↦ counterexampleEps (r + 1) ω * counterexampleEps (m + 1) ω)
        (g := fun ω ↦ counterexampleEps (r + 1) ω * counterexampleEps m ω) hi1 hi2]
  rw [hsplit]
  by_cases hrm : r = m
  · subst hrm
    simp only [↓reduceIte, eps_sq, integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_eps_mul_eps (show r + 1 ≠ r by omega),
      integral_eps_mul_eps (show r ≠ r + 1 by omega)]
    norm_num
  · by_cases hrm1 : r = m + 1
    · subst hrm1
      simp only [hrm, ↓reduceIte, eps_sq, integral_const, probReal_univ, smul_eq_mul,
        mul_one, integral_eps_mul_eps (show m + 2 ≠ m + 1 by omega),
        integral_eps_mul_eps (show m + 2 ≠ m by omega),
        integral_eps_mul_eps (show m + 1 ≠ m by omega)]
      norm_num
    · by_cases hmr1 : m = r + 1
      · subst hmr1
        simp only [hrm, ↓reduceIte, or_true, eps_sq, integral_const, probReal_univ, smul_eq_mul,
          mul_one, integral_eps_mul_eps (show r + 1 ≠ r + 2 by omega),
          integral_eps_mul_eps (show r ≠ r + 2 by omega),
          integral_eps_mul_eps (show r ≠ r + 1 by omega)]
        norm_num
      · simp only [hrm, hrm1, hmr1, or_self, ↓reduceIte]
        rw [integral_eps_mul_eps (show r + 1 ≠ m + 1 by omega),
          integral_eps_mul_eps (show r + 1 ≠ m by omega),
          integral_eps_mul_eps (show r ≠ m + 1 by omega),
          integral_eps_mul_eps (show r ≠ m by omega)]
        norm_num

private lemma integral_counterexampleProcess_zero (i : ℕ) :
    ∫ ω, counterexampleProcess i ω ∂counterexampleMeasure = 0 := by
  have hint : Integrable (fun ω ↦ counterexampleEps (i + 1) ω + counterexampleEps i ω)
      counterexampleMeasure :=
    (integrable_eps (i + 1)).add (integrable_eps i)
  have hproc : (fun ω ↦ counterexampleProcess i ω) =
      fun ω ↦ toFin1L (counterexampleEps (i + 1) ω + counterexampleEps i ω) := rfl
  rw [hproc, toFin1L.integral_comp_comm hint,
    integral_add (integrable_eps (i + 1)) (integrable_eps i),
    integral_eps_zero (i + 1), integral_eps_zero i, add_zero, map_zero]

/-- The $1$-dependent Rademacher moving-average process is second-order stationary. -/
theorem isSecondOrderStationary_counterexample :
    IsSecondOrderStationary counterexampleMeasure counterexampleProcess := by
  rw [isSecondOrderStationary_def]
  refine ⟨fun i ↦ by rw [integral_counterexampleProcess_zero i, processMean_def,
    integral_counterexampleProcess_zero 0], fun i j k hik hjk ↦ ?_⟩
  rw [processMean_def, integral_counterexampleProcess_zero 0]
  simp only [sub_zero, integral_outerReal_counterexample]
  ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp only [Matrix.of_apply]
  have h1 : (((i : ℤ) + k).toNat = i) ↔ k = 0 := by omega
  have h2 : (((j : ℤ) + k).toNat = j) ↔ k = 0 := by omega
  have h3 : (((i : ℤ) + k).toNat = i + 1 ∨ i = ((i : ℤ) + k).toNat + 1) ↔
      (k = 1 ∨ k = -1) := by
    constructor <;> intro h <;> rcases h with h | h <;> [left; right; left; right] <;> omega
  have h4 : (((j : ℤ) + k).toNat = j + 1 ∨ j = ((j : ℤ) + k).toNat + 1) ↔
      (k = 1 ∨ k = -1) := by
    constructor <;> intro h <;> rcases h with h | h <;> [left; right; left; right] <;> omega
  simp only [h1, h2, h3, h4]

private lemma momentBound_counterexample_two :
    momentBound counterexampleMeasure counterexampleProcess 2 = Real.sqrt 2 := by
  rw [momentBound_def]
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  rw [h2]
  have heq : (⨆ k : ℕ, eLpNorm (counterexampleProcess k) 2 counterexampleMeasure) =
      ENNReal.ofReal (Real.sqrt 2) := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · have hne := isDiscreteLMixing_counterexample.eLpNorm_ne_top (q := 2) (by norm_num) k
      rw [h2] at hne; rw [← ENNReal.ofReal_toReal hne, eLpNorm_process_two k]
    · have h0 := le_iSup (fun k : ℕ ↦ eLpNorm (counterexampleProcess k) 2 counterexampleMeasure) 0
      have hne := isDiscreteLMixing_counterexample.eLpNorm_ne_top (q := 2) (by norm_num) 0
      rw [h2] at hne; rwa [← ENNReal.ofReal_toReal hne, eLpNorm_process_two 0] at h0
  rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma mixingCoeff_counterexample_two (τ : ℕ) :
    mixingCoeff counterexampleMeasure counterexampleFuture counterexampleProcess 2 τ =
      if τ = 0 then Real.sqrt 2 else if τ = 1 then 1 else 0 := by
  rw [mixingCoeff_def, ENNReal.coe_ofNat]
  have heq : (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
      eLpNorm (fun ω ↦ counterexampleProcess k ω -
        (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω)
        2 counterexampleMeasure) =
      if τ = 0 then ENNReal.ofReal (Real.sqrt 2) else if τ = 1 then 1 else 0 := by
    refine le_antisymm
      (iSup₂_le fun k hk ↦ le_of_eq (eLpNorm_sub_condExp_counterexample hk)) ?_
    have hτ := le_iSup₂ (f := fun k (_ : τ ≤ k) ↦
      eLpNorm (fun ω ↦ counterexampleProcess k ω -
        (counterexampleMeasure[counterexampleProcess k | counterexampleFuture (k - τ)]) ω)
        2 counterexampleMeasure) τ le_rfl
    rwa [eLpNorm_sub_condExp_counterexample (le_rfl : τ ≤ τ)] at hτ
  rw [heq]; split_ifs <;> simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma autocovarianceMat_counterexample (k : ℤ) :
    autocovarianceMat counterexampleMeasure counterexampleProcess k =
      Matrix.of fun _ _ : Fin 1 ↦
        if k = 0 then (2 : ℝ) else if k = 1 ∨ k = -1 then 1 else 0 := by
  rw [autocovarianceMat_def, processMean_def, integral_counterexampleProcess_zero 0]
  dsimp only; simp only [sub_zero, integral_outerReal_counterexample]
  ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp only [Matrix.of_apply]
  have h1 : ((((-k).toNat : ℤ) + k).toNat = (-k).toNat) ↔ k = 0 := by omega
  have h2 : ((((-k).toNat : ℤ) + k).toNat = (-k).toNat + 1 ∨
      (-k).toNat = (((-k).toNat : ℤ) + k).toNat + 1) ↔ (k = 1 ∨ k = -1) := by
    constructor <;> intro h <;> rcases h with h | h <;> [left; right; left; right] <;> omega
  simp only [h1, h2]

/-- The counterexample taper $v = (1, -1)^\top \in \mathbb{R}^2$. -/
def counterexampleTaper : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

lemma counterexampleTaper_ne_zero : counterexampleTaper ≠ 0 := by
  intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp [counterexampleTaper] at h0

lemma norm_counterexampleTaper_sq : ‖counterexampleTaper‖ ^ 2 = 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [counterexampleTaper]; norm_num

private lemma counterexample_psd_sub_ess :
    powerSpectralDensity counterexampleMeasure counterexampleProcess 0 -
      expectedSegmentSpectrum counterexampleMeasure 2 1
        (welchWindow 2 counterexampleTaper) counterexampleProcess 0 =
      Matrix.of fun _ _ : Fin 1 ↦ (3 : ℂ) := by
  have ht0 : counterexampleTaper ⟨0, by omega⟩ = 1 := rfl
  have ht1 : counterexampleTaper ⟨1, by omega⟩ = -1 := rfl
  have hpsd : powerSpectralDensity counterexampleMeasure counterexampleProcess 0 =
      Matrix.of fun _ _ : Fin 1 ↦ (4 : ℂ) := by
    rw [powerSpectralDensity_def]
    have hsupp : ∀ k : ℤ, k ∉ ({-1, 0, 1} : Finset ℤ) →
        Complex.exp (-2 * Real.pi * (0 : ℝ) * k * Complex.I) •
          (autocovarianceMat counterexampleMeasure counterexampleProcess k).map
            Complex.ofReal = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [autocovarianceMat_counterexample k]
      ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [hk.1, hk.2.1, hk.2.2]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [autocovarianceMat_counterexample, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, one_smul, Matrix.add_apply, Matrix.of_apply]; norm_num
  have hess : expectedSegmentSpectrum counterexampleMeasure 2 1
      (welchWindow 2 counterexampleTaper) counterexampleProcess 0 =
      Matrix.of fun _ _ : Fin 1 ↦ (1 : ℂ) := by
    let u : ℕ → ℝ := fun i ↦ if hi : i < 2 then counterexampleTaper ⟨i, hi⟩ /
      ‖counterexampleTaper‖ else 0
    have hw : ∀ j s, welchWindow 2 counterexampleTaper j s =
        (u j : ℂ) * Complex.exp (-2 * Real.pi * j * s * Complex.I) := fun j s ↦ by
      rw [welchWindow_def]; dsimp only [u]; split_ifs <;> simp
    rw [expectedSegmentSpectrum_eq_lag_sum isDiscreteLMixing_counterexample
      isSecondOrderStationary_counterexample 2 1 u (welchWindow 2 counterexampleTaper) hw 0]
    simp only [Nat.cast_ofNat]
    rw [show Finset.Ioo (-(2 : ℤ)) (2 : ℤ) = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [autocovarianceMat_counterexample, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [show ((-1 : ℤ)).natAbs = 1 from rfl, show ((0 : ℤ)).natAbs = 0 from rfl,
      show ((1 : ℤ)).natAbs = 1 from rfl, show Finset.Ico (0 : ℕ) 2 = {0, 1} by decide,
      show Finset.Ico (1 : ℕ) 2 = {1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [u]
    simp only [Nat.sub_self, Nat.sub_zero, Nat.ofNat_pos, Nat.lt_add_one, ↓reduceDIte, ht0, ht1]
    norm_num
    have ht_ne : ‖counterexampleTaper‖ ≠ 0 := norm_ne_zero_iff.mpr counterexampleTaper_ne_zero
    field_simp [ht_ne]; norm_cast; rw [norm_counterexampleTaper_sq]; norm_num
  rw [hpsd, hess]; ext a b; simp only [Matrix.sub_apply, Matrix.of_apply]; norm_num

private lemma counterexample_welch_rhs_lt_three :
    2 * momentBound counterexampleMeasure counterexampleProcess 2 *
        (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then
          mixingCoeff counterexampleMeasure counterexampleFuture counterexampleProcess 2 k.natAbs
          else 0) +
      2 * momentBound counterexampleMeasure counterexampleProcess 2 *
        ∑ k ∈ Finset.Ioo (-2 : ℤ) 2,
          mixingCoeff counterexampleMeasure counterexampleFuture counterexampleProcess 2 k.natAbs *
            ∑ i ∈ Finset.Ico k.natAbs 2,
              (if h1 : i - k.natAbs < 2 then counterexampleTaper ⟨i - k.natAbs, h1⟩ else 0) *
                (if h2 : i < 2 then counterexampleTaper ⟨i, h2⟩ else 0) /
                  ‖counterexampleTaper‖ ^ 2 < 3 := by
  have ht0 : counterexampleTaper ⟨0, by omega⟩ = 1 := rfl
  have ht1 : counterexampleTaper ⟨1, by omega⟩ = -1 := rfl
  have htail : (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then
      mixingCoeff counterexampleMeasure counterexampleFuture counterexampleProcess 2 k.natAbs
      else 0) = 0 := by
    rw [tsum_eq_sum (s := ∅) fun k _ ↦ by
      split_ifs with hk
      · rw [mixingCoeff_counterexample_two k.natAbs]
        simp [show k.natAbs ≠ 0 by omega, show k.natAbs ≠ 1 by omega]
      · rfl]
    simp
  have hhead : (∑ k ∈ Finset.Ioo (-2 : ℤ) 2,
      mixingCoeff counterexampleMeasure counterexampleFuture counterexampleProcess 2 k.natAbs *
        ∑ i ∈ Finset.Ico k.natAbs 2,
          (if h1 : i - k.natAbs < 2 then counterexampleTaper ⟨i - k.natAbs, h1⟩ else 0) *
            (if h2 : i < 2 then counterexampleTaper ⟨i, h2⟩ else 0) /
              ‖counterexampleTaper‖ ^ 2) = Real.sqrt 2 - 1 := by
    rw [show Finset.Ioo (-2 : ℤ) 2 = {-1, 0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, show ((-1 : ℤ)).natAbs = 1 from rfl,
      show ((0 : ℤ)).natAbs = 0 from rfl, show ((1 : ℤ)).natAbs = 1 from rfl,
      mixingCoeff_counterexample_two 0, mixingCoeff_counterexample_two 1,
      show Finset.Ico (0 : ℕ) 2 = {0, 1} by decide, show Finset.Ico (1 : ℕ) 2 = {1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
    simp only [↓reduceIte, one_ne_zero, Nat.sub_self, Nat.sub_zero, Nat.ofNat_pos, Nat.lt_add_one,
      ↓reduceDIte, ht0, ht1, norm_counterexampleTaper_sq]
    norm_num; ring
  rw [momentBound_counterexample_two, htail, hhead]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Literal second bullet of Proposition 1 (`prop:bias`, `arXiv:2504.00217v1 main.tex`,
lines 407–409, missing the `1 -` factor) is false on a stationary $1$-dependent Rademacher
moving-average process (`LHS = 3 > 4 - 2√2 = RHS`). -/
theorem proposition_bias_welch_literal_false :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)},
        IsDiscreteLMixing μ ℱ 𝒢 Y → IsSecondOrderStationary μ Y → 1 ≤ n →
        ∀ {M K : ℕ} (v : EuclideanSpace ℝ (Fin M)), 1 ≤ K → K ≤ M → v ≠ 0 →
          ∀ {q : ℝ≥0}, 2 ≤ q → ∀ (s : ℝ), s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
            ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M K (welchWindow M v) Y s‖ ≤
              2 * momentBound μ Y q *
                (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
              2 * momentBound μ Y q * ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
                mixingCoeff μ 𝒢 Y 2 k.natAbs * ∑ i ∈ Finset.Ico k.natAbs M,
                  (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
                    (if h2 : i < M then v ⟨i, h2⟩ else 0) / ‖v‖ ^ 2) := by
  intro hclaim
  have hbound := hclaim (n := 1) (μ := counterexampleMeasure) isDiscreteLMixing_counterexample
    isSecondOrderStationary_counterexample le_rfl (M := 2) (K := 1) counterexampleTaper le_rfl
    (by norm_num) counterexampleTaper_ne_zero (q := 2) le_rfl 0 (by norm_num)
  simp only [Nat.cast_ofNat] at hbound; rw [counterexample_psd_sub_ess] at hbound
  have hlhs : ‖Matrix.of fun _ _ : Fin 1 ↦ (3 : ℂ)‖ = 3 := by
    rw [Matrix.frobenius_norm_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.of_apply]; norm_num
  linarith [hlhs, hbound, counterexample_welch_rhs_lt_three]

/-- Operator-norm refutation of the literal second bullet of `prop:bias` (missing the `1 -`
complement factor) using the $\ell_2 \to \ell_2$ operator norm on the stationary $1$-dependent
Rademacher moving-average counterexample. -/
theorem proposition_bias_welch_literal_opNorm_false :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)},
        IsDiscreteLMixing μ ℱ 𝒢 Y → IsSecondOrderStationary μ Y → 1 ≤ n →
        ∀ {M K : ℕ} (v : EuclideanSpace ℝ (Fin M)), 1 ≤ K → K ≤ M → v ≠ 0 →
          ∀ {q : ℝ≥0}, 2 ≤ q → ∀ (s : ℝ), s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
            ‖(Matrix.toEuclideanLin
              (powerSpectralDensity μ Y s -
                expectedSegmentSpectrum μ M K (welchWindow M v) Y s)).toContinuousLinearMap‖ ≤
              2 * momentBound μ Y q *
                (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
              2 * momentBound μ Y q * ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
                mixingCoeff μ 𝒢 Y 2 k.natAbs * ∑ i ∈ Finset.Ico k.natAbs M,
                  (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
                    (if h2 : i < M then v ⟨i, h2⟩ else 0) / ‖v‖ ^ 2) := by
  intro hclaim
  have hbound := hclaim (n := 1) (μ := counterexampleMeasure) isDiscreteLMixing_counterexample
    isSecondOrderStationary_counterexample le_rfl (M := 2) (K := 1) counterexampleTaper le_rfl
    (by norm_num) counterexampleTaper_ne_zero (q := 2) le_rfl 0 (by norm_num)
  simp only [Nat.cast_ofNat] at hbound; rw [counterexample_psd_sub_ess] at hbound
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (3 : ℂ)
  let e : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [e]
  have hAe : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap e‖ = 3 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [A, e, Matrix.toLpLin_apply]
  have hle := (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm e
  rw [hAe, he, mul_one] at hle
  linarith [hle, hbound, counterexample_welch_rhs_lt_three]

end WelchCounterexample

end Papers.arxiv_2504_00217
