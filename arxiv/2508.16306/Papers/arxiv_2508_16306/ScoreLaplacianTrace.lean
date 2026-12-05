module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.JacobianDeriv

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Score Laplacian Integration-by-Parts and Jacobian Cube Trace Bounds (`arXiv:2508.16306v1`)

This module proves the exact integration-by-parts identity for
`E_{q_t}[⟪Δ s_r, (∇ s_r) s_r⟫]`, the pointwise posterior covariance bound on
`tr((∇ s_r)³)`, and the chi-squared pairing moment bounds supporting `Lemma A.16`.

## Source correspondence

* `main.tex`, Lemma A.16 (, lines
  878–931).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Algebraic and Derivative Helpers -/

private theorem frob_norm_sq_eq_sum_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem norm_sq_eq_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private theorem abs_entry_le_frob {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ ‖A‖ := by
  have hsq : |A i j| ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [frob_norm_sq_eq_sum_sq, sq_abs]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  nlinarith [abs_nonneg (A i j), norm_nonneg A]

private theorem norm_toEuclideanLin_sq_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [toEuclideanLin_apply_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)

private theorem coordDeriv_mul {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun w ↦ f w * g w) z = coordDeriv i f z * g z + f z * coordDeriv i g z := by
  rw [coordDeriv_def, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_def]
  ring

private theorem coordDeriv_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι) (k : Fin d)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    coordDeriv k (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, coordDeriv k (f i) z := by
  rw [coordDeriv_def, (HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← coordDeriv_def]

private theorem mul_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x * y| ≤ (a * b) * B ^ (k + l) := by
  rw [abs_mul, pow_add]
  have hm := mul_le_mul hx hy (abs_nonneg _) (mul_nonneg ha (pow_nonneg (by linarith) k))
  linarith [show a * B ^ k * (b * B ^ l) = a * b * (B ^ k * B ^ l) by ring]

private theorem add_pow_bound {B x y a b : ℝ} {k : ℕ} (hx : |x| ≤ a * B ^ k)
    (hy : |y| ≤ b * B ^ k) : |x + y| ≤ (a + b) * B ^ k :=
  (abs_add_le x y).trans (by linarith)

/-! ### Exact Integration-by-Parts Identity for `E_{q_t}[⟪Δ s_r, (∇ s_r) s_r⟫]` -/

theorem trace_cube_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (A * A * A) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, A i j * A j k * A k i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem integrable_trace_rescaledScoreJacobian_cube {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ Matrix.trace
      (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
        rescaledScoreJacobian pData t z)) (rescaledMarginal pData t) := by
  let h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i j z ↦ rescaledScoreJacobian pData t z i j
  have hh_sm : ∀ i j : Fin d, ContDiff ℝ ∞ (h i j) := fun i j ↦ by
    have hfn : h i j = fun z ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z :=
      funext fun z ↦ rescaledScoreJacobian_apply pData t z i j
    rw [hfn]
    exact contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht i) j
  have htr_cont : Continuous (fun z ↦ Matrix.trace
      (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
        rescaledScoreJacobian pData t z)) := by
    have hfn : (fun z ↦ Matrix.trace (rescaledScoreJacobian pData t z *
        rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z)) =
        fun z ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, h i j z * h j k z * h k i z :=
      funext fun z ↦ trace_cube_eq_sum _
    rw [hfn]
    exact (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
      ((hh_sm i j).mul (hh_sm j k)).mul (hh_sm k i)).continuous
  obtain ⟨C, hC0, hC⟩ := pointwise_quartic_bounds pData ht le_rfl
  have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
  rw [rescaledMarginal_eq_withDensity pData ht,
    integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hvol : Integrable (fun z ↦ rescaledDensity pData t z * Matrix.trace
      (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
        rescaledScoreJacobian pData t z)) volume := by
    refine integrable_volume_of_density_mul_quartic_bound pData ht
      ((contDiff_rescaledDensity pData ht).continuous.mul htr_cont).aestronglyMeasurable
      (C := (d : ℝ) ^ 3 * C ^ 3) (k := 6) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hM1 := one_le_posteriorQuarticMoment pData ht z
    have hH_e : ∀ a b : Fin d, |h a b z| ≤ C * (posteriorQuarticMoment pData t z) ^ 2 :=
      fun a b ↦ (abs_entry_le_frob _ a b).trans (hC t ⟨le_rfl, le_rfl⟩ z).2.1
    have htr_abs : |Matrix.trace (rescaledScoreJacobian pData t z *
        rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z)| ≤
        ((d : ℝ) ^ 3 * C ^ 3) * (posteriorQuarticMoment pData t z) ^ 6 := by
      rw [trace_cube_eq_sum]
      calc |∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, h i j z * h j k z * h k i z|
          ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, |h i j z * h j k z * h k i z| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ∑ _k : Fin d,
              C ^ 3 * (posteriorQuarticMoment pData t z) ^ 6 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
              (mul_pow_bound hM1 (by positivity)
                (mul_pow_bound hM1 hC0 (hH_e i j) (hH_e j k)) (hH_e k i)).trans_eq (by ring)
        _ = ((d : ℝ) ^ 3 * C ^ 3) * (posteriorQuarticMoment pData t z) ^ 6 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left htr_abs hq0]
  exact hvol.congr (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul])

theorem integral_vecLaplacian_inner_jacobian_mul_score {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ⟪vecLaplacian (rescaledScore pData t) z,
        (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)⟫
        ∂rescaledMarginal pData t =
      -(∫ z, ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2
          ∂rescaledMarginal pData t) +
        (1 / 2 : ℝ) *
          (∫ z, scalarLaplacian (rescaledDensity pData t) z *
            ‖rescaledScoreJacobian pData t z‖ ^ 2) -
        ∫ z, Matrix.trace
          (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
            rescaledScoreJacobian pData t z) ∂rescaledMarginal pData t := by
  let q := rescaledDensity pData t
  let s := rescaledScore pData t
  let H := rescaledScoreJacobian pData t
  let h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j z ↦ H z i j
  let a := vecLaplacian s
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (H z).toEuclideanLin (s z)
  have hq_sm : ContDiff ℝ ∞ q := contDiff_rescaledDensity pData ht
  have hs_sm : ∀ i : Fin d, ContDiff ℝ ∞ (fun w ↦ s w i) :=
    fun i ↦ contDiff_rescaledScore_coord pData ht i
  have hh_sm : ∀ i j : Fin d, ContDiff ℝ ∞ (h i j) := fun i j ↦ by
    have hfn : h i j = fun w ↦ coordDeriv j (fun u ↦ s u i) w :=
      funext fun w ↦ rescaledScoreJacobian_apply pData t w i j
    rw [hfn]; exact contDiff_coordDeriv_of_contDiff (hs_sm i) j
  have hq_d : Differentiable ℝ q := hq_sm.differentiable (by simp)
  have hs_d : ∀ i : Fin d, Differentiable ℝ (fun w ↦ s w i) :=
    fun i ↦ (hs_sm i).differentiable (by simp)
  have hh_d : ∀ i j : Fin d, Differentiable ℝ (h i j) :=
    fun i j ↦ (hh_sm i j).differentiable (by simp)
  have hHsq_sm : ContDiff ℝ ∞ (fun w ↦ ‖H w‖ ^ 2) := by
    have hfn : (fun w ↦ ‖H w‖ ^ 2) = fun w ↦ ∑ i : Fin d, ∑ j : Fin d, (h i j w) ^ 2 :=
      funext fun w ↦ frob_norm_sq_eq_sum_sq (H w)
    rw [hfn]; exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hh_sm i j).pow 2
  have hHsq_d : Differentiable ℝ (fun w ↦ ‖H w‖ ^ 2) := hHsq_sm.differentiable (by simp)
  let V : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k z ↦ ∑ i : Fin d, ∑ j : Fin d, q z * h i k z * h i j z * s z j
  let U : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j z ↦ q z * s z j * ‖H z‖ ^ 2
  have hV_d : ∀ k : Fin d, Differentiable ℝ (V k) := fun k ↦
    Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
      (((hq_d.mul (hh_d i k)).mul (hh_d i j)).mul (hs_d j))
  have hU_d : ∀ j : Fin d, Differentiable ℝ (U j) := fun j ↦ (hq_d.mul (hs_d j)).mul hHsq_d
  have hdV_eq : ∀ k : Fin d, ∀ z,
      coordDeriv k (V k) z = ∑ i : Fin d, ∑ j : Fin d,
        (q z * s z k * h i k z * h i j z * s z j +
          q z * coordDeriv k (h i k) z * h i j z * s z j +
          q z * h i k z * coordDeriv k (h i j) z * s z j +
          q z * h i k z * h i j z * h j k z) := fun k z ↦ by
    have hV_term_d : ∀ i j : Fin d,
        DifferentiableAt ℝ (fun w ↦ q w * h i k w * h i j w * s w j) z :=
      fun i j ↦ (((hq_d z).mul (hh_d i k z)).mul (hh_d i j z)).mul (hs_d j z)
    have hV_inner_d : ∀ i : Fin d,
        DifferentiableAt ℝ (fun w ↦ ∑ j : Fin d, q w * h i k w * h i j w * s w j) z :=
      fun i ↦ DifferentiableAt.fun_sum fun j _ ↦ hV_term_d i j
    dsimp only [V]
    rw [coordDeriv_finsetSum (f := fun i w ↦ ∑ j : Fin d, q w * h i k w * h i j w * s w j)
      Finset.univ k fun i _ ↦ hV_inner_d i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordDeriv_finsetSum (f := fun j w ↦ q w * h i k w * h i j w * s w j)
      Finset.univ k fun j _ ↦ hV_term_d i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordDeriv_mul (f := fun w ↦ q w * h i k w * h i j w) (g := fun w ↦ s w j) k
        (((hq_d z).mul (hh_d i k z)).mul (hh_d i j z)) (hs_d j z),
      coordDeriv_mul (f := fun w ↦ q w * h i k w) (g := h i j) k
        ((hq_d z).mul (hh_d i k z)) (hh_d i j z),
      coordDeriv_mul (f := q) (g := h i k) k (hq_d z) (hh_d i k z),
      coordDeriv_rescaledDensity pData ht k z,
      show coordDeriv k (fun w ↦ s w j) z = h j k z from
        (rescaledScoreJacobian_apply pData t z j k).symm]
    ring
  have hdHsq_eq : ∀ j : Fin d, ∀ z,
      coordDeriv j (fun w ↦ ‖H w‖ ^ 2) z =
        2 * ∑ i : Fin d, ∑ k : Fin d, h i k z * coordDeriv j (h i k) z := fun j z ↦ by
    have hfn : (fun w ↦ ‖H w‖ ^ 2) = fun w ↦ ∑ i : Fin d, ∑ k : Fin d, (h i k w) ^ 2 :=
      funext fun w ↦ frob_norm_sq_eq_sum_sq (H w)
    have hsq_d : ∀ i k : Fin d, DifferentiableAt ℝ (fun w ↦ (h i k w) ^ 2) z :=
      fun i k ↦ (hh_d i k z).pow 2
    rw [hfn, coordDeriv_finsetSum Finset.univ j fun i _ ↦
      DifferentiableAt.fun_sum fun k _ ↦ hsq_d i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordDeriv_finsetSum Finset.univ j fun k _ ↦ hsq_d i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun w ↦ (h i k w) ^ 2) = fun w ↦ h i k w * h i k w from funext fun w ↦ sq _,
      coordDeriv_mul j (hh_d i k z) (hh_d i k z)]
    ring
  have hdU_eq : ∀ j : Fin d, ∀ z,
      coordDeriv j (U j) z = coordDeriv j (coordDeriv j q) z * ‖H z‖ ^ 2 +
        2 * q z * s z j * ∑ i : Fin d, ∑ k : Fin d, h i k z * coordDeriv j (h i k) z :=
      fun j z ↦ by
    have hU_rew : U j = fun w ↦ coordDeriv j q w * ‖H w‖ ^ 2 :=
      funext fun w ↦ by dsimp only [U]; rw [coordDeriv_rescaledDensity pData ht j w]
    have hcdq_d : DifferentiableAt ℝ (coordDeriv j q) z :=
      (contDiff_coordDeriv_of_contDiff hq_sm j).differentiable (by simp) z
    rw [hU_rew, coordDeriv_mul j hcdq_d (hHsq_d z), coordDeriv_rescaledDensity pData ht j z,
      hdHsq_eq j z]
    ring
  obtain ⟨C, hC0, hC⟩ := pointwise_quartic_bounds pData ht le_rfl
  have hs_e : ∀ z i, |s z i| ≤ C * (posteriorQuarticMoment pData t z) ^ 1 := fun z i ↦ by
    rw [pow_one]
    exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s z) i : |s z i| ≤ ‖s z‖).trans
      (hC t ⟨le_rfl, le_rfl⟩ z).1
  have hh_e : ∀ z i j, |h i j z| ≤ C * (posteriorQuarticMoment pData t z) ^ 2 := fun z i j ↦
    (abs_entry_le_frob (H z) i j).trans (hC t ⟨le_rfl, le_rfl⟩ z).2.1
  have hdh_e : ∀ z i j k, |coordDeriv k (h i j) z| ≤ C * (posteriorQuarticMoment pData t z) ^ 3 :=
      fun z i j k ↦ by
    rw [show h i j = fun w ↦ coordDeriv j (fun u ↦ s u i) w from
      funext fun w ↦ rescaledScoreJacobian_apply pData t w i j]
    exact (hC t ⟨le_rfl, le_rfl⟩ z).2.2.1 i j k
  have hH2_e : ∀ z, |‖H z‖ ^ 2| ≤ C ^ 2 * (posteriorQuarticMoment pData t z) ^ 4 := fun z ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hC t ⟨le_rfl, le_rfl⟩ z).2.1 2).trans_eq (by ring)
  have hV_int : ∀ k : Fin d, Integrable (V k) volume := fun k ↦ by
    refine integrable_volume_of_density_mul_quartic_bound pData ht
      (hV_d k).continuous.aestronglyMeasurable
      (C := (d : ℝ) ^ 2 * C ^ 3) (k := 5) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hM1 := one_le_posteriorQuarticMoment pData ht z
    have hfac : V k z = q z * ∑ i : Fin d, ∑ j : Fin d, h i k z * h i j z * s z j := by
      simp only [V, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinner : ∀ i j : Fin d, |h i k z * h i j z * s z j| ≤
        C ^ 3 * (posteriorQuarticMoment pData t z) ^ 5 := fun i j ↦
      (mul_pow_bound hM1 (by positivity)
        (mul_pow_bound hM1 hC0 (hh_e z i k) (hh_e z i j)) (hs_e z j)).trans_eq (by ring)
    have habs : |∑ i : Fin d, ∑ j : Fin d, h i k z * h i j z * s z j| ≤
        ((d : ℝ) ^ 2 * C ^ 3) * (posteriorQuarticMoment pData t z) ^ 5 :=
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hinner i j).trans_eq
          (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring))
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left habs hq0]
  have hdV_int : ∀ k : Fin d, Integrable (coordDeriv k (V k)) volume := fun k ↦ by
    have hcont : Continuous (coordDeriv k (V k)) := (contDiff_coordDeriv_of_contDiff
      (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        (((hq_sm.mul (hh_sm i k)).mul (hh_sm i j)).mul (hs_sm j))) k).continuous
    refine integrable_volume_of_density_mul_quartic_bound pData ht hcont.aestronglyMeasurable
      (C := (d : ℝ) ^ 2 * (C ^ 4 + 3 * C ^ 3)) (k := 6) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hM1 := one_le_posteriorQuarticMoment pData ht z
    have hfac : coordDeriv k (V k) z = q z * ∑ i : Fin d, ∑ j : Fin d,
        (s z k * h i k z * h i j z * s z j + coordDeriv k (h i k) z * h i j z * s z j +
          h i k z * coordDeriv k (h i j) z * s z j + h i k z * h i j z * h j k z) := by
      rw [hdV_eq k z, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinner : ∀ i j : Fin d,
        |s z k * h i k z * h i j z * s z j + coordDeriv k (h i k) z * h i j z * s z j +
          h i k z * coordDeriv k (h i j) z * s z j + h i k z * h i j z * h j k z| ≤
        (C ^ 4 + 3 * C ^ 3) * (posteriorQuarticMoment pData t z) ^ 6 := fun i j ↦ by
      have ht1 := (mul_pow_bound hM1 (by positivity) (mul_pow_bound hM1 (by positivity)
        (mul_pow_bound hM1 hC0 (hs_e z k) (hh_e z i k)) (hh_e z i j)) (hs_e z j)).trans_eq
        (by ring : _ = C ^ 4 * (posteriorQuarticMoment pData t z) ^ 6)
      have ht2 := (mul_pow_bound hM1 (by positivity)
        (mul_pow_bound hM1 hC0 (hdh_e z i k k) (hh_e z i j)) (hs_e z j)).trans_eq
        (by ring : _ = C ^ 3 * (posteriorQuarticMoment pData t z) ^ 6)
      have ht3 := (mul_pow_bound hM1 (by positivity)
        (mul_pow_bound hM1 hC0 (hh_e z i k) (hdh_e z i j k)) (hs_e z j)).trans_eq
        (by ring : _ = C ^ 3 * (posteriorQuarticMoment pData t z) ^ 6)
      have ht4 := (mul_pow_bound hM1 (by positivity)
        (mul_pow_bound hM1 hC0 (hh_e z i k) (hh_e z i j)) (hh_e z j k)).trans_eq
        (by ring : _ = C ^ 3 * (posteriorQuarticMoment pData t z) ^ 6)
      exact (add_pow_bound (add_pow_bound (add_pow_bound ht1 ht2) ht3) ht4).trans_eq (by ring)
    have habs : |∑ i : Fin d, ∑ j : Fin d,
        (s z k * h i k z * h i j z * s z j + coordDeriv k (h i k) z * h i j z * s z j +
          h i k z * coordDeriv k (h i j) z * s z j + h i k z * h i j z * h j k z)| ≤
        ((d : ℝ) ^ 2 * (C ^ 4 + 3 * C ^ 3)) * (posteriorQuarticMoment pData t z) ^ 6 :=
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hinner i j).trans_eq
          (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring))
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left habs hq0]
  have hU_int : ∀ j : Fin d, Integrable (U j) volume := fun j ↦ by
    refine integrable_volume_of_density_mul_quartic_bound pData ht
      (hU_d j).continuous.aestronglyMeasurable (C := C ^ 3) (k := 5) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hle := (mul_pow_bound (one_le_posteriorQuarticMoment pData ht z) hC0 (hs_e z j)
      (hH2_e z)).trans_eq (by ring : _ = C ^ 3 * (posteriorQuarticMoment pData t z) ^ 5)
    rw [show U j z = q z * (s z j * ‖H z‖ ^ 2) by dsimp [U]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left hle hq0]
  have hdU_int : ∀ j : Fin d, Integrable (coordDeriv j (U j)) volume := fun j ↦ by
    have hcont : Continuous (coordDeriv j (U j)) :=
      (contDiff_coordDeriv_of_contDiff ((hq_sm.mul (hs_sm j)).mul hHsq_sm) j).continuous
    refine integrable_volume_of_density_mul_quartic_bound pData ht hcont.aestronglyMeasurable
      (C := (C + C ^ 2) * C ^ 2 + 2 * (d : ℝ) ^ 2 * C ^ 3) (k := 6) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hM1 := one_le_posteriorQuarticMoment pData ht z
    have hddq : coordDeriv j (coordDeriv j q) z = q z * (h j j z + (s z j) ^ 2) := by
      rw [show coordDeriv j q = fun w ↦ q w * s w j from
          funext fun w ↦ coordDeriv_rescaledDensity pData ht j w,
        coordDeriv_mul j (hq_d z) (hs_d j z), coordDeriv_rescaledDensity pData ht j z,
        show coordDeriv j (fun w ↦ s w j) z = h j j z from
          (rescaledScoreJacobian_apply pData t z j j).symm]
      ring
    have hfac : coordDeriv j (U j) z = q z * ((h j j z + (s z j) ^ 2) * ‖H z‖ ^ 2 +
        2 * s z j * ∑ i : Fin d, ∑ k : Fin d, h i k z * coordDeriv j (h i k) z) := by
      rw [hdU_eq j z, hddq]; ring
    have hs2 : |(s z j) ^ 2| ≤ C ^ 2 * (posteriorQuarticMoment pData t z) ^ 2 := by
      rw [sq]; exact (mul_pow_bound hM1 hC0 (hs_e z j) (hs_e z j)).trans_eq (by ring)
    have hterm1 : |(h j j z + (s z j) ^ 2) * ‖H z‖ ^ 2| ≤
        ((C + C ^ 2) * C ^ 2) * (posteriorQuarticMoment pData t z) ^ 6 :=
      (mul_pow_bound hM1 (by positivity) (add_pow_bound (hh_e z j j) hs2) (hH2_e z)).trans_eq
        (by ring)
    have hinner_k : ∀ i k : Fin d, |h i k z * coordDeriv j (h i k) z| ≤
        C ^ 2 * (posteriorQuarticMoment pData t z) ^ 5 := fun i k ↦
      (mul_pow_bound hM1 hC0 (hh_e z i k) (hdh_e z i k j)).trans_eq (by ring)
    have hsum : |∑ i : Fin d, ∑ k : Fin d, h i k z * coordDeriv j (h i k) z| ≤
        ((d : ℝ) ^ 2 * C ^ 2) * (posteriorQuarticMoment pData t z) ^ 5 :=
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hinner_k i k).trans_eq
          (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring))
    have hterm2 : |2 * s z j * ∑ i : Fin d, ∑ k : Fin d, h i k z * coordDeriv j (h i k) z| ≤
        (2 * (d : ℝ) ^ 2 * C ^ 3) * (posteriorQuarticMoment pData t z) ^ 6 :=
      (mul_pow_bound hM1 (by positivity) (show |2 * s z j| ≤ (2 * C) *
        (posteriorQuarticMoment pData t z) ^ 1 by
          rw [abs_mul, abs_of_pos two_pos]; linarith [hs_e z j]) hsum).trans_eq (by ring)
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left (add_pow_bound hterm1 hterm2) hq0]
  have hpt : ∀ z,
      (∑ k : Fin d, coordDeriv k (V k) z) - (1 / 2 : ℝ) * (∑ j : Fin d, coordDeriv j (U j) z) =
        q z * ‖b z‖ ^ 2 + q z * ⟪a z, b z⟫ - (1 / 2 : ℝ) * (scalarLaplacian q z * ‖H z‖ ^ 2) +
          q z * Matrix.trace (H z * H z * H z) := fun z ↦ by
    have hsumV : (∑ k : Fin d, coordDeriv k (V k) z) =
        (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, q z * s z k * h i k z * h i j z * s z j) +
        (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, q z * coordDeriv k (h i k) z * h i j z * s z j) +
        (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, q z * h i k z * coordDeriv k (h i j) z * s z j) +
        (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, q z * h i k z * h i j z * h j k z) := by
      simp_rw [hdV_eq, Finset.sum_add_distrib]
    have hT1 : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, q z * s z k * h i k z * h i j z * s z j) =
        q z * ‖b z‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toEuclideanLin_apply_eq, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [h]; ring
    have hT2 : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        q z * coordDeriv k (h i k) z * h i j z * s z j) = q z * ⟪a z, b z⟫ := by
      have hinn : ⟪a z, b z⟫ = ∑ i : Fin d, a z i * b z i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hinn, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have ha_i : a z i = ∑ k : Fin d, coordDeriv k (h i k) z := by
        dsimp only [a, h]; rw [vecLaplacian_apply, scalarLaplacian_def]
        exact Finset.sum_congr rfl fun k _ ↦ by
          congr 1; exact funext fun w ↦ (rescaledScoreJacobian_apply pData t w i k).symm
      rw [ha_i, toEuclideanLin_apply_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [h]; ring
    have hT4 : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, q z * h i k z * h i j z * h j k z) =
        q z * Matrix.trace (H z * H z * H z) := by
      rw [trace_cube_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [h, H]; rw [rescaledScoreJacobian_symm pData ht z k i]; ring
    have hT3 : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          q z * h i k z * coordDeriv k (h i j) z * s z j) =
        (1 / 2 : ℝ) * (∑ j : Fin d, coordDeriv j (U j) z) -
          (1 / 2 : ℝ) * (scalarLaplacian q z * ‖H z‖ ^ 2) := by
      have hsumU : (∑ j : Fin d, coordDeriv j (U j) z) = scalarLaplacian q z * ‖H z‖ ^ 2 +
          2 * ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
            q z * s z j * h i k z * coordDeriv j (h i k) z := by
        simp_rw [hdU_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← scalarLaplacian_def]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hswap : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            q z * h i k z * coordDeriv k (h i j) z * s z j) =
          ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
            q z * s z j * h i k z * coordDeriv j (h i k) z := by
        rw [Finset.sum_comm]
        trans ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            q z * s z j * h i k z * coordDeriv j (h i k) z
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hcomm : coordDeriv k (h i j) z = coordDeriv j (h i k) z := by
            rw [show h i j = coordDeriv j (fun w ↦ s w i) from
                funext fun w ↦ rescaledScoreJacobian_apply pData t w i j,
              show h i k = coordDeriv k (fun w ↦ s w i) from
                funext fun w ↦ rescaledScoreJacobian_apply pData t w i k]
            exact coordDeriv_comm_of_contDiff (hs_sm i) k j z
          rw [hcomm]; ring
        · exact Finset.sum_comm
      rw [hsumU, hswap]; ring
    rw [hsumV, hT1, hT2, hT3, hT4]; ring
  have hsumV_zero : (∫ z, ∑ k : Fin d, coordDeriv k (V k) z) = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ hdV_int k]
    exact Finset.sum_eq_zero fun k _ ↦ integral_coordDeriv_eq_zero k (hV_d k) (hV_int k) (hdV_int k)
  have hsumU_zero : (∫ z, ∑ j : Fin d, coordDeriv j (U j) z) = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ hdU_int j]
    exact Finset.sum_eq_zero fun j _ ↦ integral_coordDeriv_eq_zero j (hU_d j) (hU_int j) (hdU_int j)
  have hsumV_int := integrable_finsetSum (Finset.univ : Finset (Fin d)) fun k _ ↦ hdV_int k
  have hsumU_int := integrable_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦ hdU_int j
  have to_vol : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable f (rescaledMarginal pData t) → Integrable (fun z ↦ q z * f z) volume := by
    intro f hf
    have hq_m : Measurable (fun z ↦ ENNReal.ofReal (q z)) :=
      ENNReal.measurable_ofReal.comp hq_sm.continuous.measurable
    rw [rescaledMarginal_eq_withDensity pData ht,
      integrable_withDensity_iff_integrable_smul₀' hq_m.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hf
    exact hf.congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul])
  have hb_vol := to_vol _ (integrable_rescaledScoreMaterialDeriv_terms pData ht).2.1
  have hab_vol := to_vol _ (integrable_rescaledScoreMaterialDeriv_terms pData ht).2.2.1
  have hT0_vol : Integrable (fun z ↦ (1 / 2 : ℝ) * (scalarLaplacian q z * ‖H z‖ ^ 2)) volume :=
    (integrable_scalarLaplacian_rescaledDensity_mul_jacobian_sq pData ht).const_mul _
  have htr_vol := to_vol _ (integrable_trace_rescaledScoreJacobian_cube pData ht)
  have h12 : Integrable (fun z ↦ q z * ‖b z‖ ^ 2 + q z * ⟪a z, b z⟫) volume := hb_vol.add hab_vol
  have h123 : Integrable (fun z ↦ q z * ‖b z‖ ^ 2 + q z * ⟪a z, b z⟫ -
      (1 / 2 : ℝ) * (scalarLaplacian q z * ‖H z‖ ^ 2)) volume := h12.sub hT0_vol
  have hLHS : (∫ z, (∑ k : Fin d, coordDeriv k (V k) z) -
      (1 / 2 : ℝ) * (∑ j : Fin d, coordDeriv j (U j) z)) = 0 := by
    rw [integral_sub hsumV_int (hsumU_int.const_mul _), integral_const_mul,
      hsumV_zero, hsumU_zero]; ring
  have hRHS : (∫ z, q z * ‖b z‖ ^ 2 + q z * ⟪a z, b z⟫ -
        (1 / 2 : ℝ) * (scalarLaplacian q z * ‖H z‖ ^ 2) + q z * Matrix.trace (H z * H z * H z)) =
      (∫ z, ‖b z‖ ^ 2 ∂rescaledMarginal pData t) + (∫ z, ⟪a z, b z⟫ ∂rescaledMarginal pData t) -
        (1 / 2 : ℝ) * (∫ z, scalarLaplacian q z * ‖H z‖ ^ 2) +
        (∫ z, Matrix.trace (H z * H z * H z) ∂rescaledMarginal pData t) := by
    rw [integral_add h123 htr_vol, integral_sub h12 hT0_vol, integral_add hb_vol hab_vol,
      integral_const_mul, ← integral_rescaledMarginal_eq pData ht (fun z ↦ ‖b z‖ ^ 2),
      ← integral_rescaledMarginal_eq pData ht (fun z ↦ ⟪a z, b z⟫),
      ← integral_rescaledMarginal_eq pData ht (fun z ↦ Matrix.trace (H z * H z * H z))]
  have heq : (∫ z, (∑ k : Fin d, coordDeriv k (V k) z) -
      (1 / 2 : ℝ) * (∑ j : Fin d, coordDeriv j (U j) z)) =
      ∫ z, q z * ‖b z‖ ^ 2 + q z * ⟪a z, b z⟫ -
        (1 / 2 : ℝ) * (scalarLaplacian q z * ‖H z‖ ^ 2) + q z * Matrix.trace (H z * H z * H z) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  dsimp only [a, b, H, q, s] at heq hRHS
  have hsum0 := (hLHS.symm.trans heq).trans hRHS
  linear_combination -hsum0

/-! ### Elementary Pointwise Trace Bound on `tr((∇ s_r)^3)` and Gaussian Moments -/

theorem trace_rescaledScoreJacobian_cube_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
        rescaledScoreJacobian pData t z) ≤
      ((∫ y, ‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 ∂posteriorMeasure pData t z) -
        (rescaledVariance t)⁻¹) * ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht z
  let v := rescaledVariance t
  have hv : 0 < v := rescaledVariance_pos ht
  let H := rescaledScoreJacobian pData t z
  have hH_symm : ∀ i j : Fin d, H i j = H j i := fun i j ↦ rescaledScoreJacobian_symm pData ht z i j
  let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ v⁻¹ • (y - z)
  let μ := posteriorMeasure pData t z
  let covM : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix (μ.map U)
  have hH_eq : H = covM - v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    rescaledScoreJacobian_eq_posterior_covMatrix_sub pData ht z
  have htr_split : Matrix.trace (H * H * H) = Matrix.trace (H * H * covM) - v⁻¹ * ‖H‖ ^ 2 := by
    have hmul : H * H * H = H * H * covM - v⁻¹ • (H * H) := by
      conv_lhs => arg 2; rw [hH_eq]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    have htr2 : Matrix.trace (H * H) = ‖H‖ ^ 2 := by
      rw [frob_norm_sq_eq_sum_sq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hH_symm j i, sq]
    rw [hmul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr2]
  have hU_memLp : ∀ k : Fin d, MemLp (fun y ↦ U y k) 2 μ := fun k ↦ by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun y ↦ U y k).aestronglyMeasurable).mpr ?_
    refine integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
      (C := v⁻¹ ^ 2) (N := 2) (sq_nonneg _) fun y ↦ ?_
    simp only [U, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_pow]
    have hk : |y k - z k| ≤ 1 + ‖y - z‖ := by
      have hpi := PiLp.norm_apply_le (y - z) k
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at hpi
      linarith
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le), mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hk 2) (sq_nonneg _)
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ ∫ y, U y k ∂μ)
  have hcov_map : ∀ i j : Fin d, covM i j = cov[fun y ↦ U y i, fun y ↦ U y j; μ] := fun i j ↦ by
    rw [show covM i j = cov[fun u : EuclideanSpace ℝ (Fin d) ↦ u i, fun u ↦ u j; μ.map U] from
        TauCeti.covMatrix_apply _ i j,
      ProbabilityTheory.covariance_map
        (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i).aestronglyMeasurable
        (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u j).aestronglyMeasurable
        (by fun_prop : Measurable U).aemeasurable]
    rfl
  have hcov_eq : ∀ i j : Fin d, covM i j = ∫ y, (U y i - m i) * (U y j - m j) ∂μ := fun i j ↦ by
    rw [hcov_map i j, ProbabilityTheory.covariance_eq_sub (hU_memLp i) (hU_memLp j)]
    have hXi : Integrable (fun y ↦ U y i) μ := (hU_memLp i).integrable one_le_two
    have hXj : Integrable (fun y ↦ U y j) μ := (hU_memLp j).integrable one_le_two
    have hXij : Integrable (fun y ↦ U y i * U y j) μ :=
      ((hU_memLp i).integrable_mul (hU_memLp j)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h12 : Integrable (fun y ↦ U y i * U y j - m i * U y j) μ := hXij.sub (hXj.const_mul _)
    have h123 : Integrable (fun y ↦ U y i * U y j - m i * U y j - m j * U y i) μ :=
      h12.sub (hXi.const_mul _)
    rw [show (fun y ↦ (U y i - m i) * (U y j - m j)) =
        fun y ↦ U y i * U y j - m i * U y j - m j * U y i + m i * m j from funext fun _ ↦ by ring,
      integral_add h123 (integrable_const _), integral_sub h12 (hXi.const_mul _),
      integral_sub hXij (hXj.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change (∫ y, U y i * U y j ∂μ) - m i * m j = _
    ring
  have hprod_int : ∀ i j : Fin d, Integrable (fun y ↦ (U y i - m i) * (U y j - m j)) μ :=
    fun i j ↦ ((hU_memLp i).sub (memLp_const (m i))).integrable_mul
      ((hU_memLp j).sub (memLp_const (m j)))
  have htr_eq_int : Matrix.trace (H * H * covM) = ∫ y, ‖H.toEuclideanLin (U y - m)‖ ^ 2 ∂μ := by
    have hmat : Matrix.trace (H * H * covM) =
        ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          (H k i * H k j) * ∫ y, (U y i - m i) * (U y j - m j) ∂μ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      trans ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, H k i * H k j * covM j i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hH_symm i k, hH_symm k j]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcov_eq j i]; congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hmat]
    have hpull : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          (H k i * H k j) * ∫ y, (U y i - m i) * (U y j - m j) ∂μ) =
        ∫ y, (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          (H k i * H k j) * ((U y i - m i) * (U y j - m j))) ∂μ := by
      simp_rw [← integral_const_mul]
      have hi1 : ∀ k i : Fin d,
          (∑ j : Fin d, ∫ y, (H k i * H k j) * ((U y i - m i) * (U y j - m j)) ∂μ) =
            ∫ y, (∑ j : Fin d, (H k i * H k j) * ((U y i - m i) * (U y j - m j))) ∂μ :=
        fun k i ↦ (integral_finsetSum _ fun j _ ↦ (hprod_int i j).const_mul _).symm
      have hi2 : ∀ k : Fin d,
          (∑ i : Fin d, ∫ y, ∑ j : Fin d, (H k i * H k j) * ((U y i - m i) * (U y j - m j)) ∂μ) =
            ∫ y, (∑ i : Fin d, ∑ j : Fin d,
              (H k i * H k j) * ((U y i - m i) * (U y j - m j))) ∂μ :=
        fun k ↦ (integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ (hprod_int i j).const_mul _).symm
      simp_rw [hi1, hi2]
      exact (integral_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hprod_int i j).const_mul _).symm
    rw [hpull]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toEuclideanLin_apply_eq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.sub_apply]; ring
  have hfn_sub : (fun y ↦ ‖U y - m‖ ^ 2) = fun y ↦ ∑ i : Fin d, (U y i - m i) * (U y i - m i) :=
    funext fun y ↦ by
      rw [norm_sq_eq_sum_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.sub_apply, sq]
  have hint_sub : Integrable (fun y ↦ ‖U y - m‖ ^ 2) μ := by
    rw [hfn_sub]; exact integrable_finsetSum _ fun i _ ↦ hprod_int i i
  have hint_lin : Integrable (fun y ↦ ‖H.toEuclideanLin (U y - m)‖ ^ 2) μ := by
    have hcont : Continuous (fun y ↦ ‖H.toEuclideanLin (U y - m)‖ ^ 2) :=
      ((H.toEuclideanLin.toContinuousLinearMap.continuous.comp
        ((by fun_prop : Continuous U).sub continuous_const)).norm.pow 2)
    refine (hint_sub.const_mul (‖H‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_toEuclideanLin_sq_le H (U y - m)
  have htr_le1 : Matrix.trace (H * H * covM) ≤ ‖H‖ ^ 2 * ∫ y, ‖U y - m‖ ^ 2 ∂μ := by
    rw [htr_eq_int, ← integral_const_mul]
    exact integral_mono hint_lin (hint_sub.const_mul _) fun y ↦ norm_toEuclideanLin_sq_le H (U y -
      m)
  have hU_sq_le : ∫ y, ‖U y - m‖ ^ 2 ∂μ ≤ ∫ y, ‖y - z‖ ^ 2 / v ^ 2 ∂μ := by
    have hU2_int : ∀ i : Fin d, Integrable (fun y ↦ (U y i) ^ 2) μ := fun i ↦
      ((hU_memLp i).integrable_mul (hU_memLp i)).congr
        (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
    have hfn2 : (fun y ↦ ‖y - z‖ ^ 2 / v ^ 2) = fun y ↦ ∑ i : Fin d, (U y i) ^ 2 :=
      funext fun y ↦ by
        rw [← norm_sq_eq_sum_sq (U y), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
          mul_pow, inv_pow, div_eq_inv_mul]
    rw [hfn_sub, hfn2, integral_finsetSum _ fun i _ ↦ hprod_int i i,
      integral_finsetSum _ fun i _ ↦ hU2_int i]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← hcov_eq i i, hcov_map i i, ProbabilityTheory.covariance_eq_sub (hU_memLp i) (hU_memLp i)]
    simp only [Pi.mul_apply, ← sq]
    nlinarith [sq_nonneg (∫ y, U y i ∂μ)]
  have htr_le2 := htr_le1.trans (mul_le_mul_of_nonneg_left hU_sq_le (sq_nonneg _))
  linarith

theorem integral_norm_pow_two_mul_stdGaussian_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * n) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∏ j ∈ Finset.range n, ((d : ℝ) + 2 * (j : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hgamma : ∫ η : EuclideanSpace ℝ (Fin d),
      ‖η‖ ^ (2 * n) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (2 : ℝ) ^ n * Real.Gamma ((d : ℝ) / 2 + (n : ℝ)) / Real.Gamma ((d : ℝ) / 2) := by
    have hmap := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d))
    rw [finrank_euclideanSpace_fin] at hmap
    have hchi := TauCeti.Probability.integral_rpow_chiSquaredMeasure (k := (d : ℝ)) (q := (n : ℝ))
      hd_pos (by linarith)
    have hchi_int : Integrable (fun x : ℝ ↦ x ^ (n : ℝ))
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos (n : ℝ)).mpr (by linarith)
    rw [← hmap] at hchi_int
    rw [← hmap, integral_map (by fun_prop) hchi_int.aestronglyMeasurable,
      Real.rpow_natCast] at hchi
    rw [← hchi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
      dsimp only; rw [Real.rpow_natCast, ← pow_mul])
  have hprod : (2 : ℝ) ^ n * Real.Gamma ((d : ℝ) / 2 + (n : ℝ)) / Real.Gamma ((d : ℝ) / 2) =
      ∏ j ∈ Finset.range n, ((d : ℝ) + 2 * (j : ℝ)) := by
    have hgam_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    clear hgamma
    induction n with
    | zero => simp [div_self hgam_ne]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, pow_succ, Nat.cast_succ,
        show (d : ℝ) / 2 + ((k : ℝ) + 1) = ((d : ℝ) / 2 + (k : ℝ)) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
      ring
  rw [hgamma, hprod]

theorem integral_norm_pow_two_mul_stdGaussian_le_pairing {d : ℕ} (hd : 1 ≤ d)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * n) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ((d : ℝ) + (n : ℝ) - 1) ^ n := by
  rw [integral_norm_pow_two_mul_stdGaussian_eq hd n]
  let P : ℝ := ∏ j ∈ Finset.range n, ((d : ℝ) + 2 * (j : ℝ))
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hR_nn : 0 ≤ (d : ℝ) + (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [show (0 : ℝ) ≤ d by positivity]
  have hsq : P ^ 2 ≤ (((d : ℝ) + (n : ℝ) - 1) ^ n) ^ 2 := by
    have hrefl : P = ∏ j ∈ Finset.range n, ((d : ℝ) + 2 * ((n - 1 - j : ℕ) : ℝ)) :=
      (Finset.prod_range_reflect (fun j ↦ (d : ℝ) + 2 * (j : ℝ)) n).symm
    calc P ^ 2 = P * P := sq P
      _ = (∏ j ∈ Finset.range n, ((d : ℝ) + 2 * (j : ℝ))) *
            (∏ j ∈ Finset.range n, ((d : ℝ) + 2 * ((n - 1 - j : ℕ) : ℝ))) := by
          conv_rhs => rhs; rw [← hrefl]
      _ = ∏ j ∈ Finset.range n,
            (((d : ℝ) + 2 * (j : ℝ)) * ((d : ℝ) + 2 * ((n - 1 - j : ℕ) : ℝ))) :=
          (Finset.prod_mul_distrib).symm
      _ ≤ ∏ _j ∈ Finset.range n, ((d : ℝ) + (n : ℝ) - 1) ^ 2 := by
          have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
              (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
            intro s f g hf hfg
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
                (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
                  (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
                (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
                ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
          refine hprod_mono _ _ _ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          have hj_lt : j < n := Finset.mem_range.mp hj
          have hcast : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
            have h1 : ((n - 1 - j : ℕ) : ℝ) + (j : ℝ) + 1 = (n : ℝ) := by
              exact_mod_cast (by omega : (n - 1 - j) + j + 1 = n)
            linarith
          rw [hcast]; nlinarith [sq_nonneg (2 * (j : ℝ) - ((n : ℝ) - 1))]
      _ = (((d : ℝ) + (n : ℝ) - 1) ^ n) ^ 2 := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm]
  nlinarith [pow_nonneg hR_nn n]

theorem integrable_posterior_standardized_sub_norm_pow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun z ↦
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ k ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) := by
  let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (q.1 - q.2)
  have hmap_ker : Measurable (fun z ↦
      (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) := by
    have hfn : (fun z ↦ (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) =
        fun z ↦ ((posteriorMeasure pData t z).map (fun y ↦ (y, z))).map ψ := by
      ext z s _; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hfn]
    exact (Measure.measurable_map ψ (by fun_prop)).comp (measurable_posteriorMeasure_pair pData ht)
  have hstd : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_norm_rpow_stdGaussian (d := d) (r := (k : ℝ)) (Nat.cast_nonneg k)).congr
      (Filter.Eventually.of_forall fun u ↦ Real.rpow_natCast ‖u‖ k)
  rw [← bind_posteriorMeasure_map_sub_eq_stdGaussian pData ht] at hstd
  have hbind := (Measure.integrable_bind_iff hmap_ker hstd.aestronglyMeasurable).mp hstd
  refine hbind.2.congr ?_
  filter_upwards [hbind.1] with z hz
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact integral_map (by fun_prop) hz.aestronglyMeasurable

end Papers.arxiv_2508_16306

end
