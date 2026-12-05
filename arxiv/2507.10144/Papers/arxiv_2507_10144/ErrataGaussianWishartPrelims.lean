module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.GaussianMatrixTails
public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Upper-Tail Counterexample and Inverse-Wishart Preliminaries for Section 3.1

This module establishes the disproof `erratum_upper_tail_log_div_two` of the printed `log (δ / 2)`
upper spectral tail formula on line 790 of `arXiv_new.tex`
(`arXiv:2507.10144v2`), together with the Chebyshev operator-norm lower bound
(`measureReal_l2OpNorm_lt_half_sqrt_le`) and the inverse-Wishart trace tail bound
(`nonsingularWishartMeasure_badB_le`) used by
`ErrataGaussianCounterexamples.erratum_cOmega_sq_missing_fourth_power`.

## Main declarations

- `erratum_upper_tail_log_div_two`: disproof at `b = 1, δ = 1 / 1000` of the printed `log (δ / 2)`
  upper-tail bound (`arXiv_new.tex:790`).
- `measureReal_l2OpNorm_lt_half_sqrt_le`: Chebyshev bound `ℙ(‖G‖ < √b / 2) ≤ 32 / (9 * b)`.
- `nonsingularWishartMeasure_badB_le`: exponential tail bound on `(B⁻¹).trace < m' / 400` under
  `nonsingularWishartMeasure`.

## Source correspondence

- `arXiv_new.tex`, Section 3.1 (`\label{thm:sb}`, line 790):
  `erratum_upper_tail_log_div_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_10144

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped RealInnerProductSpace
open TauCeti.Probability

/-! ### 1. Disproof of the `log (δ / 2)` upper spectral tail bound -/

section UpperTailErratum

private lemma l2OpNorm_finOne (G : Matrix (Fin 1) (Fin 1) ℝ) : ‖G‖ = |G 0 0| := by
  have hdiag : G = Matrix.diagonal (fun _ : Fin 1 ↦ G 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  conv_lhs => rw [hdiag, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

private lemma measurePreserving_entry00_stdGaussianMatrix :
    MeasurePreserving (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0)
      (stdGaussianMatrix 1 1) (gaussianReal 0 1) := by
  have h1 := measurePreserving_entry_stdGaussianMatrix 1 1
  have h2 := measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)
  exact h2.comp h1

private lemma gaussianPDFReal_zero_one_ge_of_abs_le_three {x : ℝ} (hx : |x| ≤ 3) :
    (1 / 729 : ℝ) < gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hpi_lt : 2 * Real.pi < 9 := by linarith [Real.pi_lt_four]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinv_gt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) hsqrt_pos]
    exact hsqrt_lt
  have hxsq : x ^ 2 ≤ 9 := by
    have h1 : x ^ 2 ≤ (3 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; exact hx)
    linarith
  have hexp_lt : Real.exp (9 / 2 : ℝ) < 243 := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp 5 < 3 ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
    have hle : Real.exp (9 / 2 : ℝ) ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
    linarith [hpow]
  have hexp_gt : (1 / 243 : ℝ) < Real.exp (-(x ^ 2) / 2) := by
    have h1 : Real.exp (-(9 / 2 : ℝ)) ≤ Real.exp (-(x ^ 2) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 243 : ℝ) < Real.exp (-(9 / 2 : ℝ)) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
      exact hexp_lt
    exact lt_of_lt_of_le h2 h1
  calc (1 / 729 : ℝ) = (1 / 3 : ℝ) * (1 / 243 : ℝ) := by norm_num
    _ < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
        exact mul_lt_mul' hinv_gt.le hexp_gt (by norm_num) (inv_pos.mpr hsqrt_pos)

private lemma gaussianReal_Icc_ge_729 {a b : ℝ} (ha : -3 ≤ a) (hb : b ≤ 3) :
    ENNReal.ofReal ((b - a) / 729) ≤ gaussianReal 0 1 (Set.Icc a b) := by
  rw [gaussianReal_apply 0 one_ne_zero (Set.Icc a b)]
  have hmono : ∫⁻ _x in Set.Icc a b, ENNReal.ofReal (1 / 729 : ℝ) ≤
      ∫⁻ x in Set.Icc a b, gaussianPDF 0 1 x := by
    refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
    have hax : |x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [gaussianPDF_def]
    exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_zero_one_ge_of_abs_le_three hax).le
  refine le_trans ?_ hmono
  rw [setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 729),
    show (b - a) / 729 = (1 / 729 : ℝ) * (b - a) by ring]

/-- At dimension `b = 1` and `δ = 1 / 1000`, `2 * log (δ / 2)` is strictly negative, and even
under totalized `Real.sqrt` the event `‖G‖ ≤ 2 * √1 + √(2 * log (δ / 2))` has probability
strictly less than `1 - δ`. -/
theorem erratum_upper_tail_log_div_two :
    let δ : ℝ := 1 / 1000
    0 < δ ∧ δ < 1 ∧
      2 * Real.log (δ / 2) < 0 ∧
      (stdGaussianMatrix 1 1).real
        {G : Matrix (Fin 1) (Fin 1) ℝ |
          ‖G‖ ≤ 2 * Real.sqrt 1 + Real.sqrt (2 * Real.log (δ / 2))} < 1 - δ := by
  intro δ
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hδ_lt : δ < 1 := by norm_num [δ]
  have hlog_neg : 2 * Real.log (δ / 2) < 0 := by
    have h1 : Real.log (δ / 2) < 0 := Real.log_neg (by norm_num [δ]) (by norm_num [δ])
    linarith
  refine ⟨hδ_pos, hδ_lt, hlog_neg, ?_⟩
  have hsqrt0 : Real.sqrt (2 * Real.log (δ / 2)) = 0 := Real.sqrt_eq_zero_of_nonpos hlog_neg.le
  have hset : {G : Matrix (Fin 1) (Fin 1) ℝ |
        ‖G‖ ≤ 2 * Real.sqrt 1 + Real.sqrt (2 * Real.log (δ / 2))} =
      (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) ⁻¹' {x : ℝ | |x| ≤ 2} := by
    ext G
    simp only [mem_ofPred_eq, mem_preimage, hsqrt0, Real.sqrt_one, mul_one, add_zero,
      l2OpNorm_finOne]
  rw [hset]
  have hmp := measurePreserving_entry00_stdGaussianMatrix
  have hmeas_le : (stdGaussianMatrix 1 1).real
      ((fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) ⁻¹' {x : ℝ | |x| ≤ 2}) =
      (gaussianReal 0 1).real {x : ℝ | |x| ≤ 2} := by
    rw [Measure.real, Measure.real,
      hmp.measure_preimage
        (measurableSet_le continuous_abs.measurable measurable_const).nullMeasurableSet]
  rw [hmeas_le]
  let S : Set ℝ := {x : ℝ | |x| ≤ 2}
  let I : Set ℝ := Set.Icc (9 / 4 : ℝ) 3
  have hdisj : Disjoint S I := by
    rw [Set.disjoint_iff]
    intro x ⟨hxS, hxI⟩
    have hx2 : x ≤ 2 := (abs_le.mp hxS).2
    linarith [hxI.1]
  have hS_meas : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_ge : (1 / 972 : ℝ) ≤ (gaussianReal 0 1).real I := by
    have hge := gaussianReal_Icc_ge_729 (a := 9 / 4) (b := 3) (by norm_num) (by norm_num)
    rw [show (3 - (9 / 4 : ℝ)) / 729 = 1 / 972 by norm_num] at hge
    rw [Measure.real]
    exact (ENNReal.toReal_ofReal (by norm_num)).symm.trans_le
      ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hge)
  have hsum : (gaussianReal 0 1).real S + (gaussianReal 0 1).real I =
      (gaussianReal 0 1).real (S ∪ I) :=
    (measureReal_union hdisj hI_meas).symm
  have hle_one : (gaussianReal 0 1).real (S ∪ I) ≤ 1 := measureReal_le_one
  have hS_le : (gaussianReal 0 1).real S ≤ 1 - 1 / 972 := by linarith
  exact hS_le.trans_lt (by norm_num [δ])

end UpperTailErratum

/-! ### 2. Chebyshev norm lower bound for standard Gaussian matrices -/

section ChebyshevLowerBound

private lemma memLp_sq_entry_stdGaussianMatrix (b : ℕ) (r c : Fin b) :
    MemLp (fun G : Matrix (Fin b) (Fin b) ℝ ↦ (G r c) ^ 2) 2 (stdGaussianMatrix b b) := by
  have h4 : MemLp (fun G : Matrix (Fin b) (Fin b) ℝ ↦ G r c) 4 (stdGaussianMatrix b b) := by
    simpa [stdGaussianMatrix_def] using memLp_apply_matrixNormalMeasure 0 1 1 r c 4
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa [sq] using h4.fun_mul h4

/-- Chebyshev lower-tail bound on the spectral norm of a `b × b` standard Gaussian matrix:
`ℙ(‖G‖ < √b / 2) ≤ 32 / (9 * b)`. -/
theorem measureReal_l2OpNorm_lt_half_sqrt_le {b : ℕ} (hb : 1 ≤ b) :
    (stdGaussianMatrix b b).real {G : Matrix (Fin b) (Fin b) ℝ | ‖G‖ < Real.sqrt b / 2} ≤
      32 / (9 * (b : ℝ)) := by
  let z0 : Fin b := ⟨0, hb⟩
  let e0 : Fin b → ℝ := Pi.single z0 1
  have he0_dot : e0 ⬝ᵥ e0 = 1 := by
    simp only [e0, dotProduct]
    rw [Finset.sum_eq_single z0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  let X : Matrix (Fin b) (Fin b) ℝ → ℝ := fun H ↦ e0 ⬝ᵥ ((H * Hᵀ) *ᵥ e0)
  have hX_eq (H : Matrix (Fin b) (Fin b) ℝ) : X H = ∑ c : Fin b, (H z0 c) ^ 2 := by
    simp only [X, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e0]
    rw [Finset.sum_eq_single z0]
    · simp only [Pi.single_eq_same, one_mul]
      rw [Finset.sum_eq_single z0]
      · simp [sq]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; simp [Pi.single_apply, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX_memLp : MemLp X 2 (stdGaussianMatrix b b) := by
    have hsum : ∀ s : Finset (Fin b),
        MemLp (fun H : Matrix (Fin b) (Fin b) ℝ ↦ ∑ c ∈ s, (H z0 c) ^ 2) 2
          (stdGaussianMatrix b b) := by
      intro s
      induction s using Finset.induction with
      | empty => exact MemLp.zero
      | @insert c s hc ih =>
        have hstep : (fun H : Matrix (Fin b) (Fin b) ℝ ↦ ∑ k ∈ insert c s, (H z0 k) ^ 2) =
            (fun H ↦ (H z0 c) ^ 2) + fun H ↦ ∑ k ∈ s, (H z0 k) ^ 2 := by
          funext H; simp [Finset.sum_insert hc]
        rw [hstep]
        exact (memLp_sq_entry_stdGaussianMatrix b z0 c).add ih
    exact (hsum Finset.univ).ae_eq (ae_of_all _ fun H ↦ (hX_eq H).symm)
  have hmean : (stdGaussianMatrix b b)[X] = (b : ℝ) := by
    simpa [X, he0_dot] using integral_dotProduct_mul_transpose_mulVec_stdGaussianMatrix b b e0
  have hvar : variance X (stdGaussianMatrix b b) = 2 * (b : ℝ) := by
    simpa [X, he0_dot] using variance_dotProduct_mul_transpose_mulVec_stdGaussianMatrix b b e0
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hc_pos : (0 : ℝ) < 3 / 4 * (b : ℝ) := by positivity
  have hcheb := meas_ge_le_variance_div_sq hX_memLp hc_pos
  rw [hmean, hvar] at hcheb
  have hnorm_sq_ge (G : Matrix (Fin b) (Fin b) ℝ) : X Gᵀ ≤ ‖G‖ ^ 2 := by
    let v : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 e0
    have hv : ‖v‖ = 1 := by
      have hv2 : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [dotProduct, sq, v] using he0_dot
      nlinarith [norm_nonneg v]
    have hle : ‖G.toEuclideanLin.toContinuousLinearMap v‖ ≤ ‖G‖ := by
      simpa [Matrix.l2_opNorm_def, hv] using
        ContinuousLinearMap.le_opNorm G.toEuclideanLin.toContinuousLinearMap v
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    have hcol : ∑ r : Fin b, (G.toEuclideanLin.toContinuousLinearMap v r) ^ 2 = X Gᵀ := by
      rw [hX_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, e0, v]
      rw [Finset.sum_eq_single z0]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hcol] at hsq
  have hsub : {G : Matrix (Fin b) (Fin b) ℝ | ‖G‖ < Real.sqrt b / 2} ⊆
      Matrix.transpose ⁻¹' {H : Matrix (Fin b) (Fin b) ℝ | 3 / 4 * (b : ℝ) ≤ |X H - (b : ℝ)|} := by
    intro G hG
    simp only [mem_ofPred_eq, mem_preimage]
    have hsq1 : ‖G‖ ^ 2 < (Real.sqrt b / 2) ^ 2 :=
      pow_lt_pow_left₀ hG (norm_nonneg G) two_ne_zero
    have hsq2 : (Real.sqrt b / 2) ^ 2 = (b : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt hb_pos.le]
      norm_num
    have hX_lt : X Gᵀ < (b : ℝ) / 4 := (hnorm_sq_ge G).trans_lt (hsq1.trans_eq hsq2)
    have hdiff : 3 / 4 * (b : ℝ) ≤ (b : ℝ) - X Gᵀ := by linarith
    exact hdiff.trans ((le_abs_self ((b : ℝ) - X Gᵀ)).trans_eq (abs_sub_comm _ _))
  have htr_meas : Measurable (Matrix.transpose :
      Matrix (Fin b) (Fin b) ℝ → Matrix (Fin b) (Fin b) ℝ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Matrix.measurable_apply (i := j) (j := i)
  have hmp_tr : MeasurePreserving Matrix.transpose (stdGaussianMatrix b b)
      (stdGaussianMatrix b b) := ⟨htr_meas, map_transpose_stdGaussianMatrix b b⟩
  have hset_meas : MeasurableSet
      {H : Matrix (Fin b) (Fin b) ℝ | 3 / 4 * (b : ℝ) ≤ |X H - (b : ℝ)|} := by
    have hX_meas : Measurable X := by
      simp only [X, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hX_meas.sub measurable_const))
  have hcalc : (stdGaussianMatrix b b) {G | ‖G‖ < Real.sqrt b / 2} ≤
      ENNReal.ofReal (32 / (9 * (b : ℝ))) := by
    calc (stdGaussianMatrix b b) {G | ‖G‖ < Real.sqrt b / 2}
        ≤ (stdGaussianMatrix b b) (Matrix.transpose ⁻¹'
            {H | 3 / 4 * (b : ℝ) ≤ |X H - (b : ℝ)|}) := measure_mono hsub
      _ = (stdGaussianMatrix b b) {H | 3 / 4 * (b : ℝ) ≤ |X H - (b : ℝ)|} :=
          hmp_tr.measure_preimage hset_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal (2 * (b : ℝ) / (3 / 4 * (b : ℝ)) ^ 2) := hcheb
      _ = ENNReal.ofReal (32 / (9 * (b : ℝ))) := by
          congr 1
          field_simp [hb_pos.ne']
          norm_num
  rw [Measure.real]
  exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hcalc).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end ChebyshevLowerBound

/-! ### 3. Inverse-Wishart trace and inverse spectral norm lower bound -/

section InverseNormLowerBound

private def invDiagRecip {m' : ℕ} (i : Fin m') (H : Matrix (Fin m') (Fin (m' + 2)) ℝ) : ℝ :=
  Set.indicator {H : Matrix (Fin m') (Fin (m' + 2)) ℝ | (H * Hᵀ).PosDef}
    (fun H ↦ (((H * Hᵀ)⁻¹) i i)⁻¹) H

private lemma measurableSet_posDef_mul_transpose (m' n : ℕ) :
    MeasurableSet {H : Matrix (Fin m') (Fin n) ℝ | (H * Hᵀ).PosDef} := by
  have heq : {H : Matrix (Fin m') (Fin n) ℝ | (H * Hᵀ).PosDef} =
      gramSym ⁻¹' {A | (A : Matrix (Fin m') (Fin m') ℝ).PosDef} := by
    ext H
    simp [coe_gramSym]
  rw [heq]
  exact ((TauCeti.isOpen_posDefMatrix m').preimage (continuous_gramSym m' n)).measurableSet

private lemma measurable_invDiagRecip {m' : ℕ} (i : Fin m') :
    Measurable (invDiagRecip i) := by
  have hgram : Measurable (fun H : Matrix (Fin m') (Fin (m' + 2)) ℝ ↦ H * Hᵀ) := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hval : Measurable (fun H : Matrix (Fin m') (Fin (m' + 2)) ℝ ↦ (((H * Hᵀ)⁻¹) i i)⁻¹) :=
    ((Matrix.measurable_apply (i := i) (j := i)).comp
      (TauCeti.measurable_matrix_inv.comp hgram)).inv
  exact hval.indicator (measurableSet_posDef_mul_transpose m' (m' + 2))

private def rowSubmodule {m' : ℕ} (i : Fin m') (H : Matrix (Fin m') (Fin (m' + 2)) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (m' + 2))) :=
  Submodule.span ℝ (Set.range fun j : {j : Fin m' // j ≠ i} ↦ WithLp.toLp 2 (H j.1))

private lemma invDiagRecip_pos_and_eq_norm_sq_starProjection {m' : ℕ} (i : Fin m')
    {H : Matrix (Fin m') (Fin (m' + 2)) ℝ} (hH : (H * Hᵀ).PosDef) :
    0 < invDiagRecip i H ∧
      invDiagRecip i H =
        ‖(rowSubmodule i H)ᗮ.starProjection (WithLp.toLp 2 (H i))‖ ^ 2 := by
  have hinv_pd : (H * Hᵀ)⁻¹.PosDef := hH.inv
  have hd_pos : 0 < (H * Hᵀ)⁻¹ i i := hinv_pd.diag_pos
  have hval : invDiagRecip i H = ((H * Hᵀ)⁻¹ i i)⁻¹ :=
    Set.indicator_of_mem hH _
  refine ⟨by rw [hval]; positivity, ?_⟩
  let e_i : Fin m' → ℝ := Pi.single i 1
  let w : Fin m' → ℝ := (H * Hᵀ)⁻¹ *ᵥ e_i
  let u : EuclideanSpace ℝ (Fin (m' + 2)) := WithLp.toLp 2 (Hᵀ *ᵥ w)
  let h : Fin m' → EuclideanSpace ℝ (Fin (m' + 2)) := fun k ↦ WithLp.toLp 2 (H k)
  have hw_i : w i = (H * Hᵀ)⁻¹ i i := by
    simp [w, e_i]
  have hHH_unit : IsUnit (H * Hᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hHH_w : (H * Hᵀ) *ᵥ w = e_i := by
    simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHH_unit]
  have hinner_h_u (k : Fin m') : ⟪h k, u⟫ = e_i k := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    have hk : (H *ᵥ (Hᵀ *ᵥ w)) k = e_i k := by
      rw [Matrix.mulVec_mulVec]
      exact congrFun hHH_w k
    simpa [Matrix.mulVec] using hk
  have hu_orth : u ∈ (rowSubmodule i H)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      rw [hinner_h_u j]
      simp [e_i, hj]
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [real_inner_smul_left, hx, mul_zero]
  have hu_sum : u = ∑ k : Fin m', w k • h k := by
    ext c
    simp [u, h, Matrix.mulVec, dotProduct, mul_comm]
  have hrem_mem : h i - (w i)⁻¹ • u ∈ rowSubmodule i H := by
    have hsplit : u = w i • h i + ∑ k ∈ Finset.univ.erase i, w k • h k := by
      rw [hu_sum, ← Finset.add_sum_erase Finset.univ (fun k ↦ w k • h k) (Finset.mem_univ i)]
    have hdiff : h i - (w i)⁻¹ • u =
        (-(w i)⁻¹) • ∑ k ∈ Finset.univ.erase i, w k • h k := by
      rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ (by rw [hw_i]; exact hd_pos.ne'),
        one_smul, neg_smul]
      abel
    rw [hdiff]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_)
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, rfl⟩
  have hproj_rem : (rowSubmodule i H)ᗮ.starProjection (h i - (w i)⁻¹ • u) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hrem_mem
  have hproj_u : (rowSubmodule i H)ᗮ.starProjection ((w i)⁻¹ • u) = (w i)⁻¹ • u :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hu_orth)
  have hproj : (rowSubmodule i H)ᗮ.starProjection (h i) = (w i)⁻¹ • u := by
    have heq : h i = (w i)⁻¹ • u + (h i - (w i)⁻¹ • u) := by abel
    rw [heq, map_add, hproj_u, hproj_rem, add_zero]
  have hu_norm_sq : ‖u‖ ^ 2 = w i := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hu_sum]
    rw [sum_inner]
    simp_rw [real_inner_smul_left, hinner_h_u]
    rw [Finset.sum_eq_single i]
    · simp [e_i]
    · intro x _ hx
      simp [e_i, hx]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  rw [hval, ← hw_i, show WithLp.toLp 2 (H i) = h i from rfl, hproj, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hu_norm_sq]
  have hwi_pos : 0 < w i := by rw [hw_i]; exact hd_pos
  field_simp [hwi_pos.ne']

private lemma sq_le_sum_invDiagRecip_mul_trace_inv {m' : ℕ}
    {H : Matrix (Fin m') (Fin (m' + 2)) ℝ} (hH : (H * Hᵀ).PosDef) :
    (m' : ℝ) ^ 2 ≤ (∑ i : Fin m', invDiagRecip i H) * ((H * Hᵀ)⁻¹).trace := by
  have hpos : ∀ i : Fin m', 0 < invDiagRecip i H :=
    fun i ↦ (invDiagRecip_pos_and_eq_norm_sq_starProjection i hH).1
  have hrecip : ∀ i : Fin m', (invDiagRecip i H)⁻¹ = (H * Hᵀ)⁻¹ i i := fun i ↦ by
    rw [invDiagRecip, Set.indicator_of_mem hH, inv_inv]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m'))
    (fun i ↦ Real.sqrt (invDiagRecip i H))
    (fun i ↦ Real.sqrt ((H * Hᵀ)⁻¹ i i))
  have h1 : (∑ i : Fin m', Real.sqrt (invDiagRecip i H) * Real.sqrt ((H * Hᵀ)⁻¹ i i)) = m' := by
    have hterm (i : Fin m') :
        Real.sqrt (invDiagRecip i H) * Real.sqrt ((H * Hᵀ)⁻¹ i i) = 1 := by
      rw [← hrecip i, ← Real.sqrt_mul (hpos i).le, mul_inv_cancel₀ (hpos i).ne', Real.sqrt_one]
    simp [hterm]
  have h2 : ∑ i : Fin m', Real.sqrt (invDiagRecip i H) ^ 2 = ∑ i : Fin m', invDiagRecip i H :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hpos i).le
  have h3 : ∑ i : Fin m', Real.sqrt ((H * Hᵀ)⁻¹ i i) ^ 2 = ((H * Hᵀ)⁻¹).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt hH.inv.diag_pos.le
  rwa [h1, h2, h3] at hcs

private lemma lintegral_exp_sum_sq_fin3 :
    ∫⁻ z : Fin 3 → ℝ, ENNReal.ofReal (Real.exp ((∑ a : Fin 3, z a ^ 2) / 4))
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) =
      ENNReal.ofReal (2 * Real.sqrt 2) := by
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
  have hint : Integrable (fun z : Fin 3 → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ a : Fin 3, 1 * z a ^ 2))
      μ := by
    have hmem : (1 / 4 : ℝ) ∈ integrableExpSet
        (fun z : Fin 3 → ℝ ↦ ∑ a : Fin 3, (1 : ℝ) * z a ^ 2) μ := by
      rw [mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff]
      intro a
      norm_num
    simpa [integrableExpSet] using hmem
  have hmgf := mgf_sum_mul_sq_pi_gaussianReal (ι := Fin 3) (w := fun _ ↦ (1 : ℝ)) (t := 1 / 4)
    (fun _ ↦ by norm_num)
  have heval : ∫ z : Fin 3 → ℝ, Real.exp ((∑ a : Fin 3, z a ^ 2) / 4) ∂μ = 2 * Real.sqrt 2 := by
    have heq : (fun z : Fin 3 → ℝ ↦ Real.exp ((∑ a : Fin 3, z a ^ 2) / 4)) =
        fun z : Fin 3 → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ a : Fin 3, 1 * z a ^ 2) := by
      funext z
      simp only [one_mul]
      ring_nf
    rw [heq]
    have hmgf' : ∫ z : Fin 3 → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ a : Fin 3, 1 * z a ^ 2) ∂μ =
        ∏ _a : Fin 3, (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) := hmgf
    rw [hmgf', Finset.prod_const, Finset.card_fin]
    have hbase : (1 - 2 * (1 / 4 : ℝ) * 1 : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [show (1 - 2 * (1 / 4 : ℝ) * 1 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.inv_rpow two_pos.le,
        Real.rpow_neg (by positivity), inv_inv, Real.sqrt_eq_rpow]
    rw [hbase, show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring,
      Real.sq_sqrt two_pos.le]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hint.congr (ae_of_all _ fun z ↦ by simp only [one_mul]; ring_nf))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _), heval]

private lemma invDiagRecip_swap_zero {m' : ℕ} (i : Fin m')
    (H : Matrix (Fin m') (Fin (m' + 2)) ℝ) :
    let z0 : Fin m' := ⟨0, i.pos⟩
    let P : Matrix (Fin m') (Fin m') ℝ :=
      Matrix.of fun r c ↦ if Equiv.swap z0 i r = c then 1 else 0
    Pᵀ * P = 1 ∧ invDiagRecip z0 (P * H) = invDiagRecip i H := by
  classical
  intro z0 P
  let σ : Equiv.Perm (Fin m') := Equiv.swap z0 i
  have hPT : Pᵀ * P = 1 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ r)]
    · by_cases hrc : r = c
      · subst hrc; simp [σ]
      · split_ifs with h1 h2
        · exfalso; exact hrc (by rw [← h1, ← h2])
        · ring
        · ring
        · exfalso; exact h1 (Equiv.apply_symm_apply σ r)
    · intro a _ ha
      have hne : σ a ≠ r := fun h ↦ ha (by rw [← h]; exact (Equiv.symm_apply_apply σ a).symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hPT' : P * Pᵀ = 1 := mul_eq_one_comm.mp hPT
  have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
    (IsUnit.of_mul_eq_one Pᵀ.det (by rw [← Matrix.det_mul, hPT', Matrix.det_one]))
  have hG_eq : (P * H) * (P * H)ᵀ = P * (H * Hᵀ) * Pᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hpd_iff : ((P * H) * (P * H)ᵀ).PosDef ↔ (H * Hᵀ).PosDef := by
    rw [hG_eq]
    have hconj := Matrix.IsUnit.posDef_star_right_conjugate_iff (x := H * Hᵀ) hPu
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using hconj
  refine ⟨hPT, ?_⟩
  by_cases hpd : (H * Hᵀ).PosDef
  · have hpd' : ((P * H) * (P * H)ᵀ).PosDef := hpd_iff.mpr hpd
    have hinv_eq : ((P * H) * (P * H)ᵀ)⁻¹ = P * (H * Hᵀ)⁻¹ * Pᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      have hG_unit : IsUnit (H * Hᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
      calc ((P * H) * (P * H)ᵀ) * (P * (H * Hᵀ)⁻¹ * Pᵀ)
          = P * (H * Hᵀ) * (Pᵀ * P) * (H * Hᵀ)⁻¹ * Pᵀ := by
              rw [hG_eq]; simp only [Matrix.mul_assoc]
        _ = P * ((H * Hᵀ) * (H * Hᵀ)⁻¹) * Pᵀ := by
              rw [hPT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * Pᵀ := by rw [Matrix.mul_nonsing_inv _ hG_unit, Matrix.mul_one]
        _ = 1 := hPT'
    rw [invDiagRecip, Set.indicator_of_mem hpd', invDiagRecip, Set.indicator_of_mem hpd, hinv_eq]
    congr 1
    have hσz0 : Equiv.swap z0 i z0 = i := Equiv.swap_apply_left z0 i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hσz0)), mul_one, Finset.sum_eq_single i]
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hσz0)), one_mul]
      · intro a _ ha
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha (hσz0.symm.trans h).symm)), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha (hσz0.symm.trans h).symm)), mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · have hpd' : ¬ ((P * H) * (P * H)ᵀ).PosDef := fun h ↦ hpd (hpd_iff.mp h)
    rw [invDiagRecip, Set.indicator_of_notMem hpd', invDiagRecip, Set.indicator_of_notMem hpd]

private def splitMat (r : ℕ) (H : Matrix (Fin (1 + r)) (Fin (1 + r + 2)) ℝ) :
    Matrix (Fin 1) (Fin (1 + r + 2)) ℝ × Matrix (Fin r) (Fin (1 + r + 2)) ℝ :=
  (H.submatrix (Fin.castAdd r) id, H.submatrix (Fin.natAdd 1) id)

private def assembleMat (r : ℕ)
    (p : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ × Matrix (Fin r) (Fin (1 + r + 2)) ℝ) :
    Matrix (Fin (1 + r)) (Fin (1 + r + 2)) ℝ :=
  Matrix.of fun k c ↦ if hk : k.1 = 0 then p.1 0 c else p.2 ⟨k.1 - 1, by omega⟩ c

private lemma assembleMat_splitMat (r : ℕ)
    (H : Matrix (Fin (1 + r)) (Fin (1 + r + 2)) ℝ) :
    assembleMat r (splitMat r H) = H := by
  ext k c
  dsimp only [assembleMat, splitMat, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  split_ifs with hk
  · congr 1; exact Fin.ext (by simp [hk])
  · congr 1; exact Fin.ext (by simp; omega)

private lemma measurable_assembleMat (r : ℕ) : Measurable (assembleMat r) := by
  refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun c ↦ ?_
  by_cases hk : k.1 = 0
  · simp only [assembleMat, Matrix.of_apply, hk, ↓reduceDIte]
    exact (Matrix.measurable_apply (i := (0 : Fin 1)) (j := c)).comp measurable_fst
  · simp only [assembleMat, Matrix.of_apply, hk, ↓reduceDIte]
    exact (Matrix.measurable_apply (i := (⟨k.1 - 1, by omega⟩ : Fin r)) (j := c)).comp
      measurable_snd

private lemma measurePreserving_row0_stdGaussianMatrix :
    MeasurePreserving (fun G : Matrix (Fin 1) (Fin 3) ℝ ↦ fun a : Fin 3 ↦ G 0 a)
      (stdGaussianMatrix 1 3) (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
  have h1 := measurePreserving_entry_stdGaussianMatrix 1 3
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ gaussianReal 0 1)
    (Equiv.uniqueProd (Fin 3) (Fin 1))
  have hmeas : Measurable (fun G : Matrix (Fin 1) (Fin 3) ℝ ↦ fun a : Fin 3 ↦ G 0 a) :=
    measurable_pi_iff.mpr fun a ↦ Matrix.measurable_apply (i := (0 : Fin 1)) (j := a)
  refine (h2.comp h1).congr hmeas (ae_of_all _ fun G ↦ ?_)
  funext a
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rfl

private lemma lintegral_exp_invDiagRecip_assemble_le {r : ℕ}
    {H₂ : Matrix (Fin r) (Fin (1 + r + 2)) ℝ} (hH₂ : (H₂ * H₂ᵀ).PosDef) :
    ∫⁻ H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ,
        ENNReal.ofReal
          (Real.exp (invDiagRecip (⟨0, by omega⟩ : Fin (1 + r)) (assembleMat r (H₁, H₂)) / 4))
        ∂(stdGaussianMatrix 1 (1 + r + 2)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) := by
  let E := EuclideanSpace ℝ (Fin (1 + r + 2))
  let rows : Fin r → E := fun j ↦ WithLp.toLp 2 (H₂ j)
  let V₂ : Submodule ℝ E := Submodule.span ℝ (Set.range rows)
  have hli : LinearIndependent ℝ rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hHTc : H₂ᵀ *ᵥ c = 0 := by
      ext col
      have hcol := congrArg (fun v : E ↦ v.ofLp col) hc
      rw [WithLp.ofLp_sum, WithLp.ofLp_zero, Finset.sum_apply, Pi.zero_apply] at hcol
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      rw [← hcol]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [congrFun (WithLp.ofLp_smul (p := 2) (c j) (rows j)) col]
        exact mul_comm (H₂ j col) (c j)
    have hc0 : c = 0 := by
      by_contra hne
      have hpos := hH₂.dotProduct_mulVec_pos hne
      rw [← Matrix.mulVec_mulVec, hHTc, Matrix.mulVec_zero, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    intro j
    exact congrFun hc0 j
  have hfinV : Module.finrank ℝ V₂ = r := by simpa using finrank_span_eq_card hli
  have hfinVo : Module.finrank ℝ V₂ᗮ = 3 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V₂
    rw [hfinV, finrank_euclideanSpace_fin] at hsum
    omega
  let b : OrthonormalBasis (Fin 3) ℝ V₂ᗮ :=
    (stdOrthonormalBasis ℝ V₂ᗮ).reindex (finCongr hfinVo)
  let R : Matrix (Fin (1 + r + 2)) (Fin 3) ℝ :=
    Matrix.of fun col a ↦ (b a : E).ofLp col
  have hRT : Rᵀ * R = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪(b a₁ : E), (b a₂ : E)⟫_ℝ = ∑ col : Fin (1 + r + 2), Rᵀ a₁ col * R col a₂ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun col _ ↦ by simp [R, Matrix.transpose_apply, mul_comm]
    have hb_eq : ⟪(b a₁ : E), (b a₂ : E)⟫_ℝ = ⟪b a₁, b a₂⟫_ℝ := rfl
    rw [← hinner, hb_eq, (orthonormal_iff_ite.mp b.orthonormal) a₁ a₂]
  have hrow_eq (H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ) :
      rowSubmodule (⟨0, by omega⟩ : Fin (1 + r)) (assembleMat r (H₁, H₂)) = V₂ := by
    dsimp only [rowSubmodule, V₂]
    congr 1
    ext v
    simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
      have hj0 : j ≠ 0 := fun h0 ↦ hj (Fin.ext (by simp [h0]))
      ext col
      change H₂ ⟨j.1 - 1, by omega⟩ col = assembleMat r (H₁, H₂) j col
      simp [assembleMat, hj0]
    · rintro ⟨k, rfl⟩
      refine ⟨⟨1 + k.1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
      ext col
      change assembleMat r (H₁, H₂) ⟨1 + k.1, by omega⟩ col = H₂ k col
      simp [assembleMat]
  have hbound (H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ) :
      invDiagRecip (⟨0, by omega⟩ : Fin (1 + r)) (assembleMat r (H₁, H₂)) ≤
        ∑ a : Fin 3, ((H₁ * R) 0 a) ^ 2 := by
    let H := assembleMat r (H₁, H₂)
    by_cases hpd : (H * Hᵀ).PosDef
    · have heq := (invDiagRecip_pos_and_eq_norm_sq_starProjection
        (⟨0, by omega⟩ : Fin (1 + r)) hpd).2
      have hrow0 : H ⟨0, by omega⟩ = H₁ 0 := by
        ext col
        simp [H, assembleMat]
      rw [heq, hrow_eq H₁, hrow0]
      let v : E := WithLp.toLp 2 (H₁ 0)
      let p : V₂ᗮ := V₂ᗮ.orthogonalProjectionOnto v
      have hp_coe : (p : E) = V₂ᗮ.starProjection v :=
        (Submodule.starProjection_apply V₂ᗮ v).symm
      have hnorm_sq : ‖V₂ᗮ.starProjection v‖ ^ 2 = ⟪p, p⟫_ℝ := by
        rw [← hp_coe, Submodule.norm_coe, real_inner_self_eq_norm_sq]
      rw [hnorm_sq, ← b.sum_inner_mul_inner p p]
      refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
      have horth : ⟪(b a : E), v - V₂ᗮ.starProjection v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal (V₂ᗮ) _).mp
          (Submodule.sub_starProjection_mem_orthogonal v) (b a : E) (b a).2
      have hinner_a : ⟪b a, p⟫_ℝ = (H₁ * R) 0 a := by
        change ⟪(b a : E), (p : E)⟫_ℝ = (H₁ * R) 0 a
        rw [hp_coe]
        have hsub : ⟪(b a : E), V₂ᗮ.starProjection v⟫_ℝ = ⟪(b a : E), v⟫_ℝ := by
          rw [inner_sub_right] at horth
          linarith
        rw [hsub, PiLp.inner_apply]
        simp [v, R, Matrix.mul_apply]
      rw [real_inner_comm (b a) p, hinner_a, ← sq]
    · rw [invDiagRecip, Set.indicator_of_notMem hpd]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmono :
      ∫⁻ H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ,
          ENNReal.ofReal
            (Real.exp (invDiagRecip (⟨0, by omega⟩ : Fin (1 + r))
              (assembleMat r (H₁, H₂)) / 4))
          ∂(stdGaussianMatrix 1 (1 + r + 2)) ≤
        ∫⁻ H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ,
          ENNReal.ofReal (Real.exp ((∑ a : Fin 3, ((H₁ * R) 0 a) ^ 2) / 4))
          ∂(stdGaussianMatrix 1 (1 + r + 2)) := by
    refine lintegral_mono fun H₁ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right (hbound H₁) (by norm_num)
  have hf3_meas : Measurable
      (fun G : Matrix (Fin 1) (Fin 3) ℝ ↦
        ENNReal.ofReal (Real.exp ((∑ a : Fin 3, (G 0 a) ^ 2) / 4))) := by
    refine ((((Finset.measurable_sum Finset.univ fun a _ ↦
      ((Matrix.measurable_apply (i := (0 : Fin 1)) (j := a)).pow_const 2)).div_const
      4).exp).ennreal_ofReal)
  have hf_vec_meas : Measurable
      (fun z : Fin 3 → ℝ ↦ ENNReal.ofReal (Real.exp ((∑ a : Fin 3, z a ^ 2) / 4))) :=
    ((((Finset.measurable_sum Finset.univ fun a _ ↦
      ((measurable_pi_apply a).pow_const 2)).div_const 4).exp).ennreal_ofReal)
  have hmpR := measurePreserving_mul_right_stdGaussianMatrix (m := 1) (n := 1 + r + 2) (k := 3) hRT
  refine hmono.trans_eq ?_
  rw [hmpR.lintegral_comp hf3_meas,
    measurePreserving_row0_stdGaussianMatrix.lintegral_comp hf_vec_meas,
    lintegral_exp_sum_sq_fin3]

private lemma lintegral_exp_invDiagRecip_le {m' : ℕ} (hm' : 1 ≤ m') (i : Fin m') :
    ∫⁻ H : Matrix (Fin m') (Fin (m' + 2)) ℝ,
        ENNReal.ofReal (Real.exp (invDiagRecip i H / 4))
        ∂(stdGaussianMatrix m' (m' + 2)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) := by
  let z0 : Fin m' := ⟨0, hm'⟩
  have hPT := (invDiagRecip_swap_zero i (0 : Matrix (Fin m') (Fin (m' + 2)) ℝ)).1
  have hswap := fun H : Matrix (Fin m') (Fin (m' + 2)) ℝ ↦ (invDiagRecip_swap_zero i H).2
  have hmpP := measurePreserving_mul_left_stdGaussianMatrix (m := m') (n := m' + 2) hPT
  have hz0_meas : Measurable (fun H : Matrix (Fin m') (Fin (m' + 2)) ℝ ↦
      ENNReal.ofReal (Real.exp (invDiagRecip z0 H / 4))) :=
    (((measurable_invDiagRecip z0).div_const 4).exp).ennreal_ofReal
  have hred : ∫⁻ H : Matrix (Fin m') (Fin (m' + 2)) ℝ,
        ENNReal.ofReal (Real.exp (invDiagRecip i H / 4))
        ∂(stdGaussianMatrix m' (m' + 2)) =
      ∫⁻ H : Matrix (Fin m') (Fin (m' + 2)) ℝ,
        ENNReal.ofReal (Real.exp (invDiagRecip z0 H / 4))
        ∂(stdGaussianMatrix m' (m' + 2)) := by
    calc ∫⁻ H, ENNReal.ofReal (Real.exp (invDiagRecip i H / 4))
          ∂(stdGaussianMatrix m' (m' + 2))
        = ∫⁻ H, ENNReal.ofReal (Real.exp (invDiagRecip z0 ((Matrix.of fun r c ↦
              if Equiv.swap z0 i r = c then 1 else 0) * H) / 4))
            ∂(stdGaussianMatrix m' (m' + 2)) := by
          refine lintegral_congr fun H ↦ ?_
          rw [hswap H]
      _ = ∫⁻ H, ENNReal.ofReal (Real.exp (invDiagRecip z0 H / 4))
            ∂(stdGaussianMatrix m' (m' + 2)) := hmpP.lintegral_comp hz0_meas
  rw [hred]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm'
  subst hr
  let z0' : Fin (1 + r) := ⟨0, by omega⟩
  change ∫⁻ H : Matrix (Fin (1 + r)) (Fin (1 + r + 2)) ℝ,
      ENNReal.ofReal (Real.exp (invDiagRecip z0' H / 4))
      ∂(stdGaussianMatrix (1 + r) (1 + r + 2)) ≤ ENNReal.ofReal (2 * Real.sqrt 2)
  have hmpS := measurePreserving_splitRows_stdGaussianMatrix 1 r (1 + r + 2)
  have hasm_meas : Measurable (fun p :
      Matrix (Fin 1) (Fin (1 + r + 2)) ℝ × Matrix (Fin r) (Fin (1 + r + 2)) ℝ ↦
      ENNReal.ofReal (Real.exp (invDiagRecip z0' (assembleMat r p) / 4))) :=
    (((measurable_invDiagRecip z0').comp (measurable_assembleMat r)).div_const 4).exp.ennreal_ofReal
  have hprod_eq : ∫⁻ H : Matrix (Fin (1 + r)) (Fin (1 + r + 2)) ℝ,
        ENNReal.ofReal (Real.exp (invDiagRecip z0' H / 4))
        ∂(stdGaussianMatrix (1 + r) (1 + r + 2)) =
      ∫⁻ H₂ : Matrix (Fin r) (Fin (1 + r + 2)) ℝ,
        ∫⁻ H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ,
          ENNReal.ofReal (Real.exp (invDiagRecip z0' (assembleMat r (H₁, H₂)) / 4))
          ∂(stdGaussianMatrix 1 (1 + r + 2))
        ∂(stdGaussianMatrix r (1 + r + 2)) := by
    calc ∫⁻ H, ENNReal.ofReal (Real.exp (invDiagRecip z0' H / 4))
          ∂(stdGaussianMatrix (1 + r) (1 + r + 2))
        = ∫⁻ H, ENNReal.ofReal (Real.exp (invDiagRecip z0' (assembleMat r (splitMat r H)) / 4))
            ∂(stdGaussianMatrix (1 + r) (1 + r + 2)) := by
          refine lintegral_congr fun H ↦ ?_
          rw [assembleMat_splitMat]
      _ = ∫⁻ p : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ × Matrix (Fin r) (Fin (1 + r + 2)) ℝ,
            ENNReal.ofReal (Real.exp (invDiagRecip z0' (assembleMat r p) / 4))
            ∂((stdGaussianMatrix 1 (1 + r + 2)).prod (stdGaussianMatrix r (1 + r + 2))) :=
          hmpS.lintegral_comp hasm_meas
      _ = _ := lintegral_prod_symm _ hasm_meas.aemeasurable
  rw [hprod_eq]
  have hae : ∀ᵐ H₂ ∂(stdGaussianMatrix r (1 + r + 2)),
      ∫⁻ H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ,
        ENNReal.ofReal (Real.exp (invDiagRecip z0' (assembleMat r (H₁, H₂)) / 4))
        ∂(stdGaussianMatrix 1 (1 + r + 2)) ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := r) (n := 1 + r + 2)
      (by omega)] with H₂ hH₂
    exact lintegral_exp_invDiagRecip_assemble_le hH₂
  calc ∫⁻ H₂ : Matrix (Fin r) (Fin (1 + r + 2)) ℝ,
        ∫⁻ H₁ : Matrix (Fin 1) (Fin (1 + r + 2)) ℝ,
          ENNReal.ofReal (Real.exp (invDiagRecip z0' (assembleMat r (H₁, H₂)) / 4))
          ∂(stdGaussianMatrix 1 (1 + r + 2))
        ∂(stdGaussianMatrix r (1 + r + 2))
      ≤ ∫⁻ _H₂ : Matrix (Fin r) (Fin (1 + r + 2)) ℝ, ENNReal.ofReal (2 * Real.sqrt 2)
          ∂(stdGaussianMatrix r (1 + r + 2)) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (2 * Real.sqrt 2) := by simp

private lemma lintegral_exp_avg_invDiagRecip_le {m' : ℕ} (hm' : 1 ≤ m') :
    ∫⁻ H : Matrix (Fin m') (Fin (m' + 2)) ℝ,
        ENNReal.ofReal (Real.exp ((∑ i : Fin m', invDiagRecip i H) / (4 * (m' : ℝ))))
        ∂(stdGaussianMatrix m' (m' + 2)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) := by
  have hm_pos : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hjensen (H : Matrix (Fin m') (Fin (m' + 2)) ℝ) :
      ENNReal.ofReal (Real.exp ((∑ i : Fin m', invDiagRecip i H) / (4 * (m' : ℝ)))) ≤
        ∑ i : Fin m', ENNReal.ofReal (1 / (m' : ℝ)) *
          ENNReal.ofReal (Real.exp (invDiagRecip i H / 4)) := by
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin m' ↦ (1 : ℝ) / m') (p := fun i : Fin m' ↦ invDiagRecip i H / 4)
      (fun _ _ ↦ by positivity)
      (by simp [hm_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    have hsum_eq : ∑ i : Fin m', ((1 : ℝ) / m') • (invDiagRecip i H / 4) =
        (∑ i : Fin m', invDiagRecip i H) / (4 * (m' : ℝ)) := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      ring
    rw [hsum_eq] at hconv
    refine (ENNReal.ofReal_le_ofReal hconv).trans_eq ?_
    simp only [smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ENNReal.ofReal_mul (by positivity)
  have hf_meas (i : Fin m') : Measurable (fun H : Matrix (Fin m') (Fin (m' + 2)) ℝ ↦
      ENNReal.ofReal (1 / (m' : ℝ)) * ENNReal.ofReal (Real.exp (invDiagRecip i H / 4))) :=
    measurable_const.mul (((measurable_invDiagRecip i).div_const 4).exp.ennreal_ofReal)
  calc ∫⁻ H, ENNReal.ofReal (Real.exp ((∑ i : Fin m', invDiagRecip i H) / (4 * (m' : ℝ))))
        ∂(stdGaussianMatrix m' (m' + 2))
      ≤ ∫⁻ H, ∑ i : Fin m', ENNReal.ofReal (1 / (m' : ℝ)) *
          ENNReal.ofReal (Real.exp (invDiagRecip i H / 4))
          ∂(stdGaussianMatrix m' (m' + 2)) := lintegral_mono hjensen
    _ = ∑ i : Fin m', ENNReal.ofReal (1 / (m' : ℝ)) *
          ∫⁻ H, ENNReal.ofReal (Real.exp (invDiagRecip i H / 4))
            ∂(stdGaussianMatrix m' (m' + 2)) := by
        rw [lintegral_finsetSum Finset.univ (fun i _ ↦ hf_meas i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact lintegral_const_mul _ (((measurable_invDiagRecip i).div_const 4).exp.ennreal_ofReal)
    _ ≤ ∑ _i : Fin m', ENNReal.ofReal (1 / (m' : ℝ)) * ENNReal.ofReal (2 * Real.sqrt 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (lintegral_exp_invDiagRecip_le hm' i) bot_le
    _ = ENNReal.ofReal (2 * Real.sqrt 2) := by
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          mul_one_div_cancel hm_pos.ne', ENNReal.ofReal_one, one_mul]

private lemma measure_sum_invDiagRecip_gt_le {m' : ℕ} (hm' : 1 ≤ m') :
    (stdGaussianMatrix m' (m' + 2))
        {H : Matrix (Fin m') (Fin (m' + 2)) ℝ |
          400 * (m' : ℝ) < ∑ i : Fin m', invDiagRecip i H} ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) := by
  have hm_pos : (0 : ℝ) < m' := by exact_mod_cast hm'
  let f : Matrix (Fin m') (Fin (m' + 2)) ℝ → ℝ≥0∞ := fun H ↦
    ENNReal.ofReal (Real.exp ((∑ i : Fin m', invDiagRecip i H) / (4 * (m' : ℝ))))
  have hf_meas : Measurable f :=
    (((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_invDiagRecip i).div_const
      (4 * (m' : ℝ))).exp).ennreal_ofReal
  have hsub : {H : Matrix (Fin m') (Fin (m' + 2)) ℝ |
        400 * (m' : ℝ) < ∑ i : Fin m', invDiagRecip i H} ⊆
      {H | ENNReal.ofReal (Real.exp 100) ≤ f H} := by
    intro H hH
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdiv : (100 : ℝ) ≤ (∑ i : Fin m', invDiagRecip i H) / (4 * (m' : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mem_ofPred_eq.mp hH]
    exact hdiv
  have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := stdGaussianMatrix m' (m' + 2))
    hf_meas.aemeasurable (ENNReal.ofReal (Real.exp 100))
  have hbound : ENNReal.ofReal (Real.exp 100) *
      (stdGaussianMatrix m' (m' + 2)) {H | ENNReal.ofReal (Real.exp 100) ≤ f H} ≤
      ENNReal.ofReal (2 * Real.sqrt 2) :=
    hmarkov.trans (lintegral_exp_avg_invDiagRecip_le hm')
  have hmul := mul_le_mul_of_nonneg_left hbound
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-100)))
  have hcancel : ENNReal.ofReal (Real.exp (-100)) * ENNReal.ofReal (Real.exp 100) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp
  rw [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    mul_comm (Real.exp (-100))] at hmul
  exact (measure_mono hsub).trans hmul

/-- Exponential Markov bound on the event that a Wishart matrix `B` fails positive-definiteness
or satisfies `(B⁻¹).trace < m' / 400`. -/
theorem nonsingularWishartMeasure_badB_le {m' : ℕ} (hm' : 1 ≤ m') :
    let BadB : Set (selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ)) :=
      {B | ¬ (B : Matrix (Fin m') (Fin m') ℝ).PosDef ∨
        ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace < (m' : ℝ) / 400}
    nonsingularWishartMeasure ((m' + 2 : ℕ) : ℝ) (1 : Matrix (Fin m') (Fin m') ℝ) BadB ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) := by
  intro BadB
  have hBadB_meas : MeasurableSet BadB := by
    have hpd : MeasurableSet
        {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
          ¬ (B : Matrix (Fin m') (Fin m') ℝ).PosDef} :=
      (TauCeti.isOpen_posDefMatrix m').measurableSet.compl
    have htr_meas : Measurable
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) ↦
          ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (Matrix.measurable_apply (i := i) (j := i)).comp
          (TauCeti.measurable_matrix_inv.comp continuous_subtype_val.measurable)
    exact hpd.union (measurableSet_lt htr_meas measurable_const)
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := m') (n := m' + 2) (by omega)
  have hsub : gramSym ⁻¹' BadB ⊆
      {H : Matrix (Fin m') (Fin (m' + 2)) ℝ | ¬ (H * Hᵀ).PosDef} ∪
      {H : Matrix (Fin m') (Fin (m' + 2)) ℝ | 400 * (m' : ℝ) < ∑ i : Fin m', invDiagRecip i H} := by
    intro H hH
    by_cases hpd : (H * Hᵀ).PosDef
    · right
      have htr : ((H * Hᵀ)⁻¹).trace < (m' : ℝ) / 400 := by
        rcases hH with hnot | htr
        · exact absurd (by simpa [coe_gramSym] using hpd) hnot
        · simpa [coe_gramSym] using htr
      have htr_pos : 0 < ((H * Hᵀ)⁻¹).trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_pos (fun i _ ↦ hpd.inv.diag_pos) ⟨⟨0, hm'⟩, Finset.mem_univ _⟩
      have hsq := sq_le_sum_invDiagRecip_mul_trace_inv hpd
      have hm_pos : (0 : ℝ) < m' := by exact_mod_cast hm'
      have hlt : (m' : ℝ) ^ 2 < (∑ i : Fin m', invDiagRecip i H) * ((m' : ℝ) / 400) := by
        have hsum_pos : 0 < ∑ i : Fin m', invDiagRecip i H := by
          have h1 : 0 < (m' : ℝ) ^ 2 := pow_pos hm_pos 2
          nlinarith
        exact lt_of_le_of_lt hsq (mul_lt_mul_of_pos_left htr hsum_pos)
      rw [mem_ofPred_eq]
      nlinarith
    · exact Or.inl hpd
  have hpd_zero : (stdGaussianMatrix m' (m' + 2))
      {H : Matrix (Fin m') (Fin (m' + 2)) ℝ | ¬ (H * Hᵀ).PosDef} = 0 :=
    ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix (k := m') (n := m' + 2) (by omega))
  calc nonsingularWishartMeasure ((m' + 2 : ℕ) : ℝ) (1 : Matrix (Fin m') (Fin m') ℝ) BadB
      = (stdGaussianMatrix m' (m' + 2)) (gramSym ⁻¹' BadB) := by
        rw [← hmap, Measure.map_apply (measurable_gramSym m' (m' + 2)) hBadB_meas]
    _ ≤ (stdGaussianMatrix m' (m' + 2))
          ({H | ¬ (H * Hᵀ).PosDef} ∪ {H | 400 * (m' : ℝ) < ∑ i, invDiagRecip i H}) :=
        measure_mono hsub
    _ ≤ (stdGaussianMatrix m' (m' + 2)) {H | ¬ (H * Hᵀ).PosDef} +
          (stdGaussianMatrix m' (m' + 2)) {H | 400 * (m' : ℝ) < ∑ i, invDiagRecip i H} :=
        measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) :=
        add_le_add hpd_zero.le (measure_sum_invDiagRecip_gt_le hm')
    _ = ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) := zero_add _

end InverseNormLowerBound

end Papers.arxiv_2507_10144
