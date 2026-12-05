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

public import Papers.arxiv_2507_10144.ErrataGaussianWishartPrelims

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Counterexample to the Unpowered `c_Ω^2` Tail Formula in Section 3.1

This module proves `erratum_cOmega_sq_missing_fourth_power` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), showing that at `b = 2 ^ 40`, `d = 1`, `m = 2`,
`n = 2 * 2 ^ 40`, `U = 1`, and `δ = 1 / 5`, the unpowered upper bound printed on line 783 of
`arXiv_new.tex` (`arXiv:2507.10144v2`), omitting
the exponent `4` on `(2 * √b + √(2 * log (2 * (m - d) / δ))) ^ 4`, fails with probability strictly
greater than `4 * δ` (leaving the good event with probability strictly less than
`1 - 4 * δ = 1 / 5`).
Together with `ErrataGaussianWishartPrelims.erratum_upper_tail_log_div_two`, it provides
kernel-verified counterexamples to both Section 3.1 Gaussian tail divergences repaired in
`GaussianMatrixTails` and `MainTheorem.thm_sb_tail_bound`.

## Main declarations

- `erratum_cOmega_sq_missing_fourth_power`: disproof at `b = 2 ^ 40, d = 1, m = 2, δ = 1 / 5` of
  the unpowered `c_Ω^2` tail bound on line 783 of `arXiv_new.tex`.

## Source correspondence

- `arXiv_new.tex`, Section 3.1 (`\label{thm:sb}`, line 783):
  `erratum_cOmega_sq_missing_fourth_power`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_10144

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open TauCeti.Probability

/-! ### 4. Lower-tail bound on `‖G⁻¹‖^2` and missing-fourth-power counterexample -/

section LowerTailAndCounterexample

private lemma gamma_add_half_le_sqrt_mul' {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ≤ Real.sqrt a * Real.Gamma a := by
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < a + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (a + 1) = a + 1 / 2 by simp only [smul_eq_mul]; ring]
    at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * Real.log (Real.Gamma a) + (1 / 2 : ℝ) * Real.log (Real.Gamma (a + 1)) =
      Real.log (Real.sqrt a * Real.Gamma a) by
    rw [Real.Gamma_add_one ha.ne', Real.log_mul ha.ne' hGa.ne',
      Real.log_mul (Real.sqrt_pos.mpr ha).ne' hGa.ne', Real.log_sqrt ha.le]
    ring] at hconv
  have hexp := Real.exp_le_exp.mpr hconv
  rwa [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
    Real.exp_log (mul_pos (Real.sqrt_pos.mpr ha) hGa)] at hexp

private lemma wishart_p0_prefactor_le (m' : ℕ) :
    (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
        Real.Gamma (((m' + 1 + (0 : ℕ) : ℝ) + 1) / 2) /
        (Real.Gamma ((m' + 1 : ℝ) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1)) ≤
      Real.sqrt ((m' + 1 : ℕ) : ℝ) / 2 := by
  have ha : (0 : ℝ) < (m' + 1 : ℝ) / 2 := by positivity
  have hGa : 0 < Real.Gamma ((m' + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos ha
  have hG_half := gamma_add_half_le_sqrt_mul' ha
  have hpow2 : (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * 2 = Real.sqrt 2 := by
    rw [show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg two_pos.le,
      ← Real.sqrt_eq_rpow, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr two_pos).ne',
      Real.mul_self_sqrt two_pos.le]
  have hG1 : Real.Gamma (((0 : ℕ) : ℝ) + 1) = 1 := by simp
  have hG_arg : ((m' + 1 + (0 : ℕ) : ℝ) + 1) / 2 = (m' + 1 : ℝ) / 2 + 1 / 2 := by ring
  rw [hG1, mul_one, hG_arg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
          Real.Gamma ((m' + 1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((m' + 1 : ℝ) / 2) * 2
      = ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * 2) *
          (Real.Gamma ((m' + 1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((m' + 1 : ℝ) / 2)) := by ring
    _ ≤ Real.sqrt 2 * (Real.sqrt ((m' + 1 : ℝ) / 2) * Real.Gamma ((m' + 1 : ℝ) / 2) /
          Real.Gamma ((m' + 1 : ℝ) / 2)) := by
        rw [hpow2]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hG_half hGa.le) (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * Real.sqrt ((m' + 1 : ℝ) / 2) := by
        rw [mul_div_cancel_right₀ _ hGa.ne']
    _ = Real.sqrt ((m' + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul two_pos.le]; push_cast; ring_nf

private lemma det_sub_smul_div_det_le_exp_neg_mul_trace {m' : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ)}
    (_hB : (B : Matrix (Fin m') (Fin m') ℝ).PosDef)
    (hBlam : ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef) :
    ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
        (B : Matrix (Fin m') (Fin m') ℝ).det ≤
      Real.exp (-lam * ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace) := by
  let hH := selfAdjoint.isHermitian_coe B
  let U : Matrix (Fin m') (Fin m') ℝ := (hH.eigenvectorUnitary : Matrix (Fin m') (Fin m') ℝ)
  let β : Fin m' → ℝ := hH.eigenvalues
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hspec : (B : Matrix (Fin m') (Fin m') ℝ) = U * Matrix.diagonal β * Uᴴ := by
    simpa [U, β, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hBsub : (B : Matrix (Fin m') (Fin m') ℝ) - lam • 1 =
      U * Matrix.diagonal (fun i ↦ β i - lam) * Uᴴ := by
    have h1 : lam • (1 : Matrix (Fin m') (Fin m') ℝ) =
        U * Matrix.diagonal (fun _ ↦ lam) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hβ_gt : ∀ i, lam < β i := fun i ↦ by
    let v : Fin m' → ℝ := ⇑(hH.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      rw [show dotProduct v v = ∑ j, (hH.eigenvectorBasis i j) ^ 2 by simp [dotProduct, sq, v],
        ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv1; norm_num at hv1
    have hpos := hBlam.dotProduct_mulVec_pos hv0
    have hBv : dotProduct v ((B : Matrix (Fin m') (Fin m') ℝ) *ᵥ v) = β i := by
      simpa [β, v] using (hH.eigenvalues_eq i).symm
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hBv, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hv1, smul_eq_mul, mul_one] at hpos
    linarith
  have hβ_pos : ∀ i, 0 < β i := fun i ↦ hlam.trans (hβ_gt i)
  have hBinv : (B : Matrix (Fin m') (Fin m') ℝ)⁻¹ =
      U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (B : Matrix (Fin m') (Fin m') ℝ) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ)
        = U * Matrix.diagonal β * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal β * Matrix.diagonal (fun i ↦ (β i)⁻¹)) * Uᴴ := by
          rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin m') (Fin m') ℝ) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hβ_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have htr_inv : ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace = ∑ i : Fin m', (β i)⁻¹ := by
    rw [hBinv, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
  have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hdet_B : (B : Matrix (Fin m') (Fin m') ℝ).det = ∏ i, β i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, β i) * hdetU
  have hdet_sub : ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det = ∏ i, (β i - lam) := by
    rw [hBsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, (β i - lam)) * hdetU
  have hdiv_eq : ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
        (B : Matrix (Fin m') (Fin m') ℝ).det =
      ∏ i : Fin m', (1 - lam / β i) := by
    rw [hdet_sub, hdet_B, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_div, div_self (hβ_pos i).ne']
  rw [hdiv_eq, htr_inv]
  have hexp_prod : Real.exp (-lam * ∑ i : Fin m', (β i)⁻¹) =
      ∏ i : Fin m', Real.exp (-(lam / β i)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    simp only [neg_mul, Finset.sum_neg_distrib, div_eq_mul_inv]
  rw [hexp_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hle : lam / β i ≤ 1 := (div_le_one (hβ_pos i)).mpr (hβ_gt i).le
    linarith
  · simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(lam / β i))

private lemma det_sub_smul_div_det_le_one' {m' : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ)}
    (hB : (B : Matrix (Fin m') (Fin m') ℝ).PosDef)
    (hBlam : ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef) :
    ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
      (B : Matrix (Fin m') (Fin m') ℝ).det ≤ 1 := by
  refine (det_sub_smul_div_det_le_exp_neg_mul_trace hlam hB hBlam).trans ?_
  rw [Real.exp_le_one_iff]
  have htr : 0 ≤ ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_nonneg fun _ _ ↦ hB.inv.diag_pos.le
  nlinarith

private lemma lintegral_Ioc_zero_one_inv_sqrt :
    ∫⁻ lam in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1)) =
      ENNReal.ofReal 2 := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1)) (Set.Ioc 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (1 / 2 : ℝ) - 1)).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 1)] fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num))]
  norm_num

private lemma wishart_p0_minEigenvalue_ge_le {m' : ℕ} (hm' : 1 ≤ m') {ε : ℝ} (hε : 0 < ε) :
    nonsingularWishartMeasure ((m' + 1 : ℕ) : ℝ) (1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ)
        {W | ε ≤ wishartMinEigenvalue W} ≤
      ENNReal.ofReal ((Real.sqrt ((m' + 1 : ℕ) : ℝ) / 2) *
        ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε)) +
          4 * (2 * Real.sqrt 2 * Real.exp (-100)))) := by
  have hm_pos : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hcast : ((m' + 1 : ℕ) : ℝ) = ((m' : ℝ) + 1 + (0 : ℕ)) := by push_cast; ring
  have hμ_eq : nonsingularWishartMeasure ((m' : ℝ) + 1 + (0 : ℕ))
        (1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) {W | ε ≤ wishartMinEigenvalue W} =
      ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ),
        (Set.Ici ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (wishartMinEigenvalue W)
        ∂nonsingularWishartMeasure ((m' + 1 + (0 : ℕ) : ℝ)) 1 := by
    change nonsingularWishartMeasure _ 1 (wishartMinEigenvalue ⁻¹' Set.Ici ε) = _
    rw [← lintegral_indicator_one (measurableSet_Ici.preimage (measurable_wishartMinEigenvalue _))]
    exact lintegral_congr fun W ↦ by by_cases h : ε ≤ wishartMinEigenvalue W <;> simp [h]
  conv_lhs => rw [hcast, hμ_eq]
  rw [lintegral_minEigenvalue_nonsingularWishartMeasure_eq (p := 0)
      (measurable_const.indicator measurableSet_Ici)]
  have hn2 : (m' : ℝ) - 1 < ((m' + 1 + (0 : ℕ) : ℝ) + 1) := by linarith
  let ν := nonsingularWishartMeasure ((m' + 1 + (0 : ℕ) : ℝ) + 1)
    (1 : Matrix (Fin m') (Fin m') ℝ)
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn2
  let BadB : Set (selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ)) :=
    {B | ¬ (B : Matrix (Fin m') (Fin m') ℝ).PosDef ∨
      ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace < (m' : ℝ) / 400}
  have hBadB_le : ν BadB ≤ ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) := by
    change nonsingularWishartMeasure ((m' + 1 + (0 : ℕ) : ℝ) + 1)
        (1 : Matrix (Fin m') (Fin m') ℝ) BadB ≤ _
    have hcast2 : ((m' + 1 + (0 : ℕ) : ℝ) + 1) = ((m' + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast2]
    exact nonsingularWishartMeasure_badB_le hm'
  have hinner_le : ∀ lam ∈ Set.Ioi (0 : ℝ),
      ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
          ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
          (B : Matrix (Fin m') (Fin m') ℝ).det) ∂ν ≤
      ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) +
        ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) := fun lam (hlam : 0 < lam) ↦ by
    have hms : MeasurableSet {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
        ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef} :=
      ((TauCeti.isOpen_posDefMatrix m').preimage
        (continuous_id.sub (continuous_const : Continuous fun _ ↦
          lam • (⟨1, Matrix.isHermitian_one⟩ :
            selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ))))).measurableSet
    have hpt : ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
            ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef},
          ENNReal.ofReal (((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
            (B : Matrix (Fin m') (Fin m') ℝ).det) ∂ν ≤
        ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
            ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef},
          (ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) +
            BadB.indicator 1 B) ∂ν := by
      refine setLIntegral_mono_ae' hms ?_
      filter_upwards [ae_posDef_nonsingularWishartMeasure _ _] with B hB hBlam
      by_cases hbad : B ∈ BadB
      · have h1 : ENNReal.ofReal (((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
            (B : Matrix (Fin m') (Fin m') ℝ).det) ≤ 1 :=
          (ENNReal.ofReal_le_ofReal (det_sub_smul_div_det_le_one' hlam hB hBlam)).trans_eq
            ENNReal.ofReal_one
        rw [Set.indicator_of_mem hbad, Pi.one_apply]
        exact le_add_of_le_right h1
      · have htr : (m' : ℝ) / 400 ≤ ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace := by
          by_contra hlt
          exact hbad (Or.inr (lt_of_not_ge hlt))
        have hexp : Real.exp (-lam * ((B : Matrix (Fin m') (Fin m') ℝ)⁻¹).trace) ≤
            Real.exp (-lam * (m' : ℝ) / 400) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show -lam * (m' : ℝ) / 400 = -lam * ((m' : ℝ) / 400) by ring]
          nlinarith
        have hle := (det_sub_smul_div_det_le_exp_neg_mul_trace hlam hB hBlam).trans hexp
        exact le_add_of_le_left (ENNReal.ofReal_le_ofReal hle)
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
    calc ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
              ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef},
            ENNReal.ofReal (((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
              (B : Matrix (Fin m') (Fin m') ℝ).det) ∂ν
        ≤ ∫⁻ B, (ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) +
              BadB.indicator 1 B) ∂ν :=
          hpt.trans (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) + ν BadB := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one hBadB_meas]
      _ ≤ ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) +
            ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) := by
          gcongr
  let I1 : ℝ≥0∞ := ∫⁻ lam in Set.Ioi (0 : ℝ),
    (Set.Ici ε).indicator (fun lam ↦
      ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((m' : ℝ) / 400) * lam))) lam
  let I2 : ℝ≥0∞ := ∫⁻ lam in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) *
      ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2))
  have hsplit_int : ∫⁻ lam in Set.Ioi (0 : ℝ),
        (Set.Ici ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
          ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
              ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef},
            ENNReal.ofReal (((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
              (B : Matrix (Fin m') (Fin m') ℝ).det) ∂ν ≤
      I1 + I2 := by
    have hle_pt : ∀ lam ∈ Set.Ioi (0 : ℝ),
        (Set.Ici ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
            ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
            ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
                ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef},
              ENNReal.ofReal (((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
                (B : Matrix (Fin m') (Fin m') ℝ).det) ∂ν ≤
          (Set.Ici ε).indicator (fun lam ↦
            ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((m' : ℝ) / 400) * lam))) lam +
          ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) *
            ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) := by
      intro lam (hlam : 0 < lam)
      have hpow_eq : (((0 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) - 1 := by norm_num
      have h_inner := hinner_le lam hlam
      by_cases hge : ε ≤ lam
      · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hge), one_mul]
        calc ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
              ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m') (Fin m') ℝ) |
                  ((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).PosDef},
                ENNReal.ofReal (((B : Matrix (Fin m') (Fin m') ℝ) - lam • 1).det /
                  (B : Matrix (Fin m') (Fin m') ℝ).det) ∂ν
            ≤ ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) *
                (ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) +
                  ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100))) := by
              rw [hpow_eq]; gcongr
          _ = ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) *
                  ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) +
                ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) *
                  ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) := mul_add _ _ _
          _ ≤ ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((m' : ℝ) / 400) * lam)) +
                ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)) *
                  ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) := by
              rw [mul_comm (ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)))
                (ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-100)))]
              have hprod_le : ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) *
                  ENNReal.ofReal (Real.exp (-lam * (m' : ℝ) / 400)) ≤
                  ENNReal.ofReal
                    (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((m' : ℝ) / 400) * lam)) := by
                rw [← ENNReal.ofReal_mul
                    (mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_nonneg _)),
                  mul_assoc, ← Real.exp_add]
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hlam.le _))
                linarith
              gcongr
      · simp only [Set.indicator_of_notMem (fun h ↦ hge (Set.mem_Ici.mp h)), zero_mul, zero_add]
        exact bot_le
    have hI1_meas : Measurable (fun lam : ℝ ↦
        (Set.Ici ε).indicator (fun lam ↦
          ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((m' : ℝ) / 400) * lam))) lam) :=
      (((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).ennreal_ofReal).indicator
        measurableSet_Ici
    refine (setLIntegral_mono' measurableSet_Ioi hle_pt).trans ?_
    rw [lintegral_add_left hI1_meas]
  have hI1_le : I1 ≤
      ENNReal.ofReal ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε))) := by
    have hI1_eq : I1 = ∫⁻ lam in Set.Ioi ε,
        ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((m' : ℝ) / 400) * lam)) := by
      dsimp only [I1]
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        show Set.Ici ε ∩ Set.Ioi (0 : ℝ) = Set.Ici ε by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hε.trans_le h⟩⟩]
      exact setLIntegral_congr Ioi_ae_eq_Ici.symm
    have hI1_mono : ∫⁻ lam in Set.Ioi ε,
          ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((m' : ℝ) / 400) * lam)) ≤
        ∫⁻ lam in Set.Ioi ε,
          ENNReal.ofReal ((1 / Real.sqrt ε) * Real.exp (-((m' : ℝ) / 400) * lam)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun lam (hlam : ε < lam) ↦ ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      have hrpow := Real.rpow_le_rpow_of_nonpos hε hlam.le (by norm_num : (1 / 2 : ℝ) - 1 ≤ 0)
      refine hrpow.trans_eq ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hε.le,
        ← Real.sqrt_eq_rpow, one_div]
    have ha_neg : -((m' : ℝ) / 400) < 0 := by linarith
    have hint : IntegrableOn (fun lam : ℝ ↦
        (1 / Real.sqrt ε) * Real.exp (-((m' : ℝ) / 400) * lam)) (Set.Ioi ε) volume :=
      (integrableOn_exp_mul_Ioi ha_neg ε).const_mul (1 / Real.sqrt ε)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi ε)] fun lam : ℝ ↦
        (1 / Real.sqrt ε) * Real.exp (-((m' : ℝ) / 400) * lam) :=
      ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)
    have heval : ∫ lam in Set.Ioi ε,
          (1 / Real.sqrt ε) * Real.exp (-((m' : ℝ) / 400) * lam) =
        (1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha_neg ε]
      field_simp [hm_pos.ne']
    rw [hI1_eq]
    refine hI1_mono.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, heval]
  have hI2_le : I2 ≤ ENNReal.ofReal (4 * (2 * Real.sqrt 2 * Real.exp (-100))) := by
    have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := fun x hx ↦ by
      by_cases hx1 : x ≤ 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr (lt_of_not_ge hx1)
    have hA : ∫⁻ lam in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) ≤ ENNReal.ofReal 2 := by
      calc ∫⁻ lam in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2))
          ≤ ∫⁻ lam in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun lam hlam ↦ ENNReal.ofReal_le_ofReal ?_
            exact mul_le_of_le_one_right (Real.rpow_nonneg hlam.1.le _)
              (Real.exp_le_one_iff.mpr (by linarith [hlam.1]))
        _ = ENNReal.ofReal 2 := lintegral_Ioc_zero_one_inv_sqrt
    have hB : ∫⁻ lam in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) ≤ ENNReal.ofReal 2 := by
      have ha_neg : -(1 / 2 : ℝ) < 0 := by norm_num
      have hint : IntegrableOn (fun lam : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * lam)) (Set.Ioi 1) volume :=
        integrableOn_exp_mul_Ioi ha_neg 1
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun lam : ℝ ↦
          Real.exp (-(1 / 2 : ℝ) * lam) := ae_of_all _ fun _ ↦ Real.exp_nonneg _
      have heval : ∫ lam in Set.Ioi (1 : ℝ), Real.exp (-(1 / 2 : ℝ) * lam) =
          2 * Real.exp (-(1 / 2 : ℝ)) := by
        rw [integral_exp_mul_Ioi ha_neg 1]
        ring_nf
      calc ∫⁻ lam in Set.Ioi (1 : ℝ),
            ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2))
          ≤ ∫⁻ lam in Set.Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * lam)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun lam (hlam : 1 < lam) ↦
              ENNReal.ofReal_le_ofReal ?_
            have hrpow := (Real.rpow_le_rpow_of_nonpos zero_lt_one hlam.le
              (by norm_num : (1 / 2 : ℝ) - 1 ≤ 0)).trans_eq (Real.one_rpow _)
            calc lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)
                ≤ 1 * Real.exp (-lam / 2) :=
                  mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
              _ = Real.exp (-(1 / 2 : ℝ) * lam) := by ring_nf
        _ = ENNReal.ofReal (2 * Real.exp (-(1 / 2 : ℝ))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, heval]
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by
            have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            linarith)
    have hI_sum : ∫⁻ lam in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) ≤ ENNReal.ofReal 4 := by
      calc ∫⁻ lam in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2))
          ≤ ∫⁻ lam in Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ),
              ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2)) :=
            lintegral_mono_set hsub_ioi
        _ ≤ (∫⁻ lam in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2))) +
            (∫⁻ lam in Set.Ioi (1 : ℝ),
              ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2))) :=
            lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 := add_le_add hA hB
        _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hf_meas : Measurable (fun lam : ℝ ↦
        ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1) * Real.exp (-lam / 2))) :=
      ((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp (measurable_id.neg.div_const 2))).ennreal_ofReal
    dsimp only [I2]
    rw [lintegral_const_mul _ hf_meas]
    refine (mul_le_mul_of_nonneg_left hI_sum bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm _ 4]
  have hpref := wishart_p0_prefactor_le m'
  calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
            Real.Gamma (((m' + 1 + (0 : ℕ) : ℝ) + 1) / 2) /
            (Real.Gamma ((m' + 1 : ℝ) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1))) * (I1 + I2) :=
          mul_le_mul_of_nonneg_left hsplit_int bot_le
    _ ≤ ENNReal.ofReal (Real.sqrt ((m' + 1 : ℕ) : ℝ) / 2) *
          (ENNReal.ofReal
              ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε))) +
            ENNReal.ofReal (4 * (2 * Real.sqrt 2 * Real.exp (-100)))) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hpref) (add_le_add hI1_le hI2_le)
          bot_le bot_le
    _ = ENNReal.ofReal ((Real.sqrt ((m' + 1 : ℕ) : ℝ) / 2) *
          ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε)) +
            4 * (2 * Real.sqrt 2 * Real.exp (-100)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

private lemma wishart_p0_minEigenvalue_ge_le_of_eq {m' b : ℕ} (hm' : 1 ≤ m') (hb : m' + 1 = b)
    {ε : ℝ} (hε : 0 < ε) :
    nonsingularWishartMeasure (b : ℝ) (1 : Matrix (Fin b) (Fin b) ℝ)
        {W | ε ≤ wishartMinEigenvalue W} ≤
      ENNReal.ofReal ((Real.sqrt (b : ℝ) / 2) *
        ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε)) +
          4 * (2 * Real.sqrt 2 * Real.exp (-100)))) := by
  subst hb
  exact wishart_p0_minEigenvalue_ge_le hm' hε

private lemma measureReal_l2OpNorm_inv_sq_le_stdGaussianMatrix_b40 :
    let b : ℕ := 2 ^ 40
    (stdGaussianMatrix b b).real {G : Matrix (Fin b) (Fin b) ℝ | ‖G⁻¹‖ ^ 2 ≤ (b : ℝ) / 10000} ≤
      1 / 100 := by
  dsimp only
  set b : ℕ := 2 ^ 40
  let m' : ℕ := 2 ^ 40 - 1
  have hm' : 1 ≤ m' := by norm_num [m']
  have hb_eq : m' + 1 = b := by norm_num [b, m']
  let ε : ℝ := 10000 / (b : ℝ)
  have hb_pos : (0 : ℝ) < b := by positivity
  have hε : 0 < ε := by positivity
  let B_pd : Set (Matrix (Fin b) (Fin b) ℝ) := {G | ¬ (G * Gᵀ).PosDef}
  let B_eig : Set (Matrix (Fin b) (Fin b) ℝ) :=
    gramSym ⁻¹' {W | ε ≤ wishartMinEigenvalue W}
  have hsub : {G : Matrix (Fin b) (Fin b) ℝ | ‖G⁻¹‖ ^ 2 ≤ (b : ℝ) / 10000} ⊆ B_pd ∪ B_eig := by
    intro G hG
    by_cases hpd : (G * Gᵀ).PosDef
    · right
      obtain ⟨_, hnorm⟩ :=
        l2OpNorm_inv_eq_inv_sqrt_wishartMinEigenvalue (by norm_num [b] : 1 ≤ b) hpd
      have hmin_pos : 0 < wishartMinEigenvalue (gramSym G) :=
        wishartMinEigenvalue_pos (by simpa only [coe_gramSym] using hpd)
      have hinv_sq : (wishartMinEigenvalue (gramSym G))⁻¹ ≤ (b : ℝ) / 10000 := by
        have h1 : ‖G⁻¹‖ ^ 2 = (wishartMinEigenvalue (gramSym G))⁻¹ := by
          rw [hnorm, inv_pow, Real.sq_sqrt hmin_pos.le]
        simpa [h1] using mem_ofPred_eq.mp hG
      change 10000 / (b : ℝ) ≤ wishartMinEigenvalue (gramSym G)
      rw [div_le_iff₀ hb_pos]
      calc (10000 : ℝ) = (wishartMinEigenvalue (gramSym G)) *
            (10000 * (wishartMinEigenvalue (gramSym G))⁻¹) := by
              field_simp [hmin_pos.ne']
        _ ≤ wishartMinEigenvalue (gramSym G) * (10000 * ((b : ℝ) / 10000)) :=
            mul_le_mul_of_nonneg_left (by linarith) hmin_pos.le
        _ = wishartMinEigenvalue (gramSym G) * (b : ℝ) := by ring
    · exact Or.inl hpd
  have hpd_zero : (stdGaussianMatrix b b).real B_pd = 0 := by
    have h0 : stdGaussianMatrix b b B_pd = 0 :=
      ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix (k := b) (n := b) le_rfl)
    rw [Measure.real, h0, ENNReal.toReal_zero]
  have heig_le : (stdGaussianMatrix b b).real B_eig ≤ 1 / 100 := by
    have hms : MeasurableSet
        {W : selfAdjoint.submodule ℝ (Matrix (Fin b) (Fin b) ℝ) | ε ≤ wishartMinEigenvalue W} :=
      measurableSet_le measurable_const (measurable_wishartMinEigenvalue b)
    have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := b) (n := b) le_rfl
    have hmeas_eq : (stdGaussianMatrix b b).real B_eig =
        (nonsingularWishartMeasure (b : ℝ) (1 : Matrix (Fin b) (Fin b) ℝ)).real
          {W | ε ≤ wishartMinEigenvalue W} := by
      simp only [B_eig, Measure.real, ← Measure.map_apply (measurable_gramSym b b) hms, hmap]
    rw [hmeas_eq, Measure.real]
    have hw' := wishart_p0_minEigenvalue_ge_le_of_eq hm' hb_eq hε
    have htoR : (nonsingularWishartMeasure (b : ℝ) (1 : Matrix (Fin b) (Fin b) ℝ)
          {W | ε ≤ wishartMinEigenvalue W}).toReal ≤
        (Real.sqrt (b : ℝ) / 2) *
          ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε)) +
            4 * (2 * Real.sqrt 2 * Real.exp (-100))) :=
      ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw')
        ENNReal.ofReal_ne_top).mpr hw').trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hsqrt_b : Real.sqrt (b : ℝ) = (2 ^ 20 : ℝ) := by
      rw [show (b : ℝ) = ((2 ^ 20 : ℝ)) ^ 2 by norm_num [b], Real.sqrt_sq (by norm_num)]
    have hsqrt_eps : 1 / Real.sqrt ε = Real.sqrt (b : ℝ) / 100 := by
      rw [show ε = (100 / Real.sqrt (b : ℝ)) ^ 2 by
        rw [div_pow, Real.sq_sqrt hb_pos.le]; norm_num [ε],
        Real.sqrt_sq (by positivity), one_div_div]
    have hexp_24 : Real.exp (-((m' : ℝ) / 400 * ε)) ≤ Real.exp (-24) := by
      refine Real.exp_le_exp.mpr ?_
      have hprod : (24 : ℝ) ≤ (m' : ℝ) / 400 * ε := by norm_num [ε, b, m']
      linarith
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp24_lt : Real.exp (-24) < 1 / 2 ^ 24 := by
      have hpow : (2 : ℝ) ^ 24 < Real.exp 24 := by
        rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 24) (by norm_num)]
      exact hpow
    have hexp100_lt : Real.exp (-100) < 1 / 2 ^ 100 := by
      have hpow : (2 : ℝ) ^ 100 < Real.exp 100 := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 100) (by norm_num)]
      exact hpow
    have hterm1 : (Real.sqrt (b : ℝ) / 2) *
        ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε))) ≤ 1 / 200 := by
      have h1 : (400 : ℝ) / (m' : ℝ) ≤ 800 / (b : ℝ) := by norm_num [b, m']
      have h2 : (Real.sqrt (b : ℝ) / 2) * ((1 / Real.sqrt ε) * (400 / (m' : ℝ))) ≤ 4 := by
        rw [hsqrt_eps]
        calc (Real.sqrt (b : ℝ) / 2) * ((Real.sqrt (b : ℝ) / 100) * (400 / (m' : ℝ)))
            ≤ (Real.sqrt (b : ℝ) / 2) * ((Real.sqrt (b : ℝ) / 100) * (800 / (b : ℝ))) := by
              gcongr
          _ = 4 * ((Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) / (b : ℝ)) := by ring
          _ = 4 := by rw [Real.mul_self_sqrt hb_pos.le, div_self hb_pos.ne', mul_one]
      calc (Real.sqrt (b : ℝ) / 2) *
            ((1 / Real.sqrt ε) * (400 / (m' : ℝ)) * Real.exp (-((m' : ℝ) / 400 * ε)))
          = ((Real.sqrt (b : ℝ) / 2) * ((1 / Real.sqrt ε) * (400 / (m' : ℝ)))) *
              Real.exp (-((m' : ℝ) / 400 * ε)) := by ring
        _ ≤ 4 * Real.exp (-24) := mul_le_mul h2 hexp_24 (Real.exp_nonneg _) (by norm_num)
        _ ≤ 4 * (1 / 2 ^ 24) := by linarith
        _ ≤ 1 / 200 := by norm_num
    have hterm2 :
        (Real.sqrt (b : ℝ) / 2) * (4 * (2 * Real.sqrt 2 * Real.exp (-100))) ≤ 1 / 200 := by
      have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      calc (Real.sqrt (b : ℝ) / 2) * (4 * (2 * Real.sqrt 2 * Real.exp (-100)))
          = 4 * Real.sqrt (b : ℝ) * Real.sqrt 2 * Real.exp (-100) := by ring
        _ ≤ 4 * (2 ^ 20 : ℝ) * 2 * (1 / 2 ^ 100) := by
            rw [hsqrt_b]
            exact mul_le_mul (by linarith) hexp100_lt.le (Real.exp_nonneg _) (by positivity)
        _ ≤ 1 / 200 := by norm_num
    refine htoR.trans ?_
    rw [mul_add]
    linarith
  calc (stdGaussianMatrix b b).real {G | ‖G⁻¹‖ ^ 2 ≤ (b : ℝ) / 10000}
      ≤ (stdGaussianMatrix b b).real (B_pd ∪ B_eig) := measureReal_mono hsub
    _ ≤ (stdGaussianMatrix b b).real B_pd + (stdGaussianMatrix b b).real B_eig :=
        measureReal_union_le _ _
    _ ≤ 0 + 1 / 100 := add_le_add hpd_zero.le heig_le
    _ = 1 / 100 := zero_add _

/-- At `b = 2 ^ 40`, `d = 1`, `m = 2`, `n = 2 * 2 ^ 40`, `U = 1`, and `δ = 1 / 5`
(`0 < δ < 1 / 4`), the unpowered bound from line 783 of `arXiv_new.tex`,
`c_Ω^2 ≤ (dn - bd^2)^3 / δ^4 * (2√b + √(2 log(2(m - d)/δ)))`, fails with probability strictly
greater than `4 * δ` (leaving the good event with probability strictly less than `1 - 4 * δ`). -/
theorem erratum_cOmega_sq_missing_fourth_power :
    let b : ℕ := 2 ^ 40
    let m : ℕ := 2
    let d : ℕ := 1
    let n : ℕ := 2 * 2 ^ 40
    let hmb : m * b = n := rfl
    let U : Matrix (Fin n) (Fin n) ℝ := 1
    let δ : ℝ := 1 / 5
    let paperBound : ℝ := ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 *
      (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ)))
    0 < δ ∧ δ < 1 / 4 ∧
      4 * δ < (stdGaussianMatrix n b).real
        {Ω : Matrix (Fin n) (Fin b) ℝ | paperBound < blockConditionFactor U hmb d Ω ^ 2} ∧
      (stdGaussianMatrix n b).real
        {Ω : Matrix (Fin n) (Fin b) ℝ | blockConditionFactor U hmb d Ω ^ 2 ≤ paperBound} <
          1 - 4 * δ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  set b : ℕ := 2 ^ 40
  let hmb : 2 * b = 2 * b := rfl
  let U : Matrix (Fin (2 * b)) (Fin (2 * b)) ℝ := 1
  set paperBound : ℝ := (((1 : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ) - (b : ℝ) * ((1 : ℕ) : ℝ) ^ 2) ^ 3 /
    (1 / 5 : ℝ) ^ 4 *
    (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (1 / 5))))
  have hU : Uᵀ * U = 1 := by simp [U]
  have hb_pos : (0 : ℝ) < b := by positivity
  have hsqrt_b : Real.sqrt (b : ℝ) = (2 ^ 20 : ℝ) := by
    rw [show (b : ℝ) = ((2 ^ 20 : ℝ)) ^ 2 by norm_num [b], Real.sqrt_sq (by norm_num)]
  have hpaper_lt : paperBound < 1875 * (b : ℝ) ^ 3 * Real.sqrt b := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog10 : Real.log 10 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hpow : (2 : ℝ) ^ 4 < Real.exp 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
      linarith
    have hlog_arg : 2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (1 / 5 : ℝ) = 10 := by norm_num
    have hsqrt_log :
        Real.sqrt (2 * Real.log (2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (1 / 5 : ℝ))) < 3 := by
      rw [hlog_arg, Real.sqrt_lt' (by norm_num)]
      linarith
    have h3_lt_sqrt : (3 : ℝ) < Real.sqrt (b : ℝ) := by rw [hsqrt_b]; norm_num
    have hfac : 2 * Real.sqrt (b : ℝ) +
        Real.sqrt (2 * Real.log (2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (1 / 5 : ℝ))) <
        3 * Real.sqrt (b : ℝ) :=
      calc 2 * Real.sqrt (b : ℝ) +
              Real.sqrt (2 * Real.log (2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (1 / 5 : ℝ)))
          < 2 * Real.sqrt (b : ℝ) + 3 := add_lt_add_of_le_of_lt le_rfl hsqrt_log
        _ < 2 * Real.sqrt (b : ℝ) + Real.sqrt (b : ℝ) := add_lt_add_of_le_of_lt le_rfl h3_lt_sqrt
        _ = 3 * Real.sqrt (b : ℝ) := by ring
    have hcoeff :
        (((1 : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ) - (b : ℝ) * ((1 : ℕ) : ℝ) ^ 2) ^ 3 /
          (1 / 5 : ℝ) ^ 4 = 625 * (b : ℝ) ^ 3 := by
      push_cast; ring
    dsimp only [paperBound]
    rw [hcoeff]
    calc 625 * (b : ℝ) ^ 3 * (2 * Real.sqrt b +
            Real.sqrt (2 * Real.log (2 * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (1 / 5 : ℝ))))
        < 625 * (b : ℝ) ^ 3 * (3 * Real.sqrt b) :=
          mul_lt_mul_of_pos_left hfac (by positivity)
      _ = 1875 * (b : ℝ) ^ 3 * Real.sqrt b := by ring
  let E0 : Set (Matrix (Fin (2 * b)) (Fin b) ℝ) :=
    (fun Ω ↦ blockSlice U hmb Ω 0) ⁻¹' {G | ‖G⁻¹‖ ^ 2 ≤ (b : ℝ) / 10000}
  let E1 : Set (Matrix (Fin (2 * b)) (Fin b) ℝ) :=
    (fun Ω ↦ blockSlice U hmb Ω 1) ⁻¹' {G | ‖G⁻¹‖ ^ 2 ≤ (b : ℝ) / 10000}
  let E2 : Set (Matrix (Fin (2 * b)) (Fin b) ℝ) :=
    (fun Ω ↦ blockSlice U hmb Ω 1) ⁻¹' {G | ‖G‖ < Real.sqrt b / 2}
  let Good : Set (Matrix (Fin (2 * b)) (Fin b) ℝ) :=
    {Ω | blockConditionFactor U hmb 1 Ω ^ 2 ≤ paperBound}
  have hsub : Good ⊆ E0 ∪ E1 ∪ E2 := by
    intro Ω hΩ
    by_contra hnot
    have h0 : (b : ℝ) / 10000 < ‖(blockSlice U hmb Ω 0)⁻¹‖ ^ 2 :=
      lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inl h))
    have h1 : (b : ℝ) / 10000 < ‖(blockSlice U hmb Ω 1)⁻¹‖ ^ 2 :=
      lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inr h))
    have h2 : Real.sqrt (b : ℝ) / 2 ≤ ‖blockSlice U hmb Ω 1‖ :=
      le_of_not_gt fun h ↦ hnot (Or.inr h)
    have hsup0 : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1).sup'
          ⟨⟨0, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
          (fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖) = ‖(blockSlice U hmb Ω 0)⁻¹‖ := by
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_)
        (Finset.le_sup' (fun i : Fin 2 ↦ ‖(blockSlice U hmb Ω i)⁻¹‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩))
      have hi0 : i = 0 := Fin.ext (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [hi0]
    have hsup1 : (Finset.univ.filter fun j : Fin 2 ↦ 1 ≤ j.1).sup'
          ⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
          (fun j ↦ ‖blockSlice U hmb Ω j‖) = ‖blockSlice U hmb Ω 1‖ := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_)
        (Finset.le_sup' (fun j : Fin 2 ↦ ‖blockSlice U hmb Ω j‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩))
      have hj1 : j = 1 := Fin.ext (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega)
      rw [hj1]
    have hsup2 : (Finset.univ.filter fun j : Fin 2 ↦ 1 ≤ j.1).sup'
          ⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
          (fun j ↦ ‖blockSlice U hmb Ω j‖ * ‖(blockSlice U hmb Ω j)⁻¹‖) =
        ‖blockSlice U hmb Ω 1‖ * ‖(blockSlice U hmb Ω 1)⁻¹‖ := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_)
        (Finset.le_sup' (fun j : Fin 2 ↦ ‖blockSlice U hmb Ω j‖ * ‖(blockSlice U hmb Ω j)⁻¹‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩))
      have hj1 : j = 1 := Fin.ext (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega)
      rw [hj1]
    have hfac_sq : blockConditionFactor U hmb 1 Ω ^ 2 =
        (b : ℝ) * ‖(blockSlice U hmb Ω 0)⁻¹‖ ^ 2 *
          ‖blockSlice U hmb Ω 1‖ ^ 4 * ‖(blockSlice U hmb Ω 1)⁻¹‖ ^ 2 := by
      rw [blockConditionFactor_eq_sup' (by decide : 1 ≤ 1) (by decide : 1 < 2) U hmb Ω,
        hsup0, hsup1, hsup2]
      have hdn : ((1 : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ) - (b : ℝ) * ((1 : ℕ) : ℝ) ^ 2 = (b : ℝ) := by
        push_cast; ring
      rw [hdn, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb_pos.le]
      ring
    have hnorm1_4 : (b : ℝ) ^ 2 / 16 ≤ ‖blockSlice U hmb Ω 1‖ ^ 4 := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (b : ℝ) / 2) h2 4
      refine le_trans ?_ hp
      rw [div_pow, show (Real.sqrt (b : ℝ)) ^ 4 = ((Real.sqrt (b : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hb_pos.le]
      norm_num
    have hgt_big : (b : ℝ) ^ 5 / 1600000000 < blockConditionFactor U hmb 1 Ω ^ 2 := by
      rw [hfac_sq]
      calc (b : ℝ) ^ 5 / 1600000000
          = (b : ℝ) * ((b : ℝ) / 10000) * ((b : ℝ) ^ 2 / 16) * ((b : ℝ) / 10000) := by ring
        _ < (b : ℝ) * ‖(blockSlice U hmb Ω 0)⁻¹‖ ^ 2 *
              ((b : ℝ) ^ 2 / 16) * ‖(blockSlice U hmb Ω 1)⁻¹‖ ^ 2 := by
            have hmul0 : (b : ℝ) * ((b : ℝ) / 10000) <
                (b : ℝ) * ‖(blockSlice U hmb Ω 0)⁻¹‖ ^ 2 :=
              mul_lt_mul_of_pos_left h0 hb_pos
            have hmul1 : (b : ℝ) * ((b : ℝ) / 10000) * ((b : ℝ) ^ 2 / 16) <
                (b : ℝ) * ‖(blockSlice U hmb Ω 0)⁻¹‖ ^ 2 * ((b : ℝ) ^ 2 / 16) :=
              mul_lt_mul_of_pos_right hmul0 (by positivity)
            exact mul_lt_mul hmul1 h1.le (by positivity) (by positivity)
        _ ≤ (b : ℝ) * ‖(blockSlice U hmb Ω 0)⁻¹‖ ^ 2 *
              ‖blockSlice U hmb Ω 1‖ ^ 4 * ‖(blockSlice U hmb Ω 1)⁻¹‖ ^ 2 := by
            gcongr
    have hpaper_le_big : 1875 * (b : ℝ) ^ 3 * Real.sqrt b ≤ (b : ℝ) ^ 5 / 1600000000 := by
      rw [hsqrt_b]; norm_num [b]
    have hbad : paperBound < blockConditionFactor U hmb 1 Ω ^ 2 :=
      hpaper_lt.trans (hpaper_le_big.trans_lt hgt_big)
    exact hbad.not_ge hΩ
  have hmeas_l2 : Measurable (fun G : Matrix (Fin b) (Fin b) ℝ ↦ ‖G‖) := by
    let L : Matrix (Fin b) (Fin b) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    have hcont : Continuous fun G : Matrix (Fin b) (Fin b) ℝ ↦ ‖L G‖ :=
      continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
    have heq : (fun G : Matrix (Fin b) (Fin b) ℝ ↦ ‖G‖) = fun G ↦ ‖L G‖ :=
      funext fun G ↦ Matrix.l2_opNorm_def G
    rw [heq]
    exact hcont.measurable
  have hE_inv_meas : MeasurableSet {G : Matrix (Fin b) (Fin b) ℝ | ‖G⁻¹‖ ^ 2 ≤ (b : ℝ) / 10000} :=
    measurableSet_le ((hmeas_l2.comp TauCeti.measurable_matrix_inv).pow_const 2) measurable_const
  have hE_norm_meas : MeasurableSet {G : Matrix (Fin b) (Fin b) ℝ | ‖G‖ < Real.sqrt b / 2} :=
    measurableSet_lt hmeas_l2 measurable_const
  have hE0_le : (stdGaussianMatrix (2 * b) b).real E0 ≤ 1 / 100 := by
    have hmp := measurePreserving_blockSlice_eval_stdGaussianMatrix hmb hU (0 : Fin 2)
    rw [Measure.real, hmp.measure_preimage hE_inv_meas.nullMeasurableSet, ← Measure.real]
    exact measureReal_l2OpNorm_inv_sq_le_stdGaussianMatrix_b40
  have hE1_le : (stdGaussianMatrix (2 * b) b).real E1 ≤ 1 / 100 := by
    have hmp := measurePreserving_blockSlice_eval_stdGaussianMatrix hmb hU (1 : Fin 2)
    rw [Measure.real, hmp.measure_preimage hE_inv_meas.nullMeasurableSet, ← Measure.real]
    exact measureReal_l2OpNorm_inv_sq_le_stdGaussianMatrix_b40
  have hE2_le : (stdGaussianMatrix (2 * b) b).real E2 ≤ 1 / 100 := by
    have hmp := measurePreserving_blockSlice_eval_stdGaussianMatrix hmb hU (1 : Fin 2)
    rw [Measure.real, hmp.measure_preimage hE_norm_meas.nullMeasurableSet, ← Measure.real]
    exact (measureReal_l2OpNorm_lt_half_sqrt_le (by norm_num [b] : 1 ≤ b)).trans (by norm_num [b])
  have hGood_le : (stdGaussianMatrix (2 * b) b).real Good ≤ 3 / 100 := by
    calc (stdGaussianMatrix (2 * b) b).real Good
        ≤ (stdGaussianMatrix (2 * b) b).real (E0 ∪ E1 ∪ E2) := measureReal_mono hsub
      _ ≤ (stdGaussianMatrix (2 * b) b).real (E0 ∪ E1) + (stdGaussianMatrix (2 * b) b).real E2 :=
          measureReal_union_le _ _
      _ ≤ (stdGaussianMatrix (2 * b) b).real E0 + (stdGaussianMatrix (2 * b) b).real E1 +
            (stdGaussianMatrix (2 * b) b).real E2 := by
          linarith [measureReal_union_le (μ := stdGaussianMatrix (2 * b) b) E0 E1]
      _ ≤ 1 / 100 + 1 / 100 + 1 / 100 := by linarith
      _ = 3 / 100 := by norm_num
  have hGood_lt : (stdGaussianMatrix (2 * b) b).real Good < 1 - 4 * (1 / 5) :=
    hGood_le.trans_lt (by norm_num)
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le ((measurable_blockConditionFactor U hmb 1).pow_const 2) measurable_const
  have hcompl := measureReal_add_measureReal_compl (μ := stdGaussianMatrix (2 * b) b) hGood_meas
  have hcompl_eq : Goodᶜ = {Ω : Matrix (Fin (2 * b)) (Fin b) ℝ |
      paperBound < blockConditionFactor U hmb 1 Ω ^ 2} := by
    ext Ω
    simp [Good]
  have huniv : (stdGaussianMatrix (2 * b) b).real Set.univ = 1 := by simp [Measure.real]
  rw [hcompl_eq, huniv] at hcompl
  exact ⟨by linarith, hGood_lt⟩

end LowerTailAndCounterexample

end Papers.arxiv_2507_10144

