module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.OneDimMeasureAndOrthog
public import Papers.arxiv_2501_05853.StieltjesFullTheory

import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Ring

/-!
# Orthogonal-Polynomial Quadrature Sandwich on the Negative Real Axis

This module proves the upper and lower Stieltjes quadrature bounds on `(-∞, 0)` comparing any
Borel moment measure `σ` on `ℝ≥0` to the even and odd continued-fraction convergents.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `evenConvergentNeg_le_integral_inv_add`, `integral_inv_add_le_oddConvergentNeg`:
  finite-order quadrature sandwich `evenConvergentNeg ≤ ∫ (t + x)⁻¹ dσ ≤ oddConvergentNeg`.
* `evenConvergentInfNeg_le_integral_inv_add`, `integral_inv_add_le_oddConvergentInfNeg`:
  limiting quadrature sandwich `evenConvergentInfNeg ≤ ∫ (t + x)⁻¹ dσ ≤ oddConvergentInfNeg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal NNReal OnePoint

/-! ### 1. Orthogonal-Polynomial Quadrature Sandwich on `(-∞, 0)` -/

section QuadratureSandwich

/-- **Lower quadrature bound on `(-∞, 0)`**: for any `IsPosDefStieltjesSeq s`, any Borel
measure `σ` on `ℝ≥0` matching moments up to `2N - 1`, `N ≥ 1`, and `x > 0`,
`evenConvergentNeg (posDefAtomM s) (posDefAtomL s) x N ≤ ∫ (t + x)⁻¹ ∂σ`. -/
theorem evenConvergentNeg_le_integral_inv_add {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    {σ : Measure ℝ≥0} [IsFiniteMeasure σ] {N : ℕ} (hN : 1 ≤ N)
    (hmom : HasMomentsUpTo1D σ s (2 * N - 1)) {x : ℝ} (hx : 0 < x) :
    evenConvergentNeg (posDefAtomM s) (posDefAtomL s) x N ≤
      ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ := by
  let mConst := posDefAtomM s
  let lConst := posDefAtomL s
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  let P := stieltjesPPlus m l (2 * N)
  let Q := stieltjesQPlus m l (2 * N)
  have hpos := posDefAtoms_pos hs
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  obtain ⟨hPdeg_raw, _, _⟩ := (stieltjesPlus_const_natDegree hml).1 N
  have hPdeg : P.natDegree = N := hPdeg_raw
  have hPpos : 0 < P.eval (-x) := (stieltjesPPlus_eval_neg_pos hpos hx).1 N
  let ℱ := nontangentialFilter (Real.pi / 4)
  have hpi0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := tendsto_norm_nontangentialFilter (Real.pi / 4)
  have hF_asymp : HasInvPowerAsymptotic ℱ id s (2 * N - 1)
      (fun z ↦ Polynomial.aeval z Q / Polynomial.aeval z P) := by
    have hspec := posDef_sFrac_stepSpecs hs N
    have hev := (hasInvPowerAsymptotic_evenSFraction_spec hw hN s (fun _ ↦ 1) (fun _ ↦ 0)
      hspec.1 hspec.2).2 (fun _ ↦ (0 : ℂ)) (isLittleO_zero _ _)
    have hsum_eq : ∑ j ∈ Finset.range N, ((1 : ℕ) + 0) = N := by simp
    rw [hsum_eq] at hev
    have hcongr_m : sFracAtomMOf (fun _ ↦ 1) (fun _ ↦ 0) s = m :=
      funext (sFracAtomMOf_posDef s)
    have hcongr_l : sFracAtomLOf (fun _ ↦ 1) (fun _ ↦ 0) s = l :=
      funext (sFracAtomLOf_posDef hs)
    rw [hcongr_m, hcongr_l] at hev
    have hev_rat : ∀ᶠ z in ℱ,
        ((evenSFraction m l N z ((0 : ℂ) : OnePoint ℂ)).elim 0 id) =
          Polynomial.aeval z Q / Polynomial.aeval z P := by
      have hp_ne : ∀ᶠ z in ℱ, Polynomial.aeval z P ≠ 0 := by
        filter_upwards [eventually_mem_nontangentialSector (Real.pi / 4)] with z hz
        have hzim : 0 < z.im := im_pos_of_mem_nontangentialSector hpi0 hz
        have hW := resolventMatrix_const_maps_to_openUHP_disc hpos hzim (by omega : 1 ≤ 2 * N)
          (Or.inr (Or.inr ⟨by omega, rfl⟩))
        obtain ⟨ζ, hζ, _⟩ := hW
        rw [resolventMatrix_even m l hN z] at hζ
        intro h0
        rw [mobiusAct_coe_of_eq_zero (by simpa [P] using h0)] at hζ
        exact OnePoint.infty_ne_coe ζ hζ
      filter_upwards [hp_ne] with z hzp
      rw [evenSFraction_eq_mobiusAct_resolventMatrix m l hN, resolventMatrix_even m l hN,
        mobiusAct_coe_eq_div (by simpa [P] using hzp)]
      simp [P, Q]
    exact hev.2.eventuallyEq hev_rat
  obtain ⟨hQ_id, horth⟩ :=
    rational_invPowerAsymptotic_identities (hPdeg ▸ hN) (by omega) hF_asymp
  let R := polyDivDiff P (-x)
  have hR_deg : R.natDegree ≤ N - 1 := (natDegree_polyDivDiff_le P (-x)).trans (by rw [hPdeg])
  have hQ_neg : Q.eval (-x) = -∫ t : ℝ≥0, R.eval (t : ℝ) ∂σ :=
    hQ_id σ (hmom.mono (by omega)) (-x)
  have hPR_int0 : ∫ t : ℝ≥0, R.eval (t : ℝ) * P.eval (t : ℝ) ∂σ = 0 :=
    integral_mul_eq_zero_of_orthog hmom (by rw [hPdeg]; omega) (horth (by omega))
  have hinv_int : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ) + x)⁻¹) σ := by
    refine (integrable_const x⁻¹).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · exact ((NNReal.continuous_coe.add continuous_const).inv₀ fun t ↦ by
        change (t : ℝ) + x ≠ 0; linarith [t.coe_nonneg]).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [t.coe_nonneg]))]
      exact inv_anti₀ hx (by linarith [t.coe_nonneg])
  have hR_int : Integrable (fun t : ℝ≥0 ↦ R.eval (t : ℝ)) σ :=
    (integrable_poly_eval R (hmom.mono (hR_deg.trans (by omega)))).1
  have hRP_int : Integrable (fun t : ℝ≥0 ↦ R.eval (t : ℝ) * P.eval (t : ℝ)) σ := by
    refine (integrable_poly_eval (R * P) (hmom.mono ?_)).1.congr ?_
    · exact Polynomial.natDegree_mul_le.trans (by rw [hPdeg]; omega)
    · exact Eventually.of_forall fun t ↦ by simp
  have hRPR_int : Integrable
      (fun t : ℝ≥0 ↦ R.eval (t : ℝ) * P.eval (t : ℝ) + P.eval (-x) * R.eval (t : ℝ)) σ :=
    hRP_int.add (hR_int.const_mul _)
  have hident : ∀ t : ℝ≥0,
      (P.eval (t : ℝ)) ^ 2 / ((t : ℝ) + x) =
        (P.eval (-x)) ^ 2 * ((t : ℝ) + x)⁻¹ +
          (R.eval (t : ℝ) * P.eval (t : ℝ) + P.eval (-x) * R.eval (t : ℝ)) := fun t ↦ by
    have htx : (t : ℝ) + x ≠ 0 := by linarith [t.coe_nonneg]
    have hdiff : ((t : ℝ) + x) * R.eval (t : ℝ) = P.eval (t : ℝ) - P.eval (-x) := by
      simpa [sub_neg_eq_add] using eval_polyDivDiff_mul P (-x) (t : ℝ)
    field_simp [htx]
    linear_combination (P.eval (t : ℝ) + P.eval (-x)) * hdiff.symm
  have hnonneg : 0 ≤ ∫ t : ℝ≥0, ((P.eval (-x)) ^ 2 * ((t : ℝ) + x)⁻¹ +
      (R.eval (t : ℝ) * P.eval (t : ℝ) + P.eval (-x) * R.eval (t : ℝ))) ∂σ := by
    refine integral_nonneg fun t ↦ ?_
    rw [← hident t]
    exact div_nonneg (sq_nonneg _) (by linarith [t.coe_nonneg])
  rw [integral_add (hinv_int.const_mul _) hRPR_int,
    integral_add hRP_int (hR_int.const_mul _), integral_const_mul, integral_const_mul,
    hPR_int0, zero_add] at hnonneg
  have hQ_eq : P.eval (-x) * ∫ t : ℝ≥0, R.eval (t : ℝ) ∂σ = -P.eval (-x) * Q.eval (-x) := by
    rw [hQ_neg]; ring
  rw [hQ_eq] at hnonneg
  have hev_eq : evenConvergentNeg (posDefAtomM s) (posDefAtomL s) x N =
      Q.eval (-x) / P.eval (-x) := by
    simp [evenConvergentNeg_def, Q, P, m, l, mConst, lConst]
  rw [hev_eq, div_le_iff₀ hPpos]
  nlinarith

/-- **Upper quadrature bound on `(-∞, 0)`**: for any `IsPosDefStieltjesSeq s`, any Borel
measure `σ` on `ℝ≥0` matching moments up to `2N - 2`, `N ≥ 1`, and `x > 0`,
`∫ (t + x)⁻¹ ∂σ ≤ oddConvergentNeg (posDefAtomM s) (posDefAtomL s) x N`. -/
theorem integral_inv_add_le_oddConvergentNeg {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    {σ : Measure ℝ≥0} [IsFiniteMeasure σ] {N : ℕ} (hN : 1 ≤ N)
    (hmom : HasMomentsUpTo1D σ s (2 * N - 2)) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ ≤
      oddConvergentNeg (posDefAtomM s) (posDefAtomL s) x N := by
  let mConst := posDefAtomM s
  let lConst := posDefAtomL s
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  have hpos := posDefAtoms_pos hs
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hinv_int : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ) + x)⁻¹) σ := by
      refine (integrable_const x⁻¹).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · exact ((NNReal.continuous_coe.add continuous_const).inv₀ fun t ↦ by
          change (t : ℝ) + x ≠ 0; linarith [t.coe_nonneg]).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [t.coe_nonneg]))]
        exact inv_anti₀ hx (by linarith [t.coe_nonneg])
    have hle : ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ ≤ ∫ _ : ℝ≥0, x⁻¹ ∂σ :=
      integral_mono hinv_int (integrable_const x⁻¹)
        fun t ↦ inv_anti₀ hx (by linarith [t.coe_nonneg])
    have h0 : ∫ _ : ℝ≥0, (1 : ℝ) ∂σ = s 0 := by
      simpa using (hasMomentsUpTo1D_iff.mp hmom 0 (by omega)).2
    have hconst : ∫ _ : ℝ≥0, x⁻¹ ∂σ = x⁻¹ * s 0 := by
      rw [show (fun _ : ℝ≥0 ↦ x⁻¹) = fun _ ↦ x⁻¹ * (1 : ℝ) by ext; ring, integral_const_mul, h0]
    have hodd1 : oddConvergentNeg mConst lConst x 1 = x⁻¹ * s 0 := by
      have hm1 : mConst 1 = (s 0)⁻¹ := by simp [mConst]
      rw [oddConvergentNeg_def, show 2 * 1 - 1 = 1 by rfl, stieltjesQPlus_one, stieltjesPPlus_one]
      simp [hm1]
    linarith [hle, hconst, hodd1]
  · let P := stieltjesPPlus m l (2 * N - 1)
    let Q := stieltjesQPlus m l (2 * N - 1)
    obtain ⟨hPdeg_raw, hPne_raw, _⟩ := (stieltjesPlus_const_natDegree hml).2 N hN
    have hPdeg : P.natDegree = N := hPdeg_raw
    have hPne : P ≠ 0 := hPne_raw
    have hPpos : 0 < P.eval (-x) := (stieltjesPPlus_eval_neg_pos hpos hx).2 N hN
    have hP0 : P.eval 0 = 0 := by
      have hidx : 2 * N - 1 = 2 * (N - 1) + 1 := by omega
      rw [show P = stieltjesPPlus m l (2 * (N - 1) + 1) by simp [P, hidx]]
      exact stieltjesPPlus_odd_eval_zero m l (N - 1)
    have hXdvd : Polynomial.X ∣ P :=
      Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero, hP0])
    obtain ⟨U, hPU⟩ := hXdvd
    have hU_ne : U ≠ 0 := fun hU0 ↦ hPne (by rw [hPU, hU0, mul_zero])
    have hU_deg : U.natDegree = N - 1 := by
      have h1 := congrArg Polynomial.natDegree hPU
      rw [Polynomial.natDegree_X_mul hU_ne, hPdeg] at h1; omega
    have hU_neg : U.eval (-x) < 0 := by
      have hev : P.eval (-x) = -x * U.eval (-x) := by
        simpa using congrArg (Polynomial.eval (-x)) hPU
      nlinarith
    let ℱ := nontangentialFilter (Real.pi / 4)
    have hpi0 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := tendsto_norm_nontangentialFilter (Real.pi / 4)
    have hF_asymp : HasInvPowerAsymptotic ℱ id s (2 * N - 2)
        (fun z ↦ Polynomial.aeval z Q / Polynomial.aeval z P) := by
      have hspec := posDef_sFrac_stepSpecs hs N
      have hodd := (hasInvPowerAsymptotic_oddSFraction_spec hw hN s (fun _ ↦ 1) (fun _ ↦ 0)
        hspec.1 fun j hj ↦ hspec.2 j (by omega)).2 (fun _ ↦ ∞)
        (hasInvLittleO_iff.mpr ⟨fun _ ↦ (0 : ℂ),
          Eventually.of_forall fun _ ↦ onePointInv_zero.symm, isLittleO_zero _ _⟩)
      have hsum_eq : ∑ j ∈ Finset.range N, (1 : ℕ) + ∑ j ∈ Finset.range (N - 1), (0 : ℕ) = N := by
        simp
      rw [hsum_eq] at hodd
      have hcongr_m : sFracAtomMOf (fun _ ↦ 1) (fun _ ↦ 0) s = m :=
        funext (sFracAtomMOf_posDef s)
      have hcongr_l : sFracAtomLOf (fun _ ↦ 1) (fun _ ↦ 0) s = l :=
        funext (sFracAtomLOf_posDef hs)
      rw [hcongr_m, hcongr_l] at hodd
      have hev_rat : ∀ᶠ z in ℱ,
          ((oddSFraction m l N z ∞).elim 0 id) = Polynomial.aeval z Q / Polynomial.aeval z P := by
        have hp_ne : ∀ᶠ z in ℱ, Polynomial.aeval z P ≠ 0 := by
          filter_upwards [eventually_mem_nontangentialSector (Real.pi / 4)] with z hz
          have hzim : 0 < z.im := im_pos_of_mem_nontangentialSector hpi0 hz
          have hW := resolventMatrix_const_maps_to_openUHP_disc hpos hzim (by omega : 1 ≤ 2 * N - 1)
            (Or.inr (Or.inl rfl))
          obtain ⟨ζ, hζ, _⟩ := hW
          rw [resolventMatrix_odd m l hN z] at hζ
          intro h0
          rw [mobiusAct_infty_of_eq_zero (by simpa [P] using h0)] at hζ
          exact OnePoint.infty_ne_coe ζ hζ
        filter_upwards [hp_ne] with z hzp
        rw [oddSFraction_eq_mobiusAct_resolventMatrix m l hN, resolventMatrix_odd m l hN,
          mobiusAct_infty_eq_div (by simpa [P] using hzp)]
        simp [P, Q]
      exact hodd.2.eventuallyEq hev_rat
    obtain ⟨hQ_id, horth⟩ :=
      rational_invPowerAsymptotic_identities (hPdeg ▸ hN) (by omega) hF_asymp
    let R_U := polyDivDiff U (-x)
    let R_P := polyDivDiff P (-x)
    have hRU_deg : R_U.natDegree ≤ N - 2 := (natDegree_polyDivDiff_le U (-x)).trans (by omega)
    have hRP_deg : R_P.natDegree ≤ N - 1 := (natDegree_polyDivDiff_le P (-x)).trans (by rw [hPdeg])
    have hQ_neg : Q.eval (-x) = -∫ t : ℝ≥0, R_P.eval (t : ℝ) ∂σ :=
      hQ_id σ (hmom.mono (by omega)) (-x)
    have hPR_int0 : ∫ t : ℝ≥0, R_U.eval (t : ℝ) * P.eval (t : ℝ) ∂σ = 0 :=
      integral_mul_eq_zero_of_orthog hmom (by rw [hPdeg]; omega) (horth (by omega))
    have hinv_int : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ) + x)⁻¹) σ := by
      refine (integrable_const x⁻¹).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · exact ((NNReal.continuous_coe.add continuous_const).inv₀ fun t ↦ by
          change (t : ℝ) + x ≠ 0; linarith [t.coe_nonneg]).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [t.coe_nonneg]))]
        exact inv_anti₀ hx (by linarith [t.coe_nonneg])
    have hRP_int : Integrable (fun t : ℝ≥0 ↦ R_P.eval (t : ℝ)) σ :=
      (integrable_poly_eval R_P (hmom.mono (hRP_deg.trans (by omega)))).1
    have hRUP_int : Integrable (fun t : ℝ≥0 ↦ R_U.eval (t : ℝ) * P.eval (t : ℝ)) σ := by
      refine (integrable_poly_eval (R_U * P) (hmom.mono ?_)).1.congr ?_
      · exact Polynomial.natDegree_mul_le.trans (by rw [hPdeg]; omega)
      · exact Eventually.of_forall fun t ↦ by simp
    have hRUP_R_int : Integrable (fun t : ℝ≥0 ↦
        R_U.eval (t : ℝ) * P.eval (t : ℝ) + U.eval (-x) * R_P.eval (t : ℝ)) σ :=
      hRUP_int.add (hRP_int.const_mul _)
    have hident : ∀ t : ℝ≥0,
        (t : ℝ) * (U.eval (t : ℝ)) ^ 2 / ((t : ℝ) + x) =
          -(x * (U.eval (-x)) ^ 2) * ((t : ℝ) + x)⁻¹ +
            (R_U.eval (t : ℝ) * P.eval (t : ℝ) + U.eval (-x) * R_P.eval (t : ℝ)) := fun t ↦ by
      have htx : (t : ℝ) + x ≠ 0 := by linarith [t.coe_nonneg]
      have hdU : ((t : ℝ) + x) * R_U.eval (t : ℝ) = U.eval (t : ℝ) - U.eval (-x) := by
        simpa [sub_neg_eq_add] using eval_polyDivDiff_mul U (-x) (t : ℝ)
      have hdP : ((t : ℝ) + x) * R_P.eval (t : ℝ) = P.eval (t : ℝ) - P.eval (-x) := by
        simpa [sub_neg_eq_add] using eval_polyDivDiff_mul P (-x) (t : ℝ)
      have hPt : P.eval (t : ℝ) = (t : ℝ) * U.eval (t : ℝ) := by
        simpa using congrArg (Polynomial.eval (t : ℝ)) hPU
      have hPx : P.eval (-x) = -x * U.eval (-x) := by
        simpa using congrArg (Polynomial.eval (-x)) hPU
      field_simp [htx]
      linear_combination (P.eval (t : ℝ)) * hdU.symm + (U.eval (-x)) * hdP.symm +
        (U.eval (t : ℝ)) * hPt.symm - (U.eval (-x)) * hPx.symm
    have hnonneg : 0 ≤ ∫ t : ℝ≥0, (-(x * (U.eval (-x)) ^ 2) * ((t : ℝ) + x)⁻¹ +
        (R_U.eval (t : ℝ) * P.eval (t : ℝ) + U.eval (-x) * R_P.eval (t : ℝ))) ∂σ := by
      refine integral_nonneg fun t ↦ ?_
      rw [← hident t]
      exact div_nonneg (mul_nonneg t.coe_nonneg (sq_nonneg _)) (by linarith [t.coe_nonneg])
    rw [integral_add (hinv_int.const_mul _) hRUP_R_int,
      integral_add hRUP_int (hRP_int.const_mul _), integral_const_mul, integral_const_mul,
      hPR_int0, zero_add] at hnonneg
    have hU_eq : U.eval (-x) * ∫ t : ℝ≥0, R_P.eval (t : ℝ) ∂σ = -U.eval (-x) * Q.eval (-x) := by
      rw [hQ_neg]; ring
    rw [hU_eq] at hnonneg
    have hPx : P.eval (-x) = -x * U.eval (-x) := by
      simpa using congrArg (Polynomial.eval (-x)) hPU
    have hodd_eq : oddConvergentNeg (posDefAtomM s) (posDefAtomL s) x N =
        Q.eval (-x) / P.eval (-x) := by
      simp [oddConvergentNeg_def, Q, P, m, l, mConst, lConst]
    rw [hodd_eq, le_div_iff₀ hPpos, hPx]
    have h1 : x * (U.eval (-x)) ^ 2 * ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ ≤
        -U.eval (-x) * Q.eval (-x) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (neg_pos.mpr hU_neg).le)
    have hU0 : U.eval (-x) ≠ 0 := hU_neg.ne
    calc
      (∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ) * (-x * U.eval (-x)) =
          (-U.eval (-x))⁻¹ * (x * (U.eval (-x)) ^ 2 * ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ) := by
        field_simp [hU0]
      _ ≤ (-U.eval (-x))⁻¹ * (-U.eval (-x) * Q.eval (-x)) := h2
      _ = Q.eval (-x) := by field_simp [hU0]

/-- **Full-problem lower convergent limit bound on `(-∞, 0)`**: for any `IsPosDefStieltjesSeq s`
and full moment measure `σ`, `evenConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x ≤
∫ (t + x)⁻¹ ∂σ` for every `x > 0`. -/
theorem evenConvergentInfNeg_le_integral_inv_add {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    {σ : Measure ℝ≥0} [IsFiniteMeasure σ] (hmom : HasFullMoments1D σ s) {x : ℝ} (hx : 0 < x) :
    evenConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x ≤
      ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ := by
  refine le_of_tendsto (tendsto_evenConvergentNeg (posDefAtoms_pos hs) hx) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact evenConvergentNeg_le_integral_inv_add hs hN
    (hasMomentsUpTo1D_iff.mpr fun j _ ↦ hasFullMoments1D_iff.mp hmom j) hx

/-- **Full-problem upper convergent limit bound on `(-∞, 0)`**: for any `IsPosDefStieltjesSeq s`
and full moment measure `σ`, `∫ (t + x)⁻¹ ∂σ ≤ oddConvergentInfNeg (posDefAtomM s)
(posDefAtomL s) x` for every `x > 0`. -/
theorem integral_inv_add_le_oddConvergentInfNeg {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    {σ : Measure ℝ≥0} [IsFiniteMeasure σ] (hmom : HasFullMoments1D σ s) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ ≤
      oddConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x := by
  refine ge_of_tendsto (tendsto_oddConvergentNeg (posDefAtoms_pos hs) hx) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact integral_inv_add_le_oddConvergentNeg hs hN
    (hasMomentsUpTo1D_iff.mpr fun j _ ↦ hasFullMoments1D_iff.mp hmom j) hx

end QuadratureSandwich

end Papers.arxiv_2501_05853

end
end
