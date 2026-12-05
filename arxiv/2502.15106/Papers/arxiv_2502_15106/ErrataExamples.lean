/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2502_15106.Defs
public import Papers.arxiv_2502_15106.ModelExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2502_15106.Nonlinearity
import Papers.arxiv_2502_15106.SobolevTools

/-!
# Higher-Order Boussinesq System: Example (c) Counterexamples

Genuine-carrier counterexamples on `EnergySpace = H²(ℝ) × H²(ℝ)` documenting the printed
homogeneity and omitted-hypothesis discrepancies in Section 2 Example (c) (`line 401` of
`5-KdV-existence-numerics-R2.tex`, `arXiv:2502.15106`), complementing `Errata.lean` and the
repaired formulation `F_exC_satisfies_assumptions` in `ModelExamples.lean`.

## Main declarations

* `Papers.arxiv_2502_15106.erratum_example_c_deg_one_plus_p`: failure of assumptions (a) and
  (b) for the printed `(p + 1)`/`(q + 1)`-homogeneous Example (c) in line 401.
* `Papers.arxiv_2502_15106.erratum_example_c_deg_two_plus_p_neg_F3`,
  `Papers.arxiv_2502_15106.erratum_example_c_deg_two_plus_p_nonpos`: counterexamples under
  `(p + 2)`/`(q + 2)` homogeneity showing that omitting `0 ≤ F₃` can violate assumption (a) and
  omitting positivity of `F₃` or nonnegative `F₂` can violate assumption (c) (repaired in
  `F_exC_satisfies_assumptions` and witnessed by `example_c_nonvacuity_witness`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace

namespace Papers.arxiv_2502_15106

private def coordR4 (i : Fin 4) : R4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma coordR4_apply (i : Fin 4) (v : R4) : coordR4 i v = v i := rfl

private def coordR2 (i : Fin 2) : R2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma integrable_rpow_four_realLineGaussianH2 :
    Integrable (fun x ↦ (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4) volume := by
  refine (integrable_norm_jet1_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (energyMk TauCeti.realLineGaussianH2 0)).mono'
    ((Lp.aestronglyMeasurable (h2ValueL TauCeti.realLineGaussianH2)).pow 4)
    (Eventually.of_forall fun x ↦ ?_)
  have hle : |h2ValueL TauCeti.realLineGaussianH2 x| ≤
      ‖jet1 (energyMk TauCeti.realLineGaussianH2 0) x‖ := by
    have hsq : |h2ValueL TauCeti.realLineGaussianH2 x| ^ 2 ≤
        ‖jet1 (energyMk TauCeti.realLineGaussianH2 0) x‖ ^ 2 := by
      rw [norm_sq_jet1, energyMk_fst, energyMk_snd, sq_abs]
      nlinarith [sq_nonneg (h2DerivL TauCeti.realLineGaussianH2 x),
        sq_nonneg (h2ValueL (0 : H2R) x), sq_nonneg (h2DerivL (0 : H2R) x)]
    nlinarith [norm_nonneg (jet1 (energyMk TauCeti.realLineGaussianH2 0) x),
      abs_nonneg (h2ValueL TauCeti.realLineGaussianH2 x)]
  rw [Real.norm_eq_abs, abs_pow, show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 4

private lemma integral_rpow_four_realLineGaussianH2_pos :
    0 < ∫ x, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 := by
  have hint : Integrable (fun x ↦ (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4) volume :=
    integrable_rpow_four_realLineGaussianH2
  have hset : ∫ x in Icc (0 : ℝ) 1, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 ≤
      ∫ x, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)
  set c₀ := Real.exp (-1) ^ 4
  have hc₀ : 0 < c₀ := pow_pos (Real.exp_pos _) 4
  have hlow : ∫ _ in Icc (0 : ℝ) 1, c₀ ≤
      ∫ x in Icc (0 : ℝ) 1, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 := by
    refine setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint.integrableOn ?_
    filter_upwards [ae_restrict_of_ae h2ValueL_realLineGaussianH2_ae,
      ae_restrict_mem measurableSet_Icc] with x hx hxI
    rw [hx]
    have hexp : Real.exp (-1) ≤ Real.exp (-x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hxI.1, hxI.2])
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 4
  have hvol : ∫ _ in Icc (0 : ℝ) 1, c₀ = c₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
      sub_zero, one_smul]
  linarith

/-- **Counterexample to Section 2 Example (c) (line 401)**: for `p = 1`, `q = 3` (`0 < p < q`),
`F₂(z₀, z₁) = z₀²` (`(p + 1)`-homogeneous), and `F₃(z₀, z₁) = z₀⁴` (`(q + 1)`-homogeneous, `C²`,
`F₃ ≥ 0`, `F₃(1, 0) > 0`), the potential `F(w₀, w₁, w₂, w₃) = w₀² + w₀⁴ + w₂² + w₂⁴` is `C²`,
vanishes at `0`, and satisfies condition `(c)` on `(e^{-x²}, 0)`, yet fails both condition `(a)`
(for every `p' > 0`) and condition `(b)` (for every `0 < q₁ ≤ q₂` and `C > 0`). -/
theorem erratum_example_c_deg_one_plus_p :
    let p : ℝ := 1
    let q : ℝ := 3
    let F₂ : R2 → ℝ := fun z ↦ z 0 ^ 2
    let F₃ : R2 → ℝ := fun z ↦ z 0 ^ 4
    let F : R4 → ℝ := F_exC F₂ F₃
    0 < p ∧ p < q ∧
      ContDiff ℝ 2 F₂ ∧ ContDiff ℝ 2 F₃ ∧
      (∀ (t : ℝ) (z : R2), 0 < t → F₂ (t • z) = t ^ (p + 1) * F₂ z) ∧
      (∀ (t : ℝ) (z : R2), 0 < t → F₃ (t • z) = t ^ (q + 1) * F₃ z) ∧
      (∀ z : R2, 0 ≤ F₃ z) ∧ (∃ z₀ : R2, 0 < F₃ z₀) ∧
      ContDiff ℝ 2 F ∧ F 0 = 0 ∧
      (∃ u : EnergySpace, 0 < K F u) ∧
      ¬ (∃ p' : ℝ, 0 < p' ∧ ∀ w : R4,
        (p' + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w) ∧
      ¬ (∃ q₁ q₂ C : ℝ, 0 < q₁ ∧ q₁ ≤ q₂ ∧ 0 < C ∧ ∀ w : R4,
        ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) := by
  intro p q F₂ F₃ F
  have hFeq : F = fun w : R4 ↦
      (coordR4 0 w) ^ 2 + (coordR4 0 w) ^ 4 + (coordR4 2 w) ^ 2 + (coordR4 2 w) ^ 4 := by
    ext w
    rw [show F w = F_exC F₂ F₃ w from rfl, F_exC_apply]
    simp only [F₂, F₃, coordR4_apply]
    rfl
  have hC2_F2 : ContDiff ℝ 2 F₂ := by
    have heq : F₂ = fun z : R2 ↦ (coordR2 0 z) ^ 2 := by ext z; rfl
    rw [heq]
    exact (coordR2 0).contDiff.pow 2
  have hC2_F3 : ContDiff ℝ 2 F₃ := by
    have heq : F₃ = fun z : R2 ↦ (coordR2 0 z) ^ 4 := by ext z; rfl
    rw [heq]
    exact (coordR2 0).contDiff.pow 4
  have hC2_F : ContDiff ℝ 2 F := by
    rw [hFeq]
    exact ((((coordR4 0).contDiff.pow 2).add ((coordR4 0).contDiff.pow 4)).add
      ((coordR4 2).contDiff.pow 2)).add ((coordR4 2).contDiff.pow 4)
  have hhom2 : ∀ (t : ℝ) (z : R2), 0 < t → F₂ (t • z) = t ^ (p + 1) * F₂ z := by
    intro t z _
    rw [show p + 1 = ((2 : ℕ) : ℝ) by norm_num [p], Real.rpow_natCast]
    dsimp only [F₂]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hhom3 : ∀ (t : ℝ) (z : R2), 0 < t → F₃ (t • z) = t ^ (q + 1) * F₃ z := by
    intro t z _
    rw [show q + 1 = ((4 : ℕ) : ℝ) by norm_num [q], Real.rpow_natCast]
    dsimp only [F₃]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hF3_nn : ∀ z : R2, 0 ≤ F₃ z := fun z ↦ by dsimp only [F₃]; positivity
  have hF3_pos : ∃ z₀ : R2, 0 < F₃ z₀ := by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    dsimp only [F₃]
    simp
  have hF0 : F 0 = 0 := by
    rw [hFeq]
    simp [coordR4_apply]
  have hKc : ∃ u : EnergySpace, 0 < K F u := by
    set φ := TauCeti.realLineGaussianH2
    let u : EnergySpace := energyMk φ 0
    refine ⟨u, ?_⟩
    rw [K_def]
    have hae : (fun x ↦ F (jet1 u x)) =ᵐ[volume]
        fun x ↦ h2ValueL φ x ^ 2 + h2ValueL φ x ^ 4 := by
      filter_upwards [Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x hz
      rw [hFeq]
      dsimp only [u]
      rw [coordR4_apply, coordR4_apply, jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd,
        map_zero, hz]
      simp only [Pi.zero_apply]
      ring
    have hint2 : Integrable (fun x ↦ h2ValueL φ x ^ 2) volume :=
      (L2.integrable_inner (𝕜 := ℝ) (μ := volume) (h2ValueL φ) (h2ValueL φ)).congr
        (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])
    have hint4 : Integrable (fun x ↦ h2ValueL φ x ^ 4) volume :=
      integrable_rpow_four_realLineGaussianH2
    rw [integral_congr_ae hae, integral_add hint2 hint4]
    have hnn2 : 0 ≤ ∫ x, h2ValueL φ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    linarith [integral_rpow_four_realLineGaussianH2_pos]
  have hfderiv_F : ∀ w : R4, HasFDerivAt F
      ((2 * w 0 + 4 * w 0 ^ 3) • coordR4 0 + (2 * w 2 + 4 * w 2 ^ 3) • coordR4 2) w := by
    intro w
    rw [hFeq]
    have h02 := ((coordR4 0).hasFDerivAt (x := w)).pow 2
    have h04 := ((coordR4 0).hasFDerivAt (x := w)).pow 4
    have h22 := ((coordR4 2).hasFDerivAt (x := w)).pow 2
    have h24 := ((coordR4 2).hasFDerivAt (x := w)).pow 4
    refine (((h02.add h04).add h22).add h24).congr_fderiv (by
      ext h
      simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]
      ring)
  have hrad_F : ∀ w : R4,
      radialDeriv F w = 2 * w 0 ^ 2 + 4 * w 0 ^ 4 + 2 * w 2 ^ 2 + 4 * w 2 ^ 4 := fun w ↦ by
    rw [radialDeriv_def, (hfderiv_F w).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]
    ring
  have hfderiv2_F : ∀ w : R4, HasFDerivAt (fderiv ℝ F)
      (((2 + 12 * w 0 ^ 2) • coordR4 0).smulRight (coordR4 0) +
        ((2 + 12 * w 2 ^ 2) • coordR4 2).smulRight (coordR4 2)) w := by
    intro w
    have heq : fderiv ℝ F = fun y : R4 ↦
        (2 * coordR4 0 y + 4 * coordR4 0 y ^ 3) • coordR4 0 +
          (2 * coordR4 2 y + 4 * coordR4 2 y ^ 3) • coordR4 2 :=
      funext fun y ↦ (hfderiv_F y).fderiv
    rw [heq]
    have h0 := (((coordR4 0).hasFDerivAt (x := w)).const_mul 2).add
      ((((coordR4 0).hasFDerivAt (x := w)).pow 3).const_mul 4)
    have h2 := (((coordR4 2).hasFDerivAt (x := w)).const_mul 2).add
      ((((coordR4 2).hasFDerivAt (x := w)).pow 3).const_mul 4)
    refine ((h0.smul_const (coordR4 0)).add (h2.smul_const (coordR4 2))).congr_fderiv (by
      ext h₁ h₂
      simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
      ring)
  have hnot_a : ¬ (∃ p' : ℝ, 0 < p' ∧ ∀ w : R4,
      (p' + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w) := by
    rintro ⟨p', hp', ha⟩
    set t : ℝ := Real.sqrt (p' / 8)
    have ht_sq : t ^ 2 = p' / 8 := Real.sq_sqrt (by linarith)
    set w : R4 := t • eR4 0
    have haw := ha w
    rw [radialDeriv_radialDeriv_eq hC2_F w, hrad_F w, (hfderiv2_F w).fderiv] at haw
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply] at haw
    have hw0 : w 0 = t := by
      dsimp only [w]
      simp [eR4_def]
    have hw2 : w 2 = 0 := by
      dsimp only [w]
      simp [eR4_def]
    rw [hw0, hw2] at haw
    have hpoly : (p' + 2) * (2 * t ^ 2 + 4 * t ^ 4 + 2 * 0 ^ 2 + 4 * 0 ^ 4) -
        (2 * t ^ 2 + 4 * t ^ 4 + 2 * 0 ^ 2 + 4 * 0 ^ 4 +
          ((2 + 12 * t ^ 2) * t * t + (2 + 12 * 0 ^ 2) * 0 * 0)) =
        2 * t ^ 2 * (p' - 4 * t ^ 2) + 4 * p' * t ^ 4 := by ring
    have hpos1 : 0 < 2 * t ^ 2 * (p' - 4 * t ^ 2) := by
      rw [ht_sq]
      nlinarith
    have hnn2 : 0 ≤ 4 * p' * t ^ 4 := by positivity
    linarith
  have hnot_b : ¬ (∃ q₁ q₂ C : ℝ, 0 < q₁ ∧ q₁ ≤ q₂ ∧ 0 < C ∧ ∀ w : R4,
      ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂)) := by
    rintro ⟨q₁, q₂, C, hq₁, hq₁₂, _, hb⟩
    have hb0 := hb 0
    have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
    rw [norm_zero, Real.zero_rpow hq₁.ne', Real.zero_rpow hq₂.ne', add_zero, mul_zero] at hb0
    have he0_norm : ‖eR4 0‖ = 1 := by
      have hsq : ‖eR4 0‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [eR4_def]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have he00 : eR4 0 0 = 1 := by simp [eR4_def]
    have he02 : eR4 0 2 = 0 := by simp [eR4_def]
    have heval : fderiv ℝ (fderiv ℝ F) 0 (eR4 0) (eR4 0) = 2 := by
      rw [(hfderiv2_F 0).fderiv]
      simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply,
        PiLp.zero_apply, he00, he02]
      norm_num
    have hbd := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) 0 (eR4 0)) (eR4 0)).trans
      (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) 0) (eR4 0)) (norm_nonneg _))
    rw [heval, he0_norm, mul_one, mul_one, Real.norm_of_nonneg (by norm_num)] at hbd
    linarith
  refine ⟨by norm_num, by norm_num, hC2_F2, hC2_F3, hhom2, hhom3, hF3_nn, hF3_pos,
    hC2_F, hF0, hKc, hnot_a, hnot_b⟩

/-- **Counterexample to Section 2 Example (c) (line 401) with `(p + 2)`/`(q + 2)` homogeneity
when `F₃ ≥ 0` is omitted**: for `p = 2`, `q = 4`, `F₂(z₀, z₁) = z₀⁴` (`(p + 2)`-homogeneous), and
`F₃(z₀, z₁) = -z₀⁶` (`(q + 2)`-homogeneous, `C²`), `F(w) = w₀⁴ - w₀⁶ + w₂⁴ - w₂⁶` is `C²`,
vanishes at `0`, and satisfies `(b)` and `(c)` (via small `t` scaling on `(e^{-x²}, 0)`), yet
violates `(a)` for every `p' > 0` (at `(1, 0, 0, 0)` when `0 < p' < 8`, and at `(1/2, 0, 0, 0)` when
`p' ≥ 8`). -/
theorem erratum_example_c_deg_two_plus_p_neg_F3 :
    let p : ℝ := 2
    let q : ℝ := 4
    let F₂ : R2 → ℝ := fun z ↦ z 0 ^ 4
    let F₃ : R2 → ℝ := fun z ↦ -(z 0 ^ 6)
    let F : R4 → ℝ := F_exC F₂ F₃
    0 < p ∧ p < q ∧
      ContDiff ℝ 2 F₂ ∧ ContDiff ℝ 2 F₃ ∧
      (∀ (t : ℝ) (z : R2), 0 < t → F₂ (t • z) = t ^ (p + 2) * F₂ z) ∧
      (∀ (t : ℝ) (z : R2), 0 < t → F₃ (t • z) = t ^ (q + 2) * F₃ z) ∧
      ContDiff ℝ 2 F ∧ F 0 = 0 ∧
      (∃ C > 0, ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ p + ‖w‖ ^ q)) ∧
      (∃ u : EnergySpace, 0 < K F u) ∧
      ¬ (∃ p' : ℝ, 0 < p' ∧ ∀ w : R4,
        (p' + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w) := by
  intro p q F₂ F₃ F
  have hFeq : F = fun w : R4 ↦
      (coordR4 0 w) ^ 4 - (coordR4 0 w) ^ 6 + (coordR4 2 w) ^ 4 - (coordR4 2 w) ^ 6 := by
    ext w
    rw [show F w = F_exC F₂ F₃ w from rfl, F_exC_apply]
    simp only [F₂, F₃, coordR4_apply]
    rfl
  have hC2_F2 : ContDiff ℝ 2 F₂ := by
    have heq : F₂ = fun z : R2 ↦ (coordR2 0 z) ^ 4 := by ext z; rfl
    rw [heq]; exact (coordR2 0).contDiff.pow 4
  have hC2_F3 : ContDiff ℝ 2 F₃ := by
    have heq : F₃ = fun z : R2 ↦ -((coordR2 0 z) ^ 6) := by ext z; rfl
    rw [heq]; exact ((coordR2 0).contDiff.pow 6).neg
  have hC2_F : ContDiff ℝ 2 F := by
    rw [hFeq]
    exact ((((coordR4 0).contDiff.pow 4).sub ((coordR4 0).contDiff.pow 6)).add
      ((coordR4 2).contDiff.pow 4)).sub ((coordR4 2).contDiff.pow 6)
  have hhom2 : ∀ (t : ℝ) (z : R2), 0 < t → F₂ (t • z) = t ^ (p + 2) * F₂ z := fun t z _ ↦ by
    rw [show p + 2 = ((4 : ℕ) : ℝ) by norm_num [p], Real.rpow_natCast]
    dsimp only [F₂]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hhom3 : ∀ (t : ℝ) (z : R2), 0 < t → F₃ (t • z) = t ^ (q + 2) * F₃ z := fun t z _ ↦ by
    rw [show q + 2 = ((6 : ℕ) : ℝ) by norm_num [q], Real.rpow_natCast]
    dsimp only [F₃]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hF0 : F 0 = 0 := by rw [hFeq]; simp [coordR4_apply]
  have hfderiv_F : ∀ w : R4, HasFDerivAt F
      ((4 * w 0 ^ 3 - 6 * w 0 ^ 5) • coordR4 0 + (4 * w 2 ^ 3 - 6 * w 2 ^ 5) • coordR4 2) w := by
    intro w
    rw [hFeq]
    have h04 := ((coordR4 0).hasFDerivAt (x := w)).pow 4
    have h06 := ((coordR4 0).hasFDerivAt (x := w)).pow 6
    have h24 := ((coordR4 2).hasFDerivAt (x := w)).pow 4
    have h26 := ((coordR4 2).hasFDerivAt (x := w)).pow 6
    refine (((h04.sub h06).add h24).sub h26).congr_fderiv (by
      ext h; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, coordR4_apply]; ring)
  have hrad_F : ∀ w : R4,
      radialDeriv F w = 4 * w 0 ^ 4 - 6 * w 0 ^ 6 + 4 * w 2 ^ 4 - 6 * w 2 ^ 6 := fun w ↦ by
    rw [radialDeriv_def, (hfderiv_F w).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]
    ring
  have hfderiv2_F : ∀ w : R4, HasFDerivAt (fderiv ℝ F)
      (((12 * w 0 ^ 2 - 30 * w 0 ^ 4) • coordR4 0).smulRight (coordR4 0) +
        ((12 * w 2 ^ 2 - 30 * w 2 ^ 4) • coordR4 2).smulRight (coordR4 2)) w := by
    intro w
    have heq : fderiv ℝ F = fun y : R4 ↦
        (4 * coordR4 0 y ^ 3 - 6 * coordR4 0 y ^ 5) • coordR4 0 +
          (4 * coordR4 2 y ^ 3 - 6 * coordR4 2 y ^ 5) • coordR4 2 :=
      funext fun y ↦ (hfderiv_F y).fderiv
    rw [heq]
    have h0 := ((((coordR4 0).hasFDerivAt (x := w)).pow 3).const_mul 4).sub
      ((((coordR4 0).hasFDerivAt (x := w)).pow 5).const_mul 6)
    have h2 := ((((coordR4 2).hasFDerivAt (x := w)).pow 3).const_mul 4).sub
      ((((coordR4 2).hasFDerivAt (x := w)).pow 5).const_mul 6)
    refine ((h0.smul_const (coordR4 0)).add (h2.smul_const (coordR4 2))).congr_fderiv (by
      ext h₁ h₂
      simp only [add_apply, sub_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
      ring)
  have hFb : ∃ C > 0, ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ p + ‖w‖ ^ q) := by
    refine ⟨60, by norm_num, fun w ↦ ?_⟩
    rw [(hfderiv2_F w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply, Real.norm_eq_abs]
    have hc : ∀ (i : Fin 4) (v : R4), |v i| ≤ ‖v‖ := fun i v ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hpow2 : ∀ i : Fin 4, w i ^ 2 ≤ ‖w‖ ^ p := fun i ↦ by
      rw [show p = (2 : ℕ) by norm_num [p], Real.rpow_natCast, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hc i w)
    have hpow4 : ∀ i : Fin 4, w i ^ 4 ≤ ‖w‖ ^ q := fun i ↦ by
      rw [show q = (4 : ℕ) by norm_num [q], Real.rpow_natCast]
      have h1 : |w i| ^ 4 ≤ ‖w‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hc i w) 4
      have h2 : |w i| ^ 4 = w i ^ 4 := by
        calc |w i| ^ 4 = (|w i| ^ 2) ^ 2 := by ring
          _ = (w i ^ 2) ^ 2 := by rw [sq_abs]
          _ = w i ^ 4 := by ring
      linarith
    have hterm : ∀ i : Fin 4,
        |(12 * w i ^ 2 - 30 * w i ^ 4) * h₁ i * h₂ i| ≤
          30 * (‖w‖ ^ p + ‖w‖ ^ q) * ‖h₁‖ * ‖h₂‖ := fun i ↦ by
      have hcoeff : |12 * w i ^ 2 - 30 * w i ^ 4| ≤ 30 * (‖w‖ ^ p + ‖w‖ ^ q) := by
        have hnn1 : 0 ≤ 12 * w i ^ 2 := by positivity
        have hnn2 : 0 ≤ 30 * w i ^ 4 := by positivity
        calc |12 * w i ^ 2 - 30 * w i ^ 4|
            ≤ |12 * w i ^ 2| + |30 * w i ^ 4| := abs_sub _ _
          _ = 12 * w i ^ 2 + 30 * w i ^ 4 := by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
          _ ≤ 30 * (‖w‖ ^ p + ‖w‖ ^ q) := by linarith [hpow2 i, hpow4 i]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hcoeff (hc i h₁) (abs_nonneg _) (by positivity))
        (hc i h₂) (abs_nonneg _) (by positivity)
    have htri := abs_add_le
      ((12 * w 0 ^ 2 - 30 * w 0 ^ 4) * h₁ 0 * h₂ 0)
      ((12 * w 2 ^ 2 - 30 * w 2 ^ 4) * h₁ 2 * h₂ 2)
    have ht0 := hterm 0
    have ht2 := hterm 2
    linarith
  have hKc : ∃ u : EnergySpace, 0 < K F u := by
    set φ := TauCeti.realLineGaussianH2
    let u0 : EnergySpace := energyMk φ 0
    have hint4 : Integrable (fun x ↦ h2ValueL φ x ^ 4) volume :=
      integrable_rpow_four_realLineGaussianH2
    have hpos4 : 0 < ∫ x, h2ValueL φ x ^ 4 :=
      integral_rpow_four_realLineGaussianH2_pos
    have hint6 : Integrable (fun x ↦ h2ValueL φ x ^ 6) volume := by
      refine (integrable_norm_jet1_rpow (by norm_num : (0 : ℝ) ≤ 4) u0).mono'
        ((Lp.aestronglyMeasurable (h2ValueL φ)).pow 6) (Eventually.of_forall fun x ↦ ?_)
      have hle : |h2ValueL φ x| ≤ ‖jet1 u0 x‖ := by
        have hsq : |h2ValueL φ x| ^ 2 ≤ ‖jet1 u0 x‖ ^ 2 := by
          rw [norm_sq_jet1, energyMk_fst, energyMk_snd, sq_abs]
          nlinarith [sq_nonneg (h2DerivL φ x), sq_nonneg (h2ValueL (0 : H2R) x),
            sq_nonneg (h2DerivL (0 : H2R) x)]
        nlinarith [norm_nonneg (jet1 u0 x), abs_nonneg (h2ValueL φ x)]
      rw [Real.norm_eq_abs, abs_pow, show (4 : ℝ) + 2 = (6 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 6
    set I4 := ∫ x, h2ValueL φ x ^ 4
    set I6 := ∫ x, h2ValueL φ x ^ 6
    set t : ℝ := Real.sqrt (I4 / (2 * (|I6| + 1)))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hpos4 (by positivity))
    have ht_sq : t ^ 2 = I4 / (2 * (|I6| + 1)) :=
      Real.sq_sqrt (div_nonneg hpos4.le (by positivity))
    refine ⟨t • u0, ?_⟩
    rw [K_def]
    have hae : (fun x ↦ F (jet1 (t • u0) x)) =ᵐ[volume]
        fun x ↦ t ^ 4 * h2ValueL φ x ^ 4 - t ^ 6 * h2ValueL φ x ^ 6 := by
      filter_upwards [jet1_smul_ae t u0,
        Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x htx hz
      rw [hFeq, htx]
      simp only [coordR4_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [u0]
      rw [jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd, map_zero, hz]
      simp only [Pi.zero_apply]
      ring
    rw [integral_congr_ae hae, integral_sub (hint4.const_mul _) (hint6.const_mul _),
      integral_const_mul, integral_const_mul]
    have hle_abs : t ^ 2 * I6 ≤ t ^ 2 * |I6| :=
      mul_le_mul_of_nonneg_left (le_abs_self I6) (sq_nonneg t)
    have h6_bound : t ^ 2 * |I6| ≤ I4 / 2 := by
      rw [ht_sq]
      have h1 : I4 / (2 * (|I6| + 1)) * |I6| = (I4 / 2) * (|I6| / (|I6| + 1)) := by
        field_simp
      have h2 : |I6| / (|I6| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h3 : (I4 / 2) * (|I6| / (|I6| + 1)) ≤ I4 / 2 :=
        (mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq (mul_one _)
      linarith
    have hcoeff_pos : 0 < I4 - t ^ 2 * I6 := by linarith
    have hpow6 : t ^ 6 = t ^ 4 * t ^ 2 := by ring
    rw [hpow6]
    have hmul : 0 < t ^ 4 * (I4 - t ^ 2 * I6) := mul_pos (pow_pos ht_pos 4) hcoeff_pos
    linarith
  have hnot_a : ¬ (∃ p' : ℝ, 0 < p' ∧ ∀ w : R4,
      (p' + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w) := by
    rintro ⟨p', _, ha⟩
    have ha_at : ∀ t : ℝ, (p' + 2) * (4 * t ^ 4 - 6 * t ^ 6) ≤ 16 * t ^ 4 - 36 * t ^ 6 := by
      intro t
      have haw := ha (t • eR4 0)
      rw [radialDeriv_radialDeriv_eq hC2_F, hrad_F, (hfderiv2_F (t • eR4 0)).fderiv] at haw
      simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply] at haw
      have h0 : (t • eR4 0) 0 = t := by simp [eR4_def]
      have h2 : (t • eR4 0) 2 = 0 := by simp [eR4_def]
      rw [h0, h2] at haw
      linarith
    rcases lt_or_ge p' 8 with hp'8 | hp'8
    · have h1 := ha_at 1
      norm_num at h1
      linarith
    · have h1 := ha_at (1 / 2)
      norm_num at h1
      linarith
  exact ⟨by norm_num, by norm_num, hC2_F2, hC2_F3, hhom2, hhom3, hC2_F, hF0, hFb, hKc, hnot_a⟩

/-- **Counterexample to Section 2 Example (c) (line 401) with `(p + 2)`/`(q + 2)` homogeneity
and `0 ≤ F₃` when nontriviality/positivity is omitted**: for `p = 2`, `q = 4`,
`F₂(z₀, z₁) = -z₀⁴` (`(p + 2)`-homogeneous), and `F₃(z₀, z₁) = 0` (`(q + 2)`-homogeneous,
`0 ≤ F₃`), `F(w) = -w₀⁴ - w₂⁴` is `C²`, vanishes at `0`, and satisfies `(a)` and `(b)`, yet
violates `(c)` (`K F u ≤ 0` for every `u ∈ EnergySpace`). -/
theorem erratum_example_c_deg_two_plus_p_nonpos :
    let p : ℝ := 2
    let q : ℝ := 4
    let F₂ : R2 → ℝ := fun z ↦ -(z 0 ^ 4)
    let F₃ : R2 → ℝ := fun _ ↦ 0
    let F : R4 → ℝ := F_exC F₂ F₃
    0 < p ∧ p < q ∧
      ContDiff ℝ 2 F₂ ∧ ContDiff ℝ 2 F₃ ∧
      (∀ (t : ℝ) (z : R2), 0 < t → F₂ (t • z) = t ^ (p + 2) * F₂ z) ∧
      (∀ (t : ℝ) (z : R2), 0 < t → F₃ (t • z) = t ^ (q + 2) * F₃ z) ∧
      (∀ z : R2, 0 ≤ F₃ z) ∧
      ContDiff ℝ 2 F ∧ F 0 = 0 ∧
      (∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w) ∧
      (∃ C > 0, ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ p + ‖w‖ ^ q)) ∧
      ¬ (∃ u : EnergySpace, 0 < K F u) := by
  intro p q F₂ F₃ F
  have hFeq : F = fun w : R4 ↦ -((coordR4 0 w) ^ 4 + (coordR4 2 w) ^ 4) := by
    ext w
    rw [show F w = F_exC F₂ F₃ w from rfl, F_exC_apply]
    simp only [F₂, F₃, coordR4_apply]
    change -(![w 0, w 1] 0 ^ 4) + 0 + -(![w 2, w 3] 0 ^ 4) + 0 = -(w 0 ^ 4 + w 2 ^ 4)
    simp only [Matrix.cons_val_zero]
    ring
  have hC2_F2 : ContDiff ℝ 2 F₂ := by
    have heq : F₂ = fun z : R2 ↦ -((coordR2 0 z) ^ 4) := by ext z; rfl
    rw [heq]; exact ((coordR2 0).contDiff.pow 4).neg
  have hC2_F3 : ContDiff ℝ 2 F₃ := contDiff_const
  have hC2_F : ContDiff ℝ 2 F := by
    rw [hFeq]
    exact (((coordR4 0).contDiff.pow 4).add ((coordR4 2).contDiff.pow 4)).neg
  have hhom2 : ∀ (t : ℝ) (z : R2), 0 < t → F₂ (t • z) = t ^ (p + 2) * F₂ z := fun t z _ ↦ by
    rw [show p + 2 = ((4 : ℕ) : ℝ) by norm_num [p], Real.rpow_natCast]
    dsimp only [F₂]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hhom3 : ∀ (t : ℝ) (z : R2), 0 < t → F₃ (t • z) = t ^ (q + 2) * F₃ z := fun t z _ ↦ by
    simp [F₃]
  have hF3_nn : ∀ z : R2, 0 ≤ F₃ z := fun _ ↦ le_rfl
  have hF0 : F 0 = 0 := by rw [hFeq]; simp [coordR4_apply]
  have hfderiv_F : ∀ w : R4, HasFDerivAt F
      ((-4 * w 0 ^ 3) • coordR4 0 + (-4 * w 2 ^ 3) • coordR4 2) w := by
    intro w
    rw [hFeq]
    have h04 := ((coordR4 0).hasFDerivAt (x := w)).pow 4
    have h24 := ((coordR4 2).hasFDerivAt (x := w)).pow 4
    refine (h04.add h24).neg.congr_fderiv (by
      ext h; simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, coordR4_apply]; ring)
  have hrad_F : ∀ w : R4, radialDeriv F w = -4 * (w 0 ^ 4 + w 2 ^ 4) := fun w ↦ by
    rw [radialDeriv_def, (hfderiv_F w).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]
    ring
  have hfderiv2_F : ∀ w : R4, HasFDerivAt (fderiv ℝ F)
      (((-12 * w 0 ^ 2) • coordR4 0).smulRight (coordR4 0) +
        ((-12 * w 2 ^ 2) • coordR4 2).smulRight (coordR4 2)) w := by
    intro w
    have heq : fderiv ℝ F = fun y : R4 ↦
        (-4 * coordR4 0 y ^ 3) • coordR4 0 + (-4 * coordR4 2 y ^ 3) • coordR4 2 :=
      funext fun y ↦ (hfderiv_F y).fderiv
    rw [heq]
    have h0 := (((coordR4 0).hasFDerivAt (x := w)).pow 3).const_mul (-4 : ℝ)
    have h2 := (((coordR4 2).hasFDerivAt (x := w)).pow 3).const_mul (-4 : ℝ)
    refine ((h0.smul_const (coordR4 0)).add (h2.smul_const (coordR4 2))).congr_fderiv (by
      ext h₁ h₂
      simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]; ring)
  have hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w := by
    intro w
    rw [radialDeriv_radialDeriv_eq hC2_F w, hrad_F w, (hfderiv2_F w).fderiv]
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
    dsimp only [p]
    linarith [show ((-12 * w 0 ^ 2 * w 0) * w 0 + (-12 * w 2 ^ 2 * w 2) * w 2) =
      -12 * (w 0 ^ 4 + w 2 ^ 4) by ring]
  have hFb : ∃ C > 0, ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ p + ‖w‖ ^ q) := by
    refine ⟨24, by norm_num, fun w ↦ ?_⟩
    rw [(hfderiv2_F w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply, Real.norm_eq_abs]
    have hc : ∀ (i : Fin 4) (v : R4), |v i| ≤ ‖v‖ := fun i v ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hpow2 : ∀ i : Fin 4, w i ^ 2 ≤ ‖w‖ ^ p := fun i ↦ by
      rw [show p = (2 : ℕ) by norm_num [p], Real.rpow_natCast, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hc i w)
    have hpow_q : 0 ≤ ‖w‖ ^ q := Real.rpow_nonneg (norm_nonneg _) q
    have hterm : ∀ i : Fin 4,
        |-12 * w i ^ 2 * h₁ i * h₂ i| ≤ 12 * (‖w‖ ^ p + ‖w‖ ^ q) * ‖h₁‖ * ‖h₂‖ := fun i ↦ by
      have hnn12 : 0 ≤ 12 * w i ^ 2 := by positivity
      have habs : |-12 * w i ^ 2| = 12 * w i ^ 2 := by
        rw [show -12 * w i ^ 2 = -(12 * w i ^ 2) by ring, abs_neg, abs_of_nonneg hnn12]
      have hcoeff : |-12 * w i ^ 2| ≤ 12 * (‖w‖ ^ p + ‖w‖ ^ q) := by
        rw [habs]
        linarith [hpow2 i]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hcoeff (hc i h₁) (abs_nonneg _) (by positivity))
        (hc i h₂) (abs_nonneg _) (by positivity)
    have htri := abs_add_le (-12 * w 0 ^ 2 * h₁ 0 * h₂ 0) (-12 * w 2 ^ 2 * h₁ 2 * h₂ 2)
    have ht0 := hterm 0
    have ht2 := hterm 2
    linarith
  have hnot_c : ¬ (∃ u : EnergySpace, 0 < K F u) := by
    rintro ⟨u, hu⟩
    rw [K_def] at hu
    have hle : ∫ x, F (jet1 u x) ≤ 0 := by
      refine integral_nonpos fun x ↦ ?_
      rw [hFeq]
      simp only [coordR4_apply, Pi.zero_apply]
      have hnn : 0 ≤ (jet1 u x) 0 ^ 4 + (jet1 u x) 2 ^ 4 := by positivity
      linarith
    linarith
  exact ⟨by norm_num, by norm_num, hC2_F2, hC2_F3, hhom2, hhom3, hF3_nn, hC2_F, hF0,
    hFa, hFb, hnot_c⟩

end Papers.arxiv_2502_15106
