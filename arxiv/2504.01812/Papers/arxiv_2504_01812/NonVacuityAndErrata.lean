module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matěj Kuře, Adam Peichl, Jaroslav Bušek,
   Nejat Olgac, Tomáš Vyhlídal, "Non-collocated vibration absorption using delayed resonator for
   spectral and spacial tuning -- analysis and experimental validation", arXiv:2504.01812 (v1),
   https://arxiv.org/abs/2504.01812. Original paper copyright (c) 2024 by the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01812.CaseStudy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Constructive Intended-Domain Non-Vacuity and Source Discrepancy Witnesses

Provides a constructive intended-domain non-vacuity witness for
`MassSpringDamperChain.complete_vibration_suppression` together with explicit compiling
counterexamples for the three source discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- `nonVacuityChain`, `exists_physical_chain_complete_suppression`: proves that all hypotheses of
  `MassSpringDamperChain.complete_vibration_suppression` (`IsPhysical`, `absorberPos ≤ n`,
  `ω ≠ 0`, `det(D_R(iω)) ≠ 0`, `c_R(iω) ≠ 0`, branch membership, and `IsOverallStable`) hold
  jointly on a non-degenerate physical chain (`d = 1`, `ω = 1`, `k = 0`), yielding `x_1(t) = 0`
  for all `t : ℝ`.
- `erratum_tuning_formula_misprint`: counterexample showing the unnumbered misprint
  `p(jω) = e_aᵀ D_R(jω)⁻¹ b_f` vanishes on `experimentalCartChain` (`n = 0`), whereas the true
  reciprocal transfer `tuningValue 0 (2 * Real.pi * 4.2)` is nonzero.
- `counterexampleAbsorberChain`, `erratum_block_zero_requires_absorber_le_target`,
  `erratum_collocated_target_row`: counterexamples for Erratum 2 showing that omitting `p ≤ n`
  breaks the zero `(1, 3)` and `(3, 1)` blocks in `\eqref{eq:expR}` on a physical 3-mass chain,
  and that in the collocated boundary case `p = n` the `(2, 1)` block differs from `a_Rᵀ`.
- `erratum_prop1_singular_resonant_block`: witness on `experimentalCartChain` (`n = 0`, `4.20 Hz`)
  showing `det(A_R(iω; g, τ)) = 0` (`A_R` non-invertible) while Proposition 1 still holds on the
  invertible overall locus `det(R(iω; g, τ)) ≠ 0`.

## Source correspondence

Corresponds to `modal_main_Automatica.tex`:
- Section 3: `\eqref{eq:expR}` (Erratum 2), Proposition 1
  (`\label{prop:poles_resonating_to_zeros_overall}`, Erratum 3), unnumbered equation after
  `\eqref{eq:control_design:g_tau_jomega}` (Erratum 1), and non-vacuity of
  `complete_vibration_suppression`.
-/

@[expose] public section

namespace Papers.arxiv_2504_01812

open Complex Matrix
open scoped BigOperators

/-! ### 1. Constructive Joint Non-Vacuity Witness -/

/-- Explicit physical 1-DOF chain (`d = 1`, `absorberPos = 0`) witnessing joint satisfiability of
all hypotheses of `MassSpringDamperChain.complete_vibration_suppression` at `ω = 1`, `k = 0`. -/
noncomputable def nonVacuityChain : MassSpringDamperChain 1 where
  mAbs := 1
  kAbs := 1
  cAbs := 1 / 4
  mass := ![1]
  stiffness := ![1, 100000]
  damping := ![1, 100000]
  absorberPos := 0

private lemma nonVacuityChain_isPhysical : nonVacuityChain.IsPhysical := by
  refine ⟨by norm_num [nonVacuityChain], by norm_num [nonVacuityChain],
    by norm_num [nonVacuityChain], ?_, ?_, ?_⟩
  · intro i; fin_cases i; norm_num [nonVacuityChain]
  · intro j; fin_cases j <;> norm_num [nonVacuityChain]
  · intro j; fin_cases j <;> norm_num [nonVacuityChain]

private lemma nonVacuityChain_charDet_eq (s : ℂ) (g τ : ℝ) :
    (nonVacuityChain.charMatrix s g τ).det =
      (s ^ 2 + (1 / 4 : ℂ) * s + 1 - (g : ℂ) * Complex.exp (-s * (τ : ℂ))) *
        (s ^ 2 + 100001 * s + 100001) +
      s ^ 2 * ((1 / 4 : ℂ) * s + 1) := by
  rw [Matrix.det_fin_two]
  have h00 : nonVacuityChain.charMatrix s g τ 0 0 =
      s ^ 2 + (1 / 4 : ℂ) * s + 1 - (g : ℂ) * Complex.exp (-s * (τ : ℂ)) := by
    simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
      MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
      MassSpringDamperChain.controlVec_apply, chainCouplingMatrix_zero_zero, absorberVec_apply,
      nonVacuityChain]
    simp; ring
  have h01 : nonVacuityChain.charMatrix s g τ 0 1 = -((1 / 4 : ℂ) * s + 1) := by
    change nonVacuityChain.charMatrix s g τ 0 (0 : Fin 1).succ = -((1 / 4 : ℂ) * s + 1)
    simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
      MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
      MassSpringDamperChain.controlVec_apply, chainCouplingMatrix_zero_succ, absorberVec_apply,
      nonVacuityChain]
    simp; ring
  have h10 : nonVacuityChain.charMatrix s g τ 1 0 =
      -((1 / 4 : ℂ) * s + 1) + (g : ℂ) * Complex.exp (-s * (τ : ℂ)) := by
    change nonVacuityChain.charMatrix s g τ (0 : Fin 1).succ 0 =
      -((1 / 4 : ℂ) * s + 1) + (g : ℂ) * Complex.exp (-s * (τ : ℂ))
    simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
      MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
      MassSpringDamperChain.controlVec_apply, chainCouplingMatrix_succ_zero, absorberVec_apply,
      nonVacuityChain]
    simp; ring
  have h11 : nonVacuityChain.charMatrix s g τ 1 1 =
      s ^ 2 + (100001 + (1 / 4 : ℂ)) * s + 100002 := by
    change nonVacuityChain.charMatrix s g τ (0 : Fin 1).succ (0 : Fin 1).succ =
      s ^ 2 + (100001 + (1 / 4 : ℂ)) * s + 100002
    simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
      MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
      MassSpringDamperChain.controlVec_apply, chainCouplingMatrix_succ_succ, absorberVec_apply,
      nonVacuityChain]
    simp; ring
  rw [h00, h01, h10, h11]
  ring

private lemma nonVacuityChain_quad_bounds (s : ℂ) (hs : -(1 / 10000000 : ℝ) ≤ s.re) :
    (‖s‖ ^ 2 + 100000) < ‖s ^ 2 + 100001 * s + 100001‖ ∧
    (4 ≤ ‖s‖ ^ 2 → (1 / 2 : ℝ) * (‖s‖ ^ 2 + 1) < ‖s ^ 2 + (1 / 4 : ℂ) * s + 1‖) := by
  set x : ℝ := s.re
  set y : ℝ := s.im
  set u : ℝ := y ^ 2
  have hu : 0 ≤ u := sq_nonneg y
  have hnsq_s : ‖s‖ ^ 2 = x ^ 2 + u := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [x, y, u]; ring
  have h14re : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
  have h14im : ((1 / 4 : ℂ)).im = 0 := by norm_num
  constructor
  · rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), hnsq_s, Complex.sq_norm]
    have hnsq : Complex.normSq (s ^ 2 + 100001 * s + 100001) =
        (x ^ 2 - u + 100001 * x + 100001) ^ 2 + u * (2 * x + 100001) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, sq, Complex.re_ofNat, Complex.im_ofNat]
      dsimp only [x, y, u]; ring
    rw [hnsq]
    have hx_lo : -(1 / 10000000 : ℝ) ≤ x := hs
    nlinarith [sq_nonneg x, sq_nonneg u, mul_nonneg (sq_nonneg x) hu]
  · intro hbig
    rw [hnsq_s] at hbig ⊢
    rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), Complex.sq_norm]
    have hnsq : Complex.normSq (s ^ 2 + (1 / 4 : ℂ) * s + 1) =
        (x ^ 2 - u + (1 / 4) * x + 1) ^ 2 + u * (2 * x + 1 / 4) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, sq, Complex.one_re, Complex.one_im, h14re, h14im]
      dsimp only [x, y, u]; ring
    rw [hnsq]
    have hx_lo : -(1 / 10000000 : ℝ) ≤ x := hs
    have h2 : (x ^ 2 + u - 4) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_nonneg x, sq_nonneg u, mul_nonneg (sq_nonneg x) hu]

private lemma nonVacuityChain_f0_small {s : ℂ}
    (hs : (nonVacuityChain.charMatrix s (-1 / 4) (Real.pi / 2)).det = 0)
    (hlt : -(1 / 10000000 : ℝ) < s.re) :
    ‖s‖ ^ 2 < 4 ∧
      ‖s ^ 2 + (1 / 4 : ℂ) * s + 1 + (1 / 4 : ℂ) * Complex.exp (-s * (Real.pi / 2))‖ <
        1 / 15000 := by
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  set f0 : ℂ := s ^ 2 + (1 / 4 : ℂ) * s + 1 + (1 / 4 : ℂ) * Complex.exp (-s * (Real.pi / 2))
  set Q : ℂ := s ^ 2 + 100001 * s + 100001
  set B : ℂ := s ^ 2 * ((1 / 4 : ℂ) * s + 1)
  have hfQB : f0 * Q = -B := by
    rw [nonVacuityChain_charDet_eq] at hs
    have heq : (s ^ 2 + (1 / 4 : ℂ) * s + 1 - ((-1 / 4 : ℝ) : ℂ) *
        Complex.exp (-s * ((Real.pi / 2 : ℝ) : ℂ))) * (s ^ 2 + 100001 * s + 100001) +
        s ^ 2 * ((1 / 4 : ℂ) * s + 1) = f0 * Q + B := by
      dsimp only [f0, Q, B]; push_cast; ring
    rw [heq] at hs
    exact eq_neg_of_add_eq_zero_left hs
  obtain ⟨hQ_lo, hf_big⟩ := nonVacuityChain_quad_bounds s hlt.le
  have hexp_norm : ‖Complex.exp (-s * (Real.pi / 2))‖ ≤ 11 / 10 := by
    rw [Complex.norm_exp]
    have hre_exp : (-s * (Real.pi / 2)).re = -s.re * (Real.pi / 2) := by
      simp [Complex.mul_re]
    rw [hre_exp]
    have harg_le : -s.re * (Real.pi / 2) ≤ 1 / 100 := by nlinarith
    calc Real.exp (-s.re * (Real.pi / 2)) ≤ Real.exp (1 / 100) := Real.exp_le_exp.mpr harg_le
      _ ≤ (1 - (1 / 100 : ℝ))⁻¹ := by
          have h1 := Real.add_one_le_exp (-(1 / 100 : ℝ))
          rw [Real.exp_neg] at h1
          exact le_inv_of_le_inv₀ (by norm_num : (0 : ℝ) < 1 - 1 / 100) (by linarith)
      _ ≤ 11 / 10 := by norm_num
  have h14norm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hnorm_eq : ‖f0‖ * ‖Q‖ = ‖B‖ := by
    have h := congrArg norm hfQB
    rwa [norm_mul, norm_neg] at h
  have hs_small : ‖s‖ ^ 2 < 4 := by
    by_contra hge
    push Not at hge
    have hf1 := hf_big hge
    have htri : ‖s ^ 2 + (1 / 4 : ℂ) * s + 1‖ ≤
        ‖f0‖ + ‖(1 / 4 : ℂ) * Complex.exp (-s * (Real.pi / 2))‖ := by
      have heq : s ^ 2 + (1 / 4 : ℂ) * s + 1 =
          f0 - (1 / 4 : ℂ) * Complex.exp (-s * (Real.pi / 2)) := by dsimp [f0]; ring
      rw [heq]; exact norm_sub_le _ _
    rw [norm_mul, h14norm] at htri
    have hf_lo : (1 / 2 : ℝ) * ‖s‖ ^ 2 < ‖f0‖ := by linarith
    have hB_hi : ‖B‖ ≤ ‖s‖ ^ 2 * ((1 / 4 : ℝ) * ‖s‖ + 1) := by
      dsimp [B]
      rw [norm_mul, norm_pow]
      gcongr
      calc ‖(1 / 4 : ℂ) * s + 1‖ ≤ ‖(1 / 4 : ℂ) * s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖s‖ + 1 := by rw [norm_mul, h14norm, norm_one]
    have hs_ge2 : 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
    have hcub : ‖s‖ ^ 2 * ((1 / 4 : ℝ) * ‖s‖ + 1) ≤ (1 / 2 : ℝ) * ‖s‖ ^ 2 * (‖s‖ ^ 2 + 100000) := by
      nlinarith [sq_nonneg ‖s‖, mul_nonneg (sq_nonneg ‖s‖) (show (0 : ℝ) ≤ ‖s‖ - 2 by linarith)]
    nlinarith [norm_nonneg s, norm_nonneg f0, norm_nonneg Q]
  refine ⟨hs_small, ?_⟩
  have hB_hi : ‖B‖ ≤ 6 := by
    dsimp [B]
    rw [norm_mul, norm_pow]
    have hs_le2 : ‖s‖ ≤ 2 := by nlinarith [norm_nonneg s]
    have hlin : ‖(1 / 4 : ℂ) * s + 1‖ ≤ 3 / 2 := by
      calc ‖(1 / 4 : ℂ) * s + 1‖ ≤ ‖(1 / 4 : ℂ) * s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖s‖ + 1 := by rw [norm_mul, h14norm, norm_one]
        _ ≤ 3 / 2 := by linarith
    nlinarith [norm_nonneg s, norm_nonneg ((1 / 4 : ℂ) * s + 1)]
  have hQ_gt : (100000 : ℝ) < ‖Q‖ := by linarith [sq_nonneg ‖s‖]
  nlinarith [norm_nonneg f0]

private lemma nonVacuityChain_coarse_bounds {s f0 Q B : ℂ} {δ : ℝ}
    (hfQB : f0 * Q = -B)
    (hf0_re_eq : f0.re = s.re ^ 2 - s.im ^ 2 + (1 / 4) * s.re + 1 +
      (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.cos (s.im * (Real.pi / 2)))
    (hf0_im_eq : f0.im = s.im * (2 * s.re + 1 / 4) -
      (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.sin (s.im * (Real.pi / 2)))
    (hQ_re_eq : Q.re = s.re ^ 2 - s.im ^ 2 + 100001 * s.re + 100001)
    (hQ_im_eq : Q.im = s.im * (2 * s.re + 100001))
    (hB_re_eq : B.re = (s.re ^ 2 - s.im ^ 2) * ((1 / 4) * s.re + 1) -
      (1 / 2) * s.re * s.im ^ 2)
    (hB_im_eq : B.im = 2 * s.re * s.im * ((1 / 4) * s.re + 1) +
      (1 / 4) * s.im * (s.re ^ 2 - s.im ^ 2))
    (hlt : -(1 / 10000000 : ℝ) < s.re)
    (hx_le_tenth : s.re ≤ 1 / 10)
    (hδ_def : s.im = 1 + δ)
    (h_abs_δ20 : -(1 / 20 : ℝ) < δ ∧ δ < 1 / 20)
    (hy_tight : 19 / 20 < s.im ∧ s.im < 21 / 20)
    (hcos_sin : Real.cos (s.im * (Real.pi / 2)) = -Real.sin (δ * (Real.pi / 2)) ∧
      Real.sin (s.im * (Real.pi / 2)) = Real.cos (δ * (Real.pi / 2))) :
    s.re < 1 / 200000 ∧ -(1 / 50000 : ℝ) < δ ∧ δ < 0 ∧
      (1 / 4) * s.re - δ - δ ^ 2 ≤ f0.re ∧
      2 * s.re * s.im + (1 / 4) * δ - 1 / 4000000 ≤ f0.im := by
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  have hmul_re := congrArg Complex.re hfQB
  have hmul_im := congrArg Complex.im hfQB
  rw [Complex.mul_re, Complex.neg_re] at hmul_re
  rw [Complex.mul_im, Complex.neg_im] at hmul_im
  have hx_ge_mtenth : -(1 / 10 : ℝ) ≤ s.re := by linarith only [hlt]
  have hx_sq_lo : 0 ≤ s.re ^ 2 := sq_nonneg s.re
  have hx_sq_hi : s.re ^ 2 ≤ 1 / 100 := by
    have hprod : 0 ≤ (1 / 10 - s.re) * (s.re + 1 / 10) :=
      mul_nonneg (by linarith only [hx_le_tenth]) (by linarith only [hx_ge_mtenth])
    have hid : s.re ^ 2 = 1 / 100 - (1 / 10 - s.re) * (s.re + 1 / 10) := by ring
    linarith only [hprod, hid]
  have hy_sq_lo : 361 / 400 ≤ s.im ^ 2 := by
    have hprod : 0 ≤ (s.im - 19 / 20) * (s.im + 19 / 20) :=
      mul_nonneg (by linarith only [hy_tight.1]) (by linarith only [hy_tight.1])
    have hid : s.im ^ 2 = 361 / 400 + (s.im - 19 / 20) * (s.im + 19 / 20) := by ring
    linarith only [hprod, hid]
  have hy_sq_hi : s.im ^ 2 ≤ 441 / 400 := by
    have hprod : 0 ≤ (21 / 20 - s.im) * (s.im + 21 / 20) :=
      mul_nonneg (by linarith only [hy_tight.2]) (by linarith only [hy_tight.1])
    have hid : s.im ^ 2 = 441 / 400 - (21 / 20 - s.im) * (s.im + 21 / 20) := by ring
    linarith only [hprod, hid]
  have hx_cube_hi : s.re ^ 3 ≤ 1 / 1000 := by
    have hprod : 0 ≤ (1 / 10 - s.re) * s.re ^ 2 :=
      mul_nonneg (by linarith only [hx_le_tenth]) hx_sq_lo
    have hid : s.re ^ 3 = (1 / 10) * s.re ^ 2 - (1 / 10 - s.re) * s.re ^ 2 := by ring
    linarith only [hprod, hid, hx_sq_hi]
  have hx_ysq_lo : -(441 / 4000) ≤ s.re * s.im ^ 2 := by
    have hprod : 0 ≤ (s.re + 1 / 10) * s.im ^ 2 :=
      mul_nonneg (by linarith only [hx_ge_mtenth]) (by linarith only [hy_sq_lo])
    have hid : s.re * s.im ^ 2 = -(1 / 10) * s.im ^ 2 + (s.re + 1 / 10) * s.im ^ 2 := by ring
    linarith only [hprod, hid, hy_sq_hi]
  have hB_re_bound : -B.re ≥ 3 / 4 := by
    have hBre : B.re = (1 / 4) * s.re ^ 3 + s.re ^ 2 - (3 / 4) * (s.re * s.im ^ 2) - s.im ^ 2 := by
      rw [hB_re_eq]; ring
    linarith only [hBre, hx_cube_hi, hx_sq_hi, hx_ysq_lo, hy_sq_lo]
  have hxsq_y_hi : s.re ^ 2 * s.im ≤ 21 / 2000 := by
    have hprod : 0 ≤ s.re ^ 2 * (21 / 20 - s.im) :=
      mul_nonneg hx_sq_lo (by linarith only [hy_tight.2])
    have hid : s.re ^ 2 * s.im = (21 / 20) * s.re ^ 2 - s.re ^ 2 * (21 / 20 - s.im) := by ring
    linarith only [hprod, hid, hx_sq_hi]
  have hxsq_y_lo : 0 ≤ s.re ^ 2 * s.im := mul_nonneg hx_sq_lo (by linarith only [hy_tight.1])
  have hxy_hi : s.re * s.im ≤ 21 / 200 := by
    have hprod : 0 ≤ (1 / 10 - s.re) * s.im :=
      mul_nonneg (by linarith only [hx_le_tenth]) (by linarith only [hy_tight.1])
    have hid : s.re * s.im = (1 / 10) * s.im - (1 / 10 - s.re) * s.im := by ring
    linarith only [hprod, hid, hy_tight.2]
  have hxy_lo : -(21 / 200) ≤ s.re * s.im := by
    have hprod : 0 ≤ (s.re + 1 / 10) * s.im :=
      mul_nonneg (by linarith only [hx_ge_mtenth]) (by linarith only [hy_tight.1])
    have hid : s.re * s.im = -(1 / 10) * s.im + (s.re + 1 / 10) * s.im := by ring
    linarith only [hprod, hid, hy_tight.2]
  have hy_cube_lo : 6859 / 8000 ≤ s.im ^ 3 := by
    have hprod : 0 ≤ (s.im - 19 / 20) * s.im ^ 2 :=
      mul_nonneg (by linarith only [hy_tight.1]) (by linarith only [hy_sq_lo])
    have hid : s.im ^ 3 = (19 / 20) * s.im ^ 2 + (s.im - 19 / 20) * s.im ^ 2 := by ring
    linarith only [hprod, hid, hy_sq_lo]
  have hy_cube_hi : s.im ^ 3 ≤ 9261 / 8000 := by
    have hprod : 0 ≤ (21 / 20 - s.im) * s.im ^ 2 :=
      mul_nonneg (by linarith only [hy_tight.2]) (by linarith only [hy_sq_lo])
    have hid : s.im ^ 3 = (21 / 20) * s.im ^ 2 - (21 / 20 - s.im) * s.im ^ 2 := by ring
    linarith only [hprod, hid, hy_sq_hi]
  have him_abs : -(1 / 2 : ℝ) ≤ -B.im ∧ -B.im ≤ 1 / 2 := by
    have hBim : B.im = (3 / 4) * (s.re ^ 2 * s.im) + 2 * (s.re * s.im) - (1 / 4) * s.im ^ 3 := by
      rw [hB_im_eq]; ring
    constructor <;>
      linarith only [hBim, hxsq_y_lo, hxsq_y_hi, hxy_lo, hxy_hi, hy_cube_lo, hy_cube_hi]
  have hQ_re_bound : 99990 ≤ Q.re ∧ Q.re ≤ 111000 := by
    constructor <;>
      linarith only [hQ_re_eq, hx_sq_lo, hx_sq_hi, hy_sq_lo, hy_sq_hi, hlt, hx_le_tenth]
  have hQ_im_bound : 94990 ≤ Q.im ∧ Q.im ≤ 106000 := by
    have h1 : 0 ≤ (s.im - 19 / 20) * (2 * s.re + 100001) :=
      mul_nonneg (by linarith only [hy_tight.1]) (by linarith only [hx_ge_mtenth])
    have h2 : 0 ≤ (21 / 20 - s.im) * (2 * s.re + 100001) :=
      mul_nonneg (by linarith only [hy_tight.2]) (by linarith only [hx_ge_mtenth])
    have hid1 : Q.im = (19 / 20) * (2 * s.re + 100001) +
        (s.im - 19 / 20) * (2 * s.re + 100001) := by rw [hQ_im_eq]; ring
    have hid2 : Q.im = (21 / 20) * (2 * s.re + 100001) -
        (21 / 20 - s.im) * (2 * s.re + 100001) := by rw [hQ_im_eq]; ring
    exact ⟨by linarith only [h1, hid1, hx_ge_mtenth], by linarith only [h2, hid2, hx_le_tenth]⟩
  have hQ_norm_sq_pos : 0 < Q.re ^ 2 + Q.im ^ 2 := by
    have hqre_sq : 99990 ^ 2 ≤ Q.re ^ 2 := by
      have hp : 0 ≤ (Q.re - 99990) * (Q.re + 99990) :=
        mul_nonneg (by linarith only [hQ_re_bound.1]) (by linarith only [hQ_re_bound.1])
      have hd : Q.re ^ 2 = 99990 ^ 2 + (Q.re - 99990) * (Q.re + 99990) := by ring
      linarith only [hp, hd]
    have hqim_sq : 0 ≤ Q.im ^ 2 := sq_nonneg Q.im
    linarith only [hqre_sq, hqim_sq]
  have hf0_re_hi : f0.re < 1 / 100000 := by
    have hnegBre_hi : -B.re ≤ 6 / 5 := by
      have h1 : 0 ≤ (1 / 4) * (s.re + 1 / 10) * s.re ^ 2 :=
        mul_nonneg (by linarith only [hx_ge_mtenth]) hx_sq_lo
      have h2 : 0 ≤ (3 / 4) * (1 / 10 - s.re) * s.im ^ 2 :=
        mul_nonneg (by linarith only [hx_le_tenth]) (by linarith only [hy_sq_lo])
      have hid : -B.re = (1 / 40) * s.re ^ 2 - s.re ^ 2 + (3 / 40) * s.im ^ 2 + s.im ^ 2 -
          (1 / 4) * (s.re + 1 / 10) * s.re ^ 2 - (3 / 4) * (1 / 10 - s.re) * s.im ^ 2 := by
        rw [hB_re_eq]; ring
      linarith only [hid, h1, h2, hx_sq_lo, hx_sq_hi, hy_sq_hi]
    have h1 : 0 ≤ (6 / 5 - (-B.re)) * Q.re :=
      mul_nonneg (by linarith only [hnegBre_hi]) (by linarith only [hQ_re_bound.1])
    have h2 : 0 ≤ (1 / 2 - (-B.im)) * Q.im :=
      mul_nonneg (by linarith only [him_abs.2]) (by linarith only [hQ_im_bound.1])
    have hid : (Q.re ^ 2 + Q.im ^ 2) * f0.re =
        (6 / 5) * Q.re + (1 / 2) * Q.im - (6 / 5 - (-B.re)) * Q.re - (1 / 2 - (-B.im)) * Q.im +
        Q.re * ((f0.re * Q.re - f0.im * Q.im) - (-B.re)) +
        Q.im * ((f0.re * Q.im + f0.im * Q.re) - (-B.im)) := by ring
    simp only [hmul_re, hmul_im, sub_self, mul_zero, add_zero] at hid
    have hnum : (Q.re ^ 2 + Q.im ^ 2) * f0.re < 190000 := by
      linarith only [hid, h1, h2, hQ_re_bound.2, hQ_im_bound.2]
    have hQ_sq_lo : 19000000000 ≤ Q.re ^ 2 + Q.im ^ 2 := by
      have hqre_sq : 99990 ^ 2 ≤ Q.re ^ 2 := by
        have hp : 0 ≤ (Q.re - 99990) * (Q.re + 99990) :=
          mul_nonneg (by linarith only [hQ_re_bound.1]) (by linarith only [hQ_re_bound.1])
        have hd : Q.re ^ 2 = 99990 ^ 2 + (Q.re - 99990) * (Q.re + 99990) := by ring
        linarith only [hp, hd]
      have hqim_sq : 94990 ^ 2 ≤ Q.im ^ 2 := by
        have hp : 0 ≤ (Q.im - 94990) * (Q.im + 94990) :=
          mul_nonneg (by linarith only [hQ_im_bound.1]) (by linarith only [hQ_im_bound.1])
        have hd : Q.im ^ 2 = 94990 ^ 2 + (Q.im - 94990) * (Q.im + 94990) := by ring
        linarith only [hp, hd]
      linarith only [hqre_sq, hqim_sq]
    by_contra hge
    push Not at hge
    have hp : 0 ≤ (Q.re ^ 2 + Q.im ^ 2) * (f0.re - 1 / 100000) :=
      mul_nonneg hQ_norm_sq_pos.le (by linarith only [hge])
    have hd : (Q.re ^ 2 + Q.im ^ 2) * f0.re =
        (1 / 100000) * (Q.re ^ 2 + Q.im ^ 2) +
        (Q.re ^ 2 + Q.im ^ 2) * (f0.re - 1 / 100000) := by ring
    linarith only [hnum, hp, hd, hQ_sq_lo]
  have hf0_im_neg : f0.im < -(1 / 2000000) := by
    have h1 : 0 ≤ (1 / 2 - (-B.im)) * Q.re :=
      mul_nonneg (by linarith only [him_abs.2]) (by linarith only [hQ_re_bound.1])
    have h2 : 0 ≤ (-B.re - 3 / 4) * Q.im :=
      mul_nonneg (by linarith only [hB_re_bound]) (by linarith only [hQ_im_bound.1])
    have hid : (Q.re ^ 2 + Q.im ^ 2) * f0.im =
        (1 / 2) * Q.re - (3 / 4) * Q.im - (1 / 2 - (-B.im)) * Q.re - (-B.re - 3 / 4) * Q.im +
        Q.re * ((f0.re * Q.im + f0.im * Q.re) - (-B.im)) -
        Q.im * ((f0.re * Q.re - f0.im * Q.im) - (-B.re)) := by ring
    simp only [hmul_im, hmul_re, sub_self, mul_zero, add_zero, sub_zero] at hid
    have hnum : (Q.re ^ 2 + Q.im ^ 2) * f0.im < -15000 := by
      linarith only [hid, h1, h2, hQ_re_bound.2, hQ_im_bound.1]
    have hQ_norm_sq_hi : Q.re ^ 2 + Q.im ^ 2 ≤ 24000000000 := by
      have hqre_sq : Q.re ^ 2 ≤ 111000 ^ 2 := by
        have hp : 0 ≤ (111000 - Q.re) * (Q.re + 111000) :=
          mul_nonneg (by linarith only [hQ_re_bound.2]) (by linarith only [hQ_re_bound.1])
        have hd : Q.re ^ 2 = 111000 ^ 2 - (111000 - Q.re) * (Q.re + 111000) := by ring
        linarith only [hp, hd]
      have hqim_sq : Q.im ^ 2 ≤ 106000 ^ 2 := by
        have hp : 0 ≤ (106000 - Q.im) * (Q.im + 106000) :=
          mul_nonneg (by linarith only [hQ_im_bound.2]) (by linarith only [hQ_im_bound.1])
        have hd : Q.im ^ 2 = 106000 ^ 2 - (106000 - Q.im) * (Q.im + 106000) := by ring
        linarith only [hp, hd]
      linarith only [hqre_sq, hqim_sq]
    by_contra hge
    push Not at hge
    have hp : 0 ≤ (Q.re ^ 2 + Q.im ^ 2) * (f0.im + 1 / 2000000) :=
      mul_nonneg hQ_norm_sq_pos.le (by linarith only [hge])
    have hd : (Q.re ^ 2 + Q.im ^ 2) * f0.im =
        -(1 / 2000000) * (Q.re ^ 2 + Q.im ^ 2) +
        (Q.re ^ 2 + Q.im ^ 2) * (f0.im + 1 / 2000000) := by ring
    linarith only [hnum, hp, hd, hQ_norm_sq_hi]
  have hexp_le1001 : Real.exp (-s.re * (Real.pi / 2)) ≤ 1 + 1 / 1000000 := by
    have harg_le : -s.re * (Real.pi / 2) ≤ 1 / 5000000 := by
      have h1 : 0 ≤ (s.re + 1 / 10000000) * (Real.pi / 2) :=
        mul_nonneg (by linarith only [hlt]) (by linarith only [hpi_lo])
      have h2 : 0 ≤ (1 / 10000000) * (2 - Real.pi / 2) :=
        mul_nonneg (by norm_num) (by linarith only [hpi_hi])
      have hid : -s.re * (Real.pi / 2) = (1 / 10000000) * 2 -
          (s.re + 1 / 10000000) * (Real.pi / 2) - (1 / 10000000) * (2 - Real.pi / 2) := by ring
      linarith only [h1, h2, hid]
    calc Real.exp (-s.re * (Real.pi / 2)) ≤ Real.exp (1 / 5000000) := Real.exp_le_exp.mpr harg_le
      _ ≤ (1 - (1 / 5000000 : ℝ))⁻¹ := by
          have h1 := Real.add_one_le_exp (-(1 / 5000000 : ℝ))
          rw [Real.exp_neg] at h1
          exact le_inv_of_le_inv₀ (by norm_num : (0 : ℝ) < 1 - 1 / 5000000) (by linarith only [h1])
      _ ≤ 1 + 1 / 1000000 := by norm_num
  have hsin_bound2 : |Real.sin (δ * (Real.pi / 2))| ≤ |δ| * (Real.pi / 2) := by
    simpa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] using
      Real.abs_sin_le_abs (x := δ * (Real.pi / 2))
  have h_abs_sin2 := abs_le.mp hsin_bound2
  have him_est : 2 * s.re * s.im + (1 / 4) * δ - 1 / 4000000 ≤ f0.im := by
    rw [hf0_im_eq, hcos_sin.2]
    have hcos_le1 : Real.cos (δ * (Real.pi / 2)) ≤ 1 := Real.cos_le_one _
    have hp1 : 0 ≤ (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) *
        (1 - Real.cos (δ * (Real.pi / 2))) :=
      mul_nonneg (by positivity) (by linarith only [hcos_le1])
    have hp2 : 0 ≤ (1 / 4) * (1 + 1 / 1000000 - Real.exp (-s.re * (Real.pi / 2))) := by
      linarith only [hexp_le1001]
    have hid : (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.cos (δ * (Real.pi / 2)) =
        (1 / 4) * (1 + 1 / 1000000) -
        (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * (1 - Real.cos (δ * (Real.pi / 2))) -
        (1 / 4) * (1 + 1 / 1000000 - Real.exp (-s.re * (Real.pi / 2))) := by ring
    have h2 : s.im * (2 * s.re + 1 / 4) = 2 * s.re * s.im + (1 / 4) + (1 / 4) * δ := by
      rw [hδ_def]; ring
    linarith only [hp1, hp2, hid, h2]
  have hxy_neg : 2 * s.re * s.im + (1 / 4) * δ < -(1 / 4000000) := by
    linarith only [him_est, hf0_im_neg]
  have hδ_neg : δ < 0 := by
    have h1 : 0 ≤ (2 * s.re + 1 / 5000000) * s.im :=
      mul_nonneg (by linarith only [hlt]) (by linarith only [hy_tight.1])
    have h2 : 0 ≤ (1 / 5000000) * (21 / 20 - s.im) :=
      mul_nonneg (by norm_num) (by linarith only [hy_tight.2])
    have hid : 2 * s.re * s.im = -(21 / 100000000) +
        (2 * s.re + 1 / 5000000) * s.im + (1 / 5000000) * (21 / 20 - s.im) := by ring
    linarith only [hxy_neg, h1, h2, hid]
  have hre_lo_est : (1 / 4) * s.re - δ - δ ^ 2 ≤ f0.re := by
    rw [hf0_re_eq, hcos_sin.1]
    have habs_δ : |δ| = -δ := abs_of_neg hδ_neg
    rw [habs_δ] at h_abs_sin2
    have hsin_le : Real.sin (δ * (Real.pi / 2)) ≤ -(2 * δ) := by
      have h1 : 0 ≤ (-δ) * (2 - Real.pi / 2) :=
        mul_nonneg (by linarith only [hδ_neg]) (by linarith only [hpi_hi])
      linarith only [h_abs_sin2.2, h1]
    have hp1 : 0 ≤ (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) *
        (-(2 * δ) - Real.sin (δ * (Real.pi / 2))) :=
      mul_nonneg (by positivity) (by linarith only [hsin_le])
    have hp2 : 0 ≤ (1 / 4) * (1 + 1 / 1000000 - Real.exp (-s.re * (Real.pi / 2))) * (-δ) :=
      mul_nonneg (by linarith only [hexp_le1001]) (by linarith only [hδ_neg])
    have hid : -(1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.sin (δ * (Real.pi / 2)) =
        (1 / 2) * δ + (1 / 2000000) * δ +
        (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * (-(2 * δ) - Real.sin (δ * (Real.pi / 2))) +
        2 * ((1 / 4) * (1 + 1 / 1000000 - Real.exp (-s.re * (Real.pi / 2))) * (-δ)) := by ring
    have hrew : s.re ^ 2 - s.im ^ 2 + (1 / 4) * s.re + 1 +
        (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * -Real.sin (δ * (Real.pi / 2)) =
        s.re ^ 2 + (1 / 4) * s.re - 2 * δ - δ ^ 2 +
        -(1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.sin (δ * (Real.pi / 2)) := by
      rw [hδ_def]; ring
    rw [hrew]
    linarith only [hid, hp1, hp2, hx_sq_lo, hδ_neg]
  have hδ_gt : -(1 / 50000 : ℝ) < δ := by
    have hδ_sq_lt : δ ^ 2 ≤ -(1 / 20) * δ := by
      have hp : 0 ≤ (-δ) * (δ + 1 / 20) :=
        mul_nonneg (by linarith only [hδ_neg]) (by linarith only [h_abs_δ20.1])
      have hd : δ ^ 2 = -(1 / 20) * δ - (-δ) * (δ + 1 / 20) := by ring
      linarith only [hp, hd]
    linarith only [hre_lo_est, hf0_re_hi, hδ_sq_lt, hlt]
  have hx_lt_tiny : s.re < 1 / 200000 := by
    have h1 : (1 / 5000000 : ℝ) * (s.im - 19 / 20) ≤ 1 / 50000000 := by
      have hnn : 0 ≤ (1 / 5000000 : ℝ) * (21 / 20 - s.im) :=
        mul_nonneg (by norm_num) (by linarith only [hy_tight.2])
      linarith only [hnn]
    have hp : 0 ≤ (s.im - 19 / 20) * (2 * s.re + 1 / 5000000) :=
      mul_nonneg (by linarith only [hy_tight.1]) (by linarith only [hlt])
    have hd : 2 * s.re * s.im = (19 / 10) * s.re - (1 / 5000000) * (s.im - 19 / 20) +
        (s.im - 19 / 20) * (2 * s.re + 1 / 5000000) := by ring
    have hxy' := hxy_neg
    rw [hd] at hxy'
    linarith only [hxy', h1, hp, hδ_gt]
  exact ⟨hx_lt_tiny, hδ_gt, hδ_neg, hre_lo_est, him_est⟩

private lemma nonVacuityChain_quad_contradiction {s f0 Q B : ℂ} {δ : ℝ}
    (hfQB : f0 * Q = -B)
    (hQ_re_eq : Q.re = s.re ^ 2 - s.im ^ 2 + 100001 * s.re + 100001)
    (hQ_im_eq : Q.im = s.im * (2 * s.re + 100001))
    (hB_re_eq : B.re = (s.re ^ 2 - s.im ^ 2) * ((1 / 4) * s.re + 1) -
      (1 / 2) * s.re * s.im ^ 2)
    (hB_im_eq : B.im = 2 * s.re * s.im * ((1 / 4) * s.re + 1) +
      (1 / 4) * s.im * (s.re ^ 2 - s.im ^ 2))
    (hlt : -(1 / 10000000 : ℝ) < s.re)
    (hδ_def : s.im = 1 + δ)
    (hx_lt_tiny : s.re < 1 / 200000)
    (hδ_gt : -(1 / 50000 : ℝ) < δ)
    (hδ_neg : δ < 0)
    (hre_lo_est : (1 / 4) * s.re - δ - δ ^ 2 ≤ f0.re)
    (him_est : 2 * s.re * s.im + (1 / 4) * δ - 1 / 4000000 ≤ f0.im) :
    False := by
  have hmul_re := congrArg Complex.re hfQB
  have hmul_im := congrArg Complex.im hfQB
  rw [Complex.mul_re, Complex.neg_re] at hmul_re
  rw [Complex.mul_im, Complex.neg_im] at hmul_im
  have hx_sq_lo : 0 ≤ s.re ^ 2 := sq_nonneg s.re
  have hx_sq_hi : s.re ^ 2 ≤ 1 / 1000000 := by
    have hp : 0 ≤ (1 / 1000 - s.re) * (s.re + 1 / 1000) :=
      mul_nonneg (by linarith only [hx_lt_tiny]) (by linarith only [hlt])
    have hd : s.re ^ 2 = 1 / 1000000 - (1 / 1000 - s.re) * (s.re + 1 / 1000) := by ring
    linarith only [hp, hd]
  have hy_lo : 49999 / 50000 < s.im := by linarith only [hδ_def, hδ_gt]
  have hy_hi : s.im < 1 := by linarith only [hδ_def, hδ_neg]
  have hy_sq_lo : 999 / 1000 ≤ s.im ^ 2 := by
    have hp : 0 ≤ (s.im - 49999 / 50000) * (s.im + 49999 / 50000) :=
      mul_nonneg (by linarith only [hy_lo]) (by linarith only [hy_lo])
    have hd : s.im ^ 2 = (49999 / 50000) ^ 2 +
        (s.im - 49999 / 50000) * (s.im + 49999 / 50000) := by ring
    linarith only [hp, hd]
  have hy_sq_hi : s.im ^ 2 ≤ 1 := by
    have hp : 0 ≤ (1 - s.im) * (s.im + 1) :=
      mul_nonneg (by linarith only [hy_hi]) (by linarith only [hy_lo])
    have hd : s.im ^ 2 = 1 - (1 - s.im) * (s.im + 1) := by ring
    linarith only [hp, hd]
  have hQ_re_bounds : 99999 ≤ Q.re ∧ Q.re ≤ 100001 := by
    constructor <;>
      linarith only [hQ_re_eq, hx_sq_lo, hx_sq_hi, hy_sq_lo, hy_sq_hi, hlt, hx_lt_tiny]
  have hQ_im_bounds : 99998 ≤ Q.im ∧ Q.im ≤ 100002 := by
    have h1 : 0 ≤ (s.im - 49999 / 50000) * (2 * s.re + 100001) :=
      mul_nonneg (by linarith only [hy_lo]) (by linarith only [hlt])
    have hd1 : Q.im = (49999 / 25000) * s.re + 49999 * 100001 / 50000 +
        (s.im - 49999 / 50000) * (2 * s.re + 100001) := by rw [hQ_im_eq]; ring
    have h2 : 0 ≤ (1 - s.im) * (2 * s.re + 100001) :=
      mul_nonneg (by linarith only [hy_hi]) (by linarith only [hlt])
    have hd2 : Q.im = 1 * (2 * s.re + 100001) - (1 - s.im) * (2 * s.re + 100001) := by
      rw [hQ_im_eq]; ring
    exact ⟨by linarith only [h1, hd1, hlt], by linarith only [h2, hd2, hx_lt_tiny]⟩
  have hQ_sq_bounds : 19999000000 ≤ Q.re ^ 2 + Q.im ^ 2 ∧
      Q.re ^ 2 + Q.im ^ 2 ≤ 20001000000 := by
    have hqre_lo : 99999 ^ 2 ≤ Q.re ^ 2 := by
      have hp : 0 ≤ (Q.re - 99999) * (Q.re + 99999) :=
        mul_nonneg (by linarith only [hQ_re_bounds.1]) (by linarith only [hQ_re_bounds.1])
      have hd : Q.re ^ 2 = 99999 ^ 2 + (Q.re - 99999) * (Q.re + 99999) := by ring
      linarith only [hp, hd]
    have hqim_lo : 99998 ^ 2 ≤ Q.im ^ 2 := by
      have hp : 0 ≤ (Q.im - 99998) * (Q.im + 99998) :=
        mul_nonneg (by linarith only [hQ_im_bounds.1]) (by linarith only [hQ_im_bounds.1])
      have hd : Q.im ^ 2 = 99998 ^ 2 + (Q.im - 99998) * (Q.im + 99998) := by ring
      linarith only [hp, hd]
    have hqre_hi : Q.re ^ 2 ≤ 100001 ^ 2 := by
      have hp : 0 ≤ (100001 - Q.re) * (Q.re + 100001) :=
        mul_nonneg (by linarith only [hQ_re_bounds.2]) (by linarith only [hQ_re_bounds.1])
      have hd : Q.re ^ 2 = 100001 ^ 2 - (100001 - Q.re) * (Q.re + 100001) := by ring
      linarith only [hp, hd]
    have hqim_hi : Q.im ^ 2 ≤ 100002 ^ 2 := by
      have hp : 0 ≤ (100002 - Q.im) * (Q.im + 100002) :=
        mul_nonneg (by linarith only [hQ_im_bounds.2]) (by linarith only [hQ_im_bounds.1])
      have hd : Q.im ^ 2 = 100002 ^ 2 - (100002 - Q.im) * (Q.im + 100002) := by ring
      linarith only [hp, hd]
    exact ⟨by linarith only [hqre_lo, hqim_lo], by linarith only [hqre_hi, hqim_hi]⟩
  have hQ_sq_pos : 0 < Q.re ^ 2 + Q.im ^ 2 := by linarith only [hQ_sq_bounds.1]
  have hB_tight : 998 / 1000 ≤ -B.re ∧ -B.re ≤ 1001 / 1000 ∧ -B.im ≤ 26 / 100 := by
    have hxcube_hi : s.re ^ 3 ≤ 1 / 1000000000 := by
      have hp : 0 ≤ (1 / 1000 - s.re) * s.re ^ 2 :=
        mul_nonneg (by linarith only [hx_lt_tiny]) hx_sq_lo
      have hd : s.re ^ 3 = (1 / 1000) * s.re ^ 2 - (1 / 1000 - s.re) * s.re ^ 2 := by ring
      linarith only [hp, hd, hx_sq_hi]
    have hxcube_lo : -(1 / 1000000000 : ℝ) ≤ s.re ^ 3 := by
      have hp : 0 ≤ (s.re + 1 / 1000) * s.re ^ 2 :=
        mul_nonneg (by linarith only [hlt]) hx_sq_lo
      have hd : s.re ^ 3 = -(1 / 1000) * s.re ^ 2 + (s.re + 1 / 1000) * s.re ^ 2 := by ring
      linarith only [hp, hd, hx_sq_hi]
    have hxysq_lo : -(1 / 10000000 : ℝ) ≤ s.re * s.im ^ 2 := by
      have hp : 0 ≤ (s.re + 1 / 10000000) * s.im ^ 2 :=
        mul_nonneg (by linarith only [hlt]) (by linarith only [hy_sq_lo])
      have hd : s.re * s.im ^ 2 = -(1 / 10000000) * s.im ^ 2 +
          (s.re + 1 / 10000000) * s.im ^ 2 := by ring
      linarith only [hp, hd, hy_sq_hi]
    have hxysq_hi : s.re * s.im ^ 2 ≤ 1 / 200000 := by
      have hp : 0 ≤ (1 / 200000 - s.re) * s.im ^ 2 :=
        mul_nonneg (by linarith only [hx_lt_tiny]) (by linarith only [hy_sq_lo])
      have hd : s.re * s.im ^ 2 = (1 / 200000) * s.im ^ 2 -
          (1 / 200000 - s.re) * s.im ^ 2 := by ring
      linarith only [hp, hd, hy_sq_hi]
    have hBre : -B.re = s.im ^ 2 - s.re ^ 2 - (1 / 4) * s.re ^ 3 + (3 / 4) * (s.re * s.im ^ 2) := by
      rw [hB_re_eq]; ring
    have hxsq_y_lo : 0 ≤ s.re ^ 2 * s.im := mul_nonneg hx_sq_lo (by linarith only [hy_lo])
    have hxy_lo : -(1 / 10000000 : ℝ) ≤ s.re * s.im := by
      have hp : 0 ≤ (s.re + 1 / 10000000) * s.im :=
        mul_nonneg (by linarith only [hlt]) (by linarith only [hy_lo])
      have hd : s.re * s.im = -(1 / 10000000) * s.im + (s.re + 1 / 10000000) * s.im := by ring
      linarith only [hp, hd, hy_hi]
    have hycube_hi : s.im ^ 3 ≤ 1 := by
      have hp : 0 ≤ (1 - s.im) * s.im ^ 2 :=
        mul_nonneg (by linarith only [hy_hi]) (by linarith only [hy_sq_lo])
      have hd : s.im ^ 3 = 1 * s.im ^ 2 - (1 - s.im) * s.im ^ 2 := by ring
      linarith only [hp, hd, hy_sq_hi]
    have hBim : -B.im = -(3 / 4) * (s.re ^ 2 * s.im) - 2 * (s.re * s.im) + (1 / 4) * s.im ^ 3 := by
      rw [hB_im_eq]; ring
    exact ⟨by linarith only [hBre, hy_sq_lo, hx_sq_hi, hxcube_hi, hxysq_lo],
      by linarith only [hBre, hy_sq_hi, hx_sq_lo, hxcube_lo, hxysq_hi],
      by linarith only [hBim, hxsq_y_lo, hxy_lo, hycube_hi]⟩
  have hf0_re_tight : f0.re < 64 / 10000000 := by
    have h1 : 0 ≤ (1001 / 1000 - (-B.re)) * Q.re :=
      mul_nonneg (by linarith only [hB_tight.2.1]) (by linarith only [hQ_re_bounds.1])
    have h2 : 0 ≤ (26 / 100 - (-B.im)) * Q.im :=
      mul_nonneg (by linarith only [hB_tight.2.2]) (by linarith only [hQ_im_bounds.1])
    have hid : (Q.re ^ 2 + Q.im ^ 2) * f0.re =
        (1001 / 1000) * Q.re + (26 / 100) * Q.im -
        (1001 / 1000 - (-B.re)) * Q.re - (26 / 100 - (-B.im)) * Q.im +
        Q.re * ((f0.re * Q.re - f0.im * Q.im) - (-B.re)) +
        Q.im * ((f0.re * Q.im + f0.im * Q.re) - (-B.im)) := by ring
    simp only [hmul_re, hmul_im, sub_self, mul_zero, add_zero] at hid
    have hnum : (Q.re ^ 2 + Q.im ^ 2) * f0.re < 127000 := by
      linarith only [hid, h1, h2, hQ_re_bounds.2, hQ_im_bounds.2]
    by_contra hge
    push Not at hge
    have hp : 0 ≤ (Q.re ^ 2 + Q.im ^ 2) * (f0.re - 64 / 10000000) :=
      mul_nonneg hQ_sq_pos.le (by linarith only [hge])
    have hd : (Q.re ^ 2 + Q.im ^ 2) * f0.re =
        (64 / 10000000) * (Q.re ^ 2 + Q.im ^ 2) +
        (Q.re ^ 2 + Q.im ^ 2) * (f0.re - 64 / 10000000) := by ring
    linarith only [hnum, hp, hd, hQ_sq_bounds.1]
  have hf0_im_tight : f0.im < -(36 / 10000000) := by
    have h1 : 0 ≤ (26 / 100 - (-B.im)) * Q.re :=
      mul_nonneg (by linarith only [hB_tight.2.2]) (by linarith only [hQ_re_bounds.1])
    have h2 : 0 ≤ (-B.re - 998 / 1000) * Q.im :=
      mul_nonneg (by linarith only [hB_tight.1]) (by linarith only [hQ_im_bounds.1])
    have hid : (Q.re ^ 2 + Q.im ^ 2) * f0.im =
        (26 / 100) * Q.re - (998 / 1000) * Q.im -
        (26 / 100 - (-B.im)) * Q.re - (-B.re - 998 / 1000) * Q.im +
        Q.re * ((f0.re * Q.im + f0.im * Q.re) - (-B.im)) -
        Q.im * ((f0.re * Q.re - f0.im * Q.im) - (-B.re)) := by ring
    simp only [hmul_im, hmul_re, sub_self, mul_zero, add_zero, sub_zero] at hid
    have hnum : (Q.re ^ 2 + Q.im ^ 2) * f0.im < -73000 := by
      linarith only [hid, h1, h2, hQ_re_bounds.2, hQ_im_bounds.1]
    by_contra hge
    push Not at hge
    have hp : 0 ≤ (Q.re ^ 2 + Q.im ^ 2) * (f0.im + 36 / 10000000) :=
      mul_nonneg hQ_sq_pos.le (by linarith only [hge])
    have hd : (Q.re ^ 2 + Q.im ^ 2) * f0.im =
        -(36 / 10000000) * (Q.re ^ 2 + Q.im ^ 2) +
        (Q.re ^ 2 + Q.im ^ 2) * (f0.im + 36 / 10000000) := by ring
    linarith only [hnum, hp, hd, hQ_sq_bounds.2]
  have hδ_sq_tiny : δ ^ 2 ≤ 1 / 2500000000 := by
    have hp : 0 ≤ (-δ) * (δ + 1 / 50000) :=
      mul_nonneg (by linarith only [hδ_neg]) (by linarith only [hδ_gt])
    have hd : δ ^ 2 = -(1 / 50000) * δ - (-δ) * (δ + 1 / 50000) := by ring
    linarith only [hp, hd, hδ_gt]
  have hδ_tight : -(65 / 10000000 : ℝ) < δ := by
    linarith only [hre_lo_est, hf0_re_tight, hδ_sq_tiny, hlt]
  have hxδ_lo : -(1 / 10000000000 : ℝ) ≤ s.re * δ := by
    have hp : 0 ≤ (1 / 200000 - s.re) * (-δ) :=
      mul_nonneg (by linarith only [hx_lt_tiny]) (by linarith only [hδ_neg])
    have hd : s.re * δ = (1 / 200000) * δ + (1 / 200000 - s.re) * (-δ) := by ring
    linarith only [hp, hd, hδ_gt]
  have ht1 : 0 ≤ (1 / 4 : ℝ) * (f0.re - ((1 / 4) * s.re - δ - δ ^ 2)) :=
    mul_nonneg (by norm_num) (by linarith only [hre_lo_est])
  have ht2 : 0 ≤ (2 : ℝ) * (f0.im - (2 * s.re * s.im + (1 / 4) * δ - 1 / 4000000)) :=
    mul_nonneg (by norm_num) (by linarith only [him_est])
  have hid : (1 / 4) * f0.re + 2 * f0.im =
      (1 / 4) * (f0.re - ((1 / 4) * s.re - δ - δ ^ 2)) +
      2 * (f0.im - (2 * s.re * s.im + (1 / 4) * δ - 1 / 4000000)) +
      (65 / 16) * s.re + 4 * (s.re * δ) + (1 / 4) * δ - (1 / 4) * δ ^ 2 - 1 / 2000000 := by
    rw [hδ_def]; ring
  linarith only [hf0_re_tight, hf0_im_tight, hid, ht1, ht2, hlt, hxδ_lo, hδ_tight, hδ_sq_tiny]

private lemma nonVacuityChain_root_re_upper_nonneg_im {s : ℂ}
    (hs : (nonVacuityChain.charMatrix s (-1 / 4) (Real.pi / 2)).det = 0)
    (hy0 : 0 ≤ s.im) :
    s.re ≤ -(1 / 10000000 : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hs_small, hf0_small⟩ := nonVacuityChain_f0_small hs hlt
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  have h14re : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
  have h14im : ((1 / 4 : ℂ)).im = 0 := by norm_num
  set f0 : ℂ := s ^ 2 + (1 / 4 : ℂ) * s + 1 + (1 / 4 : ℂ) * Complex.exp (-s * (Real.pi / 2))
  set Q : ℂ := s ^ 2 + 100001 * s + 100001
  set B : ℂ := s ^ 2 * ((1 / 4 : ℂ) * s + 1)
  have hfQB : f0 * Q = -B := by
    rw [nonVacuityChain_charDet_eq] at hs
    have heq : (s ^ 2 + (1 / 4 : ℂ) * s + 1 - ((-1 / 4 : ℝ) : ℂ) *
        Complex.exp (-s * ((Real.pi / 2 : ℝ) : ℂ))) * (s ^ 2 + 100001 * s + 100001) +
        s ^ 2 * ((1 / 4 : ℂ) * s + 1) = f0 * Q + B := by
      dsimp only [f0, Q, B]; push_cast; ring
    rw [heq] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hnsq_s : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hx_abs : |s.re| < 2 := by
    rw [abs_lt]; constructor <;> nlinarith [sq_nonneg s.re, sq_nonneg s.im]
  have hy_lt2 : s.im < 2 := by nlinarith [sq_nonneg s.re, sq_nonneg s.im]
  have hf0_re_abs : |f0.re| < 1 / 15000 := lt_of_le_of_lt (Complex.abs_re_le_norm f0) hf0_small
  have hf0_im_abs : |f0.im| < 1 / 15000 := lt_of_le_of_lt (Complex.abs_im_le_norm f0) hf0_small
  have hexp_le11 : Real.exp (-s.re * (Real.pi / 2)) ≤ 11 / 10 := by
    have harg_le : -s.re * (Real.pi / 2) ≤ 1 / 100 := by nlinarith
    calc Real.exp (-s.re * (Real.pi / 2)) ≤ Real.exp (1 / 100) := Real.exp_le_exp.mpr harg_le
      _ ≤ (1 - (1 / 100 : ℝ))⁻¹ := by
          have h1 := Real.add_one_le_exp (-(1 / 100 : ℝ))
          rw [Real.exp_neg] at h1
          exact le_inv_of_le_inv₀ (by norm_num : (0 : ℝ) < 1 - 1 / 100) (by linarith)
      _ ≤ 11 / 10 := by norm_num
  have hexp_pos : 0 < Real.exp (-s.re * (Real.pi / 2)) := Real.exp_pos _
  have hexp_split : Complex.exp (-s * ((Real.pi : ℂ) / 2)) =
      (Real.exp (-s.re * (Real.pi / 2)) : ℂ) *
        ((Real.cos (s.im * (Real.pi / 2)) : ℂ) - (Real.sin (s.im * (Real.pi / 2)) : ℂ) * I) := by
    have h1 : -s * ((Real.pi : ℂ) / 2) =
        ((-s.re * (Real.pi / 2) : ℝ) : ℂ) + ((-(s.im * (Real.pi / 2)) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [h1, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hf0_re_eq : f0.re = s.re ^ 2 - s.im ^ 2 + (1 / 4) * s.re + 1 +
      (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.cos (s.im * (Real.pi / 2)) := by
    dsimp only [f0]
    rw [hexp_split]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      sq, Complex.one_re, h14re, h14im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hf0_im_eq : f0.im = s.im * (2 * s.re + 1 / 4) -
      (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.sin (s.im * (Real.pi / 2)) := by
    dsimp only [f0]
    rw [hexp_split]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      sq, Complex.one_im, h14re, h14im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hy_bounds : 3 / 4 < s.im ∧ s.im < 4 / 3 := by
    constructor
    · by_contra hy_le
      push Not at hy_le
      have hcos_nonneg : 0 ≤ Real.cos (s.im * (Real.pi / 2)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
      have hre_ge : 1 / 4 < f0.re := by
        rw [hf0_re_eq]
        nlinarith [sq_nonneg s.re,
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hexp_pos.le) hcos_nonneg]
      linarith [(abs_lt.mp hf0_re_abs).2]
    · by_contra hy_ge
      push Not at hy_ge
      have hx_le_half : s.re ≤ 1 / 2 := by
        by_contra hx_gt
        push Not at hx_gt
        have hsin_le : Real.sin (s.im * (Real.pi / 2)) ≤ 1 := Real.sin_le_one _
        have him_ge : 1 / 2 < f0.im := by
          rw [hf0_im_eq]
          nlinarith
        linarith [(abs_lt.mp hf0_im_abs).2]
      have hcos_le1 : Real.cos (s.im * (Real.pi / 2)) ≤ 1 := Real.cos_le_one _
      have hre_le : f0.re < -1 / 20 := by
        rw [hf0_re_eq]
        nlinarith [sq_nonneg (s.im - 4 / 3),
          mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - s.re by linarith)
            (show (0 : ℝ) ≤ s.re + 3 / 4 by linarith)]
      linarith [(abs_lt.mp hf0_re_abs).1]
  have hx_le_tenth : s.re ≤ 1 / 10 := by
    by_contra hx_gt
    push Not at hx_gt
    have hsin_le : Real.sin (s.im * (Real.pi / 2)) ≤ 1 := Real.sin_le_one _
    have him_ge : 1 / 40 < f0.im := by
      rw [hf0_im_eq]
      nlinarith
    linarith [(abs_lt.mp hf0_im_abs).2]
  set δ : ℝ := s.im - 1
  have hδ_abs : |δ| < 1 / 3 := by
    rw [abs_lt]; dsimp [δ]; constructor <;> linarith [hy_bounds.1, hy_bounds.2]
  have hcos_sin : Real.cos (s.im * (Real.pi / 2)) = -Real.sin (δ * (Real.pi / 2)) ∧
      Real.sin (s.im * (Real.pi / 2)) = Real.cos (δ * (Real.pi / 2)) := by
    have harg : s.im * (Real.pi / 2) = δ * (Real.pi / 2) + Real.pi / 2 := by dsimp [δ]; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨rfl, rfl⟩
  have hδ_small : |δ| < 1 / 20 := by
    have hre_rewrite : f0.re = s.re ^ 2 + (1 / 4) * s.re - δ * (2 + δ) -
        (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) * Real.sin (δ * (Real.pi / 2)) := by
      rw [hf0_re_eq, hcos_sin.1]
      have hy_eq : s.im = 1 + δ := by dsimp [δ]; ring
      rw [hy_eq]; ring
    have h_abs_δ := abs_lt.mp hδ_abs
    have h_abs_re := abs_lt.mp hf0_re_abs
    have h_re_lo : -(1 / 15000 : ℝ) < f0.re := h_abs_re.1
    have h_re_hi : f0.re < 1 / 15000 := h_abs_re.2
    have h_δ_lo : -(1 / 3 : ℝ) < δ := h_abs_δ.1
    have h_δ_hi : δ < 1 / 3 := h_abs_δ.2
    have hx_quad_hi : s.re ^ 2 + (1 / 4) * s.re ≤ 7 / 200 := by
      have hprod : 0 ≤ (1 / 10 - s.re) * (s.re + 7 / 20) :=
        mul_nonneg (by linarith only [hx_le_tenth]) (by linarith only [hlt])
      have hid : s.re ^ 2 + (1 / 4) * s.re = 7 / 200 - (1 / 10 - s.re) * (s.re + 7 / 20) := by
        ring
      linarith only [hprod, hid]
    have hx_quad_lo : -(1 / 64) ≤ s.re ^ 2 + (1 / 4) * s.re := by
      have hsq : 0 ≤ (s.re + 1 / 8) ^ 2 := sq_nonneg _
      have hid : s.re ^ 2 + (1 / 4) * s.re = (s.re + 1 / 8) ^ 2 - 1 / 64 := by ring
      linarith only [hsq, hid]
    rw [abs_lt]
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · have hsin_nonneg : 0 ≤ Real.sin (δ * (Real.pi / 2)) := by
        apply Real.sin_nonneg_of_mem_Icc
        refine ⟨by positivity, ?_⟩
        calc δ * (Real.pi / 2) ≤ (1 / 3) * 2 := by nlinarith only [h_δ_hi, hpi_hi, hδ0]
          _ ≤ Real.pi := by linarith only [hpi_lo]
      have hexp_sin_nonneg : 0 ≤ (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) *
          Real.sin (δ * (Real.pi / 2)) := by positivity
      have hδ_quad : 2 * δ ≤ δ * (2 + δ) := by
        have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
        have hid : δ * (2 + δ) = 2 * δ + δ ^ 2 := by ring
        linarith only [hsq, hid]
      refine ⟨by linarith only [hδ0], ?_⟩
      linarith only [hre_rewrite, hx_quad_hi, hδ_quad, hexp_sin_nonneg, h_re_lo]
    · have hsin_neg_nonneg : 0 ≤ -Real.sin (δ * (Real.pi / 2)) := by
        have hrew : -Real.sin (δ * (Real.pi / 2)) = Real.sin ((-δ) * (Real.pi / 2)) := by
          rw [← Real.sin_neg]; ring_nf
        rw [hrew]
        apply Real.sin_nonneg_of_mem_Icc
        refine ⟨mul_nonneg (by linarith only [hδ0]) (by positivity), ?_⟩
        calc (-δ) * (Real.pi / 2) ≤ (1 / 3) * 2 := by nlinarith only [h_δ_lo, hpi_hi, hδ0]
          _ ≤ Real.pi := by linarith only [hpi_lo]
      have hexp_sin_nonpos : (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) *
          Real.sin (δ * (Real.pi / 2)) ≤ 0 := by
        have hprod : 0 ≤ (1 / 4) * Real.exp (-s.re * (Real.pi / 2)) *
            (-Real.sin (δ * (Real.pi / 2))) := by positivity
        linarith only [hprod]
      have hδ_quad : δ * (2 + δ) ≤ (5 / 3) * δ := by
        have hprod : 0 ≤ (-δ) * (δ + 1 / 3) :=
          mul_nonneg (by linarith only [hδ0]) (by linarith only [h_δ_lo])
        have hid : δ * (2 + δ) = (5 / 3) * δ - (-δ) * (δ + 1 / 3) := by ring
        linarith only [hprod, hid]
      refine ⟨?_, by linarith only [hδ0]⟩
      linarith only [hre_rewrite, hx_quad_lo, hδ_quad, hexp_sin_nonpos, h_re_hi]
  have h_abs_δ20 := abs_lt.mp hδ_small
  have hy_tight : 19 / 20 < s.im ∧ s.im < 21 / 20 := by
    dsimp [δ] at h_abs_δ20; constructor <;> linarith only [h_abs_δ20.1, h_abs_δ20.2]
  have hQ_re_eq : Q.re = s.re ^ 2 - s.im ^ 2 + 100001 * s.re + 100001 := by
    dsimp [Q]; simp only [Complex.mul_re, sq, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hQ_im_eq : Q.im = s.im * (2 * s.re + 100001) := by
    dsimp [Q]; simp only [Complex.mul_im, sq, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hB_re_eq : B.re = (s.re ^ 2 - s.im ^ 2) * ((1 / 4) * s.re + 1) -
      (1 / 2) * s.re * s.im ^ 2 := by
    dsimp [B]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, sq,
      Complex.one_re, Complex.one_im, h14re, h14im]
    ring
  have hB_im_eq : B.im = 2 * s.re * s.im * ((1 / 4) * s.re + 1) +
      (1 / 4) * s.im * (s.re ^ 2 - s.im ^ 2) := by
    dsimp [B]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, sq,
      Complex.one_re, Complex.one_im, h14re, h14im]
    ring
  have hδ_def : s.im = 1 + δ := by dsimp [δ]; ring
  obtain ⟨hx_lt_tiny, hδ_gt, hδ_neg, hre_lo_est, him_est⟩ :=
    nonVacuityChain_coarse_bounds hfQB hf0_re_eq hf0_im_eq hQ_re_eq hQ_im_eq
      hB_re_eq hB_im_eq hlt hx_le_tenth hδ_def h_abs_δ20 hy_tight hcos_sin
  exact nonVacuityChain_quad_contradiction hfQB hQ_re_eq hQ_im_eq hB_re_eq hB_im_eq
    hlt hδ_def hx_lt_tiny hδ_gt hδ_neg hre_lo_est him_est

/-- Constructive intended-domain non-vacuity witness for `complete_vibration_suppression`:
there exists a physically valid chain (`d = 1`, `IsPhysical`), an excitation frequency `ω = 1`,
and a delay-feedback pair `(g, τ)` on the negative-gain tuning branch (`k = 0`) such that
`det(D_R(iω)) ≠ 0`, `c_R(iω) ≠ 0`, `IsOverallStable g τ` (`α_OS(g, τ) < 0`), and
`complete_vibration_suppression` yields a genuine steady-state solution with zero target
displacement `x_1(t) = 0` for all `t : ℝ`. -/
theorem exists_physical_chain_complete_suppression :
    ∃ (ch : MassSpringDamperChain 1) (n : Fin 1) (ω : ℝ) (k : ℤ),
      ch.IsPhysical ∧ ch.absorberPos ≤ n ∧ ω ≠ 0 ∧
      (ch.openLoopResonant n (I * ω)).det ≠ 0 ∧
      ch.resonantCompliance n (I * ω) ≠ 0 ∧
      let gt := ch.negativeGainBranch n ω k
      ch.IsOverallStable gt.1 gt.2 ∧
      (∀ F t : ℝ, ch.harmonicDisplacement ω F gt.1 gt.2 t n.succ = 0) := by
  have hD : (nonVacuityChain.openLoopResonant 0 (I * (1 : ℝ))).det ≠ 0 :=
    nonVacuityChain.det_openLoopResonant_imag_ne_zero nonVacuityChain_isPhysical 0 1
  have hc_val : nonVacuityChain.resonantCompliance 0 (I * (1 : ℝ)) = -4 * I := by
    have hmat : nonVacuityChain.openLoopResonant 0 (I * (1 : ℝ)) =
        Matrix.of (fun _ _ : Fin 1 ↦ (1 / 4 : ℂ) * I) := by
      ext i j; fin_cases i; fin_cases j
      simp [MassSpringDamperChain.openLoopResonant_apply,
        MassSpringDamperChain.resonantMassMatrix_apply,
        MassSpringDamperChain.resonantDampingMatrix_apply,
        MassSpringDamperChain.resonantStiffnessMatrix_apply,
        MassSpringDamperChain.massMatrix_apply, MassSpringDamperChain.dampingMatrix_def,
        MassSpringDamperChain.stiffnessMatrix_def, resonantIndex_def, nonVacuityChain, Complex.I_sq]
      ring
    have hinv : (nonVacuityChain.openLoopResonant 0 (I * (1 : ℝ)))⁻¹ =
        Matrix.of (fun _ _ : Fin 1 ↦ (-4 * I : ℂ)) := by
      apply Matrix.inv_eq_right_inv
      rw [hmat]
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
      calc ((1 / 4 : ℂ) * I) * (-4 * I) = -(I ^ 2) := by ring
        _ = 1 := by rw [Complex.I_sq]; ring
    rw [MassSpringDamperChain.resonantCompliance_def, hinv]
    simp [dotProduct, mulVec, resonantAbsorberVec_apply,
      MassSpringDamperChain.resonantControlVec_apply,
      resonantIndex_def, nonVacuityChain]
  have hc_ne : nonVacuityChain.resonantCompliance 0 (I * (1 : ℝ)) ≠ 0 := by
    rw [hc_val]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hp_val : nonVacuityChain.tuningValue 0 1 = (1 / 4 : ℂ) * I := by
    rw [MassSpringDamperChain.tuningValue_def, hc_val]
    apply inv_eq_of_mul_eq_one_right
    calc (-4 * I) * ((1 / 4 : ℂ) * I) = -(I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  have hnorm_p : ‖nonVacuityChain.tuningValue 0 1‖ = 1 / 4 := by
    rw [hp_val, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have harg_p : (nonVacuityChain.tuningValue 0 1).arg = Real.pi / 2 := by
    rw [hp_val]
    have hpos : (0 : ℝ) < 1 / 4 := by norm_num
    have hcast : ((1 / 4 : ℂ) * I) = ((1 / 4 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hcast, Complex.arg_real_mul _ hpos, Complex.arg_I]
  have hgt : nonVacuityChain.negativeGainBranch 0 1 0 = (-1 / 4, Real.pi / 2) := by
    simp only [MassSpringDamperChain.negativeGainBranch_def, hnorm_p, harg_p, Int.cast_zero,
      mul_zero, zero_mul, add_zero, div_one]
    ext <;> ring
  have hstab : nonVacuityChain.IsOverallStable (-1 / 4) (Real.pi / 2) := by
    have h_upper : ∀ s ∈ nonVacuityChain.overallRootSet (-1 / 4) (Real.pi / 2),
        s.re ≤ -(1 / 10000000 : ℝ) := by
      intro s hs
      rcases le_or_gt 0 s.im with hy0 | hy0
      · exact nonVacuityChain_root_re_upper_nonneg_im hs hy0
      · have hconj : (nonVacuityChain.charMatrix (star s) (-1 / 4) (Real.pi / 2)).det = 0 := by
          rw [nonVacuityChain.det_charMatrix_conj, hs, star_zero]
        have hstar_im : 0 ≤ (star s).im := by simp; linarith
        simpa using nonVacuityChain_root_re_upper_nonneg_im hconj hstar_im
    have hbdd : BddAbove (Complex.re '' nonVacuityChain.overallRootSet (-1 / 4) (Real.pi / 2)) :=
      ⟨-(1 / 10000000 : ℝ), by rintro _ ⟨s, hs, rfl⟩; exact h_upper s hs⟩
    let f : ℝ → ℝ := fun x ↦
      (x ^ 2 + (1 / 4) * x + 1 + (1 / 4) * Real.exp (-x * (Real.pi / 2))) *
        (x ^ 2 + 100001 * x + 100001) +
      x ^ 2 * ((1 / 4) * x + 1)
    have hf_cont : Continuous f := by fun_prop
    have hf_neg : f (-10) ≤ 0 := by
      dsimp only [f]
      have hexp_pos : 0 < Real.exp (-(-10 : ℝ) * (Real.pi / 2)) := Real.exp_pos _
      nlinarith
    have hf_pos : 0 ≤ f 0 := by
      dsimp only [f]
      norm_num
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc (by norm_num : (-10 : ℝ) ≤ 0)
      hf_cont.continuousOn ⟨hf_neg, hf_pos⟩
    have hroot : (x₀ : ℂ) ∈ nonVacuityChain.overallRootSet (-1 / 4) (Real.pi / 2) := by
      change (nonVacuityChain.charMatrix (x₀ : ℂ) (-1 / 4) (Real.pi / 2)).det = 0
      rw [nonVacuityChain_charDet_eq]
      have hexp : Complex.exp (-(x₀ : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
          (Real.exp (-x₀ * (Real.pi / 2)) : ℂ) := by
        rw [Complex.ofReal_exp]
        push_cast
        ring
      have hcast : ((x₀ : ℂ) ^ 2 + (1 / 4 : ℂ) * (x₀ : ℂ) + 1 -
          ((-1 / 4 : ℝ) : ℂ) * Complex.exp (-(x₀ : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) *
            ((x₀ : ℂ) ^ 2 + 100001 * (x₀ : ℂ) + 100001) +
          (x₀ : ℂ) ^ 2 * ((1 / 4 : ℂ) * (x₀ : ℂ) + 1) = (f x₀ : ℂ) := by
        rw [hexp]
        dsimp only [f]
        push_cast
        ring
      rw [hcast, hx₀, Complex.ofReal_zero]
    have hne : (Complex.re '' nonVacuityChain.overallRootSet (-1 / 4) (Real.pi / 2)).Nonempty :=
      ⟨x₀, ⟨(x₀ : ℂ), hroot, rfl⟩⟩
    have hsup_le : nonVacuityChain.overallSpectralAbscissa (-1 / 4) (Real.pi / 2) ≤
        -(1 / 10000000 : ℝ) := by
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      exact h_upper s hs
    exact ⟨hne, hbdd, by linarith⟩
  refine ⟨nonVacuityChain, 0, 1, 0, nonVacuityChain_isPhysical, le_rfl, one_ne_zero, hD, hc_ne, ?_⟩
  dsimp only
  rw [hgt]
  refine ⟨hstab, fun F t ↦ ?_⟩
  exact (nonVacuityChain.complete_vibration_suppression le_rfl one_ne_zero hD hc_ne
    (Or.inr hgt.symm) hstab).2.2.2 t

/-! ### 2. Source Discrepancy Counterexample Witnesses -/

/-- **Erratum 1 counterexample** (unnumbered equation after
`\eqref{eq:control_design:g_tau_jomega}`): in `arXiv:2504.01812v1`, `p(jω)` is misprinted as
`e_aᵀ D_R(jω)⁻¹ b_f` (using the disturbance vector `b_f` restricted to `R` and omitting the outer
reciprocal `⁻¹`). For `experimentalCartChain` (`d = 3`) and `n = 0`, `b_f` restricted to `Fin 1` is
identically zero, so the literal printed expression vanishes while the true
`tuningValue 0 (2 * Real.pi * 4.2)` is nonzero. -/
theorem erratum_tuning_formula_misprint :
    let ω : ℝ := 2 * Real.pi * (420 / 100)
    let bfR : Fin 1 → ℂ := fun i ↦ (excitationVec 3 (resonantIndex (0 : Fin 3) i) : ℂ)
    dotProduct (Complex.ofReal ∘ resonantAbsorberVec (0 : Fin 3))
      ((experimentalCartChain.openLoopResonant 0 (I * ω))⁻¹ *ᵥ bfR) = 0 ∧
    experimentalCartChain.tuningValue 0 ω ≠ 0 := by
  dsimp only
  constructor
  · have hbf : (fun i : Fin 1 ↦ (excitationVec 3 (resonantIndex (0 : Fin 3) i) : ℂ)) = 0 := by
      ext i; fin_cases i; simp [excitationVec_apply, resonantIndex_def]
    rw [hbf, Matrix.mulVec_zero, dotProduct_zero]
  · rw [MassSpringDamperChain.tuningValue_def]
    exact inv_ne_zero (experimentalCartChain_resonantCompliance_ne_zero_zero _)

/-- 3-mass chain with absorber mounted on mass `m_3` (`absorberPos = 2`, i.e. `p = 3` in 1-based
indexing) used to witness Erratum 2 (`p > n`). -/
def counterexampleAbsorberChain : MassSpringDamperChain 3 where
  mAbs := 1
  kAbs := 1
  cAbs := 1
  mass := ![1, 1, 1]
  stiffness := ![1, 1, 1, 1]
  damping := ![1, 1, 1, 1]
  absorberPos := 2

/-- **Erratum 2 counterexample** (`\eqref{eq:expR}` without `p ≤ n`):
for `d = 3`, `absorberPos = 2` (`p = 3` in 1-based indexing), and `n = 0` (`n = 1` in 1-based
indexing, violating `p ≤ n`), `counterexampleAbsorberChain` is physical (`IsPhysical`), the `(1, 3)`
off-diagonal block entry `R(0; 2, 0)_{resonantIndex 0 0, vibratingIndex 0 1}` equals `-1 ≠ 0`, the
`(3, 1)` entry `R(0; 2, 0)_{vibratingIndex 0 1, resonantIndex 0 0}` equals `1 ≠ 0` (contradicting
the zero off-diagonal blocks `O` and `Oᵀ` in `\eqref{eq:expR}`), and `det(R(0; 2, 0)) ≠ 0`. -/
theorem erratum_block_zero_requires_absorber_le_target :
    counterexampleAbsorberChain.IsPhysical ∧
    counterexampleAbsorberChain.charMatrix 0 2 0
      (resonantIndex (0 : Fin 3) 0) (vibratingIndex (0 : Fin 3) 1) = -1 ∧
    counterexampleAbsorberChain.charMatrix 0 2 0
      (vibratingIndex (0 : Fin 3) 1) (resonantIndex (0 : Fin 3) 0) = 1 ∧
    (counterexampleAbsorberChain.charMatrix 0 2 0).det ≠ 0 := by
  have hphys : counterexampleAbsorberChain.IsPhysical := by
    refine ⟨by norm_num [counterexampleAbsorberChain],
      by norm_num [counterexampleAbsorberChain],
      by norm_num [counterexampleAbsorberChain], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [counterexampleAbsorberChain]
    · intro j; fin_cases j <;> norm_num [counterexampleAbsorberChain]
    · intro j; fin_cases j <;> norm_num [counterexampleAbsorberChain]
  have h13 : counterexampleAbsorberChain.charMatrix 0 2 0
      (resonantIndex (0 : Fin 3) 0) (vibratingIndex (0 : Fin 3) 1) = -1 := by
    change counterexampleAbsorberChain.charMatrix 0 2 0 0 (2 : Fin 3).succ = -1
    simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
      MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
      MassSpringDamperChain.controlVec_apply, chainCouplingMatrix_zero_succ, absorberVec_apply,
      counterexampleAbsorberChain]
    simp
  have h31 : counterexampleAbsorberChain.charMatrix 0 2 0
      (vibratingIndex (0 : Fin 3) 1) (resonantIndex (0 : Fin 3) 0) = 1 := by
    change counterexampleAbsorberChain.charMatrix 0 2 0 (2 : Fin 3).succ 0 = 1
    simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
      MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
      MassSpringDamperChain.controlVec_apply, chainCouplingMatrix_succ_zero, absorberVec_apply,
      counterexampleAbsorberChain]
    simp; norm_num
  have hR : counterexampleAbsorberChain.charMatrix 0 2 0 =
      Matrix.of
        ![![-1, 0, 0, -1],
          ![0, 2, -1, 0],
          ![0, -1, 2, -1],
          ![1, 0, -1, 3]] := by
    ext i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        simp [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
          MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
          MassSpringDamperChain.controlVec_apply, counterexampleAbsorberChain]
        norm_num
      | succ j =>
        simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
          MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
          chainCouplingMatrix_zero_succ, MassSpringDamperChain.controlVec_apply, absorberVec_apply]
        fin_cases j <;> simp [counterexampleAbsorberChain]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
          MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
          chainCouplingMatrix_succ_zero, MassSpringDamperChain.controlVec_apply, absorberVec_apply]
        fin_cases i <;> simp [counterexampleAbsorberChain]; norm_num
      | succ j =>
        simp only [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
          MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
          chainCouplingMatrix_succ_succ, MassSpringDamperChain.controlVec_apply, absorberVec_apply]
        fin_cases i <;> fin_cases j <;> simp [counterexampleAbsorberChain, Fin.ext_iff] <;> norm_num
  have hdetR : (counterexampleAbsorberChain.charMatrix 0 2 0).det ≠ 0 := by
    rw [hR, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    norm_num
  exact ⟨hphys, h13, h31, hdetR⟩

/-- **Erratum 2 collocated boundary witness** (`\eqref{eq:expR}` when `p = n`):
on `experimentalCartChain` (`absorberPos = 0 = n`), the `(2, 1)` block entry
`targetResonantRow 0 0 1 0 0` equals `-406 ≠ -407 = targetResonantCoupling 0 0 0`, because
`B_u = E_a - E_p` adds `+g e^{-sτ}` in column `0` of row `T`. -/
theorem erratum_collocated_target_row :
    experimentalCartChain.targetResonantRow 0 0 1 0 0 ≠
      experimentalCartChain.targetResonantCoupling 0 0 0 := by
  have hrow : experimentalCartChain.targetResonantRow 0 0 1 0 0 = -406 := by
    rw [MassSpringDamperChain.targetResonantRow_apply, MassSpringDamperChain.charMatrix_apply,
      experimentalCartChain_stiffnessMatrix, experimentalCartChain_input_vecs.2]
    simp [absorberVec_apply, resonantIndex_def]
    norm_num
  have hcol : experimentalCartChain.targetResonantCoupling 0 0 0 = -407 := by
    rw [MassSpringDamperChain.targetResonantCoupling_apply, MassSpringDamperChain.charMatrix_apply,
      experimentalCartChain_stiffnessMatrix]
    simp [resonantIndex_def]
  rw [hrow, hcol]
  norm_num

/-- **Erratum 3 witness** (Proposition 1 proof assuming invertibility of `A_R(s; g, τ)`):
on `experimentalCartChain` (`d = 3`, `absorberPos = 0`) tuned at `n = 0`, `ω = 2 * Real.pi * 4.2`,
`(g, τ) = experimentalCartChain.negativeGainBranch 0 ω 1`, the resonant substructure matrix
`A_R(iω; g, τ)` is singular (`det(A_R) = 0`, so `A_R⁻¹` does not exist), yet
`targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero` still holds unconditionally on the
invertible overall locus `det(R(iω; g, τ)) ≠ 0`. -/
theorem erratum_prop1_singular_resonant_block :
    let ω : ℝ := 2 * Real.pi * (420 / 100)
    let gt := experimentalCartChain.negativeGainBranch 0 ω 1
    (experimentalCartChain.resonantCharMatrix 0 (I * ω) gt.1 gt.2).det = 0 ∧
    ((experimentalCartChain.charMatrix (I * ω) gt.1 gt.2).det ≠ 0 →
      experimentalCartChain.targetTransferFun 0 (I * ω) gt.1 gt.2 = 0) := by
  dsimp only
  have hω : (2 * Real.pi * (420 / 100 : ℝ)) ≠ 0 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    positivity
  have hD := experimentalCartChain_det_openLoopResonant_imag_ne_zero 0 (2 * Real.pi * (420 / 100))
  have hc := experimentalCartChain_resonantCompliance_ne_zero_zero (2 * Real.pi * (420 / 100))
  have hAR := experimentalCartChain.negativeGainBranch_det_eq_zero 0 hω hD hc 1
  exact ⟨hAR, fun hR ↦
    experimentalCartChain.targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero
      le_rfl hR hAR⟩

end Papers.arxiv_2504_01812
