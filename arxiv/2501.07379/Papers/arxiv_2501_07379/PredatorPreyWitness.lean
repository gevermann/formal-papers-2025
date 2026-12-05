module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.MeasureConvergence
public import Papers.arxiv_2501_07379.PredatorPreyGlobal
public import Papers.arxiv_2501_07379.PredatorPreyMain
public import Papers.arxiv_2501_07379.PredatorPreySteps
public import Papers.arxiv_2501_07379.ReproductionMoments
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2501_07379.GaussianInitialData
import Papers.arxiv_2501_07379.GlobalExistence

/-!
# Concrete Non-Degenerate Non-Vacuity Witness for the Predator-Prey Model

This module constructs an explicit, non-degenerate, `C³` trait-structured predator-prey family
`f(x) = 2 + (1/10) * x / (1 + x^2)`, `δ(x) = (1/125) * x / (1 + x^2) - x^2 / (1 + x^2)` with
parameters `r₁ = 54 / 25`, `κ₁ = 2`, `h = 2`, `κ_star = 1`, `x_star = 0`, and initial data
`n₀ ε x = I_fn x₀ * approxGaussianDens ε x₀ x` (`x₀ = r_M / 2 > 0`) for `arXiv:2501.07379`
(*Eco-evolutionary dynamics of trait-structured, sexually reproducing interacting populations with
time-dependent birth and mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van
Rensburg). It verifies joint satisfiability of `(A0)–(A5)` and global classical solutions on
`ε ∈ (0, 1)`, and explicitly instantiates `theorem_predatorPrey_main`. All proofs hold under
standard Lean axioms.

## Main results

* `predatorPrey_nonvacuity_witness`: explicit joint realization of `(A0)–(A5)`, global classical
  solutions `IsPredatorPreySolution`, non-degeneracy (`deriv f 0 ≠ 0`, `deriv δ 0 ≠ 0`,
  `deriv I_fn 0 ≠ 0`, `x₀ ≠ 0`, `Z₀ 1 ≠ Z₀ 0`), and all conclusions of `theorem_predatorPrey_main`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

private lemma wDenom_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
private lemma wDenom_ne (x : ℝ) : 1 + x ^ 2 ≠ 0 := (wDenom_pos x).ne'

private lemma wCubic_ineq {u : ℝ} (hu : 0 ≤ u) : (u - 1) / (1 + u) ^ 3 ≤ 1 / 27 := by
  rw [div_le_iff₀ (by positivity)]
  have hpoly : (1 + u) ^ 3 - 27 * (u - 1) = (u - 2) ^ 2 * (u + 7) := by ring
  nlinarith [sq_nonneg (u - 2)]

private noncomputable def wF (x : ℝ) : ℝ := 2 + (1 / 10 : ℝ) * x / (1 + x ^ 2)
private noncomputable def wF1 (x : ℝ) : ℝ := (1 / 10 : ℝ) * (1 - x ^ 2) / (1 + x ^ 2) ^ 2
private noncomputable def wF2 (x : ℝ) : ℝ := (1 / 5 : ℝ) * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3
private noncomputable def wF3 (x : ℝ) : ℝ :=
  (1 / 10 : ℝ) * (-6 * x ^ 4 + 36 * x ^ 2 - 6) / (1 + x ^ 2) ^ 4

private noncomputable def wDelta (x : ℝ) : ℝ :=
  (1 / 125 : ℝ) * x / (1 + x ^ 2) - x ^ 2 / (1 + x ^ 2)
private noncomputable def wDelta1 (x : ℝ) : ℝ :=
  (1 / 125 : ℝ) * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 - 2 * x / (1 + x ^ 2) ^ 2
private noncomputable def wDelta2 (x : ℝ) : ℝ :=
  (1 / 125 : ℝ) * (2 * x * (x ^ 2 - 3)) / (1 + x ^ 2) ^ 3 - (2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3
private noncomputable def wDelta3 (x : ℝ) : ℝ :=
  (1 / 125 : ℝ) * (-6 * x ^ 4 + 36 * x ^ 2 - 6) / (1 + x ^ 2) ^ 4 -
    24 * x * (x ^ 2 - 1) / (1 + x ^ 2) ^ 4

private lemma hasDerivAt_wU (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y / (1 + y ^ 2)) ((1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  refine ((hasDerivAt_id x).div hden (wDenom_ne x)).congr_deriv ?_
  simp only [id_eq]; field_simp [wDenom_ne x]; ring

private lemma hasDerivAt_wU1 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) / (1 + y ^ 2) ^ 2)
      (2 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x :=
    (hsq.const_sub 1).congr_deriv (by ring)
  refine (hnum.div ((hsq.const_add 1).pow 2) (pow_ne_zero 2 (wDenom_ne x))).congr_deriv ?_
  have hd := wDenom_ne x
  simp only [Pi.pow_apply]; field_simp [hd]; ring

private lemma hasDerivAt_wU2 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y * (y ^ 2 - 3) / (1 + y ^ 2) ^ 3)
      ((-6 * x ^ 4 + 36 * x ^ 2 - 6) / (1 + x ^ 2) ^ 4) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y * (y ^ 2 - 3)) (6 * x ^ 2 - 6) x := by
    refine (((h3.const_mul 2).fun_sub ((hasDerivAt_id x).const_mul 6)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [id_eq]; ring)).congr_deriv ?_
    ring
  refine (hnum.div ((hsq.const_add 1).pow 3) (pow_ne_zero 3 (wDenom_ne x))).congr_deriv ?_
  have hd := wDenom_ne x
  simp only [Pi.pow_apply]; field_simp [hd]; ring

private lemma hasDerivAt_wV (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) (2 * x / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  refine (h1.div (h1.const_add 1) (wDenom_ne x)).congr_deriv ?_; ring

private lemma hasDerivAt_wV1 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2) ^ 2) ((2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hbase : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  refine (hnum.div (hbase.pow 2) (pow_ne_zero 2 (wDenom_ne x))).congr_deriv ?_
  have hd := wDenom_ne x
  simp only [Pi.pow_apply]; field_simp [hd]; ring

private lemma hasDerivAt_wV2 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (2 - 6 * y ^ 2) / (1 + y ^ 2) ^ 3)
      (24 * x * (x ^ 2 - 1) / (1 + x ^ 2) ^ 4) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 - 6 * y ^ 2) (-(12 * x)) x :=
    ((hsq.const_mul (6 : ℝ)).const_sub 2).congr_deriv (by ring)
  refine (hnum.div ((hsq.const_add 1).pow 3) (pow_ne_zero 3 (wDenom_ne x))).congr_deriv ?_
  have hd := wDenom_ne x
  simp only [Pi.pow_apply]; field_simp [hd]; ring

private lemma hasDerivAt_wF (x : ℝ) : HasDerivAt wF (wF1 x) x := by
  have heq : wF = fun y ↦ 2 + (1 / 10 : ℝ) * (y / (1 + y ^ 2)) := by
    ext y; dsimp [wF]; ring
  rw [heq]
  exact (((hasDerivAt_wU x).const_mul (1 / 10 : ℝ)).const_add 2).congr_deriv
    (by dsimp [wF1]; ring)

private lemma hasDerivAt_wF1 (x : ℝ) : HasDerivAt wF1 (wF2 x) x := by
  have heq : wF1 = fun y ↦ (1 / 10 : ℝ) * ((1 - y ^ 2) / (1 + y ^ 2) ^ 2) := by
    ext y; dsimp [wF1]; ring
  rw [heq]
  exact ((hasDerivAt_wU1 x).const_mul (1 / 10 : ℝ)).congr_deriv (by dsimp [wF2]; ring)

private lemma hasDerivAt_wF2 (x : ℝ) : HasDerivAt wF2 (wF3 x) x := by
  have heq : wF2 = fun y ↦ (1 / 10 : ℝ) * (2 * y * (y ^ 2 - 3) / (1 + y ^ 2) ^ 3) := by
    ext y; dsimp [wF2]; ring
  rw [heq]
  exact ((hasDerivAt_wU2 x).const_mul (1 / 10 : ℝ)).congr_deriv (by dsimp [wF3]; ring)

private lemma hasDerivAt_wDelta (x : ℝ) : HasDerivAt wDelta (wDelta1 x) x := by
  have heq : wDelta = fun y ↦ (1 / 125 : ℝ) * (y / (1 + y ^ 2)) - y ^ 2 / (1 + y ^ 2) := by
    ext y; dsimp [wDelta]; ring
  rw [heq]
  exact (((hasDerivAt_wU x).const_mul (1 / 125 : ℝ)).sub (hasDerivAt_wV x)).congr_deriv
    (by dsimp [wDelta1]; ring)

private lemma hasDerivAt_wDelta1 (x : ℝ) : HasDerivAt wDelta1 (wDelta2 x) x := by
  have heq : wDelta1 = fun y ↦
      (1 / 125 : ℝ) * ((1 - y ^ 2) / (1 + y ^ 2) ^ 2) - 2 * y / (1 + y ^ 2) ^ 2 := by
    ext y; dsimp [wDelta1]; ring
  rw [heq]
  exact (((hasDerivAt_wU1 x).const_mul (1 / 125 : ℝ)).sub (hasDerivAt_wV1 x)).congr_deriv
    (by dsimp [wDelta2]; ring)

private lemma hasDerivAt_wDelta2 (x : ℝ) : HasDerivAt wDelta2 (wDelta3 x) x := by
  have heq : wDelta2 = fun y ↦
      (1 / 125 : ℝ) * (2 * y * (y ^ 2 - 3) / (1 + y ^ 2) ^ 3) -
        (2 - 6 * y ^ 2) / (1 + y ^ 2) ^ 3 := by
    ext y; dsimp [wDelta2]; ring
  rw [heq]
  exact (((hasDerivAt_wU2 x).const_mul (1 / 125 : ℝ)).sub (hasDerivAt_wV2 x)).congr_deriv
    (by dsimp [wDelta3]; ring)

private lemma iteratedDeriv2_wF : iteratedDeriv 2 wF = wF2 := by
  ext x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv wF = wF1 from funext fun y ↦ (hasDerivAt_wF y).deriv]
  exact (hasDerivAt_wF1 x).deriv

private lemma iteratedDeriv3_wF : iteratedDeriv 3 wF = wF3 := by
  ext x
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv2_wF]
  exact (hasDerivAt_wF2 x).deriv

private lemma iteratedDeriv2_wDelta : iteratedDeriv 2 wDelta = wDelta2 := by
  ext x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv wDelta = wDelta1 from funext fun y ↦ (hasDerivAt_wDelta y).deriv]
  exact (hasDerivAt_wDelta1 x).deriv

private lemma iteratedDeriv3_wDelta : iteratedDeriv 3 wDelta = wDelta3 := by
  ext x
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv2_wDelta]
  exact (hasDerivAt_wDelta2 x).deriv

private lemma wF_bounds (x : ℝ) : (39 / 20 : ℝ) ≤ wF x ∧ wF x ≤ 41 / 20 := by
  have hle : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (wDenom_pos x), div_le_div_iff₀ (wDenom_pos x) two_pos]
    have h1 : 2 * |x| ≤ 1 + x ^ 2 := by
      rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]
    linarith
  have hmul : |(1 / 10 : ℝ) * x / (1 + x ^ 2)| ≤ 1 / 20 := by
    rw [mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; linarith
  rcases abs_le.mp hmul with ⟨ha, hb⟩
  dsimp [wF]; exact ⟨by linarith, by linarith⟩

private lemma wDelta_bounds (x : ℝ) : -(1 + 1 / 250 : ℝ) ≤ wDelta x ∧ wDelta x ≤ 1 / 250 := by
  have h1 : |(1 / 125 : ℝ) * x / (1 + x ^ 2)| ≤ 1 / 250 := by
    rw [mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 125),
      abs_div, abs_of_pos (wDenom_pos x)]
    have ha : |x| / (1 + x ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (wDenom_pos x) two_pos, ← sq_abs x]
      nlinarith [sq_nonneg (|x| - 1)]
    linarith
  have h2a : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
  have h2b : x ^ 2 / (1 + x ^ 2) ≤ 1 := (div_le_one (wDenom_pos x)).mpr (by linarith)
  rcases abs_le.mp h1 with ⟨ha, hb⟩
  dsimp [wDelta]; exact ⟨by linarith, by linarith⟩

private lemma wRateReg : HasPredatorPreyRateRegularity (54 / 25) 2 2 1 wF wDelta := by
  rw [hasPredatorPreyRateRegularity_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, one_pos, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add ((contDiff_const.mul contDiff_id).div
      (contDiff_const.add (contDiff_id.pow 2)) wDenom_ne)
  · exact ((contDiff_const.mul contDiff_id).div
      (contDiff_const.add (contDiff_id.pow 2)) wDenom_ne).sub
      ((contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) wDenom_ne)
  · exact fun x ↦ by linarith [(wF_bounds x).1]
  · exact fun x ↦ by linarith [(wDelta_bounds x).2]

private lemma wPolyGrowth : HasPredatorPreyPolyGrowth 2 20 wF wDelta := by
  rw [hasPredatorPreyPolyGrowth_iff]
  refine ⟨one_lt_two, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hd := wDenom_pos x
    have hu2 : |2 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3| ≤ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hd 3), div_le_iff₀ (pow_pos hd 3)]
      have h1 : |2 * x| ≤ 1 + x ^ 2 := by
        rw [abs_mul, abs_of_pos two_pos, ← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]
      have h2 : |x ^ 2 - 3| ≤ 3 * (1 + x ^ 2) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hpow : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 3 := by nlinarith [sq_nonneg x]
      calc |2 * x * (x ^ 2 - 3)| = |2 * x| * |x ^ 2 - 3| := abs_mul _ _
        _ ≤ (1 + x ^ 2) * (3 * (1 + x ^ 2)) := mul_le_mul h1 h2 (abs_nonneg _) hd.le
        _ = 3 * (1 + x ^ 2) ^ 2 := by ring
        _ ≤ 3 * (1 + x ^ 2) ^ 3 := by linarith
    have hv2 : |(2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3| ≤ 6 := by
      rw [abs_div, abs_of_pos (pow_pos hd 3), div_le_iff₀ (pow_pos hd 3)]
      have h1 : |2 - 6 * x ^ 2| ≤ 6 * (1 + x ^ 2) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hge1 : (1 : ℝ) ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
      have hpow : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 3 := le_self_pow₀ hge1 (by norm_num)
      linarith
    rw [iteratedDeriv2_wF, iteratedDeriv2_wDelta]
    have hf2 : |wF2 x| ≤ 3 / 10 := by
      have heq : wF2 x = (1 / 10 : ℝ) * (2 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3) := by
        dsimp [wF2]; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; linarith
    have hd2 : |wDelta2 x| ≤ 3 / 125 + 6 := by
      have heq : wDelta2 x = (1 / 125 : ℝ) * (2 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3) -
          (2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3 := by
        dsimp [wDelta2]; ring
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 125)]; linarith
    have hpow2 : (1 : ℝ) ≤ 1 + |x| ^ 2 := by linarith [sq_nonneg |x|]
    linarith
  · have hd := wDenom_pos x
    have hge1 : (1 : ℝ) ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hpow24 : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 4 := pow_le_pow_right₀ hge1 (by norm_num)
    have hu3 : |(-6 * x ^ 4 + 36 * x ^ 2 - 6) / (1 + x ^ 2) ^ 4| ≤ 18 := by
      rw [abs_div, abs_of_pos (pow_pos hd 4), div_le_iff₀ (pow_pos hd 4)]
      have h1 : |-6 * x ^ 4 + 36 * x ^ 2 - 6| ≤ 18 * (1 + x ^ 2) ^ 2 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (x ^ 2)], by nlinarith [sq_nonneg (x ^ 2)]⟩
      linarith
    have hv3 : |24 * x * (x ^ 2 - 1) / (1 + x ^ 2) ^ 4| ≤ 12 := by
      rw [abs_div, abs_of_pos (pow_pos hd 4), div_le_iff₀ (pow_pos hd 4)]
      have h1 : |24 * x| ≤ 12 * (1 + x ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), ← sq_abs x]
        nlinarith [sq_nonneg (|x| - 1)]
      have h2 : |x ^ 2 - 1| ≤ 1 + x ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      calc |24 * x * (x ^ 2 - 1)| = |24 * x| * |x ^ 2 - 1| := abs_mul _ _
        _ ≤ 12 * (1 + x ^ 2) * (1 + x ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 12 * (1 + x ^ 2) ^ 2 := by ring
        _ ≤ 12 * (1 + x ^ 2) ^ 4 := by linarith
    rw [iteratedDeriv3_wF, iteratedDeriv3_wDelta]
    have hf3 : |wF3 x| ≤ 18 / 10 := by
      have heq : wF3 x = (1 / 10 : ℝ) * ((-6 * x ^ 4 + 36 * x ^ 2 - 6) / (1 + x ^ 2) ^ 4) := by
        dsimp [wF3]; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; linarith
    have hd3 : |wDelta3 x| ≤ 18 / 125 + 12 := by
      have heq : wDelta3 x = (1 / 125 : ℝ) * ((-6 * x ^ 4 + 36 * x ^ 2 - 6) / (1 + x ^ 2) ^ 4) -
          24 * x * (x ^ 2 - 1) / (1 + x ^ 2) ^ 4 := by
        dsimp [wDelta3]; ring
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 125)]; linarith
    have hpow1 : (1 : ℝ) ≤ 1 + |x| ^ (2 - 1) := by
      linarith [pow_nonneg (abs_nonneg x) (2 - 1)]
    linarith

private lemma wg_deriv_I_le (x : ℝ) {I : ℝ} (hI : 0 < I) :
    deriv (fun y ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 x y) I ≤ -1 := by
  have hf := wF_bounds x
  have hfx_nn : 0 ≤ wF x := by linarith [hf.1]
  have hden_pos : 0 < 1 + 2 * wF x * I := by positivity
  have hden : HasDerivAt (fun y ↦ (1 + 2 * wF x * y) ^ 2)
      (2 * (1 + 2 * wF x * I) * (2 * wF x)) I := by
    have hlin := ((hasDerivAt_id I).const_mul (2 * wF x)).const_add (1 : ℝ)
    refine ((hlin.fun_pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      ?_
    dsimp only [id_eq]; ring
  have hquot : HasDerivAt (fun y ↦ wF x ^ 2 / (1 + 2 * wF x * y) ^ 2)
      (-(4 * wF x ^ 3) / (1 + 2 * wF x * I) ^ 3) I := by
    refine ((hasDerivAt_const I (wF x ^ 2)).div hden (pow_ne_zero 2 hden_pos.ne')).congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hg_at : HasDerivAt (fun y ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 x y)
      (-(2 - wDelta x) + wF x ^ 2 * (2 * wF x * I - 1) / (1 + 2 * wF x * I) ^ 3) I := by
    have hd := (hasDerivAt_const I (54 / 25 : ℝ)).fun_sub
      (((hquot.add_const (2 : ℝ)).fun_sub (hasDerivAt_const I (wDelta x))).fun_mul
        (hasDerivAt_id I))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · rw [preyGrowthRate_apply, predationFactor_apply]; dsimp only [id_eq]; ring
    · dsimp only [id_eq]; field_simp [hden_pos.ne']; ring
  rw [hg_at.deriv]
  have hcub := wCubic_ineq (by positivity : 0 ≤ 2 * wF x * I)
  have hterm : wF x ^ 2 * (2 * wF x * I - 1) / (1 + 2 * wF x * I) ^ 3 ≤ (41 / 20) ^ 2 / 27 := by
    calc wF x ^ 2 * (2 * wF x * I - 1) / (1 + 2 * wF x * I) ^ 3
        = wF x ^ 2 * ((2 * wF x * I - 1) / (1 + 2 * wF x * I) ^ 3) := by ring
      _ ≤ wF x ^ 2 * (1 / 27) := mul_le_mul_of_nonneg_left hcub (sq_nonneg _)
      _ ≤ (41 / 20) ^ 2 * (1 / 27) := by nlinarith [hf.1, hf.2]
      _ = (41 / 20) ^ 2 / 27 := by ring
  linarith [(wDelta_bounds x).2]

private lemma wg_low (x : ℝ) : 0 < preyGrowthRate wF wDelta (54 / 25) 2 2 x (1 / 2) := by
  have hf := wF_bounds x
  have hfx_nn : 0 ≤ wF x := by linarith [hf.1]
  have hdiv : wF x / (1 + 2 * wF x * (1 / 2)) ≤ 41 / 61 := by
    rw [show 1 + 2 * wF x * (1 / 2 : ℝ) = 1 + wF x by ring, div_le_iff₀ (by linarith)]
    linarith [hf.2]
  have hnn : 0 ≤ wF x / (1 + 2 * wF x * (1 / 2)) := div_nonneg hfx_nn (by positivity)
  have hF_le : predationFactor wF 2 x (1 / 2) (wF x) ≤ (41 / 61) ^ 2 := by
    rw [predationFactor_apply, ← sq, show wF x ^ 2 / (1 + 2 * wF x * (1 / 2)) ^ 2 =
      (wF x / (1 + 2 * wF x * (1 / 2))) ^ 2 by rw [div_pow]]
    nlinarith
  have h4161 : (41 / 61 : ℝ) ^ 2 < 1 / 2 := by norm_num
  rw [preyGrowthRate_apply]; linarith [(wDelta_bounds x).1]

private lemma wg_high (x : ℝ) : preyGrowthRate wF wDelta (54 / 25) 2 2 x 2 < 0 := by
  have hfx_nn : 0 ≤ wF x := by linarith [(wF_bounds x).1]
  have hF_nn : 0 ≤ predationFactor wF 2 x 2 (wF x) := by rw [predationFactor_apply]; positivity
  rw [preyGrowthRate_apply]; linarith [(wDelta_bounds x).2]

private lemma wg_diff_I {x c : ℝ} (hc : 0 < c) :
    DifferentiableAt ℝ (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 x I) c := by
  simp_rw [preyGrowthRate_apply, predationFactor_apply]
  have hfx_nn : 0 ≤ wF x := by linarith [(wF_bounds x).1]
  have hden : (1 + 2 * wF x * c) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  fun_prop (disch := exact hden)

private lemma w_exists_root (x : ℝ) :
    ∃ I ∈ Ioo (1 / 2 : ℝ) 2, preyGrowthRate wF wDelta (54 / 25) 2 2 x I = 0 := by
  have hcont : ContinuousOn (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 x I)
      (Icc (1 / 2 : ℝ) 2) := fun c hc ↦
    (wg_diff_I (by linarith [hc.1])).continuousAt.continuousWithinAt
  obtain ⟨I, hI_mem, hI_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 2) hcont
    ⟨(wg_high x).le, (wg_low x).le⟩
  refine ⟨I, ⟨lt_of_le_of_ne hI_mem.1 fun h12 ↦ ?_, lt_of_le_of_ne hI_mem.2 fun h2 ↦ ?_⟩, hI_eq⟩
  · rw [← h12] at hI_eq; linarith [wg_low x, hI_eq]
  · rw [h2] at hI_eq; linarith [wg_high x, hI_eq]

private noncomputable def wIfn (x : ℝ) : ℝ := Classical.choose (w_exists_root x)

private lemma wIfn_spec (x : ℝ) :
    (1 / 2 : ℝ) < wIfn x ∧ wIfn x < 2 ∧ preyGrowthRate wF wDelta (54 / 25) 2 2 x (wIfn x) = 0 :=
  ⟨(Classical.choose_spec (w_exists_root x)).1.1, (Classical.choose_spec (w_exists_root x)).1.2,
    (Classical.choose_spec (w_exists_root x)).2⟩

private lemma wIfn_zero : wIfn 0 = 1 := by
  have hspec := wIfn_spec 0
  have hg01 : preyGrowthRate wF wDelta (54 / 25) 2 2 0 1 = 0 := by
    rw [preyGrowthRate_apply, predationFactor_apply]; dsimp [wF, wDelta]; norm_num
  by_contra hne
  have hdiff_cont : ContinuousOn (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 0 I)
      (uIcc (wIfn 0) 1) := fun c hc ↦
    (wg_diff_I (by rcases mem_uIcc.mp hc with h1 | h1 <;> linarith [hspec.1, h1.1])).continuousAt
      |>.continuousWithinAt
  have hzero : ∃ c ∈ Ioo (min (wIfn 0) 1) (max (wIfn 0) 1),
      deriv (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 0 I) c = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope
        (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 0 I) hlt
        (by simpa [uIcc_of_le hlt.le] using hdiff_cont)
        (fun c hc ↦ (wg_diff_I (by linarith [hspec.1, hc.1])).differentiableWithinAt)
      simp only [hspec.2.2, hg01, sub_zero, zero_div] at hsl
      exact ⟨c, by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hc, hsl⟩
    · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope
        (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 0 I) hgt
        (by simpa [uIcc_of_ge hgt.le] using hdiff_cont)
        (fun c hc ↦ (wg_diff_I (by linarith [hc.1])).differentiableWithinAt)
      simp only [hspec.2.2, hg01, sub_self, zero_div] at hsl
      exact ⟨c, by simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hc, hsl⟩
  rcases hzero with ⟨c, hc, hc0⟩
  linarith [wg_deriv_I_le 0 (lt_of_le_of_lt (le_min (by linarith [hspec.1]) zero_le_one) hc.1), hc0]

private lemma continuous_wIfn : Continuous wIfn := by
  rw [Metric.continuous_iff]
  intro x eps heps
  have hIx := wIfn_spec x
  have hf_cont : Continuous wF :=
    (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.1.continuous
  have hδ_cont : Continuous wDelta :=
    (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.2.1.continuous
  have hGx_cont : ContinuousAt (fun z ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 z (wIfn x)) x := by
    simp_rw [preyGrowthRate_apply, predationFactor_apply]
    have hfx_nn : 0 ≤ wF x := by linarith [(wF_bounds x).1]
    have hIx_pos : 0 < wIfn x := by linarith [hIx.1]
    have hden : (1 + 2 * wF x * wIfn x) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    fun_prop (disch := exact hden)
  obtain ⟨d, hd, hG_near⟩ := Metric.continuousAt_iff.mp hGx_cont eps heps
  refine ⟨d, hd, fun y hy_dist ↦ ?_⟩
  have hIy := wIfn_spec y
  rw [Real.dist_eq]
  by_cases heq_I : wIfn y = wIfn x
  · rw [heq_I, sub_self, abs_zero]; exact heps
  · have hslope : (1 : ℝ) * |wIfn y - wIfn x| ≤
        |preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn y) -
          preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn x)| := by
      rcases lt_or_gt_of_ne heq_I with hlt | hgt
      · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope
          (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y I) hlt
          (fun c hc ↦ (wg_diff_I (by linarith [hIy.1, hc.1])).continuousAt.continuousWithinAt)
          (fun c hc ↦ (wg_diff_I (by linarith [hIy.1, hc.1])).differentiableWithinAt)
        have hcub := wg_deriv_I_le y (I := c) (by linarith [hIy.1, hc.1])
        have hpos_d : 0 < wIfn x - wIfn y := sub_pos.mpr hlt
        have hprod : preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn x) -
            preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn y) =
            deriv (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y I) c * (wIfn x - wIfn y) := by
          rw [hsl]; field_simp [hpos_d.ne']
        rw [abs_sub_comm (wIfn y) (wIfn x), abs_of_pos hpos_d]
        have hneg_ge : 1 * (wIfn x - wIfn y) ≤
            -(deriv (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y I) c *
              (wIfn x - wIfn y)) := by
          nlinarith
        rw [← hprod] at hneg_ge
        exact hneg_ge.trans (neg_le_abs _) |>.trans (by rw [abs_sub_comm])
      · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope
          (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y I) hgt
          (fun c hc ↦ (wg_diff_I (by linarith [hIx.1, hc.1])).continuousAt.continuousWithinAt)
          (fun c hc ↦ (wg_diff_I (by linarith [hIx.1, hc.1])).differentiableWithinAt)
        have hcub := wg_deriv_I_le y (I := c) (by linarith [hIx.1, hc.1])
        have hpos_d : 0 < wIfn y - wIfn x := sub_pos.mpr hgt
        have hprod : preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn y) -
            preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn x) =
            deriv (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y I) c * (wIfn y - wIfn x) := by
          rw [hsl]; field_simp [hpos_d.ne']
        rw [abs_of_pos hpos_d]
        have hneg_ge : 1 * (wIfn y - wIfn x) ≤
            -(deriv (fun I ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y I) c *
              (wIfn y - wIfn x)) := by
          nlinarith
        rw [← hprod] at hneg_ge
        exact hneg_ge.trans (neg_le_abs _)
    rw [hIy.2.2, zero_sub, abs_neg, one_mul] at hslope
    have hG_diff := hG_near hy_dist
    rw [Real.dist_eq, hIx.2.2, sub_zero] at hG_diff
    linarith

private lemma wEquil_any {L₁ : ℝ} (hL₁ : 0 < L₁) :
    HasPredatorPreyEquilibrium (54 / 25) 2 2 0 L₁ 1 (1 / 2) 2 wF wDelta wIfn := by
  rw [hasPredatorPreyEquilibrium_iff]
  refine ⟨hL₁, one_pos, by norm_num, by norm_num, continuous_wIfn.continuousOn, fun x _ ↦ ?_, ?_⟩
  · exact ⟨(wIfn_spec x).1, (wIfn_spec x).2.1, (wIfn_spec x).2.2, fun I hI ↦ wg_deriv_I_le x hI⟩
  · rw [wIfn_zero]
    have heq : (fun x ↦ predationFactor wF 2 x 1 (wF 0) - wDelta x) =
        fun x ↦ (wF 0 / (1 + 2 * wF 0 * 1) ^ 2) * wF x - wDelta x := by
      ext x; rw [predationFactor_apply]; ring
    rw [heq]
    have hd : HasDerivAt (fun x ↦ (wF 0 / (1 + 2 * wF 0 * 1) ^ 2) * wF x - wDelta x)
        ((wF 0 / (1 + 2 * wF 0 * 1) ^ 2) * wF1 0 - wDelta1 0) 0 :=
      ((hasDerivAt_wF 0).const_mul _).sub (hasDerivAt_wDelta 0)
    rw [hd.deriv]; dsimp [wF, wF1, wDelta1]; norm_num

private noncomputable def wGx (x I : ℝ) : ℝ :=
  -((2 * wF x * wF1 x / (1 + 2 * wF x * I) ^ 3 - wDelta1 x) * I)

private noncomputable def wGI (x I : ℝ) : ℝ :=
  -(2 - wDelta x) + wF x ^ 2 * (2 * wF x * I - 1) / (1 + 2 * wF x * I) ^ 3

private noncomputable def wIfn1 (x : ℝ) : ℝ := -wGx x (wIfn x) / wGI x (wIfn x)

private lemma wGI_le_neg_one (x : ℝ) : wGI x (wIfn x) ≤ -1 := by
  have hf := wF_bounds x
  have hfx0 : 0 ≤ wF x := by linarith [hf.1]
  have hIx0 : 0 ≤ wIfn x := by linarith [(wIfn_spec x).1]
  have hcub := wCubic_ineq (by positivity : 0 ≤ 2 * wF x * wIfn x)
  have hterm : wF x ^ 2 * (2 * wF x * wIfn x - 1) / (1 + 2 * wF x * wIfn x) ^ 3 ≤
      (41 / 20) ^ 2 / 27 := by
    calc wF x ^ 2 * (2 * wF x * wIfn x - 1) / (1 + 2 * wF x * wIfn x) ^ 3
        = wF x ^ 2 * ((2 * wF x * wIfn x - 1) / (1 + 2 * wF x * wIfn x) ^ 3) := by ring
      _ ≤ wF x ^ 2 * (1 / 27) := mul_le_mul_of_nonneg_left hcub (sq_nonneg _)
      _ ≤ (41 / 20) ^ 2 * (1 / 27) := by nlinarith [hf.1, hf.2]
      _ = (41 / 20) ^ 2 / 27 := by ring
  dsimp [wGI]; linarith [(wDelta_bounds x).2]

private lemma hasDerivAt_wIfn (x : ℝ) : HasDerivAt wIfn (wIfn1 x) x := by
  have heq : HasDerivAt wIfn (deriv wIfn x) x :=
    hasDerivAt_preyEquil wRateReg (wEquil_any (by positivity : 0 < |x| + 1))
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hf := hasDerivAt_wF x
  have hδ := hasDerivAt_wDelta x
  have hfx_nn : 0 ≤ wF x := by linarith [(wF_bounds x).1]
  have hIx_nn : 0 ≤ wIfn x := by linarith [(wIfn_spec x).1]
  have hden_ne : 1 + 2 * wF x * wIfn x ≠ 0 := by positivity
  have hD : HasDerivAt (fun y ↦ (1 + 2 * wF y * wIfn y) ^ 2)
      (2 * (1 + 2 * wF x * wIfn x) * (2 * (wF1 x * wIfn x + wF x * deriv wIfn x))) x := by
    have hlin := (((hf.fun_mul heq).const_mul 2).const_add 1).fun_pow 2
    refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hG_d : HasDerivAt (fun y ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn y))
      (wGx x (wIfn x) + wGI x (wIfn x) * deriv wIfn x) x := by
    have hq := (hf.fun_pow 2).fun_div hD (pow_ne_zero 2 hden_ne)
    have hmain := (hasDerivAt_const x (54 / 25 : ℝ)).fun_sub
      (((hq.add_const 2).fun_sub hδ).fun_mul heq)
    refine (hmain.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · rw [preyGrowthRate_apply, predationFactor_apply]; ring
    · dsimp only [wGx, wGI]; simp only [Nat.cast_ofNat]; field_simp [hden_ne]; ring
  have hG_zero : HasDerivAt (fun y ↦ preyGrowthRate wF wDelta (54 / 25) 2 2 y (wIfn y)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (wIfn_spec y).2.2)
  have h0 := hG_d.unique hG_zero
  have hGI_ne : wGI x (wIfn x) ≠ 0 := by linarith [wGI_le_neg_one x]
  have hd_eq : deriv wIfn x = wIfn1 x := by
    dsimp [wIfn1]; field_simp [hGI_ne]; linarith
  exact hd_eq ▸ heq

private noncomputable def wPhi (x : ℝ) : ℝ :=
  deriv (fun z ↦ predationFactor wF 2 z (wIfn x) (wF x) - wDelta z) x * wIfn x

private noncomputable def wPhi1 (x : ℝ) : ℝ :=
  let u := wF x; let u' := wF1 x; let u'' := wF2 x
  let v := wIfn x; let v' := wIfn1 x
  let D := 1 + 2 * u * v
  let c' := (u' * D - 4 * u * (u' * v + u * v')) / D ^ 3
  let g := (u / D ^ 2) * u' - wDelta1 x
  let g' := c' * u' + (u / D ^ 2) * u'' - wDelta2 x
  g' * v + g * v'

private lemma hasDerivAt_wPhi (x : ℝ) : HasDerivAt wPhi (wPhi1 x) x := by
  have heq : wPhi =
      fun y ↦ ((wF y / (1 + 2 * wF y * wIfn y) ^ 2) * wF1 y - wDelta1 y) * wIfn y := by
    ext y; dsimp [wPhi]
    have hfun : (fun z ↦ predationFactor wF 2 z (wIfn y) (wF y) - wDelta z) =
        fun z ↦ (wF y / (1 + 2 * wF y * wIfn y) ^ 2) * wF z - wDelta z := by
      ext z; rw [predationFactor_apply]; ring
    rw [hfun, (((hasDerivAt_wF y).const_mul _).fun_sub (hasDerivAt_wDelta y)).deriv]
  rw [heq]
  have hf := hasDerivAt_wF x; have hf1 := hasDerivAt_wF1 x
  have hδ1 := hasDerivAt_wDelta1 x; have hI := hasDerivAt_wIfn x
  have hfx_nn : 0 ≤ wF x := by linarith [(wF_bounds x).1]
  have hIx_nn : 0 ≤ wIfn x := by linarith [(wIfn_spec x).1]
  have hden_ne : 1 + 2 * wF x * wIfn x ≠ 0 := by positivity
  have hD : HasDerivAt (fun y ↦ (1 + 2 * wF y * wIfn y) ^ 2)
      (2 * (1 + 2 * wF x * wIfn x) * (2 * (wF1 x * wIfn x + wF x * wIfn1 x))) x := by
    have hlin := (((hf.fun_mul hI).const_mul 2).const_add 1).fun_pow 2
    refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hc := hf.fun_div hD (pow_ne_zero 2 hden_ne)
  have hg := (hc.fun_mul hf1).fun_sub hδ1
  refine (hg.fun_mul hI).congr_deriv ?_
  dsimp only [wPhi1]; field_simp [hden_ne]; ring

private lemma continuous_wPhi1 : Continuous wPhi1 := by
  have hF_c : Continuous wF :=
    (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.1.continuous
  have hF1_c : Continuous wF1 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wF1 x).continuousAt
  have hF2_c : Continuous wF2 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wF2 x).continuousAt
  have hD_c : Continuous wDelta :=
    (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.2.1.continuous
  have hD1_c : Continuous wDelta1 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wDelta1 x).continuousAt
  have hD2_c : Continuous wDelta2 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wDelta2 x).continuousAt
  have hI_c : Continuous wIfn := continuous_wIfn
  have hden_ne : ∀ x, 1 + 2 * wF x * wIfn x ≠ 0 := fun x ↦ by
    have := (wF_bounds x).1; have := (wIfn_spec x).1; positivity
  have hGI_ne : ∀ x, wGI x (wIfn x) ≠ 0 := fun x ↦ by linarith [wGI_le_neg_one x]
  have hI1_c : Continuous wIfn1 := by
    rw [continuous_iff_continuousAt]; intro x
    unfold wIfn1 wGx wGI
    fun_prop (disch := first | exact pow_ne_zero 3 (hden_ne x) | exact hGI_ne x)
  rw [continuous_iff_continuousAt]; intro x
  unfold wPhi1
  fun_prop (disch := first | exact pow_ne_zero 2 (hden_ne x) | exact pow_ne_zero 3 (hden_ne x))

private lemma wPhi1_zero_gt : (1 : ℝ) < wPhi1 0 := by
  have hf0 : wF 0 = 2 := by simp [wF]
  have hf10 : wF1 0 = 1 / 10 := by simp [wF1]
  have hf20 : wF2 0 = 0 := by simp [wF2]
  have hd0 : wDelta 0 = 0 := by simp [wDelta]
  have hd10 : wDelta1 0 = 1 / 125 := by simp [wDelta1]
  have hd20 : wDelta2 0 = -2 := by simp [wDelta2]
  have hI0 : wIfn 0 = 1 := wIfn_zero
  have hI10 : wIfn1 0 = 3 / 1190 := by
    dsimp [wIfn1, wGx, wGI]; rw [hf0, hf10, hd0, hd10, hI0]; norm_num
  dsimp [wPhi1]; rw [hf0, hf10, hf20, hd10, hd20, hI0, hI10]; norm_num

private lemma iteratedDeriv2_predationSubDelta (x I C : ℝ) :
    iteratedDeriv 2 (fun y ↦ predationFactor wF 2 y I C - wDelta y) x =
      (C / (1 + 2 * C * I) ^ 2) * wF2 x - wDelta2 x := by
  let c : ℝ := C / (1 + 2 * C * I) ^ 2
  have hfun : (fun y ↦ predationFactor wF 2 y I C - wDelta y) = fun y ↦ c * wF y - wDelta y := by
    ext y; rw [predationFactor_apply]; dsimp [c]; ring
  have hd1 : deriv (fun z ↦ c * wF z - wDelta z) = fun y ↦ c * wF1 y - wDelta1 y := by
    ext y; exact (((hasDerivAt_wF y).const_mul c).sub (hasDerivAt_wDelta y)).deriv
  rw [hfun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (((hasDerivAt_wF1 x).const_mul c).sub (hasDerivAt_wDelta1 x)).deriv

private lemma exists_witness_geometry :
    ∃ (L₁ L₂ L₃ r_M : ℝ) (x_m : ℝ → ℝ → ℝ),
      0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < r_M ∧ r_M < L₁ ∧
      HasPredatorPreyConvexity 2 0 L₁ L₂ L₃ 1 1 wF wDelta wIfn x_m ∧
      (∀ x ∈ Icc (-r_M) r_M, |wIfn x - 1| < L₂ / 2 ∧ |wF x - 2| < L₃ / 2) ∧
      (∀ x ∈ Icc (-r_M) r_M, ∀ I, |I - 1| ≤ L₂ → ∀ C, |C - 2| ≤ L₃ →
        (predationFactor wF 2 x I C + (2 - 1 - wDelta x)) * I ≤
          (54 / 25 : ℝ) * (1 - 2 / (4 : ℝ) ^ 4) - 1 / 4) := by
  have hPhi_nhds : {x : ℝ | (1 : ℝ) ≤ wPhi1 x} ∈ nhds (0 : ℝ) :=
    continuous_wPhi1.continuousAt.eventually (Ici_mem_nhds wPhi1_zero_gt)
  obtain ⟨L1_phi, hL1_phi, hb_phi⟩ := Metric.mem_nhds_iff.mp hPhi_nhds
  let ψ₂ : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.2.2 / (1 + 2 * p.2.2 * p.2.1) ^ 2) * wF2 p.1 - wDelta2 p.1
  have hF2_c : Continuous wF2 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wF2 x).continuousAt
  have hD2_c : Continuous wDelta2 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wDelta2 x).continuousAt
  have hψ2_cont : ContinuousAt ψ₂ (0, 1, 2) := by
    have hden : (1 + 2 * (2 : ℝ) * 1) ^ 2 ≠ 0 := by norm_num
    dsimp [ψ₂]; fun_prop (disch := exact hden)
  have hψ2_0 : ψ₂ (0, 1, 2) = 2 := by dsimp [ψ₂, wF2, wDelta2]; norm_num
  have hψ2_nhds : {p : ℝ × ℝ × ℝ | (1 : ℝ) ≤ ψ₂ p} ∈ nhds (0, 1, 2) :=
    hψ2_cont.eventually (Ici_mem_nhds (by rw [hψ2_0]; norm_num))
  rw [nhds_prod_eq, nhds_prod_eq] at hψ2_nhds
  obtain ⟨s1, hs1, s23, hs23, hsub2_1⟩ := Filter.mem_prod_iff.mp hψ2_nhds
  obtain ⟨s2, hs2, s3, hs3, hsub2_23⟩ := Filter.mem_prod_iff.mp hs23
  obtain ⟨L1_b, hL1_b, hb_x⟩ := Metric.mem_nhds_iff.mp hs1
  obtain ⟨L2_b, hL2_b, hb_I⟩ := Metric.mem_nhds_iff.mp hs2
  obtain ⟨L3_b, hL3_b, hb_C⟩ := Metric.mem_nhds_iff.mp hs3
  let L₁ : ℝ := min L1_phi L1_b
  have hL₁ : 0 < L₁ := lt_min hL1_phi hL1_b
  let gCrit : ℝ × ℝ → ℝ → ℝ := fun p y ↦ (p.2 / (1 + 2 * p.2 * p.1) ^ 2) * wF1 y - wDelta1 y
  have hgCrit_val :
      ∀ p y, gCrit p y = deriv (fun z ↦ predationFactor wF 2 z p.1 p.2 - wDelta z) y :=
    fun p y ↦ by
      have hfun : (fun z ↦ predationFactor wF 2 z p.1 p.2 - wDelta z) =
          fun z ↦ (p.2 / (1 + 2 * p.2 * p.1) ^ 2) * wF z - wDelta z := by
        ext z; rw [predationFactor_apply]; ring
      rw [hfun]; exact (((hasDerivAt_wF y).const_mul _).sub (hasDerivAt_wDelta y)).deriv.symm
  have hgCrit_cont : ∀ y, ContinuousAt (fun p : ℝ × ℝ ↦ gCrit p y) (1, 2) := fun y ↦ by
    have hden : (1 + 2 * (2 : ℝ) * 1) ^ 2 ≠ 0 := by norm_num
    dsimp [gCrit]; fun_prop (disch := exact hden)
  have hgCrit0 : gCrit (1, 2) 0 = 0 := by dsimp [gCrit, wF1, wDelta1]; norm_num
  have hgCrit_diff12 : ∀ y, HasDerivAt (gCrit (1, 2)) (ψ₂ (y, 1, 2)) y := fun y ↦
    ((hasDerivAt_wF1 y).const_mul _).sub (hasDerivAt_wDelta1 y)
  have hgCrit_deriv_ge : ∀ y ∈ Ioo (-L₁) L₁, 1 ≤ deriv (gCrit (1, 2)) y := fun y hy ↦ by
    rw [(hgCrit_diff12 y).deriv]
    have hyb : y ∈ s1 := hb_x (by
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using
        ⟨by linarith [hy.1, min_le_right L1_phi L1_b],
          by linarith [hy.2, min_le_right L1_phi L1_b]⟩)
    exact hsub2_1 (Set.mk_mem_prod hyb (hsub2_23 (Set.mk_mem_prod
      (hb_I (Metric.mem_ball_self hL2_b)) (hb_C (Metric.mem_ball_self hL3_b)))))
  have hg_pos_pt : L₁ / 2 ≤ gCrit (1, 2) (L₁ / 2) := by
    have hmv := (convex_Ioo (-L₁) L₁).mul_sub_le_image_sub_of_le_deriv
      (fun y _ ↦ (hgCrit_diff12 y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hgCrit_diff12 y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [interior_Ioo] at hy; exact hgCrit_deriv_ge y hy)
      0 ⟨by linarith, by linarith⟩ (L₁ / 2) ⟨by linarith, by linarith⟩ (by linarith)
    linarith [hgCrit0]
  have hg_neg_pt : gCrit (1, 2) (-L₁ / 2) ≤ -L₁ / 2 := by
    have hmv := (convex_Ioo (-L₁) L₁).mul_sub_le_image_sub_of_le_deriv
      (fun y _ ↦ (hgCrit_diff12 y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hgCrit_diff12 y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [interior_Ioo] at hy; exact hgCrit_deriv_ge y hy)
      (-L₁ / 2) ⟨by linarith, by linarith⟩ 0 ⟨by linarith, by linarith⟩ (by linarith)
    linarith [hgCrit0]
  have hxm_nhds : {p : ℝ × ℝ | gCrit p (-L₁ / 2) < 0 ∧ 0 < gCrit p (L₁ / 2)} ∈ nhds (1, 2) :=
    (Filter.inter_mem ((hgCrit_cont _).eventually (Iio_mem_nhds (by linarith)))
      ((hgCrit_cont _).eventually (Ioi_mem_nhds (by linarith))))
  rw [nhds_prod_eq] at hxm_nhds
  obtain ⟨t2, ht2, t3, ht3, hsub_xm⟩ := Filter.mem_prod_iff.mp hxm_nhds
  obtain ⟨L2_xm, hL2_xm, hxm_I⟩ := Metric.mem_nhds_iff.mp ht2
  obtain ⟨L3_xm, hL3_xm, hxm_C⟩ := Metric.mem_nhds_iff.mp ht3
  let ψ₅ : ℝ × ℝ × ℝ → ℝ :=
    fun p ↦ (predationFactor wF 2 p.1 p.2.1 p.2.2 + (2 - 1 - wDelta p.1)) * p.2.1
  have hF_c : Continuous wF := (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.1.continuous
  have hD_c : Continuous wDelta :=
    (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.2.1.continuous
  have hψ5_cont : ContinuousAt ψ₅ (0, 1, 2) := by
    have hden : (1 + 2 * (2 : ℝ) * 1) ^ 2 ≠ 0 := by norm_num
    dsimp only [ψ₅]; simp_rw [predationFactor_apply]; fun_prop (disch := exact hden)
  have hψ5_0 : ψ₅ (0, 1, 2) = 29 / 25 := by
    dsimp only [ψ₅]; rw [predationFactor_apply]; dsimp only [wF, wDelta]; norm_num
  have hψ5_nhds : {p : ℝ × ℝ × ℝ | ψ₅ p ≤ 3 / 2} ∈ nhds (0, 1, 2) :=
    hψ5_cont.eventually (Iic_mem_nhds (by rw [hψ5_0]; norm_num))
  rw [nhds_prod_eq, nhds_prod_eq] at hψ5_nhds
  obtain ⟨u1, hu1, u23, hu23, hsub5_1⟩ := Filter.mem_prod_iff.mp hψ5_nhds
  obtain ⟨u2, hu2, u3, hu3, hsub5_23⟩ := Filter.mem_prod_iff.mp hu23
  obtain ⟨rM_a5, hrM_a5, ha5_x⟩ := Metric.mem_nhds_iff.mp hu1
  obtain ⟨L2_a5, hL2_a5, ha5_I⟩ := Metric.mem_nhds_iff.mp hu2
  obtain ⟨L3_a5, hL3_a5, ha5_C⟩ := Metric.mem_nhds_iff.mp hu3
  let L₂ : ℝ := min L2_b (min L2_xm (L2_a5 / 2))
  let L₃ : ℝ := min L3_b (min L3_xm (L3_a5 / 2))
  have hL₂ : 0 < L₂ := lt_min hL2_b (lt_min hL2_xm (half_pos hL2_a5))
  have hL₃ : 0 < L₃ := lt_min hL3_b (lt_min hL3_xm (half_pos hL3_a5))
  have hxm_root : ∀ I, |I - 1| < L₂ → ∀ C, |C - 2| < L₃ →
      ∃ x ∈ Ioo (-L₁) L₁, gCrit (I, C) x = 0 := fun I hI C hC ↦ by
    have hp : (I, C) ∈ {p : ℝ × ℝ | gCrit p (-L₁ / 2) < 0 ∧ 0 < gCrit p (L₁ / 2)} :=
      hsub_xm (Set.mk_mem_prod
        (hxm_I (by simpa [Metric.mem_ball, Real.dist_eq] using
          hI.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
        (hxm_C (by simpa [Metric.mem_ball, Real.dist_eq] using
          hC.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
    have hg_cont : Continuous (gCrit (I, C)) :=
      ((continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_wF1 y).continuousAt).const_mul _).sub
        (continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_wDelta1 y).continuousAt)
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc (by linarith : -L₁ / 2 ≤ L₁ / 2)
      hg_cont.continuousOn ⟨hp.1.le, hp.2.le⟩
    exact ⟨x, ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩, hx_eq⟩
  classical
  let x_m : ℝ → ℝ → ℝ := fun I C ↦
    if hp : |I - 1| < L₂ ∧ |C - 2| < L₃ then Classical.choose (hxm_root I hp.1 C hp.2) else 0
  have hconv : HasPredatorPreyConvexity 2 0 L₁ L₂ L₃ 1 1 wF wDelta wIfn x_m := by
    rw [hasPredatorPreyConvexity_iff]
    refine ⟨hL₁, hL₂, hL₃, one_pos, one_pos, ?_, ?_, ?_⟩
    · intro x hx I hI C hC
      rw [iteratedDeriv2_predationSubDelta]
      have hx_b : x ∈ s1 := hb_x (by
        simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using
          ⟨by linarith [hx.1, min_le_right L1_phi L1_b],
            by linarith [hx.2, min_le_right L1_phi L1_b]⟩)
      have hI_b : I ∈ s2 := hb_I (by
        simpa [Metric.mem_ball, Real.dist_eq, wIfn_zero] using hI.trans_le (min_le_left _ _))
      have hC_b : C ∈ s3 := hb_C (by
        have hf0 : wF 0 = 2 := by simp [wF]
        simpa [Metric.mem_ball, Real.dist_eq, hf0] using hC.trans_le (min_le_left _ _))
      exact hsub2_1 (Set.mk_mem_prod hx_b (hsub2_23 (Set.mk_mem_prod hI_b hC_b)))
    · intro I hI C hC
      rw [wIfn_zero] at hI
      rw [show wF 0 = 2 by simp [wF]] at hC
      dsimp only [x_m]
      split_ifs with h
      · have hcs := Classical.choose_spec (hxm_root I hI C hC)
        exact ⟨⟨by linarith [hcs.1.1], by linarith [hcs.1.2]⟩,
          (hgCrit_val (I, C) _).symm.trans hcs.2⟩
      · exact absurd ⟨hI, hC⟩ h
    · intro x hx y hy hxy
      have hPhi_eq : ∀ z,
          deriv (fun w ↦ predationFactor wF 2 w (wIfn z) (wF z) - wDelta w) z * wIfn z =
          wPhi z := fun _ ↦ rfl
      rw [hPhi_eq y, hPhi_eq x]
      have hsub_phi : Ioo (0 - L₁) (0 + L₁) ⊆ Metric.ball (0 : ℝ) L1_phi := fun z hz ↦ by
        simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using
          ⟨by linarith [hz.1, min_le_left L1_phi L1_b], by linarith [hz.2, min_le_left L1_phi L1_b]⟩
      have hmv := (convex_Ioo (0 - L₁) (0 + L₁)).mul_sub_le_image_sub_of_le_deriv
        (fun z _ ↦ (hasDerivAt_wPhi z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hasDerivAt_wPhi z).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ by
          rw [(hasDerivAt_wPhi z).deriv]
          exact hb_phi (hsub_phi (interior_subset hz)))
        x hx y hy hxy
      linarith
  obtain ⟨rM_I, hrM_I, hI_ball⟩ := Metric.continuousAt_iff.mp continuous_wIfn.continuousAt
    (L₂ / 2) (half_pos hL₂)
  obtain ⟨rM_f, hrM_f, hf_ball⟩ := Metric.continuousAt_iff.mp hF_c.continuousAt
    (L₃ / 2) (half_pos hL₃)
  let r_M : ℝ := min (L₁ / 2) (min (rM_a5 / 2) (min (rM_I / 2) (rM_f / 2)))
  have hr_M : 0 < r_M := lt_min (half_pos hL₁)
    (lt_min (half_pos hrM_a5) (lt_min (half_pos hrM_I) (half_pos hrM_f)))
  have hrM_lt : r_M < L₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hL₁)
  refine ⟨L₁, L₂, L₃, r_M, x_m, hL₁, hL₂, hL₃, hr_M, hrM_lt, hconv, fun x hx ↦ ?_,
    fun x hx I hI C hC ↦ ?_⟩
  · have hx_abs : |x| ≤ r_M := abs_le.mpr hx
    have hxI : dist x 0 < rM_I := by
      rw [Real.dist_eq, sub_zero]
      exact hx_abs.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))) (half_lt_self hrM_I))
    have hxf : dist x 0 < rM_f := by
      rw [Real.dist_eq, sub_zero]
      exact hx_abs.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))) (half_lt_self hrM_f))
    refine ⟨?_, ?_⟩
    · simpa [Real.dist_eq, wIfn_zero] using hI_ball hxI
    · simpa [Real.dist_eq, show wF 0 = 2 by simp [wF]] using hf_ball hxf
  · have hx_b : x ∈ u1 := ha5_x (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hx).trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self hrM_a5)))
    have hI_b : I ∈ u2 := ha5_I (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hI.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (half_lt_self hL2_a5)))
    have hC_b : C ∈ u3 := ha5_C (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hC.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (half_lt_self hL3_a5)))
    have hle := hsub5_1 (Set.mk_mem_prod hx_b (hsub5_23 (Set.mk_mem_prod hI_b hC_b)))
    change (predationFactor wF 2 x I C + (2 - 1 - wDelta x)) * I ≤ 3 / 2 at hle
    linarith [show (3 / 2 : ℝ) ≤ (54 / 25 : ℝ) * (1 - 2 / (4 : ℝ) ^ 4) - 1 / 4 by norm_num]

/-- Concrete, non-degenerate `C³` non-vacuity witness for the reduced predator-prey system:
constructs global classical solutions `n ε` (`ε ∈ (0, 1)`) on
`f(x) = 2 + (1 / 10) * x / (1 + x ^ 2)` and
`δ(x) = (1 / 125) * x / (1 + x ^ 2) - x ^ 2 / (1 + x ^ 2)`, with `r₁ = 54 / 25`, `κ₁ = 2`,
`h = 2`, `κ_star = 1`, `x_star = 0`, and initial data `n₀ ε x = I_fn x₀ * approxGaussianDens ε x₀ x`
(`x₀ = r_M / 2 > 0`), verifies joint satisfiability of `HasPredatorPreyRateRegularity`,
`HasPredatorPreyEquilibrium`, `HasPredatorPreyConvexity`, `HasPredatorPreyPolyGrowth`,
`HasPredatorPreyInitialData`, and `HasPredatorPreyInitialConcentration` along with non-degeneracy
(`deriv f 0 ≠ 0`, `deriv δ 0 ≠ 0`, `deriv I_fn 0 ≠ 0`, `x₀ ≠ 0`, `Z₀ 1 ≠ Z₀ 0`), and explicitly
instantiates `theorem_predatorPrey_main`. -/
theorem predatorPrey_nonvacuity_witness :
    let f : ℝ → ℝ := fun x ↦ 2 + (1 / 10 : ℝ) * x / (1 + x ^ 2)
    let δ : ℝ → ℝ := fun x ↦ (1 / 125 : ℝ) * x / (1 + x ^ 2) - x ^ 2 / (1 + x ^ 2)
    ∃ (I_fn : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ)
      (L₁ L₂ L₃ r_M x₀ : ℝ) (n₀ : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (C₂ : ℝ → ℝ)
      (Z₀ : ℝ → ℝ)
      (hρ_nn : ∀ t > 0, 0 ≤ I_fn (Z₀ t))
      (hρ_cont : ContinuousOn (fun t ↦ I_fn (Z₀ t)) (Set.Ioi 0))
      (hZ₀_cont : ContinuousOn Z₀ (Set.Ioi 0))
      (hsol : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        IsPredatorPreySolution ε (54 / 25) 2 2 f δ (n₀ ε) (n ε))
      (ε₀_W K_W ε₀_ρ K_ρ : ℝ),
      0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < r_M ∧ r_M < L₁ ∧ |x₀ - 0| < r_M ∧
      0 < ε₀_W ∧ 0 < K_W ∧ 0 < ε₀_ρ ∧ 0 < K_ρ ∧
      f 0 = 2 ∧ deriv f 0 = 1 / 10 ∧ deriv f 0 ≠ 0 ∧
      δ 0 = 0 ∧ deriv δ 0 = 1 / 125 ∧ deriv δ 0 ≠ 0 ∧
      I_fn 0 = 1 ∧ deriv I_fn 0 = 3 / 1190 ∧ deriv I_fn 0 ≠ 0 ∧
      x₀ ≠ 0 ∧ Z₀ 1 ≠ Z₀ 0 ∧
      HasPredatorPreyRateRegularity (54 / 25) 2 2 1 f δ ∧
      HasPredatorPreyEquilibrium (54 / 25) 2 2 0 L₁ 1 (1 / 2) 2 f δ I_fn ∧
      HasPredatorPreyConvexity 2 0 L₁ L₂ L₃ 1 1 f δ I_fn x_m ∧
      HasPredatorPreyPolyGrowth 2 20 f δ ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 →
        HasPredatorPreyInitialData 0 L₁ x₀ 0 0 ε I_fn (n ε) ∧
        HasPredatorPreyInitialConcentration (54 / 25) 2 2 1 0 L₁ L₂ L₃ r_M (1 / 4)
          ((2 : ℝ) ^ 4 * gaussianEvenMoment 4) (C₂ ε) 1 2 4 ε f δ I_fn (n ε)) ∧
      IsLimitingPredatorPreyTrait 2 0 L₁ x₀ f δ I_fn Z₀ ∧
      (∀ Z, IsLimitingPredatorPreyTrait 2 0 L₁ x₀ f δ I_fn Z → ∀ t ≥ 0, Z t = Z₀ t) ∧
      (∀ t ≥ 0, |Z₀ t - 0| ≤ |x₀ - 0| * Real.exp (-1 * t)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < min 1 ε₀_W → ∀ t ≥ 0,
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t)
          (approxGaussianMeasure ε (Z₀ t))).toReal ≤
          K_W * ((TauCeti.wassersteinEDist 1 (traitMeasure (n ε) 0)
            (approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - (1 / 2 : ℝ)))) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < min 1 ε₀_ρ → ∀ t ≥ ε ^ (3 / 2 : ℝ),
        |popSize (n ε) t - I_fn (Z₀ t)| ≤ K_ρ * ε ^ (1 - (1 / 2 : ℝ))) ∧
      Tendsto
        (fun ε ↦ if h : 0 < ε ∧ ε < 1 then popMeasureCurve
            (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp (hsol h.1 h.2))
          else limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)
        (𝓝[>] (0 : ℝ))
        (𝓝 (limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)) := by
  intro f δ
  obtain ⟨L₁, L₂, L₃, r_M, x_m, hL₁, hL₂, hL₃, hr_M, hrM_lt, hconv, hcont_box, ha5_box⟩ :=
    exists_witness_geometry
  have hf_eq : f = wF := rfl
  have hδ_eq : δ = wDelta := rfl
  have heq := wEquil_any hL₁
  let x₀ : ℝ := r_M / 2
  have hx₀_pos : 0 < x₀ := half_pos hr_M
  have hx₀_lt : |x₀ - 0| < r_M := by
    rw [sub_zero, abs_of_pos hx₀_pos]; exact half_lt_self hr_M
  have hx₀_Ioo : x₀ ∈ Ioo (0 - L₁) (0 + L₁) := by
    have := hx₀_lt.trans hrM_lt
    rcases abs_lt.mp this with ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩
  let n₀ : ℝ → ℝ → ℝ := fun ε x ↦ wIfn x₀ * approxGaussianDens ε x₀ x
  have hIx₀ : 0 < wIfn x₀ := lt_trans (by norm_num) (wIfn_spec x₀).1
  have hex_sol : ∀ ε : ℝ, 0 < ε → ∃ n_ε : ℝ → ℝ → ℝ,
      IsPredatorPreySolution ε (54 / 25) 2 2 wF wDelta (n₀ ε) n_ε := fun ε hε ↦ by
    obtain ⟨C, hC, htail⟩ := approxGaussianDens_le_mul_exp_neg_abs hε x₀ one_pos
    exact exists_isPredatorPreySolution_of_bounded_rates hε (by norm_num) (by norm_num)
      (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.1.continuous
      (fun x ↦ by linarith [(wF_bounds x).1])
      ⟨3, by norm_num, fun x ↦ by linarith [(wF_bounds x).2]⟩
      (hasPredatorPreyRateRegularity_iff.mp wRateReg).2.2.2.2.2.1.continuous
      (fun x ↦ by linarith [(wDelta_bounds x).2])
      ⟨4, by norm_num, fun x ↦ by linarith [(wDelta_bounds x).1]⟩
      (continuous_const.mul (continuous_approxGaussianDens ε x₀))
      (fun x ↦ mul_nonneg hIx₀.le (approxGaussianDens_nonneg ε x₀ x))
      (by
        dsimp only [n₀]
        rw [integral_const_mul, integral_approxGaussianDens_eq_one hε x₀, mul_one]; exact hIx₀)
      ⟨1, one_pos, wIfn x₀ * C, mul_nonneg hIx₀.le hC, fun x ↦ by
        dsimp only [n₀]
        calc wIfn x₀ * approxGaussianDens ε x₀ x ≤ wIfn x₀ * (C * Real.exp (-1 * |x|)) :=
              mul_le_mul_of_nonneg_left (htail x) hIx₀.le
          _ = wIfn x₀ * C * Real.exp (-1 * |x|) := by ring⟩
  classical
  let n : ℝ → ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε then Classical.choose (hex_sol ε h) else fun _ _ ↦ 0
  have hsol : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      IsPredatorPreySolution ε (54 / 25) 2 2 wF wDelta (n₀ ε) (n ε) := fun {ε} hε _ ↦ by
    dsimp only [n]; split_ifs; exact Classical.choose_spec (hex_sol ε hε)
  have hq0 : ∀ {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (x : ℝ),
      traitDist (n ε) x 0 = approxGaussianDens ε x₀ x := fun hε hε1 x ↦
    traitDist_eq_approxGaussianDens_of_mul hε hIx₀
      (fun y ↦ (isPredatorPreySolution_iff.mp (hsol hε hε1)).2.2.2.2.2.1 y) x
  have hA3 : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      HasPredatorPreyInitialData 0 L₁ x₀ 0 0 ε wIfn (n ε) := fun {ε} hε hε1 ↦ by
    rw [hasPredatorPreyInitialData_iff]
    refine ⟨le_rfl, le_rfl, hx₀_Ioo, ?_, ?_⟩
    · rw [meanTrait_of_approxGaussianDens hε (hq0 hε hε1)]; simp
    · have hpop0 : popSize (n ε) 0 = wIfn x₀ := by
        rw [popSize_apply]
        have heq_y : (fun y ↦ n ε y 0) = fun y ↦ wIfn x₀ * approxGaussianDens ε x₀ y := by
          ext y; exact (isPredatorPreySolution_iff.mp (hsol hε hε1)).2.2.2.2.2.1 y
        rw [heq_y, integral_const_mul, integral_approxGaussianDens_eq_one hε x₀, mul_one]
      rw [hpop0]; simp
  have hC2_ex : ∀ {ε : ℝ}, 0 < ε →
      ∃ C ≥ 0, ∀ x, approxGaussianDens ε x₀ x ≤ C * Real.exp (-1 * |x|) := fun hε ↦
    approxGaussianDens_le_mul_exp_neg_abs hε x₀ one_pos
  let C₂ : ℝ → ℝ := fun ε ↦ if h : 0 < ε then Classical.choose (hC2_ex h) else 0
  have hA5 : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      HasPredatorPreyInitialConcentration (54 / 25) 2 2 1 0 L₁ L₂ L₃ r_M (1 / 4)
        ((2 : ℝ) ^ 4 * gaussianEvenMoment 4) (C₂ ε) 1 2 4 ε wF wDelta wIfn (n ε) :=
    fun {ε} hε hε1 ↦ by
      rw [hasPredatorPreyInitialConcentration_iff]
      have hC2_spec : 0 ≤ C₂ ε ∧ ∀ x, approxGaussianDens ε x₀ x ≤ C₂ ε * Real.exp (-1 * |x|) := by
        dsimp only [C₂]; split_ifs; exact Classical.choose_spec (hC2_ex hε)
      refine ⟨by norm_num, by norm_num, by norm_num,
        mul_nonneg (by positivity) (gaussianEvenMoment_nonneg 4), hC2_spec.1, one_pos, hr_M,
        hrM_lt, ?_, fun x hx ↦ ?_, ?_, fun x ↦ ?_, fun x hx I hI C hC ↦ ?_⟩
      · rw [meanTrait_of_approxGaussianDens hε (hq0 hε hε1)]; exact hx₀_lt
      · simpa [wIfn_zero, show wF 0 = 2 by simp [wF]] using
          hcont_box x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact (centralMoment_even_of_approxGaussianDens hε (hq0 hε hε1) 4).le
      · rw [hq0 hε hε1 x]; exact hC2_spec.2 x
      · rw [wIfn_zero] at hI; rw [show wF 0 = 2 by simp [wF]] at hC
        exact ha5_box x ⟨by linarith [hx.1], by linarith [hx.2]⟩ I hI C hC
  let popCurve : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ) := fun ε ↦
    if h : 0 < ε ∧ ε < 1 then popMeasureCurve
      (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp (hsol h.1 h.2))
    else popMeasureCurve
      (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp
        (hsol (ε := 1 / 2) (by norm_num) (by norm_num)))
  obtain ⟨Z₀, hZ₀, huniq, hexp, hρ_nn, hρ_cont, hZ₀_cont,
      ε₀_W, K_W, ε₀_ρ, K_ρ, hε₀_W, hKW_pos, hε₀_ρ, hKρ_pos, hW_bd, hρ_bd, hmeas⟩ :=
    theorem_predatorPrey_main (θ := 1 / 2) (β := 3 / 2) (ε_init := 1)
      wRateReg heq hconv wPolyGrowth (by norm_num) (by norm_num) hr_M hrM_lt hx₀_lt
      (by norm_num) (mul_nonneg (by positivity) (gaussianEvenMoment_nonneg 4)) le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) one_pos hsol hA3 hA5 (popCurve := popCurve)
      (fun hε hε1 ↦ by
        dsimp only [popCurve]
        split_ifs with h
        · rfl
        · exact absurd ⟨hε, hε1⟩ h)
  have hZ₀_ne : Z₀ 1 ≠ Z₀ 0 := by
    have h1 := hexp 1 zero_le_one
    have hexp_lt : Real.exp (-1 * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    intro heq1
    rw [heq1, (isLimitingPredatorPreyTrait_iff.mp hZ₀).1, sub_zero,
      abs_of_pos hx₀_pos] at h1
    linarith [mul_lt_of_lt_one_right hx₀_pos hexp_lt]
  have hf_d0 : deriv wF 0 = 1 / 10 := by
    rw [(hasDerivAt_wF 0).deriv]; dsimp [wF1]; norm_num
  have hδ_d0 : deriv wDelta 0 = 1 / 125 := by
    rw [(hasDerivAt_wDelta 0).deriv]; dsimp [wDelta1]; norm_num
  have hI_d0 : deriv wIfn 0 = 3 / 1190 := by
    rw [(hasDerivAt_wIfn 0).deriv]; dsimp [wIfn1, wGx, wGI, wF, wF1, wDelta, wDelta1]
    rw [wIfn_zero]; norm_num
  have hmeas' :
      Tendsto
        (fun ε ↦ if h : 0 < ε ∧ ε < 1 then popMeasureCurve
            (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp (hsol h.1 h.2))
          else limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)
        (𝓝[>] (0 : ℝ))
        (𝓝 (limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)) := by
    refine hmeas.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    dsimp only [popCurve]; split_ifs with h
    · rfl
    · exact absurd hε h
  refine ⟨wIfn, x_m, L₁, L₂, L₃, r_M, x₀, n₀, n, C₂, Z₀, hρ_nn, hρ_cont, hZ₀_cont, hsol,
    ε₀_W, K_W, ε₀_ρ, K_ρ, hL₁, hL₂, hL₃, hr_M, hrM_lt, hx₀_lt, hε₀_W, hKW_pos, hε₀_ρ, hKρ_pos,
    show wF 0 = 2 from by simp [wF], show deriv wF 0 = 1 / 10 from hf_d0,
    show deriv wF 0 ≠ 0 from by rw [hf_d0]; norm_num,
    show wDelta 0 = 0 from by simp [wDelta], show deriv wDelta 0 = 1 / 125 from hδ_d0,
    show deriv wDelta 0 ≠ 0 from by rw [hδ_d0]; norm_num,
    wIfn_zero, hI_d0, by rw [hI_d0]; norm_num,
    hx₀_pos.ne', hZ₀_ne, wRateReg, heq, hconv, wPolyGrowth,
    fun hε hε1 ↦ ⟨hA3 hε hε1, hA5 hε hε1⟩, hZ₀, huniq, hexp, hW_bd, hρ_bd, hmeas'⟩

end Papers.arxiv_2501_07379
