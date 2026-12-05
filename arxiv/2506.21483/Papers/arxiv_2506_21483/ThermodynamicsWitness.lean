module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Copyright (c) 2026 The Formal Papers contributors. All rights reserved. Apache-2.0 LICENSE. -/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2506_21483.Equivalences
public import Papers.arxiv_2506_21483.Initialization
public import Papers.arxiv_2506_21483.Jacobians
public import Papers.arxiv_2506_21483.Thermodynamics
public import Papers.arxiv_2506_21483.ThermodynamicsReduction
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Intended-Domain Non-Vacuity Witness for `realColumnLaws` (`arXiv:2506.21483v1`)

Concrete binary (`S = 2, C = 2`) non-degenerate intended-domain witnesses inhabiting `LawsC1On`,
`SolvesBasic`, `SolvesModBasic`, `SolvesUnpert`, `SolvesAlternative`, `SolvesPerturbed` (with
uniform `δ = 10⁻⁶`), `regularity_of_perturbed_system` (`IsUnit (coordJacobian ...)`),
`SolvesRelaxed` (`slack ≠ 0`), `SolvesRelaxedBvp` + `auxiliary_ivp_satisfies_apparatus_ic`,
and `outerLoop_stationary_sol_of_feasible` (`InnerLoopStageEqs`, `InnerLoopBubbleSum`) for
`realColumnLaws`.

## Main declarations

* `Papers.arxiv_2506_21483.intended_domain_nonvacuity_realColumnLaws`: joint concrete witness
  with non-ideal NRTL (`a₀₁ = a₁₀ = 1`), DIPPR 100 (`C_{1i} = 100`), linear holdup
  (`n_ref = 4.2, B_ref = 5, h = 1`), `ε = 1/2`, `P₀ = 101330`, and `T^* = 350`.
* `Papers.arxiv_2506_21483.intended_domain_auxiliary_ivp_witness`: concrete `SolvesRelaxedBvp`
  trajectory on `[t_pre, 0]` (`t_pre = -10⁻⁸`) matching `witPertTraj` at `t = 0` and preserving
  `(n^{app,0}, x^{app,0})` via `auxiliary_ivp_satisfies_apparatus_ic`.
* `Papers.arxiv_2506_21483.intended_domain_outerLoop_witness`: concrete `S = 2, C = 2`
  stationary outer-loop witness inhabiting `InnerLoopStageEqs`, `InnerLoopBubbleSum`, strict pot
  feasibility `0 < n^0`, `outerLoopApparatusComp = x^{app,0}`, and
  `outerLoop_stationary_sol_of_feasible`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Sections 2.2–2.4, Section 3,
  Appendix A.1, Appendix A.5.1, and Appendix A.6.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators

section NonvacuityWitness

private noncomputable def witNrtl : NrtlParams 2 :=
  ⟨fun i j ↦ if i = j then 0 else 1, fun _ _ ↦ 0⟩
private noncomputable def witAlpha : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ defaultAlpha
private def witDippr : Fin 2 → Dippr100Params := fun _ ↦ ⟨100, 0, 0, 0, 0⟩
private def witHoldup : LinearHoldupParams := ⟨4.2, 5, 1⟩
private noncomputable def witP0 : ℝ := 101330
private noncomputable def witRgas : ℝ := 831 / 100
private noncomputable def witTstar : ℝ := 350
private noncomputable def witHvap : ℝ := 3500 * witRgas
private noncomputable def witXhalf : Fin 2 → ℝ := fun _ ↦ 1 / 2
private noncomputable def witAntoine (shift : ℝ) : Fin 2 → AntoineParams := fun i ↦
  ⟨Real.log witP0 + 10 - nrtlLogGamma witNrtl witAlpha i witTstar witXhalf + shift,
    -3500, 0, 0, 0, 0, 0⟩

private lemma witXhalf_inSimplex :
    witXhalf ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun _ ↦ by norm_num [witXhalf], ?_⟩
  rw [Fin.sum_univ_two]; norm_num [witXhalf]

private lemma witXhalf_sum : (∑ i : Fin 2, witXhalf i) = 1 :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp witXhalf_inSimplex).2

private lemma witNrtl_gamma_const (i : Fin 2) (T : ℝ) :
    nrtlGamma witNrtl witAlpha i T witXhalf = nrtlGamma witNrtl witAlpha i witTstar witXhalf := by
  have htau : ∀ r s : Fin 2, nrtlTau witNrtl r s T = nrtlTau witNrtl r s witTstar := fun r s ↦ by
    rw [nrtlTau_def, nrtlTau_def]; split_ifs <;> simp [witNrtl]
  have hg : ∀ r s : Fin 2, nrtlG witNrtl witAlpha r s T = nrtlG witNrtl witAlpha r s witTstar :=
    fun r s ↦ by rw [nrtlG_def, nrtlG_def, htau r s]
  rw [nrtlGamma_def, nrtlGamma_def, nrtlLogGamma_def, nrtlLogGamma_def]; simp only [htau, hg]

private lemma witAntoine_fvle (shift : ℝ) (i : Fin 2) {T : ℝ} (hT : T ≠ 0) :
    (realColumnLaws (witAntoine shift) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2).fvle
      i witP0 T witXhalf = (1 / 2) * Real.exp (10 - 3500 / T + shift) := by
  change raoultFvle (witAntoine shift) witNrtl witAlpha i witP0 T witXhalf = _
  rw [raoultFvle_def, psat_def, witNrtl_gamma_const, nrtlGamma_def]
  simp only [witAntoine, zero_add, zero_mul, add_zero]
  have hP0 : (0 : ℝ) < witP0 := by norm_num [witP0]
  have harg : Real.log witP0 + 10 - nrtlLogGamma witNrtl witAlpha i witTstar witXhalf + shift +
      (-3500 : ℝ) / T = Real.log witP0 + (10 - 3500 / T + shift) -
        nrtlLogGamma witNrtl witAlpha i witTstar witXhalf := by ring
  rw [harg, Real.exp_sub, Real.exp_add, Real.exp_log hP0]
  have hne : Real.exp (nrtlLogGamma witNrtl witAlpha i witTstar witXhalf) ≠ 0 :=
    (Real.exp_pos _).ne'
  change _ / witP0 * _ * (1 / 2) = _; field_simp [hne, hP0.ne']

private lemma witAntoine_hvap (shift : ℝ) (i : Fin 2) {T : ℝ} (hT : T ≠ 0) :
    clausiusClapeyronHvap (witAntoine shift i) witRgas T = witHvap := by
  have hCT : (witAntoine shift i).C + T ≠ 0 := by simpa [witAntoine] using hT
  rw [clausiusClapeyronHvap_eq (witAntoine shift i) witRgas hT hCT]
  simp only [witAntoine, zero_add, zero_mul, add_zero, neg_neg, zero_div]
  change witRgas * T ^ 2 * (3500 / T ^ 2) = 3500 * witRgas; field_simp [hT]

private lemma witDippr_fhl (shift : ℝ) (T : ℝ) (x : Fin 2 → ℝ) :
    (realColumnLaws (witAntoine shift) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2).fhl
      T x = (x 0 + x 1) * (100 * (T - 350)) := by
  change ∑ i : Fin 2, x i * liquidEnthalpy (witDippr i) witTstar T = _
  rw [Fin.sum_univ_two]; simp_rw [liquidEnthalpy_eq_poly, witDippr, witTstar]; ring

private lemma wit_fhv (shift : ℝ) {T : ℝ} (hT : T ≠ 0) (y : Fin 2 → ℝ) :
    (realColumnLaws (witAntoine shift) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2).fhv
      T y = (y 0 + y 1) * (100 * (T - 350) + witHvap) := by
  change ∑ i : Fin 2, y i * vaporEnthalpy (witAntoine shift i) (witDippr i) witTstar witRgas T = _
  rw [Fin.sum_univ_two]; simp_rw [vaporEnthalpy_def, liquidEnthalpy_eq_poly,
    witAntoine_hvap shift _ hT, witDippr, witTstar]; ring

private lemma wit_linearHoldup_eq (L : ℝ) : linearHoldup witHoldup 2 L = (756 / 25) * L := by
  rw [linearHoldup_def, cHoldup_def]; norm_num [witHoldup]

private lemma wit_derivHold_eq (shift : ℝ) (L : ℝ) : derivHold (realColumnLaws (witAntoine shift)
    witNrtl witAlpha witDippr witTstar witRgas witHoldup 2) L = 756 / 25 := by
  rw [derivHold_def]; exact (hasDerivAt_linearHoldup witHoldup 2 L).deriv.trans
    (by rw [cHoldup_def]; norm_num [witHoldup])

private lemma wit_hasDerivWithinAt_affine (a b t : ℝ) (I : Set ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ a + b * s) b I t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
    convert ((hasDerivAt_id' t).const_mul b).const_add a using 1; rw [mul_one]
  exact h1.hasDerivWithinAt

private lemma wit_sum_partialTvle_unpert : (∑ i : Fin 2, partialTvle (realColumnLaws
    (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2) i witP0 350 witXhalf) =
    1 / 35 := by
  have hterm : ∀ i : Fin 2, partialTvle (realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr
      witTstar witRgas witHoldup 2) i witP0 350 witXhalf = 1 / 70 := fun i ↦ by
    rw [partialTvle_def]
    have hev : (fun t : ℝ ↦ (realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar
        witRgas witHoldup 2).fvle i witP0 t witXhalf) =ᶠ[nhds 350]
        fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 - 3500 / t) := by
      filter_upwards [isOpen_ne.mem_nhds (by norm_num : (350 : ℝ) ≠ 0)] with t ht
      rw [witAntoine_fvle 0 i ht, add_zero]
    have hdiv : HasDerivAt (fun t : ℝ ↦ (3500 : ℝ) / t) (-(1 / 35)) 350 := by
      convert (hasDerivAt_const (350 : ℝ) (3500 : ℝ)).fun_div (hasDerivAt_id' 350)
        (by norm_num) using 1; norm_num
    have hexp : HasDerivAt (fun t : ℝ ↦ 10 - 3500 / t) (1 / 35) 350 := by
      convert (hasDerivAt_const (350 : ℝ) (10 : ℝ)).fun_sub hdiv using 1; norm_num
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 - 3500 / t)) (1 / 70) 350 := by
      convert (HasDerivAt.exp hexp).const_mul (1 / 2 : ℝ) using 1; norm_num
    rw [hev.deriv_eq]; exact hd.deriv
  rw [Fin.sum_univ_two, hterm 0, hterm 1]; norm_num

private noncomputable def witUnpertTraj : ColumnTrajectory 2 2 where
  n j t := if j.val = 0 then 10 + (-1 / 2) * t else linearHoldup witHoldup 2 (1 / 2)
  x _ _ _ := 1 / 2; y _ _ _ := 1 / 2; H _ _ := 0; T _ _ := 350; L _ _ := 1 / 2; V _ _ := 1

private lemma wit_solvesModBasic : SolvesModBasic
    (realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2)
    (constCtrl (1 / 2) witP0 witHvap 350) witUnpertTraj (Set.Ioo 0 1) := by
  let laws := realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2
  let ctrl := constCtrl (1 / 2) witP0 witHvap 350
  have h0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
  have h1 : (1 : Fin 2) = ⟨2 - 1, by decide⟩ := rfl
  refine ⟨fun j t _ ↦ ?_, fun j i t _ ↦ ?_, fun j t _ ↦ ?_, fun _ _ _ ↦ witXhalf_sum,
    fun j i _ _ ↦ ?_, fun j _ _ ↦ ?_, fun j _ _ ↦ by fin_cases j; rfl⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [show witUnpertTraj.n 0 = fun s ↦ 10 + (-1 / 2) * s from rfl,
        show totMoleRHS ctrl witUnpertTraj 0 t = -1 / 2 from by
          rw [totMoleRHS_def, h0, totMoleVal_pot (by decide)]
          norm_num [ctrl, constCtrl_eps, witUnpertTraj]]
      exact wit_hasDerivWithinAt_affine 10 (-1 / 2) t (Set.Ioo 0 1)
    · rw [show witUnpertTraj.n 1 = fun _ ↦ linearHoldup witHoldup 2 (1 / 2) from rfl,
        show totMoleRHS ctrl witUnpertTraj 1 t = 0 from by
          rw [totMoleRHS_def, h1, totMoleVal_head (by decide)]
          norm_num [ctrl, constCtrl_eps, witUnpertTraj]]
      exact hasDerivWithinAt_const t (Set.Ioo 0 1) _
  · rw [show compMoleRHS ctrl witUnpertTraj 0 j i t = 0 from by
      rw [compMoleRHS_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [h0, compNumVal_pot (S := 2) (by decide)]; simp [witUnpertTraj]
      · rw [h1, compNumVal_head (S := 2) (by decide)]; simp [witUnpertTraj]]
    exact hasDerivWithinAt_const t (Set.Ioo 0 1) _
  · rw [show enthRHS laws ctrl witUnpertTraj j t = 0 from by
      rw [enthRHS_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [h0, enthVal_pot (by decide)]
        change 1 / 2 * laws.fhl 350 witXhalf - 1 * laws.fhv 350 witXhalf + witHvap = 0
        rw [witDippr_fhl, wit_fhv _ (by norm_num)]; norm_num [witXhalf]
      · rw [h1, enthVal_head (by decide)]
        change (1 - 1 / 2) * 1 * laws.fhl 350 witXhalf - 1 * laws.fhv 350 witXhalf -
          1 / 2 * laws.fhl 350 witXhalf + 1 * laws.fhv 350 witXhalf = 0; ring]
    exact hasDerivWithinAt_const t (Set.Ioo 0 1) _
  · change (1 / 2 : ℝ) = laws.fvle i witP0 350 witXhalf
    rw [witAntoine_fvle 0 i (by norm_num)]; norm_num
  · rw [ColumnTrajectory.xVec_def]; change _ = _ * laws.fhl 350 witXhalf
    rw [witDippr_fhl]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp [witUnpertTraj]
    · simp [witUnpertTraj]

private lemma wit_unpert_chain :
    let laws := realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2
    let ctrl := constCtrl (1 / 2) witP0 witHvap 350
    SolvesBasic laws ctrl witUnpertTraj (Set.Ioo 0 1) ∧
    SolvesUnpert laws ctrl witUnpertTraj (Set.Ioo 0 1) ∧
    SolvesAlternative laws ctrl witUnpertTraj (Set.Ioo 0 1) := by
  have hc1 := lawsC1On_realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas
    witHoldup 2
  have hn : ∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, witUnpertTraj.n j t ≠ 0 := fun j t ht ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · change 10 + (-1 / 2) * t ≠ 0; nlinarith [ht.1, ht.2]
    · change linearHoldup witHoldup 2 (1 / 2) ≠ 0; norm_num [wit_linearHoldup_eq]
  have hB := solvesModBasic_to_solvesBasic (by decide) (uniqueDiffOn_Ioo 0 1) wit_solvesModBasic
    (fun _ _ ↦ by norm_num [constCtrl_eps]) hn (fun j _ _ ↦ by norm_num [witUnpertTraj])
  have hU := solvesModBasic_to_solvesUnpert (uniqueDiffOn_Ioo 0 1) wit_solvesModBasic
  have hA := solvesModBasic_to_solvesAlternative (by decide) (uniqueDiffOn_Ioo 0 1) hc1
    wit_solvesModBasic
    (fun j t _ ↦ by
      rw [constCtrl_P]; exact mem_realVleDomain_of_mem_stdSimplex _ _ _ (by norm_num [witP0])
        (by norm_num [witUnpertTraj]) (fun _ ↦ by norm_num [witAntoine, witUnpertTraj])
        witXhalf_inSimplex)
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ ↦ (differentiableAt_const _).differentiableWithinAt)
    (fun _ _ _ ↦ (differentiableAt_const _).differentiableWithinAt)
    (fun _ _ ↦ by norm_num [constCtrl_eps]) hn (fun _ _ _ ↦ by norm_num [witUnpertTraj])
    (fun j t _ ↦ by
      have hx : witUnpertTraj.xVec j t = witXhalf := rfl
      have hT : witUnpertTraj.T j t = 350 := rfl
      rw [constCtrl_P, hT, hx, wit_sum_partialTvle_unpert]; norm_num)
  exact ⟨hB, hU, hA⟩

private noncomputable def witPertD : ℝ := (10 : ℝ) ^ (-6 : ℤ)
private noncomputable def witPertV0 : ℝ := 1 + 3 * witPertD
private noncomputable def witPertV1 : ℝ := 1 + 4 * witPertD
private noncomputable def witPertL0 : ℝ := 1 / 2 + witPertD
private noncomputable def witPertC0 : ℝ := (1 + 2 * witPertD) ^ 2 / (2 * (1 + 3 * witPertD))
private noncomputable def witPertC1 : ℝ := (1 + 2 * witPertD) ^ 2 / (2 * (1 + 4 * witPertD))
private noncomputable def witPertT1 : ℝ := 3500 / (10 - Real.log (witPertC1 / witPertC0))
private noncomputable def witPertQ0 : ℝ :=
  witPertV0 * (2 * witPertC0) * witHvap - witPertL0 * (100 * (witPertT1 - 350))
private noncomputable def witPertTcond0 : ℝ :=
  350 + (2 + 2 * witPertL0 / (witPertV1 * (2 * witPertC1))) * (witPertT1 - 350)

private lemma witPertD_eq : witPertD = 1 / 10 ^ 6 := by norm_num [witPertD]
private lemma witPertC0_pos : 0 < witPertC0 := by
  dsimp only [witPertC0]; rw [witPertD_eq]; positivity
private lemma witPertC1_pos : 0 < witPertC1 := by
  dsimp only [witPertC1]; rw [witPertD_eq]; positivity

private lemma witPertT1_bounds : 349 < witPertT1 ∧ witPertT1 < 350 := by
  have hcRatio : witPertC1 / witPertC0 = (1 + 3 * witPertD) / (1 + 4 * witPertD) := by
    dsimp only [witPertC0, witPertC1]; rw [witPertD_eq]; field_simp
  have hlogNeg : Real.log (witPertC1 / witPertC0) < 0 := by
    rw [hcRatio]
    exact Real.log_neg (by rw [witPertD_eq]; positivity) (by rw [witPertD_eq]; norm_num)
  have hlogLo : -1 / 1000 < Real.log (witPertC1 / witPertC0) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos witPertC1_pos witPertC0_pos)
    have h2 : -1 / 1000 < 1 - (witPertC1 / witPertC0)⁻¹ := by
      rw [hcRatio, inv_div, witPertD_eq]; norm_num
    linarith
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

private lemma witPertQ0_pos : 0 < witPertQ0 := by
  have h1 : 0 < witPertV0 * (2 * witPertC0) * witHvap :=
    mul_pos (mul_pos (by dsimp only [witPertV0]; rw [witPertD_eq]; positivity)
      (by linarith [witPertC0_pos])) (by norm_num [witHvap, witRgas])
  have h2 : witPertL0 * (100 * (witPertT1 - 350)) < 0 :=
    mul_neg_of_pos_of_neg (by dsimp only [witPertL0]; rw [witPertD_eq]; positivity)
      (by linarith [witPertT1_bounds.2])
  dsimp only [witPertQ0]; linarith

private lemma witPertTcond0_pos : 0 < witPertTcond0 := by
  have hV1c1 : 1 < witPertV1 * (2 * witPertC1) := by
    dsimp only [witPertV1, witPertC1]; rw [witPertD_eq]; norm_num
  have hL0Lt : witPertL0 < 1 := by dsimp only [witPertL0]; rw [witPertD_eq]; norm_num
  have hL0Pos : 0 < witPertL0 := by dsimp only [witPertL0]; rw [witPertD_eq]; positivity
  have hcoef : 2 * witPertL0 / (witPertV1 * (2 * witPertC1)) < 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hcoefPos : 0 < 2 + 2 * witPertL0 / (witPertV1 * (2 * witPertC1)) := by
    have : 0 < 2 * witPertL0 / (witPertV1 * (2 * witPertC1)) := div_pos (by linarith) (by linarith)
    linarith
  have hbd : (2 + 2 * witPertL0 / (witPertV1 * (2 * witPertC1))) * (witPertT1 - 350) > 4 * (-1) :=
    by nlinarith [witPertT1_bounds.1]
  dsimp only [witPertTcond0]; linarith

private noncomputable def witPertTraj : ColumnTrajectory 2 2 where
  n j t :=
    if j.val = 0 then 10 + (-(1 / 2 + 2 * witPertD)) * t else linearHoldup witHoldup 2 witPertL0
  x _ _ _ := 1 / 2; y j _ _ := if j.val = 0 then witPertC0 else witPertC1
  H j _ := if j.val = 0 then 0 else linearHoldup witHoldup 2 witPertL0 * (100 * (witPertT1 - 350))
  T j _ := if j.val = 0 then 350 else witPertT1; L _ _ := witPertL0
  V j _ := if j.val = 0 then witPertV0 else witPertV1

private lemma wit_solvesPerturbed_on (I : Set ℝ) : SolvesPerturbed
    (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr witTstar
      witRgas witHoldup 2)
    (constCtrl (1 / 2) witP0 witPertQ0 witPertTcond0) witPertTraj (fun _ _ ↦ witPertD) I := by
  let lawsPert := realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
    witTstar witRgas witHoldup 2
  let ctrlPert := constCtrl (1 / 2) witP0 witPertQ0 witPertTcond0
  have hT1Pos : 0 < witPertT1 := by linarith [witPertT1_bounds.1]
  have h0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
  have h1 : (1 : Fin 2) = ⟨2 - 1, by decide⟩ := rfl
  have hcomp : ∀ t j (i : Fin 2), compNumVal (ctrlPert.eps t) (fun k ↦ witPertTraj.L k t)
      (fun k ↦ witPertTraj.V k t) (fun k m ↦ witPertTraj.x k m t) (fun k m ↦ witPertTraj.y k m t)
      (fun _ _ ↦ witPertD) j i = 0 := fun t j i ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [h0, compNumVal_pot (S := 2) (by decide)]
      dsimp only [ctrlPert, constCtrl_eps, witPertTraj, witPertL0, witPertV0, witPertC0]
      norm_num [witPertD_eq]
    · rw [h1, compNumVal_head (S := 2) (by decide)]
      dsimp only [ctrlPert, constCtrl_eps, witPertTraj, witPertL0, witPertV0, witPertV1, witPertC0,
        witPertC1]; norm_num [witPertD_eq]
  refine ⟨fun j t _ ↦ ?_, fun j i t _ ↦ ?_, fun j t _ ↦ ?_, fun _ _ _ ↦ witXhalf_sum,
    fun j i _ _ ↦ ?_, fun j _ _ ↦ ?_, fun j _ _ ↦ by fin_cases j; rfl, fun j t _ ↦ ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [show witPertTraj.n 0 = fun s ↦ 10 + (-(1 / 2 + 2 * witPertD)) * s from rfl,
        show totMoleRHS ctrlPert witPertTraj 0 t = -(1 / 2 + 2 * witPertD) from by
          rw [totMoleRHS_def, h0, totMoleVal_pot (by decide)]
          dsimp only [witPertTraj, witPertL0, witPertV0]; norm_num; ring]
      exact wit_hasDerivWithinAt_affine 10 (-(1 / 2 + 2 * witPertD)) t I
    · rw [show witPertTraj.n 1 = fun _ ↦ linearHoldup witHoldup 2 witPertL0 from rfl,
        show totMoleRHS ctrlPert witPertTraj 1 t = 0 from by
          rw [totMoleRHS_def, h1, totMoleVal_head (by decide)]
          dsimp only [ctrlPert, constCtrl_eps, witPertTraj, witPertL0, witPertV0, witPertV1]
          norm_num; ring]
      exact hasDerivWithinAt_const t I _
  · rw [show compMoleRHS ctrlPert witPertTraj (fun _ _ ↦ witPertD) j ⟨i.val, by omega⟩ t = 0 from
      by rw [compMoleRHS_def, hcomp, zero_div]]
    exact hasDerivWithinAt_const t I _
  · rw [show enthRHS lawsPert ctrlPert witPertTraj j t = 0 from by
      rw [enthRHS_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [h0, enthVal_pot (by decide)]
        change witPertL0 * lawsPert.fhl witPertT1 witXhalf -
          witPertV0 * lawsPert.fhv 350 (fun _ ↦ witPertC0) + witPertQ0 = 0
        rw [witDippr_fhl, wit_fhv _ (by norm_num)]; dsimp only [witPertQ0, witXhalf]; ring
      · rw [h1, enthVal_head (by decide)]
        change (1 - 1 / 2) * witPertV1 * lawsPert.fhl witPertTcond0 (fun _ ↦ witPertC1) -
          witPertV1 * lawsPert.fhv witPertT1 (fun _ ↦ witPertC1) -
          witPertL0 * lawsPert.fhl witPertT1 witXhalf +
          witPertV0 * lawsPert.fhv 350 (fun _ ↦ witPertC0) = 0
        rw [witDippr_fhl, witDippr_fhl, wit_fhv _ hT1Pos.ne', wit_fhv _ (by norm_num)]
        dsimp only [witPertTcond0, witXhalf, witPertV0, witPertV1, witPertC0, witPertC1, witPertL0]
        rw [witPertD_eq]; field_simp; ring]
    exact hasDerivWithinAt_const t I _
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · change witPertC0 = lawsPert.fvle i witP0 350 witXhalf
      rw [witAntoine_fvle (Real.log (2 * witPertC0)) i (by norm_num),
        show (10 : ℝ) - 3500 / 350 + Real.log (2 * witPertC0) = Real.log (2 * witPertC0) from by
          ring, Real.exp_log (by linarith [witPertC0_pos])]; ring
    · change witPertC1 = lawsPert.fvle i witP0 witPertT1 witXhalf
      rw [witAntoine_fvle (Real.log (2 * witPertC0)) i hT1Pos.ne']
      have hlog : (10 : ℝ) - 3500 / witPertT1 + Real.log (2 * witPertC0) =
          Real.log (2 * witPertC1) := by
        have hrat : 3500 / witPertT1 = 10 - Real.log (witPertC1 / witPertC0) := by
          dsimp only [witPertT1]; rw [div_div_cancel₀ (by linarith [witPertT1_bounds.1])]
        rw [hrat, show 10 - (10 - Real.log (witPertC1 / witPertC0)) + Real.log (2 * witPertC0) =
            Real.log (witPertC1 / witPertC0) + Real.log (2 * witPertC0) from by ring,
          ← Real.log_mul (div_pos witPertC1_pos witPertC0_pos).ne' (by linarith [witPertC0_pos])]
        congr 1; field_simp [witPertC0_pos.ne']
      rw [hlog, Real.exp_log (by linarith [witPertC1_pos])]; ring
  · rw [ColumnTrajectory.xVec_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · change 0 = (10 + (-(1 / 2 + 2 * witPertD)) * _) * lawsPert.fhl 350 witXhalf
      rw [witDippr_fhl]; ring
    · change linearHoldup witHoldup 2 witPertL0 * (100 * (witPertT1 - 350)) =
        linearHoldup witHoldup 2 witPertL0 * lawsPert.fhl witPertT1 witXhalf
      rw [witDippr_fhl]; norm_num [witXhalf]
  · rw [auxVal_def, Fin.sum_univ_two, hcomp, hcomp, add_zero, zero_div]

private lemma wit_solvesPerturbed : SolvesPerturbed
    (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr witTstar
      witRgas witHoldup 2)
    (constCtrl (1 / 2) witP0 witPertQ0 witPertTcond0) witPertTraj (fun _ _ ↦ witPertD)
    (Set.Ioo 0 1) :=
  wit_solvesPerturbed_on (Set.Ioo 0 1)

private noncomputable def witRelK : ℝ := cHoldup witHoldup * (witHoldup.height / ((2 : ℝ) - 1))
private lemma witRelK_eq : witRelK = 756 / 25 := by
  dsimp only [witRelK]; rw [cHoldup_def]; norm_num [witHoldup]
private noncomputable def witRelN0 (t : ℝ) : ℝ :=
  10 + (witRelK / 2) * (1 - Real.exp (-t / witRelK))
private noncomputable def witRelL0 (t : ℝ) : ℝ := (1 / 2) * Real.exp (-t / witRelK)
private noncomputable def witRelN1 (t : ℝ) : ℝ := (witRelK / 2) * Real.exp (-t / witRelK)
private noncomputable def witRelT0 (t : ℝ) : ℝ := 350 + (witHvap * t) / (100 * witRelN0 t)
private lemma witRelN0_ge {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 10 ≤ witRelN0 t := by
  have hnn : 0 ≤ (witRelK / 2) * (1 - Real.exp (-t / witRelK)) :=
    mul_nonneg (by rw [witRelK_eq]; norm_num) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) (by rw [witRelK_eq]; norm_num))))
  dsimp only [witRelN0]; linarith
private lemma witRelT0_gt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 350 < witRelT0 t := by
  have hnum : 0 < witHvap * t := mul_pos (by norm_num [witHvap, witRgas]) ht.1
  have hden : 0 < 100 * witRelN0 t := by linarith [witRelN0_ge ht]
  dsimp only [witRelT0]; linarith [div_pos hnum hden]

private lemma witRel_exp_derivs (t : ℝ) :
    HasDerivAt (fun s ↦ 10 + witRelK / 2 * (1 - Real.exp (-s / witRelK))) (witRelL0 t) t ∧
    HasDerivAt (fun s ↦ witRelK / 2 * Real.exp (-s / witRelK)) (-witRelL0 t) t := by
  have hkNe : witRelK ≠ 0 := by rw [witRelK_eq]; norm_num
  have hd1 : HasDerivAt (fun s : ℝ ↦ -s / witRelK) (-1 / witRelK) t := by
    convert ((hasDerivAt_id' t).neg).div_const witRelK using 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s / witRelK))
      (Real.exp (-t / witRelK) / witRelK) t := by
    convert (HasDerivAt.exp hd1).const_sub (1 : ℝ) using 1; ring
  refine ⟨?_, ?_⟩
  · convert (hd2.const_mul (witRelK / 2)).const_add 10 using 1
    rw [show witRelL0 t = 1 / 2 * Real.exp (-t / witRelK) from rfl]; field_simp [hkNe]
  · convert (HasDerivAt.exp hd1).const_mul (witRelK / 2) using 1
    rw [show witRelL0 t = 1 / 2 * Real.exp (-t / witRelK) from rfl]; field_simp [hkNe]

private noncomputable def witRelTraj : ColumnTrajectory 2 2 where
  n j t := if j.val = 0 then witRelN0 t else witRelN1 t
  x _ _ _ := 1 / 2
  y j i t := (realColumnLaws (witAntoine (Real.log 2)) witNrtl witAlpha witDippr
    witTstar witRgas witHoldup 2).fvle i witP0 (if j.val = 0 then witRelT0 t else 350) witXhalf
  H j t := if j.val = 0 then witHvap * t else 0
  T j t := if j.val = 0 then witRelT0 t else 350; L _ t := witRelL0 t; V _ _ := 0

private lemma wit_solvesRelaxed : SolvesRelaxed
    (realColumnLaws (witAntoine (Real.log 2)) witNrtl witAlpha witDippr witTstar witRgas
      witHoldup 2)
    (constCtrl (1 / 2) witP0 witHvap 350) witRelTraj
    (fun j t ↦ (∑ i : Fin 2, witRelTraj.y j i t) - 1) (Set.Ioo 0 1) := by
  let lawsRel := realColumnLaws (witAntoine (Real.log 2)) witNrtl witAlpha witDippr witTstar
    witRgas witHoldup 2
  let ctrlRel := constCtrl (1 / 2) witP0 witHvap 350
  have h0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
  have h1 : (1 : Fin 2) = ⟨2 - 1, by decide⟩ := rfl
  have hcomp : ∀ t j (i : Fin 2), compNumVal (ctrlRel.eps t) (fun k ↦ witRelTraj.L k t)
      (fun k ↦ witRelTraj.V k t) (fun k m ↦ witRelTraj.x k m t) (fun k m ↦ witRelTraj.y k m t)
      0 j i = 0 := fun t j i ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [h0, compNumVal_pot (S := 2) (by decide)]; simp [witRelTraj]
    · rw [h1, compNumVal_head (S := 2) (by decide)]; simp [witRelTraj]
  refine ⟨⟨fun j t _ ↦ ?_, fun j i t _ ↦ ?_, fun j t _ ↦ ?_, fun _ _ _ ↦ witXhalf_sum,
    fun _ _ _ _ ↦ rfl, fun j t ht ↦ ?_, fun j t _ ↦ ?_, fun j t _ ↦ ?_⟩, fun j t _ ↦ by ring⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [show witRelTraj.n 0 =
          fun s ↦ 10 + witRelK / 2 * (1 - Real.exp (-s / witRelK)) from rfl,
        show totMoleRHS ctrlRel witRelTraj 0 t = witRelL0 t from by
          rw [totMoleRHS_def, h0, totMoleVal_pot (by decide)]; simp [witRelTraj]]
      exact (witRel_exp_derivs t).1.hasDerivWithinAt
    · rw [show witRelTraj.n 1 = fun s ↦ witRelK / 2 * Real.exp (-s / witRelK) from rfl,
        show totMoleRHS ctrlRel witRelTraj 1 t = -witRelL0 t from by
          rw [totMoleRHS_def, h1, totMoleVal_head (by decide)]; simp [witRelTraj]]
      exact (witRel_exp_derivs t).2.hasDerivWithinAt
  · rw [show compMoleRHS ctrlRel witRelTraj 0 j ⟨i.val, by omega⟩ t = 0 from by
      rw [compMoleRHS_def, hcomp, zero_div]]
    exact hasDerivWithinAt_const t (Set.Ioo 0 1) _
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [show witRelTraj.H 0 = fun s ↦ witHvap * s from rfl,
        show enthRHS lawsRel ctrlRel witRelTraj 0 t = witHvap from by
          rw [enthRHS_def, h0, enthVal_pot (by decide)]
          change witRelL0 t * lawsRel.fhl 350 witXhalf - 0 * _ + witHvap = witHvap
          dsimp only [lawsRel]; rw [witDippr_fhl]; ring]
      have hd : HasDerivAt (fun s : ℝ ↦ witHvap * s) witHvap t := by
        simpa using (hasDerivAt_id' t).const_mul witHvap
      exact hd.hasDerivWithinAt
    · rw [show witRelTraj.H 1 = fun _ ↦ 0 from rfl,
        show enthRHS lawsRel ctrlRel witRelTraj 1 t = 0 from by
          rw [enthRHS_def, h1, enthVal_head (by decide)]
          change (1 - 1 / 2) * 0 * lawsRel.fhl 350 _ - 0 * lawsRel.fhv 350 _ -
            witRelL0 t * lawsRel.fhl 350 witXhalf + 0 * lawsRel.fhv (witRelT0 t) _ = 0
          dsimp only [lawsRel]; simp_rw [witDippr_fhl]; norm_num [witXhalf]]
      exact hasDerivWithinAt_const t (Set.Ioo 0 1) _
  · rw [ColumnTrajectory.xVec_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · change witHvap * t = witRelN0 t * lawsRel.fhl (witRelT0 t) witXhalf
      rw [witDippr_fhl]; have hnPos : witRelN0 t ≠ 0 := by linarith [witRelN0_ge ht]
      dsimp only [witRelT0]; field_simp [hnPos]; norm_num [witXhalf]
    · change (0 : ℝ) = witRelN1 t * lawsRel.fhl 350 witXhalf; rw [witDippr_fhl]; simp
  · fin_cases j; change witRelN1 t = linearHoldup witHoldup 2 (witRelL0 t)
    rw [linearHoldup_def]; dsimp only [witRelN1, witRelL0, witRelK]; ring
  · rw [auxVal_def, Fin.sum_univ_two, hcomp, hcomp, add_zero, zero_div]

private lemma wit_innerLoop : SolvesUnpert
    (realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2)
    (constCtrl 0 witP0 witHvap 350)
    (constTrajectory (fun (j : Fin 2) ↦ if j.val = 0 then 10 else linearHoldup witHoldup 2 1)
      (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 350) (fun _ ↦ 1) (fun _ ↦ 1))
    (Set.Ioo 0 1) := by
  let laws := realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2
  let nSt : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 10 else linearHoldup witHoldup 2 1
  let xSt : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let ySt : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let HSt : Fin 2 → ℝ := fun _ ↦ 0; let TSt : Fin 2 → ℝ := fun _ ↦ 350
  let LSt : Fin 1 → ℝ := fun _ ↦ 1; let VSt : Fin 2 → ℝ := fun _ ↦ 1
  have hEqs : InnerLoopStageEqs laws witP0 witHvap 350 nSt xSt ySt HSt TSt LSt VSt := by
    rw [innerLoopStageEqs_iff]
    refine ⟨fun j i ↦ ?_, fun h0 ↦ ?_, fun j hj0 ↦ ?_, fun _ _ ↦ rfl, fun j ↦ by fin_cases j; rfl,
      fun j ↦ by fin_cases j; rfl, fun j ↦ ?_⟩
    · change (1 / 2 : ℝ) = laws.fvle i witP0 350 witXhalf
      rw [witAntoine_fvle 0 i (by norm_num)]; norm_num
    · have h0lt : (⟨0, h0⟩ : Fin 2).val + 1 < 2 := Nat.succ_lt_succ Nat.zero_lt_one
      rw [nextStageTemp_lt h0lt, witDippr_fhl, wit_fhv _ (by norm_num)]
      have hden : (ySt ⟨0, h0⟩ 0 + ySt ⟨0, h0⟩ 1) * (100 * (TSt ⟨0 + 1, h0lt⟩ - 350)) -
          (ySt ⟨0, h0⟩ 0 + ySt ⟨0, h0⟩ 1) * (100 * (TSt ⟨0, h0⟩ - 350) + witHvap) = -witHvap := by
        norm_num [ySt, TSt]
      rw [hden]; simp only [VSt]; field_simp [(by norm_num [witHvap, witRgas] : witHvap ≠ 0)]
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exfalso; exact absurd hj0 (by decide)
      · have hnt : nextStageTemp TSt 350 1 = 350 := nextStageTemp_head (by decide) TSt 350
        rw [hnt]; change VSt 1 = VSt 0 * ((laws.fhl 350 witXhalf - laws.fhv 350 witXhalf) /
          (laws.fhl 350 witXhalf - laws.fhv 350 witXhalf))
        rw [witDippr_fhl, wit_fhv _ (by norm_num)]
        have hne : witHvap ≠ 0 := by norm_num [witHvap, witRgas]
        norm_num [VSt, witXhalf]; field_simp [hne]
    · change _ = _ * laws.fhl 350 witXhalf; rw [witDippr_fhl]; simp [HSt]
  have hBub : InnerLoopBubbleSum laws witP0 xSt TSt := by
    rw [innerLoopBubbleSum_iff]; intro j; rw [Fin.sum_univ_two]
    change laws.fvle 0 witP0 350 witXhalf + laws.fvle 1 witP0 350 witXhalf = 1
    rw [witAntoine_fvle 0 0 (by norm_num), witAntoine_fvle 0 1 (by norm_num)]; norm_num
  exact inner_loop_to_stationary_unpert (S := 2) (by decide) witXhalf_inSimplex
    (by norm_num [witHvap, witRgas]) (by norm_num [nSt])
    (fun l hl ↦ linearHoldup_ne_zero (by decide) (by norm_num [witHoldup]) (by norm_num [witHoldup])
      (by norm_num [witHoldup]) hl) hEqs hBub
    (fun j ↦ by
      have hnt : nextStageTemp TSt 350 j = 350 := by
        obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · rw [nextStageTemp_lt (by decide)]
        · exact nextStageTemp_head (by decide) TSt 350
      rw [hnt, witDippr_fhl, wit_fhv _ (by norm_num)]; norm_num [ySt, TSt, witHvap, witRgas]) _

private lemma wit_pert_reg :
    let d : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let δ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ d
    let lawsPert := realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
      witTstar witRgas witHoldup 2
    let ctrlPert := constCtrl (1 / 2) witP0 witPertQ0 witPertTcond0
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, IsUnit (coordJacobian
      (pertAlgMap lawsPert (ctrlPert.eps t) (ctrlPert.P t) δ (fun k ↦ witPertTraj.n k t)
        (diffXHat witPertTraj t) (fun k ↦ witPertTraj.H k t))
      (pertAlgOfTraj (by decide) witPertTraj t))) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, (∑ i : Fin 2, witPertTraj.y 0 i t) = 1 + (∑ i : Fin 2, δ 0 i) -
      (witPertTraj.L 0 t / witPertTraj.V 0 t) * (∑ i : Fin 2, δ 0 i)) := by
  have hT1Pos : 0 < witPertT1 := by linarith [witPertT1_bounds.1]
  have hc1Pert := lawsC1On_realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha
    witDippr witTstar witRgas witHoldup 2
  have hReg := regularity_of_perturbed_system (by decide) (by decide) hc1Pert wit_solvesPerturbed
    (fun j t _ ↦ by
      rw [constCtrl_P]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exact mem_realVleDomain_of_mem_stdSimplex _ _ _ (by norm_num [witP0])
          (by norm_num [witPertTraj]) (fun _ ↦ by norm_num [witAntoine, witPertTraj])
          witXhalf_inSimplex
      · exact mem_realVleDomain_of_mem_stdSimplex _ _ _ (by norm_num [witP0]) hT1Pos
          (fun _ ↦ by simpa [witAntoine, witPertTraj] using hT1Pos.ne') witXhalf_inSimplex)
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _)
    (by rw [Fin.sum_univ_two]; change 0 < witPertD + witPertD; rw [witPertD_eq]; norm_num)
    (fun _ ↦ le_rfl) (fun _ _ ↦ by norm_num [constCtrl_eps])
    (fun j t ht ↦ by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · change 10 + (-(1 / 2 + 2 * witPertD)) * t ≠ 0; rw [witPertD_eq]; nlinarith [ht.1, ht.2]
      · change linearHoldup witHoldup 2 witPertL0 ≠ 0
        rw [wit_linearHoldup_eq]; dsimp only [witPertL0]; rw [witPertD_eq]; positivity)
    (fun j _ _ ↦ by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · change 0 < witPertV0; dsimp only [witPertV0]; rw [witPertD_eq]; positivity
      · change 0 < witPertV1; dsimp only [witPertV1]; rw [witPertD_eq]; positivity)
    (fun j _ _ ↦ by
      fin_cases j; change 0 < witPertL0; dsimp only [witPertL0]; rw [witPertD_eq]; positivity)
    (fun j _ _ ↦ by rw [wit_derivHold_eq]; norm_num)
    (fun j t _ ↦ (partialThl_pos_of_dipprCp_pos _ _ _ _ _ _ _ _ witXhalf_inSimplex
      (by norm_num : (0 : ℝ) < 100) (fun _ ↦ by norm_num [dipprCp_def, witDippr])).ne')
  exact ⟨hReg.1, hReg.2.1⟩

private lemma wit_traj_pos :
    let I := Set.Ioo (0 : ℝ) 1
    (∀ j, ∀ t ∈ I, witUnpertTraj.T j t = 350 ∧ 0 < witUnpertTraj.n j t ∧
      0 < witUnpertTraj.V j t ∧ witUnpertTraj.xVec j t ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
    (∀ j, ∀ t ∈ I, 0 < witPertTraj.T j t ∧ 0 < witPertTraj.n j t ∧
      0 < witPertTraj.V j t ∧ witPertTraj.xVec j t ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
    (∀ j, ∀ t ∈ I, 0 < witRelTraj.T j t ∧ 0 < witRelTraj.n j t ∧
      witRelTraj.xVec j t ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) ∧
      (∑ i : Fin 2, witRelTraj.y j i t) - 1 ≠ 0) := by
  have hT1Pos : 0 < witPertT1 := by linarith [witPertT1_bounds.1]
  refine ⟨fun j t ht ↦ ?_, fun j t ht ↦ ?_, fun j t ht ↦ ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · exact ⟨rfl, by change 0 < 10 + (-1 / 2) * t; nlinarith [ht.1, ht.2],
        by norm_num [witUnpertTraj], witXhalf_inSimplex⟩
    · exact ⟨rfl, by norm_num [witUnpertTraj, wit_linearHoldup_eq], by norm_num [witUnpertTraj],
        witXhalf_inSimplex⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · refine ⟨by norm_num [witPertTraj], ?_, ?_, witXhalf_inSimplex⟩
      · change 0 < 10 + (-(1 / 2 + 2 * witPertD)) * t; rw [witPertD_eq]; nlinarith [ht.1, ht.2]
      · change 0 < witPertV0; dsimp only [witPertV0]; rw [witPertD_eq]; positivity
    · have hn1 : 0 < witPertTraj.n 1 t := by
        change 0 < linearHoldup witHoldup 2 witPertL0; rw [wit_linearHoldup_eq]
        dsimp only [witPertL0]; rw [witPertD_eq]; positivity
      have hV1 : 0 < witPertTraj.V 1 t := by
        change 0 < witPertV1; dsimp only [witPertV1]; rw [witPertD_eq]; positivity
      exact ⟨hT1Pos, hn1, hV1, witXhalf_inSimplex⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have hsl : 1 < (∑ i : Fin 2, witRelTraj.y 0 i t) - 1 := by
        rw [Fin.sum_univ_two]; have hT0Pos : 0 < witRelT0 t := by linarith [witRelT0_gt ht]
        change 1 < (realColumnLaws (witAntoine (Real.log 2)) witNrtl witAlpha witDippr witTstar
            witRgas witHoldup 2).fvle 0 witP0 (witRelT0 t) witXhalf +
          (realColumnLaws (witAntoine (Real.log 2)) witNrtl witAlpha witDippr witTstar witRgas
            witHoldup 2).fvle 1 witP0 (witRelT0 t) witXhalf - 1
        rw [witAntoine_fvle (Real.log 2) 0 hT0Pos.ne', witAntoine_fvle (Real.log 2) 1 hT0Pos.ne']
        have harg : 0 < 10 - 3500 / witRelT0 t := by
          have : 3500 / witRelT0 t < 10 := by rw [div_lt_iff₀ hT0Pos]; linarith [witRelT0_gt ht]
          linarith
        have hexp : 2 < Real.exp (10 - 3500 / witRelT0 t + Real.log 2) := by
          rw [Real.exp_add, Real.exp_log two_pos]; linarith [Real.one_lt_exp_iff.mpr harg]
        linarith
      exact ⟨by change 0 < witRelT0 t; linarith [witRelT0_gt ht],
        by change 0 < witRelN0 t; linarith [witRelN0_ge ht], witXhalf_inSimplex, by linarith⟩
    · have hsl : (∑ i : Fin 2, witRelTraj.y 1 i t) - 1 = 1 := by
        rw [Fin.sum_univ_two]
        change (realColumnLaws (witAntoine (Real.log 2)) witNrtl witAlpha witDippr witTstar witRgas
            witHoldup 2).fvle 0 witP0 350 witXhalf +
          (realColumnLaws (witAntoine (Real.log 2)) witNrtl witAlpha witDippr witTstar witRgas
            witHoldup 2).fvle 1 witP0 350 witXhalf - 1 = 1
        rw [witAntoine_fvle (Real.log 2) 0 (by norm_num),
          witAntoine_fvle (Real.log 2) 1 (by norm_num)]
        rw [show (10 : ℝ) - 3500 / 350 + Real.log 2 = Real.log 2 from by ring,
          Real.exp_log two_pos]; norm_num
      exact ⟨by change (0 : ℝ) < 350; norm_num,
        by change 0 < witRelN1 t; dsimp only [witRelN1]; rw [witRelK_eq]; positivity,
        witXhalf_inSimplex, by rw [hsl]; norm_num⟩

/-- Concrete non-degenerate intended-domain witness inhabiting `LawsC1On`, `SolvesBasic`,
`SolvesModBasic`, `SolvesUnpert`, `SolvesAlternative`, `SolvesPerturbed` (with uniform
`δ = 10⁻⁶` and shifted `A_i` matching `(1528)-(1530)`), `SolvesRelaxed` (`slack ≠ 0`),
`regularity_of_perturbed_system` (`IsUnit`), and `inner_loop_to_stationary_unpert` for
`realColumnLaws` on `I = Set.Ioo 0 1` with `S = 2, C = 2`, non-ideal `nrtl` (`a₀₁ = a₁₀ = 1`),
`dippr` (`C_{1i} = 100`), `holdup` (`nref = 4.2, Bref = 5, height = 1`), `eps = 1/2`, and
`T^* = 350`. -/
theorem intended_domain_nonvacuity_realColumnLaws :
    let I := Set.Ioo (0 : ℝ) 1
    let d : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let δ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ d
    ∃ (antoine antoinePert antoineRel : Fin 2 → AntoineParams)
      (nrtl : NrtlParams 2) (alpha : Fin 2 → Fin 2 → ℝ) (dippr : Fin 2 → Dippr100Params)
      (holdup : LinearHoldupParams) (Tref Rgas P₀ Q₀ Q₀Pert Tcond₀Pert : ℝ)
      (ctrlUnpert ctrlPert ctrlRel : ColumnControls)
      (trajUnpert trajPert trajRel : ColumnTrajectory 2 2) (slack : Fin 2 → ℝ → ℝ)
      (nSt : Fin 2 → ℝ) (xSt ySt : Fin 2 → Fin 2 → ℝ) (HSt TSt : Fin 2 → ℝ)
      (LSt : Fin 1 → ℝ) (VSt : Fin 2 → ℝ),
      nrtl.a 0 1 = 1 ∧ nrtl.a 1 0 = 1 ∧ (∀ i, (dippr i).c1 = 100) ∧ holdup = ⟨4.2, 5, 1⟩ ∧
      0 < P₀ ∧ 0 < Q₀ ∧ 0 < Q₀Pert ∧ 0 < Tcond₀Pert ∧
      ctrlUnpert.eps = (fun _ ↦ 1 / 2) ∧ ctrlPert.eps = (fun _ ↦ 1 / 2) ∧
      ctrlRel.eps = (fun _ ↦ 1 / 2) ∧
      (∀ j, ∀ t ∈ I, trajUnpert.T j t = 350 ∧ 0 < trajUnpert.n j t ∧ 0 < trajUnpert.V j t ∧
        trajUnpert.xVec j t ∈
          Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, ∀ t ∈ I, 0 < trajPert.T j t ∧ 0 < trajPert.n j t ∧ 0 < trajPert.V j t ∧
        trajPert.xVec j t ∈
          Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, ∀ t ∈ I, 0 < trajRel.T j t ∧ 0 < trajRel.n j t ∧
        trajRel.xVec j t ∈
          Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) ∧
        slack j t ≠ 0) ∧
      (∀ i, (antoinePert i).B = (antoine i).B ∧ (antoinePert i).C = (antoine i).C ∧
        (antoinePert i).D = (antoine i).D ∧ (antoinePert i).E = (antoine i).E ∧
        (antoinePert i).F = (antoine i).F ∧ (antoinePert i).G = (antoine i).G) ∧
      LawsC1On (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup 2)
        (realVleDomain antoine nrtl alpha) Set.univ (realVaporDomain antoine) Set.univ ∧
      SolvesBasic (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup 2)
        ctrlUnpert trajUnpert I ∧
      SolvesModBasic (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup 2)
        ctrlUnpert trajUnpert I ∧
      SolvesUnpert (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup 2)
        ctrlUnpert trajUnpert I ∧
      SolvesAlternative (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup 2)
        ctrlUnpert trajUnpert I ∧
      SolvesPerturbed (realColumnLaws antoinePert nrtl alpha dippr Tref Rgas holdup 2)
        ctrlPert trajPert δ I ∧
      (∀ t ∈ I, IsUnit (coordJacobian
        (pertAlgMap (realColumnLaws antoinePert nrtl alpha dippr Tref Rgas holdup 2)
          (ctrlPert.eps t) (ctrlPert.P t) δ (fun k ↦ trajPert.n k t)
          (diffXHat trajPert t) (fun k ↦ trajPert.H k t))
        (pertAlgOfTraj (by decide) trajPert t))) ∧
      (∀ t ∈ I, (∑ i : Fin 2, trajPert.y 0 i t) =
        1 + (∑ i : Fin 2, δ 0 i) - (trajPert.L 0 t / trajPert.V 0 t) * (∑ i : Fin 2, δ 0 i)) ∧
      SolvesRelaxed (realColumnLaws antoineRel nrtl alpha dippr Tref Rgas holdup 2)
        ctrlRel trajRel slack I ∧
      SolvesUnpert (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup 2)
        (constCtrl 0 P₀ Q₀ 350) (constTrajectory nSt xSt ySt HSt TSt LSt VSt) I := by
  intro I d δ
  have hc1 := lawsC1On_realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas
    witHoldup 2
  exact ⟨witAntoine 0, witAntoine (Real.log (2 * witPertC0)), witAntoine (Real.log 2), witNrtl,
    witAlpha, witDippr, witHoldup, 350, witRgas, witP0, witHvap, witPertQ0, witPertTcond0,
    constCtrl (1 / 2) witP0 witHvap 350, constCtrl (1 / 2) witP0 witPertQ0 witPertTcond0,
    constCtrl (1 / 2) witP0 witHvap 350, witUnpertTraj, witPertTraj, witRelTraj,
    (fun j t ↦ (∑ i : Fin 2, witRelTraj.y j i t) - 1), (fun j ↦ if j.val = 0 then 10 else
      linearHoldup witHoldup 2 1), (fun _ _ ↦ 1 / 2), (fun _ _ ↦ 1 / 2), (fun _ ↦ 0),
    (fun _ ↦ 350), (fun _ ↦ 1), (fun _ ↦ 1), by simp [witNrtl], by simp [witNrtl], fun _ ↦ rfl,
    rfl, by norm_num [witP0], by norm_num [witHvap, witRgas], witPertQ0_pos, witPertTcond0_pos,
    rfl, rfl, rfl, wit_traj_pos.1, wit_traj_pos.2.1, wit_traj_pos.2.2, fun i ↦ ⟨rfl, rfl, rfl, rfl,
    rfl, rfl⟩, hc1, wit_unpert_chain.1, wit_solvesModBasic, wit_unpert_chain.2.1,
    wit_unpert_chain.2.2, wit_solvesPerturbed, wit_pert_reg.1, wit_pert_reg.2, wit_solvesRelaxed,
    wit_innerLoop⟩

private noncomputable def witBvpTpre : ℝ := -(10 : ℝ) ^ (-8 : ℤ)
private noncomputable def witBvpEps (t : ℝ) : ℝ := (1 / 2) * (t - witBvpTpre) / (-witBvpTpre)
private noncomputable def witBvpL0 (t : ℝ) : ℝ := witPertL0 * Real.exp (-t / witRelK)
private noncomputable def witBvpN0 (t : ℝ) : ℝ :=
  10 + witRelK * witPertL0 * (1 - Real.exp (-t / witRelK))
private noncomputable def witBvpN1 (t : ℝ) : ℝ := linearHoldup witHoldup 2 (witBvpL0 t)
private noncomputable def witBvpT0 (t : ℝ) : ℝ := 350 + (witHvap * t) / (100 * witBvpN0 t)
private noncomputable def witBvpNappInit : ℝ := 10 + linearHoldup witHoldup 2 witPertL0

private noncomputable def witBvpTraj : ColumnTrajectory 2 2 where
  n j t := if j.val = 0 then witBvpN0 t else witBvpN1 t
  x _ _ _ := 1 / 2
  y j i t := (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
    witTstar witRgas witHoldup 2).fvle i witP0 (if j.val = 0 then witBvpT0 t else 350) witXhalf
  H j t := if j.val = 0 then witHvap * t else 0
  T j t := if j.val = 0 then witBvpT0 t else 350
  L _ t := witBvpL0 t
  V _ _ := 0

private lemma witBvpN0_gt9 {t : ℝ} (ht : t ∈ Set.Icc witBvpTpre 0) : 9 < witBvpN0 t := by
  have htlo : -(1 / 10 ^ 8 : ℝ) ≤ t := by simpa [witBvpTpre] using ht.1
  have hthi : t ≤ 0 := ht.2
  set u : ℝ := -t / witRelK
  have hu0 : 0 ≤ u := div_nonneg (neg_nonneg.mpr hthi) (by rw [witRelK_eq]; norm_num)
  have hu1 : u ≤ 1 / 10 ^ 9 := by
    dsimp only [u]; rw [witRelK_eq, div_le_iff₀ (by norm_num)]; linarith
  have hexp_neg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp_le : Real.exp u ≤ 1 + 2 / 10 ^ 9 := by
    rw [← neg_neg u, Real.exp_neg]
    have h1 : (Real.exp (-u))⁻¹ ≤ (1 - u)⁻¹ :=
      inv_anti₀ (by linarith) hexp_neg
    have h2 : (1 - u)⁻¹ ≤ (1 - 1 / 10 ^ 9 : ℝ)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    have h3 : (1 - 1 / 10 ^ 9 : ℝ)⁻¹ ≤ 1 + 2 / 10 ^ 9 := by norm_num
    linarith
  have hL0pos : 0 < witPertL0 := by dsimp only [witPertL0]; rw [witPertD_eq]; positivity
  have hL0lt : witPertL0 < 1 := by dsimp only [witPertL0]; rw [witPertD_eq]; norm_num
  have hkpos : 0 < witRelK := by rw [witRelK_eq]; norm_num
  have hklt : witRelK < 31 := by rw [witRelK_eq]; norm_num
  have hprod : witRelK * witPertL0 < 31 := by nlinarith
  have hexp_ge : 1 ≤ Real.exp (-t / witRelK) := Real.one_le_exp hu0
  have hdiff : Real.exp (-t / witRelK) - 1 ≤ 2 / 10 ^ 9 := by
    change Real.exp u - 1 ≤ 2 / 10 ^ 9; linarith
  have hdiff0 : 0 ≤ Real.exp (-t / witRelK) - 1 := sub_nonneg.mpr hexp_ge
  have hbd : witRelK * witPertL0 * (Real.exp (-t / witRelK) - 1) ≤ 31 * (2 / 10 ^ 9) := by
    nlinarith
  dsimp only [witBvpN0]; linarith

private lemma witBvpT0_bounds {t : ℝ} (ht : t ∈ Set.Icc witBvpTpre 0) :
    350 - 1 / 3000000 ≤ witBvpT0 t ∧ witBvpT0 t ≤ 350 := by
  have hn : 9 < witBvpN0 t := witBvpN0_gt9 ht
  have htlo : -(1 / 10 ^ 8 : ℝ) ≤ t := by simpa [witBvpTpre] using ht.1
  have hnum_le : witHvap * t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num [witHvap, witRgas]) ht.2
  have hnum_ge : -(30000 / 10 ^ 8 : ℝ) ≤ witHvap * t := by
    have h1 : (-(30000 / 10 ^ 8 : ℝ)) ≤ 30000 * t := by nlinarith
    have h2 : 30000 * t ≤ witHvap * t :=
      mul_le_mul_of_nonpos_right (by norm_num [witHvap, witRgas]) ht.2
    linarith
  have hden : 900 < 100 * witBvpN0 t := by linarith
  have hdiv_le : witHvap * t / (100 * witBvpN0 t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum_le (by linarith)
  have hdiv_ge : -(1 / 3000000 : ℝ) ≤ witHvap * t / (100 * witBvpN0 t) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  dsimp only [witBvpT0]; exact ⟨by linarith, by linarith⟩

private lemma witBvp_exp_derivs (t : ℝ) :
    HasDerivAt (fun s ↦ 10 + witRelK * witPertL0 * (1 - Real.exp (-s / witRelK)))
      (witBvpL0 t) t ∧
    HasDerivAt (fun s ↦ linearHoldup witHoldup 2 (witBvpL0 s)) (-witBvpL0 t) t := by
  have hkNe : witRelK ≠ 0 := by rw [witRelK_eq]; norm_num
  have hd1 : HasDerivAt (fun s : ℝ ↦ -s / witRelK) (-1 / witRelK) t := by
    convert ((hasDerivAt_id' t).neg).div_const witRelK using 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s / witRelK))
      (Real.exp (-t / witRelK) / witRelK) t := by
    convert (HasDerivAt.exp hd1).const_sub (1 : ℝ) using 1; ring
  refine ⟨?_, ?_⟩
  · convert (hd2.const_mul (witRelK * witPertL0)).const_add 10 using 1
    dsimp only [witBvpL0]; field_simp [hkNe]
  · have hlin : (fun s ↦ linearHoldup witHoldup 2 (witBvpL0 s)) =
        fun s ↦ witRelK * witPertL0 * Real.exp (-s / witRelK) := by
      ext s; rw [wit_linearHoldup_eq, ← witRelK_eq]; dsimp only [witBvpL0]; ring
    rw [hlin]
    convert (HasDerivAt.exp hd1).const_mul (witRelK * witPertL0) using 1
    dsimp only [witBvpL0]; field_simp [hkNe]

private lemma witBvp_solvesRelaxedBvp : SolvesRelaxedBvp
    (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr witTstar
      witRgas witHoldup 2)
    witP0 witHvap 350 (1 / 2) witBvpNappInit witXhalf witBvpTpre witBvpTraj
    (fun j t ↦ (∑ i : Fin 2, witBvpTraj.y j i t) - 1) witBvpEps := by
  let lawsPert := realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
    witTstar witRgas witHoldup 2
  let ctrlBvp := effluxCtrl witBvpEps witP0 witHvap 350
  have h0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
  have h1 : (1 : Fin 2) = ⟨2 - 1, by decide⟩ := rfl
  have hcomp : ∀ t j (i : Fin 2), compNumVal (ctrlBvp.eps t) (fun k ↦ witBvpTraj.L k t)
      (fun k ↦ witBvpTraj.V k t) (fun k m ↦ witBvpTraj.x k m t) (fun k m ↦ witBvpTraj.y k m t)
      0 j i = 0 := fun t j i ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [h0, compNumVal_pot (S := 2) (by decide)]; simp [witBvpTraj]
    · rw [h1, compNumVal_head (S := 2) (by decide)]; simp [witBvpTraj]
  refine ⟨⟨⟨fun j t _ ↦ ?_, fun j i t _ ↦ ?_, fun j t _ ↦ ?_, fun _ _ _ ↦ witXhalf_sum,
    fun _ _ _ _ ↦ rfl, fun j t ht ↦ ?_, fun j t _ ↦ ?_, fun j t _ ↦ ?_⟩, fun j t _ ↦ by ring⟩,
    ?_, ?_, ?_, ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [show witBvpTraj.n 0 =
          fun s ↦ 10 + witRelK * witPertL0 * (1 - Real.exp (-s / witRelK)) from rfl,
        show totMoleRHS ctrlBvp witBvpTraj 0 t = witBvpL0 t from by
          rw [totMoleRHS_def, h0, totMoleVal_pot (by decide)]; simp [witBvpTraj]]
      exact (witBvp_exp_derivs t).1.hasDerivWithinAt
    · rw [show witBvpTraj.n 1 = fun s ↦ linearHoldup witHoldup 2 (witBvpL0 s) from rfl,
        show totMoleRHS ctrlBvp witBvpTraj 1 t = -witBvpL0 t from by
          rw [totMoleRHS_def, h1, totMoleVal_head (by decide)]; simp [witBvpTraj]]
      exact (witBvp_exp_derivs t).2.hasDerivWithinAt
  · rw [show compMoleRHS ctrlBvp witBvpTraj 0 j ⟨i.val, by omega⟩ t = 0 from by
      rw [compMoleRHS_def, hcomp, zero_div]]
    exact hasDerivWithinAt_const t (Set.Icc witBvpTpre 0) _
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [show witBvpTraj.H 0 = fun s ↦ witHvap * s from rfl,
        show enthRHS lawsPert ctrlBvp witBvpTraj 0 t = witHvap from by
          rw [enthRHS_def, h0, enthVal_pot (by decide)]
          change witBvpL0 t * lawsPert.fhl 350 witXhalf - 0 * _ + witHvap = witHvap
          dsimp only [lawsPert]; rw [witDippr_fhl]; ring]
      have hd : HasDerivAt (fun s : ℝ ↦ witHvap * s) witHvap t := by
        simpa using (hasDerivAt_id' t).const_mul witHvap
      exact hd.hasDerivWithinAt
    · rw [show witBvpTraj.H 1 = fun _ ↦ 0 from rfl,
        show enthRHS lawsPert ctrlBvp witBvpTraj 1 t = 0 from by
          rw [enthRHS_def, h1, enthVal_head (by decide)]
          change (1 - witBvpEps t) * 0 * lawsPert.fhl 350 _ - 0 * lawsPert.fhv 350 _ -
            witBvpL0 t * lawsPert.fhl 350 witXhalf + 0 * lawsPert.fhv (witBvpT0 t) _ = 0
          dsimp only [lawsPert]; simp_rw [witDippr_fhl]; norm_num [witXhalf]]
      exact hasDerivWithinAt_const t (Set.Icc witBvpTpre 0) _
  · rw [ColumnTrajectory.xVec_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · change witHvap * t = witBvpN0 t * lawsPert.fhl (witBvpT0 t) witXhalf
      rw [witDippr_fhl]
      have hnPos : witBvpN0 t ≠ 0 := by linarith [witBvpN0_gt9 ht]
      dsimp only [witBvpT0]; field_simp [hnPos]; norm_num [witXhalf]
    · change (0 : ℝ) = witBvpN1 t * lawsPert.fhl 350 witXhalf; rw [witDippr_fhl]; simp
  · fin_cases j; rfl
  · rw [auxVal_def, Fin.sum_univ_two, hcomp, hcomp, add_zero, zero_div]
  · dsimp only [witBvpEps]; ring
  · dsimp only [witBvpEps, witBvpTpre]; norm_num
  · rw [apparatusHoldup_def, Fin.sum_univ_two]
    dsimp only [witBvpTraj, witBvpN0, witBvpN1, witBvpL0, witBvpNappInit]
    simp [neg_zero, zero_div, Real.exp_zero]
  · ext i; rw [apparatusComp_apply, Fin.sum_univ_two, apparatusHoldup_def, Fin.sum_univ_two]
    have hsum : witBvpTraj.n 0 0 + witBvpTraj.n 1 0 = witBvpNappInit := by
      dsimp only [witBvpTraj, witBvpN0, witBvpN1, witBvpL0, witBvpNappInit]
      simp [neg_zero, zero_div, Real.exp_zero]
    have hne : witBvpNappInit ≠ 0 := by
      dsimp only [witBvpNappInit, witPertL0]; rw [wit_linearHoldup_eq, witPertD_eq]; norm_num
    rw [hsum]; change (witBvpTraj.n 0 0 * (1 / 2) + witBvpTraj.n 1 0 * (1 / 2)) /
      witBvpNappInit = 1 / 2
    rw [← add_mul, hsum]; field_simp [hne]

private lemma witBvp_traj_bounds :
    ∀ j, ∀ t ∈ Set.Icc witBvpTpre 0,
      ((∑ i : Fin 2, witBvpTraj.y j i t) - 1 ≠ 0) ∧
      0 < witBvpTraj.n j t ∧ 0 < witBvpTraj.T j t ∧
      witBvpTraj.xVec j t ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) := by
  have hc2gt : 1 + 9 / 10 ^ 7 < 2 * witPertC0 := by
    dsimp only [witPertC0]; rw [witPertD_eq]; norm_num
  intro j t ht; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have hT0 : 350 - 1 / 3000000 ≤ witBvpT0 t ∧ witBvpT0 t ≤ 350 := witBvpT0_bounds ht
    have hT0Pos : 0 < witBvpT0 t := by linarith
    have hz : -(1 / 10 ^ 8 : ℝ) ≤ 10 - 3500 / witBvpT0 t := by
      have hmul : (-(1 / 10 ^ 8 : ℝ)) * witBvpT0 t ≤ 10 * witBvpT0 t - 3500 := by nlinarith
      have hdiv : -(1 / 10 ^ 8 : ℝ) ≤ (10 * witBvpT0 t - 3500) / witBvpT0 t :=
        (le_div_iff₀ hT0Pos).mpr hmul
      convert hdiv using 1; field_simp [hT0Pos.ne']
    have hexp : 1 - 1 / 10 ^ 8 ≤ Real.exp (10 - 3500 / witBvpT0 t) := by
      linarith [Real.add_one_le_exp (10 - 3500 / witBvpT0 t)]
    have hsum : ∑ i : Fin 2, witBvpTraj.y 0 i t =
        (2 * witPertC0) * Real.exp (10 - 3500 / witBvpT0 t) := by
      rw [Fin.sum_univ_two]
      change (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
          witTstar witRgas witHoldup 2).fvle 0 witP0 (witBvpT0 t) witXhalf +
        (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
          witTstar witRgas witHoldup 2).fvle 1 witP0 (witBvpT0 t) witXhalf = _
      rw [witAntoine_fvle (Real.log (2 * witPertC0)) 0 hT0Pos.ne',
        witAntoine_fvle (Real.log (2 * witPertC0)) 1 hT0Pos.ne',
        Real.exp_add, Real.exp_log (by linarith [witPertC0_pos])]
      ring
    have hgt : 1 < ∑ i : Fin 2, witBvpTraj.y 0 i t := by
      rw [hsum]
      have h1 : (1 + 9 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 8) ≤
          (2 * witPertC0) * Real.exp (10 - 3500 / witBvpT0 t) := by
        nlinarith
      linarith
    exact ⟨by linarith, by change 0 < witBvpN0 t; linarith [witBvpN0_gt9 ht], hT0Pos,
      witXhalf_inSimplex⟩
  · have hsum : ∑ i : Fin 2, witBvpTraj.y 1 i t = 2 * witPertC0 := by
      rw [Fin.sum_univ_two]
      change (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
          witTstar witRgas witHoldup 2).fvle 0 witP0 350 witXhalf +
        (realColumnLaws (witAntoine (Real.log (2 * witPertC0))) witNrtl witAlpha witDippr
          witTstar witRgas witHoldup 2).fvle 1 witP0 350 witXhalf = _
      rw [witAntoine_fvle (Real.log (2 * witPertC0)) 0 (by norm_num),
        witAntoine_fvle (Real.log (2 * witPertC0)) 1 (by norm_num),
        show (10 : ℝ) - 3500 / 350 + Real.log (2 * witPertC0) = Real.log (2 * witPertC0) from by
          ring, Real.exp_log (by linarith [witPertC0_pos])]
      ring
    have hn1 : 0 < witBvpTraj.n 1 t := by
      change 0 < linearHoldup witHoldup 2 (witBvpL0 t)
      rw [wit_linearHoldup_eq]; dsimp only [witBvpL0, witPertL0]; rw [witPertD_eq]; positivity
    exact ⟨by rw [hsum]; linarith, hn1, by change (0 : ℝ) < 350; norm_num, witXhalf_inSimplex⟩

/-- Concrete binary (`S = 2, C = 2`) intended-domain witness inhabiting `SolvesRelaxedBvp` on
`Set.Icc tpre 0` (`tpre = -10⁻⁸`) with nonvanishing `slack`, matching `witPertTraj` at `t = 0`
on `Set.Ioo (-1) 1`, and preserving `(n^{app,0}, x^{app,0})` via
`auxiliary_ivp_satisfies_apparatus_ic` for the same `realColumnLaws` parameters as
`intended_domain_nonvacuity_realColumnLaws`. -/
theorem intended_domain_auxiliary_ivp_witness :
    ∃ (antoinePert : Fin 2 → AntoineParams) (nrtl : NrtlParams 2)
      (alpha : Fin 2 → Fin 2 → ℝ) (dippr : Fin 2 → Dippr100Params)
      (holdup : LinearHoldupParams) (Tref Rgas P₀ Q₀Bvp Q₀Pert Tcond₀Pert eps₀
        nappInit tpre : ℝ) (xappInit : Fin 2 → ℝ)
      (ctrlPert : ColumnControls) (trajBvp trajPert : ColumnTrajectory 2 2)
      (slack : Fin 2 → ℝ → ℝ) (eps : ℝ → ℝ) (δ : Fin 2 → Fin 2 → ℝ),
      let lawsPert := realColumnLaws antoinePert nrtl alpha dippr Tref Rgas holdup 2
      nrtl.a 0 1 = 1 ∧ nrtl.a 1 0 = 1 ∧ (∀ i, (dippr i).c1 = 100) ∧ holdup = ⟨4.2, 5, 1⟩ ∧
      0 < P₀ ∧ 0 < Q₀Bvp ∧ 0 < Q₀Pert ∧ 0 < Tcond₀Pert ∧ 0 < nappInit ∧
      xappInit ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) ∧
      tpre < 0 ∧ eps tpre = 0 ∧ eps 0 = eps₀ ∧ eps₀ ≠ 0 ∧ (∀ j i, δ j i ≠ 0) ∧
      ctrlPert.eps = (fun _ ↦ eps₀) ∧ ctrlPert.P = (fun _ ↦ P₀) ∧
      (∀ j, ∀ t ∈ Set.Icc tpre 0,
        slack j t ≠ 0 ∧ 0 < trajBvp.n j t ∧ 0 < trajBvp.T j t ∧
        trajBvp.xVec j t ∈
          Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        0 < trajPert.n j t ∧ 0 < trajPert.T j t ∧ 0 < trajPert.V j t ∧
        trajPert.xVec j t ∈
          Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      SolvesRelaxedBvp lawsPert P₀ Q₀Bvp 350 eps₀ nappInit xappInit tpre trajBvp slack eps ∧
      SolvesPerturbed lawsPert ctrlPert trajPert δ (Set.Ioo (-1) 1) ∧
      (∀ j, trajPert.n j 0 = trajBvp.n j 0) ∧
      (∀ (j : Fin 2) (i : Fin 1),
        trajPert.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 2 1)⟩ 0 =
          trajBvp.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 2 1)⟩ 0) ∧
      apparatusHoldup trajPert 0 = nappInit ∧ apparatusComp trajPert 0 = xappInit := by
  have hbvp := witBvp_solvesRelaxedBvp
  have hivp := wit_solvesPerturbed_on (Set.Ioo (-1 : ℝ) 1)
  have hn0 : ∀ j : Fin 2, witPertTraj.n j 0 = witBvpTraj.n j 0 := fun j ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · dsimp only [witPertTraj, witBvpTraj, witBvpN0]
      simp [neg_zero, zero_div, Real.exp_zero]
    · dsimp only [witPertTraj, witBvpTraj, witBvpN1, witBvpL0]
      simp [neg_zero, zero_div, Real.exp_zero]
  have hx0 : ∀ (j : Fin 2) (i : Fin 1),
      witPertTraj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 2 1)⟩ 0 =
        witBvpTraj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 2 1)⟩ 0 := fun _ _ ↦ rfl
  have hic := auxiliary_ivp_satisfies_apparatus_ic (by decide : 1 ≤ 2)
    (by norm_num [witBvpTpre] : witBvpTpre ≤ 0) hbvp hivp
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) hn0 hx0
  have hT1Pos : 0 < witPertT1 := by linarith [witPertT1_bounds.1]
  have hnappPos : 0 < witBvpNappInit := by
    dsimp only [witBvpNappInit, witPertL0]; rw [wit_linearHoldup_eq, witPertD_eq]; norm_num
  have hpertPos : ∀ j, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      0 < witPertTraj.n j t ∧ 0 < witPertTraj.T j t ∧ 0 < witPertTraj.V j t ∧
      witPertTraj.xVec j t ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) := by
    intro j t ht; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · refine ⟨?_, by norm_num [witPertTraj], ?_, witXhalf_inSimplex⟩
      · change 0 < 10 + (-(1 / 2 + 2 * witPertD)) * t
        rw [witPertD_eq]; nlinarith [ht.1, ht.2]
      · change 0 < witPertV0; dsimp only [witPertV0]; rw [witPertD_eq]; positivity
    · have hn1 : 0 < witPertTraj.n 1 t := by
        change 0 < linearHoldup witHoldup 2 witPertL0; rw [wit_linearHoldup_eq]
        dsimp only [witPertL0]; rw [witPertD_eq]; positivity
      have hV1 : 0 < witPertTraj.V 1 t := by
        change 0 < witPertV1; dsimp only [witPertV1]; rw [witPertD_eq]; positivity
      exact ⟨hn1, hT1Pos, hV1, witXhalf_inSimplex⟩
  exact ⟨witAntoine (Real.log (2 * witPertC0)), witNrtl, witAlpha, witDippr, witHoldup,
    witTstar, witRgas, witP0, witHvap, witPertQ0, witPertTcond0, 1 / 2, witBvpNappInit,
    witBvpTpre, witXhalf, constCtrl (1 / 2) witP0 witPertQ0 witPertTcond0, witBvpTraj, witPertTraj,
    (fun j t ↦ (∑ i : Fin 2, witBvpTraj.y j i t) - 1), witBvpEps, (fun _ _ ↦ witPertD),
    by simp [witNrtl], by simp [witNrtl], fun _ ↦ rfl, rfl, by norm_num [witP0],
    by norm_num [witHvap, witRgas], witPertQ0_pos, witPertTcond0_pos, hnappPos, witXhalf_inSimplex,
    by norm_num [witBvpTpre], hbvp.epsStart, hbvp.epsEnd, by norm_num,
    fun _ _ ↦ by rw [witPertD_eq]; norm_num, rfl, rfl, witBvp_traj_bounds, hpertPos, hbvp, hivp,
    hn0, hx0, hic.1, hic.2⟩

/-- Concrete `S = 2, C = 2` stationary outer-loop witness on `realColumnLaws` inhabiting
`InnerLoopStageEqs`, `InnerLoopBubbleSum`, strict pot feasibility `0 < n^0`,
`n^0 = outerLoopPotHoldup nappInit nTail`, `outerLoopApparatusComp = xappInit`, and
`SolvesUnpert ... ∧ ∀ t, apparatusHoldup ... = nappInit ∧ apparatusComp ... = xappInit` via
`outerLoop_stationary_sol_of_feasible`. -/
theorem intended_domain_outerLoop_witness :
    ∃ (antoine : Fin 2 → AntoineParams) (nrtl : NrtlParams 2)
      (alpha : Fin 2 → Fin 2 → ℝ) (dippr : Fin 2 → Dippr100Params)
      (holdup : LinearHoldupParams) (Tref Rgas P₀ Q₀ Tcond₀ nappInit : ℝ)
      (xappInit : Fin 2 → ℝ) (nSt : Fin 2 → ℝ) (xSt ySt : Fin 2 → Fin 2 → ℝ)
      (HSt TSt : Fin 2 → ℝ) (LSt : Fin 1 → ℝ) (VSt : Fin 2 → ℝ),
      let laws := realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup 2
      nrtl.a 0 1 = 1 ∧ nrtl.a 1 0 = 1 ∧ (∀ i, (dippr i).c1 = 100) ∧ holdup = ⟨4.2, 5, 1⟩ ∧
      0 < P₀ ∧ 0 < Q₀ ∧ 0 < Tcond₀ ∧ 0 < nappInit ∧
      xappInit ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) ∧
      (∀ j, xSt j ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, 0 < nSt j) ∧ (∀ j, 0 < TSt j) ∧ (∀ j, 0 < VSt j) ∧ (∀ j, 0 < LSt j) ∧
      InnerLoopStageEqs laws P₀ Q₀ Tcond₀ nSt xSt ySt HSt TSt LSt VSt ∧
      InnerLoopBubbleSum laws P₀ xSt TSt ∧
      nSt ⟨0, by decide⟩ =
        outerLoopPotHoldup (S := 2) nappInit (fun j : Fin 1 ↦ nSt ⟨j.val + 1, by omega⟩) ∧
      0 < nSt ⟨0, by decide⟩ ∧
      outerLoopApparatusComp (S := 2) nappInit (nSt ⟨0, by decide⟩) (xSt ⟨0, by decide⟩)
        (fun j : Fin 1 ↦ nSt ⟨j.val + 1, by omega⟩)
        (fun j : Fin 1 ↦ xSt ⟨j.val + 1, by omega⟩) = xappInit ∧
      (SolvesUnpert laws (constCtrl 0 P₀ Q₀ Tcond₀)
        (constTrajectory nSt xSt ySt HSt TSt LSt VSt) (Set.Ioo 0 1) ∧
       ∀ t, apparatusHoldup (constTrajectory nSt xSt ySt HSt TSt LSt VSt) t = nappInit ∧
         apparatusComp (constTrajectory nSt xSt ySt HSt TSt LSt VSt) t = xappInit) := by
  let laws := realColumnLaws (witAntoine 0) witNrtl witAlpha witDippr witTstar witRgas witHoldup 2
  let nSt : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 10 else linearHoldup witHoldup 2 1
  let xSt : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let ySt : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let HSt : Fin 2 → ℝ := fun _ ↦ 0; let TSt : Fin 2 → ℝ := fun _ ↦ 350
  let LSt : Fin 1 → ℝ := fun _ ↦ 1; let VSt : Fin 2 → ℝ := fun _ ↦ 1
  let nappInit : ℝ := 10 + linearHoldup witHoldup 2 1
  have hEqs : InnerLoopStageEqs laws witP0 witHvap 350 nSt xSt ySt HSt TSt LSt VSt := by
    rw [innerLoopStageEqs_iff]
    refine ⟨fun j i ↦ ?_, fun h0 ↦ ?_, fun j hj0 ↦ ?_, fun _ _ ↦ rfl, fun j ↦ by fin_cases j; rfl,
      fun j ↦ by fin_cases j; rfl, fun j ↦ ?_⟩
    · change (1 / 2 : ℝ) = laws.fvle i witP0 350 witXhalf
      rw [witAntoine_fvle 0 i (by norm_num)]; norm_num
    · have h0lt : (⟨0, h0⟩ : Fin 2).val + 1 < 2 := Nat.succ_lt_succ Nat.zero_lt_one
      rw [nextStageTemp_lt h0lt, witDippr_fhl, wit_fhv _ (by norm_num)]
      have hden : (ySt ⟨0, h0⟩ 0 + ySt ⟨0, h0⟩ 1) * (100 * (TSt ⟨0 + 1, h0lt⟩ - 350)) -
          (ySt ⟨0, h0⟩ 0 + ySt ⟨0, h0⟩ 1) * (100 * (TSt ⟨0, h0⟩ - 350) + witHvap) = -witHvap := by
        norm_num [ySt, TSt]
      rw [hden]; simp only [VSt]; field_simp [(by norm_num [witHvap, witRgas] : witHvap ≠ 0)]
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exfalso; exact absurd hj0 (by decide)
      · have hnt : nextStageTemp TSt 350 1 = 350 := nextStageTemp_head (by decide) TSt 350
        rw [hnt]; change VSt 1 = VSt 0 * ((laws.fhl 350 witXhalf - laws.fhv 350 witXhalf) /
          (laws.fhl 350 witXhalf - laws.fhv 350 witXhalf))
        rw [witDippr_fhl, wit_fhv _ (by norm_num)]
        have hne : witHvap ≠ 0 := by norm_num [witHvap, witRgas]
        norm_num [VSt, witXhalf]; field_simp [hne]
    · change _ = _ * laws.fhl 350 witXhalf; rw [witDippr_fhl]; simp [HSt]
  have hBub : InnerLoopBubbleSum laws witP0 xSt TSt := by
    rw [innerLoopBubbleSum_iff]; intro j; rw [Fin.sum_univ_two]
    change laws.fvle 0 witP0 350 witXhalf + laws.fvle 1 witP0 350 witXhalf = 1
    rw [witAntoine_fvle 0 0 (by norm_num), witAntoine_fvle 0 1 (by norm_num)]; norm_num
  have hDen : ∀ j, laws.fhl (nextStageTemp TSt 350 j) (ySt j) - laws.fhv (TSt j) (ySt j) ≠ 0 := by
    intro j
    have hnt : nextStageTemp TSt 350 j = 350 := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [nextStageTemp_lt (by decide)]
      · exact nextStageTemp_head (by decide) TSt 350
    rw [hnt, witDippr_fhl, wit_fhv _ (by norm_num)]; norm_num [ySt, TSt, witHvap, witRgas]
  have hn0Eq : nSt ⟨0, by decide⟩ =
      outerLoopPotHoldup (S := 2) nappInit (fun j : Fin 1 ↦ nSt ⟨j.val + 1, by omega⟩) := by
    rw [outerLoopPotHoldup_def, Fin.sum_univ_one]
    dsimp only [nSt, nappInit]; norm_num
  have hFeas : 0 < nSt ⟨0, by decide⟩ := by norm_num [nSt]
  have hnappPos : 0 < nappInit := by
    dsimp only [nappInit]; rw [wit_linearHoldup_eq]; norm_num
  have hCompEq : outerLoopApparatusComp (S := 2) nappInit (nSt ⟨0, by decide⟩) (xSt ⟨0, by decide⟩)
      (fun j : Fin 1 ↦ nSt ⟨j.val + 1, by omega⟩)
      (fun j : Fin 1 ↦ xSt ⟨j.val + 1, by omega⟩) = witXhalf := by
    ext i; rw [outerLoopApparatusComp_apply, Fin.sum_univ_one]
    change (10 * (1 / 2) + linearHoldup witHoldup 2 1 * (1 / 2)) / nappInit = 1 / 2
    rw [← add_mul]; dsimp only [nappInit] at hnappPos ⊢; field_simp [hnappPos.ne']
  have hSol := outerLoop_stationary_sol_of_feasible (S := 2) (by decide) witXhalf_inSimplex
    (by norm_num [witHvap, witRgas])
    (fun l hl ↦ linearHoldup_ne_zero (by decide) (by norm_num [witHoldup]) (by norm_num [witHoldup])
      (by norm_num [witHoldup]) hl)
    hEqs hBub hDen hn0Eq hFeas hCompEq (Set.Ioo 0 1)
  have hnPos : ∀ j : Fin 2, 0 < nSt j := fun j ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · norm_num [nSt]
    · dsimp only [nSt]; rw [wit_linearHoldup_eq]; norm_num
  exact ⟨witAntoine 0, witNrtl, witAlpha, witDippr, witHoldup, witTstar, witRgas, witP0,
    witHvap, 350, nappInit, witXhalf, nSt, xSt, ySt, HSt, TSt, LSt, VSt,
    by simp [witNrtl], by simp [witNrtl], fun _ ↦ rfl, rfl, by norm_num [witP0],
    by norm_num [witHvap, witRgas], by norm_num, hnappPos, witXhalf_inSimplex,
    fun _ ↦ witXhalf_inSimplex, hnPos, fun _ ↦ by norm_num [TSt], fun _ ↦ by norm_num [VSt],
    fun _ ↦ by norm_num [LSt], hEqs, hBub, hn0Eq, hFeas, hCompEq, hSol⟩

end NonvacuityWitness

end Papers.arxiv_2506_21483
