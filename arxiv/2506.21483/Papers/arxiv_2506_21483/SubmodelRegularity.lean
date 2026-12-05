/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

public import Papers.arxiv_2506_21483.AlternativeJacobians
public import Papers.arxiv_2506_21483.RelaxedJacobians
public import Papers.arxiv_2506_21483.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Papers.arxiv_2506_21483.Initialization
import Papers.arxiv_2506_21483.ThermodynamicsReduction
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Concrete Submodel $C^2$ Regularity and Relaxed/Alternative Jacobian Witnesses

$C^2$ regularity of the concrete Extended Antoine + NRTL + DIPPR 100 + Clausius-Clapeyron +
linear holdup column laws (`realColumnLaws`), together with joint intended-domain non-vacuity
witnesses for `regularity_of_relaxed_system` and `regularity_of_alternative_system`.

## Main declarations

* `Papers.arxiv_2506_21483.lawsC2On_realColumnLaws`: `LawsC2On` certificate for `realColumnLaws`
  on `(realVleDomain, Set.univ, realVaporDomain, Set.univ)`.
* `Papers.arxiv_2506_21483.intended_domain_relaxed_and_alternative_regularity`: concrete
  intended-domain witness (`S = 2`, `C = 2`, non-ideal NRTL `a₀₁ = a₁₀ = 1`, DIPPR 100
  `C_{1i} = 100`, linear holdup `n_ref = 4.2, B_ref = 5, h = 1`, `ε = 1/2`, `P₀ = 101330`)
  jointly inhabiting `LawsC2On`, `SolvesRelaxed`, `regularity_of_relaxed_system`,
  `SolvesAlternative`, and `regularity_of_alternative_system`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Appendix A.1 (`app:submodels`),
  Appendix A.5.2 (`prop:regularity-of-relaxed-system`), and Appendix A.5.3
  (`prop:regularity-of-alternative-system`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators

section ConcreteRegularity

/-- `realColumnLaws` satisfies `LawsC2On` on `(realVleDomain, Set.univ, realVaporDomain, Set.univ)`.
-/
theorem lawsC2On_realColumnLaws {C : ℕ} (antoine : Fin C → AntoineParams) (nrtl : NrtlParams C)
    (alpha : Fin C → Fin C → ℝ) (dippr : Fin C → Dippr100Params) (Tref Rgas : ℝ)
    (holdup : LinearHoldupParams) (S : ℕ) :
    LawsC2On (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S)
      (realVleDomain antoine nrtl alpha) Set.univ (realVaporDomain antoine) Set.univ := by
  rw [lawsC2On_iff]
  exact ⟨isOpen_realVleDomain antoine nrtl alpha, isOpen_univ, isOpen_realVaporDomain antoine,
    isOpen_univ, contDiffOn_two_realColumnLaws_fvle antoine nrtl alpha dippr Tref Rgas holdup S,
    contDiffOn_two_realColumnLaws_fhl antoine nrtl alpha dippr Tref Rgas holdup S,
    contDiffOn_two_realColumnLaws_fhv antoine nrtl alpha dippr Tref Rgas holdup S,
    contDiffOn_two_realColumnLaws_fhold antoine nrtl alpha dippr Tref Rgas holdup S⟩

private noncomputable def regNrtl : NrtlParams 2 :=
  ⟨fun i j ↦ if i = j then 0 else 1, fun _ _ ↦ 0⟩
private noncomputable def regAlpha : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ defaultAlpha
private def regDippr : Fin 2 → Dippr100Params := fun _ ↦ ⟨100, 0, 0, 0, 0⟩
private def regHoldup : LinearHoldupParams := ⟨4.2, 5, 1⟩
private noncomputable def regP0 : ℝ := 101330
private noncomputable def regRgas : ℝ := 831 / 100
private noncomputable def regTstar : ℝ := 350
private noncomputable def regHvap : ℝ := 3500 * regRgas
private noncomputable def regXhalf : Fin 2 → ℝ := fun _ ↦ 1 / 2
private noncomputable def regAntoine (shift : ℝ) : Fin 2 → AntoineParams := fun i ↦
  ⟨Real.log regP0 + 10 - nrtlLogGamma regNrtl regAlpha i regTstar regXhalf + shift,
    -3500, 0, 0, 0, 0, 0⟩

private lemma regXhalf_inSimplex :
    regXhalf ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ)) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun _ ↦ by norm_num [regXhalf], ?_⟩
  rw [Fin.sum_univ_two]; norm_num [regXhalf]

private lemma regXhalf_sum : (∑ i : Fin 2, regXhalf i) = 1 :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp regXhalf_inSimplex).2

private lemma regNrtl_gamma_const (i : Fin 2) (T : ℝ) :
    nrtlGamma regNrtl regAlpha i T regXhalf = nrtlGamma regNrtl regAlpha i regTstar regXhalf := by
  have htau : ∀ r s : Fin 2, nrtlTau regNrtl r s T = nrtlTau regNrtl r s regTstar := fun r s ↦ by
    rw [nrtlTau_def, nrtlTau_def]; split_ifs <;> simp [regNrtl]
  have hg : ∀ r s : Fin 2, nrtlG regNrtl regAlpha r s T = nrtlG regNrtl regAlpha r s regTstar :=
    fun r s ↦ by rw [nrtlG_def, nrtlG_def, htau r s]
  rw [nrtlGamma_def, nrtlGamma_def, nrtlLogGamma_def, nrtlLogGamma_def]; simp only [htau, hg]

private lemma regAntoine_fvle (shift : ℝ) (i : Fin 2) {T : ℝ} (hT : T ≠ 0) :
    (realColumnLaws (regAntoine shift) regNrtl regAlpha regDippr regTstar regRgas regHoldup 2).fvle
      i regP0 T regXhalf = (1 / 2) * Real.exp (10 - 3500 / T + shift) := by
  change raoultFvle (regAntoine shift) regNrtl regAlpha i regP0 T regXhalf = _
  rw [raoultFvle_def, psat_def, regNrtl_gamma_const, nrtlGamma_def]
  simp only [regAntoine, zero_add, zero_mul, add_zero]
  have hP0 : (0 : ℝ) < regP0 := by norm_num [regP0]
  have harg : Real.log regP0 + 10 - nrtlLogGamma regNrtl regAlpha i regTstar regXhalf + shift +
      (-3500 : ℝ) / T = Real.log regP0 + (10 - 3500 / T + shift) -
        nrtlLogGamma regNrtl regAlpha i regTstar regXhalf := by ring
  rw [harg, Real.exp_sub, Real.exp_add, Real.exp_log hP0]
  have hne : Real.exp (nrtlLogGamma regNrtl regAlpha i regTstar regXhalf) ≠ 0 :=
    (Real.exp_pos _).ne'
  change _ / regP0 * _ * (1 / 2) = _; field_simp [hne, hP0.ne']

private lemma regDippr_fhl (shift : ℝ) (T : ℝ) (x : Fin 2 → ℝ) :
    (realColumnLaws (regAntoine shift) regNrtl regAlpha regDippr regTstar regRgas regHoldup 2).fhl
      T x = (x 0 + x 1) * (100 * (T - 350)) := by
  change ∑ i : Fin 2, x i * liquidEnthalpy (regDippr i) regTstar T = _
  rw [Fin.sum_univ_two]; simp_rw [liquidEnthalpy_eq_poly, regDippr, regTstar]; ring

private lemma reg_fhv (shift : ℝ) {T : ℝ} (hT : T ≠ 0) (y : Fin 2 → ℝ) :
    (realColumnLaws (regAntoine shift) regNrtl regAlpha regDippr regTstar regRgas regHoldup 2).fhv
      T y = (y 0 + y 1) * (100 * (T - 350) + regHvap) := by
  change ∑ i : Fin 2, y i * vaporEnthalpy (regAntoine shift i) (regDippr i) regTstar regRgas T = _
  rw [Fin.sum_univ_two]; simp_rw [vaporEnthalpy_def, liquidEnthalpy_eq_poly, regDippr, regTstar]
  have hhv : ∀ i : Fin 2,
      clausiusClapeyronHvap (regAntoine shift i) regRgas T = regHvap := fun i ↦ by
    have hCT : (regAntoine shift i).C + T ≠ 0 := by simpa [regAntoine] using hT
    rw [clausiusClapeyronHvap_eq (regAntoine shift i) regRgas hT hCT]
    simp only [regAntoine, zero_add, zero_mul, add_zero, neg_neg, zero_div]
    change regRgas * T ^ 2 * (3500 / T ^ 2) = 3500 * regRgas; field_simp [hT]
  simp_rw [hhv]; ring

private lemma reg_derivHold_eq (shift L : ℝ) : derivHold (realColumnLaws (regAntoine shift)
    regNrtl regAlpha regDippr regTstar regRgas regHoldup 2) L = 756 / 25 := by
  rw [derivHold_def]; exact (hasDerivAt_linearHoldup regHoldup 2 L).deriv.trans
    (by rw [cHoldup_def]; norm_num [regHoldup])

private lemma reg_sum_partialTvle_zero : (∑ i : Fin 2, partialTvle (realColumnLaws
    (regAntoine 0) regNrtl regAlpha regDippr regTstar regRgas regHoldup 2) i regP0 350 regXhalf) =
    1 / 35 := by
  have hterm : ∀ i : Fin 2, partialTvle (realColumnLaws (regAntoine 0) regNrtl regAlpha regDippr
      regTstar regRgas regHoldup 2) i regP0 350 regXhalf = 1 / 70 := fun i ↦ by
    rw [partialTvle_def]
    have hev : (fun t : ℝ ↦ (realColumnLaws (regAntoine 0) regNrtl regAlpha regDippr regTstar
        regRgas regHoldup 2).fvle i regP0 t regXhalf) =ᶠ[nhds 350]
        fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 - 3500 / t) := by
      filter_upwards [isOpen_ne.mem_nhds (by norm_num : (350 : ℝ) ≠ 0)] with t ht
      rw [regAntoine_fvle 0 i ht, add_zero]
    have hdiv : HasDerivAt (fun t : ℝ ↦ (3500 : ℝ) / t) (-(1 / 35)) 350 := by
      convert (hasDerivAt_const (350 : ℝ) (3500 : ℝ)).fun_div (hasDerivAt_id' 350)
        (by norm_num) using 1; norm_num
    have hexp : HasDerivAt (fun t : ℝ ↦ 10 - 3500 / t) (1 / 35) 350 := by
      convert (hasDerivAt_const (350 : ℝ) (10 : ℝ)).fun_sub hdiv using 1; norm_num
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (10 - 3500 / t)) (1 / 70) 350 := by
      convert (HasDerivAt.exp hexp).const_mul (1 / 2 : ℝ) using 1; norm_num
    rw [hev.deriv_eq]; exact hd.deriv
  rw [Fin.sum_univ_two, hterm 0, hterm 1]; norm_num

private noncomputable def regAltTraj : ColumnTrajectory 2 2 where
  n j t := if j.val = 0 then 10 + (-1 / 2) * t else linearHoldup regHoldup 2 (1 / 2)
  x _ _ _ := 1 / 2; y _ _ _ := 1 / 2; H _ _ := 0; T _ _ := 350; L _ _ := 1 / 2; V _ _ := 1

private noncomputable def regRelK : ℝ := cHoldup regHoldup * (regHoldup.height / ((2 : ℝ) - 1))
private lemma regRelK_eq : regRelK = 756 / 25 := by
  dsimp only [regRelK]; rw [cHoldup_def]; norm_num [regHoldup]
private noncomputable def regRelN0 (t : ℝ) : ℝ :=
  10 + (regRelK / 2) * (1 - Real.exp (-t / regRelK))
private noncomputable def regRelL0 (t : ℝ) : ℝ := (1 / 2) * Real.exp (-t / regRelK)
private noncomputable def regRelN1 (t : ℝ) : ℝ := (regRelK / 2) * Real.exp (-t / regRelK)
private noncomputable def regRelT0 (t : ℝ) : ℝ := 350 + (regHvap * t) / (100 * regRelN0 t)

private lemma regRelN0_ge {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 10 ≤ regRelN0 t := by
  have hnn : 0 ≤ (regRelK / 2) * (1 - Real.exp (-t / regRelK)) :=
    mul_nonneg (by rw [regRelK_eq]; norm_num) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) (by rw [regRelK_eq]; norm_num))))
  dsimp only [regRelN0]; linarith

private lemma regRelT0_gt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 350 < regRelT0 t := by
  have hnum : 0 < regHvap * t := mul_pos (by norm_num [regHvap, regRgas]) ht.1
  have hden : 0 < 100 * regRelN0 t := by linarith [regRelN0_ge ht]
  dsimp only [regRelT0]; linarith [div_pos hnum hden]

private noncomputable def regRelTraj : ColumnTrajectory 2 2 where
  n j t := if j.val = 0 then regRelN0 t else regRelN1 t
  x _ _ _ := 1 / 2
  y j i t := (realColumnLaws (regAntoine (Real.log 2)) regNrtl regAlpha regDippr
    regTstar regRgas regHoldup 2).fvle i regP0 (if j.val = 0 then regRelT0 t else 350) regXhalf
  H j t := if j.val = 0 then regHvap * t else 0
  T j t := if j.val = 0 then regRelT0 t else 350; L _ t := regRelL0 t; V _ _ := 0

private lemma regRel_exp_derivs (t : ℝ) :
    HasDerivAt (fun s ↦ 10 + regRelK / 2 * (1 - Real.exp (-s / regRelK))) (regRelL0 t) t ∧
    HasDerivAt (fun s ↦ regRelK / 2 * Real.exp (-s / regRelK)) (-regRelL0 t) t := by
  have hkNe : regRelK ≠ 0 := by rw [regRelK_eq]; norm_num
  have hd1 : HasDerivAt (fun s : ℝ ↦ -s / regRelK) (-1 / regRelK) t := by
    convert ((hasDerivAt_id' t).neg).div_const regRelK using 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s / regRelK))
      (Real.exp (-t / regRelK) / regRelK) t := by
    convert (HasDerivAt.exp hd1).const_sub (1 : ℝ) using 1; ring
  refine ⟨?_, ?_⟩
  · convert (hd2.const_mul (regRelK / 2)).const_add 10 using 1
    rw [show regRelL0 t = 1 / 2 * Real.exp (-t / regRelK) from rfl]; field_simp [hkNe]
  · convert (HasDerivAt.exp hd1).const_mul (regRelK / 2) using 1
    rw [show regRelL0 t = 1 / 2 * Real.exp (-t / regRelK) from rfl]; field_simp [hkNe]

/-- Concrete intended-domain witness inhabiting `LawsC2On`, `SolvesRelaxed` with
`regularity_of_relaxed_system` (`IsUnit`), and `SolvesAlternative` with
`regularity_of_alternative_system` (`IsUnit`) on `realColumnLaws` (`S = 2, C = 2`). -/
theorem intended_domain_relaxed_and_alternative_regularity :
    let I := Set.Ioo (0 : ℝ) 1
    ∃ (antoineAlt antoineRel : Fin 2 → AntoineParams)
      (nrtl : NrtlParams 2) (alpha : Fin 2 → Fin 2 → ℝ) (dippr : Fin 2 → Dippr100Params)
      (holdup : LinearHoldupParams) (Tref Rgas : ℝ)
      (ctrlAlt ctrlRel : ColumnControls) (trajAlt trajRel : ColumnTrajectory 2 2)
      (slack : Fin 2 → ℝ → ℝ),
      nrtl.a 0 1 = 1 ∧ nrtl.a 1 0 = 1 ∧ (∀ i, (dippr i).c1 = 100) ∧ holdup = ⟨4.2, 5, 1⟩ ∧
      LawsC2On (realColumnLaws antoineAlt nrtl alpha dippr Tref Rgas holdup 2)
        (realVleDomain antoineAlt nrtl alpha) Set.univ (realVaporDomain antoineAlt) Set.univ ∧
      SolvesAlternative (realColumnLaws antoineAlt nrtl alpha dippr Tref Rgas holdup 2)
        ctrlAlt trajAlt I ∧
      (∀ t ∈ I, IsUnit (coordJacobian
        (altAlgMap (realColumnLaws antoineAlt nrtl alpha dippr Tref Rgas holdup 2)
          (ctrlAlt.eps t) (ctrlAlt.P t) (ctrlAlt.Q t) (ctrlAlt.Tcond t)
          (derivWithin ctrlAlt.P I t) (fun k ↦ trajAlt.n k t) (diffXHat trajAlt t))
        (altAlgOfTraj (by decide) trajAlt t))) ∧
      SolvesRelaxed (realColumnLaws antoineRel nrtl alpha dippr Tref Rgas holdup 2)
        ctrlRel trajRel slack I ∧
      (∀ j, ∀ t ∈ I, slack j t ≠ 0) ∧
      (∀ t ∈ I, IsUnit (coordJacobian
        (relaxAlgMap (realColumnLaws antoineRel nrtl alpha dippr Tref Rgas holdup 2)
          (ctrlRel.eps t) (ctrlRel.P t) (fun k ↦ trajRel.n k t) (diffXHat trajRel t)
          (fun k ↦ trajRel.H k t))
        (relaxAlgOfTraj (by decide) trajRel slack t))) := by
  intro I
  let lawsAlt := realColumnLaws (regAntoine 0) regNrtl regAlpha regDippr regTstar regRgas
    regHoldup 2
  let lawsRel := realColumnLaws (regAntoine (Real.log 2)) regNrtl regAlpha regDippr regTstar
    regRgas regHoldup 2
  let ctrlAlt := constCtrl (1 / 2) regP0 regHvap 350
  let ctrlRel := constCtrl (1 / 2) regP0 regHvap 350
  let slack : Fin 2 → ℝ → ℝ := fun j t ↦ (∑ i : Fin 2, regRelTraj.y j i t) - 1
  have hc2Alt := lawsC2On_realColumnLaws (regAntoine 0) regNrtl regAlpha regDippr regTstar regRgas
    regHoldup 2
  have hc1Rel := lawsC1On_realColumnLaws (regAntoine (Real.log 2)) regNrtl regAlpha regDippr
    regTstar regRgas regHoldup 2
  have h0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl; have h1 : (1 : Fin 2) = ⟨2 - 1, by decide⟩ := rfl
  have hMod : SolvesModBasic lawsAlt ctrlAlt regAltTraj I := by
    refine
      { nDeriv := fun j t _ ↦ ?_
        xDeriv := fun j i t _ ↦ ?_
        HDeriv := fun j t _ ↦ ?_
        xsum := fun _ _ _ ↦ regXhalf_sum
        ydef := fun j i _ _ ↦ by
          change (1 / 2 : ℝ) = lawsAlt.fvle i regP0 350 regXhalf
          rw [regAntoine_fvle 0 i (by norm_num)]; norm_num
        edef := fun j _ _ ↦ by
          rw [ColumnTrajectory.xVec_def]; change _ = _ * lawsAlt.fhl 350 regXhalf
          rw [regDippr_fhl]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
          · simp [regAltTraj]
          · simp [regAltTraj]
        holdup := fun j _ _ ↦ by fin_cases j; rfl }
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [show regAltTraj.n 0 = fun s ↦ 10 + (-1 / 2) * s from rfl,
          show totMoleRHS ctrlAlt regAltTraj 0 t = -1 / 2 from by
            rw [totMoleRHS_def, h0, totMoleVal_pot (by decide)]
            norm_num [ctrlAlt, constCtrl_eps, regAltTraj]]
        have hd : HasDerivAt (fun s : ℝ ↦ 10 + (-1 / 2 : ℝ) * s) (-1 / 2) t := by
          convert ((hasDerivAt_id' t).const_mul (-1 / 2 : ℝ)).const_add 10 using 1; ring
        exact hd.hasDerivWithinAt
      · rw [show regAltTraj.n 1 = fun _ ↦ linearHoldup regHoldup 2 (1 / 2) from rfl,
          show totMoleRHS ctrlAlt regAltTraj 1 t = 0 from by
            rw [totMoleRHS_def, h1, totMoleVal_head (by decide)]
            norm_num [ctrlAlt, constCtrl_eps, regAltTraj]]
        exact hasDerivWithinAt_const t I _
    · rw [show compMoleRHS ctrlAlt regAltTraj 0 j i t = 0 from by
        rw [compMoleRHS_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · rw [h0, compNumVal_pot (S := 2) (by decide)]; simp [regAltTraj]
        · rw [h1, compNumVal_head (S := 2) (by decide)]; simp [regAltTraj]]
      exact hasDerivWithinAt_const t I _
    · rw [show enthRHS lawsAlt ctrlAlt regAltTraj j t = 0 from by
        rw [enthRHS_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · rw [h0, enthVal_pot (by decide)]
          change 1 / 2 * lawsAlt.fhl 350 regXhalf - 1 * lawsAlt.fhv 350 regXhalf + regHvap = 0
          rw [regDippr_fhl, reg_fhv _ (by norm_num)]; norm_num [regXhalf]
        · rw [h1, enthVal_head (by decide)]
          change (1 - 1 / 2) * 1 * lawsAlt.fhl 350 regXhalf - 1 * lawsAlt.fhv 350 regXhalf -
            1 / 2 * lawsAlt.fhl 350 regXhalf + 1 * lawsAlt.fhv 350 regXhalf = 0; ring]
      exact hasDerivWithinAt_const t I _
  have hnAlt : ∀ j, ∀ t ∈ I, regAltTraj.n j t ≠ 0 := fun j t ht ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · change 10 + (-1 / 2) * t ≠ 0; nlinarith [ht.1, ht.2]
    · change linearHoldup regHoldup 2 (1 / 2) ≠ 0
      rw [linearHoldup_def, cHoldup_def]; norm_num [regHoldup]
  have hmemAltVle : ∀ j, ∀ t ∈ I,
      (ctrlAlt.P t, regAltTraj.T j t, regAltTraj.xVec j t) ∈ realVleDomain (regAntoine 0) regNrtl
        regAlpha := fun j t _ ↦ by
    change (regP0, (350 : ℝ), regXhalf) ∈ realVleDomain (regAntoine 0) regNrtl regAlpha
    exact mem_realVleDomain_of_mem_stdSimplex _ _ _ (by norm_num [regP0]) (by norm_num)
      (fun _ ↦ by norm_num [regAntoine]) regXhalf_inSimplex
  have hAltSol : SolvesAlternative lawsAlt ctrlAlt regAltTraj I :=
    solvesModBasic_to_solvesAlternative (by decide) (uniqueDiffOn_Ioo 0 1) hc2Alt.toLawsC1On hMod
      hmemAltVle (fun _ _ _ ↦ Set.mem_univ _)
      (fun _ _ ↦ (differentiableAt_const _).differentiableWithinAt)
      (fun _ _ _ ↦ (differentiableAt_const _).differentiableWithinAt)
      (fun _ _ ↦ by norm_num [ctrlAlt, constCtrl_eps]) hnAlt (fun _ _ _ ↦ by norm_num [regAltTraj])
      (fun j t _ ↦ by
        have hx : regAltTraj.xVec j t = regXhalf := rfl
        have hT : regAltTraj.T j t = 350 := rfl
        rw [constCtrl_P, hT, hx, reg_sum_partialTvle_zero]; norm_num)
  have hAltReg : ∀ t ∈ I, IsUnit (coordJacobian
      (altAlgMap lawsAlt (ctrlAlt.eps t) (ctrlAlt.P t) (ctrlAlt.Q t) (ctrlAlt.Tcond t)
        (derivWithin ctrlAlt.P I t) (fun k ↦ regAltTraj.n k t) (diffXHat regAltTraj t))
      (altAlgOfTraj (by decide) regAltTraj t)) :=
    (regularity_of_alternative_system (by decide) (by decide) hc2Alt
      hmemAltVle (fun _ _ _ ↦ Set.mem_univ _)
      (fun _ _ _ ↦ ⟨by norm_num [regAltTraj], fun _ ↦ by norm_num [regAntoine, regAltTraj]⟩)
      (fun _ _ ↦ Set.mem_univ _)
      (fun _ _ _ ↦ Set.mem_univ _)
      (fun j _ _ ↦ by rw [reg_derivHold_eq]; norm_num)
      (fun j t _ ↦ by
        have hx : regAltTraj.xVec j t = regXhalf := rfl
        have hT : regAltTraj.T j t = 350 := rfl
        rw [constCtrl_P, hT, hx, reg_sum_partialTvle_zero]; norm_num)).mpr
      fun t _ ↦ by
        have hxy : ∀ j i, regAltTraj.y j i t - regAltTraj.x j i t = 0 := fun _ _ ↦ sub_self _
        have hT350 : ∀ j, regAltTraj.T j t = 350 := fun _ ↦ rfl
        have hTc350 : ctrlAlt.Tcond t = 350 := rfl
        have hyv : ∀ j, regAltTraj.yVec j t = regXhalf := fun _ ↦ rfl
        have hxv : ∀ j, regAltTraj.xVec j t = regXhalf := fun _ ↦ rfl
        refine ⟨?_, fun j _ ↦ ?_⟩
        · simp_rw [hxy, mul_zero, Finset.sum_const_zero, hT350, hTc350, hxv, hyv]
          rw [regDippr_fhl, reg_fhv _ (by norm_num)]
          norm_num [regXhalf, regHvap, regRgas]
        · simp_rw [hxy, mul_zero, Finset.sum_const_zero, hT350, hxv, hyv]
          rw [regDippr_fhl, reg_fhv _ (by norm_num)]
          norm_num [regXhalf, regHvap, regRgas]
  have hcompRel : ∀ t j (i : Fin 2), compNumVal (ctrlRel.eps t) (fun k ↦ regRelTraj.L k t)
      (fun k ↦ regRelTraj.V k t) (fun k m ↦ regRelTraj.x k m t) (fun k m ↦ regRelTraj.y k m t)
      0 j i = 0 := fun t j i ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [h0, compNumVal_pot (S := 2) (by decide)]; simp [regRelTraj]
    · rw [h1, compNumVal_head (S := 2) (by decide)]; simp [regRelTraj]
  have hRelSol : SolvesRelaxed lawsRel ctrlRel regRelTraj slack I := by
    refine ⟨?_, fun j t _ ↦ by ring⟩
    refine
      { nDeriv := fun j t _ ↦ ?_
        xDeriv := fun j i t _ ↦ ?_
        HDeriv := fun j t _ ↦ ?_
        xsum := fun _ _ _ ↦ regXhalf_sum
        ydef := fun _ _ _ _ ↦ rfl
        edef := fun j t ht ↦ ?_
        holdup := fun j t _ ↦ ?_
        auxZero := fun j t _ ↦ ?_ }
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [show regRelTraj.n 0 =
            fun s ↦ 10 + regRelK / 2 * (1 - Real.exp (-s / regRelK)) from rfl,
          show totMoleRHS ctrlRel regRelTraj 0 t = regRelL0 t from by
            rw [totMoleRHS_def, h0, totMoleVal_pot (by decide)]; simp [regRelTraj]]
        exact (regRel_exp_derivs t).1.hasDerivWithinAt
      · rw [show regRelTraj.n 1 = fun s ↦ regRelK / 2 * Real.exp (-s / regRelK) from rfl,
          show totMoleRHS ctrlRel regRelTraj 1 t = -regRelL0 t from by
            rw [totMoleRHS_def, h1, totMoleVal_head (by decide)]; simp [regRelTraj]]
        exact (regRel_exp_derivs t).2.hasDerivWithinAt
    · rw [show compMoleRHS ctrlRel regRelTraj 0 j ⟨i.val, by omega⟩ t = 0 from by
        rw [compMoleRHS_def, hcompRel, zero_div]]
      exact hasDerivWithinAt_const t I _
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [show regRelTraj.H 0 = fun s ↦ regHvap * s from rfl,
          show enthRHS lawsRel ctrlRel regRelTraj 0 t = regHvap from by
            rw [enthRHS_def, h0, enthVal_pot (by decide)]
            change regRelL0 t * lawsRel.fhl 350 regXhalf - 0 * _ + regHvap = regHvap
            dsimp only [lawsRel]; rw [regDippr_fhl]; ring]
        simpa using ((hasDerivAt_id' t).const_mul regHvap).hasDerivWithinAt
      · rw [show regRelTraj.H 1 = fun _ ↦ 0 from rfl,
          show enthRHS lawsRel ctrlRel regRelTraj 1 t = 0 from by
            rw [enthRHS_def, h1, enthVal_head (by decide)]
            change (1 - 1 / 2) * 0 * lawsRel.fhl 350 _ - 0 * lawsRel.fhv 350 _ -
              regRelL0 t * lawsRel.fhl 350 regXhalf + 0 * lawsRel.fhv (regRelT0 t) _ = 0
            dsimp only [lawsRel]; simp_rw [regDippr_fhl]; norm_num [regXhalf]]
        exact hasDerivWithinAt_const t I _
    · rw [ColumnTrajectory.xVec_def]; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · change regHvap * t = regRelN0 t * lawsRel.fhl (regRelT0 t) regXhalf
        rw [regDippr_fhl]; have hnPos : regRelN0 t ≠ 0 := by linarith [regRelN0_ge ht]
        dsimp only [regRelT0]; field_simp [hnPos]; norm_num [regXhalf]
      · change (0 : ℝ) = regRelN1 t * lawsRel.fhl 350 regXhalf; rw [regDippr_fhl]; simp
    · fin_cases j; change regRelN1 t = linearHoldup regHoldup 2 (regRelL0 t)
      rw [linearHoldup_def]; dsimp only [regRelN1, regRelL0, regRelK]; ring
    · rw [auxVal_def, Fin.sum_univ_two, hcompRel, hcompRel, add_zero, zero_div]
  have hSlackNe : ∀ j, ∀ t ∈ I, slack j t ≠ 0 := fun j t ht ↦ by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · dsimp only [slack]; rw [Fin.sum_univ_two]
      have hT0Pos : 0 < regRelT0 t := by linarith [regRelT0_gt ht]
      change lawsRel.fvle 0 regP0 (regRelT0 t) regXhalf +
        lawsRel.fvle 1 regP0 (regRelT0 t) regXhalf - 1 ≠ 0
      rw [regAntoine_fvle (Real.log 2) 0 hT0Pos.ne', regAntoine_fvle (Real.log 2) 1 hT0Pos.ne']
      have harg : 0 < 10 - 3500 / regRelT0 t := by
        have : 3500 / regRelT0 t < 10 := by rw [div_lt_iff₀ hT0Pos]; linarith [regRelT0_gt ht]
        linarith
      have hexp : 2 < Real.exp (10 - 3500 / regRelT0 t + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log two_pos]; linarith [Real.one_lt_exp_iff.mpr harg]
      linarith
    · dsimp only [slack]; rw [Fin.sum_univ_two]
      change lawsRel.fvle 0 regP0 350 regXhalf + lawsRel.fvle 1 regP0 350 regXhalf - 1 ≠ 0
      rw [regAntoine_fvle (Real.log 2) 0 (by norm_num),
        regAntoine_fvle (Real.log 2) 1 (by norm_num)]
      rw [show (10 : ℝ) - 3500 / 350 + Real.log 2 = Real.log 2 from by ring,
        Real.exp_log two_pos]; norm_num
  have hRelReg : ∀ t ∈ I, IsUnit (coordJacobian
      (relaxAlgMap lawsRel (ctrlRel.eps t) (ctrlRel.P t) (fun k ↦ regRelTraj.n k t)
        (diffXHat regRelTraj t) (fun k ↦ regRelTraj.H k t))
      (relaxAlgOfTraj (by decide) regRelTraj slack t)) :=
    (regularity_of_relaxed_system (by decide) (by decide) hc1Rel hRelSol
      (fun j t ht ↦ by
        rw [constCtrl_P]
        obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact mem_realVleDomain_of_mem_stdSimplex _ _ _ (by norm_num [regP0])
            (by change 0 < regRelT0 t; linarith [regRelT0_gt ht])
            (fun _ ↦ by change 0 + regRelT0 t ≠ 0; linarith [regRelT0_gt ht]) regXhalf_inSimplex
        · exact mem_realVleDomain_of_mem_stdSimplex _ _ _ (by norm_num [regP0])
            (by norm_num [regRelTraj]) (fun _ ↦ by norm_num [regAntoine, regRelTraj])
            regXhalf_inSimplex)
      (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _)
      (fun _ _ ↦ by norm_num [ctrlRel, constCtrl_eps])
      (fun j t ht ↦ by
        obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · change regRelN0 t ≠ 0; linarith [regRelN0_ge ht]
        · change regRelN1 t ≠ 0; dsimp only [regRelN1]; rw [regRelK_eq]; positivity)
      (fun j _ _ ↦ by rw [reg_derivHold_eq]; norm_num)
      (fun j t _ ↦ (partialThl_pos_of_dipprCp_pos _ _ _ _ _ _ _ _ regXhalf_inSimplex
        (by norm_num : (0 : ℝ) < 100) (fun _ ↦ by norm_num [dipprCp_def, regDippr])).ne')).mpr
      hSlackNe
  exact ⟨regAntoine 0, regAntoine (Real.log 2), regNrtl, regAlpha, regDippr, regHoldup, 350,
    regRgas, ctrlAlt, ctrlRel, regAltTraj, regRelTraj, slack, by simp [regNrtl],
    by simp [regNrtl], fun _ ↦ rfl, rfl, hc2Alt, hAltSol, hAltReg, hRelSol, hSlackNe, hRelReg⟩

end ConcreteRegularity

end Papers.arxiv_2506_21483
