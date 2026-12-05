module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.DilatedTrajectories
public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Free-Horizon Pontryagin Maximum Principle for the Time-Dilated Control System

Deduction of the free-horizon Pontryagin Maximum Principle (`pontryagin_maximum_principle_dilated`)
for the time-dilated polynomial control system (`\eqref{3iscdalpha}`, `\eqref{3iscdxi}`) in
Section 9 (`sec:3iscdtimecontrol`) of D Bhanu Prakash and D K K Vamsi, *Dynamics and Control of
Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III Functional Response and
Intra-specific Competition among Predators* (`arXiv:2504.18035v1`), from
`Dynamics.pontryagin_maximum_principle_freeHorizon` via the uniform Lyapunov compact-box
confinement (`dilated_traj_mem_posQuad_and_box`) and a smooth radial cutoff bump.

## Main declarations

- `Papers.arxiv_2504_18035.pontryagin_maximum_principle_dilated`: free-horizon Pontryagin
  Maximum Principle on `posQuad` with compact pseudometrizable control space `U` in the
  Hamiltonian-minimization convention.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 9 (`sec:3iscdtimecontrol`), Subsections 9.1–9.2 (`\eqref{3iscdalpha}`,
  `\eqref{3iscdxi}`): costate differential/integral equations and Pontryagin Hamiltonian
  minimization principle `pontryagin_maximum_principle_dilated`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2504_18035

/-! ### Free-Horizon Pontryagin Maximum Principle on `posQuad` -/

section FreeHorizonDilatedPMP

private noncomputable def dilatedCutoffJMat
    {U : Type*} (γ δ m ε : ℝ) (αFn ξFn : U → ℝ) (p : State2 × U) : Matrix (Fin 2) (Fin 2) ℝ :=
  let q := toState2.symm p.1
  let α := αFn p.2
  let ξ := ξFn p.2
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 + α * ξ - 2 * (1 + α * ξ) / γ * q.1 - 2 * q.1 * q.2 + 3 * q.1 ^ 2 -
        4 / γ * q.1 ^ 3
      else -q.1 ^ 2
    else
      if j = 0 then 2 * q.1 * q.2 * (δ - m - ε * q.2)
      else δ * (q.1 ^ 2 + ξ) - (1 + q.1 ^ 2 + α * ξ) * (m + 2 * ε * q.2)

private lemma continuous_dilatedCutoff_fderiv
    {U : Type*} [TopologicalSpace U]
    (γ δ m ε : ℝ) (αFn ξFn : U → ℝ) (hα_cont : Continuous αFn) (hξ_cont : Continuous ξFn)
    (b : ContDiffBump (0 : State2)) :
    let proj2 : State3 →L[ℝ] State2 :=
      (ContinuousLinearMap.fst ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
    let inc2 : State2 →L[ℝ] State3 :=
      (toState3 : (State2 × ℝ) →L[ℝ] State3).comp (ContinuousLinearMap.inl ℝ State2 ℝ)
    Continuous fun p : State3 × U ↦
      let x₂ := proj2 p.1
      let Dg : State2 →L[ℝ] State2 :=
        (toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
          ((ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (x₂, p.2))).comp
            (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)))
      inc2.comp (((b x₂ • Dg) + (fderiv ℝ b x₂).smulRight
        (toState2 (dilatedField γ δ m ε (αFn p.2) (ξFn p.2) (toState2.symm x₂)))).comp proj2) := by
  dsimp only
  let proj2 : State3 →L[ℝ] State2 :=
    (ContinuousLinearMap.fst ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
  have hproj : Continuous fun p : State3 × U ↦ proj2 p.1 := proj2.continuous.comp continuous_fst
  have hb_cont : Continuous fun p : State3 × U ↦ b (proj2 p.1) :=
    (b.contDiff (n := (0 : ℕ∞))).continuous.comp hproj
  have hfb_cont : Continuous fun p : State3 × U ↦ fderiv ℝ b (proj2 p.1) :=
    ((b.contDiff (n := (1 : ℕ∞))).continuous_fderiv (by simp)).comp hproj
  have hx : Continuous fun p : State3 × U ↦ (toState2.symm (proj2 p.1)).1 :=
    continuous_fst.comp (toState2.symm.continuous.comp hproj)
  have hy : Continuous fun p : State3 × U ↦ (toState2.symm (proj2 p.1)).2 :=
    continuous_snd.comp (toState2.symm.continuous.comp hproj)
  have hα : Continuous fun p : State3 × U ↦ αFn p.2 := hα_cont.comp continuous_snd
  have hξ : Continuous fun p : State3 × U ↦ ξFn p.2 := hξ_cont.comp continuous_snd
  have hg_p : Continuous fun p : State3 × U ↦
      toState2 (dilatedField γ δ m ε (αFn p.2) (ξFn p.2) (toState2.symm (proj2 p.1))) := by
    have h1 : Continuous fun p : State3 × U ↦
        dilatedFst γ (αFn p.2) (ξFn p.2) (toState2.symm (proj2 p.1)).1
          (toState2.symm (proj2 p.1)).2 := by
      simp only [dilatedFst_def]; fun_prop
    have h2 : Continuous fun p : State3 × U ↦
        dilatedSnd δ m ε (αFn p.2) (ξFn p.2) (toState2.symm (proj2 p.1)).1
          (toState2.symm (proj2 p.1)).2 := by
      simp only [dilatedSnd_def]; fun_prop
    exact toState2.continuous.comp (h1.prodMk h2)
  have hJ_cont : Continuous fun p : State3 × U ↦
      ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2)) := by
    have h00 : Continuous fun p : State3 × U ↦
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 0 0 := by
      dsimp only [dilatedCutoffJMat]; simp only [Matrix.of_apply, ↓reduceIte]; fun_prop
    have h01 : Continuous fun p : State3 × U ↦
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 0 1 := by
      dsimp only [dilatedCutoffJMat]
      simp only [Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
      fun_prop
    have h10 : Continuous fun p : State3 × U ↦
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 1 0 := by
      dsimp only [dilatedCutoffJMat]
      simp only [Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
      fun_prop
    have h11 : Continuous fun p : State3 × U ↦
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 1 1 := by
      dsimp only [dilatedCutoffJMat]
      simp only [Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
      fun_prop
    have hP0 : Continuous (fun p : State3 × U ↦
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (h00.smul continuous_const).add (h01.smul continuous_const)
    have hP1 : Continuous (fun p : State3 × U ↦
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (h10.smul continuous_const).add (h11.smul continuous_const)
    have heq : (fun p : State3 × U ↦
        ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2))) =
        fun p ↦
          (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
            (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 0 0 •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
              dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 0 1 •
              ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (ContinuousLinearMap.inr ℝ ℝ ℝ).comp
            (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 1 0 •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
              dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2) 1 1 •
              ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      funext p; ext <;> simp [ODE.prodMatrixCLM_apply]
    rw [heq]
    exact (continuous_const.clm_comp hP0).add (continuous_const.clm_comp hP1)
  have hDg_cont : Continuous fun p : State3 × U ↦
      (toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
        ((ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2))).comp
          (toState2.symm : State2 →L[ℝ] (ℝ × ℝ))) :=
    continuous_const.clm_comp (hJ_cont.clm_comp continuous_const)
  have hsm_cont : Continuous fun p : State3 × U ↦
      (fderiv ℝ b (proj2 p.1)).smulRight
        (toState2 (dilatedField γ δ m ε (αFn p.2) (ξFn p.2) (toState2.symm (proj2 p.1)))) :=
    (ContinuousLinearMap.continuous₂ (ContinuousLinearMap.smulRightL ℝ State2 State2)).comp
      (hfb_cont.prodMk hg_p)
  have hsum_cont : Continuous fun p : State3 × U ↦
      b (proj2 p.1) •
        ((toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
          ((ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 p.1, p.2))).comp
            (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)))) +
        (fderiv ℝ b (proj2 p.1)).smulRight
          (toState2 (dilatedField γ δ m ε (αFn p.2) (ξFn p.2) (toState2.symm (proj2 p.1)))) :=
    (hb_cont.smul hDg_cont).add hsm_cont
  exact continuous_const.clm_comp (hsum_cont.clm_comp continuous_const)

private noncomputable def dilatedCutoffField {U : Type*} (γ δ m ε : ℝ) (αFn ξFn : U → ℝ)
    (b : ContDiffBump (0 : State2)) (p : State3 × U) : State3 :=
  toState3 (b (toState3.symm p.1).1 •
    toState2 (dilatedField γ δ m ε (αFn p.2) (ξFn p.2)
      (toState2.symm (toState3.symm p.1).1)), 1)

private lemma fderiv_dilatedCutoff_of_mem_ball
    {U : Type*} (γ δ m ε : ℝ) (αFn ξFn : U → ℝ) (b : ContDiffBump (0 : State2))
    {X : State3} (hX : ‖(toState3.symm X).1‖ < b.rIn) (u : U) :
    fderiv ℝ (fun Y : State3 ↦ dilatedCutoffField γ δ m ε αFn ξFn b (Y, u)) X =
      ((toState3 : (State2 × ℝ) →L[ℝ] State3).comp (ContinuousLinearMap.inl ℝ State2 ℝ)).comp
        (((toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
          ((ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn ((toState3.symm X).1, u))).comp
            (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)))).comp
          ((ContinuousLinearMap.fst ℝ State2 ℝ).comp
            (toState3.symm : State3 →L[ℝ] (State2 × ℝ)))) := by
  let proj2 : State3 →L[ℝ] State2 :=
    (ContinuousLinearMap.fst ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
  have hev_b : b =ᶠ[𝓝 (proj2 X)] 1 :=
    b.eventuallyEq_one_of_mem_ball (by rwa [Metric.mem_ball, dist_zero_right])
  have hev : (fun Y : State3 ↦ dilatedCutoffField γ δ m ε αFn ξFn b (Y, u)) =ᶠ[𝓝 X]
      fun Y : State3 ↦
        toState3 (toState2 (dilatedField γ δ m ε (αFn u) (ξFn u)
          (toState2.symm (proj2 Y))), 1) := by
    filter_upwards [proj2.continuous.continuousAt.preimage_mem_nhds hev_b] with Y hY
    change toState3 (b (proj2 Y) •
      toState2 (dilatedField γ δ m ε (αFn u) (ξFn u) (toState2.symm (proj2 Y))), 1) = _
    rw [hY, Pi.one_apply, one_smul]
  rw [hev.fderiv_eq]
  have h1 : HasFDerivAt
      (fun Y : State3 ↦ dilatedField γ δ m ε (αFn u) (ξFn u) (toState2.symm (proj2 Y)))
      ((ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 X, u))).comp
        ((toState2.symm : State2 →L[ℝ] (ℝ × ℝ)).comp proj2)) X := by
    have hcomp :=
      (dilatedField_jacobian_fderiv γ δ m ε (αFn u) (ξFn u) (toState2.symm (proj2 X))).comp X
        (toState2.symm.hasFDerivAt.comp X proj2.hasFDerivAt)
    exact hcomp
  have h2 := (toState2.hasFDerivAt.comp X h1).prodMk (hasFDerivAt_const (1 : ℝ) X)
  refine (toState3.hasFDerivAt.comp X h2).fderiv.trans (ContinuousLinearMap.ext fun V ↦ ?_)
  rfl

private noncomputable def dilatedCutoffDeriv {U : Type*} (γ δ m ε : ℝ) (αFn ξFn : U → ℝ)
    (b : ContDiffBump (0 : State2)) (p : State3 × U) : State3 →L[ℝ] State3 :=
  let proj2 : State3 →L[ℝ] State2 :=
    (ContinuousLinearMap.fst ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
  let inc2 : State2 →L[ℝ] State3 :=
    (toState3 : (State2 × ℝ) →L[ℝ] State3).comp (ContinuousLinearMap.inl ℝ State2 ℝ)
  let x₂ := proj2 p.1
  let Dg : State2 →L[ℝ] State2 :=
    (toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
      ((ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (x₂, p.2))).comp
        (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)))
  let g₂ : State2 := toState2 (dilatedField γ δ m ε (αFn p.2) (ξFn p.2) (toState2.symm x₂))
  inc2.comp (((b x₂ • Dg) + (fderiv ℝ b x₂).smulRight g₂).comp proj2)

private lemma dilatedCutoffField_smooth_and_fderiv
    {U : Type*} [TopologicalSpace U]
    (γ δ m ε : ℝ) (αFn ξFn : U → ℝ) (hα_cont : Continuous αFn) (hξ_cont : Continuous ξFn)
    (b : ContDiffBump (0 : State2)) :
    Continuous (dilatedCutoffField γ δ m ε αFn ξFn b) ∧
    (∀ u : U, ContDiff ℝ 1 (fun Y ↦ dilatedCutoffField γ δ m ε αFn ξFn b (Y, u))) ∧
    (∀ X u, fderiv ℝ (fun Y ↦ dilatedCutoffField γ δ m ε αFn ξFn b (Y, u)) X =
      dilatedCutoffDeriv γ δ m ε αFn ξFn b (X, u)) := by
  let proj2 : State3 →L[ℝ] State2 :=
    (ContinuousLinearMap.fst ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
  have hg_cont : Continuous fun q : State2 × U ↦
      toState2 (dilatedField γ δ m ε (αFn q.2) (ξFn q.2) (toState2.symm q.1)) := by
    have hx : Continuous fun q : State2 × U ↦ (toState2.symm q.1).1 :=
      continuous_fst.comp (toState2.symm.continuous.comp continuous_fst)
    have hy : Continuous fun q : State2 × U ↦ (toState2.symm q.1).2 :=
      continuous_snd.comp (toState2.symm.continuous.comp continuous_fst)
    have hα : Continuous fun q : State2 × U ↦ αFn q.2 := hα_cont.comp continuous_snd
    have hξ : Continuous fun q : State2 × U ↦ ξFn q.2 := hξ_cont.comp continuous_snd
    have hquad : Continuous fun q : State2 × U ↦
        1 + (toState2.symm q.1).1 ^ 2 + αFn q.2 * ξFn q.2 :=
      (continuous_const.add (hx.pow 2)).add (hα.mul hξ)
    have h1 : Continuous fun q : State2 × U ↦
        dilatedFst γ (αFn q.2) (ξFn q.2) (toState2.symm q.1).1 (toState2.symm q.1).2 := by
      simp only [dilatedFst_def]
      exact ((hx.mul (continuous_const.sub (hx.div_const γ))).mul hquad).sub ((hx.pow 2).mul hy)
    have h2 : Continuous fun q : State2 × U ↦
        dilatedSnd δ m ε (αFn q.2) (ξFn q.2) (toState2.symm q.1).1 (toState2.symm q.1).2 := by
      simp only [dilatedSnd_def]
      exact ((continuous_const.mul ((hx.pow 2).add hξ)).mul hy).sub
        (hquad.mul ((continuous_const.mul hy).add (continuous_const.mul (hy.pow 2))))
    exact toState2.continuous.comp (h1.prodMk h2)
  have hF_cont : Continuous (dilatedCutoffField γ δ m ε αFn ξFn b) := by
    have hproj : Continuous fun p : State3 × U ↦ proj2 p.1 := proj2.continuous.comp continuous_fst
    have hb_cont : Continuous fun p : State3 × U ↦ b (proj2 p.1) :=
      (b.contDiff (n := (0 : ℕ∞))).continuous.comp hproj
    have hg_p := hg_cont.comp (hproj.prodMk continuous_snd)
    exact toState3.continuous.comp ((hb_cont.smul hg_p).prodMk continuous_const)
  have hF_cd : ∀ u : U, ContDiff ℝ 1 (fun Y ↦ dilatedCutoffField γ δ m ε αFn ξFn b (Y, u)) := by
    intro u
    have h1 : ContDiff ℝ 1 (fun Y : State3 ↦ b (proj2 Y)) :=
      (b.contDiff (n := (1 : ℕ∞))).comp proj2.contDiff
    have hx : ContDiff ℝ 1 (fun Y : State3 ↦ (toState2.symm (proj2 Y)).1) :=
      contDiff_fst.comp (toState2.symm.contDiff.comp proj2.contDiff)
    have hy : ContDiff ℝ 1 (fun Y : State3 ↦ (toState2.symm (proj2 Y)).2) :=
      contDiff_snd.comp (toState2.symm.contDiff.comp proj2.contDiff)
    have hquad : ContDiff ℝ 1 (fun Y : State3 ↦
        1 + (toState2.symm (proj2 Y)).1 ^ 2 + αFn u * ξFn u) :=
      (contDiff_const.add (hx.pow 2)).add contDiff_const
    have hf : ContDiff ℝ 1 (fun Y : State3 ↦
        dilatedFst γ (αFn u) (ξFn u) (toState2.symm (proj2 Y)).1
          (toState2.symm (proj2 Y)).2) := by
      simp only [dilatedFst_def]
      exact ((hx.mul (contDiff_const.sub (hx.div_const γ))).mul hquad).sub ((hx.pow 2).mul hy)
    have hs : ContDiff ℝ 1 (fun Y : State3 ↦
        dilatedSnd δ m ε (αFn u) (ξFn u) (toState2.symm (proj2 Y)).1
          (toState2.symm (proj2 Y)).2) := by
      simp only [dilatedSnd_def]
      exact ((contDiff_const.mul ((hx.pow 2).add contDiff_const)).mul hy).sub
        (hquad.mul ((contDiff_const.mul hy).add (contDiff_const.mul (hy.pow 2))))
    have h2 : ContDiff ℝ 1 (fun Y : State3 ↦
        toState2 (dilatedField γ δ m ε (αFn u) (ξFn u) (toState2.symm (proj2 Y)))) :=
      toState2.contDiff.comp (hf.prodMk hs)
    exact toState3.contDiff.comp ((h1.smul h2).prodMk contDiff_const)
  refine ⟨hF_cont, hF_cd, fun X u ↦ ?_⟩
  have hb_fd : HasFDerivAt (b : State2 → ℝ) (fderiv ℝ b (proj2 X)) (proj2 X) :=
    ((b.contDiff (n := (⊤ : ℕ∞))).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hg_fd : HasFDerivAt
      (fun y₂ : State2 ↦ toState2 (dilatedField γ δ m ε (αFn u) (ξFn u) (toState2.symm y₂)))
      ((toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
        ((ODE.prodMatrixCLM (dilatedCutoffJMat γ δ m ε αFn ξFn (proj2 X, u))).comp
          (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)))) (proj2 X) :=
    (toState2.hasFDerivAt.comp (toState2.symm (proj2 X))
      (dilatedField_jacobian_fderiv γ δ m ε (αFn u) (ξFn u) (toState2.symm (proj2 X)))).comp
      (proj2 X) toState2.symm.hasFDerivAt
  have hsm := (hb_fd.smul hg_fd).comp X proj2.hasFDerivAt
  have hprod := hsm.prodMk (hasFDerivAt_const (1 : ℝ) X)
  refine (toState3.hasFDerivAt.comp X hprod).fderiv.trans (ContinuousLinearMap.ext fun V ↦ ?_)
  rfl

private lemma dilatedField_cutoff_regularity
    {U : Type*} [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    (γ δ m ε : ℝ) (αFn ξFn : U → ℝ) (hα_cont : Continuous αFn) (hξ_cont : Continuous ξFn)
    (b : ContDiffBump (0 : State2)) :
    ∃ M_cut L_cut : ℝ, Dynamics.IsRegularControlField
      (dilatedCutoffField γ δ m ε αFn ξFn b) M_cut L_cut := by
  obtain ⟨hF_cont, hF_cd, hF_fd⟩ :=
    dilatedCutoffField_smooth_and_fderiv γ δ m ε αFn ξFn hα_cont hξ_cont b
  have hD_cont : Continuous (dilatedCutoffDeriv γ δ m ε αFn ξFn b) :=
    continuous_dilatedCutoff_fderiv γ δ m ε αFn ξFn hα_cont hξ_cont b
  let K_ball : Set (State2 × U) := Metric.closedBall (0 : State2) b.rOut ×ˢ univ
  have hK_cp : IsCompact K_ball :=
    (isCompact_closedBall (0 : State2) b.rOut).prod isCompact_univ
  let F₂ : State2 × U → State3 :=
    fun (x₂, u) ↦ dilatedCutoffField γ δ m ε αFn ξFn b (toState3 (x₂, 0), u)
  have hF₂_cont : Continuous F₂ :=
    hF_cont.comp ((toState3.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
      continuous_snd)
  obtain ⟨M₀, hM₀⟩ := hK_cp.exists_bound_of_continuousOn hF₂_cont.continuousOn
  let M_cut : ℝ := max M₀ ‖toState3 (0, 1)‖
  have hM_cut : ∀ X u, ‖dilatedCutoffField γ δ m ε αFn ξFn b (X, u)‖ ≤ M_cut := fun X u ↦ by
    by_cases hx : (toState3.symm X).1 ∈ Metric.closedBall (0 : State2) b.rOut
    · have hX0 : dilatedCutoffField γ δ m ε αFn ξFn b (X, u) =
          F₂ ((toState3.symm X).1, u) := by
        simp [F₂, dilatedCutoffField]
      rw [hX0]; exact (hM₀ ((toState3.symm X).1, u) ⟨hx, mem_univ u⟩).trans (le_max_left _ _)
    · have hb0 : b (toState3.symm X).1 = 0 := by
        rw [← b.tsupport_eq] at hx
        exact image_eq_zero_of_notMem_tsupport hx
      have h0 : dilatedCutoffField γ δ m ε αFn ξFn b (X, u) = toState3 (0, 1) := by
        simp [dilatedCutoffField, hb0]
      rw [h0]; exact le_max_right _ _
  let D₂ : State2 × U → State3 →L[ℝ] State3 :=
    fun p ↦ dilatedCutoffDeriv γ δ m ε αFn ξFn b (toState3 (p.1, 0), p.2)
  have hD₂_cont : Continuous D₂ :=
    hD_cont.comp ((toState3.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
      continuous_snd)
  obtain ⟨L_cut, hL₀⟩ := hK_cp.exists_bound_of_continuousOn hD₂_cont.continuousOn
  have hL_cut_nn : 0 ≤ L_cut :=
    (norm_nonneg _).trans
      (hL₀ (0, Classical.arbitrary U) ⟨Metric.mem_closedBall_self b.rOut_pos.le, mem_univ _⟩)
  have hL_cut : ∀ X u,
      ‖fderiv ℝ (fun Y ↦ dilatedCutoffField γ δ m ε αFn ξFn b (Y, u)) X‖ ≤ L_cut := fun X u ↦ by
    rw [hF_fd X u]
    by_cases hx : (toState3.symm X).1 ∈ Metric.closedBall (0 : State2) b.rOut
    · have hX0 : dilatedCutoffDeriv γ δ m ε αFn ξFn b (X, u) = D₂ ((toState3.symm X).1, u) := by
        simp [D₂, dilatedCutoffDeriv]
      rw [hX0]; exact hL₀ ((toState3.symm X).1, u) ⟨hx, mem_univ u⟩
    · have hb0 : b (toState3.symm X).1 = 0 := by
        rw [← b.tsupport_eq] at hx; exact image_eq_zero_of_notMem_tsupport hx
      have hfb0 : fderiv ℝ b (toState3.symm X).1 = 0 := by
        have hev : b =ᶠ[𝓝 (toState3.symm X).1] 0 := by
          rw [← b.tsupport_eq] at hx
          filter_upwards [(isClosed_tsupport (f := (b : State2 → ℝ))).isOpen_compl.mem_nhds hx]
            with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        simp [hev.fderiv_eq]
      have hD0 : dilatedCutoffDeriv γ δ m ε αFn ξFn b (X, u) = 0 := by
        ext V; simp [dilatedCutoffDeriv, hb0, hfb0]
      rw [hD0, norm_zero]; exact hL_cut_nn
  refine ⟨M_cut, L_cut, (norm_nonneg _).trans (hM_cut 0 (Classical.arbitrary U)), hL_cut_nn,
    hF_cont, hF_cd, ?_, hM_cut, hL_cut⟩
  have heq : (fun p : State3 × U ↦
      fderiv ℝ (fun Y ↦ dilatedCutoffField γ δ m ε αFn ξFn b (Y, p.2)) p.1) =
      dilatedCutoffDeriv γ δ m ε αFn ξFn b := by
    funext p; exact hF_fd p.1 p.2
  rw [heq]; exact hD_cont

/-- **Free-Horizon Pontryagin Maximum Principle for the Time-Dilated System**:
for any compact pseudometrizable control space `U`, continuous nonnegative control maps
`αFn, ξFn : U → ℝ` with `ξFn ≤ ξ_max`, initial state `z₀ ∈ posQuad`, target `z_target : ℝ × ℝ`,
and free-horizon time-optimal pair `(S_bar, u_bar)` (`0 < S_bar`) minimizing horizon `S` among
Carathéodory trajectories of `dilatedField` joining `z₀` to `z_target`, there exist a cost
multiplier `lam ≥ 0` and absolutely continuous costate functions `p, q : ℝ → ℝ` on `[0, S_bar]`
satisfying nontriviality `lam + |p S_bar| + |q S_bar| ≠ 0`, the backward adjoint equations
`\dot{p} = costateRhsFst` and `\dot{q} = costateRhsSnd`, and Hamiltonian minimization
`dilatedHamiltonian = -lam` a.e. and `-lam ≤ dilatedHamiltonian` everywhere on `[0, S_bar] × U`. -/
theorem pontryagin_maximum_principle_dilated
    {U : Type*} [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U] [CompactSpace U]
    {γ δ m ε ξ_max S_bar : ℝ} {z₀ z_target : ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hS_bar : 0 < S_bar)
    (hz₀ : z₀ ∈ posQuad)
    (αFn ξFn : U → ℝ) (hα_cont : Continuous αFn) (hξ_cont : Continuous ξFn)
    (hα_nn : ∀ u : U, 0 ≤ αFn u) (hξ_nn : ∀ u : U, 0 ≤ ξFn u)
    (hξ_le : ∀ u : U, ξFn u ≤ ξ_max)
    (u_bar : Dynamics.EkelandControl 0 S_bar U)
    (z_bar : ℝ → ℝ × ℝ)
    (hz_bar_cont : ContinuousOn z_bar (Icc 0 S_bar))
    (hz_bar_0 : z_bar 0 = z₀) (hz_bar_S : z_bar S_bar = z_target)
    (hz_bar_sol : ∀ s ∈ Icc 0 S_bar,
      z_bar s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r))
    (h_opt : ∀ (S : ℝ), 0 < S → ∀ (u : Dynamics.EkelandControl 0 S U) (z : ℝ → ℝ × ℝ),
      ContinuousOn z (Icc 0 S) → z 0 = z₀ → z S = z_target →
      (∀ s ∈ Icc 0 S, z s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε (αFn (u.rep r)) (ξFn (u.rep r)) (z r)) →
      S_bar ≤ S) :
    ∃ (lam : ℝ) (p q : ℝ → ℝ),
      0 ≤ lam ∧ lam + |p S_bar| + |q S_bar| ≠ 0 ∧
      AbsolutelyContinuousOnInterval p 0 S_bar ∧
      AbsolutelyContinuousOnInterval q 0 S_bar ∧
      (∀ s ∈ Icc 0 S_bar,
        p s = p S_bar - ∫ r in s..S_bar,
          costateRhsFst γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
            (z_bar r).1 (z_bar r).2 (p r) (q r)) ∧
      (∀ s ∈ Icc 0 S_bar,
        q s = q S_bar - ∫ r in s..S_bar,
          costateRhsSnd δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
            (z_bar r).1 (z_bar r).2 (p r) (q r)) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 S_bar),
        HasDerivAt p (costateRhsFst γ δ m ε (αFn (u_bar.rep s)) (ξFn (u_bar.rep s))
          (z_bar s).1 (z_bar s).2 (p s) (q s)) s ∧
        HasDerivAt q (costateRhsSnd δ m ε (αFn (u_bar.rep s)) (ξFn (u_bar.rep s))
          (z_bar s).1 (z_bar s).2 (p s) (q s)) s) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 S_bar),
        dilatedHamiltonian γ δ m ε (αFn (u_bar.rep s)) (ξFn (u_bar.rep s))
          (z_bar s).1 (z_bar s).2 (p s) (q s) = -lam) ∧
      (∀ s ∈ Icc 0 S_bar, ∀ v : U,
        -lam ≤ dilatedHamiltonian γ δ m ε (αFn v) (ξFn v)
          (z_bar s).1 (z_bar s).2 (p s) (q s)) ∧
      (∀ s ∈ Icc 0 S_bar, ∃ v : U,
        dilatedHamiltonian γ δ m ε (αFn v) (ξFn v)
          (z_bar s).1 (z_bar s).2 (p s) (q s) = -lam) := by
  have hU_ne : Nonempty U := ⟨u_bar.rep 0⟩
  have hξ_max_nn : 0 ≤ ξ_max := (hξ_nn hU_ne.some).trans (hξ_le hU_ne.some)
  let M_lyap : ℝ := max (lyapunovBound γ δ m ε 0 1) (lyapunovBound γ δ m ε ξ_max 1)
  let B : ℝ := max M_lyap (lyapunovSum δ z₀)
  have hM_lyap_bd : ∀ u : U, lyapunovBound γ δ m ε (ξFn u) 1 ≤ M_lyap := fun u ↦ by
    let c₀ : ℝ := 0 * δ + 1 - m
    let c₁ : ℝ := ξ_max * δ + 1 - m
    let cx : ℝ := ξFn u * δ + 1 - m
    have ht : cx ∈ Icc c₀ c₁ := ⟨by dsimp [cx, c₀]; nlinarith [hξ_nn u, hδ.le],
      by dsimp [cx, c₁]; nlinarith [hξ_le u, hδ.le]⟩
    have hconv : cx ^ 2 ≤ max (c₀ ^ 2) (c₁ ^ 2) := by
      rcases le_total cx 0 with hle0 | hge0
      · exact (show cx ^ 2 ≤ c₀ ^ 2 by nlinarith [ht.1]).trans (le_max_left _ _)
      · exact (show cx ^ 2 ≤ c₁ ^ 2 by nlinarith [ht.2]).trans (le_max_right _ _)
    have hden : 0 < 4 * δ * ε := by positivity
    rcases le_max_iff.mp hconv with h0 | hξ
    · refine le_max_of_le_left ?_
      rw [lyapunovBound_def, lyapunovBound_def]
      linarith [div_le_div_of_nonneg_right h0 hden.le]
    · refine le_max_of_le_right ?_
      rw [lyapunovBound_def, lyapunovBound_def]
      linarith [div_le_div_of_nonneg_right hξ hden.le]
  have hB_pos : 0 < B := by
    have h0 : 0 < lyapunovSum δ z₀ := by
      rw [lyapunovSum_apply]; exact add_pos hz₀.1 (div_pos hz₀.2 hδ)
    exact h0.trans_le (le_max_right _ _)
  let R : ℝ := Real.sqrt (B ^ 2 + (δ * B) ^ 2) + 1
  have hR_pos : 0 < R := by positivity
  let b : ContDiffBump (0 : State2) := ⟨R, R + 1, hR_pos, by linarith⟩
  let g : State2 × U → State2 :=
    fun (x₂, u) ↦ toState2 (dilatedField γ δ m ε (αFn u) (ξFn u) (toState2.symm x₂))
  let F_cut : State3 × U → State3 :=
    fun (X, u) ↦ toState3 (b (toState3.symm X).1 • g ((toState3.symm X).1, u), 1)
  obtain ⟨M_cut, L_cut, hf_cut⟩ :=
    dilatedField_cutoff_regularity γ δ m ε αFn ξFn hα_cont hξ_cont b
  let X₀ : State3 := toState3 (toState2 z₀, 0)
  obtain ⟨Mα_u, hMα_u⟩ := isCompact_univ.exists_bound_of_continuousOn hα_cont.continuousOn
  have hcut_traj : ∀ {S : ℝ} (hS : 0 ≤ S) (u : Dynamics.EkelandControl 0 S U),
      let X := Dynamics.controlTraj hf_cut hS X₀ u
      let z : ℝ → ℝ × ℝ := fun s ↦ toState2.symm (toState3.symm (X s)).1
      (∀ s ∈ Icc 0 S, (toState3.symm (X s)).2 = s) ∧
      (∀ s ∈ Icc 0 S, z s ∈ Icc 0 B ×ˢ Icc 0 (δ * B)) ∧
      (∀ s ∈ Icc 0 S, b (toState2 (z s)) = 1) ∧
      (∀ s ∈ Icc 0 S, z s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε (αFn (u.rep r)) (ξFn (u.rep r)) (z r)) := by
    intro S hS u X z
    have hX_ac := Dynamics.absolutelyContinuousOnInterval_controlTraj hf_cut hS X₀ u
    have hX_sol := Dynamics.controlTraj_eq_add_intervalIntegral hf_cut hS X₀ u
    have hX_deriv := Dynamics.ae_hasDerivAt_controlTraj hf_cut hS X₀ u
    have ht_eq : ∀ s ∈ Icc 0 S, (toState3.symm (X s)).2 = s := fun s hs ↦ by
      let L_t : State3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
      have hsub : L_t (X s) = L_t X₀ + ∫ r in (0 : ℝ)..s, L_t (F_cut (X r, u.rep r)) := by
        have hX_s : X s = X₀ + ∫ r in (0 : ℝ)..s, F_cut (X r, u.rep r) := hX_sol s hs
        rw [hX_s, map_add, ContinuousLinearMap.intervalIntegral_comp_comm]
        have hint0S : IntegrableOn (fun r ↦ F_cut (X r, u.rep r)) (Icc 0 S) :=
          (hf_cut.isCaratheodoryLipschitzOn_control hS u.aestronglyMeasurable_rep).integrableOn_comp
            (Dynamics.continuousOn_controlTraj hf_cut hS X₀ u)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (hint0S.mono_set (Icc_subset_Icc_right hs.2))
      have h0 : L_t X₀ = 0 := by simp [L_t, X₀]
      have h1 : ∀ r, L_t (F_cut (X r, u.rep r)) = 1 := fun r ↦ by simp [L_t, F_cut]
      simp_rw [h0, h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, zero_add]
        at hsub
      exact hsub
    let proj2' : State3 →L[ℝ] State2 :=
      (ContinuousLinearMap.fst ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
    let L_x : State3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((toState2.symm : State2 →L[ℝ] (ℝ × ℝ)).comp proj2')
    let L_y : State3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((toState2.symm : State2 →L[ℝ] (ℝ × ℝ)).comp proj2')
    let x : ℝ → ℝ := fun s ↦ (z s).1
    let y : ℝ → ℝ := fun s ↦ (z s).2
    have hx_ac : AbsolutelyContinuousOnInterval x 0 S :=
      (L_x.lipschitzWith.lipschitzOnWith (s := univ)).comp_absolutelyContinuousOnInterval
        (mapsTo_univ _ _) hX_ac
    have hy_ac : AbsolutelyContinuousOnInterval y 0 S :=
      (L_y.lipschitzWith.lipschitzOnWith (s := univ)).comp_absolutelyContinuousOnInterval
        (mapsTo_univ _ _) hX_ac
    have hz_cont : ContinuousOn z (Icc 0 S) :=
      toState2.symm.continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn
          (toState3.symm.continuous.comp_continuousOn
            (Dynamics.continuousOn_controlTraj hf_cut hS X₀ u)))
    have hx_cont : ContinuousOn x (Icc 0 S) := continuous_fst.comp_continuousOn hz_cont
    have hy_cont : ContinuousOn y (Icc 0 S) := continuous_snd.comp_continuousOn hz_cont
    let lam_cut : ℝ → ℝ := fun s ↦ b (toState2 (z s))
    have hlam_cont : ContinuousOn lam_cut (Icc 0 S) :=
      (b.contDiff (n := (0 : ℕ∞))).continuous.comp_continuousOn
        (toState2.continuous.comp_continuousOn hz_cont)
    let rx : ℝ → ℝ := fun s ↦
      lam_cut s * ((1 - x s / γ) * (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) - x s * y s)
    let ry : ℝ → ℝ := fun s ↦
      lam_cut s * (δ * (x s ^ 2 + ξFn (u.rep s)) -
        (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) * (m + ε * y s))
    have hα_meas := hα_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep
    have hξ_meas := hξ_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep
    have hxm_all : AEStronglyMeasurable x (volume.restrict (Icc 0 S)) :=
      hx_cont.aestronglyMeasurable measurableSet_Icc
    have hym_all : AEStronglyMeasurable y (volume.restrict (Icc 0 S)) :=
      hy_cont.aestronglyMeasurable measurableSet_Icc
    have hlm_all : AEStronglyMeasurable lam_cut (volume.restrict (Icc 0 S)) :=
      hlam_cont.aestronglyMeasurable measurableSet_Icc
    have hrx_int : IntegrableOn rx (Icc 0 S) := by
      have hmeas : AEStronglyMeasurable rx (volume.restrict (Icc 0 S)) := by
        have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
          aestronglyMeasurable_const
        have hx_div : AEStronglyMeasurable (fun s ↦ x s / γ) (volume.restrict (Icc 0 S)) :=
          (hxm_all.mul_const γ⁻¹).congr
            (Eventually.of_forall fun s ↦ (div_eq_mul_inv (x s) γ).symm)
        exact hlm_all.mul
          (((hc1.sub hx_div).mul ((hc1.add (hxm_all.pow 2)).add (hα_meas.mul hξ_meas))).sub
            (hxm_all.mul hym_all))
      obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
      obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
      let Crx : ℝ := (1 + max Mx 0 / γ) * (1 + (max Mx 0) ^ 2 + max Mα_u 0 * ξ_max) +
        max Mx 0 * max My 0
      refine (integrableOn_const (C := Crx) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hlam1 : |lam_cut s| ≤ 1 := by rw [abs_of_nonneg b.nonneg]; exact b.le_one
      have hx1 : |x s| ≤ max Mx 0 := (hMx s hs).trans (le_max_left _ _)
      have hy1 : |y s| ≤ max My 0 := (hMy s hs).trans (le_max_left _ _)
      have hα1 : |αFn (u.rep s)| ≤ max Mα_u 0 :=
        (hMα_u (u.rep s) (mem_univ _)).trans (le_max_left _ _)
      have hξ1 : |ξFn (u.rep s)| ≤ ξ_max := by
        rw [abs_of_nonneg (hξ_nn (u.rep s))]; exact hξ_le (u.rep s)
      have h1 : |1 - x s / γ| ≤ 1 + max Mx 0 / γ := by
        calc |1 - x s / γ| ≤ |1| + |x s / γ| := abs_sub _ _
          _ = 1 + |x s| / γ := by rw [abs_one, abs_div, abs_of_pos hγ]
          _ ≤ 1 + max Mx 0 / γ := by gcongr
      have h2 : |1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)| ≤
          1 + (max Mx 0) ^ 2 + max Mα_u 0 * ξ_max := by
        calc |1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)|
            ≤ |1 + x s ^ 2| + |αFn (u.rep s) * ξFn (u.rep s)| := abs_add_le _ _
          _ ≤ (|1| + |x s ^ 2|) + |αFn (u.rep s)| * |ξFn (u.rep s)| := by
              rw [abs_mul]; gcongr; exact abs_add_le _ _
          _ ≤ 1 + (max Mx 0) ^ 2 + max Mα_u 0 * ξ_max := by rw [abs_one, abs_pow]; gcongr
      have hxy1 : |x s * y s| ≤ max Mx 0 * max My 0 := by
        rw [abs_mul]; exact mul_le_mul hx1 hy1 (abs_nonneg _) (le_trans (abs_nonneg _) hx1)
      have hterm : |(1 - x s / γ) * (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) - x s * y s| ≤
          Crx := by
        calc |(1 - x s / γ) * (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) - x s * y s|
            ≤ |(1 - x s / γ) * (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s))| + |x s * y s| :=
                abs_sub _ _
          _ = |1 - x s / γ| * |1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)| + |x s * y s| := by
                rw [abs_mul]
          _ ≤ Crx := by dsimp [Crx]; gcongr
      rw [Real.norm_eq_abs, abs_mul]
      calc |lam_cut s| * |(1 - x s / γ) * (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) - x s * y s|
          ≤ 1 * Crx := mul_le_mul hlam1 hterm (abs_nonneg _) zero_le_one
        _ = Crx := one_mul Crx
    have hry_int : IntegrableOn ry (Icc 0 S) := by
      have hmeas : AEStronglyMeasurable ry (volume.restrict (Icc 0 S)) := by
        have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
          aestronglyMeasurable_const
        exact hlm_all.mul ((aestronglyMeasurable_const.mul ((hxm_all.pow 2).add hξ_meas)).sub
          (((hc1.add (hxm_all.pow 2)).add (hα_meas.mul hξ_meas)).mul
            (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hym_all))))
      obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
      obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
      let Cry : ℝ := δ * ((max Mx 0) ^ 2 + ξ_max) +
        (1 + (max Mx 0) ^ 2 + max Mα_u 0 * ξ_max) * (|m| + ε * max My 0)
      refine (integrableOn_const (C := Cry) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hlam1 : |lam_cut s| ≤ 1 := by rw [abs_of_nonneg b.nonneg]; exact b.le_one
      have hx1 : |x s| ≤ max Mx 0 := (hMx s hs).trans (le_max_left _ _)
      have hy1 : |y s| ≤ max My 0 := (hMy s hs).trans (le_max_left _ _)
      have hα1 : |αFn (u.rep s)| ≤ max Mα_u 0 :=
        (hMα_u (u.rep s) (mem_univ _)).trans (le_max_left _ _)
      have hξ1 : |ξFn (u.rep s)| ≤ ξ_max := by
        rw [abs_of_nonneg (hξ_nn (u.rep s))]; exact hξ_le (u.rep s)
      have h1 : |δ * (x s ^ 2 + ξFn (u.rep s))| ≤ δ * ((max Mx 0) ^ 2 + ξ_max) := by
        rw [abs_mul, abs_of_pos hδ]
        refine mul_le_mul_of_nonneg_left ?_ hδ.le
        calc |x s ^ 2 + ξFn (u.rep s)| ≤ |x s ^ 2| + |ξFn (u.rep s)| := abs_add_le _ _
          _ ≤ (max Mx 0) ^ 2 + ξ_max := by rw [abs_pow]; gcongr
      have h2 : |1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)| ≤
          1 + (max Mx 0) ^ 2 + max Mα_u 0 * ξ_max := by
        calc |1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)|
            ≤ |1 + x s ^ 2| + |αFn (u.rep s) * ξFn (u.rep s)| := abs_add_le _ _
          _ ≤ (|1| + |x s ^ 2|) + |αFn (u.rep s)| * |ξFn (u.rep s)| := by
              rw [abs_mul]; gcongr; exact abs_add_le _ _
          _ ≤ 1 + (max Mx 0) ^ 2 + max Mα_u 0 * ξ_max := by rw [abs_one, abs_pow]; gcongr
      have h3 : |m + ε * y s| ≤ |m| + ε * max My 0 := by
        calc |m + ε * y s| ≤ |m| + |ε * y s| := abs_add_le _ _
          _ = |m| + ε * |y s| := by rw [abs_mul, abs_of_pos hε]
          _ ≤ |m| + ε * max My 0 := by gcongr
      have hterm : |δ * (x s ^ 2 + ξFn (u.rep s)) -
          (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) * (m + ε * y s)| ≤ Cry := by
        calc |δ * (x s ^ 2 + ξFn (u.rep s)) -
              (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) * (m + ε * y s)|
            ≤ |δ * (x s ^ 2 + ξFn (u.rep s))| +
                |(1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) * (m + ε * y s)| := abs_sub _ _
          _ = |δ * (x s ^ 2 + ξFn (u.rep s))| +
                |1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)| * |m + ε * y s| := by
              rw [abs_mul, abs_mul]
          _ ≤ Cry := by dsimp [Cry]; gcongr
      rw [Real.norm_eq_abs, abs_mul]
      calc |lam_cut s| * |δ * (x s ^ 2 + ξFn (u.rep s)) -
              (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s)) * (m + ε * y s)|
          ≤ 1 * Cry := mul_le_mul hlam1 hterm (abs_nonneg _) zero_le_one
        _ = Cry := one_mul Cry
    have hx_d : ∀ᵐ s ∂volume.restrict (Icc 0 S), HasDerivAt x (rx s * x s) s := by
      filter_upwards [hX_deriv] with s hs
      refine (L_x.hasFDerivAt.comp_hasDerivAt s hs).congr_deriv ?_
      change L_x (F_cut (X s, u.rep s)) = rx s * x s
      have hx_val : L_x (F_cut (X s, u.rep s)) =
          lam_cut s * dilatedFst γ (αFn (u.rep s)) (ξFn (u.rep s)) (x s) (y s) := by
        simp [L_x, proj2', F_cut, g, lam_cut, z, x, y, dilatedField_def]
      rw [hx_val, dilatedFst_def]; dsimp only [rx]; ring
    have hy_d : ∀ᵐ s ∂volume.restrict (Icc 0 S), HasDerivAt y (ry s * y s) s := by
      filter_upwards [hX_deriv] with s hs
      refine (L_y.hasFDerivAt.comp_hasDerivAt s hs).congr_deriv ?_
      change L_y (F_cut (X s, u.rep s)) = ry s * y s
      have hy_val : L_y (F_cut (X s, u.rep s)) =
          lam_cut s * dilatedSnd δ m ε (αFn (u.rep s)) (ξFn (u.rep s)) (x s) (y s) := by
        simp [L_y, proj2', F_cut, g, lam_cut, z, x, y, dilatedField_def]
      rw [hy_val, dilatedSnd_def]; dsimp only [ry]; ring
    have hx_exp := hasDerivAt_integral_mul_exp_zero hS hx_ac hrx_int hx_d
    have hy_exp := hasDerivAt_integral_mul_exp_zero hS hy_ac hry_int hy_d
    have hz_zero : z 0 = z₀ := by simp [z, X, Dynamics.controlTraj_initial, X₀]
    have hx_pos : ∀ s ∈ Icc 0 S, 0 < x s := fun s hs ↦ by
      rw [hx_exp s hs]; exact mul_pos (by simp [x, hz_zero, hz₀.1]) (Real.exp_pos _)
    have hy_pos : ∀ s ∈ Icc 0 S, 0 < y s := fun s hs ↦ by
      rw [hy_exp s hs]; exact mul_pos (by simp [y, hz_zero, hz₀.2]) (Real.exp_pos _)
    let w_cut : ℝ → ℝ := fun s ↦ lam_cut s * (1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s))
    have hw_meas : AEStronglyMeasurable w_cut (volume.restrict (Icc 0 S)) := by
      have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
        aestronglyMeasurable_const
      exact hlm_all.mul ((hc1.add (hxm_all.pow 2)).add (hα_meas.mul hξ_meas))
    have hw_nn : ∀ s ∈ Icc 0 S, 0 ≤ w_cut s := fun s _ ↦
      mul_nonneg b.nonneg
        (by nlinarith [sq_nonneg (x s), mul_nonneg (hα_nn (u.rep s)) (hξ_nn (u.rep s))])
    have hw_int : IntegrableOn w_cut (Icc 0 S) := by
      obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
      let Cw : ℝ := 1 + (max Mx 0) ^ 2 + max Mα_u 0 * ξ_max
      refine (integrableOn_const (C := Cw) (hs := measure_Icc_lt_top.ne)).mono' hw_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hx1 : |x s| ≤ max Mx 0 := (hMx s hs).trans (le_max_left _ _)
      have hα1 : |αFn (u.rep s)| ≤ max Mα_u 0 :=
        (hMα_u (u.rep s) (mem_univ _)).trans (le_max_left _ _)
      have hxsq : x s ^ 2 ≤ (max Mx 0) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx1 2
      have hαξ : αFn (u.rep s) * ξFn (u.rep s) ≤ max Mα_u 0 * ξ_max :=
        mul_le_mul ((le_abs_self _).trans hα1) (hξ_le _) (hξ_nn _) (le_trans (abs_nonneg _) hα1)
      rw [Real.norm_of_nonneg (hw_nn s hs)]
      have hbase : 0 ≤ 1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s) := by
        nlinarith [sq_nonneg (x s), mul_nonneg (hα_nn (u.rep s)) (hξ_nn (u.rep s))]
      exact (mul_le_of_le_one_left hbase b.le_one).trans (by dsimp [Cw]; linarith)
    have hx_d' : ∀ᵐ s ∂volume.restrict (Icc 0 S),
        HasDerivAt x (w_cut s * rescaledFst γ (αFn (u.rep s)) (ξFn (u.rep s)) (x s) (y s)) s := by
      filter_upwards [hx_d] with s hs
      refine hs.congr_deriv ?_
      have hden : 1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s) ≠ 0 := by
        nlinarith [sq_nonneg (x s), mul_nonneg (hα_nn (u.rep s)) (hξ_nn (u.rep s))]
      dsimp only [rx, w_cut]; rw [rescaledFst_def]; field_simp [hden]
    have hy_d' : ∀ᵐ s ∂volume.restrict (Icc 0 S),
        HasDerivAt y (w_cut s * rescaledSnd δ m ε (αFn (u.rep s))
          (ξFn (u.rep s)) (x s) (y s)) s := by
      filter_upwards [hy_d] with s hs
      refine hs.congr_deriv ?_
      have hden : 1 + x s ^ 2 + αFn (u.rep s) * ξFn (u.rep s) ≠ 0 := by
        nlinarith [sq_nonneg (x s), mul_nonneg (hα_nn (u.rep s)) (hξ_nn (u.rep s))]
      have hden' : 1 + x s ^ 2 + ξFn (u.rep s) * αFn (u.rep s) ≠ 0 := by
        intro h0; apply hden; linarith
      dsimp only [ry, w_cut]; rw [rescaledSnd_def]; field_simp [hden, hden']; ring
    have hW0 : max M_lyap (x 0 + y 0 / δ) ≤ B := by
      have h0eq : x 0 + y 0 / δ = lyapunovSum δ z₀ := by
        dsimp only [x, y]; rw [hz_zero, lyapunovSum_apply]
      rw [h0eq]
    have htrap := lyapunovSum_le_trap_of_ae_deriv hS hγ hδ hε hx_ac hy_ac
      (fun s hs ↦ (hy_pos s hs).le) hw_int hw_nn (fun s _ ↦ hα_nn (u.rep s))
      (fun s _ ↦ hξ_nn (u.rep s)) (fun s _ ↦ hM_lyap_bd (u.rep s)) hW0 hx_d' hy_d'
    have hz_box : ∀ s ∈ Icc 0 S, z s ∈ Icc 0 B ×ˢ Icc 0 (δ * B) := fun s hs ↦ by
      have hW := htrap s hs
      refine ⟨⟨(hx_pos s hs).le, by linarith [div_nonneg (hy_pos s hs).le hδ.le]⟩,
        ⟨(hy_pos s hs).le, ?_⟩⟩
      rw [mul_comm, ← div_le_iff₀ hδ]; linarith [(hx_pos s hs).le]
    have hb1 : ∀ s ∈ Icc 0 S, b (toState2 (z s)) = 1 := fun s hs ↦ by
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hbox := hz_box s hs
      have hsq : ‖toState2 (z s)‖ ^ 2 ≤ B ^ 2 + (δ * B) ^ 2 := by
        rw [norm_toState2_sq]
        exact add_le_add (pow_le_pow_left₀ hbox.1.1 hbox.1.2 2)
          (pow_le_pow_left₀ hbox.2.1 hbox.2.2 2)
      have hnorm := Real.le_sqrt_of_sq_le hsq
      linarith
    have hz_sol : ∀ s ∈ Icc 0 S, z s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε (αFn (u.rep r)) (ξFn (u.rep r)) (z r) := fun s hs ↦ by
      let L_z : State3 →L[ℝ] (ℝ × ℝ) := (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)).comp proj2'
      have hsub : L_z (X s) = L_z X₀ + ∫ r in (0 : ℝ)..s, L_z (F_cut (X r, u.rep r)) := by
        have hX_s : X s = X₀ + ∫ r in (0 : ℝ)..s, F_cut (X r, u.rep r) := hX_sol s hs
        rw [hX_s, map_add, ContinuousLinearMap.intervalIntegral_comp_comm]
        have hint0S : IntegrableOn (fun r ↦ F_cut (X r, u.rep r)) (Icc 0 S) :=
          (hf_cut.isCaratheodoryLipschitzOn_control hS u.aestronglyMeasurable_rep).integrableOn_comp
            (Dynamics.continuousOn_controlTraj hf_cut hS X₀ u)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (hint0S.mono_set (Icc_subset_Icc_right hs.2))
      have heq_int : (∫ r in (0 : ℝ)..s, L_z (F_cut (X r, u.rep r))) =
          ∫ r in (0 : ℝ)..s, dilatedField γ δ m ε (αFn (u.rep r)) (ξFn (u.rep r)) (z r) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
        rw [uIoc_of_le hs.1] at hr
        have hrS : r ∈ Icc 0 S := ⟨hr.1.le, hr.2.trans hs.2⟩
        have hbr : b (toState2 (z r)) = 1 := hb1 r hrS
        have hXr : (toState3.symm (X r)).1 = toState2 (z r) := by simp [z]
        change L_z (F_cut (X r, u.rep r)) = _
        dsimp only [L_z, proj2', F_cut, g]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.symm_apply_apply, hXr, hbr, one_smul]
      have hLz0 : L_z X₀ = z₀ := by simp [L_z, proj2', X₀]
      change z s = L_z X₀ + ∫ r in (0 : ℝ)..s, L_z (F_cut (X r, u.rep r)) at hsub
      rw [hLz0, heq_int] at hsub
      exact hsub
    exact ⟨ht_eq, hz_box, hb1, hz_sol⟩
  have hbar_box := (dilated_traj_mem_posQuad_and_box (M_lyap := M_lyap) (B := B)
    hS_bar.le hγ hδ hε hz₀
    (hα_cont.comp_aestronglyMeasurable u_bar.aestronglyMeasurable_rep)
    (hξ_cont.comp_aestronglyMeasurable u_bar.aestronglyMeasurable_rep)
    (fun s ↦ hα_nn _) ⟨Mα_u, fun s ↦ hMα_u _ (mem_univ _)⟩
    (fun s ↦ hξ_nn _) (fun s ↦ hξ_le _) (fun s _ ↦ hM_lyap_bd _)
    le_rfl hz_bar_cont hz_bar_sol).2
  have hbar_b1 : ∀ s ∈ Icc 0 S_bar, b (toState2 (z_bar s)) = 1 := fun s hs ↦ by
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbox := hbar_box s hs
    have hsq : ‖toState2 (z_bar s)‖ ^ 2 ≤ B ^ 2 + (δ * B) ^ 2 := by
      rw [norm_toState2_sq]
      exact add_le_add (pow_le_pow_left₀ hbox.1.1 hbox.1.2 2)
        (pow_le_pow_left₀ hbox.2.1 hbox.2.2 2)
    have hnorm := Real.le_sqrt_of_sq_le hsq
    linarith
  let X_bar : ℝ → State3 := fun s ↦ toState3 (toState2 (z_bar s), s)
  have hX_bar_eq : EqOn X_bar (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar) (Icc 0 S_bar) := by
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_cut hS_bar.le ?_ fun s hs ↦ ?_
    · exact toState3.continuous.comp_continuousOn
        ((toState2.continuous.comp_continuousOn hz_bar_cont).prodMk continuousOn_id)
    · have heq_int : (∫ r in (0 : ℝ)..s,
          dilatedCutoffField γ δ m ε αFn ξFn b (X_bar r, u_bar.rep r)) =
          ∫ r in (0 : ℝ)..s, toState3
            (toState2 (dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r)),
              1) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
        rw [uIoc_of_le hs.1] at hr
        have hrS : r ∈ Icc 0 S_bar := ⟨hr.1.le, hr.2.trans hs.2⟩
        simp [dilatedCutoffField, X_bar, hbar_b1 r hrS]
      have hint_z : IntervalIntegrable
          (fun r ↦ dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r))
          volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          ((integrableOn_dilatedField_of_continuousOn hγ hδ hε
            (hα_cont.comp_aestronglyMeasurable u_bar.aestronglyMeasurable_rep)
            (hξ_cont.comp_aestronglyMeasurable u_bar.aestronglyMeasurable_rep)
            ⟨Mα_u, fun r ↦ hMα_u _ (mem_univ _)⟩ (fun r ↦ hξ_nn _) (fun r ↦ hξ_le _)
            hz_bar_cont).mono_set (Icc_subset_Icc_right hs.2))
      have hint_pair : IntervalIntegrable
          (fun r ↦
            (dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r), (1 : ℝ)))
          volume 0 s :=
        ⟨hint_z.1.prodMk intervalIntegrable_const.1, hint_z.2.prodMk intervalIntegrable_const.2⟩
      have hcomp := ContinuousLinearMap.intervalIntegral_comp_comm
        (L := (toState3 : (State2 × ℝ) →L[ℝ] State3).comp
          ((toState2 : (ℝ × ℝ) →L[ℝ] State2).prodMap (ContinuousLinearMap.id ℝ ℝ)))
        (a := 0) (b := s) hint_pair
      have hcomm_eq : (∫ r in (0 : ℝ)..s, toState3
            (toState2 (dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r)),
              1)) =
          toState3 (toState2 (∫ r in (0 : ℝ)..s,
            dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r)), s) := by
        have hp_eq : (∫ x in (0 : ℝ)..s,
              (dilatedField γ δ m ε (αFn (u_bar.rep x)) (ξFn (u_bar.rep x)) (z_bar x), (1 : ℝ))) =
            (∫ r in (0 : ℝ)..s,
              dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r), s) := by
          refine Prod.ext ?_ ?_
          · exact ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).intervalIntegral_comp_comm hint_pair).symm
          · exact (((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).intervalIntegral_comp_comm
              hint_pair).symm).trans (by simp)
        rw [hp_eq] at hcomp
        simpa using hcomp
      rw [heq_int, hcomm_eq]
      change X_bar s = X₀ + toState3 (toState2 (∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r)) (z_bar r)), s)
      dsimp only [X_bar, X₀]
      rw [← map_add, Prod.mk_add_mk, ← map_add, zero_add, ← hz_bar_sol s hs]
  let φ : State3 → ℝ := fun X ↦ (toState3.symm X).2
  have hφ : ContDiff ℝ 1 φ := contDiff_snd.comp toState3.symm.contDiff
  let C₁ : Set State3 := {X₀}
  let C₂ : Set State3 := WithLp.ofLp ⁻¹' (({toState2 z_target} : Set State2) ×ˢ univ)
  let C : Set (WithLp 2 (State3 × State3)) := WithLp.ofLp ⁻¹' (C₁ ×ˢ C₂)
  have hC : IsClosed C :=
    (isClosed_singleton.prod
      ((isClosed_singleton.prod isClosed_univ).preimage toState3.symm.continuous)).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ State3 State3).continuous
  have h_feas : WithLp.toLp 2 (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar 0,
      Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar S_bar) ∈ C := by
    refine ⟨?_, ?_⟩
    · rw [← hX_bar_eq (left_mem_Icc.mpr hS_bar.le)]
      simp [C₁, X_bar, X₀, hz_bar_0]
    · rw [← hX_bar_eq (right_mem_Icc.mpr hS_bar.le)]
      change (toState3.symm (X_bar S_bar)).1 ∈ ({toState2 z_target} : Set State2) ∧
        (toState3.symm (X_bar S_bar)).2 ∈ univ
      dsimp only [X_bar]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      simp [hz_bar_S]
  have h_opt3 : ∀ (S : ℝ) (hS : 0 < S) (y₀ : State3) (u : Dynamics.EkelandControl 0 S U),
      WithLp.toLp 2 (y₀, Dynamics.controlTraj hf_cut hS.le y₀ u S) ∈ C →
      φ (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar S_bar) ≤
        φ (Dynamics.controlTraj hf_cut hS.le y₀ u S) := by
    intro S hS y₀ u hmem
    obtain ⟨hy0, hyS⟩ := hmem
    have hy0_eq : y₀ = X₀ := by simpa [C₁] using hy0
    subst hy0_eq
    obtain ⟨ht_eq, _, _, hz_sol⟩ := hcut_traj hS.le u
    let z : ℝ → ℝ × ℝ := fun s ↦
      toState2.symm (toState3.symm (Dynamics.controlTraj hf_cut hS.le X₀ u s)).1
    have hz_cont : ContinuousOn z (Icc 0 S) :=
      toState2.symm.continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn
          (toState3.symm.continuous.comp_continuousOn
            (Dynamics.continuousOn_controlTraj hf_cut hS.le X₀ u)))
    have hz0_eq : z 0 = z₀ := by simp [z, Dynamics.controlTraj_initial, X₀]
    have hzS_eq : z S = z_target := by
      have hfst : (toState3.symm (Dynamics.controlTraj hf_cut hS.le X₀ u S)).1 =
          toState2 z_target :=
        mem_singleton_iff.mp hyS.1
      simp [z, hfst]
    have hS_le := h_opt S hS u z hz_cont hz0_eq hzS_eq hz_sol
    have hbarS : φ (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar S_bar) = S_bar := by
      simp [φ, ← hX_bar_eq (right_mem_Icc.mpr hS_bar.le), X_bar]
    have hS_phi : φ (Dynamics.controlTraj hf_cut hS.le X₀ u S) = S :=
      ht_eq S (right_mem_Icc.mpr hS.le)
    rw [hbarS, hS_phi]
    exact hS_le
  obtain ⟨lam, P_bar, hlam_nn, hnontriv, hP_ac, hP_sol, htrans, hH_ae, hH_le, hH_att⟩ :=
    Dynamics.pontryagin_maximum_principle_freeHorizon hS_bar hf_cut hφ hC X₀ u_bar h_feas h_opt3
  have hP_cont : ContinuousOn P_bar (Icc 0 S_bar) :=
    hP_ac.continuousOn.mono (by rw [uIcc_of_le hS_bar.le])
  have hadj_int_full : IntegrableOn
      (fun r ↦ (Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r))
      (Icc 0 S_bar) := by
    have hneg := (ODE.isCaratheodoryLipschitzOn_neg_adjoint (g := fun _ ↦ (0 : State3)) hS_bar.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf_cut hS_bar.le X₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf_cut hS_bar.le X₀ u_bar)
      integrableOn_zero).integrableOn_comp hP_cont
    exact hneg.neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc
  have hadj_ii : ∀ s ∈ Icc 0 S_bar, IntervalIntegrable
      (fun r ↦ (Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r))
      volume s S_bar := fun s hs ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
      (hadj_int_full.mono_set (Icc_subset_Icc hs.1 le_rfl))
  let proj2_S3 : State3 →L[ℝ] State2 :=
    (ContinuousLinearMap.fst ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
  -- Second coordinate of `P_bar` is constant and equals `-lam` by transversality.
  have hP_proj_eq : ∀ s ∈ Icc 0 S_bar,
      (toState3.symm (P_bar s)).2 = (toState3.symm (P_bar S_bar)).2 := fun s hs ↦ by
    let L_s : State3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ State2 ℝ).comp (toState3.symm : State3 →L[ℝ] (State2 × ℝ))
    have hJ0 : ∀ r ∈ Icc 0 S_bar,
        L_s ((Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r)) = 0 := by
      intro r _
      let e₃ : State3 := toState3 (0, 1)
      have hinner_s : ∀ V : State3, L_s V = inner ℝ V e₃ := fun V ↦ by
        change (toState3.symm V).2 = inner ℝ V (toState3 (0, 1))
        rw [← toState3.apply_symm_apply V]
        change (toState3.symm V).2 =
          inner ℝ (WithLp.toLp 2 (toState3.symm V)) (WithLp.toLp 2 ((0 : State2), (1 : ℝ)))
        rw [WithLp.prod_inner_apply]
        simp
      rw [hinner_s, ContinuousLinearMap.adjoint_inner_left]
      have he₃ : Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r e₃ = 0 := by
        rw [Dynamics.controlJacobian_def]
        set Xr := Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar r
        set ur := u_bar.rep r
        have hconst : (fun t : ℝ ↦ F_cut (Xr + t • e₃, ur)) = fun _ ↦ F_cut (Xr, ur) := by
          ext t
          have hfst : (toState3.symm (Xr + t • e₃)).1 = (toState3.symm Xr).1 := by
            rw [map_add, map_smul]
            change (toState3.symm Xr).1 + t • (toState3.symm (toState3 (0, 1))).1 =
              (toState3.symm Xr).1
            rw [ContinuousLinearEquiv.symm_apply_apply]
            simp
          simp only [F_cut, hfst]
        have hline : HasDerivAt (fun t : ℝ ↦ Xr + t • e₃) e₃ 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) Xr).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e₃)
        have hd :=
          ((hf_cut.contDiff_state ur).contDiffAt.differentiableAt (by simp)).hasFDerivAt
            |>.comp_hasDerivAt (0 : ℝ) hline
        simp only [zero_smul, add_zero] at hd
        have hd0 : HasDerivAt (fun t : ℝ ↦ F_cut (Xr + t • e₃, ur)) 0 0 := by
          rw [hconst]; exact hasDerivAt_const (0 : ℝ) (F_cut (Xr, ur))
        exact hd.unique hd0
      rw [he₃, inner_zero_right]
    have hsub := congrArg L_s (hP_sol s hs)
    have hcomm := L_s.intervalIntegral_comp_comm (hadj_ii s hs)
    rw [map_add, ← hcomm] at hsub
    have hint0 : (∫ r in s..S_bar,
        L_s ((Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r))) = 0 := by
      calc (∫ r in s..S_bar,
              L_s ((Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r)))
          = ∫ _r in s..S_bar, (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr_oc ↦ ?_)
            rw [uIoc_of_le hs.2] at hr_oc
            exact hJ0 r ⟨hs.1.trans hr_oc.1.le, hr_oc.2⟩
        _ = 0 := intervalIntegral.integral_zero
    rw [hint0, add_zero] at hsub
    exact hsub
  have hP_snd_S : (toState3.symm (P_bar S_bar)).2 = -lam := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have htrans2 := htrans.2
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans2
    have h2 : (-(P_bar S_bar) -
        lam • gradient φ (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar S_bar)).snd ∈
        VariationalAnalysis.innerLimitingNormalCone (univ : Set ℝ)
          (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar S_bar).snd := htrans2.2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    have hgrad : ∀ X : State3, gradient φ X = toState3 (0, 1) := fun X ↦ by
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (ContinuousLinearMap.snd ℝ State2 ℝ |>.comp
        (toState3.symm : State3 →L[ℝ] (State2 × ℝ))).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun V ↦ ?_)
      change (toState3.symm V).2 = inner ℝ (toState3 (0, 1)) V
      rw [← toState3.apply_symm_apply V]
      change (toState3.symm V).2 =
        inner ℝ (WithLp.toLp 2 ((0 : State2), (1 : ℝ))) (WithLp.toLp 2 (toState3.symm V))
      rw [WithLp.prod_inner_apply]
      simp
    have h2' := congrArg (fun x : ℝ ↦ x) h2
    change -(toState3.symm (P_bar S_bar)).2 -
      lam * (toState3.symm (gradient φ (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar S_bar))).2 =
      0 at h2'
    rw [hgrad] at h2'
    simp only [ContinuousLinearEquiv.symm_apply_apply, mul_one] at h2'
    linarith
  have hP_snd : ∀ s ∈ Icc 0 S_bar, (toState3.symm (P_bar s)).2 = -lam := fun s hs ↦
    (hP_proj_eq s hs).trans hP_snd_S
  -- Flip sign on the planar costate `(p, q)` to match the Hamiltonian-minimization convention.
  let p : ℝ → ℝ := fun s ↦ -(toState2.symm (toState3.symm (P_bar s)).1).1
  let q : ℝ → ℝ := fun s ↦ -(toState2.symm (toState3.symm (P_bar s)).1).2
  let L_p : State3 →L[ℝ] ℝ :=
    -((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((toState2.symm : State2 →L[ℝ] (ℝ × ℝ)).comp proj2_S3))
  let L_q : State3 →L[ℝ] ℝ :=
    -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((toState2.symm : State2 →L[ℝ] (ℝ × ℝ)).comp proj2_S3))
  have hp_ac : AbsolutelyContinuousOnInterval p 0 S_bar :=
    L_p.lipschitzWith.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hP_ac
  have hq_ac : AbsolutelyContinuousOnInterval q 0 S_bar :=
    L_q.lipschitzWith.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hP_ac
  have hnontriv_pq : lam + |p S_bar| + |q S_bar| ≠ 0 := by
    intro h0
    have hlam0 : lam = 0 := by
      have := abs_nonneg (p S_bar); have := abs_nonneg (q S_bar); linarith
    have hp0 : p S_bar = 0 := abs_eq_zero.mp (by
      have := abs_nonneg (p S_bar); have := abs_nonneg (q S_bar); linarith)
    have hq0 : q S_bar = 0 := abs_eq_zero.mp (by
      have := abs_nonneg (p S_bar); have := abs_nonneg (q S_bar); linarith)
    have hP0 : P_bar S_bar = 0 := by
      apply toState3.symm.injective
      ext
      · apply toState2.symm.injective
        ext
        · simp [neg_eq_zero.mp hp0]
        · simp [neg_eq_zero.mp hq0]
      · simp [hP_snd_S, hlam0]
    exact hnontriv (by simp [hlam0, hP0])
  have hadj_coords : ∀ r ∈ Icc 0 S_bar,
      L_p ((Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r)) =
        -costateRhsFst γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
          (z_bar r).1 (z_bar r).2 (p r) (q r) ∧
      L_q ((Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r)) =
        -costateRhsSnd δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
          (z_bar r).1 (z_bar r).2 (p r) (q r) := by
    intro r hr
    have hXr : Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar r = X_bar r :=
      (hX_bar_eq hr).symm
    have hnorm_lt : ‖(toState3.symm (X_bar r)).1‖ < b.rIn := by
      have hbox := hbar_box r hr
      have hsq : ‖toState2 (z_bar r)‖ ^ 2 ≤ B ^ 2 + (δ * B) ^ 2 := by
        rw [norm_toState2_sq]
        exact add_le_add (pow_le_pow_left₀ hbox.1.1 hbox.1.2 2)
          (pow_le_pow_left₀ hbox.2.1 hbox.2.2 2)
      have hnorm := Real.le_sqrt_of_sq_le hsq
      simp only [X_bar, ContinuousLinearEquiv.symm_apply_apply]
      dsimp only [b, R]
      linarith
    have hof : ∀ (a : State2) (b : ℝ), (toState3 (a, b)).ofLp = (a, b) := fun _ _ ↦ rfl
    have hinner_lp : ∀ V : State3, L_p V = inner ℝ V (toState3 (toState2 (-1, 0), 0)) := fun V ↦ by
      change -(toState2.symm (toState3.symm V).1).1 = inner ℝ V (toState3 (toState2 (-1, 0), 0))
      rw [← toState3.apply_symm_apply V, WithLp.prod_inner_apply]
      simp only [hof, ContinuousLinearEquiv.symm_apply_apply, inner_zero_right]
      rw [← toState2.apply_symm_apply (toState3.symm V).1, inner_toState2,
        ContinuousLinearEquiv.symm_apply_apply]
      ring
    have hinner_lq : ∀ V : State3, L_q V = inner ℝ V (toState3 (toState2 (0, -1), 0)) := fun V ↦ by
      change -(toState2.symm (toState3.symm V).1).2 = inner ℝ V (toState3 (toState2 (0, -1), 0))
      rw [← toState3.apply_symm_apply V, WithLp.prod_inner_apply]
      simp only [hof, ContinuousLinearEquiv.symm_apply_apply, inner_zero_right]
      rw [← toState2.apply_symm_apply (toState3.symm V).1, inner_toState2,
        ContinuousLinearEquiv.symm_apply_apply]
      ring
    have hP_decomp : P_bar r = toState3 (toState2 (-p r, -q r), -lam) := by
      apply toState3.symm.injective
      ext
      · apply toState2.symm.injective; ext <;> simp [p, q]
      · simp [hP_snd r hr]
    constructor
    · rw [hinner_lp, ContinuousLinearMap.adjoint_inner_left, Dynamics.controlJacobian_def,
        hXr, fderiv_dilatedCutoff_of_mem_ball γ δ m ε αFn ξFn b hnorm_lt (u_bar.rep r), hP_decomp]
      have hlin :
          (((toState3 : (State2 × ℝ) →L[ℝ] State3).comp (ContinuousLinearMap.inl ℝ State2 ℝ)).comp
            (((toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
              ((ODE.prodMatrixCLM
                (dilatedCutoffJMat γ δ m ε αFn ξFn ((toState3.symm (X_bar r)).1, u_bar.rep r))).comp
                (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)))).comp
              ((ContinuousLinearMap.fst ℝ State2 ℝ).comp
                (toState3.symm : State3 →L[ℝ] (State2 × ℝ)))))
            (toState3 (toState2 (-1, 0), 0)) =
          toState3 (toState2 (ODE.prodMatrixCLM
            (dilatedCutoffJMat γ δ m ε αFn ξFn (toState2 (z_bar r), u_bar.rep r)) (-1, 0)), 0) := by
        simp [X_bar]
      rw [hlin, WithLp.prod_inner_apply]
      simp only [hof, inner_toState2, dilatedCutoffJMat, ODE.prodMatrixCLM_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, ContinuousLinearEquiv.symm_apply_apply,
        inner_zero_right, costateRhsFst_def]
      ring
    · rw [hinner_lq, ContinuousLinearMap.adjoint_inner_left, Dynamics.controlJacobian_def,
        hXr, fderiv_dilatedCutoff_of_mem_ball γ δ m ε αFn ξFn b hnorm_lt (u_bar.rep r), hP_decomp]
      have hlin :
          (((toState3 : (State2 × ℝ) →L[ℝ] State3).comp (ContinuousLinearMap.inl ℝ State2 ℝ)).comp
            (((toState2 : (ℝ × ℝ) →L[ℝ] State2).comp
              ((ODE.prodMatrixCLM
                (dilatedCutoffJMat γ δ m ε αFn ξFn ((toState3.symm (X_bar r)).1, u_bar.rep r))).comp
                (toState2.symm : State2 →L[ℝ] (ℝ × ℝ)))).comp
              ((ContinuousLinearMap.fst ℝ State2 ℝ).comp
                (toState3.symm : State3 →L[ℝ] (State2 × ℝ)))))
            (toState3 (toState2 (0, -1), 0)) =
          toState3 (toState2 (ODE.prodMatrixCLM
            (dilatedCutoffJMat γ δ m ε αFn ξFn (toState2 (z_bar r), u_bar.rep r)) (0, -1)), 0) := by
        simp [X_bar]
      rw [hlin, WithLp.prod_inner_apply]
      simp only [hof, inner_toState2, dilatedCutoffJMat, ODE.prodMatrixCLM_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, ContinuousLinearEquiv.symm_apply_apply,
        inner_zero_right, costateRhsSnd_def]
      ring
  have hp_sol : ∀ s ∈ Icc 0 S_bar, p s = p S_bar - ∫ r in s..S_bar,
      costateRhsFst γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
        (z_bar r).1 (z_bar r).2 (p r) (q r) := fun s hs ↦ by
    have hsub := congrArg L_p (hP_sol s hs)
    have hcomm := L_p.intervalIntegral_comp_comm (hadj_ii s hs)
    rw [map_add, ← hcomm] at hsub
    have hint : (∫ r in s..S_bar,
        L_p ((Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r))) =
        -∫ r in s..S_bar,
          costateRhsFst γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
            (z_bar r).1 (z_bar r).2 (p r) (q r) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr_oc ↦ ?_)
      rw [uIoc_of_le hs.2] at hr_oc
      exact (hadj_coords r ⟨hs.1.trans hr_oc.1.le, hr_oc.2⟩).1
    change p s = p S_bar + _ at hsub
    linarith
  have hq_sol : ∀ s ∈ Icc 0 S_bar, q s = q S_bar - ∫ r in s..S_bar,
      costateRhsSnd δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
        (z_bar r).1 (z_bar r).2 (p r) (q r) := fun s hs ↦ by
    have hsub := congrArg L_q (hP_sol s hs)
    have hcomm := L_q.intervalIntegral_comp_comm (hadj_ii s hs)
    rw [map_add, ← hcomm] at hsub
    have hint : (∫ r in s..S_bar,
        L_q ((Dynamics.controlJacobian hf_cut hS_bar.le X₀ u_bar r).adjoint (P_bar r))) =
        -∫ r in s..S_bar,
          costateRhsSnd δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
            (z_bar r).1 (z_bar r).2 (p r) (q r) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr_oc ↦ ?_)
      rw [uIoc_of_le hs.2] at hr_oc
      exact (hadj_coords r ⟨hs.1.trans hr_oc.1.le, hr_oc.2⟩).2
    change q s = q S_bar + _ at hsub
    linarith
  have hpq_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 S_bar),
      HasDerivAt p (costateRhsFst γ δ m ε (αFn (u_bar.rep s)) (ξFn (u_bar.rep s))
        (z_bar s).1 (z_bar s).2 (p s) (q s)) s ∧
      HasDerivAt q (costateRhsSnd δ m ε (αFn (u_bar.rep s)) (ξFn (u_bar.rep s))
        (z_bar s).1 (z_bar s).2 (p s) (q s)) s := by
    have hfp_int : IntegrableOn
        (fun r ↦ costateRhsFst γ δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
          (z_bar r).1 (z_bar r).2 (p r) (q r)) (Icc 0 S_bar) :=
      IntegrableOn.congr_fun (L_p.integrable_comp hadj_int_full).neg
        (fun r hr ↦ by simp [(hadj_coords r hr).1]) measurableSet_Icc
    have hfq_int : IntegrableOn
        (fun r ↦ costateRhsSnd δ m ε (αFn (u_bar.rep r)) (ξFn (u_bar.rep r))
          (z_bar r).1 (z_bar r).2 (p r) (q r)) (Icc 0 S_bar) :=
      IntegrableOn.congr_fun (L_q.integrable_comp hadj_int_full).neg
        (fun r hr ↦ by simp [(hadj_coords r hr).2]) measurableSet_Icc
    have hdp :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hS_bar.le hfp_int).mpr hp_sol
    have hdq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hS_bar.le hfq_int).mpr hq_sol
    exact hdp.2.and hdq.2
  have hinner_ham : ∀ s ∈ Icc 0 S_bar, ∀ v : U,
      inner ℝ (P_bar s)
          (dilatedCutoffField γ δ m ε αFn ξFn b
            (Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar s, v)) =
        -dilatedHamiltonian γ δ m ε (αFn v) (ξFn v) (z_bar s).1 (z_bar s).2 (p s) (q s) - lam := by
    intro s hs v
    have hXs : Dynamics.controlTraj hf_cut hS_bar.le X₀ u_bar s = X_bar s := (hX_bar_eq hs).symm
    have hP_decomp : P_bar s = toState3 (toState2 (-p s, -q s), -lam) := by
      apply toState3.symm.injective
      ext
      · apply toState2.symm.injective; ext <;> simp [p, q]
      · simp [hP_snd s hs]
    rw [hXs, hP_decomp]
    have hF_val : dilatedCutoffField γ δ m ε αFn ξFn b (X_bar s, v) =
        toState3 (toState2 (dilatedField γ δ m ε (αFn v) (ξFn v) (z_bar s)), 1) := by
      simp [dilatedCutoffField, X_bar, hbar_b1 s hs]
    have hof : ∀ (a : State2) (b : ℝ), (toState3 (a, b)).ofLp = (a, b) := fun _ _ ↦ rfl
    rw [hF_val, WithLp.prod_inner_apply]
    simp only [hof, inner_toState2, RCLike.inner_apply, conj_trivial,
      dilatedHamiltonian_def, dilatedField_def]
    ring
  refine ⟨lam, p, q, hlam_nn, hnontriv_pq, hp_ac, hq_ac, hp_sol, hq_sol, hpq_deriv, ?_, ?_, ?_⟩
  · filter_upwards [hH_ae, ae_restrict_mem measurableSet_Icc] with s hs_ae hs
    have h1 := hinner_ham s hs (u_bar.rep s)
    linarith
  · intro s hs v
    have h1 := hH_le s hs v
    rw [hinner_ham s hs v] at h1
    linarith
  · intro s hs
    obtain ⟨v, hv⟩ := hH_att s hs
    refine ⟨v, ?_⟩
    rw [hinner_ham s hs v] at hv
    linarith

end FreeHorizonDilatedPMP

end Papers.arxiv_2504_18035

end
