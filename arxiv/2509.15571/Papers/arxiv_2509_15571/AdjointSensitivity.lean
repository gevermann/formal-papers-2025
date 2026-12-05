module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Sachin Shivakumar,
   "Uniform Sampling from the Reachable Set Using Optimal Transport", arXiv:2509.15571,
   https://arxiv.org/abs/2509.15571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15571.ControlSystem

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Adjoint ODE and Banach Fréchet Sensitivity of Control-Affine Trajectories

This module formalizes the Carathéodory backward adjoint ODE and Banach/Hilbert-space Fréchet
differentiability of the forward terminal state map $(x_0, u) \mapsto x(T)$ from Appendix B of
Karthik Elamvazhuthi and Sachin Shivakumar, *Uniform Sampling from the Reachable Set Using Optimal
Transport* (`arXiv:2509.15571`).

## Main declarations

* `stateJacobian`, `ctrlInputJac`, `hasFDerivAt_controlAffineField`, `stateJacobian_eq_add_sum`,
  `continuous_ctrlInputJac`: Fréchet Jacobians of `controlAffineField` in state and control.
* `adjointSol`, `adjointSol_absolutelyContinuous`, `adjointSol_continuousOn`,
  `adjointSol_terminal`, `adjointSol_eq_add_intervalIntegral`, `adjointSol_ae_hasDerivAt`,
  `adjointSol_unique`: unique backward Carathéodory adjoint trajectory solving
  $\dot{p}(t) = -(D_x f(x(t), u(t)))^* p(t)$ with terminal datum $p(T) = p_T$.
* `adjCtrlGrad`, `adjCtrlGrad_ae_eq`, `inner_adjCtrlGrad_eq`: $L^2([0, T]; \mathbb{R}^m)$ control
  adjoint gradient $t \mapsto B(x(t))^* p(t)$.
* `hasFDerivAt_inner_traj_initial`, `hasFDerivAt_traj_initial`, `inner_fderiv_traj_initial`,
  `hasFDerivAt_inner_traj_ctrl`, `hasFDerivAt_traj_ctrl`, `inner_fderiv_traj_ctrl`: exact
  Banach/Hilbert Fréchet differentiability of $x_0 \mapsto x(T)$ and $u \mapsto x(T)$.

## Source correspondence

* Appendix B (`\eqref{eq:adjN}`–`\eqref{eq:gradsN}`): `stateJacobian`, `ctrlInputJac`,
  `adjointSol`, `adjCtrlGrad`, `hasFDerivAt_traj_initial`, `hasFDerivAt_traj_ctrl`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2509_15571

/-! ### State/Control Jacobians and Backward Adjoint ODE -/

section JacobiansAndAdjoint

/-- Fréchet derivative of the control-affine vector field $x \mapsto f_0(x) + \sum_{i=1}^m u_i
f_i(x)$ with respect to the state $x$. -/
noncomputable def stateJacobian {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (x : State d) (u : Ctrl m) : State d →L[ℝ] State d :=
  fderiv ℝ (fun y ↦ controlAffineField f₀ f y u) x

/-- Control-input linear map $v \mapsto \sum_{i=1}^m v_i f_i(x)$ from $\mathbb{R}^m$ to
$\mathbb{R}^d$. -/
noncomputable def ctrlInputJac {d m : ℕ} (f : Fin m → State d → State d) (x : State d) :
    Ctrl m →L[ℝ] State d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ i : Fin m, v i • f i x
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

@[simp, grind =]
theorem ctrlInputJac_apply {d m : ℕ} (f : Fin m → State d → State d) (x : State d) (v : Ctrl m) :
    ctrlInputJac f x v = ∑ i : Fin m, v i • f i x := rfl

theorem controlAffineField_sub_ctrl {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (x : State d) (u₁ u₂ : Ctrl m) :
    controlAffineField f₀ f x u₁ - controlAffineField f₀ f x u₂ = ctrlInputJac f x (u₁ - u₂) := by
  simp only [controlAffineField_def, ctrlInputJac_apply, PiLp.sub_apply, sub_smul,
    Finset.sum_sub_distrib]
  abel

theorem hasFDerivAt_controlAffineField {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} (hf : HasSmoothLinearGrowth f₀ f)
    (x : State d) (u : Ctrl m) :
    HasFDerivAt (fun y ↦ controlAffineField f₀ f y u)
      (fderiv ℝ f₀ x + ∑ i : Fin m, u i • fderiv ℝ (f i) x) x := by
  have h0 : HasFDerivAt f₀ (fderiv ℝ f₀ x) x :=
    (hf.contDiff_drift.differentiable one_ne_zero x).hasFDerivAt
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, u i • f i y)
      (∑ i : Fin m, u i • fderiv ℝ (f i) x) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hf.contDiff_ctrl i).differentiable one_ne_zero x).hasFDerivAt.const_smul (u i)
  exact h0.add hsum

theorem stateJacobian_eq_add_sum {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} (hf : HasSmoothLinearGrowth f₀ f)
    (x : State d) (u : Ctrl m) :
    stateJacobian f₀ f x u = fderiv ℝ f₀ x + ∑ i : Fin m, u i • fderiv ℝ (f i) x :=
  (hasFDerivAt_controlAffineField hf x u).fderiv

theorem hasFDerivAt_controlAffineField_jac {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} (hf : HasSmoothLinearGrowth f₀ f)
    (x : State d) (u : Ctrl m) :
    HasFDerivAt (fun y ↦ controlAffineField f₀ f y u) (stateJacobian f₀ f x u) x := by
  rw [stateJacobian_eq_add_sum hf x u]
  exact hasFDerivAt_controlAffineField hf x u

theorem continuous_ctrlInputJac {d m : ℕ} {f : Fin m → State d → State d}
    (hf : ∀ i : Fin m, Continuous (f i)) : Continuous (ctrlInputJac f) := by
  have heq : ctrlInputJac f = fun x ↦ ∑ i : Fin m,
      ContinuousLinearMap.smulRightL ℝ (Ctrl m) (State d) (EuclideanSpace.proj i) (f i x) := by
    ext x v j
    simp only [ctrlInputJac_apply, sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    rfl
  rw [heq]
  have hsum : ∀ s : Finset (Fin m), Continuous (fun x : State d ↦ ∑ i ∈ s,
      ContinuousLinearMap.smulRightL ℝ (Ctrl m) (State d) (EuclideanSpace.proj i) (f i x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((ContinuousLinearMap.smulRightL ℝ (Ctrl m) (State d)
        (EuclideanSpace.proj i)).continuous.comp (hf i)).add ih
  exact hsum Finset.univ

/-- Under Assumption 1, `s ↦ stateJacobian f₀ f (traj f₀ f T x₀ u s) (u s)` is
`AEStronglyMeasurable` on `[0, T]`. -/
theorem aestronglyMeasurable_stateJacobian_traj {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    AEStronglyMeasurable (fun s ↦ stateJacobian f₀ f (traj f₀ f T x₀ u s) (u s))
      (volume.restrict (Icc 0 T)) := by
  simp_rw [stateJacobian_eq_add_sum hf]
  have hx := traj_continuousOn hT hf x₀ u
  have h0 : AEStronglyMeasurable (fun s ↦ fderiv ℝ f₀ (traj f₀ f T x₀ u s))
      (volume.restrict (Icc 0 T)) :=
    ((hf.contDiff_drift.continuous_fderiv one_ne_zero).comp_continuousOn hx).aestronglyMeasurable
      measurableSet_Icc
  refine h0.add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_)
  have hu_coord : AEStronglyMeasurable (fun s ↦ (u s) i) (volume.restrict (Icc 0 T)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  have hfi : AEStronglyMeasurable (fun s ↦ fderiv ℝ (f i) (traj f₀ f T x₀ u s))
      (volume.restrict (Icc 0 T)) :=
    (((hf.contDiff_ctrl i).continuous_fderiv one_ne_zero).comp_continuousOn hx).aestronglyMeasurable
      measurableSet_Icc
  exact hu_coord.smul hfi

/-- Under Assumption 1, `s ↦ ‖stateJacobian f₀ f (traj f₀ f T x₀ u s) (u s)‖` is integrable on
`[0, T]`. -/
theorem integrableOn_norm_stateJacobian_traj {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    IntegrableOn (fun s ↦ ‖stateJacobian f₀ f (traj f₀ f T x₀ u s) (u s)‖) (Icc 0 T) := by
  have hx := traj_continuousOn hT hf x₀ u
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    ((hf.contDiff_drift.continuous_fderiv one_ne_zero).comp_continuousOn hx)
  choose Mf hMf using fun i : Fin m ↦
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (((hf.contDiff_ctrl i).continuous_fderiv one_ne_zero).comp_continuousOn hx)
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T) := ((Lp.memLp u).integrable one_le_two).norm
  have hdom : IntegrableOn (fun s ↦ max M₀ 0 + ∑ i : Fin m, ‖u s‖ * max (Mf i) 0) (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (integrable_finsetSum Finset.univ fun i _ ↦ hu_int.mul_const (max (Mf i) 0))
  refine hdom.mono' (aestronglyMeasurable_stateJacobian_traj hT hf x₀ u).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_norm, stateJacobian_eq_add_sum hf]
  refine (norm_add_le _ _).trans (add_le_add ((hM₀ s hs).trans (le_max_left M₀ 0)) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (PiLp.norm_apply_le (u s) i) ((hMf i s hs).trans (le_max_left _ 0))
    (norm_nonneg _) (norm_nonneg _)

/-- Unique backward Carathéodory adjoint trajectory solving
$\dot{p}(t) = -(D_x(f_0 + \sum_i u_i f_i)(x(t)))^* p(t)$ with terminal value $p(T) = p_T$. -/
noncomputable def adjointSol {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) : ℝ → State d :=
  @dite _ (0 ≤ T ∧ HasSmoothLinearGrowth f₀ f) (Classical.propDecidable _)
    (fun h ↦ (ODE.existsUnique_backwardAdjointSol h.1
      (aestronglyMeasurable_stateJacobian_traj h.1 h.2 x₀ u)
      (integrableOn_norm_stateJacobian_traj h.1 h.2 x₀ u)
      (integrableOn_zero (μ := volume)) p_T).choose)
    (fun _ ↦ fun _ ↦ p_T)

section AdjointSolAPI

variable {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d} {T : ℝ}

private lemma adjointSol_eq_choose (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    adjointSol f₀ f T x₀ u p_T =
      (ODE.existsUnique_backwardAdjointSol hT
        (aestronglyMeasurable_stateJacobian_traj hT hf x₀ u)
        (integrableOn_norm_stateJacobian_traj hT hf x₀ u)
        (integrableOn_zero (μ := volume)) p_T).choose := by
  dsimp only [adjointSol]
  exact dite_eq_left ⟨hT, hf⟩

theorem adjointSol_absolutelyContinuous (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    AbsolutelyContinuousOnInterval (adjointSol f₀ f T x₀ u p_T) 0 T := by
  rw [adjointSol_eq_choose hT hf x₀ u p_T]
  exact (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_stateJacobian_traj hT hf x₀ u)
    (integrableOn_norm_stateJacobian_traj hT hf x₀ u)
    (integrableOn_zero (μ := volume)) p_T).choose_spec.1

theorem adjointSol_continuousOn (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    ContinuousOn (adjointSol f₀ f T x₀ u p_T) (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using (adjointSol_absolutelyContinuous hT hf x₀ u p_T).continuousOn

@[simp, grind =]
theorem adjointSol_terminal (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    adjointSol f₀ f T x₀ u p_T T = p_T := by
  rw [adjointSol_eq_choose hT hf x₀ u p_T]
  exact (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_stateJacobian_traj hT hf x₀ u)
    (integrableOn_norm_stateJacobian_traj hT hf x₀ u)
    (integrableOn_zero (μ := volume)) p_T).choose_spec.2.1

theorem adjointSol_eq_add_intervalIntegral (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    ∀ t ∈ Icc 0 T,
      adjointSol f₀ f T x₀ u p_T t =
        p_T + ∫ s in t..T,
          (stateJacobian f₀ f (traj f₀ f T x₀ u s) (u s)).adjoint
            (adjointSol f₀ f T x₀ u p_T s) := by
  intro t ht
  rw [adjointSol_eq_choose hT hf x₀ u p_T]
  have hspec := (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_stateJacobian_traj hT hf x₀ u)
    (integrableOn_norm_stateJacobian_traj hT hf x₀ u)
    (integrableOn_zero (μ := volume)) p_T).choose_spec.2.2.1 t ht
  simpa only [add_zero] using hspec

theorem adjointSol_ae_hasDerivAt (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (adjointSol f₀ f T x₀ u p_T)
        (-((stateJacobian f₀ f (traj f₀ f T x₀ u t) (u t)).adjoint
          (adjointSol f₀ f T x₀ u p_T t))) t := by
  rw [adjointSol_eq_choose hT hf x₀ u p_T]
  have hspec := (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_stateJacobian_traj hT hf x₀ u)
    (integrableOn_norm_stateJacobian_traj hT hf x₀ u)
    (integrableOn_zero (μ := volume)) p_T).choose_spec.2.2.2.1
  simpa only [sub_zero] using hspec

theorem adjointSol_unique (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) {q : ℝ → State d}
    (hq_cont : ContinuousOn q (Icc 0 T))
    (hq_eq : ∀ t ∈ Icc 0 T, q t = p_T + ∫ s in t..T,
      (stateJacobian f₀ f (traj f₀ f T x₀ u s) (u s)).adjoint (q s)) :
    EqOn q (adjointSol f₀ f T x₀ u p_T) (Icc 0 T) := by
  rw [adjointSol_eq_choose hT hf x₀ u p_T]
  exact (ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_stateJacobian_traj hT hf x₀ u)
    (integrableOn_norm_stateJacobian_traj hT hf x₀ u)
    (integrableOn_zero (μ := volume)) p_T).choose_spec.2.2.2.2 q hq_cont
    (fun t ht ↦ by simpa only [add_zero] using hq_eq t ht)

end AdjointSolAPI

theorem memLp_adjCtrlGrad_integrand {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    MemLp (fun s ↦ (ctrlInputJac f (traj f₀ f T x₀ u s)).adjoint
      (adjointSol f₀ f T x₀ u p_T s)) 2 (volume.restrict (Icc 0 T)) := by
  have hx := traj_continuousOn hT hf x₀ u
  have hp := adjointSol_continuousOn hT hf x₀ u p_T
  have hB : Continuous (fun s ↦ (ctrlInputJac f s).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp
      (continuous_ctrlInputJac fun i ↦ (hf.contDiff_ctrl i).continuous)
  have hcont : ContinuousOn
      (fun s ↦ (ctrlInputJac f (traj f₀ f T x₀ u s)).adjoint (adjointSol f₀ f T x₀ u p_T s))
      (Icc 0 T) := by
    have hcomp : Continuous (fun z : (State d →L[ℝ] Ctrl m) × State d ↦ z.1 z.2) :=
      isBoundedBilinearMap_apply.continuous
    exact hcomp.comp_continuousOn ((hB.comp_continuousOn hx).prodMk hp)
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hcont
  refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hM s hs

/-- Element of `L2Ctrl m T` representing the control adjoint gradient $t \mapsto
B(x(t))^* p(t)$ along a trajectory-adjoint pair. -/
noncomputable def adjCtrlGrad {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (x₀ : State d) (u : L2Ctrl m T)
    (p_T : State d) : L2Ctrl m T :=
  @dite _ (0 ≤ T ∧ HasSmoothLinearGrowth f₀ f) (Classical.propDecidable _)
    (fun h ↦ (memLp_adjCtrlGrad_integrand h.1 h.2 x₀ u p_T).toLp _)
    (fun _ ↦ 0)

theorem adjCtrlGrad_ae_eq {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      adjCtrlGrad f₀ f T x₀ u p_T s =
        (ctrlInputJac f (traj f₀ f T x₀ u s)).adjoint (adjointSol f₀ f T x₀ u p_T s) := by
  dsimp only [adjCtrlGrad]
  rw [dite_eq_left ⟨hT, hf⟩]
  exact (memLp_adjCtrlGrad_integrand hT hf x₀ u p_T).coeFn_toLp

theorem inner_adjCtrlGrad_eq {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) (v : L2Ctrl m T) :
    inner ℝ (adjCtrlGrad f₀ f T x₀ u p_T) v =
      ∫ s in (0 : ℝ)..T,
        inner ℝ (adjointSol f₀ f T x₀ u p_T s)
          (ctrlInputJac f (traj f₀ f T x₀ u s) (v s)) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [adjCtrlGrad_ae_eq hT hf x₀ u p_T] with s hs
  rw [hs, ContinuousLinearMap.adjoint_inner_left]

end JacobiansAndAdjoint

/-! ### Stability and Fréchet Differentiability of `traj` -/

section TrajectoryDifferentiability

private lemma intervalIntegral_norm_l2Ctrl_le_aux {m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : L2Ctrl m T) :
    ∫ s in (0 : ℝ)..T, ‖u s‖ ≤ Real.sqrt (max T 0) * ‖u‖ := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hle := Lp.integral_norm_le_mul_norm u
  have hpow : (volume.restrict (Icc 0 T) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (max T 0) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofNat,
      show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT, max_eq_left hT, Real.sqrt_eq_rpow]
    norm_num
  simpa only [hpow] using hle

private lemma integrableOn_controlAffine_aux {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hf : HasSmoothLinearGrowth f₀ f)
    (u : L2Ctrl m T) {x : ℝ → State d} (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun t ↦ controlAffineField f₀ f (x t) (u t)) (Icc 0 T) := by
  have h0 : IntegrableOn (fun t ↦ f₀ (x t)) (Icc 0 T) :=
    ((hf.contDiff_drift.continuous.comp_continuousOn hx).integrableOn_Icc)
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T) := ((Lp.memLp u).integrable one_le_two).norm
  have hterm : ∀ i : Fin m, IntegrableOn (fun t ↦ u t i • f i (x t)) (Icc 0 T) := fun i ↦ by
    obtain ⟨Mi, hMi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      ((hf.contDiff_ctrl i).continuous.comp_continuousOn hx)
    refine (hu_int.const_mul (max Mi 0)).mono' ?_ ?_
    · have huc : AEStronglyMeasurable (fun t ↦ u t i) (volume.restrict (Icc 0 T)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u)
      exact huc.smul (((hf.contDiff_ctrl i).continuous.comp_continuousOn hx).aestronglyMeasurable
        measurableSet_Icc)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul ((hMi t ht).trans (le_max_left _ 0)) (PiLp.norm_apply_le (u t) i)
        (abs_nonneg _) (by positivity)
  exact h0.add (integrable_finsetSum Finset.univ fun i _ ↦ hterm i)

private lemma contDiff_norm_sub_fderiv_le {d : ℕ} {g : State d → State d}
    (hg : ContDiff ℝ 1 g) {R ε : ℝ} {x y : State d}
    (hx : x ∈ Metric.closedBall (0 : State d) R)
    (hy : y ∈ Metric.closedBall (0 : State d) R)
    (hbound : ∀ z ∈ Metric.closedBall (0 : State d) R,
      ‖z - x‖ ≤ ‖y - x‖ → ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ ε) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ ε * ‖y - x‖ := by
  let L := fderiv ℝ g x
  let h : State d → State d := fun z ↦ g z - L z
  have hh_deriv : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt h (fderiv ℝ g z - L) (segment ℝ x y) z := fun z _ ↦
    ((hg.differentiable one_ne_zero z).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have hh_bound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - L‖ ≤ ε := fun z hz ↦
    hbound z ((convex_closedBall (0 : State d) R).segment_subset hx hy hz)
      (norm_sub_le_of_mem_segment hz)
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hh_deriv hh_bound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have heq : h y - h x = g y - g x - fderiv ℝ g x (y - x) := by
    dsimp only [h, L]
    rw [map_sub]
    abel
  rwa [heq] at hmv

private lemma lipschitzWith_comp_retraction_aux {d : ℕ} {g : State d → State d}
    (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzWith L (g ∘ TauCeti.radialRetraction R) := by
  have hcontOn : ContDiffOn ℝ 1 g (Metric.closedBall (0 : State d) R) := hg.contDiffOn
  obtain ⟨K, hK⟩ := hcontOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)
  exact ⟨K * 2, hK.comp_radialRetraction hR⟩

private lemma traj_stability_closedBall {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    ∃ R ≥ 0, ∃ K ≥ 0, ∀ {x₀' : State d} {u' : L2Ctrl m T},
      x₀' ∈ Metric.closedBall x₀ 1 → u' ∈ Metric.closedBall u 1 →
      (∀ s ∈ Icc 0 T, ‖traj f₀ f T x₀' u' s‖ ≤ R) ∧
      (∀ s ∈ Icc 0 T, ‖traj f₀ f T x₀' u' s - traj f₀ f T x₀ u s‖ ≤
        K * (‖x₀' - x₀‖ + ‖u' - u‖)) := by
  obtain ⟨C, hC_pos, hC₀, hCf⟩ := hf.linear_growth
  let B_u : ℝ := ‖u‖ + 1
  let B_x : ℝ := ‖x₀‖ + 1
  let A_b : ℝ := B_x + C * T + (m : ℝ) * C * Real.sqrt (max T 0) * B_u
  let R : ℝ := A_b * Real.exp (C * T + (m : ℝ) * C * Real.sqrt (max T 0) * B_u) + 1
  have hR_nn : 0 ≤ R := by positivity
  have hbound : ∀ {x₀' : State d} {u' : L2Ctrl m T},
      x₀' ∈ Metric.closedBall x₀ 1 → u' ∈ Metric.closedBall u 1 →
      ∀ s ∈ Icc 0 T, ‖traj f₀ f T x₀' u' s‖ ≤ R := by
    intro x₀' u' hx₀' hu'
    have hx₀_le : ‖x₀'‖ ≤ B_x := by
      have h1 : ‖x₀' - x₀‖ ≤ 1 := Metric.mem_closedBall.mp hx₀'
      calc ‖x₀'‖ = ‖(x₀' - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖x₀' - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ B_x := by dsimp only [B_x]; linarith
    have hu_le : ‖u'‖ ≤ B_u := by
      have h1 : ‖u' - u‖ ≤ 1 := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hu'
      calc ‖u'‖ = ‖(u' - u) + u‖ := by abel_nf
        _ ≤ ‖u' - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ B_u := by dsimp only [B_u]; linarith
    have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
    have hu'_int : IntegrableOn (fun s ↦ ‖u' s‖) (Icc 0 T) :=
      ((Lp.memLp u').integrable one_le_two).norm
    have hu'_L1 := intervalIntegral_norm_l2Ctrl_le_aux hT u'
    let k : ℝ → ℝ := fun s ↦ C * (1 + (m : ℝ) * ‖u' s‖)
    have hk_int : IntegrableOn k (Icc 0 T) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (hu'_int.const_mul (m : ℝ))).const_mul C
    have hk_nn : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ k s :=
      Eventually.of_forall fun s ↦ by positivity
    have hint_k_le : ∀ t ∈ Icc 0 T,
        ∫ s in (0 : ℝ)..t, k s ≤ C * T + (m : ℝ) * C * Real.sqrt (max T 0) * B_u := by
      intro t ht
      have hk_ii_T : IntervalIntegrable k volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hk_int
      have hmono : ∫ s in (0 : ℝ)..t, k s ≤ ∫ s in (0 : ℝ)..T, k s :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun s ↦ by positivity) hk_ii_T
      have hT_eq : ∫ s in (0 : ℝ)..T, k s =
          C * T + (m : ℝ) * C * ∫ s in (0 : ℝ)..T, ‖u' s‖ := by
        have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 T := intervalIntegrable_const
        have h2 : IntervalIntegrable (fun s ↦ (m : ℝ) * ‖u' s‖) volume 0 T :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu'_int).const_mul _
        simp only [k, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        ring
      calc ∫ s in (0 : ℝ)..t, k s ≤ ∫ s in (0 : ℝ)..T, k s := hmono
        _ = C * T + (m : ℝ) * C * ∫ s in (0 : ℝ)..T, ‖u' s‖ := hT_eq
        _ ≤ C * T + (m : ℝ) * C * (Real.sqrt (max T 0) * ‖u'‖) := by gcongr
        _ = C * T + (m : ℝ) * C * Real.sqrt (max T 0) * ‖u'‖ := by ring
        _ ≤ C * T + (m : ℝ) * C * Real.sqrt (max T 0) * B_u := by gcongr
    have hx_cont := traj_continuousOn hT hf x₀' u'
    have hgr_le : ∀ t ∈ Icc 0 T,
        ‖traj f₀ f T x₀' u' t‖ ≤
          A_b + ∫ s in (0 : ℝ)..t, k s * ‖traj f₀ f T x₀' u' s‖ := by
      intro t ht
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have h_k_ii : IntervalIntegrable k volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hk_int.mono_set hsub)
      have h_kx_ii : IntervalIntegrable (fun s ↦ k s * ‖traj f₀ f T x₀' u' s‖) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
        refine ((hk_int.mono_set hsub).mul_const (max M 0)).mono'
          (((hk_int.mono_set hsub).aestronglyMeasurable).mul
            ((hx_cont.mono hsub).norm.aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_norm]
        exact mul_le_mul_of_nonneg_left ((hM s (hsub hs)).trans (le_max_left M 0)) (by positivity)
      have hpt : ∀ᵐ s, s ∈ Ioc 0 t →
          ‖controlAffineField f₀ f (traj f₀ f T x₀' u' s) (u' s)‖ ≤
            k s + k s * ‖traj f₀ f T x₀' u' s‖ := by
        refine Eventually.of_forall fun s _ ↦ ?_
        have hf₀_b : ‖f₀ (traj f₀ f T x₀' u' s)‖ ≤ C * (1 + ‖traj f₀ f T x₀' u' s‖) :=
          hC₀ (traj f₀ f T x₀' u' s)
        have hsum_b : ‖∑ i : Fin m, u' s i • f i (traj f₀ f T x₀' u' s)‖ ≤
            (m : ℝ) * C * ‖u' s‖ * (1 + ‖traj f₀ f T x₀' u' s‖) := by
          calc ‖∑ i : Fin m, u' s i • f i (traj f₀ f T x₀' u' s)‖
            _ ≤ ∑ i : Fin m, ‖u' s i • f i (traj f₀ f T x₀' u' s)‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin m, (C * ‖u' s‖ * (1 + ‖traj f₀ f T x₀' u' s‖)) :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs]
                  calc |u' s i| * ‖f i (traj f₀ f T x₀' u' s)‖
                    _ ≤ ‖u' s‖ * (C * (1 + ‖traj f₀ f T x₀' u' s‖)) :=
                        mul_le_mul (PiLp.norm_apply_le (u' s) i)
                          (hCf i (traj f₀ f T x₀' u' s)) (norm_nonneg _) (norm_nonneg _)
                    _ = C * ‖u' s‖ * (1 + ‖traj f₀ f T x₀' u' s‖) := by ring
            _ = (m : ℝ) * C * ‖u' s‖ * (1 + ‖traj f₀ f T x₀' u' s‖) := by simp [mul_assoc]
        calc ‖controlAffineField f₀ f (traj f₀ f T x₀' u' s) (u' s)‖
          _ = ‖f₀ (traj f₀ f T x₀' u' s) +
                ∑ i : Fin m, u' s i • f i (traj f₀ f T x₀' u' s)‖ := by
              rw [controlAffineField_def]
          _ ≤ ‖f₀ (traj f₀ f T x₀' u' s)‖ +
                ‖∑ i : Fin m, u' s i • f i (traj f₀ f T x₀' u' s)‖ := norm_add_le _ _
          _ ≤ C * (1 + ‖traj f₀ f T x₀' u' s‖) +
                (m : ℝ) * C * ‖u' s‖ * (1 + ‖traj f₀ f T x₀' u' s‖) := add_le_add hf₀_b hsum_b
          _ = k s + k s * ‖traj f₀ f T x₀' u' s‖ := by dsimp only [k]; ring
      calc ‖traj f₀ f T x₀' u' t‖
        _ = ‖x₀' + ∫ s in (0 : ℝ)..t,
              controlAffineField f₀ f (traj f₀ f T x₀' u' s) (u' s)‖ := by
            rw [traj_eq_integral hT hf x₀' u' t ht]
        _ ≤ ‖x₀'‖ + ‖∫ s in (0 : ℝ)..t,
              controlAffineField f₀ f (traj f₀ f T x₀' u' s) (u' s)‖ := norm_add_le _ _
        _ ≤ ‖x₀'‖ + ∫ s in (0 : ℝ)..t, (k s + k s * ‖traj f₀ f T x₀' u' s‖) := by
            gcongr
            exact intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt (h_k_ii.add h_kx_ii)
        _ = ‖x₀'‖ + (∫ s in (0 : ℝ)..t, k s) +
              ∫ s in (0 : ℝ)..t, k s * ‖traj f₀ f T x₀' u' s‖ := by
            rw [intervalIntegral.integral_add h_k_ii h_kx_ii]; ring
        _ ≤ A_b + ∫ s in (0 : ℝ)..t, k s * ‖traj f₀ f T x₀' u' s‖ := by
            have hk_t := hint_k_le t ht; dsimp only [A_b]; linarith [hx₀_le, hk_t]
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hx_cont.norm hk_int hk_nn hgr_le
    intro s hs
    have hs1 := (hres s hs).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hint_k_le s hs)) (by positivity))
    exact hs1.trans (le_add_of_nonneg_right zero_le_one)
  let π : State d → State d := TauCeti.radialRetraction R
  obtain ⟨L₀, hL₀⟩ := lipschitzWith_comp_retraction_aux hf.contDiff_drift hR_nn
  choose Lf hLf using fun i : Fin m ↦ lipschitzWith_comp_retraction_aux (hf.contDiff_ctrl i) hR_nn
  choose Mf hMf using fun i : Fin m ↦
    (isCompact_closedBall (0 : State d) R).exists_bound_of_continuousOn
      ((hf.contDiff_ctrl i).continuous.continuousOn)
  let Msum : ℝ := ∑ i : Fin m, max (Mf i) 0
  let Lsum : ℝ := ∑ i : Fin m, (Lf i : ℝ)
  let E_b : ℝ := (L₀ : ℝ) * T + Lsum * Real.sqrt (max T 0) * (‖u‖ + 1)
  let K : ℝ := max 1 (Msum * Real.sqrt (max T 0)) * Real.exp E_b
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨R, hR_nn, K, hK_nn, fun {x₀'} {u'} hx₀' hu' ↦ ⟨hbound hx₀' hu', fun t ht ↦ ?_⟩⟩
  let x' := traj f₀ f T x₀' u'
  let x := traj f₀ f T x₀ u
  have hx'_b : ∀ s ∈ Icc 0 T, ‖x' s‖ ≤ R := hbound hx₀' hu'
  have hx_b : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ R :=
    hbound (Metric.mem_closedBall_self zero_le_one) (Metric.mem_closedBall_self zero_le_one)
  let f₀_cut : State d → State d := f₀ ∘ π
  let f_cut : Fin m → State d → State d := fun i ↦ f i ∘ π
  let F_cut : ℝ → State d → State d := fun s z ↦ controlAffineField f₀_cut f_cut z (u' s)
  let k' : ℝ → ℝ := fun s ↦ (L₀ : ℝ) + ∑ i : Fin m, |u' s i| * (Lf i : ℝ)
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hu'_int : IntegrableOn (fun s ↦ ‖u' s‖) (Icc 0 T) :=
    ((Lp.memLp u').integrable one_le_two).norm
  have hF_lip : ODE.IsCaratheodoryLipschitzOn F_cut 0 T k' := by
    refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
    · refine (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (integrable_finsetSum _ fun i _ ↦ ?_)
      refine (hu'_int.mul_const (Lf i : ℝ)).mono'
        (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u')).norm.mul_const _) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _),
        abs_of_nonneg (Lf i).coe_nonneg]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u' s) i) (Lf i).coe_nonneg
    · exact Eventually.of_forall fun s ↦ add_nonneg L₀.coe_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Lf i).coe_nonneg)
    · intro z
      refine aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_)
      have hcoord : AEStronglyMeasurable (fun s ↦ u' s i) (volume.restrict (Icc 0 T)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u')
      exact hcoord.smul aestronglyMeasurable_const
    · have h0_int : IntegrableOn (fun _ : ℝ ↦ ‖f₀_cut 0‖) (Icc 0 T) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hsum_int : IntegrableOn (fun s ↦ ∑ i : Fin m, ‖u' s‖ * ‖f_cut i 0‖) (Icc 0 T) :=
        integrable_finsetSum Finset.univ fun i _ ↦ hu'_int.mul_const ‖f_cut i 0‖
      refine (h0_int.add hsum_int).mono' ?_ ?_
      · refine aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_)
        have hcoord : AEStronglyMeasurable (fun s ↦ u' s i) (volume.restrict (Icc 0 T)) :=
          (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable u')
        exact hcoord.smul aestronglyMeasurable_const
      · filter_upwards with s
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u' s) i) (norm_nonneg _)
    · refine Eventually.of_forall fun s z y ↦ ?_
      dsimp only [F_cut]
      rw [controlAffineField_def, controlAffineField_def]
      have h0 : ‖f₀_cut z - f₀_cut y‖ ≤ (L₀ : ℝ) * ‖z - y‖ := by
        simpa only [dist_eq_norm] using hL₀.dist_le_mul z y
      have hsum : ‖∑ i : Fin m, u' s i • f_cut i z - ∑ i : Fin m, u' s i • f_cut i y‖ ≤
          (∑ i : Fin m, |u' s i| * (Lf i : ℝ)) * ‖z - y‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm] using (hLf i).dist_le_mul z y) (abs_nonneg _)
      calc ‖(f₀_cut z + ∑ i : Fin m, u' s i • f_cut i z) -
            (f₀_cut y + ∑ i : Fin m, u' s i • f_cut i y)‖
        _ = ‖(f₀_cut z - f₀_cut y) +
              (∑ i : Fin m, u' s i • f_cut i z - ∑ i : Fin m, u' s i • f_cut i y)‖ := by abel_nf
        _ ≤ ‖f₀_cut z - f₀_cut y‖ +
              ‖∑ i : Fin m, u' s i • f_cut i z - ∑ i : Fin m, u' s i • f_cut i y‖ :=
            norm_add_le _ _
        _ ≤ (L₀ : ℝ) * ‖z - y‖ + (∑ i : Fin m, |u' s i| * (Lf i : ℝ)) * ‖z - y‖ :=
            add_le_add h0 hsum
        _ = k' s * ‖z - y‖ := by dsimp only [k']; ring
  let G₂ : ℝ → State d → State d := fun s z ↦ controlAffineField f₀ f z (u s)
  have hg₂_int : IntegrableOn (fun s ↦ G₂ s (x s)) (Icc 0 T) :=
    integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀ u)
  have hx'_eq : ∀ r ∈ Icc 0 T, traj f₀ f T x₀' u' r =
      traj f₀ f T x₀' u' 0 + ∫ s in (0 : ℝ)..r, F_cut s (traj f₀ f T x₀' u' s) := by
    intro r hr
    rw [traj_initial hT hf x₀' u', traj_eq_integral hT hf x₀' u' r hr]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc 0 T := Icc_subset_Icc_right hr.2 (uIcc_of_le hr.1 ▸ hs)
    have hpi : π (x' s) = x' s := TauCeti.radialRetraction_of_norm_le (hx'_b s hs_Icc)
    simp only [F_cut, f₀_cut, f_cut, controlAffineField_def, Function.comp_apply, x', hpi]
  have hx_eq : ∀ r ∈ Icc 0 T, traj f₀ f T x₀ u r =
      traj f₀ f T x₀ u 0 + ∫ s in (0 : ℝ)..r, G₂ s (traj f₀ f T x₀ u s) := by
    intro r hr
    rw [traj_initial hT hf x₀ u]
    exact traj_eq_integral hT hf x₀ u r hr
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hF_lip
    (traj_continuousOn hT hf x₀' u') (traj_continuousOn hT hf x₀ u) hg₂_int hx'_eq hx_eq t ht
  rw [traj_initial hT hf x₀' u', traj_initial hT hf x₀ u] at hgr
  change ‖x' t - x t‖ ≤ (‖x₀' - x₀‖ + ∫ s in (0 : ℝ)..t, ‖F_cut s (x s) - G₂ s (x s)‖) *
      Real.exp (∫ s in (0 : ℝ)..t, k' s) at hgr
  have hint_k_le : ∫ s in (0 : ℝ)..t, k' s ≤ E_b := by
    have hk_ii_T : IntervalIntegrable k' volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hF_lip.2.1
    have hmono : ∫ s in (0 : ℝ)..t, k' s ≤ ∫ s in (0 : ℝ)..T, k' s :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun s ↦ add_nonneg L₀.coe_nonneg
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Lf i).coe_nonneg)) hk_ii_T
    have hk_le_pt : ∀ s : ℝ, k' s ≤ (L₀ : ℝ) + Lsum * ‖u' s‖ := fun s ↦ by
      refine add_le_add le_rfl ?_
      calc ∑ i : Fin m, |u' s i| * (Lf i : ℝ)
        _ ≤ ∑ i : Fin m, ‖u' s‖ * (Lf i : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u' s) i) (Lf i).coe_nonneg
        _ = Lsum * ‖u' s‖ := by rw [← Finset.mul_sum, mul_comm]
    have hbound_ii : IntervalIntegrable (fun s ↦ (L₀ : ℝ) + Lsum * ‖u' s‖) volume 0 T :=
      intervalIntegrable_const.add
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu'_int).const_mul Lsum)
    have hT_le : ∫ s in (0 : ℝ)..T, k' s ≤ ∫ s in (0 : ℝ)..T, ((L₀ : ℝ) + Lsum * ‖u' s‖) :=
      intervalIntegral.integral_mono_on hT hk_ii_T hbound_ii fun s _ ↦ hk_le_pt s
    have hu'_norm_le : ‖u'‖ ≤ ‖u‖ + 1 := by
      have h1 : ‖u' - u‖ ≤ 1 := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hu'
      calc ‖u'‖ = ‖(u' - u) + u‖ := by abel_nf
        _ ≤ ‖u' - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ ‖u‖ + 1 := by linarith
    have hT_eq : ∫ s in (0 : ℝ)..T, ((L₀ : ℝ) + Lsum * ‖u' s‖) =
        (L₀ : ℝ) * T + Lsum * ∫ s in (0 : ℝ)..T, ‖u' s‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu'_int).const_mul Lsum),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T _,
        intervalIntegral.integral_const_mul]
    have hL1 := intervalIntegral_norm_l2Ctrl_le_aux hT u'
    have hLsum_nn : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ (Lf i).coe_nonneg
    calc ∫ s in (0 : ℝ)..t, k' s ≤ ∫ s in (0 : ℝ)..T, k' s := hmono
      _ ≤ (L₀ : ℝ) * T + Lsum * ∫ s in (0 : ℝ)..T, ‖u' s‖ := hT_le.trans_eq hT_eq
      _ ≤ (L₀ : ℝ) * T + Lsum * (Real.sqrt (max T 0) * ‖u'‖) := by gcongr
      _ ≤ E_b := by
          dsimp only [E_b]
          have hsq_nn : 0 ≤ Lsum * Real.sqrt (max T 0) := by positivity
          nlinarith
  have hint_diff_le : ∫ s in (0 : ℝ)..t, ‖F_cut s (x s) - G₂ s (x s)‖ ≤
      Msum * Real.sqrt (max T 0) * ‖u' - u‖ := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hdiff_intOn : IntegrableOn (fun s ↦ ‖F_cut s (x s) - G₂ s (x s)‖) (Icc 0 T) :=
      ((hF_lip.integrableOn_comp (traj_continuousOn hT hf x₀ u)).sub hg₂_int).norm
    have hdiff_ii : IntervalIntegrable (fun s ↦ ‖F_cut s (x s) - G₂ s (x s)‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hdiff_intOn.mono_set hsub)
    have hw_int : IntegrableOn (fun s ↦ ‖(u' - u) s‖) (Icc 0 T) :=
      ((Lp.memLp (u' - u)).integrable one_le_two).norm
    have hbound_ii : IntervalIntegrable (fun s ↦ Msum * ‖(u' - u) s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hw_int.mono_set hsub).const_mul Msum)
    have hae_pt : (fun s ↦ ‖F_cut s (x s) - G₂ s (x s)‖) ≤ᵐ[volume.restrict (Icc 0 t)]
        fun s ↦ Msum * ‖(u' - u) s‖ := by
      have hae_sub : ∀ᵐ s ∂volume.restrict (Icc 0 T), (u' - u) s = u' s - u s :=
        Lp.coeFn_sub u' u
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae_sub,
        ae_restrict_mem measurableSet_Icc] with s hws hs_t
      have hs_Icc : s ∈ Icc 0 T := hsub hs_t
      have hpi : π (x s) = x s := TauCeti.radialRetraction_of_norm_le (hx_b s hs_Icc)
      have heq_f : F_cut s (x s) - G₂ s (x s) = ctrlInputJac f (x s) (u' s - u s) := by
        have hF : F_cut s (x s) = controlAffineField f₀ f (x s) (u' s) := by
          simp only [F_cut, f₀_cut, f_cut, controlAffineField_def, Function.comp_apply, hpi]
        rw [hF]
        exact controlAffineField_sub_ctrl f₀ f (x s) (u' s) (u s)
      rw [heq_f, ctrlInputJac_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖(u' s - u s) i • f i (x s)‖
        _ ≤ ∑ i : Fin m, ‖(u' - u) s‖ * max (Mf i) 0 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, ← hws]
            exact mul_le_mul (PiLp.norm_apply_le ((u' - u) s) i)
              ((hMf i (x s) (Metric.mem_closedBall.mpr
                (by simpa [dist_zero_right] using hx_b s hs_Icc))).trans (le_max_left _ 0))
              (norm_nonneg _) (norm_nonneg _)
        _ = Msum * ‖(u' - u) s‖ := by rw [← Finset.mul_sum, mul_comm]
    have hmono_int := intervalIntegral.integral_mono_ae_restrict ht.1 hdiff_ii hbound_ii hae_pt
    have hw_ii_T : IntervalIntegrable (fun s ↦ ‖(u' - u) s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hw_int
    have hmono_tT : ∫ s in (0 : ℝ)..t, ‖(u' - u) s‖ ≤ ∫ s in (0 : ℝ)..T, ‖(u' - u) s‖ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hw_ii_T
    have hMsum_nn : 0 ≤ Msum := Finset.sum_nonneg fun i _ ↦ le_max_right _ 0
    calc ∫ s in (0 : ℝ)..t, ‖F_cut s (x s) - G₂ s (x s)‖
      _ ≤ ∫ s in (0 : ℝ)..t, Msum * ‖(u' - u) s‖ := hmono_int
      _ = Msum * ∫ s in (0 : ℝ)..t, ‖(u' - u) s‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ Msum * ∫ s in (0 : ℝ)..T, ‖(u' - u) s‖ :=
          mul_le_mul_of_nonneg_left hmono_tT hMsum_nn
      _ ≤ Msum * (Real.sqrt (max T 0) * ‖u' - u‖) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_norm_l2Ctrl_le_aux hT (u' - u)) hMsum_nn
      _ = Msum * Real.sqrt (max T 0) * ‖u' - u‖ := by ring
  have hpre_le : ‖x₀' - x₀‖ + ∫ s in (0 : ℝ)..t, ‖F_cut s (x s) - G₂ s (x s)‖ ≤
      max 1 (Msum * Real.sqrt (max T 0)) * (‖x₀' - x₀‖ + ‖u' - u‖) := by
    have h1 : 1 ≤ max 1 (Msum * Real.sqrt (max T 0)) := le_max_left _ _
    have h2 : Msum * Real.sqrt (max T 0) ≤ max 1 (Msum * Real.sqrt (max T 0)) := le_max_right _ _
    calc ‖x₀' - x₀‖ + ∫ s in (0 : ℝ)..t, ‖F_cut s (x s) - G₂ s (x s)‖
      _ ≤ ‖x₀' - x₀‖ + Msum * Real.sqrt (max T 0) * ‖u' - u‖ := by gcongr
      _ ≤ max 1 (Msum * Real.sqrt (max T 0)) * ‖x₀' - x₀‖ +
            max 1 (Msum * Real.sqrt (max T 0)) * ‖u' - u‖ :=
          add_le_add (le_mul_of_one_le_left (norm_nonneg _) h1)
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ = max 1 (Msum * Real.sqrt (max T 0)) * (‖x₀' - x₀‖ + ‖u' - u‖) := by ring
  calc ‖x' t - x t‖
    _ ≤ (‖x₀' - x₀‖ + ∫ s in (0 : ℝ)..t, ‖F_cut s (x s) - G₂ s (x s)‖) *
          Real.exp (∫ s in (0 : ℝ)..t, k' s) := hgr
    _ ≤ (max 1 (Msum * Real.sqrt (max T 0)) * (‖x₀' - x₀‖ + ‖u' - u‖)) * Real.exp E_b := by
        refine mul_le_mul hpre_le (Real.exp_le_exp.mpr hint_k_le) (by positivity) (by positivity)
    _ = K * (‖x₀' - x₀‖ + ‖u' - u‖) := by dsimp only [K]; ring

private lemma exists_delta_fderiv_uniform {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} (hf : HasSmoothLinearGrowth f₀ f)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z₁ ∈ Metric.closedBall (0 : State d) R,
      ∀ z₂ ∈ Metric.closedBall (0 : State d) R, ‖z₁ - z₂‖ < δ →
      ‖fderiv ℝ f₀ z₁ - fderiv ℝ f₀ z₂‖ ≤ ε ∧
        ∀ i : Fin m, ‖fderiv ℝ (f i) z₁ - fderiv ℝ (f i) z₂‖ ≤ ε := by
  have huc₀ : UniformContinuousOn (fderiv ℝ f₀) (Metric.closedBall (0 : State d) R) :=
    (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
      (hf.contDiff_drift.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc₀ ε hε
  have huc_f : ∀ i : Fin m, ∃ δ > 0, ∀ z₁ ∈ Metric.closedBall (0 : State d) R,
      ∀ z₂ ∈ Metric.closedBall (0 : State d) R,
      dist z₁ z₂ < δ → dist (fderiv ℝ (f i) z₁) (fderiv ℝ (f i) z₂) < ε := fun i ↦
    Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
        ((hf.contDiff_ctrl i).continuous_fderiv one_ne_zero).continuousOn) ε hε
  choose δf hδf_pos hδf using huc_f
  let δ : ℝ := Finset.univ.fold min δ₀ δf
  have hδ_pos : 0 < δ := by
    have haux : ∀ s : Finset (Fin m), 0 < s.fold min δ₀ δf := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hδ₀_pos
      | @insert i s hi ih =>
        rw [Finset.fold_insert hi]
        exact lt_min (hδf_pos i) ih
    exact haux Finset.univ
  have hδ_le₀ : δ ≤ δ₀ := by
    have haux : ∀ s : Finset (Fin m), s.fold min δ₀ δf ≤ δ₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.fold_insert hi]
        exact (min_le_right _ _).trans ih
    exact haux Finset.univ
  have hδ_le_i : ∀ i : Fin m, δ ≤ δf i := by
    intro i
    have haux : ∀ s : Finset (Fin m), i ∈ s → s.fold min δ₀ δf ≤ δf i := by
      intro s his
      induction s using Finset.induction_on with
      | empty => simp at his
      | @insert j s hj ih =>
        rw [Finset.fold_insert hj]
        rcases Finset.mem_insert.mp his with rfl | his'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih his')
    exact haux Finset.univ (Finset.mem_univ i)
  refine ⟨δ, hδ_pos, fun z₁ hz₁ z₂ hz₂ hdist ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · rw [← dist_eq_norm]
    exact (hδ₀ z₁ hz₁ z₂ hz₂ (by simpa only [dist_eq_norm] using hdist.trans_le hδ_le₀)).le
  · rw [← dist_eq_norm]
    exact (hδf i z₁ hz₁ z₂ hz₂
      (by simpa only [dist_eq_norm] using hdist.trans_le (hδ_le_i i))).le

/-- Fréchet differentiability of `x₀' ↦ inner ℝ p_T (traj f₀ f T x₀' u T)` with derivative
`innerSL ℝ (adjointSol f₀ f T x₀ u p_T 0)`. -/
theorem hasFDerivAt_inner_traj_initial {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    HasFDerivAt (fun x₀' ↦ inner ℝ p_T (traj f₀ f T x₀' u T))
      (innerSL ℝ (adjointSol f₀ f T x₀ u p_T 0)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨R, _, K, hK_nn, hstab⟩ := traj_stability_closedBall hT hf x₀ u
  let x := traj f₀ f T x₀ u
  let p := adjointSol f₀ f T x₀ u p_T
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (adjointSol_continuousOn hT hf x₀ u p_T)
  let Pbound : ℝ := max Mp 0
  let Ubound : ℝ := T + (m : ℝ) * Real.sqrt (max T 0) * ‖u‖
  let Cscale : ℝ := Pbound * (Ubound + 1) * (K + 1) + 1
  have hCscale_pos : 0 < Cscale := by positivity
  let ε₁ : ℝ := ε / Cscale
  have hε₁_pos : 0 < ε₁ := div_pos hε hCscale_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_fderiv_uniform hf R hε₁_pos
  let δ : ℝ := min 1 (δ₁ / (K + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hδ₁_pos (by positivity))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {h} hh_dist ↦ ?_⟩
  let x₀' := x₀ + h
  have hx₀'_sub : x₀' - x₀ = h := by dsimp only [x₀']; abel
  have hh_norm : ‖h‖ < δ := by simpa only [dist_zero_right] using hh_dist
  have hx₀'_ball : x₀' ∈ Metric.closedBall x₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, hx₀'_sub]
    exact hh_norm.le.trans (min_le_left _ _)
  have hu_ball : u ∈ Metric.closedBall u 1 := Metric.mem_closedBall_self zero_le_one
  have hstab' := hstab hx₀'_ball hu_ball
  have hx_b : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ R :=
    (hstab (Metric.mem_closedBall_self zero_le_one) hu_ball).1
  let x' := traj f₀ f T x₀' u
  let y : ℝ → State d := fun s ↦ x' s - x s
  let A : ℝ → State d →L[ℝ] State d := fun s ↦ stateJacobian f₀ f (x s) (u s)
  let r : ℝ → State d := fun s ↦
    controlAffineField f₀ f (x' s) (u s) - controlAffineField f₀ f (x s) (u s) - A s (y s)
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_stateJacobian_traj hT hf x₀ u
  have hA_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc 0 T) :=
    integrableOn_norm_stateJacobian_traj hT hf x₀ u
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (traj_continuousOn hT hf x₀' u).sub (traj_continuousOn hT hf x₀ u)
  have hr_int : IntegrableOn r (Icc 0 T) := by
    have hF' := integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀' u)
    have hF := integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀ u)
    have hAy : IntegrableOn (fun s ↦ A s (y s)) (Icc 0 T) := by
      have hlin := ODE.isCaratheodoryLipschitzOn_linear (g := 0) hT hA_meas hA_int
        integrableOn_zero
      simpa only [Pi.zero_apply, add_zero] using hlin.integrableOn_comp hy_cont
    exact (hF'.sub hF).sub hAy
  have hy_sol : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, (A s (y s) + r s) := by
    intro t ht
    have hF'_ii : IntervalIntegrable
        (fun s ↦ controlAffineField f₀ f (x' s) (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀' u)).mono_set
          (Icc_subset_Icc_right ht.2))
    have hF_ii : IntervalIntegrable
        (fun s ↦ controlAffineField f₀ f (x s) (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀ u)).mono_set
          (Icc_subset_Icc_right ht.2))
    have hsub : ∀ s, A s (y s) + r s =
        controlAffineField f₀ f (x' s) (u s) - controlAffineField f₀ f (x s) (u s) :=
      fun s ↦ by dsimp only [r]; abel
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub hF'_ii hF_ii]
    dsimp only [y, x', x]
    rw [traj_eq_integral hT hf x₀' u t ht, traj_eq_integral hT hf x₀ u t ht,
      traj_initial hT hf x₀' u, traj_initial hT hf x₀ u]
    abel
  have hp_sol : ∀ t ∈ Icc 0 T, p t = p T + ∫ s in t..T, ((A s).adjoint (p s) + 0) := by
    intro t ht
    dsimp only [p]
    rw [adjointSol_terminal hT hf x₀ u p_T]
    simpa only [add_zero] using adjointSol_eq_add_intervalIntegral hT hf x₀ u p_T t ht
  have hdual := ODE.inner_adjoint_sub_eq_integral hT hA_meas hA_int hr_int integrableOn_zero
    hy_cont (adjointSol_continuousOn hT hf x₀ u p_T) hy_sol hp_sol
  have h_err_eq : inner ℝ p_T (traj f₀ f T x₀' u T) - inner ℝ p_T (traj f₀ f T x₀ u T) -
      innerSL ℝ (p 0) h = ∫ s in (0 : ℝ)..T, inner ℝ (p s) (r s) := by
    have h0 : y 0 = h := by
      dsimp only [y, x', x]
      rw [traj_initial hT hf x₀' u, traj_initial hT hf x₀ u, hx₀'_sub]
    have hT' : p T = p_T := adjointSol_terminal hT hf x₀ u p_T
    change inner ℝ (p T) (y T) - inner ℝ (p 0) (y 0) = _ at hdual
    rw [h0, hT'] at hdual
    have hsub_inner : inner ℝ p_T (y T) =
        inner ℝ p_T (traj f₀ f T x₀' u T) - inner ℝ p_T (traj f₀ f T x₀ u T) :=
      inner_sub_right p_T (x' T) (x T)
    rw [innerSL_apply_apply]
    simpa only [inner_zero_left, sub_zero, hsub_inner] using hdual
  have hr_pt : ∀ s ∈ Icc 0 T, ‖r s‖ ≤ (1 + ∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by
    intro s hs
    have hx's : x' s ∈ Metric.closedBall (0 : State d) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hstab'.1 s hs
    have hxs : x s ∈ Metric.closedBall (0 : State d) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx_b s hs
    have hdiff_s : ‖x' s - x s‖ ≤ K * ‖h‖ := by
      simpa only [hx₀'_sub, sub_self, norm_zero, add_zero] using hstab'.2 s hs
    have hdiff_lt : ‖x' s - x s‖ < δ₁ := by
      have hdist_lt : ‖h‖ < δ₁ / (K + 1) := hh_norm.trans_le (min_le_right _ _)
      calc ‖x' s - x s‖ ≤ K * ‖h‖ := hdiff_s
        _ < (K + 1) * (δ₁ / (K + 1)) := by
            have hK1 : 0 < K + 1 := by positivity
            rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
            · rw [← h0, mul_zero]; positivity
            · exact mul_lt_mul' (by linarith) hdist_lt (norm_nonneg _) hK1
        _ = δ₁ := mul_div_cancel₀ δ₁ (by positivity)
    have h0_est : ‖f₀ (x' s) - f₀ (x s) - fderiv ℝ f₀ (x s) (x' s - x s)‖ ≤
        ε₁ * (K * ‖h‖) := by
      refine (contDiff_norm_sub_fderiv_le hf.contDiff_drift hxs hx's
        (fun z hz hzx ↦ (hδ₁ z hz (x s) hxs (hzx.trans_lt hdiff_lt)).1)).trans ?_
      exact mul_le_mul_of_nonneg_left hdiff_s hε₁_pos.le
    have hi_est : ∀ i : Fin m, ‖f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (x' s - x s)‖ ≤
        ε₁ * (K * ‖h‖) := fun i ↦ by
      refine (contDiff_norm_sub_fderiv_le (hf.contDiff_ctrl i) hxs hx's
        (fun z hz hzx ↦ (hδ₁ z hz (x s) hxs (hzx.trans_lt hdiff_lt)).2 i)).trans ?_
      exact mul_le_mul_of_nonneg_left hdiff_s hε₁_pos.le
    have hr_decomp : r s =
        (f₀ (x' s) - f₀ (x s) - fderiv ℝ f₀ (x s) (y s)) +
          ∑ i : Fin m, (u s) i • (f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (y s)) := by
      dsimp only [r, A, controlAffineField_def]
      rw [stateJacobian_eq_add_sum hf (x s) (u s)]
      simp only [add_apply, sum_apply, smul_apply, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hr_decomp]
    refine (norm_add_le _ _).trans ?_
    have hsum_le : ‖∑ i : Fin m, (u s) i •
          (f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (y s))‖ ≤
        (∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hi_est i) (abs_nonneg _)
    calc ‖f₀ (x' s) - f₀ (x s) - fderiv ℝ f₀ (x s) (y s)‖ +
          ‖∑ i : Fin m, (u s) i • (f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (y s))‖
      _ ≤ ε₁ * K * ‖h‖ + (∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by
          gcongr
          simpa only [mul_assoc] using h0_est
      _ = (1 + ∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by ring
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T) := ((Lp.memLp u).integrable one_le_two).norm
  have hmaj_ii : IntervalIntegrable
      (fun s ↦ Pbound * ((1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖))) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (hu_int.const_mul (m : ℝ))).mul_const _ |>.const_mul Pbound)
  have h_inner_intOn : IntegrableOn (fun s ↦ inner ℝ (p s) (r s)) (Icc 0 T) := by
    refine (hr_int.norm.const_mul Pbound).mono' ?_ ?_
    · exact ((adjointSol_continuousOn hT hf x₀ u p_T).aestronglyMeasurable measurableSet_Icc).inner
        hr_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (p s) (r s)).trans
        (mul_le_mul_of_nonneg_right ((hMp s hs).trans (le_max_left _ 0)) (norm_nonneg _))
  have h_inner_ii : IntervalIntegrable (fun s ↦ ‖inner ℝ (p s) (r s)‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr h_inner_intOn.norm
  have h_int_bound : ‖∫ s in (0 : ℝ)..T, inner ℝ (p s) (r s)‖ ≤
      ∫ s in (0 : ℝ)..T, Pbound * ((1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
    refine intervalIntegral.integral_mono_on hT h_inner_ii hmaj_ii fun s hs ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm (p s) (r s)).trans ?_
    refine mul_le_mul ((hMp s hs).trans (le_max_left _ 0)) ?_ (norm_nonneg _) (by positivity)
    refine (hr_pt s hs).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    gcongr
    calc ∑ i : Fin m, |(u s) i|
      _ ≤ ∑ _i : Fin m, ‖u s‖ := Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le (u s) i
      _ = (m : ℝ) * ‖u s‖ := by simp
  have hmaj_eval :
      ∫ s in (0 : ℝ)..T, Pbound * ((1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖)) ≤ ε * ‖h‖ := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 T := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s ↦ (m : ℝ) * ‖u s‖) volume 0 T :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int).const_mul (m : ℝ)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one, intervalIntegral.integral_const_mul]
    have hU : T + (m : ℝ) * ∫ s in (0 : ℝ)..T, ‖u s‖ ≤ Ubound := by
      dsimp only [Ubound]
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [intervalIntegral_norm_l2Ctrl_le_aux hT u]
    have h_scale : Pbound * (Ubound * (ε₁ * K)) ≤ ε := by
      dsimp only [ε₁]
      have h_num : Pbound * Ubound * K ≤ Cscale := by
        dsimp only [Cscale]
        have hP : 0 ≤ Pbound := le_max_right _ _
        have hU0 : 0 ≤ Ubound := by dsimp only [Ubound]; positivity
        nlinarith
      calc Pbound * (Ubound * ((ε / Cscale) * K))
        _ = ε * (Pbound * Ubound * K / Cscale) := by ring
        _ ≤ ε * 1 := by
            gcongr
            exact (div_le_one hCscale_pos).mpr h_num
        _ = ε := mul_one _
    calc Pbound * ((T + (m : ℝ) * ∫ s in (0 : ℝ)..T, ‖u s‖) * (ε₁ * K * ‖h‖))
      _ ≤ Pbound * (Ubound * (ε₁ * K * ‖h‖)) := by gcongr
      _ = Pbound * (Ubound * (ε₁ * K)) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := by gcongr
  change ‖inner ℝ p_T (traj f₀ f T x₀' u T) - inner ℝ p_T (traj f₀ f T x₀ u T) -
      innerSL ℝ (p 0) h‖ ≤ ε * ‖h‖
  rw [h_err_eq]
  exact h_int_bound.trans hmaj_eval

/-- Exact Banach Fréchet derivative of the terminal state map `x₀' ↦ traj f₀ f T x₀' u T` via the
orthonormal basis adjoint trajectories `adjointSol f₀ f T x₀ u (e_j)`. -/
theorem hasFDerivAt_traj_initial {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    HasFDerivAt (fun x₀' ↦ traj f₀ f T x₀' u T)
      (∑ j : Fin d,
        (innerSL ℝ (adjointSol f₀ f T x₀ u (EuclideanSpace.basisFun (Fin d) ℝ j) 0)).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ j)) x₀ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcomp : (fun x₀' ↦ traj f₀ f T x₀' u T) =
      fun x₀' ↦ ∑ j : Fin d, inner ℝ (b j) (traj f₀ f T x₀' u T) • b j := by
    ext1 x₀'
    exact (b.sum_repr' (traj f₀ f T x₀' u T)).symm
  rw [hcomp]
  exact HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasFDerivAt_inner_traj_initial hT hf x₀ u (b j)).smul_const (b j)

theorem inner_fderiv_traj_initial {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T δx₀ : State d) :
    inner ℝ p_T (fderiv ℝ (fun x₀' ↦ traj f₀ f T x₀' u T) x₀ δx₀) =
      inner ℝ (adjointSol f₀ f T x₀ u p_T 0) δx₀ := by
  have h1 := ((innerSL ℝ p_T).hasFDerivAt).comp x₀ (hasFDerivAt_traj_initial hT hf x₀ u)
  have h2 := hasFDerivAt_inner_traj_initial hT hf x₀ u p_T
  have heq := h1.unique h2
  have hfderiv : fderiv ℝ (fun x₀' ↦ traj f₀ f T x₀' u T) x₀ =
      ∑ j : Fin d,
        (innerSL ℝ (adjointSol f₀ f T x₀ u (EuclideanSpace.basisFun (Fin d) ℝ j) 0)).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ j) :=
    (hasFDerivAt_traj_initial hT hf x₀ u).fderiv
  rw [hfderiv]
  have happly := DFunLike.congr_fun heq δx₀
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using happly

/-- Fréchet differentiability of `u' ↦ inner ℝ p_T (traj f₀ f T x₀ u' T)` on the Hilbert space
`L2Ctrl m T`, with derivative `innerSL ℝ (adjCtrlGrad f₀ f T x₀ u p_T)`. -/
theorem hasFDerivAt_inner_traj_ctrl {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) :
    HasFDerivAt (fun u' ↦ inner ℝ p_T (traj f₀ f T x₀ u' T))
      (innerSL ℝ (adjCtrlGrad f₀ f T x₀ u p_T)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨R, _, K, hK_nn, hstab⟩ := traj_stability_closedBall hT hf x₀ u
  let x := traj f₀ f T x₀ u
  let p := adjointSol f₀ f T x₀ u p_T
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (adjointSol_continuousOn hT hf x₀ u p_T)
  choose Lf hLf using fun i : Fin m ↦
    ((hf.contDiff_ctrl i).contDiffOn
      (s := Metric.closedBall (0 : State d) R)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  let Pbound : ℝ := max Mp 0
  let Lsum : ℝ := ∑ i : Fin m, (Lf i : ℝ)
  let Ubound : ℝ := T + (m : ℝ) * Real.sqrt (max T 0) * ‖u‖
  let C₁ : ℝ := Pbound * (Ubound + 1) * (K + 1)
  let C₂ : ℝ := Pbound * Lsum * (K + 1) * Real.sqrt (max T 0)
  let Cscale : ℝ := C₁ + C₂ + 1
  have hCscale_pos : 0 < Cscale := by positivity
  let ε₁ : ℝ := ε / Cscale
  have hε₁_pos : 0 < ε₁ := div_pos hε hCscale_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_fderiv_uniform hf R hε₁_pos
  let δ : ℝ := min 1 (min (δ₁ / (K + 1)) ε₁)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (div_pos hδ₁_pos (by positivity)) hε₁_pos)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {h} hh_dist ↦ ?_⟩
  let u' : L2Ctrl m T := u + h
  have hu'_sub : u' - u = h := by dsimp only [u']; abel
  have hh_norm : ‖h‖ < δ := by simpa only [dist_zero_right] using hh_dist
  have hx₀_ball : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hu'_ball : u' ∈ Metric.closedBall u 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, hu'_sub]
    exact hh_norm.le.trans (min_le_left _ _)
  have hstab' := hstab hx₀_ball hu'_ball
  have hx_b : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ R :=
    (hstab hx₀_ball (Metric.mem_closedBall_self zero_le_one)).1
  let x' := traj f₀ f T x₀ u'
  let y : ℝ → State d := fun s ↦ x' s - x s
  let A : ℝ → State d →L[ℝ] State d := fun s ↦ stateJacobian f₀ f (x s) (u s)
  let r₁ : ℝ → State d := fun s ↦
    controlAffineField f₀ f (x' s) (u s) - controlAffineField f₀ f (x s) (u s) - A s (y s)
  let r₂ : ℝ → State d := fun s ↦ ∑ i : Fin m, (h s) i • (f i (x' s) - f i (x s))
  let v : ℝ → State d := fun s ↦ ctrlInputJac f (x s) (h s) + r₁ s + r₂ s
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_stateJacobian_traj hT hf x₀ u
  have hA_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc 0 T) :=
    integrableOn_norm_stateJacobian_traj hT hf x₀ u
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (traj_continuousOn hT hf x₀ u').sub (traj_continuousOn hT hf x₀ u)
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hw_int : IntegrableOn (fun s ↦ ‖h s‖) (Icc 0 T) := ((Lp.memLp h).integrable one_le_two).norm
  have hB_int : IntegrableOn (fun s ↦ ctrlInputJac f (x s) (h s)) (Icc 0 T) := by
    have hcontB : ContinuousOn (fun s ↦ ctrlInputJac f (x s)) (Icc 0 T) :=
      (continuous_ctrlInputJac fun i ↦ (hf.contDiff_ctrl i).continuous).comp_continuousOn
        (traj_continuousOn hT hf x₀ u)
    obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hcontB
    refine (hw_int.const_mul (max MB 0)).mono' ?_ ?_
    · have hunc : Continuous (fun z : (Ctrl m →L[ℝ] State d) × Ctrl m ↦ z.1 z.2) :=
        isBoundedBilinearMap_apply.continuous
      exact hunc.comp_aestronglyMeasurable
        ((hcontB.aestronglyMeasurable measurableSet_Icc).prodMk (Lp.aestronglyMeasurable h))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact ((ctrlInputJac f (x s)).le_opNorm (h s)).trans
        (mul_le_mul_of_nonneg_right ((hMB s hs).trans (le_max_left _ 0)) (norm_nonneg _))
  have hr₁_int : IntegrableOn r₁ (Icc 0 T) := by
    have hF' := integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀ u')
    have hF := integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀ u)
    have hAy : IntegrableOn (fun s ↦ A s (y s)) (Icc 0 T) := by
      have hlin := ODE.isCaratheodoryLipschitzOn_linear (g := 0) hT hA_meas hA_int
        integrableOn_zero
      simpa only [Pi.zero_apply, add_zero] using hlin.integrableOn_comp hy_cont
    exact (hF'.sub hF).sub hAy
  have hr₂_int : IntegrableOn r₂ (Icc 0 T) := by
    have hdiff_cont : ∀ i : Fin m, ContinuousOn (fun s ↦ f i (x' s) - f i (x s)) (Icc 0 T) :=
      fun i ↦ ((hf.contDiff_ctrl i).continuous.comp_continuousOn
        (traj_continuousOn hT hf x₀ u')).sub
        ((hf.contDiff_ctrl i).continuous.comp_continuousOn (traj_continuousOn hT hf x₀ u))
    have hterm : ∀ i : Fin m,
        IntegrableOn (fun s ↦ (h s) i • (f i (x' s) - f i (x s))) (Icc 0 T) := fun i ↦ by
      obtain ⟨Mi, hMi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (hdiff_cont i)
      refine (hw_int.const_mul (max Mi 0)).mono' ?_ ?_
      · have hwc : AEStronglyMeasurable (fun s ↦ (h s) i) (volume.restrict (Icc 0 T)) :=
          (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable h)
        exact hwc.smul ((hdiff_cont i).aestronglyMeasurable measurableSet_Icc)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul ((hMi s hs).trans (le_max_left _ 0))
          (PiLp.norm_apply_le (h s) i) (abs_nonneg _) (le_max_right Mi 0)
    exact integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  have hv_int : IntegrableOn v (Icc 0 T) := (hB_int.add hr₁_int).add hr₂_int
  have hy_sol : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, (A s (y s) + v s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hy0 : y 0 = 0 := by
      dsimp only [y, x', x]
      rw [traj_initial hT hf x₀ u', traj_initial hT hf x₀ u, sub_self]
    rw [hy0, zero_add]
    have hF'_ii : IntervalIntegrable
        (fun s ↦ controlAffineField f₀ f (x' s) (u' s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_controlAffine_aux hf u' (traj_continuousOn hT hf x₀ u')).mono_set hsub)
    have hF_ii : IntervalIntegrable
        (fun s ↦ controlAffineField f₀ f (x s) (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_controlAffine_aux hf u (traj_continuousOn hT hf x₀ u)).mono_set hsub)
    have hae_sub : ∀ᵐ s, s ∈ uIoc 0 t →
        A s (y s) + v s =
          controlAffineField f₀ f (x' s) (u' s) - controlAffineField f₀ f (x s) (u s) := by
      rw [uIoc_of_le ht.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add u h)]
        with s hs hsIoc
      have hws : h s = u' s - u s := by
        have hsum_s : u' s = u s + h s := hs (hsub (Ioc_subset_Icc_self hsIoc))
        rw [hsum_s]
        abel
      have hctrl : ctrlInputJac f (x s) (h s) + r₂ s =
          controlAffineField f₀ f (x' s) (u' s) - controlAffineField f₀ f (x' s) (u s) := by
        rw [controlAffineField_sub_ctrl f₀ f (x' s) (u' s) (u s), ← hws]
        dsimp only [r₂]
        simp only [ctrlInputJac_apply, smul_sub, Finset.sum_sub_distrib]
        abel
      calc A s (y s) + v s
        _ = (A s (y s) + r₁ s) + (ctrlInputJac f (x s) (h s) + r₂ s) := by
            dsimp only [v]; abel
        _ = (controlAffineField f₀ f (x' s) (u s) - controlAffineField f₀ f (x s) (u s)) +
              (controlAffineField f₀ f (x' s) (u' s) - controlAffineField f₀ f (x' s) (u s)) := by
            rw [hctrl]; dsimp only [r₁]; abel
        _ = controlAffineField f₀ f (x' s) (u' s) - controlAffineField f₀ f (x s) (u s) := by
            abel
    rw [intervalIntegral.integral_congr_ae hae_sub, intervalIntegral.integral_sub hF'_ii hF_ii]
    dsimp only [y, x', x]
    rw [traj_eq_integral hT hf x₀ u' t ht, traj_eq_integral hT hf x₀ u t ht]
    abel
  have hp_sol : ∀ t ∈ Icc 0 T, p t = p T + ∫ s in t..T, ((A s).adjoint (p s) + 0) := by
    intro t ht
    dsimp only [p]
    rw [adjointSol_terminal hT hf x₀ u p_T]
    simpa only [add_zero] using adjointSol_eq_add_intervalIntegral hT hf x₀ u p_T t ht
  have hdual := ODE.inner_adjoint_sub_eq_integral hT hA_meas hA_int hv_int integrableOn_zero
    hy_cont (adjointSol_continuousOn hT hf x₀ u p_T) hy_sol hp_sol
  have hy0 : y 0 = 0 := by
    dsimp only [y, x', x]
    rw [traj_initial hT hf x₀ u', traj_initial hT hf x₀ u, sub_self]
  have hpT : p T = p_T := adjointSol_terminal hT hf x₀ u p_T
  change inner ℝ (p T) (y T) - inner ℝ (p 0) (y 0) = _ at hdual
  rw [hy0, hpT, inner_zero_right] at hdual
  simp only [inner_zero_left, sub_zero] at hdual
  have hB_inner_ii : IntervalIntegrable
      (fun s ↦ inner ℝ (p s) (ctrlInputJac f (x s) (h s))) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
    obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      ((continuous_ctrlInputJac fun i ↦ (hf.contDiff_ctrl i).continuous).comp_continuousOn
        (traj_continuousOn hT hf x₀ u))
    refine (hw_int.const_mul (Pbound * max MB 0)).mono' ?_ ?_
    · exact ((adjointSol_continuousOn hT hf x₀ u p_T).aestronglyMeasurable measurableSet_Icc).inner
        hB_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 : ‖p s‖ ≤ Pbound := (hMp s hs).trans (le_max_left _ 0)
      have h2 : ‖ctrlInputJac f (x s) (h s)‖ ≤ max MB 0 * ‖h s‖ :=
        ((ctrlInputJac f (x s)).le_opNorm (h s)).trans
          (mul_le_mul_of_nonneg_right ((hMB s hs).trans (le_max_left _ 0)) (norm_nonneg _))
      calc ‖p s‖ * ‖ctrlInputJac f (x s) (h s)‖
        _ ≤ Pbound * (max MB 0 * ‖h s‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = Pbound * max MB 0 * ‖h s‖ := by ring
  have hr_inner_intOn : IntegrableOn (fun s ↦ inner ℝ (p s) (r₁ s + r₂ s)) (Icc 0 T) := by
    refine ((hr₁_int.add hr₂_int).norm.const_mul Pbound).mono' ?_ ?_
    · exact ((adjointSol_continuousOn hT hf x₀ u p_T).aestronglyMeasurable measurableSet_Icc).inner
        (hr₁_int.add hr₂_int).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (p s) (r₁ s + r₂ s)).trans
        (mul_le_mul_of_nonneg_right ((hMp s hs).trans (le_max_left _ 0)) (norm_nonneg _))
  have hr_inner_ii : IntervalIntegrable (fun s ↦ inner ℝ (p s) (r₁ s + r₂ s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr_inner_intOn
  have hv_split : ∫ s in (0 : ℝ)..T, inner ℝ (p s) (v s) =
      innerSL ℝ (adjCtrlGrad f₀ f T x₀ u p_T) h +
        ∫ s in (0 : ℝ)..T, inner ℝ (p s) (r₁ s + r₂ s) := by
    have heq_pt : ∀ s, inner ℝ (p s) (v s) =
        inner ℝ (p s) (ctrlInputJac f (x s) (h s)) + inner ℝ (p s) (r₁ s + r₂ s) := fun s ↦ by
      dsimp only [v]
      rw [add_assoc, inner_add_right]
    simp_rw [heq_pt]
    rw [intervalIntegral.integral_add hB_inner_ii hr_inner_ii,
      ← inner_adjCtrlGrad_eq hT hf x₀ u p_T h, innerSL_apply_apply]
  have h_err_eq : inner ℝ p_T (traj f₀ f T x₀ u' T) - inner ℝ p_T (traj f₀ f T x₀ u T) -
      innerSL ℝ (adjCtrlGrad f₀ f T x₀ u p_T) h =
      ∫ s in (0 : ℝ)..T, inner ℝ (p s) (r₁ s + r₂ s) := by
    have hsub_inner : inner ℝ p_T (y T) =
        inner ℝ p_T (traj f₀ f T x₀ u' T) - inner ℝ p_T (traj f₀ f T x₀ u T) :=
      inner_sub_right p_T (x' T) (x T)
    rw [← hsub_inner, hdual, hv_split]
    ring
  have hr_pt : ∀ s ∈ Icc 0 T,
      ‖r₁ s + r₂ s‖ ≤
        (1 + ∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) +
          Lsum * (K * ‖h‖) * ‖h s‖ := fun s hs ↦ by
    have hx's : x' s ∈ Metric.closedBall (0 : State d) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hstab'.1 s hs
    have hxs : x s ∈ Metric.closedBall (0 : State d) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx_b s hs
    have hdiff_s : ‖x' s - x s‖ ≤ K * ‖h‖ := by
      simpa only [hu'_sub, sub_self, norm_zero, zero_add] using hstab'.2 s hs
    have hdiff_lt : ‖x' s - x s‖ < δ₁ := by
      have hdist_lt : ‖h‖ < δ₁ / (K + 1) :=
        hh_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      calc ‖x' s - x s‖ ≤ K * ‖h‖ := hdiff_s
        _ < (K + 1) * (δ₁ / (K + 1)) := by
            have hK1 : 0 < K + 1 := by positivity
            rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
            · rw [← h0, mul_zero]; positivity
            · exact mul_lt_mul' (by linarith) hdist_lt (norm_nonneg _) hK1
        _ = δ₁ := mul_div_cancel₀ δ₁ (by positivity)
    have h0_est : ‖f₀ (x' s) - f₀ (x s) - fderiv ℝ f₀ (x s) (x' s - x s)‖ ≤
        ε₁ * (K * ‖h‖) := by
      refine (contDiff_norm_sub_fderiv_le hf.contDiff_drift hxs hx's
        (fun z hz hzx ↦ (hδ₁ z hz (x s) hxs (hzx.trans_lt hdiff_lt)).1)).trans ?_
      exact mul_le_mul_of_nonneg_left hdiff_s hε₁_pos.le
    have hi_est : ∀ i : Fin m, ‖f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (x' s - x s)‖ ≤
        ε₁ * (K * ‖h‖) := fun i ↦ by
      refine (contDiff_norm_sub_fderiv_le (hf.contDiff_ctrl i) hxs hx's
        (fun z hz hzx ↦ (hδ₁ z hz (x s) hxs (hzx.trans_lt hdiff_lt)).2 i)).trans ?_
      exact mul_le_mul_of_nonneg_left hdiff_s hε₁_pos.le
    have hr₁_decomp : r₁ s =
        (f₀ (x' s) - f₀ (x s) - fderiv ℝ f₀ (x s) (y s)) +
          ∑ i : Fin m, (u s) i • (f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (y s)) := by
      dsimp only [r₁, A, controlAffineField_def]
      rw [stateJacobian_eq_add_sum hf (x s) (u s)]
      simp only [add_apply, sum_apply, smul_apply, smul_sub, Finset.sum_sub_distrib]
      abel
    have hr₁_le : ‖r₁ s‖ ≤ (1 + ∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by
      rw [hr₁_decomp]
      refine (norm_add_le _ _).trans ?_
      have hsum_le : ‖∑ i : Fin m, (u s) i •
            (f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (y s))‖ ≤
          (∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hi_est i) (abs_nonneg _)
      calc ‖f₀ (x' s) - f₀ (x s) - fderiv ℝ f₀ (x s) (y s)‖ +
            ‖∑ i : Fin m, (u s) i • (f i (x' s) - f i (x s) - fderiv ℝ (f i) (x s) (y s))‖
        _ ≤ ε₁ * K * ‖h‖ + (∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by
            gcongr
            simpa only [mul_assoc] using h0_est
        _ = (1 + ∑ i : Fin m, |(u s) i|) * (ε₁ * K * ‖h‖) := by ring
    have hr₂_le : ‖r₂ s‖ ≤ Lsum * (K * ‖h‖) * ‖h s‖ := by
      dsimp only [r₂]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖(h s) i • (f i (x' s) - f i (x s))‖
        _ ≤ ∑ i : Fin m, (Lf i : ℝ) * (K * ‖h‖) * ‖h s‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hfi : ‖f i (x' s) - f i (x s)‖ ≤ (Lf i : ℝ) * (K * ‖h‖) := by
              have hLip := hLf i hx's hxs
              rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
                ← ENNReal.ofReal_mul (Lf i).coe_nonneg] at hLip
              have hdist := (ENNReal.ofReal_le_ofReal_iff
                (mul_nonneg (Lf i).coe_nonneg dist_nonneg)).mp hLip
              rw [dist_eq_norm, dist_eq_norm] at hdist
              exact hdist.trans (mul_le_mul_of_nonneg_left hdiff_s (Lf i).coe_nonneg)
            calc |(h s) i| * ‖f i (x' s) - f i (x s)‖
              _ ≤ ‖h s‖ * ((Lf i : ℝ) * (K * ‖h‖)) :=
                  mul_le_mul (PiLp.norm_apply_le (h s) i) hfi (norm_nonneg _) (norm_nonneg _)
              _ = (Lf i : ℝ) * (K * ‖h‖) * ‖h s‖ := by ring
        _ = Lsum * (K * ‖h‖) * ‖h s‖ := by simp only [← Finset.sum_mul, Lsum]
    exact (norm_add_le _ _).trans (add_le_add hr₁_le hr₂_le)
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T) := ((Lp.memLp u).integrable one_le_two).norm
  have hmaj_ii : IntervalIntegrable (fun s ↦
      Pbound * ((1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖) +
        Lsum * (K * ‖h‖) * ‖h s‖)) volume 0 T := by
    have h1 : IntegrableOn (fun s ↦ (1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖)) (Icc 0 T) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (hu_int.const_mul (m : ℝ))).mul_const _
    have h2 : IntegrableOn (fun s ↦ Lsum * (K * ‖h‖) * ‖h s‖) (Icc 0 T) :=
      hw_int.const_mul _
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ((h1.add h2).const_mul Pbound)
  have h_int_bound : ‖∫ s in (0 : ℝ)..T, inner ℝ (p s) (r₁ s + r₂ s)‖ ≤
      ∫ s in (0 : ℝ)..T,
        Pbound * ((1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖) +
          Lsum * (K * ‖h‖) * ‖h s‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
    refine intervalIntegral.integral_mono_on hT hr_inner_ii.norm hmaj_ii fun s hs ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm (p s) (r₁ s + r₂ s)).trans ?_
    refine mul_le_mul ((hMp s hs).trans (le_max_left _ 0)) ?_ (norm_nonneg _) (by positivity)
    refine (hr_pt s hs).trans ?_
    gcongr
    calc ∑ i : Fin m, |(u s) i|
      _ ≤ ∑ _i : Fin m, ‖u s‖ := Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le (u s) i
      _ = (m : ℝ) * ‖u s‖ := by simp
  have hmaj_eval :
      ∫ s in (0 : ℝ)..T,
        Pbound * ((1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖) +
          Lsum * (K * ‖h‖) * ‖h s‖) ≤
        ε * ‖h‖ := by
    have h1_ii : IntervalIntegrable (fun s ↦ (1 + (m : ℝ) * ‖u s‖) * (ε₁ * K * ‖h‖))
        volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
          (hu_int.const_mul (m : ℝ))).mul_const _)
    have h2_ii : IntervalIntegrable (fun s ↦ Lsum * (K * ‖h‖) * ‖h s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hw_int.const_mul _)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1_ii h2_ii,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int).const_mul (m : ℝ)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hU : T + (m : ℝ) * ∫ s in (0 : ℝ)..T, ‖u s‖ ≤ Ubound := by
      dsimp only [Ubound]
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [intervalIntegral_norm_l2Ctrl_le_aux hT u]
    have hw_L1 : ∫ s in (0 : ℝ)..T, ‖h s‖ ≤ Real.sqrt (max T 0) * ‖h‖ :=
      intervalIntegral_norm_l2Ctrl_le_aux hT h
    have hw_lt : ‖h‖ ≤ ε₁ :=
      hh_norm.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hP_nn : 0 ≤ Pbound := le_max_right _ _
    have hLsum_nn : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ (Lf i).coe_nonneg
    have h_quad : Pbound * ((Ubound * (ε₁ * K * ‖h‖)) +
        Lsum * (K * ‖h‖) * (Real.sqrt (max T 0) * ‖h‖)) ≤
        (C₁ + C₂) * ε₁ * ‖h‖ := by
      have h1 : Pbound * (Ubound * (ε₁ * K * ‖h‖)) ≤ C₁ * ε₁ * ‖h‖ := by
        dsimp only [C₁]
        have hU0 : 0 ≤ Ubound := by dsimp only [Ubound]; positivity
        have h_fac : 0 ≤ Pbound * ε₁ * ‖h‖ := by positivity
        calc Pbound * (Ubound * (ε₁ * K * ‖h‖))
          _ = (Pbound * ε₁ * ‖h‖) * (Ubound * K) := by ring
          _ ≤ (Pbound * ε₁ * ‖h‖) * ((Ubound + 1) * (K + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ h_fac
              nlinarith [hK_nn, hU0]
          _ = Pbound * (Ubound + 1) * (K + 1) * ε₁ * ‖h‖ := by ring
      have h2 : Pbound * (Lsum * (K * ‖h‖) * (Real.sqrt (max T 0) * ‖h‖)) ≤
          C₂ * ε₁ * ‖h‖ := by
        dsimp only [C₂]
        have hsq : 0 ≤ Real.sqrt (max T 0) := Real.sqrt_nonneg _
        have h_base : 0 ≤ Pbound * Lsum * (K + 1) * Real.sqrt (max T 0) := by positivity
        have hK : Pbound * Lsum * K * Real.sqrt (max T 0) ≤
            Pbound * Lsum * (K + 1) * Real.sqrt (max T 0) := by
          have h_nonneg : 0 ≤ Pbound * Lsum * Real.sqrt (max T 0) := by positivity
          nlinarith
        have h_left : Pbound * Lsum * K * Real.sqrt (max T 0) * ‖h‖ ≤
            Pbound * Lsum * (K + 1) * Real.sqrt (max T 0) * ε₁ :=
          mul_le_mul hK hw_lt (norm_nonneg _) h_base
        calc Pbound * (Lsum * (K * ‖h‖) * (Real.sqrt (max T 0) * ‖h‖))
          _ = (Pbound * Lsum * K * Real.sqrt (max T 0) * ‖h‖) * ‖h‖ := by ring
          _ ≤ (Pbound * Lsum * (K + 1) * Real.sqrt (max T 0) * ε₁) * ‖h‖ :=
              mul_le_mul_of_nonneg_right h_left (norm_nonneg _)
      linarith
    have h_Cscale : (C₁ + C₂) * ε₁ * ‖h‖ ≤ ε * ‖h‖ := by
      dsimp only [ε₁]
      have hC12 : C₁ + C₂ ≤ Cscale := by dsimp only [Cscale]; linarith
      calc (C₁ + C₂) * (ε / Cscale) * ‖h‖
        _ = ε * ((C₁ + C₂) / Cscale) * ‖h‖ := by ring
        _ ≤ ε * 1 * ‖h‖ := by
            gcongr
            exact (div_le_one hCscale_pos).mpr hC12
        _ = ε * ‖h‖ := by ring
    calc Pbound * ((T + (m : ℝ) * ∫ s in (0 : ℝ)..T, ‖u s‖) * (ε₁ * K * ‖h‖) +
          Lsum * (K * ‖h‖) * ∫ s in (0 : ℝ)..T, ‖h s‖)
      _ ≤ Pbound * (Ubound * (ε₁ * K * ‖h‖) +
            Lsum * (K * ‖h‖) * (Real.sqrt (max T 0) * ‖h‖)) := by
          gcongr
      _ ≤ (C₁ + C₂) * ε₁ * ‖h‖ := h_quad
      _ ≤ ε * ‖h‖ := h_Cscale
  change ‖inner ℝ p_T (traj f₀ f T x₀ u' T) - inner ℝ p_T (traj f₀ f T x₀ u T) -
      innerSL ℝ (adjCtrlGrad f₀ f T x₀ u p_T) h‖ ≤ ε * ‖h‖
  rw [h_err_eq]
  exact h_int_bound.trans hmaj_eval

/-- Exact Banach Fréchet derivative of `u' ↦ traj f₀ f T x₀ u' T` on `L2Ctrl m T`. -/
theorem hasFDerivAt_traj_ctrl {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    HasFDerivAt (fun u' ↦ traj f₀ f T x₀ u' T)
      (∑ j : Fin d,
        (innerSL ℝ (adjCtrlGrad f₀ f T x₀ u (EuclideanSpace.basisFun (Fin d) ℝ j))).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ j)) u := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcomp : (fun u' ↦ traj f₀ f T x₀ u' T) =
      fun u' ↦ ∑ j : Fin d, inner ℝ (b j) (traj f₀ f T x₀ u' T) • b j := by
    ext1 u'
    exact (b.sum_repr' (traj f₀ f T x₀ u' T)).symm
  rw [hcomp]
  exact HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasFDerivAt_inner_traj_ctrl hT hf x₀ u (b j)).smul_const (b j)

theorem inner_fderiv_traj_ctrl {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) (p_T : State d) (δu : L2Ctrl m T) :
    inner ℝ p_T (fderiv ℝ (fun u' ↦ traj f₀ f T x₀ u' T) u δu) =
      inner ℝ (adjCtrlGrad f₀ f T x₀ u p_T) δu := by
  have h1 := ((innerSL ℝ p_T).hasFDerivAt).comp u (hasFDerivAt_traj_ctrl hT hf x₀ u)
  have h2 := hasFDerivAt_inner_traj_ctrl hT hf x₀ u p_T
  have heq := h1.unique h2
  have hfderiv : fderiv ℝ (fun u' ↦ traj f₀ f T x₀ u' T) u =
      ∑ j : Fin d,
        (innerSL ℝ (adjCtrlGrad f₀ f T x₀ u (EuclideanSpace.basisFun (Fin d) ℝ j))).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ j) :=
    (hasFDerivAt_traj_ctrl hT hf x₀ u).fderiv
  rw [hfderiv]
  have happly := DFunLike.congr_fun heq δu
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using happly

end TrajectoryDifferentiability

end Papers.arxiv_2509_15571
