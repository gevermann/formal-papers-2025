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

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Papers.arxiv_2509_15571.AdjointSensitivity
public import Papers.arxiv_2509_15571.OptimizationProblems

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# LTI Uniqueness, Vectorized Adjoint Gradients, and Kantorovich Equivalence

This module builds on `AdjointSensitivity` to formalize three complementary analytical and
optimal-transport results from Karthik Elamvazhuthi and Sachin Shivakumar, *Uniform Sampling from
the Reachable Set Using Optimal Transport* (`arXiv:2509.15571`):

1. **LTI uniqueness remark (Section III)**: for linear time-invariant dynamics
   $\dot{x} = A x + B u$ with singleton initial set $\Omega = \{x_0\}$, `traj` is given by
   `Matrix.linearVariationOfConstants`, the endpoint map is affine in $u$, and the optimal transport
   plan for `ROT` is unique (`unique_minimizer_rot_lti`, `existsUnique_minimizer_rot_lti`).
2. **Vectorized adjoint ODE and Banach Fréchet gradients (Appendix B, `\eqref{eq:adjN}`–
   `\eqref{eq:gradsN}`)**: $N$-particle state trajectories `vecStateSol`, terminal coordinate
   gradients `terminalGradCoord`, vectorized adjoint solutions `vecAdjointSol`, exact Fréchet
   gradients of `vecObjective` (`hasFDerivAt_vecObjective_initial`,
   `hasFDerivAt_vecObjective_ctrl`), and $C^1$ regularity of `particleInteractionCost`
   (`contDiff_mollifiedInteractionKernel`, `contDiff_particleInteractionCost`).
3. **Kantorovich equivalence and Appendix C erratum (Appendix C)**: the control-cost kernel
   `ctrlTransportCost`, the map `kantorovichMap`, forward inequality
   `kantorovichCost_le_controlCost`, exact equivalence on $\mathcal{P}(\Omega \times \mathbb{R}^d)$
   via measurable selection without requiring unique optimal controls
   (`exists_plan_of_kantorovich_lt_top`, `inf_rot_eq_inf_kantorovich`), and a verified
   counterexample showing strict inequality when the first marginal is relaxed from $\Omega$ to
   $\mathbb{R}^d$ (`kantorovich_strict_lt_rot_on_full_state`).

## Main declarations

* `ltiDrift`, `ltiCtrl`, `hasSmoothLinearGrowth_lti`, `traj_lti_eq_linearVariationOfConstants`,
  `endpointMap_lti_midpoint`, `unique_minimizer_rot_lti`, `existsUnique_minimizer_rot_lti`.
* `vecStateSol`, `terminalGradCoord`, `vecAdjointSol`, `vecObjective`,
  `hasFDerivAt_vecObjective_initial`, `hasFDerivAt_vecObjective_ctrl`,
  `particleInteractionCost`, `contDiff_particleInteractionCost`.
* `ctrlTransportCost`, `kantorovichMap`, `kantorovichCost_le_controlCost`,
  `exists_plan_of_kantorovich_lt_top`, `inf_rot_eq_inf_kantorovich`,
  `kantorovich_strict_lt_rot_on_full_state`.

## Source correspondence

* Section III (Remark on LTI uniqueness): `ltiDrift`, `ltiCtrl`, `hasSmoothLinearGrowth_lti`,
  `traj_lti_eq_linearVariationOfConstants`, `endpointMap_lti_midpoint`, `unique_minimizer_rot_lti`,
  `existsUnique_minimizer_rot_lti`.
* Appendix B (`\eqref{eq:adjN}`–`\eqref{eq:gradsN}`): `vecStateSol`, `vecAdjointSol`,
  `vecObjective`, `hasFDerivAt_vecObjective_initial`, `hasFDerivAt_vecObjective_ctrl`,
  `particleInteractionCost`, `contDiff_particleInteractionCost`.
* Appendix C (`Connection to Classical Optimal Transport`): `ctrlTransportCost`,
  `kantorovichMap`, `kantorovichCost_le_controlCost`, `exists_plan_of_kantorovich_lt_top`,
  `inf_rot_eq_inf_kantorovich`, `kantorovich_strict_lt_rot_on_full_state`.

## Formalization Notes

* Appendix C formulates the Kantorovich relaxation over $\mathcal{P}(\mathbb{R}^d \times
  \mathbb{R}^d)$ rather than $\mathcal{P}(\Omega \times \mathbb{R}^d)$. When $\Omega \subsetneq
  \mathbb{R}^d$, the diagonal plan $(x \mapsto (x, x))_{\#} m_R$ has zero transport cost while
  every feasible `ROT` plan has strictly positive cost (`kantorovich_strict_lt_rot_on_full_state`).
  Restricting the first marginal to $\Omega$ restores exact equivalence
  (`inf_rot_eq_inf_kantorovich`).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff Convolution Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_15571

/-! ### Part 1: LTI Uniqueness Remark (Section III) -/

section LTIUniqueness

/-- Linear time-invariant drift vector field $f_0(x) = A x$ on $\mathbb{R}^d$. -/
def ltiDrift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : State d → State d :=
  fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Linear time-invariant control vector fields $f_i(x) = B e_i$ on $\mathbb{R}^d$. -/
def ltiCtrl {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) : Fin m → State d → State d :=
  fun i _ ↦ WithLp.toLp 2 (fun j ↦ B j i)

@[simp, grind =]
theorem ltiDrift_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : State d) :
    ltiDrift A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

@[simp, grind =]
theorem ltiCtrl_apply {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) (i : Fin m) (x : State d) :
    ltiCtrl B i x = WithLp.toLp 2 (fun j ↦ B j i) := rfl

private noncomputable def ltiDriftCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    State d →L[ℝ] State d :=
  let e := EuclideanSpace.equiv (Fin d) ℝ
  e.symm.toContinuousLinearMap.comp (A.mulVecLin.toContinuousLinearMap.comp e.toContinuousLinearMap)

theorem controlAffineField_lti_ofLp {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x : State d) (u : Ctrl m) :
    (controlAffineField (ltiDrift A) (ltiCtrl B) x u).ofLp = A *ᵥ x.ofLp + B *ᵥ u.ofLp := by
  ext j
  simp [controlAffineField_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Every LTI pair `(ltiDrift A, ltiCtrl B)` satisfies Assumption 1 (`HasSmoothLinearGrowth`). -/
theorem hasSmoothLinearGrowth_lti {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) :
    HasSmoothLinearGrowth (ltiDrift A) (ltiCtrl B) := by
  let L : State d →L[ℝ] State d := ltiDriftCLM A
  have hdrift_cd : ContDiff ℝ 1 (ltiDrift A) := L.contDiff.of_le le_top
  have hctrl_cd : ∀ i : Fin m, ContDiff ℝ 1 (ltiCtrl B i) := fun _ ↦ contDiff_const
  let M : ℝ := ∑ i : Fin m, ‖WithLp.toLp 2 (fun j : Fin d ↦ B j i)‖
  let C : ℝ := max ‖L‖ M + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨hdrift_cd, hctrl_cd, C, hC_pos, fun x ↦ ?_, fun i x ↦ ?_⟩
  · calc ‖ltiDrift A x‖ = ‖L x‖ := rfl
      _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      _ ≤ C * (1 + ‖x‖) := by
          have hL : ‖L‖ ≤ C := (le_max_left ‖L‖ M).trans (by linarith)
          nlinarith [norm_nonneg x]
  · calc ‖ltiCtrl B i x‖ = ‖WithLp.toLp 2 (fun j : Fin d ↦ B j i)‖ := rfl
      _ ≤ M := Finset.single_le_sum (fun j _ ↦ norm_nonneg (WithLp.toLp 2 fun k ↦ B k j))
          (Finset.mem_univ i)
      _ ≤ C := (le_max_right ‖L‖ M).trans (by linarith)
      _ ≤ C * (1 + ‖x‖) := le_mul_of_one_le_right hC_pos.le (by linarith [norm_nonneg x])

/-- For LTI dynamics, `traj (ltiDrift A) (ltiCtrl B)` coincides on `[0, T]` with the variation of
constants formula `Matrix.linearVariationOfConstants`. -/
theorem traj_lti_eq_linearVariationOfConstants {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) (x₀ : State d) (u : L2Ctrl m T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    traj (ltiDrift A) (ltiCtrl B) T x₀ u t =
      WithLp.toLp 2
        (Matrix.linearVariationOfConstants A (fun s ↦ B *ᵥ (u s).ofLp) 0 x₀.ofLp t) := by
  have hf := hasSmoothLinearGrowth_lti A B
  have hx_cont := traj_continuousOn hT hf x₀ u
  have hx_eq := traj_eq_integral hT hf x₀ u
  let e : State d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let y : ℝ → (Fin d → ℝ) := fun s ↦ (traj (ltiDrift A) (ltiCtrl B) T x₀ u s).ofLp
  let g : ℝ → (Fin d → ℝ) := fun s ↦ B *ᵥ (u s).ofLp
  have hy_cont : ContinuousOn y (Icc 0 T) := e.continuous.comp_continuousOn hx_cont
  have hu_int : IntegrableOn (fun s ↦ u s) (Icc 0 T) :=
    (Lp.memLp u).integrable one_le_two
  let eCtrl : Ctrl m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let Bmap : Ctrl m →L[ℝ] (Fin d → ℝ) :=
    B.mulVecLin.toContinuousLinearMap.comp eCtrl.toContinuousLinearMap
  have hg_intOn : IntegrableOn g (Icc 0 T) := Bmap.integrable_comp hu_int
  have hg_ii : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg_intOn
  have hint_y : ∀ r ∈ Icc 0 T, y r = y 0 + ∫ s in (0 : ℝ)..r, (A *ᵥ y s + g s) := by
    intro r hr
    have h0 : y 0 = x₀.ofLp := congrArg WithLp.ofLp (traj_initial hT hf x₀ u)
    rw [h0]
    have hF_intOn : IntegrableOn
        (fun s ↦ controlAffineField (ltiDrift A) (ltiCtrl B)
          (traj (ltiDrift A) (ltiCtrl B) T x₀ u s) (u s)) (Icc 0 r) := by
      have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
      have h1 : IntegrableOn (fun s ↦ ltiDrift A (traj (ltiDrift A) (ltiCtrl B) T x₀ u s))
          (Icc 0 r) :=
        (((ltiDriftCLM A).continuous.comp_continuousOn (hx_cont.mono hsub)).integrableOn_Icc)
      have h2 : IntegrableOn
          (fun s ↦ ∑ i : Fin m, (u s) i • ltiCtrl B i (traj (ltiDrift A) (ltiCtrl B) T x₀ u s))
          (Icc 0 r) := by
        have hterm : ∀ i : Fin m, IntegrableOn
            (fun s ↦ (u s) i • ltiCtrl B i (traj (ltiDrift A) (ltiCtrl B) T x₀ u s))
            (Icc 0 r) := fun i ↦ by
          have hcoord : IntegrableOn (fun s ↦ (u s) i) (Icc 0 r) :=
            ((EuclideanSpace.proj i : Ctrl m →L[ℝ] ℝ).integrable_comp (hu_int.mono_set hsub))
          exact hcoord.smul_const (WithLp.toLp 2 (fun j ↦ B j i))
        have hsum : ∀ s : Finset (Fin m), IntegrableOn
            (fun r' ↦ ∑ i ∈ s, (u r') i • ltiCtrl B i (traj (ltiDrift A) (ltiCtrl B) T x₀ u r'))
            (Icc 0 r) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            simp only [Finset.sum_insert hi]
            exact (hterm i).add ih
        exact hsum Finset.univ
      exact h1.add h2
    have hF_ii : IntervalIntegrable
        (fun s ↦ controlAffineField (ltiDrift A) (ltiCtrl B)
          (traj (ltiDrift A) (ltiCtrl B) T x₀ u s) (u s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr hF_intOn
    have he_comm := e.toContinuousLinearMap.intervalIntegral_comp_comm hF_ii
    have hr_eq := congrArg (fun z : State d ↦ e z) (hx_eq r hr)
    change e.toContinuousLinearMap _ = e.toContinuousLinearMap _ at hr_eq
    rw [map_add, ← he_comm] at hr_eq
    refine hr_eq.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact controlAffineField_lti_ofLp A B _ _
  have hvar := Matrix.eq_linearVariationOfConstants_of_integralEq hT hy_cont hg_ii hint_y t ht
  have hy0 : y 0 = x₀.ofLp := congrArg WithLp.ofLp (traj_initial hT hf x₀ u)
  rw [hy0] at hvar
  exact congrArg (WithLp.toLp 2) hvar

private lemma continuous_exp_smul_aux {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- Midpoint affine identity for the LTI endpoint map on `WeakL2Ctrl m T`. -/
theorem endpointMap_lti_midpoint {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) (x₀ : State d)
    (u₁ u₂ : WeakL2Ctrl m T) :
    endpointMap (ltiDrift A) (ltiCtrl B) T (x₀, (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) =
      (1 / 2 : ℝ) • endpointMap (ltiDrift A) (ltiCtrl B) T (x₀, u₁) +
        (1 / 2 : ℝ) • endpointMap (ltiDrift A) (ltiCtrl B) T (x₀, u₂) := by
  let w₁ : L2Ctrl m T := (toWeakSpace ℝ (L2Ctrl m T)).symm u₁
  let w₂ : L2Ctrl m T := (toWeakSpace ℝ (L2Ctrl m T)).symm u₂
  let w : L2Ctrl m T := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
  have hw_eq : (toWeakSpace ℝ (L2Ctrl m T)).symm ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) = w := by
    simp only [map_add, map_smul, w, w₁, w₂]
  simp only [endpointMap_apply, hw_eq]
  rw [traj_lti_eq_linearVariationOfConstants A B hT x₀ w (right_mem_Icc.mpr hT),
    traj_lti_eq_linearVariationOfConstants A B hT x₀ w₁ (right_mem_Icc.mpr hT),
    traj_lti_eq_linearVariationOfConstants A B hT x₀ w₂ (right_mem_Icc.mpr hT),
    ← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  congr 1
  rw [Matrix.linearVariationOfConstants_def, Matrix.linearVariationOfConstants_def,
    Matrix.linearVariationOfConstants_def]
  let g₁ : ℝ → Fin d → ℝ := fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ (w₁ s).ofLp)
  let g₂ : ℝ → Fin d → ℝ := fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ (w₂ s).ofLp)
  have hg_ii : ∀ v : L2Ctrl m T, IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ (v s).ofLp)) volume 0 T := by
    intro v
    have hv_int : IntegrableOn (fun s ↦ v s) (Icc 0 T) := (Lp.memLp v).integrable one_le_two
    let eCtrl : Ctrl m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
    let Bmap : Ctrl m →L[ℝ] (Fin d → ℝ) :=
      B.mulVecLin.toContinuousLinearMap.comp eCtrl.toContinuousLinearMap
    have hBv : IntervalIntegrable (fun s ↦ B *ᵥ (v s).ofLp) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (Bmap.integrable_comp hv_int)
    have hM_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((T - s) • A)) :=
      (continuous_exp_smul_aux A).comp (continuous_const.sub continuous_id)
    have hunc : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ p.1 *ᵥ p.2) :=
      continuous_pi fun i ↦ by
        change Continuous fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
          ∑ j : Fin d, p.1 i j * p.2 j
        fun_prop
    have hBv_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hBv
    have hmeas : AEStronglyMeasurable
        (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ (v s).ofLp))
        (volume.restrict (Icc 0 T)) :=
      hunc.comp_aestronglyMeasurable
        (hM_cont.continuousOn.aestronglyMeasurable measurableSet_Icc |>.prodMk
          hBv_on.aestronglyMeasurable)
    let φ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
      { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by ext x i; simp
        map_smul' := fun c M ↦ by ext x i; simp }
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      ((φ.continuous_of_finiteDimensional.comp hM_cont).continuousOn)
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
    refine (hBv_on.norm.const_mul (max C 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((φ (NormedSpace.exp ((T - s) • A))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _))
  have hg₁ : IntervalIntegrable g₁ volume 0 T := hg_ii w₁
  have hg₂ : IntervalIntegrable g₂ volume 0 T := hg_ii w₂
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      w s = (1 / 2 : ℝ) • w₁ s + (1 / 2 : ℝ) • w₂ s := by
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • w₁) ((1 / 2 : ℝ) • w₂),
      Lp.coeFn_smul (1 / 2 : ℝ) w₁, Lp.coeFn_smul (1 / 2 : ℝ) w₂] with s hadd hs1 hs2
    simp only [w, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply]
  have hae_ioc : ∀ᵐ s, s ∈ uIoc 0 T →
      NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ (w s).ofLp) =
        (1 / 2 : ℝ) • g₁ s + (1 / 2 : ℝ) • g₂ s := by
    rw [uIoc_of_le hT]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsIoc
    have hws := hs (Ioc_subset_Icc_self hsIoc)
    have hof : (w s).ofLp = (1 / 2 : ℝ) • (w₁ s).ofLp + (1 / 2 : ℝ) • (w₂ s).ofLp := by
      rw [hws]; rfl
    simp only [g₁, g₂, hof, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hint_eq : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ (w s).ofLp)) =
      (1 / 2 : ℝ) • (∫ s in (0 : ℝ)..T, g₁ s) + (1 / 2 : ℝ) • (∫ s in (0 : ℝ)..T, g₂ s) := by
    rw [intervalIntegral.integral_congr_ae hae_ioc]
    change (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) • g₁) s + ((1 / 2 : ℝ) • g₂) s) = _
    rw [intervalIntegral.integral_add (hg₁.smul (1 / 2 : ℝ)) (hg₂.smul (1 / 2 : ℝ))]
    simp only [Pi.smul_apply, intervalIntegral.integral_smul]
  rw [hint_eq, smul_add, smul_add]
  have hhom : NormedSpace.exp ((T - 0) • A) *ᵥ x₀.ofLp =
      (1 / 2 : ℝ) • (NormedSpace.exp ((T - 0) • A) *ᵥ x₀.ofLp) +
        (1 / 2 : ℝ) • (NormedSpace.exp ((T - 0) • A) *ᵥ x₀.ofLp) := by
    rw [← add_smul]
    norm_num
  conv_lhs => rw [hhom]
  abel

private lemma barrierEnergy_eq_top_of_ne {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)}
    {hpos : 0 < volume (reachableSet f₀ f T Ω U)}
    {hfin : volume (reachableSet f₀ f T Ω U) < ⊤} {μ : ProbabilityMeasure (State d)}
    (hne : μ ≠ uniformReachableMeasure f₀ f T Ω U hpos hfin) :
    barrierEnergy f₀ f T Ω U hpos hfin μ = ⊤ := by
  change (@ite _ (μ = uniformReachableMeasure f₀ f T Ω U hpos hfin)
    (Classical.propDecidable _) (0 : ℝ≥0∞) ⊤) = ⊤
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- **LTI Uniqueness Remark (Section III)**: when $\Omega = \{x_0\}$ and the dynamics are LTI
`(ltiDrift A, ltiCtrl B)`, any two global minimizers of `rotEnergy` coincide. -/
theorem unique_minimizer_rot_lti {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) (x₀ : State d)
    {U : Set (Ctrl m)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet (ltiDrift A) (ltiCtrl B) T {x₀} U))
    (hfin : volume (reachableSet (ltiDrift A) (ltiCtrl B) T {x₀} U) < ⊤)
    {P₁ P₂ : ProbabilityMeasure (ControlDomain d m T {x₀} U)}
    (hP₁ : IsMinOn (rotEnergy (ltiDrift A) (ltiCtrl B) T hT (hasSmoothLinearGrowth_lti A B)
      hU_comp hU_conv hpos hfin) univ P₁)
    (hP₂ : IsMinOn (rotEnergy (ltiDrift A) (ltiCtrl B) T hT (hasSmoothLinearGrowth_lti A B)
      hU_comp hU_conv hpos hfin) univ P₂) :
    P₁ = P₂ := by
  let hf := hasSmoothLinearGrowth_lti A B
  let E_rot := rotEnergy (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv hpos hfin
  let mR := uniformReachableMeasure (ltiDrift A) (ltiCtrl B) T {x₀} U hpos hfin
  obtain ⟨P₀, -, hP₀_lt⟩ := exists_minimizer_rot hT hf (singleton_nonempty x₀) isCompact_singleton
    hU_ne hU_comp hU_conv hpos hfin
  have hP₁_lt : E_rot P₁ < ⊤ := (hP₁ (mem_univ P₀)).trans_lt hP₀_lt
  have hP₂_lt : E_rot P₂ < ⊤ := (hP₂ (mem_univ P₀)).trans_lt hP₀_lt
  have hE_eq : E_rot P₁ = E_rot P₂ := le_antisymm (hP₁ (mem_univ P₂)) (hP₂ (mem_univ P₁))
  have hmR₁ : pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv P₁ = mR := by
    by_contra hne
    have htop := barrierEnergy_eq_top_of_ne (f₀ := ltiDrift A) (f := ltiCtrl B) (T := T)
      (Ω := {x₀}) (U := U) (hpos := hpos) (hfin := hfin) hne
    have : E_rot P₁ = ⊤ := by simp [E_rot, rotEnergy_def, htop]
    exact hP₁_lt.ne this
  have hmR₂ : pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv P₂ = mR := by
    by_contra hne
    have htop := barrierEnergy_eq_top_of_ne (f₀ := ltiDrift A) (f := ltiCtrl B) (T := T)
      (Ω := {x₀}) (U := U) (hpos := hpos) (hfin := hfin) hne
    have : E_rot P₂ = ⊤ := by simp [E_rot, rotEnergy_def, htop]
    exact hP₂_lt.ne this
  have hcost_eq : controlCost T P₁ = controlCost T P₂ := by
    have hb₁ : barrierEnergy (ltiDrift A) (ltiCtrl B) T {x₀} U hpos hfin
        (pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv P₁) = 0 :=
      barrierEnergy_eq_zero_iff.mpr hmR₁
    have hb₂ : barrierEnergy (ltiDrift A) (ltiCtrl B) T {x₀} U hpos hfin
        (pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv P₂) = 0 :=
      barrierEnergy_eq_zero_iff.mpr hmR₂
    simpa only [E_rot, rotEnergy_def, hb₁, hb₂, add_zero] using hE_eq
  have hcost₁_lt : controlCost T P₁ < ⊤ := controlCost_lt_top hT hU_comp P₁
  let Y := ControlDomain d m T {x₀} U
  have : PolishSpace Y := polishSpace_controlDomain isCompact_singleton hU_comp hU_conv
  let E : Y → State d := endpointOnDomain (ltiDrift A) (ltiCtrl B) T
  have hE_cont : Continuous E := continuous_endpointOnDomain hT hf hU_comp hU_conv
  let embed : Y → State d × Y := fun p ↦ (E p, p)
  have hembed_cont : Continuous embed := hE_cont.prodMk continuous_id
  let π₁ : Measure (State d × Y) := (P₁ : Measure Y).map embed
  let π₂ : Measure (State d × Y) := (P₂ : Measure Y).map embed
  have hπ₁_fst : π₁.fst = (mR : Measure (State d)) := by
    dsimp only [π₁, Measure.fst]
    rw [Measure.map_map measurable_fst hembed_cont.measurable]
    change (P₁ : Measure Y).map E = _
    rw [← pushforwardEndpoint_toMeasure hT hf hU_comp hU_conv P₁, hmR₁]
  have hπ₂_fst : π₂.fst = (mR : Measure (State d)) := by
    dsimp only [π₂, Measure.fst]
    rw [Measure.map_map measurable_fst hembed_cont.measurable]
    change (P₂ : Measure Y).map E = _
    rw [← pushforwardEndpoint_toMeasure hT hf hU_comp hU_conv P₂, hmR₂]
  have : IsProbabilityMeasure π₁ := inferInstance
  have : IsProbabilityMeasure π₂ := inferInstance
  obtain ⟨γ, hγ₁, hγ₂⟩ := Measure.exists_glue_of_fst_eq π₁ (hπ₁_fst.trans hπ₂_fst.symm)
  have hγ_prob : IsProbabilityMeasure γ := ⟨by
    have h1 := congrArg (fun ν : Measure (State d × Y) ↦ ν univ) hγ₁
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
      preimage_univ] at h1
    exact h1.trans measure_univ⟩
  let γ₂ : Measure (Y × Y) := γ.snd
  have hγ₂_prob : IsProbabilityMeasure γ₂ := inferInstance
  have hγ₂_fst : γ₂.fst = (P₁ : Measure Y) := by
    change (γ.map Prod.snd).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_snd]
    have hcomp : (Prod.fst ∘ Prod.snd : State d × Y × Y → Y) =
        Prod.snd ∘ Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst), hγ₁]
    dsimp only [π₁]
    rw [Measure.map_map measurable_snd hembed_cont.measurable]
    exact Measure.map_id
  have hγ₂_snd : γ₂.snd = (P₂ : Measure Y) := by
    change (γ.map Prod.snd).map Prod.snd = _
    rw [Measure.map_map measurable_snd measurable_snd]
    have hcomp : (Prod.snd ∘ Prod.snd : State d × Y × Y → Y) =
        Prod.snd ∘ Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd), hγ₂]
    dsimp only [π₂]
    rw [Measure.map_map measurable_snd hembed_cont.measurable]
    exact Measure.map_id
  have hE_ae : ∀ᵐ q ∂γ₂, E q.1 = E q.2 := by
    have h_ae1 : ∀ᵐ z ∂γ, z.1 = E z.2.1 := by
      rw [ae_iff]
      have hm : MeasurableSet {w : State d × Y | w.1 = E w.2} :=
        (isClosed_eq continuous_fst (hE_cont.comp continuous_snd)).measurableSet
      have h0 : π₁ {w : State d × Y | w.1 = E w.2}ᶜ = 0 := by
        dsimp only [π₁]
        rw [Measure.map_apply hembed_cont.measurable hm.compl]
        have hpre : embed ⁻¹' {w : State d × Y | w.1 = E w.2}ᶜ = ∅ := by
          ext p; simp [embed]
        rw [hpre, measure_empty]
      rw [← hγ₁, Measure.map_apply (measurable_id.prodMap measurable_fst) hm.compl] at h0
      exact h0
    have h_ae2 : ∀ᵐ z ∂γ, z.1 = E z.2.2 := by
      rw [ae_iff]
      have hm : MeasurableSet {w : State d × Y | w.1 = E w.2} :=
        (isClosed_eq continuous_fst (hE_cont.comp continuous_snd)).measurableSet
      have h0 : π₂ {w : State d × Y | w.1 = E w.2}ᶜ = 0 := by
        dsimp only [π₂]
        rw [Measure.map_apply hembed_cont.measurable hm.compl]
        have hpre : embed ⁻¹' {w : State d × Y | w.1 = E w.2}ᶜ = ∅ := by
          ext p; simp [embed]
        rw [hpre, measure_empty]
      rw [← hγ₂, Measure.map_apply (measurable_id.prodMap measurable_snd) hm.compl] at h0
      exact h0
    have hdiag_m : MeasurableSet {q : Y × Y | E q.1 = E q.2} :=
      (isClosed_eq (hE_cont.comp continuous_fst) (hE_cont.comp continuous_snd)).measurableSet
    rw [ae_iff]
    change γ₂ {q : Y × Y | E q.1 = E q.2}ᶜ = 0
    dsimp only [γ₂, Measure.snd]
    rw [Measure.map_apply measurable_snd hdiag_m.compl]
    have hsub : Prod.snd ⁻¹' {q : Y × Y | E q.1 = E q.2}ᶜ ⊆
        {z : State d × Y × Y | z.1 ≠ E z.2.1} ∪ {z : State d × Y × Y | z.1 ≠ E z.2.2} := by
      intro z hz
      simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq] at hz
      by_cases h1 : z.1 = E z.2.1
      · right; intro h2; exact hz (h1.symm.trans h2)
      · left; exact h1
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    rw [ae_iff.mp h_ae1, ae_iff.mp h_ae2, add_zero]
  let mid : Y × Y → Y := fun q ↦
    (q.1.1, ⟨(1 / 2 : ℝ) • q.1.2.1 + (1 / 2 : ℝ) • q.2.2.1, by
      have hconv := convex_preimage_admissibleControlSet (m := m) (T := T) hU_conv
      have hmem := hconv (x := (toWeakSpace ℝ (L2Ctrl m T)).symm q.1.2.1)
        (y := (toWeakSpace ℝ (L2Ctrl m T)).symm q.2.2.1)
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (mem_preimage.mpr (by simpa only [LinearEquiv.apply_symm_apply] using q.1.2.2))
        (mem_preimage.mpr (by simpa only [LinearEquiv.apply_symm_apply] using q.2.2.2))
        (by norm_num) (by norm_num) (by norm_num)
      rw [mem_preimage, map_add, map_smul, map_smul,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hmem
      exact hmem⟩)
  have hmid_cont : Continuous mid := by
    refine (continuous_fst.comp continuous_fst).prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_const_smul (1 / 2 : ℝ) |>.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst))).add
      (continuous_const_smul (1 / 2 : ℝ) |>.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd)))
  let Q : ProbabilityMeasure Y := ⟨γ₂.map mid, inferInstance⟩
  have hQ_mR : pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv Q = mR := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [pushforwardEndpoint_toMeasure]
    change (γ₂.map mid).map E = (mR : Measure (State d))
    rw [Measure.map_map hE_cont.measurable hmid_cont.measurable]
    have hae_comp : (E ∘ mid) =ᵐ[γ₂] (E ∘ Prod.fst) := by
      filter_upwards [hE_ae] with q hq
      have hx₁ : q.1.1.1 = x₀ := mem_singleton_iff.mp q.1.1.2
      have hx₂ : q.2.1.1 = x₀ := mem_singleton_iff.mp q.2.1.2
      change endpointMap (ltiDrift A) (ltiCtrl B) T
        (q.1.1.1, (1 / 2 : ℝ) • q.1.2.1 + (1 / 2 : ℝ) • q.2.2.1) =
        endpointMap (ltiDrift A) (ltiCtrl B) T (q.1.1.1, q.1.2.1)
      rw [hx₁, endpointMap_lti_midpoint A B hT x₀ q.1.2.1 q.2.2.1]
      have hEq : endpointMap (ltiDrift A) (ltiCtrl B) T (x₀, q.2.2.1) =
          endpointMap (ltiDrift A) (ltiCtrl B) T (x₀, q.1.2.1) := by
        simpa only [E, endpointOnDomain_apply, hx₁, hx₂] using hq.symm
      rw [hEq, ← add_smul]
      norm_num
    rw [Measure.map_congr hae_comp, ← Measure.map_map hE_cont.measurable measurable_fst]
    change γ₂.fst.map E = _
    rw [hγ₂_fst, ← pushforwardEndpoint_toMeasure hT hf hU_comp hU_conv P₁, hmR₁]
  have hQ_ge : controlCost T P₁ ≤ controlCost T Q := by
    have hmin := hP₁ (mem_univ Q)
    have hb₁ : barrierEnergy (ltiDrift A) (ltiCtrl B) T {x₀} U hpos hfin
        (pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv P₁) = 0 :=
      barrierEnergy_eq_zero_iff.mpr hmR₁
    have hbQ : barrierEnergy (ltiDrift A) (ltiCtrl B) T {x₀} U hpos hfin
        (pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv Q) = 0 :=
      barrierEnergy_eq_zero_iff.mpr hQ_mR
    change controlCost T P₁ + barrierEnergy (ltiDrift A) (ltiCtrl B) T {x₀} U hpos hfin
        (pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv P₁) ≤
      controlCost T Q + barrierEnergy (ltiDrift A) (ltiCtrl B) T {x₀} U hpos hfin
        (pushforwardEndpoint (ltiDrift A) (ltiCtrl B) T hT hf hU_comp hU_conv Q) at hmin
    rw [hb₁, hbQ, add_zero, add_zero] at hmin
    exact hmin
  let ctrlL2 : Y → L2Ctrl m T := fun p ↦ (toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1
  have hm_Y : Measurable (fun p : Y ↦ ENNReal.ofReal (‖ctrlL2 p‖ ^ 2)) :=
    (lowerSemicontinuous_norm_sq_weakL2.comp
      (continuous_subtype_val.comp continuous_snd)).measurable.ennreal_ofReal
  have hm_mid : Measurable (fun q : Y × Y ↦ ENNReal.ofReal (‖ctrlL2 (mid q)‖ ^ 2)) :=
    hm_Y.comp hmid_cont.measurable
  have hm_diff : Measurable (fun q : Y × Y ↦
      ENNReal.ofReal ((1 / 4 : ℝ) * ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2)) := by
    have hsub_cont : Continuous (fun q : Y × Y ↦ q.1.2.1 - q.2.2.1) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hsq_lsc : LowerSemicontinuous (fun q : Y × Y ↦ ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2) := by
      have heq : (fun q : Y × Y ↦ ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2) =
          fun q ↦ ‖(toWeakSpace ℝ (L2Ctrl m T)).symm (q.1.2.1 - q.2.2.1)‖ ^ 2 := by
        ext q; simp [ctrlL2, map_sub]
      rw [heq]
      exact lowerSemicontinuous_norm_sq_weakL2.comp hsub_cont
    exact (measurable_const.mul hsq_lsc.measurable).ennreal_ofReal
  have hpar_eq :
      controlCost T Q +
        ∫⁻ q : Y × Y, ENNReal.ofReal ((1 / 4 : ℝ) * ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2) ∂γ₂ =
      ENNReal.ofReal (1 / 2) * controlCost T P₁ + ENNReal.ofReal (1 / 2) * controlCost T P₂ := by
    have hQ_int : controlCost T Q =
        ∫⁻ q : Y × Y, ENNReal.ofReal (‖ctrlL2 (mid q)‖ ^ 2) ∂γ₂ := by
      rw [controlCost_def]
      change ∫⁻ p : Y, ENNReal.ofReal (‖ctrlL2 p‖ ^ 2) ∂(γ₂.map mid) = _
      exact lintegral_map hm_Y hmid_cont.measurable
    have hP₁_int : ENNReal.ofReal (1 / 2) * controlCost T P₁ =
        ∫⁻ q : Y × Y, ENNReal.ofReal ((1 / 2 : ℝ) * ‖ctrlL2 q.1‖ ^ 2) ∂γ₂ := by
      rw [controlCost_def, ← lintegral_const_mul _ hm_Y, ← hγ₂_fst, Measure.fst,
        lintegral_map (f := fun p : Y ↦ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (‖ctrlL2 p‖ ^ 2))
          (measurable_const.mul hm_Y) measurable_fst]
      refine lintegral_congr fun q ↦ ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
    have hP₂_int : ENNReal.ofReal (1 / 2) * controlCost T P₂ =
        ∫⁻ q : Y × Y, ENNReal.ofReal ((1 / 2 : ℝ) * ‖ctrlL2 q.2‖ ^ 2) ∂γ₂ := by
      rw [controlCost_def, ← lintegral_const_mul _ hm_Y, ← hγ₂_snd, Measure.snd,
        lintegral_map (f := fun p : Y ↦ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (‖ctrlL2 p‖ ^ 2))
          (measurable_const.mul hm_Y) measurable_snd]
      refine lintegral_congr fun q ↦ ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
    have hm_1 : Measurable (fun q : Y × Y ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖ctrlL2 q.1‖ ^ 2)) :=
      (measurable_const.mul (lowerSemicontinuous_norm_sq_weakL2.comp
        (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).measurable).ennreal_ofReal
    rw [hQ_int, hP₁_int, hP₂_int, ← lintegral_add_left hm_mid, ← lintegral_add_left hm_1]
    refine lintegral_congr fun q ↦ ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hmid_l2 : ctrlL2 (mid q) = (1 / 2 : ℝ) • (ctrlL2 q.1 + ctrlL2 q.2) := by
      simp only [ctrlL2, mid, map_add, map_smul, smul_add]
    have hpar := parallelogram_law_with_norm ℝ (ctrlL2 q.1) (ctrlL2 q.2)
    rw [hmid_l2, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    linarith
  have hsum_eq :
      controlCost T Q +
        ∫⁻ q : Y × Y, ENNReal.ofReal ((1 / 4 : ℝ) * ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2) ∂γ₂ =
      controlCost T P₁ := by
    rw [hpar_eq, ← hcost_eq, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hzero_int :
      ∫⁻ q : Y × Y, ENNReal.ofReal ((1 / 4 : ℝ) * ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2) ∂γ₂ = 0 := by
    have hle : controlCost T P₁ +
        ∫⁻ q : Y × Y, ENNReal.ofReal ((1 / 4 : ℝ) * ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2) ∂γ₂ ≤
        controlCost T P₁ + 0 := by
      rw [add_zero]
      exact (add_le_add hQ_ge le_rfl).trans_eq hsum_eq
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hcost₁_lt.ne).mp hle)
  have hae_zero := (lintegral_eq_zero_iff hm_diff).mp hzero_int
  have hae_fst_snd : (Prod.fst : Y × Y → Y) =ᵐ[γ₂] Prod.snd := by
    filter_upwards [hae_zero] with q hq
    have hnonpos : (1 / 4 : ℝ) * ‖ctrlL2 q.1 - ctrlL2 q.2‖ ^ 2 ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hq
    have hnorm0 : ‖ctrlL2 q.1 - ctrlL2 q.2‖ = 0 := by
      nlinarith [sq_nonneg ‖ctrlL2 q.1 - ctrlL2 q.2‖]
    have hctrl_eq : ctrlL2 q.1 = ctrlL2 q.2 := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have h2 : q.1.2 = q.2.2 := Subtype.ext ((toWeakSpace ℝ (L2Ctrl m T)).symm.injective hctrl_eq)
    have h1 : q.1.1 = q.2.1 :=
      Subtype.ext ((mem_singleton_iff.mp q.1.1.2).trans (mem_singleton_iff.mp q.2.1.2).symm)
    exact Prod.ext h1 h2
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [← hγ₂_fst, ← hγ₂_snd, Measure.fst, Measure.snd]
  exact Measure.map_congr hae_fst_snd

/-- Existence and uniqueness of the optimal transport plan for `ROT` when $\Omega = \{x_0\}$ and
the dynamics are LTI. -/
theorem existsUnique_minimizer_rot_lti {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) (x₀ : State d)
    {U : Set (Ctrl m)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet (ltiDrift A) (ltiCtrl B) T {x₀} U))
    (hfin : volume (reachableSet (ltiDrift A) (ltiCtrl B) T {x₀} U) < ⊤) :
    ∃! P : ProbabilityMeasure (ControlDomain d m T {x₀} U),
      IsMinOn (rotEnergy (ltiDrift A) (ltiCtrl B) T hT (hasSmoothLinearGrowth_lti A B)
        hU_comp hU_conv hpos hfin) univ P := by
  obtain ⟨P, hP, -⟩ := exists_minimizer_rot hT (hasSmoothLinearGrowth_lti A B)
    (singleton_nonempty x₀) isCompact_singleton hU_ne hU_comp hU_conv hpos hfin
  exact ⟨P, hP, fun Q hQ ↦ unique_minimizer_rot_lti A B hT x₀ hU_ne hU_comp hU_conv hpos hfin hQ hP⟩

end LTIUniqueness

/-! ### Part 2: Vectorized $N$-Particle Adjoint ODE and Objective Gradients (Appendix B) -/

section VectorizedAdjointAndGradients

/-- Stacked $N$-particle forward state trajectories $x_i(t) = \mathrm{traj}(x_{i,0}, u_i)(t)$. -/
noncomputable def vecStateSol {d m N : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (x₀ : Fin N → State d)
    (u : Fin N → L2Ctrl m T) : Fin N → ℝ → State d :=
  fun i ↦ traj f₀ f T (x₀ i) (u i)

/-- Partial gradient $\nabla_{x_i} \Psi(x_N(T)) \in \mathbb{R}^d$ obtained via Riesz
representation of `fderiv ℝ Ψ xT` restricted to coordinate `i`. -/
noncomputable def terminalGradCoord {d N : ℕ} (Ψ : (Fin N → State d) → ℝ)
    (xT : Fin N → State d) (i : Fin N) : State d :=
  (InnerProductSpace.toDual ℝ (State d)).symm
    ((fderiv ℝ Ψ xT).comp (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ State d) i))

theorem inner_terminalGradCoord {d N : ℕ} (Ψ : (Fin N → State d) → ℝ)
    (xT : Fin N → State d) (i : Fin N) (v : State d) :
    inner ℝ (terminalGradCoord Ψ xT i) v = fderiv ℝ Ψ xT (Pi.single i v) := by
  dsimp only [terminalGradCoord]
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Vectorized backward adjoint trajectories `vecAdjointSol` solving `\eqref{eq:adjN}` with
terminal condition $p_i(T) = \nabla_{x_i} \Psi(x_N(T))$. -/
noncomputable def vecAdjointSol {d m N : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (Ψ : (Fin N → State d) → ℝ)
    (x₀ : Fin N → State d) (u : Fin N → L2Ctrl m T) : Fin N → ℝ → State d :=
  let xT : Fin N → State d := fun i ↦ vecStateSol f₀ f T x₀ u i T
  fun i ↦ adjointSol f₀ f T (x₀ i) (u i) (terminalGradCoord Ψ xT i)

theorem vecAdjointSol_terminal {d m N : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (Ψ : (Fin N → State d) → ℝ) (x₀ : Fin N → State d) (u : Fin N → L2Ctrl m T) (i : Fin N) :
    vecAdjointSol f₀ f T Ψ x₀ u i T =
      terminalGradCoord Ψ (fun j ↦ vecStateSol f₀ f T x₀ u j T) i :=
  adjointSol_terminal hT hf (x₀ i) (u i) _

theorem vecAdjointSol_eq_add_intervalIntegral {d m N : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (Ψ : (Fin N → State d) → ℝ) (x₀ : Fin N → State d) (u : Fin N → L2Ctrl m T) (i : Fin N) :
    ∀ t ∈ Icc 0 T,
      vecAdjointSol f₀ f T Ψ x₀ u i t =
        terminalGradCoord Ψ (fun j ↦ vecStateSol f₀ f T x₀ u j T) i +
          ∫ s in t..T,
            (stateJacobian f₀ f (vecStateSol f₀ f T x₀ u i s) (u i s)).adjoint
              (vecAdjointSol f₀ f T Ψ x₀ u i s) :=
  adjointSol_eq_add_intervalIntegral hT hf (x₀ i) (u i) _

theorem vecAdjointSol_ae_hasDerivAt {d m N : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (Ψ : (Fin N → State d) → ℝ) (x₀ : Fin N → State d) (u : Fin N → L2Ctrl m T) (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (vecAdjointSol f₀ f T Ψ x₀ u i)
        (-((stateJacobian f₀ f (vecStateSol f₀ f T x₀ u i t) (u i t)).adjoint
          (vecAdjointSol f₀ f T Ψ x₀ u i t))) t :=
  adjointSol_ae_hasDerivAt hT hf (x₀ i) (u i) _

/-- Vectorized $N$-particle objective $J(\mathbf{x}_0, \mathbf{u}) = \frac{1}{N} \sum_{i=1}^N
\|u_i\|_{L^2}^2 + \Psi(\mathbf{x}(T))$. -/
noncomputable def vecObjective {d m N : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (Ψ : (Fin N → State d) → ℝ)
    (x₀ : Fin N → State d) (u : Fin N → L2Ctrl m T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2 + Ψ (fun i ↦ vecStateSol f₀ f T x₀ u i T)

/-- **Appendix B gradient with respect to initial positions `\eqref{eq:gradsN}`**: for any
`DifferentiableAt` terminal cost $\Psi$, the Fréchet derivative of `vecObjective` with respect to
$\mathbf{x}_0$ at $(\mathbf{x}_0, \mathbf{u})$ sends $\delta\mathbf{x}_0$ to
$\sum_{i=1}^N \langle p_i(0), \delta x_{0,i} \rangle$. -/
theorem hasFDerivAt_vecObjective_initial {d m N : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ψ : (Fin N → State d) → ℝ} (x₀ : Fin N → State d) (u : Fin N → L2Ctrl m T)
    (hΨ : DifferentiableAt ℝ Ψ (fun i ↦ vecStateSol f₀ f T x₀ u i T)) :
    HasFDerivAt (fun x₀' ↦ vecObjective f₀ f T Ψ x₀' u)
      (∑ i : Fin N,
        (innerSL ℝ (vecAdjointSol f₀ f T Ψ x₀ u i 0)).comp (ContinuousLinearMap.proj i)) x₀ := by
  let xT : Fin N → State d := fun i ↦ vecStateSol f₀ f T x₀ u i T
  let E_init : (Fin N → State d) → (Fin N → State d) := fun x₀' i ↦ traj f₀ f T (x₀' i) (u i) T
  let DE_init : (Fin N → State d) →L[ℝ] (Fin N → State d) :=
    ContinuousLinearMap.pi fun i ↦
      (fderiv ℝ (fun y₀ ↦ traj f₀ f T y₀ (u i) T) (x₀ i)).comp (ContinuousLinearMap.proj i)
  have hE_fderiv : HasFDerivAt E_init DE_init x₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have htraj := hasFDerivAt_traj_initial hT hf (x₀ i) (u i)
    rw [← htraj.fderiv] at htraj
    exact htraj.comp x₀
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ State d) i).hasFDerivAt
  have hΨ_comp : HasFDerivAt (fun x₀' ↦ Ψ (E_init x₀')) ((fderiv ℝ Ψ xT).comp DE_init) x₀ :=
    hΨ.hasFDerivAt.comp x₀ hE_fderiv
  have hJ : HasFDerivAt (fun x₀' ↦ vecObjective f₀ f T Ψ x₀' u)
      ((fderiv ℝ Ψ xT).comp DE_init) x₀ :=
    hΨ_comp.const_add ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2)
  have hclm_eq : (fderiv ℝ Ψ xT).comp DE_init =
      ∑ i : Fin N,
        (innerSL ℝ (vecAdjointSol f₀ f T Ψ x₀ u i 0)).comp (ContinuousLinearMap.proj i) := by
    ext δx₀
    simp only [ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply]
    have h_sum_single := ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin N ↦ State d)
      (fderiv ℝ Ψ xT) (DE_init δx₀)
    rw [← h_sum_single]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change fderiv ℝ Ψ xT (Pi.single i (DE_init δx₀ i)) = _
    rw [← inner_terminalGradCoord Ψ xT i (DE_init δx₀ i)]
    dsimp only [DE_init, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    exact inner_fderiv_traj_initial hT hf (x₀ i) (u i) (terminalGradCoord Ψ xT i) (δx₀ i)
  rwa [hclm_eq] at hJ

/-- **Appendix B gradient with respect to controls `\eqref{eq:gradsN}`**: for any
`DifferentiableAt` terminal cost $\Psi$, the Fréchet derivative of `vecObjective` with respect to
$\mathbf{u}$ at $(\mathbf{x}_0, \mathbf{u})$ sends $\delta\mathbf{u}$ to
$\sum_{i=1}^N \langle \mathrm{adjCtrlGrad}_i + \frac{2}{N} u_i, \delta u_i \rangle_{L^2}$. -/
theorem hasFDerivAt_vecObjective_ctrl {d m N : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ψ : (Fin N → State d) → ℝ} (x₀ : Fin N → State d) (u : Fin N → L2Ctrl m T)
    (hΨ : DifferentiableAt ℝ Ψ (fun i ↦ vecStateSol f₀ f T x₀ u i T)) :
    HasFDerivAt (fun u' ↦ vecObjective f₀ f T Ψ x₀ u')
      (∑ i : Fin N,
        (innerSL ℝ (adjCtrlGrad f₀ f T (x₀ i) (u i)
          (terminalGradCoord Ψ (fun j ↦ vecStateSol f₀ f T x₀ u j T) i) +
          (2 / (N : ℝ)) • u i)).comp (ContinuousLinearMap.proj i)) u := by
  let xT : Fin N → State d := fun i ↦ vecStateSol f₀ f T x₀ u i T
  let E_ctrl : (Fin N → L2Ctrl m T) → (Fin N → State d) :=
    fun u' i ↦ traj f₀ f T (x₀ i) (u' i) T
  let DE_ctrl : (Fin N → L2Ctrl m T) →L[ℝ] (Fin N → State d) :=
    ContinuousLinearMap.pi fun i ↦
      (fderiv ℝ (fun v ↦ traj f₀ f T (x₀ i) v T) (u i)).comp (ContinuousLinearMap.proj i)
  have hE_fderiv : HasFDerivAt E_ctrl DE_ctrl u := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have htraj := hasFDerivAt_traj_ctrl hT hf (x₀ i) (u i)
    rw [← htraj.fderiv] at htraj
    exact htraj.comp u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ L2Ctrl m T) i).hasFDerivAt
  have hΨ_comp : HasFDerivAt (fun u' ↦ Ψ (E_ctrl u')) ((fderiv ℝ Ψ xT).comp DE_ctrl) u :=
    hΨ.hasFDerivAt.comp u hE_fderiv
  have h_norm_sum : HasFDerivAt (fun u' : Fin N → L2Ctrl m T ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u' i‖ ^ 2)
      ((N : ℝ)⁻¹ • ∑ i : Fin N, (2 • innerSL ℝ (u i)).comp (ContinuousLinearMap.proj i)) u := by
    refine HasFDerivAt.const_mul ?_ (N : ℝ)⁻¹
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ L2Ctrl m T)
      i).hasFDerivAt.norm_sq
  have hJ : HasFDerivAt (fun u' ↦ vecObjective f₀ f T Ψ x₀ u')
      (((N : ℝ)⁻¹ • ∑ i : Fin N, (2 • innerSL ℝ (u i)).comp (ContinuousLinearMap.proj i)) +
        (fderiv ℝ Ψ xT).comp DE_ctrl) u :=
    h_norm_sum.add hΨ_comp
  have hclm_eq :
      ((N : ℝ)⁻¹ • ∑ i : Fin N, (2 • innerSL ℝ (u i)).comp (ContinuousLinearMap.proj i)) +
        (fderiv ℝ Ψ xT).comp DE_ctrl =
      ∑ i : Fin N,
        (innerSL ℝ (adjCtrlGrad f₀ f T (x₀ i) (u i) (terminalGradCoord Ψ xT i) +
          (2 / (N : ℝ)) • u i)).comp (ContinuousLinearMap.proj i) := by
    ext δu
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
    have h_sum_single := ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin N ↦ State d)
      (fderiv ℝ Ψ xT) (DE_ctrl δu)
    rw [← h_sum_single]
    have h_adj : ∑ i : Fin N, (fderiv ℝ Ψ xT).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ State d) i) (DE_ctrl δu i) =
        ∑ i : Fin N, inner ℝ (adjCtrlGrad f₀ f T (x₀ i) (u i) (terminalGradCoord Ψ xT i))
          (δu i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change fderiv ℝ Ψ xT (Pi.single i (DE_ctrl δu i)) = _
      rw [← inner_terminalGradCoord Ψ xT i (DE_ctrl δu i)]
      dsimp only [DE_ctrl, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      exact inner_fderiv_traj_ctrl hT hf (x₀ i) (u i) (terminalGradCoord Ψ xT i) (δu i)
    rw [h_adj, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  rwa [hclm_eq] at hJ

/-- The mollified particle interaction terminal cost $\Psi_{\varepsilon,\delta,N}(\mathbf{x}_T) =
\frac{1}{N^2 \varepsilon} \sum_{i,j=1}^N K_\delta(x_{T,i} - x_{T,j})$. -/
noncomputable def particleInteractionCost {d N : ℕ} (k : SymmetricPositiveMollifier d)
    (ε δ : ℝ) (xT : Fin N → State d) : ℝ :=
  ((N : ℝ) ^ 2 * ε)⁻¹ *
    ∑ i : Fin N, ∑ j : Fin N, mollifiedInteractionKernel k δ (xT i - xT j)

theorem vecObjective_particleInteractionCost_eq {d m N : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (k : SymmetricPositiveMollifier d) (ε δ : ℝ) (pts : Fin N → ControlDomain d m T Ω U) :
    vecObjective f₀ f T (particleInteractionCost k ε δ) (fun i ↦ (pts i).1.1)
        (fun i ↦ (toWeakSpace ℝ (L2Ctrl m T)).symm (pts i).2.1) =
      particleEnergy f₀ f T k ε δ pts := by
  rfl

/-- Smoothness ($C^\infty$, hence $C^1$) of the mollified interaction kernel $K_\delta$. -/
theorem contDiff_mollifiedInteractionKernel {d : ℕ} (k : SymmetricPositiveMollifier d)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedInteractionKernel k δ) := by
  have hconv_eq : mollifiedInteractionKernel k δ =
      (mollifiedKernel k δ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifiedKernel k δ) := by
    ext w
    rw [← sub_zero w, mollifiedInteractionKernel_eq_integral k δ w 0]
    simp only [convolution, ContinuousLinearMap.mul_apply', sub_zero]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [mul_comm, show y - w = -(w - y) by abel, mollifiedKernel_even]
  have hcd_ker : ContDiff ℝ (⊤ : ℕ∞) (mollifiedKernel k δ) := by
    have hsm : ContDiff ℝ ∞ (fun y : State d ↦ δ⁻¹ • y) :=
      (δ⁻¹ • ContinuousLinearMap.id ℝ (State d)).contDiff
    exact contDiff_const.mul (k.contDiff_toFun.comp hsm)
  rw [hconv_eq]
  exact (mollifiedKernel_hasCompactSupport k hδ).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (mollifiedKernel_integrable k hδ).locallyIntegrable hcd_ker

/-- Smoothness ($C^1$) of `particleInteractionCost`. -/
theorem contDiff_particleInteractionCost {d N : ℕ} (k : SymmetricPositiveMollifier d)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (particleInteractionCost k ε δ (N := N)) := by
  have hker : ContDiff ℝ 1 (mollifiedInteractionKernel k δ) :=
    (contDiff_mollifiedInteractionKernel k hδ).of_le (by simp)
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  have hdiff_lin : ContDiff ℝ 1 (fun xT : Fin N → State d ↦ xT i - xT j) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ State d) i) -
      ContinuousLinearMap.proj j).contDiff).of_le le_top
  exact hker.comp hdiff_lin

end VectorizedAdjointAndGradients

/-! ### Part 3: Kantorovich Equivalence and Appendix C Erratum -/

section KantorovichEquivalence

/-- Minimum $L^2$-control transport cost
$c(x_0, x_T) = \inf \{ \|u\|_{L^2}^2 : u \in \mathcal{U},\, E(x_0, u) = x_T \}$ in
$[0, \infty]$. -/
noncomputable def ctrlTransportCost {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (U : Set (Ctrl m))
    (x₀ xT : State d) : ℝ≥0∞ :=
  ⨅ u ∈ admissibleControlSet m T U ∩ {u | endpointMap f₀ f T (x₀, u) = xT},
    ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm u‖ ^ 2)

theorem ctrlTransportCost_def {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (U : Set (Ctrl m)) (x₀ xT : State d) :
    ctrlTransportCost f₀ f T U x₀ xT =
      ⨅ u ∈ admissibleControlSet m T U ∩ {u | endpointMap f₀ f T (x₀, u) = xT},
        ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm u‖ ^ 2) := rfl

theorem ctrlTransportCost_le_of_mem {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {U : Set (Ctrl m)} {x₀ xT : State d}
    {u : WeakL2Ctrl m T} (huU : u ∈ admissibleControlSet m T U)
    (huE : endpointMap f₀ f T (x₀, u) = xT) :
    ctrlTransportCost f₀ f T U x₀ xT ≤
      ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm u‖ ^ 2) :=
  iInf₂_le u ⟨huU, huE⟩

theorem ctrlTransportCost_eq_top_of_empty {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {U : Set (Ctrl m)} {x₀ xT : State d}
    (h_empty : ∀ u ∈ admissibleControlSet m T U, endpointMap f₀ f T (x₀, u) ≠ xT) :
    ctrlTransportCost f₀ f T U x₀ xT = ⊤ := by
  dsimp only [ctrlTransportCost]
  exact iInf₂_eq_top.mpr fun u ⟨huU, huE⟩ ↦ absurd huE (h_empty u huU)

private lemma exists_min_norm_sq_subtype {d m : ℕ} {T : ℝ} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {E : AdmissibleCtrl m T U → State d} (hE : Continuous E) {xT : State d}
    (h_ne : (E ⁻¹' {xT}).Nonempty) :
    ∃ u₀ : AdmissibleCtrl m T U, E u₀ = xT ∧
      ∀ u : AdmissibleCtrl m T U, E u = xT →
        ‖(toWeakSpace ℝ (L2Ctrl m T)).symm u₀.1‖ ^ 2 ≤
          ‖(toWeakSpace ℝ (L2Ctrl m T)).symm u.1‖ ^ 2 := by
  have : CompactSpace (AdmissibleCtrl m T U) := compactSpace_admissibleCtrl hU_comp hU_conv
  have hS_closed : IsClosed (E ⁻¹' {xT}) := isClosed_singleton.preimage hE
  have hg_lsc : LowerSemicontinuous
      (fun u : AdmissibleCtrl m T U ↦ ‖(toWeakSpace ℝ (L2Ctrl m T)).symm u.1‖ ^ 2) :=
    lowerSemicontinuous_norm_sq_weakL2.comp continuous_subtype_val
  obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
    (hg_lsc.lowerSemicontinuousOn (E ⁻¹' {xT})).exists_isMinOn h_ne hS_closed.isCompact
  exact ⟨u₀, hu₀S, fun u hu ↦ hu₀_min hu⟩

/-- Whenever `ctrlTransportCost f₀ f T U x₀ xT < ⊤`, the infimum is attained by an admissible
weak-$L^2$ control. -/
theorem exists_optimal_ctrl_of_ctrlTransportCost_lt_top {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {x₀ xT : State d} (hlt : ctrlTransportCost f₀ f T U x₀ xT < ⊤) :
    ∃ u : AdmissibleCtrl m T U, endpointMap f₀ f T (x₀, u.1) = xT ∧
      ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm u.1‖ ^ 2) =
        ctrlTransportCost f₀ f T U x₀ xT := by
  let E_u : AdmissibleCtrl m T U → State d :=
    (fun p : State d × AdmissibleCtrl m T U ↦ endpointMap f₀ f T (p.1, p.2.1)) ∘
      (fun u : AdmissibleCtrl m T U ↦ (x₀, u))
  have hS_ne : (E_u ⁻¹' {xT}).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    exact hlt.ne (ctrlTransportCost_eq_top_of_empty fun u huU huE ↦ by
      have : (⟨u, huU⟩ : AdmissibleCtrl m T U) ∈ E_u ⁻¹' {xT} := huE
      rw [hne] at this
      exact this)
  have hcont_u : Continuous E_u :=
    (continuous_endpointMap_subtype hT hf hU_comp hU_conv).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨u₀, hu₀_end, hu₀_min⟩ := exists_min_norm_sq_subtype hU_comp hU_conv hcont_u hS_ne
  have hle_inf : ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm u₀.1‖ ^ 2) ≤
      ctrlTransportCost f₀ f T U x₀ xT := by
    dsimp only [ctrlTransportCost]
    refine le_iInf₂ fun v hv ↦ ENNReal.ofReal_le_ofReal ?_
    exact hu₀_min ⟨v, hv.1⟩ hv.2
  exact ⟨u₀, hu₀_end, hle_inf.antisymm (ctrlTransportCost_le_of_mem (u := u₀.1) u₀.2 hu₀_end)⟩

/-- Joint lower semicontinuity of `ctrlTransportCost f₀ f T U` on `State d × State d`. -/
theorem lowerSemicontinuous_ctrlTransportCost {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    LowerSemicontinuous (fun p : State d × State d ↦ ctrlTransportCost f₀ f T U p.1 p.2) := by
  have : CompactSpace (AdmissibleCtrl m T U) := compactSpace_admissibleCtrl hU_comp hU_conv
  have : PolishSpace (AdmissibleCtrl m T U) := polishSpace_admissibleCtrl hU_comp hU_conv
  let _ : MetricSpace (AdmissibleCtrl m T U) := TopologicalSpace.completelyMetrizableMetric _
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rw [← isSeqClosed_iff_isClosed]
  intro p_seq p hp_mem hlim
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha_lt
  · change ctrlTransportCost f₀ f T U p.1 p.2 ≤ ⊤
    exact le_top
  · have hlt_n : ∀ n, ctrlTransportCost f₀ f T U (p_seq n).1 (p_seq n).2 < ⊤ := fun n ↦
      (hp_mem n).trans_lt ha_lt
    choose u_seq hu_end hu_cost using fun n ↦
      exists_optimal_ctrl_of_ctrlTransportCost_lt_top hT hf hU_comp hU_conv (hlt_n n)
    obtain ⟨u₀, -, φ, hφ_mono, hu_lim⟩ := isCompact_univ.isSeqCompact fun n ↦ mem_univ (u_seq n)
    have hp_sub : Tendsto (fun n ↦ p_seq (φ n)) atTop (𝓝 p) := hlim.comp hφ_mono.tendsto_atTop
    have h_end_eq : endpointMap f₀ f T (p.1, u₀.1) = p.2 := by
      have hpair : Tendsto (fun n ↦ ((p_seq (φ n)).1, u_seq (φ n))) atTop (𝓝 (p.1, u₀)) :=
        ((continuous_fst.tendsto p).comp hp_sub).prodMk_nhds hu_lim
      have h1 : Tendsto (fun n ↦ endpointMap f₀ f T ((p_seq (φ n)).1, (u_seq (φ n)).1)) atTop
          (𝓝 (endpointMap f₀ f T (p.1, u₀.1))) :=
        ((continuous_endpointMap_subtype hT hf hU_comp hU_conv).tendsto (p.1, u₀)).comp hpair
      have h2 : Tendsto (fun n ↦ endpointMap f₀ f T ((p_seq (φ n)).1, (u_seq (φ n)).1)) atTop
          (𝓝 p.2) := by
        simp_rw [hu_end]
        exact (continuous_snd.tendsto p).comp hp_sub
      exact tendsto_nhds_unique h1 h2
    have h_sublevel_closed :
        IsClosed {u : AdmissibleCtrl m T U |
          ‖(toWeakSpace ℝ (L2Ctrl m T)).symm u.1‖ ^ 2 ≤ a.toReal} :=
      (lowerSemicontinuous_iff_isClosed_preimage.mp
        (lowerSemicontinuous_norm_sq_weakL2.comp continuous_subtype_val)) a.toReal
    have hu_in_sub : ∀ n, ‖(toWeakSpace ℝ (L2Ctrl m T)).symm (u_seq (φ n)).1‖ ^ 2 ≤ a.toReal :=
      fun n ↦ by
      have h1 : ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm (u_seq (φ n)).1‖ ^ 2) ≤
          ENNReal.ofReal a.toReal := by
        rw [ENNReal.ofReal_toReal ha_lt.ne]
        exact (hu_cost (φ n)).symm ▸ hp_mem (φ n)
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    have hu₀_le : ‖(toWeakSpace ℝ (L2Ctrl m T)).symm u₀.1‖ ^ 2 ≤ a.toReal :=
      h_sublevel_closed.mem_of_tendsto hu_lim (Eventually.of_forall hu_in_sub)
    have hcost_le : ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm u₀.1‖ ^ 2) ≤ a := by
      rw [← ENNReal.ofReal_toReal ha_lt.ne]
      exact ENNReal.ofReal_le_ofReal hu₀_le
    exact (ctrlTransportCost_le_of_mem u₀.2 h_end_eq).trans hcost_le

/-- Map `(x₀, u) ↦ (x₀, E(x₀, u))` from `ControlDomain d m T Ω U` into `State d × State d`. -/
noncomputable def kantorovichMap {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (p : ControlDomain d m T Ω U) : State d × State d :=
  (p.1.1, endpointOnDomain f₀ f T p)

theorem continuous_kantorovichMap {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    Continuous (kantorovichMap f₀ f T (Ω := Ω) (U := U)) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_endpointOnDomain hT hf hU_comp hU_conv)

/-- Pushforward transport plan `(x₀, E(x₀, u))_# P` on `State d × State d`. -/
noncomputable def kantorovichPushforward {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    ProbabilityMeasure (State d × State d) :=
  ⟨(P : Measure (ControlDomain d m T Ω U)).map (kantorovichMap f₀ f T),
    ⟨by
      rw [Measure.map_apply (continuous_kantorovichMap hT hf hU_comp hU_conv).measurable
        MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

theorem kantorovichPushforward_fst {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    (kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P : Measure (State d × State d)).fst =
      (P : Measure (ControlDomain d m T Ω U)).map (fun p ↦ p.1.1) := by
  have hm := (continuous_kantorovichMap hT hf hU_comp hU_conv (Ω := Ω)).measurable
  change ((kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P :
    Measure (State d × State d)).map Prod.fst) = _
  rw [kantorovichPushforward, ProbabilityMeasure.coe_mk, Measure.map_map measurable_fst hm]
  rfl

theorem kantorovichPushforward_fst_compl {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ_meas : MeasurableSet Ω) {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    (kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P :
        Measure (State d × State d)).fst Ωᶜ = 0 := by
  rw [kantorovichPushforward_fst hT hf hU_comp hU_conv P,
    Measure.map_apply (f := fun p : ControlDomain d m T Ω U ↦ p.1.1)
      (continuous_subtype_val.comp continuous_fst).measurable hΩ_meas.compl]
  have hpre : ((fun p : ControlDomain d m T Ω U ↦ p.1.1) ⁻¹' Ωᶜ) = ∅ := by
    ext p
    simp [p.1.2]
  simp [hpre]

theorem kantorovichPushforward_snd {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    (kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P : Measure (State d × State d)).snd =
      (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P : Measure (State d)) := by
  have hm := (continuous_kantorovichMap hT hf hU_comp hU_conv (Ω := Ω)).measurable
  change ((kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P :
    Measure (State d × State d)).map Prod.snd) = _
  rw [kantorovichPushforward, ProbabilityMeasure.coe_mk, pushforwardEndpoint_toMeasure,
    Measure.map_map measurable_snd hm]
  rfl

/-- Kantorovich transport cost functional $\int c(x_0, x_T)\,d\gamma(x_0, x_T)$ in
$[0, \infty]$. -/
noncomputable def kantorovichCost {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (U : Set (Ctrl m))
    (γ : Measure (State d × State d)) : ℝ≥0∞ :=
  ∫⁻ q : State d × State d, ctrlTransportCost f₀ f T U q.1 q.2 ∂γ

/-- **Forward inequality (`\eqref{eq:ROT_kant}`)**: for any dynamical transport plan $P$, the
Kantorovich cost of `(x₀, E(x₀, u))_# P` is at most the `ROT` control cost of $P$. -/
theorem kantorovichCost_le_controlCost {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    kantorovichCost f₀ f T U
        (kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P : Measure (State d × State d)) ≤
      controlCost T P := by
  have hm_cost : Measurable (fun q : State d × State d ↦ ctrlTransportCost f₀ f T U q.1 q.2) :=
    (lowerSemicontinuous_ctrlTransportCost hT hf hU_comp hU_conv).measurable
  have hm_map : Measurable (kantorovichMap f₀ f T (Ω := Ω) (U := U)) :=
    (continuous_kantorovichMap hT hf hU_comp hU_conv).measurable
  rw [kantorovichCost, kantorovichPushforward, ProbabilityMeasure.coe_mk,
    lintegral_map hm_cost hm_map, controlCost_def]
  exact lintegral_mono fun p ↦ ctrlTransportCost_le_of_mem p.2.2 rfl

/-- **Measurable lifting without control uniqueness**: every finite-cost Kantorovich plan $\gamma$
whose first marginal is supported on $\Omega$ lifts to a dynamical plan $P$ on
`ControlDomain d m T Ω U` pushing forward to $\gamma$ with equal transport cost. -/
theorem exists_plan_of_kantorovich_lt_top {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsCompact Ω)
    {U : Set (Ctrl m)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (γ : ProbabilityMeasure (State d × State d))
    (hγ_fst : (γ : Measure (State d × State d)).fst Ωᶜ = 0)
    (hγ_lt : kantorovichCost f₀ f T U γ < ⊤) :
    ∃ P : ProbabilityMeasure (ControlDomain d m T Ω U),
      kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P = γ ∧
        controlCost T P = kantorovichCost f₀ f T U γ := by
  classical
  have : CompactSpace (AdmissibleCtrl m T U) := compactSpace_admissibleCtrl hU_comp hU_conv
  have : PolishSpace (AdmissibleCtrl m T U) := polishSpace_admissibleCtrl hU_comp hU_conv
  have : Nonempty (AdmissibleCtrl m T U) := nonempty_admissibleCtrl hU_ne
  let Φ : State d × State d → Set (AdmissibleCtrl m T U) := fun q ↦
    {u | endpointMap f₀ f T (q.1, u.1) = q.2 ∧
      ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm u.1‖ ^ 2) ≤
        ctrlTransportCost f₀ f T U q.1 q.2}
  have hΦ_graph : MeasurableSet (SetValuedMap.graph Φ) := by
    have h_eq : SetValuedMap.graph Φ =
        {p : (State d × State d) × AdmissibleCtrl m T U |
          endpointMap f₀ f T (p.1.1, p.2.1) = p.1.2} ∩
        {p : (State d × State d) × AdmissibleCtrl m T U |
          ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2) ≤
            ctrlTransportCost f₀ f T U p.1.1 p.1.2} := by
      ext ⟨q, u⟩
      simp [Φ, SetValuedMap.mem_graph_iff]
    rw [h_eq]
    refine MeasurableSet.inter ?_ ?_
    · let g : (State d × State d) × AdmissibleCtrl m T U → State d :=
        fun p ↦ endpointMap f₀ f T (p.1.1, p.2.1) - p.1.2
      have hg_cont : Continuous g :=
        ((continuous_endpointMap_subtype hT hf hU_comp hU_conv).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
          (continuous_snd.comp continuous_fst)
      have hset : {p : (State d × State d) × AdmissibleCtrl m T U |
          endpointMap f₀ f T (p.1.1, p.2.1) = p.1.2} = g ⁻¹' {0} := by
        ext p
        simp [g, sub_eq_zero]
      exact hset ▸ (isClosed_singleton.preimage hg_cont).measurableSet
    · have h_lhs : Measurable (fun p : (State d × State d) × AdmissibleCtrl m T U ↦
          ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2)) :=
        ((lowerSemicontinuous_norm_sq_weakL2.comp continuous_subtype_val).measurable.comp
          continuous_snd.measurable).ennreal_ofReal
      have h_rhs : Measurable (fun p : (State d × State d) × AdmissibleCtrl m T U ↦
          ctrlTransportCost f₀ f T U p.1.1 p.1.2) :=
        (lowerSemicontinuous_ctrlTransportCost hT hf hU_comp hU_conv).measurable.comp
          continuous_fst.measurable
      exact measurableSet_le h_lhs h_rhs
  have hΦ_ne : ∀ᵐ q ∂(γ : Measure (State d × State d)), (Φ q).Nonempty := by
    have hae_lt := ae_lt_top
      (lowerSemicontinuous_ctrlTransportCost hT hf hU_comp hU_conv).measurable hγ_lt.ne
    filter_upwards [hae_lt] with q hq
    obtain ⟨u, huE, huC⟩ := exists_optimal_ctrl_of_ctrlTransportCost_lt_top hT hf hU_comp hU_conv hq
    exact ⟨u, huE, huC.le⟩
  obtain ⟨u_sel, hu_meas, hu_ae⟩ :=
    MeasureTheory.exists_measurable_ae_mem_of_measurableSet_graph (γ : Measure _) hΦ_graph hΦ_ne
  obtain ⟨x_def, hx_def⟩ := hΩ_ne
  let lift : State d × State d → ControlDomain d m T Ω U := fun q ↦
    (⟨if q.1 ∈ Ω then q.1 else x_def, by
      split_ifs with h
      · exact h
      · exact hx_def⟩, u_sel q)
  have hlift_meas : Measurable lift := by
    have hpre_m : MeasurableSet (Prod.fst ⁻¹' Ω : Set (State d × State d)) :=
      measurable_fst hΩ_comp.measurableSet
    have h1 : Measurable (fun q : State d × State d ↦ (lift q).1.1) := by
      change Measurable (fun q : State d × State d ↦ if q ∈ Prod.fst ⁻¹' Ω then q.1 else x_def)
      exact Measurable.ite hpre_m measurable_fst measurable_const
    exact (Measurable.subtype_mk h1).prodMk hu_meas
  let P : ProbabilityMeasure (ControlDomain d m T Ω U) :=
    ⟨(γ : Measure (State d × State d)).map lift, inferInstance⟩
  have hfst_ae : ∀ᵐ q ∂(γ : Measure (State d × State d)), q.1 ∈ Ω := by
    have h0 : (γ : Measure (State d × State d)) {q | q.1 ∉ Ω} = 0 := by
      change (γ : Measure (State d × State d)) (Prod.fst ⁻¹' Ωᶜ) = 0
      rw [← Measure.map_apply measurable_fst hΩ_comp.measurableSet.compl]
      exact hγ_fst
    exact ae_iff.mpr h0
  have h_inv_ae : ∀ᵐ q ∂(γ : Measure (State d × State d)),
      kantorovichMap f₀ f T (lift q) = q := by
    filter_upwards [hfst_ae, hu_ae] with q hqΩ hqu
    refine Prod.ext ?_ ?_
    · dsimp only [kantorovichMap, lift]
      split_ifs
      · rfl
    · dsimp only [kantorovichMap, lift]
      rw [endpointOnDomain_apply]
      split_ifs
      · exact hqu.1
  have hP_push : kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P = γ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [kantorovichPushforward, ProbabilityMeasure.coe_mk]
    dsimp only [P]
    rw [ProbabilityMeasure.coe_mk,
      Measure.map_map (continuous_kantorovichMap hT hf hU_comp hU_conv).measurable hlift_meas]
    exact (Measure.map_congr h_inv_ae).trans Measure.map_id
  refine ⟨P, hP_push, le_antisymm ?_ ?_⟩
  · have hm_P : Measurable (fun p : ControlDomain d m T Ω U ↦
        ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2)) :=
      ((lowerSemicontinuous_norm_sq_weakL2.comp continuous_subtype_val).measurable.comp
        continuous_snd.measurable).ennreal_ofReal
    rw [controlCost_def]
    dsimp only [P]
    rw [ProbabilityMeasure.coe_mk, lintegral_map hm_P hlift_meas, kantorovichCost]
    exact lintegral_mono_ae (hu_ae.mono fun _ hqu ↦ hqu.2)
  · rw [← hP_push]
    exact kantorovichCost_le_controlCost hT hf hU_comp hU_conv P

/-- **Appendix C Equivalence (`\eqref{eq:ROT_kant}`)**: the infimum of `rotEnergy` over dynamical
plans on `ControlDomain d m T Ω U` equals the infimum of `kantorovichCost` over joint measures on
`State d × State d` whose first marginal is supported on $\Omega$ (`fst Ωᶜ = 0`) and whose second
marginal equals the uniform target measure $m_R$. -/
theorem inf_rot_eq_inf_kantorovich {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsCompact Ω)
    {U : Set (Ctrl m)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    (⨅ P : ProbabilityMeasure (ControlDomain d m T Ω U),
      rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P) =
      ⨅ γ ∈ {γ : ProbabilityMeasure (State d × State d) |
        (γ : Measure (State d × State d)).fst Ωᶜ = 0 ∧
        (γ : Measure (State d × State d)).snd =
          (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d))},
        kantorovichCost f₀ f T U γ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun γ ⟨hγ_fst, hγ_snd⟩ ↦ ?_
    rcases eq_or_lt_of_le (le_top : kantorovichCost f₀ f T U γ ≤ ⊤) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨P, hP_push, hP_cost⟩ := exists_plan_of_kantorovich_lt_top hT hf hΩ_ne hΩ_comp
        hU_ne hU_comp hU_conv γ hγ_fst hlt
      refine (iInf_le _ P).trans ?_
      have h_push_eq : pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P =
          uniformReachableMeasure f₀ f T Ω U hpos hfin := by
        refine ProbabilityMeasure.toMeasure_injective ?_
        rw [← kantorovichPushforward_snd hT hf hU_comp hU_conv P, hP_push, hγ_snd]
      rw [rotEnergy_def, h_push_eq, barrierEnergy_eq_zero_iff.mpr rfl, add_zero, hP_cost]
  · refine le_iInf fun P ↦ ?_
    by_cases h_eq : pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P =
        uniformReachableMeasure f₀ f T Ω U hpos hfin
    · rw [rotEnergy_def, barrierEnergy_eq_zero_iff.mpr h_eq, add_zero]
      let γ := kantorovichPushforward f₀ f T hT hf hU_comp hU_conv P
      have hγ_fst : (γ : Measure (State d × State d)).fst Ωᶜ = 0 :=
        kantorovichPushforward_fst_compl hT hf hΩ_comp.measurableSet hU_comp hU_conv P
      have hγ_snd : (γ : Measure (State d × State d)).snd =
          (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) := by
        dsimp only [γ]; rw [kantorovichPushforward_snd hT hf hU_comp hU_conv P, h_eq]
      exact (iInf₂_le γ ⟨hγ_fst, hγ_snd⟩).trans (kantorovichCost_le_controlCost hT hf hU_comp
        hU_conv P)
    · rw [rotEnergy_def, barrierEnergy_eq_top_of_ne h_eq, add_top]; exact le_top

/-! #### Appendix C Erratum Counterexample: Full-State Marginals vs $\Omega$-Supported Marginals -/

private noncomputable def unitVec1 : State 1 :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)

private lemma unitVec1_norm : ‖unitVec1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [unitVec1]

private lemma eq_apply_smul_unitVec1 (v : State 1) : (v.ofLp 0) • unitVec1 = v := by
  ext j; fin_cases j; simp [unitVec1]

private lemma integrator1_hasSmoothLinearGrowth :
    HasSmoothLinearGrowth (d := 1) (m := 1) (fun _ ↦ 0) (fun _ _ ↦ unitVec1) where
  contDiff_drift := contDiff_const
  contDiff_ctrl := fun _ ↦ contDiff_const
  linear_growth := by
    refine ⟨1, zero_lt_one, fun x ↦ by rw [norm_zero, one_mul]; linarith [norm_nonneg x],
      fun _ x ↦ ?_⟩
    have hn : ‖unitVec1‖ = 1 := unitVec1_norm
    have hx : 0 ≤ ‖x‖ := norm_nonneg x
    linarith

private lemma integrator1_traj_eq (x₀ : State 1) (u : L2Ctrl 1 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    traj (fun _ ↦ (0 : State 1)) (fun _ _ ↦ unitVec1) 1 x₀ u t =
      x₀ + (∫ s in (0 : ℝ)..t, ((u s).ofLp 0)) • unitVec1 := by
  let f₀ : State 1 → State 1 := fun _ ↦ 0
  let f : Fin 1 → State 1 → State 1 := fun _ _ ↦ unitVec1
  have hf := integrator1_hasSmoothLinearGrowth
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hu0_int : IntegrableOn (fun s ↦ (u s).ofLp 0) (Icc (0 : ℝ) 1) volume := by
    refine (((Lp.memLp u).integrable one_le_two).norm).mono' ?_ ?_
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (u s) 0
  have hu0_full : IntervalIntegrable (fun s ↦ (u s).ofLp 0) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu0_int
  have hu0_ii : IntervalIntegrable (fun s ↦ (u s).ofLp 0) volume 0 t :=
    hu0_full.mono_set (by simpa [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using
      Icc_subset_Icc_right ht.2)
  rw [traj_eq_integral zero_le_one hf x₀ u t ht]
  congr 1
  let L : ℝ →L[ℝ] State 1 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) unitVec1
  have h_congr : ∫ s in (0 : ℝ)..t,
        controlAffineField f₀ f (traj f₀ f 1 x₀ u s) (u s) =
      ∫ s in (0 : ℝ)..t, L ((u s).ofLp 0) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [controlAffineField_def, f₀, f, L]
  rw [h_congr, L.intervalIntegral_comp_comm hu0_ii]
  rfl

private lemma integrator1_reachableSet :
    reachableSet (fun _ ↦ (0 : State 1)) (fun _ _ ↦ unitVec1) 1 {0}
        (Metric.closedBall (0 : Ctrl 1) 1) =
      Metric.closedBall (0 : State 1) 1 := by
  let f₀ : State 1 → State 1 := fun _ ↦ 0
  let f : Fin 1 → State 1 → State 1 := fun _ _ ↦ unitVec1
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  ext xT
  simp only [reachableSet_def, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x₀, rfl, u, huU, rfl⟩
    let u₀ : L2Ctrl 1 1 := (toWeakSpace ℝ (L2Ctrl 1 1)).symm u
    rw [endpointMap_apply, integrator1_traj_eq 0 u₀ ⟨zero_le_one, le_rfl⟩, zero_add,
      Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, unitVec1_norm, mul_one]
    have hae_le : (fun s ↦ ‖(u₀ s).ofLp 0‖) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [(mem_admissibleControlSet_iff.mp huU)] with s hs
      rw [Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (u₀ s) 0).trans (by simpa [dist_zero_right] using hs)
    have hu0_int : IntegrableOn (fun s ↦ ‖(u₀ s).ofLp 0‖) (Icc 0 1) := by
      refine (((Lp.memLp u₀).integrable one_le_two).norm).mono' ?_ ?_
      · exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u₀)).norm
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
        rw [norm_norm, Real.norm_eq_abs]; exact PiLp.norm_apply_le (u₀ s) 0
    have h_ii_1 : IntervalIntegrable (fun s ↦ ‖(u₀ s).ofLp 0‖) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu0_int
    calc |∫ s in (0 : ℝ)..1, (u₀ s).ofLp 0|
      _ ≤ ∫ s in (0 : ℝ)..1, ‖(u₀ s).ofLp 0‖ :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _s in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_ae_restrict zero_le_one h_ii_1
            intervalIntegrable_const hae_le
      _ = 1 := by simp
  · intro hxT
    have hu_mem : MemLp (fun _ : ℝ ↦ (xT : Ctrl 1)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      memLp_const xT
    let u₀ : L2Ctrl 1 1 := hu_mem.toLp _
    let u : WeakL2Ctrl 1 1 := toWeakSpace ℝ (L2Ctrl 1 1) u₀
    refine ⟨0, rfl, u, ?_, ?_⟩
    · rw [mem_admissibleControlSet_iff]
      filter_upwards [hu_mem.coeFn_toLp] with s hs
      have heq : (toWeakSpace ℝ (L2Ctrl 1 1)).symm u s = u₀ s := rfl
      rw [heq, hs]; exact hxT
    · rw [endpointMap_apply]
      change traj f₀ f 1 0 u₀ 1 = xT
      rw [integrator1_traj_eq 0 u₀ ⟨zero_le_one, le_rfl⟩, zero_add]
      have hae_eq : (fun s ↦ (u₀ s).ofLp 0) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun _ ↦ xT.ofLp 0 := by
        filter_upwards [hu_mem.coeFn_toLp] with s hs
        change (MemLp.toLp (fun _ : ℝ ↦ (xT : Ctrl 1)) hu_mem s).ofLp 0 = xT.ofLp 0; rw [hs]
      have h_int : ∫ s in (0 : ℝ)..1, (u₀ s).ofLp 0 = xT.ofLp 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
          integral_congr_ae hae_eq, setIntegral_const, smul_eq_mul]
        simp [Real.volume_real_Icc]
      rw [h_int, eq_apply_smul_unitVec1]

/-- **Appendix C Erratum Witness**: if the first marginal of the Kantorovich relaxation is not
restricted to $\Omega$ (i.e. optimized over all $\gamma \in \mathcal{P}(\mathbb{R}^d \times
\mathbb{R}^d)$ with second marginal $m_R$), the infimum can be strictly smaller than the `ROT`
infimum: in dimension $1$ with $\dot{x} = u$, $T = 1$, $\Omega = \{0\}$, and $U = [-1, 1]$, the
diagonal coupling $(x \mapsto (x, x))_\# m_R$ achieves Kantorovich cost $0$, whereas every feasible
`ROT` plan has strictly positive cost. -/
theorem kantorovich_strict_lt_rot_on_full_state :
    ∃ (f₀ : State 1 → State 1) (f : Fin 1 → State 1 → State 1)
      (T : ℝ) (Ω : Set (State 1)) (U : Set (Ctrl 1))
      (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
      (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
      (hpos : 0 < volume (reachableSet f₀ f T Ω U))
      (hfin : volume (reachableSet f₀ f T Ω U) < ⊤),
      Ω.Nonempty ∧ IsCompact Ω ∧ U.Nonempty ∧
      (⨅ γ ∈ {γ : ProbabilityMeasure (State 1 × State 1) |
        (γ : Measure (State 1 × State 1)).snd =
          (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State 1))},
        kantorovichCost f₀ f T U γ) <
      ⨅ P : ProbabilityMeasure (ControlDomain 1 1 T Ω U),
        rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P := by
  let f₀ : State 1 → State 1 := fun _ ↦ 0
  let f : Fin 1 → State 1 → State 1 := fun _ _ ↦ unitVec1
  have hf := integrator1_hasSmoothLinearGrowth
  let Ω : Set (State 1) := {0}
  let U : Set (Ctrl 1) := Metric.closedBall 0 1
  have hΩ_ne : Ω.Nonempty := singleton_nonempty 0
  have hΩ_comp : IsCompact Ω := isCompact_singleton
  have hU_ne : U.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hU_comp : IsCompact U := isCompact_closedBall 0 1
  have hU_conv : Convex ℝ U := convex_closedBall 0 1
  have hR_eq : reachableSet f₀ f 1 Ω U = Metric.closedBall 0 1 := integrator1_reachableSet
  have hpos : 0 < volume (reachableSet f₀ f 1 Ω U) := by
    rw [hR_eq]
    exact (Metric.measure_ball_pos volume (0 : State 1) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hfin : volume (reachableSet f₀ f 1 Ω U) < ⊤ := by
    rw [hR_eq]; exact (isCompact_closedBall (0 : State 1) 1).measure_lt_top
  refine ⟨f₀, f, 1, Ω, U, zero_le_one, hf, hU_comp, hU_conv, hpos, hfin,
    hΩ_ne, hΩ_comp, hU_ne, ?_⟩
  let mR := uniformReachableMeasure f₀ f 1 Ω U hpos hfin
  let diag : State 1 → State 1 × State 1 := fun x ↦ (x, x)
  have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
  let γ_diag : ProbabilityMeasure (State 1 × State 1) :=
    ⟨(mR : Measure (State 1)).map diag, inferInstance⟩
  have hγ_snd : (γ_diag : Measure (State 1 × State 1)).snd = (mR : Measure (State 1)) := by
    change ((γ_diag : Measure (State 1 × State 1)).map Prod.snd) = (mR : Measure (State 1))
    dsimp only [γ_diag]
    rw [ProbabilityMeasure.coe_mk, Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id
  have hγ_cost : kantorovichCost f₀ f 1 U γ_diag = 0 := by
    have hm_cost : Measurable (fun q : State 1 × State 1 ↦ ctrlTransportCost f₀ f 1 U q.1 q.2) :=
      (lowerSemicontinuous_ctrlTransportCost zero_le_one hf hU_comp hU_conv).measurable
    rw [kantorovichCost]; dsimp only [γ_diag]
    rw [ProbabilityMeasure.coe_mk, lintegral_map hm_cost hdiag_meas]
    have hpt_zero : ∀ x : State 1, ctrlTransportCost f₀ f 1 U x x = 0 := fun x ↦ by
      refine le_antisymm ?_ bot_le
      have h0_mem : (0 : WeakL2Ctrl 1 1) ∈ admissibleControlSet 1 1 U := by
        rw [mem_admissibleControlSet_iff]
        filter_upwards [Lp.coeFn_zero (Ctrl 1) 2 (volume.restrict (Icc (0 : ℝ) 1))] with s hs
        change ((0 : L2Ctrl 1 1) s) ∈ U; rw [hs]; exact Metric.mem_closedBall_self zero_le_one
      have h0_end : endpointMap f₀ f 1 (x, 0) = x := by
        rw [endpointMap_apply]; change traj f₀ f 1 x (0 : L2Ctrl 1 1) 1 = x
        rw [integrator1_traj_eq x (0 : L2Ctrl 1 1) ⟨zero_le_one, le_rfl⟩]
        have hae0 : (fun s ↦ (((0 : L2Ctrl 1 1) s).ofLp 0)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
            0 := (Lp.coeFn_zero (Ctrl 1) 2 _).mono fun s hs ↦ by
          change ((0 : L2Ctrl 1 1) s).ofLp 0 = 0; rw [hs]; rfl
        have h_int0 : ∫ s in (0 : ℝ)..1, ((0 : L2Ctrl 1 1) s).ofLp 0 = 0 := by
          rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
            integral_congr_ae hae0]
          simp
        rw [h_int0, zero_smul, add_zero]
      simpa using ctrlTransportCost_le_of_mem h0_mem h0_end
    simp [diag, hpt_zero]
  have h_kant_zero : (⨅ γ ∈ {γ : ProbabilityMeasure (State 1 × State 1) |
      (γ : Measure (State 1 × State 1)).snd = (mR : Measure (State 1))},
      kantorovichCost f₀ f 1 U γ) = 0 :=
    le_antisymm ((iInf₂_le γ_diag hγ_snd).trans hγ_cost.le) bot_le
  let S : Set (State 1) := {x : State 1 | (1 / 2 : ℝ) ≤ ‖x‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 4) * (mR : Measure (State 1)) S
  have hc_pos : 0 < c := by
    let B : Set (State 1) := Metric.ball ((3 / 4 : ℝ) • unitVec1) (1 / 4)
    have hB_sub : B ⊆ reachableSet f₀ f 1 Ω U ∩ S := by
      intro x hx
      have hdist : ‖x - (3 / 4 : ℝ) • unitVec1‖ < 1 / 4 := by
        simpa only [B, Metric.mem_ball, dist_eq_norm] using hx
      have hcenter_norm : ‖(3 / 4 : ℝ) • unitVec1‖ = 3 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), unitVec1_norm, mul_one]
      have hx_le : ‖x‖ ≤ 1 := by
        calc ‖x‖ = ‖(x - (3 / 4 : ℝ) • unitVec1) + (3 / 4 : ℝ) • unitVec1‖ := by abel_nf
          _ ≤ ‖x - (3 / 4 : ℝ) • unitVec1‖ + ‖(3 / 4 : ℝ) • unitVec1‖ := norm_add_le _ _
          _ ≤ 1 := by linarith
      have hx_ge : (1 / 2 : ℝ) ≤ ‖x‖ := by
        have htri : ‖(3 / 4 : ℝ) • unitVec1‖ ≤ ‖x - (3 / 4 : ℝ) • unitVec1‖ + ‖x‖ := by
          calc ‖(3 / 4 : ℝ) • unitVec1‖ = ‖-((x - (3 / 4 : ℝ) • unitVec1)) + x‖ := by abel_nf
            _ ≤ ‖-(x - (3 / 4 : ℝ) • unitVec1)‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x - (3 / 4 : ℝ) • unitVec1‖ + ‖x‖ := by rw [norm_neg]
        linarith
      exact ⟨hR_eq ▸ Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx_le), hx_ge⟩
    have hB_sub2 : B ⊆ S ∩ reachableSet f₀ f 1 Ω U := fun x hx ↦
      ⟨(hB_sub hx).2, (hB_sub hx).1⟩
    have h_mR_eq : (mR : Measure (State 1)) S =
        (volume (reachableSet f₀ f 1 Ω U))⁻¹ * volume (S ∩ reachableSet f₀ f 1 Ω U) :=
      uniformReachableMeasure_apply hpos hfin hS_meas
    have hS_pos : 0 < (mR : Measure (State 1)) S := by
      rw [h_mR_eq]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin.ne)
        ((Metric.measure_ball_pos volume ((3 / 4 : ℝ) • unitVec1) (by norm_num)).trans_le
          (measure_mono hB_sub2)).ne'
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hS_pos.ne'
  have h_rot_ge : c ≤ ⨅ P : ProbabilityMeasure (ControlDomain 1 1 1 Ω U),
      rotEnergy f₀ f 1 zero_le_one hf hU_comp hU_conv hpos hfin P := by
    refine le_iInf fun P ↦ ?_
    by_cases h_eq : pushforwardEndpoint f₀ f 1 zero_le_one hf hU_comp hU_conv P = mR
    · rw [rotEnergy_def, barrierEnergy_eq_zero_iff.mpr h_eq, add_zero]
      have h_end_le_ctrl : ∀ p : ControlDomain 1 1 1 Ω U,
          ‖endpointOnDomain f₀ f 1 p‖ ^ 2 ≤
            ‖(toWeakSpace ℝ (L2Ctrl 1 1)).symm p.2.1‖ ^ 2 := fun p ↦ by
        let u₀ : L2Ctrl 1 1 := (toWeakSpace ℝ (L2Ctrl 1 1)).symm p.2.1
        have hp0 : p.1.1 = 0 := p.1.2
        have h_end : endpointOnDomain f₀ f 1 p =
            (∫ s in (0 : ℝ)..1, (u₀ s).ofLp 0) • unitVec1 := by
          change traj f₀ f 1 p.1.1 u₀ 1 = _
          rw [hp0, integrator1_traj_eq 0 u₀ ⟨zero_le_one, le_rfl⟩, zero_add]
        have h_norm : ‖endpointOnDomain f₀ f 1 p‖ ≤ ‖u₀‖ := by
          rw [h_end, norm_smul, Real.norm_eq_abs, unitVec1_norm, mul_one]
          have hu0_int : IntegrableOn (fun s ↦ ‖(u₀ s).ofLp 0‖) (Icc 0 1) := by
            refine (((Lp.memLp u₀).integrable one_le_two).norm).mono' ?_ ?_
            · exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable u₀)).norm
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
              rw [norm_norm, Real.norm_eq_abs]; exact PiLp.norm_apply_le (u₀ s) 0
          have h_ii1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu0_int
          have h_ii2 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
            ((Lp.memLp u₀).integrable one_le_two).norm
          have h_cs : ∫ s in (0 : ℝ)..1, ‖u₀ s‖ ≤ ‖u₀‖ := by
            rw [intervalIntegral.integral_of_le zero_le_one,
              Measure.restrict_congr_set Ioc_ae_eq_Icc]
            have hle := Lp.integral_norm_le_mul_norm u₀
            have hpow : (volume.restrict (Icc (0 : ℝ) 1) Set.univ ^
                (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = 1 := by
              rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]; simp
            simpa only [hpow, one_mul] using hle
          calc |∫ s in (0 : ℝ)..1, (u₀ s).ofLp 0|
            _ ≤ ∫ s in (0 : ℝ)..1, ‖(u₀ s).ofLp 0‖ :=
                intervalIntegral.abs_integral_le_integral_abs zero_le_one
            _ ≤ ∫ s in (0 : ℝ)..1, ‖u₀ s‖ :=
                intervalIntegral.integral_mono_on zero_le_one h_ii1 h_ii2 fun s _ ↦ by
                  rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (u₀ s) 0
            _ ≤ ‖u₀‖ := h_cs
        exact sq_le_sq' (by linarith [norm_nonneg (endpointOnDomain f₀ f 1 p), norm_nonneg u₀])
          h_norm
      have hm_end : Measurable (endpointOnDomain f₀ f 1 (Ω := Ω) (U := U)) :=
        (continuous_endpointOnDomain zero_le_one hf hU_comp hU_conv).measurable
      have hm_sq : Measurable (fun x : State 1 ↦ ENNReal.ofReal (‖x‖ ^ 2)) :=
        (continuous_norm.pow 2).measurable.ennreal_ofReal
      have h_eq' : (mR : Measure (State 1)) =
          (pushforwardEndpoint f₀ f 1 zero_le_one hf hU_comp hU_conv P : Measure (State 1)) :=
        congrArg ProbabilityMeasure.toMeasure h_eq.symm
      calc c = ∫⁻ _x in S, ENNReal.ofReal (1 / 4) ∂(mR : Measure (State 1)) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in S, ENNReal.ofReal (‖x‖ ^ 2) ∂(mR : Measure (State 1)) :=
            setLIntegral_mono' hS_meas fun x hxS ↦ ENNReal.ofReal_le_ofReal (by
              have hx12 : (1 / 2 : ℝ) ≤ ‖x‖ := hxS; nlinarith)
        _ ≤ ∫⁻ x : State 1, ENNReal.ofReal (‖x‖ ^ 2) ∂(mR : Measure (State 1)) :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ p : ControlDomain 1 1 1 Ω U,
              ENNReal.ofReal (‖endpointOnDomain f₀ f 1 p‖ ^ 2) ∂(P : Measure _) := by
            rw [h_eq', pushforwardEndpoint_toMeasure, lintegral_map hm_sq hm_end]
        _ ≤ controlCost 1 P := by
            rw [controlCost_def]
            exact lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (h_end_le_ctrl p)
    · rw [rotEnergy_def, barrierEnergy_eq_top_of_ne h_eq, add_top]; exact le_top
  exact h_kant_zero ▸ hc_pos.trans_le h_rot_ge

end KantorovichEquivalence

end Papers.arxiv_2509_15571
