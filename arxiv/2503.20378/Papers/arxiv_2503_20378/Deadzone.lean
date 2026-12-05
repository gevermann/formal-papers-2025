module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fradkov, "Estimated optimality
   and robustness of nonlinear adaptive control systems under bounded disturbances",
   arXiv:2503.20378 (v1), https://arxiv.org/abs/2503.20378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2503_20378.Basic
public import Papers.arxiv_2503_20378.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Theorem 2: Speed-gradient adaptive control with deadzone

Formalizes the deadzone robustification law (`deadzone`) and Theorem 2 from Section 3 of
Alexander Fradkov, *Estimated optimality and robustness of nonlinear adaptive control systems under
bounded disturbances* (`arXiv:2503.20378v1`):

* `IsDeadzoneSGLaw`: Carathéodory (locally absolutely continuous) solutions of the discontinuous
  deadzone law `θ̇(t) = -Γ ∇_θ w(x(t), θ(t), t)` for `Q(x(t)) ≥ Δ` and `θ̇(t) = 0` for
  `Q(x(t)) < Δ`, with `isDeadzoneSGLaw_of_hasDerivAt` lifting everywhere-differentiable paths;
* `theorem2` and `theorem2_of_mem_Xi1Class`: for any problem in `Ξ₁(Δ_*)` with `Δ_* < Δ` and
  `Γ > 0`, every solution `(x, θ)` of (`sg4`), (`deadzone`) has `x(t)` and `θ(t)` bounded on
  `[0, ∞)` and achieves ultimate boundedness `limsup_{t → ∞} Q(x(t)) ≤ Δ` (`sg5`);
* `theorem2_witness`: explicit non-degenerate 2D joint non-vacuity witness with nonzero
  disturbance, nonzero parameter vector, and time-varying trajectory.

## Main declarations

* `Papers.«arxiv-2503.20378».IsDeadzoneSGLaw`,
  `Papers.«arxiv-2503.20378».isDeadzoneSGLaw_iff`,
  `Papers.«arxiv-2503.20378».isDeadzoneSGLaw_of_hasDerivAt`.
* `Papers.«arxiv-2503.20378».theorem2`,
  `Papers.«arxiv-2503.20378».theorem2_of_mem_Xi1Class`,
  `Papers.«arxiv-2503.20378».theorem2_witness`.
-/

public section

namespace Papers.arxiv_2503_20378

open Filter Matrix MeasureTheory Real Set
open scoped NNReal Topology InnerProductSpace

section DeadzoneLaw

/-- Speed-gradient adaptation law with deadzone (`deadzone`, Section 3):
`θ` is absolutely continuous on `[0, T]` for every `T ≥ 0` and satisfies
`θ̇(t) = -Γ ∇_θ w(x(t), θ(t), t)` a.e. where `Δ ≤ Q(x(t))`, and `θ̇(t) = 0` a.e. where
`Q(x(t)) < Δ`. -/
def IsDeadzoneSGLaw {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (Δ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ T ≥ 0, AbsolutelyContinuousOnInterval θ 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      HasDerivAt θ (if Δ ≤ Q (x t)
        then -Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t))
        else 0) t

@[simp]
lemma isDeadzoneSGLaw_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (Δ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsDeadzoneSGLaw F Q Γ Δ x θ ↔
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval θ 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
          HasDerivAt θ (if Δ ≤ Q (x t)
            then -Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t))
            else 0) t := Iff.rfl

/-- An everywhere-differentiable trajectory satisfying the deadzone ODE at all `t ≥ 0` under local
boundedness of `∇_θ w` yields an `IsDeadzoneSGLaw` solution. -/
lemma isDeadzoneSGLaw_of_hasDerivAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {Δ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hw_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ y ϑ t, ‖y‖ ≤ R → ‖ϑ‖ ≤ R → 0 ≤ t →
      ‖gradient (fun u ↦ speedFunction F Q y u t) ϑ‖ ≤ M)
    (hθ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt θ (if Δ ≤ Q (x t)
      then -Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t))
      else 0) t) :
    IsDeadzoneSGLaw F Q Γ Δ x θ := by
  refine (isDeadzoneSGLaw_iff F Q Γ Δ x θ).2 ⟨?_, ae_restrict_of_forall_mem measurableSet_Ici hθ⟩
  intro T hT
  have hθ_cont : ContinuousOn θ (Icc 0 T) := fun t ht ↦
    (hθ t ht.1).continuousAt.continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx_cont.mono Icc_subset_Ici_self)
  obtain ⟨Rθ, hRθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cont
  obtain ⟨Mw, hMw⟩ := hw_bdd (max Rx Rθ)
  let op : ℝ := ‖Γ.toEuclideanLin.toContinuousLinearMap‖
  let C : ℝ≥0 := ⟨op * max Mw 0, mul_nonneg (norm_nonneg _) (le_max_right Mw 0)⟩
  have hLip : LipschitzOnWith C θ (Icc 0 T) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 T)
      (fun t ht ↦ (hθ t ht.1).hasDerivWithinAt) fun t ht ↦ ?_
    change ‖if Δ ≤ Q (x t)
      then -Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t))
      else 0‖ ≤ (C : ℝ)
    split_ifs
    · rw [norm_neg]
      have h1 : ‖Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t))‖ ≤
          op * ‖gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t)‖ :=
        Γ.toEuclideanLin.toContinuousLinearMap.le_opNorm _
      have h2 := hMw (x t) (θ t) t ((hRx t ht).trans (le_max_left _ _))
        ((hRθ t ht).trans (le_max_right _ _)) ht.1
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) (norm_nonneg _))
    · simp only [norm_zero]
      exact C.2
  rw [← uIcc_of_le hT] at hLip
  exact hLip.absolutelyContinuousOnInterval

end DeadzoneLaw

section Theorem2Proof

private lemma locallyLipschitzOn_of_gradQ_loc_bdd {n : ℕ} {Q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_diff : Differentiable ℝ Q)
    (hgrad_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ y, ‖y‖ ≤ R → ‖gradient Q y‖ ≤ M) :
    LocallyLipschitzOn univ Q := by
  intro y _
  let R : ℝ := ‖y‖ + 1
  obtain ⟨M, hM⟩ := hgrad_bdd R
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hLip : LipschitzOnWith K Q (Metric.closedBall 0 R) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hQ_diff z)
      (fun z hz ↦ ?_) (convex_closedBall 0 R)
    have hfd :
        fderiv ℝ Q z = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient Q z) :=
      (hQ_diff z).hasGradientAt.hasFDerivAt.fderiv
    change ‖fderiv ℝ Q z‖ ≤ (K : ℝ)
    rw [hfd, LinearIsometryEquiv.norm_map]
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (hM z hz_norm).trans (le_max_left _ _)
  have hmem : Metric.closedBall 0 R ∈ 𝓝[univ] y := by
    rw [nhdsWithin_univ]
    refine Metric.mem_nhds_iff.mpr ⟨1, one_pos, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlt : ‖z - y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - y) + y‖ := by congr 1; abel
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 + ‖y‖ := by linarith
      _ = R := by ring
  exact ⟨K, Metric.closedBall 0 R, hmem, hLip⟩

private lemma hasDerivAt_Q_comp_deadzone {n m : ℕ} {ξ : ControlProblem n m}
    {α₀ α₁ σ Δf : ℝ} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    {t : ℝ} (hxt : HasDerivAt x (ξ.F (x t) (θ t) t + ξ.f t) t) :
    HasDerivAt (fun s ↦ ξ.Q (x s))
      (speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ) t := by
  have hQ : HasFDerivAt ξ.Q (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient ξ.Q (x t))) (x t) :=
    (hA.Q_diff (x t)).hasGradientAt.hasFDerivAt
  have hcomp := hQ.comp_hasDerivAt t hxt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_right, speedFunction_def] using hcomp

private lemma x_ac_on_interval {n m : ℕ} {ξ : ControlProblem n m}
    {α₀ α₁ σ Δf : ℝ} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ)
    {T : ℝ} (hT : 0 ≤ T) (hθ_ac : AbsolutelyContinuousOnInterval θ 0 T) :
    AbsolutelyContinuousOnInterval x 0 T := by
  have hx_deriv := (isDisturbedPlantSol_iff ξ.F ξ.f x θ).1 hx
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦
    (hx_deriv t ht.1).continuousAt.continuousWithinAt
  have hθ_cont : ContinuousOn θ (Icc 0 T) := by
    simpa [uIcc_of_le hT] using hθ_ac.continuousOn
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨Rθ, hRθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cont
  obtain ⟨MF, hMF⟩ := hA.F_loc_bdd (max Rx Rθ)
  let C : ℝ≥0 := ⟨max (MF + Δf) 0, le_max_right _ 0⟩
  have hLip : LipschitzOnWith C x (Icc 0 T) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 T)
      (fun t ht ↦ (hx_deriv t ht.1).hasDerivWithinAt) fun t ht ↦ ?_
    change ‖ξ.F (x t) (θ t) t + ξ.f t‖ ≤ (C : ℝ)
    have hF := hMF (x t) (θ t) t ((hRx t ht).trans (le_max_left _ _))
      ((hRθ t ht).trans (le_max_right _ _)) ht.1
    have hf := hA.f_bound t ht.1
    exact ((norm_add_le _ _).trans (add_le_add hF hf)).trans (le_max_left _ _)
  rw [← uIcc_of_le hT] at hLip
  exact hLip.absolutelyContinuousOnInterval

private lemma active_deriv_ineq {n m : ℕ} {α₀ α₁ σ Δf Δstar Δ : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 ≤ t) (hq : Δ ≤ ξ.Q x) :
    speedFunction ξ.F ξ.Q x θ t + ⟪gradient ξ.Q x, ξ.f t⟫_ℝ -
        ⟪θ - θstar, gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q x ϑ t) θ⟫_ℝ ≤
      -α₀ * (1 - σ) * (Δ - Δstar) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  have hα_pos : 0 < α₀ * (1 - σ) := mul_pos hA.alpha0_pos h1σ
  have hconv := hA.w_convex x θ θstar t ht
  have hatt := hA.attainability x t ht
  have hsub : speedFunction ξ.F ξ.Q x θ t -
      ⟪θ - θstar, gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q x ϑ t) θ⟫_ℝ ≤
      speedFunction ξ.F ξ.Q x θstar t := by
    have hneg : θstar - θ = -(θ - θstar) := by abel
    have hcomm : ⟪gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q x ϑ t) θ, θ - θstar⟫_ℝ =
        ⟪θ - θstar, gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q x ϑ t) θ⟫_ℝ := real_inner_comm _ _
    rw [hneg, inner_neg_right, hcomm] at hconv
    linarith
  have hdist : ⟪gradient ξ.Q x, ξ.f t⟫_ℝ ≤ Δf * α₁ * (ξ.Q x) ^ σ := by
    have h1 := (real_inner_le_norm (gradient ξ.Q x) (ξ.f t)).trans
      (mul_le_mul (hA.gradQ_bound x) (hA.f_bound t ht)
        (norm_nonneg _) (mul_nonneg hA.alpha1_pos.le (rpow_nonneg (hA.Q_nonneg _) _)))
    linarith
  have hy := neg_mul_add_mul_rpow_le hA.alpha0_pos hA.alpha1_pos.le hA.deltaF_nonneg
    hA.sigma_nonneg hA.sigma_lt_one (hA.Q_nonneg x)
  have hstep1 : -(α₀ * (1 - σ)) * (ξ.Q x - (Δf * α₁ / α₀) ^ (1 - σ)⁻¹) ≤
      -(α₀ * (1 - σ)) * (ξ.Q x - Δstar) := by
    have : α₀ * (1 - σ) * (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ α₀ * (1 - σ) * Δstar :=
      mul_le_mul_of_nonneg_left hΔ hα_pos.le
    linarith
  have hstep2 : -(α₀ * (1 - σ)) * (ξ.Q x - Δstar) ≤ -(α₀ * (1 - σ)) * (Δ - Δstar) := by
    have : α₀ * (1 - σ) * Δ ≤ α₀ * (1 - σ) * ξ.Q x := mul_le_mul_of_nonneg_left hq hα_pos.le
    linarith
  linarith

private lemma limsup_le_of_lipschitz_finite_excursion {q : ℝ → ℝ} {Δ L C : ℝ} (hL : 0 ≤ L)
    (hq_low : ∀ t ≥ 0, C ≤ q t)
    (hq_lip : ∀ s t, 0 ≤ s → 0 ≤ t → |q s - q t| ≤ L * |s - t|)
    (hfin : volume {t ∈ Ici (0 : ℝ) | Δ ≤ q t} < ⊤) :
    limsup q atTop ≤ Δ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | Δ ≤ q t}
  let δ : ℝ := ε / (L + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hmeas_q : MeasurableSet S := by
    have hcont : ContinuousOn q (Ici (0 : ℝ)) := by
      rw [Metric.continuousOn_iff]
      intro t ht η hη
      refine ⟨η / (L + 1), div_pos hη (by linarith), fun s hs hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      calc |q s - q t| ≤ L * |s - t| := hq_lip s t hs ht
        _ ≤ L * (η / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
        _ < (L + 1) * (η / (L + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hη (by linarith))
        _ = η := mul_div_cancel₀ _ (by linarith)
    exact (hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).measurableSet
  let SN : ℕ → Set ℝ := fun N ↦ S ∩ Ici (N : ℝ)
  have hSN_meas : ∀ N, NullMeasurableSet (SN N) volume := fun N ↦
    (hmeas_q.inter measurableSet_Ici).nullMeasurableSet
  have hSN_anti : Antitone SN := fun M N hMN t ⟨htS, htM⟩ ↦
    ⟨htS, le_trans (Nat.cast_le.mpr hMN) htM⟩
  have hSN_empty : (⋂ N : ℕ, SN N) = ∅ := by
    ext t
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact absurd (h N).2 hN.not_ge
  have htend : Tendsto (volume ∘ SN) atTop (𝓝 (volume (⋂ N : ℕ, SN N))) :=
    tendsto_measure_iInter_atTop hSN_meas hSN_anti ⟨0, (lt_of_le_of_lt
      (measure_mono inter_subset_left) hfin).ne⟩
  rw [hSN_empty, measure_empty] at htend
  have hδ_pos_enn : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ_pos
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hδ_pos_enn)).exists
  have hev : ∀ᶠ t in atTop, q t ≤ Δ + ε := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with t htN
    by_contra hnot
    push Not at hnot
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg N) htN
    have hsub : Icc t (t + δ) ⊆ SN N := by
      intro u hu
      have hu0 : 0 ≤ u := ht0.trans hu.1
      have huN : (N : ℝ) ≤ u := htN.trans hu.1
      have hdiff : |q u - q t| ≤ L * δ := by
        calc |q u - q t| ≤ L * |u - t| := hq_lip u t hu0 ht0
          _ = L * (u - t) := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
          _ ≤ L * δ := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hL
      have hLδ : L * δ < ε := by
        dsimp [δ]
        have h1 : L * (ε / (L + 1)) < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L) hδ_pos
        rwa [mul_div_cancel₀ _ (by linarith)] at h1
      have hqu : Δ ≤ q u := by
        have := (abs_sub_le_iff.mp hdiff).2
        linarith
      exact ⟨⟨hu0, hqu⟩, huN⟩
    have hvol : ENNReal.ofReal δ = volume (Icc t (t + δ)) := by
      rw [Real.volume_Icc]
      ring_nf
    have hcontr : ENNReal.ofReal δ ≤ volume (SN N) := hvol ▸ measure_mono hsub
    exact not_lt_of_ge hcontr hN
  exact limsup_le_of_eventually_le
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hq_low t ht) hev

private lemma deadzone_lyapunov_interval {n m : ℕ} {α₀ α₁ σ Δf Δstar Δ : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hΔlt : Δstar < Δ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ)
    (hθ : IsDeadzoneSGLaw ξ.F ξ.Q Γ Δ x θ)
    {T : ℝ} (hT : 0 ≤ T) :
    let z : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ θ s - θstar
    let V : ℝ → ℝ := fun s ↦ max (ξ.Q (x s)) Δ + (2 : ℝ)⁻¹ * ((z s).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z s).ofLp)
    let c : ℝ := α₀ * (1 - σ) * (Δ - Δstar)
    V T ≤ V 0 ∧
      c * (volume {t ∈ Ioc (0 : ℝ) T | Δ ≤ ξ.Q (x t)}).toReal ≤ V 0 - Δ := by
  let _ : Invertible Γ := hΓ.isUnit.invertible
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  let q : ℝ → ℝ := fun s ↦ ξ.Q (x s)
  let m_fn : ℝ → ℝ := fun s ↦ max (q s) Δ
  let z : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ θ s - θstar
  let quadMap : EuclideanSpace ℝ (Fin m) → ℝ := fun v ↦ (2 : ℝ)⁻¹ * (v.ofLp ⬝ᵥ Γ⁻¹ *ᵥ v.ofLp)
  let V : ℝ → ℝ := fun s ↦ m_fn s + quadMap (z s)
  let c : ℝ := α₀ * (1 - σ) * (Δ - Δstar)
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  have hc_pos : 0 < c := mul_pos (mul_pos hA.alpha0_pos h1σ) (sub_pos.mpr hΔlt)
  have hθ_law := (isDeadzoneSGLaw_iff ξ.F ξ.Q Γ Δ x θ).1 hθ
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 T := hθ_law.1 T hT
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T := x_ac_on_interval hA hx hT hθ_ac
  have hq_loc : LocallyLipschitzOn univ ξ.Q :=
    locallyLipschitzOn_of_gradQ_loc_bdd hA.Q_diff hA.gradQ_loc_bdd
  have hq_ac : AbsolutelyContinuousOnInterval q 0 T :=
    hq_loc.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hx_ac
  have hm_lip : LipschitzWith 1 (fun u : ℝ ↦ max u Δ) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_max_sub_max_le_abs u v Δ
  have hm_ac : AbsolutelyContinuousOnInterval m_fn 0 T :=
    hm_lip.comp_absolutelyContinuousOnInterval hq_ac
  have hz_lip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin m) ↦ v - θstar) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simp [dist_eq_norm]
  have hz_ac : AbsolutelyContinuousOnInterval z 0 T :=
    hz_lip.comp_absolutelyContinuousOnInterval hθ_ac
  have hquadMap_eq : quadMap = fun v ↦ (2 : ℝ)⁻¹ * ⟪v, Γ⁻¹.toEuclideanLin v⟫_ℝ := by
    ext v
    simp only [quadMap, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, dotProduct_comm]
  have hquadMap_cd : ContDiff ℝ 1 quadMap := by
    rw [hquadMap_eq]
    exact contDiff_const.mul
      (contDiff_id.inner ℝ Γ⁻¹.toEuclideanLin.toContinuousLinearMap.contDiff)
  have hquad_ac : AbsolutelyContinuousOnInterval (fun s ↦ quadMap (z s)) 0 T :=
    hz_ac.comp_of_contDiffAt (fun _ _ ↦ hquadMap_cd.contDiffAt)
  have hV_ac : AbsolutelyContinuousOnInterval V 0 T := hm_ac.add hquad_ac
  have hV_int : IntervalIntegrable (deriv V) volume 0 T := hV_ac.intervalIntegrable_deriv
  have hV_ftc : ∫ t in (0 : ℝ)..T, deriv V t = V T - V 0 := hV_ac.integral_deriv_eq_sub
  have hθ_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt θ (if Δ ≤ q t
        then -Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q (x t) ϑ t) (θ t))
        else 0) t :=
    ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hθ_law.2
  have hm_diff_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ m_fn t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hm_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
    exact ht (by simpa [uIcc_of_le hT] using hmem)
  have hV_diff_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ V t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hV_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
    exact ht (by simpa [uIcc_of_le hT] using hmem)
  have hIcc_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Icc 0 T :=
    ae_restrict_mem measurableSet_Icc
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | Δ ≤ q t}
  let ind : ℝ → ℝ := S.indicator fun _ ↦ -c
  have hderiv_le : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv V t ≤ ind t := by
    filter_upwards [hIcc_ae, hθ_ae, hm_diff_ae, hV_diff_ae] with t ht hθt hmdiff hVdiff
    have hx_t := (isDisturbedPlantSol_iff ξ.F ξ.f x θ).1 hx t ht.1
    have hqd := hasDerivAt_Q_comp_deadzone hA hx_t
    let gW := gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q (x t) ϑ t) (θ t)
    let θ' : EuclideanSpace ℝ (Fin m) := if Δ ≤ q t then -Γ.toEuclideanLin gW else 0
    have hz_deriv : HasDerivAt z θ' t := hθt.sub_const θstar
    have hGz_deriv : HasDerivAt (fun s ↦ Γ⁻¹.toEuclideanLin (z s))
        (Γ⁻¹.toEuclideanLin θ') t :=
      Γ⁻¹.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hz_deriv
    have hquad_deriv_raw := HasDerivAt.inner ℝ hz_deriv hGz_deriv
    have hsym : ⟪θ', Γ⁻¹.toEuclideanLin (z t)⟫_ℝ = ⟪z t, Γ⁻¹.toEuclideanLin θ'⟫_ℝ := by
      have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓinv.isHermitian) θ' (z t)
      simpa [real_inner_comm] using this.symm
    have hquad_deriv :
        HasDerivAt (fun s ↦ quadMap (z s)) ⟪z t, Γ⁻¹.toEuclideanLin θ'⟫_ℝ t := by
      have hquad_eq : (fun s ↦ quadMap (z s)) =
          fun s ↦ (2 : ℝ)⁻¹ * ⟪z s, Γ⁻¹.toEuclideanLin (z s)⟫_ℝ :=
        funext fun s ↦ congrFun hquadMap_eq (z s)
      have hinner : HasDerivAt (fun s ↦ ⟪z s, Γ⁻¹.toEuclideanLin (z s)⟫_ℝ)
          (2 * ⟪z t, Γ⁻¹.toEuclideanLin θ'⟫_ℝ) t := by
        convert hquad_deriv_raw using 1
        linarith
      rw [hquad_eq]
      exact (HasDerivAt.mul (hasDerivAt_const t (2 : ℝ)⁻¹) hinner).congr_deriv (by ring)
    have hV_eq : V = m_fn + fun s ↦ quadMap (z s) := by
      ext s
      simp [V]
    rcases lt_trichotomy (q t) Δ with hlt | heq | hgt
    · have hnot : ¬ (Δ ≤ q t) := not_le.mpr hlt
      have htS : t ∉ S := fun h ↦ hnot h.2
      have hev_eq : m_fn =ᶠ[𝓝 t] fun _ ↦ Δ := by
        filter_upwards [hqd.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
        exact max_eq_right hs.le
      have hm_deriv0 : HasDerivAt m_fn 0 t :=
        (hasDerivAt_const t Δ).congr_of_eventuallyEq hev_eq
      have hquad_deriv0 : HasDerivAt (fun s ↦ quadMap (z s)) 0 t := by
        simpa [θ', hnot] using hquad_deriv
      have hVd : HasDerivAt V 0 t := by
        rw [hV_eq]
        exact (hm_deriv0.add hquad_deriv0).congr_deriv (by simp)
      dsimp [ind]
      rw [hVd.deriv, indicator_of_notMem htS]
    · have hle_q : Δ ≤ q t := heq.ge
      have htS : t ∈ S := ⟨ht.1, hle_q⟩
      have hm_min : IsLocalMin m_fn t := Filter.Eventually.of_forall fun s ↦ by
        change max (q t) Δ ≤ max (q s) Δ
        rw [heq, max_self]
        exact le_max_right _ _
      have hm_deriv0 : deriv m_fn t = 0 := hm_min.hasDerivAt_eq_zero hmdiff.hasDerivAt
      have hmq_min : IsLocalMin (fun s ↦ m_fn s - q s) t := Filter.Eventually.of_forall fun s ↦ by
        change m_fn t - q t ≤ m_fn s - q s
        have h1 : m_fn t - q t = 0 := by dsimp [m_fn]; rw [heq, max_self, sub_self]
        have h2 : 0 ≤ max (q s) Δ - q s := sub_nonneg.mpr (le_max_left _ _)
        exact h1 ▸ h2
      have hmq_deriv : HasDerivAt (fun s ↦ m_fn s - q s) (deriv m_fn t - deriv q t) t :=
        hmdiff.hasDerivAt.sub hqd.differentiableAt.hasDerivAt
      have hq_deriv0 : deriv q t = 0 := by
        have hdiff0 := hmq_min.hasDerivAt_eq_zero hmq_deriv
        linarith
      have hm_deriv_q : HasDerivAt m_fn
          (speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ) t := by
        have hm_eq : deriv m_fn t =
            speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ := by
          rw [hm_deriv0, ← hq_deriv0, hqd.deriv]
        exact hm_eq ▸ hmdiff.hasDerivAt
      have hinv_c : Γ⁻¹.toEuclideanLin θ' = -gW := by
        dsimp [θ']
        simp only [hle_q, ↓reduceIte]
        apply WithLp.ofLp_injective 2
        simp
      have hquad_deriv_act : HasDerivAt (fun s ↦ quadMap (z s)) (-⟪z t, gW⟫_ℝ) t := by
        simpa [hinv_c, inner_neg_right] using hquad_deriv
      have hVd : HasDerivAt V
          (speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ +
            -⟪z t, gW⟫_ℝ) t := by
        rw [hV_eq]
        exact hm_deriv_q.add hquad_deriv_act
      dsimp [ind]
      rw [hVd.deriv, indicator_of_mem htS]
      have hineq := active_deriv_ineq hA hΔ (θ := θ t) ht.1 hle_q
      dsimp [c, gW] at hineq ⊢
      linarith
    · have hle_q : Δ ≤ q t := hgt.le
      have htS : t ∈ S := ⟨ht.1, hle_q⟩
      have hev_eq : m_fn =ᶠ[𝓝 t] q := by
        filter_upwards [hqd.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
        exact max_eq_left hs.le
      have hm_deriv_q : HasDerivAt m_fn
          (speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ) t :=
        hqd.congr_of_eventuallyEq hev_eq
      have hinv_c : Γ⁻¹.toEuclideanLin θ' = -gW := by
        dsimp [θ']
        simp only [hle_q, ↓reduceIte]
        apply WithLp.ofLp_injective 2
        simp
      have hquad_deriv_act : HasDerivAt (fun s ↦ quadMap (z s)) (-⟪z t, gW⟫_ℝ) t := by
        simpa [hinv_c, inner_neg_right] using hquad_deriv
      have hVd : HasDerivAt V
          (speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ +
            -⟪z t, gW⟫_ℝ) t := by
        rw [hV_eq]
        exact hm_deriv_q.add hquad_deriv_act
      dsimp [ind]
      rw [hVd.deriv, indicator_of_mem htS]
      have hineq := active_deriv_ineq hA hΔ (θ := θ t) ht.1 hle_q
      dsimp [c, gW] at hineq ⊢
      linarith
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦
    ((isDisturbedPlantSol_iff ξ.F ξ.f x θ).1 hx t ht).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn q (Ici 0) := hA.Q_continuous.comp_continuousOn hx_cont
  have hS_meas : MeasurableSet S :=
    (hq_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).measurableSet
  have hind_nonpos : ∀ t, ind t ≤ 0 := fun t ↦ by
    by_cases ht : t ∈ S
    · simp only [ind, indicator_of_mem ht]
      linarith
    · simp only [ind, indicator_of_notMem ht, le_refl]
  have hind_int : IntervalIntegrable ind volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hS_meas
  have hmono_zero : V T - V 0 ≤ 0 := by
    calc V T - V 0 = ∫ t in (0 : ℝ)..T, deriv V t := hV_ftc.symm
      _ ≤ ∫ t in (0 : ℝ)..T, (0 : ℝ) :=
          intervalIntegral.integral_mono_ae_restrict hT hV_int intervalIntegrable_const
            (hderiv_le.mono fun t ht ↦ ht.trans (hind_nonpos t))
      _ = 0 := by simp
  have hmono_ind : V T - V 0 ≤ ∫ t in (0 : ℝ)..T, ind t := by
    rw [← hV_ftc]
    exact intervalIntegral.integral_mono_ae_restrict hT hV_int hind_int hderiv_le
  have hind_val :
      ∫ t in (0 : ℝ)..T, ind t = -c * (volume {t ∈ Ioc (0 : ℝ) T | Δ ≤ q t}).toReal := by
    rw [intervalIntegral.integral_of_le hT,
      MeasureTheory.integral_indicator hS_meas, setIntegral_const, Measure.real_def,
      Measure.restrict_apply hS_meas]
    have hinter : S ∩ Ioc (0 : ℝ) T = {t ∈ Ioc (0 : ℝ) T | Δ ≤ q t} := by
      ext t
      simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_Ioc]
      exact ⟨fun ⟨⟨_, hq⟩, h0, hT'⟩ ↦ ⟨⟨h0, hT'⟩, hq⟩,
        fun ⟨⟨h0, hT'⟩, hq⟩ ↦ ⟨⟨h0.le, hq⟩, h0, hT'⟩⟩
    rw [hinter, smul_eq_mul, mul_comm]
  have hV_ge : Δ ≤ V T := by
    have hm : Δ ≤ m_fn T := le_max_right _ _
    have hq_nn : 0 ≤ quadMap (z T) :=
      mul_nonneg (by positivity) (hΓinv.posSemidef.dotProduct_mulVec_nonneg (z T).ofLp)
    dsimp [V]
    linarith
  refine ⟨?_, ?_⟩
  · dsimp only
    exact sub_nonpos.mp hmono_zero
  · rw [hind_val] at hmono_ind
    dsimp [V, m_fn, quadMap, z, c, q] at hV_ge hmono_ind ⊢
    linarith

/-- **Theorem 2** (Section 3): for any control problem in `Ξ₁(Δ_*)` with `Δ_* < Δ` and positive
definite gain `Γ > 0`, every trajectory `(x, θ)` of the disturbed plant (`sg4`) with the deadzone
adaptation law (`deadzone`) is bounded (`x(t)` and `θ(t)` bounded on `[0, ∞)`) and achieves the
ultimate boundedness goal `limsup_{t → ∞} Q(x(t)) ≤ Δ` (`sg5`). -/
theorem theorem2 {n m : ℕ} {α₀ α₁ σ Δf Δstar Δ : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hΔlt : Δstar < Δ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ)
    (hθ : IsDeadzoneSGLaw ξ.F ξ.Q Γ Δ x θ) :
    (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧
      (∃ Bθ : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ Bθ) ∧
      achievesUltimateBoundedness ξ.Q Δ x := by
  let _ : Invertible Γ := hΓ.isUnit.invertible
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  let q : ℝ → ℝ := fun t ↦ ξ.Q (x t)
  let z : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ t - θstar
  let V : ℝ → ℝ := fun t ↦ max (q t) Δ + (2 : ℝ)⁻¹ * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp)
  let c : ℝ := α₀ * (1 - σ) * (Δ - Δstar)
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  have hc_pos : 0 < c := mul_pos (mul_pos hA.alpha0_pos h1σ) (sub_pos.mpr hΔlt)
  have hV_le0 : ∀ t ≥ 0, V t ≤ V 0 := fun t ht ↦
    (deadzone_lyapunov_interval hA hΔ hΓ hΔlt hx hθ ht).1
  have hQ_bdd : ∀ t ≥ 0, q t ≤ V 0 := fun t ht ↦ by
    have hq_nn : 0 ≤ (2 : ℝ)⁻¹ * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) :=
      mul_nonneg (by positivity) (hΓinv.posSemidef.dotProduct_mulVec_nonneg (z t).ofLp)
    have hle := hV_le0 t ht
    have hmq : q t ≤ max (q t) Δ := le_max_left _ _
    dsimp [V] at hle ⊢
    linarith
  have hx_bdd : ∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx := by
    obtain ⟨K, hK, hKM⟩ := hasBasis_cocompact.eventually_iff.mp
      (hA.Q_coercive.eventually (eventually_gt_atTop (V 0)))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨max R 0, fun t ht ↦ ?_⟩
    by_contra hnot
    have hnot_le : ¬ ‖x t‖ ≤ max R 0 := hnot
    have hyK : x t ∉ K :=
      fun hyK ↦ hnot_le ((mem_closedBall_zero_iff.mp (hR hyK)).trans (le_max_left _ _))
    linarith [hKM hyK, hQ_bdd t ht]
  have hθ_bdd : ∃ Bθ : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ Bθ := by
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, fun t _ ↦ ?_⟩
      have : θ t = 0 := Subsingleton.elim _ _
      simp [this]
    · have : NeZero m := ⟨hm0⟩
      have hmax_pos : 0 < hΓ.isHermitian.maxEigenvalue :=
        hΓ.minEigenvalue_pos.trans_le hΓ.isHermitian.minEigenvalue_le_maxEigenvalue
      let C : ℝ := 2 * hΓ.isHermitian.maxEigenvalue * max (V 0 - Δ) 0
      refine ⟨√C + ‖θstar‖, fun t ht ↦ ?_⟩
      have hquad : (2 : ℝ)⁻¹ * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) ≤ V 0 - Δ := by
        have hVt := hV_le0 t ht
        have hmΔ : Δ ≤ max (q t) Δ := le_max_right _ _
        dsimp [V] at hVt ⊢
        linarith
      have hlam : ‖z t‖ ^ 2 / hΓ.isHermitian.maxEigenvalue ≤ (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp :=
        norm_sq_div_maxEigenvalue_le_dotProduct_inv_mulVec hΓ (z t)
      have h1 : (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp ≤ 2 * max (V 0 - Δ) 0 := by
        linarith [le_max_left (V 0 - Δ) 0]
      have h2 := hlam.trans h1
      rw [div_le_iff₀ hmax_pos] at h2
      have hz_le : ‖z t‖ ≤ √C := Real.le_sqrt_of_sq_le (by dsimp [C]; linarith)
      have hsplit : θ t = z t + θstar := by dsimp [z]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hz_le le_rfl)
  obtain ⟨Bx, hBx⟩ := hx_bdd
  obtain ⟨Bθ, hBθ⟩ := hθ_bdd
  refine ⟨⟨Bx, hBx⟩, ⟨Bθ, hBθ⟩, ?_⟩
  have hfin : volume {t ∈ Ici (0 : ℝ) | Δ ≤ q t} < ⊤ := by
    let AN : ℕ → Set ℝ := fun N ↦ {t ∈ Ioc (0 : ℝ) (N : ℝ) | Δ ≤ q t}
    have hAN_mono : Monotone AN := fun M N hMN t ⟨ht, hqt⟩ ↦
      ⟨⟨ht.1, ht.2.trans (Nat.cast_le.mpr hMN)⟩, hqt⟩
    have hAN_bnd : ∀ N : ℕ, volume (AN N) ≤ ENNReal.ofReal ((V 0 - Δ) / c) := by
      intro N
      have hvol := (deadzone_lyapunov_interval hA hΔ hΓ hΔlt hx hθ (Nat.cast_nonneg N)).2
      have htoReal : (volume (AN N)).toReal ≤ (V 0 - Δ) / c :=
        (le_div_iff₀' hc_pos).mpr hvol
      have hsub : AN N ⊆ Ioc (0 : ℝ) (N : ℝ) := fun _ ht ↦ ht.1
      have hne_top : volume (AN N) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hsub) measure_Ioc_lt_top).ne
      calc volume (AN N) = ENNReal.ofReal (volume (AN N)).toReal :=
            (ENNReal.ofReal_toReal hne_top).symm
        _ ≤ ENNReal.ofReal ((V 0 - Δ) / c) := ENNReal.ofReal_le_ofReal htoReal
    have hunion_eq : {t ∈ Ici (0 : ℝ) | Δ ≤ q t} ⊆ {0} ∪ ⋃ N : ℕ, AN N := by
      intro t ⟨ht0, hqt⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · exact Or.inl rfl
      · right
        obtain ⟨N, hN⟩ := exists_nat_ge t
        exact mem_iUnion.mpr ⟨N, ⟨ht_pos, hN⟩, hqt⟩
    have htend := tendsto_measure_iUnion_atTop (μ := volume) hAN_mono
    have hsup : volume (⋃ N : ℕ, AN N) ≤ ENNReal.ofReal ((V 0 - Δ) / c) :=
      le_of_tendsto htend (Eventually.of_forall hAN_bnd)
    calc volume {t ∈ Ici (0 : ℝ) | Δ ≤ q t}
        ≤ volume ({0} ∪ ⋃ N : ℕ, AN N) := measure_mono hunion_eq
      _ ≤ volume ({0} : Set ℝ) + volume (⋃ N : ℕ, AN N) := measure_union_le _ _
      _ = 0 + volume (⋃ N : ℕ, AN N) := by rw [measure_singleton]
      _ ≤ ENNReal.ofReal ((V 0 - Δ) / c) := by simpa using hsup
      _ < ⊤ := ENNReal.ofReal_lt_top
  let R : ℝ := max Bx Bθ
  obtain ⟨MF, hMF⟩ := hA.F_loc_bdd R
  obtain ⟨MQ, hMQ⟩ := hA.gradQ_loc_bdd R
  let L : ℝ := max (max MQ 0 * max (MF + Δf) 0) 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  have hq_lip : ∀ s t, 0 ≤ s → 0 ≤ t → |q s - q t| ≤ L * |s - t| := by
    have hx_deriv := (isDisturbedPlantSol_iff ξ.F ξ.f x θ).1 hx
    have hq_hasDeriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt q
        (speedFunction ξ.F ξ.Q (x u) (θ u) u + ⟪gradient ξ.Q (x u), ξ.f u⟫_ℝ) (Ici 0) u :=
      fun u hu ↦ (hasDerivAt_Q_comp_deadzone hA (hx_deriv u hu)).hasDerivWithinAt
    have hq_bound : ∀ u ∈ Ici (0 : ℝ),
        ‖speedFunction ξ.F ξ.Q (x u) (θ u) u + ⟪gradient ξ.Q (x u), ξ.f u⟫_ℝ‖ ≤ L := by
      intro u hu
      have hxu : ‖x u‖ ≤ R := (hBx u hu).trans (le_max_left _ _)
      have hθu : ‖θ u‖ ≤ R := (hBθ u hu).trans (le_max_right _ _)
      have hdx : ‖ξ.F (x u) (θ u) u + ξ.f u‖ ≤ max (MF + Δf) 0 :=
        ((norm_add_le _ _).trans (add_le_add (hMF (x u) (θ u) u hxu hθu hu)
          (hA.f_bound u hu))).trans (le_max_left _ _)
      have hgx : ‖gradient ξ.Q (x u)‖ ≤ max MQ 0 := (hMQ (x u) hxu).trans (le_max_left _ _)
      have hrew : speedFunction ξ.F ξ.Q (x u) (θ u) u + ⟪gradient ξ.Q (x u), ξ.f u⟫_ℝ =
          ⟪gradient ξ.Q (x u), ξ.F (x u) (θ u) u + ξ.f u⟫_ℝ := by
        rw [speedFunction_def, inner_add_right]
      rw [hrew]
      calc ‖⟪gradient ξ.Q (x u), ξ.F (x u) (θ u) u + ξ.f u⟫_ℝ‖
          ≤ ‖gradient ξ.Q (x u)‖ * ‖ξ.F (x u) (θ u) u + ξ.f u‖ := abs_real_inner_le_norm _ _
        _ ≤ max MQ 0 * max (MF + Δf) 0 := mul_le_mul hgx hdx (norm_nonneg _) (le_max_right _ _)
        _ ≤ L := le_max_left _ _
    intro s t hs ht
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hq_hasDeriv hq_bound ht hs
  rw [achievesUltimateBoundedness_iff]
  refine ⟨⟨V 0, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hQ_bdd t ht⟩,
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun t ↦ hA.Q_nonneg (x t)),
    limsup_le_of_lipschitz_finite_excursion hL_nonneg (fun t _ ↦ hA.Q_nonneg (x t))
      hq_lip hfin⟩

/-- Class-level form of Theorem 2 (`Ξ₁(Δ_*)` with `Δ_* < Δ`): every `ξ ∈ Ξ₁(Δ_*)` has all
closed-loop trajectories of (`sg4`), (`deadzone`) bounded and achieving (`sg5`). -/
theorem theorem2_of_mem_Xi1Class {n m : ℕ} {α₀ α₁ σ Δf Δstar Δ : ℝ}
    {ξ : ControlProblem n m} (hξ : ξ ∈ Xi1Class n m α₀ α₁ σ Δf Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (hΔlt : Δstar < Δ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ) (hθ : IsDeadzoneSGLaw ξ.F ξ.Q Γ Δ x θ) :
    (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧
      (∃ Bθ : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ Bθ) ∧
      achievesUltimateBoundedness ξ.Q Δ x := by
  obtain ⟨θstar, hA, hΔ⟩ := (mem_Xi1Class_iff).1 hξ
  exact theorem2 hA hΔ hΓ hΔlt hx hθ

/-- Joint non-vacuity witness for `theorem2`: an explicit non-degenerate 2D linear plant with
nonzero disturbance `Δ_f = 1`, nonzero parameter `θ(t) ≡ (1/4) e₁`, time-varying state
`x(t) = (1 + (1/4) e^{-t}) e₀ + (1/4) e₁`, deadzone level `Δ = 1 > Δ_* = 1/2`, and `Γ = 1`,
satisfying every hypothesis of `theorem2` jointly. -/
theorem theorem2_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x θ _ ↦ -x + θ
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 1 then (1 : ℝ) else 0)
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (1 + (1 / 4 : ℝ) * Real.exp (-t)) • e₀ + (1 / 4 : ℝ) • e₁
    let θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (1 / 4 : ℝ) • e₁
    let admissible :
        ((ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2)) → Prop) → Prop :=
      fun Θ ↦ ∃ θ₀, ∀ x' θ', Θ x' θ' ↔ ∀ t, θ' t = θ₀
    let ξ : ControlProblem 2 2 := ⟨F, f, Q, admissible⟩
    ProblemAssumptions ξ 2 (√2) (1 / 2) 1 0 ∧
      ((1 : ℝ) * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (1 / 2 : ℝ) < (1 : ℝ) ∧
      IsDisturbedPlantSol F f x θ ∧
      IsDeadzoneSGLaw F Q 1 1 x θ := by
  intro F Q e₀ e₁ f x θ admissible ξ
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₁]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀, e₁, dotProduct]
  have horth_rev : ⟪e₁, e₀⟫_ℝ = 0 := by
    rw [real_inner_comm, horth]
  have hQ_grad : ∀ y : EuclideanSpace ℝ (Fin 2), HasGradientAt Q y y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hasFDerivAt_id y (𝕜 := ℝ)).inner ℝ (hasFDerivAt_id y (𝕜 := ℝ))
    have h2 := h1.const_smul (2 : ℝ)⁻¹
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [Q, div_eq_inv_mul])
    ext v
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm v y]
    ring
  have hw_formula : ∀ y ϑ t, speedFunction F Q y ϑ t = -‖y‖ ^ 2 + ⟪y, ϑ⟫_ℝ := fun y ϑ t ↦ by
    rw [speedFunction_def, (hQ_grad y).gradient]
    simp only [F, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have hw_grad_theta : ∀ y ϑ t, HasGradientAt (fun u ↦ speedFunction F Q y u t) y ϑ :=
    fun y ϑ t ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hlin : HasFDerivAt (fun u ↦ -‖y‖ ^ 2 + ⟪y, u⟫_ℝ)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y) ϑ := by
        have h1 := (hasFDerivAt_const (-‖y‖ ^ 2) ϑ).add
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y).hasFDerivAt
        refine (h1.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by simp [InnerProductSpace.toDual_apply_apply])
      exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ hw_formula y u t)
  have hA : ProblemAssumptions ξ 2 (√2) (1 / 2) 1 0 :=
    { Q_nonneg := fun y ↦ by dsimp [ξ, Q]; positivity
      Q_diff := fun y ↦ (hQ_grad y).differentiableAt
      w_diff_theta := fun y t _ ϑ ↦ (hw_grad_theta y ϑ t).differentiableAt
      F_loc_bdd := fun R ↦ ⟨|R| + |R|, fun y ϑ _ hy hϑ _ ↦ by
        have hy' : ‖y‖ ≤ |R| := hy.trans (le_abs_self R)
        have hϑ' : ‖ϑ‖ ≤ |R| := hϑ.trans (le_abs_self R)
        simpa [ξ, F] using
          (norm_add_le (-y) ϑ).trans (by rw [norm_neg]; exact add_le_add hy' hϑ')⟩
      gradQ_loc_bdd := fun R ↦ ⟨max R 0, fun y hy ↦ by
        rw [show gradient ξ.Q y = y from (hQ_grad y).gradient]
        exact hy.trans (le_max_left R 0)⟩
      gradW_loc_bdd := fun R ↦ ⟨max R 0, fun y ϑ t hy _ _ ↦ by
        dsimp [ξ]
        rw [(hw_grad_theta y ϑ t).gradient]
        exact hy.trans (le_max_left R 0)⟩
      Q_continuous := by dsimp [ξ, Q]; fun_prop
      Q_coercive := by
        dsimp [ξ, Q]
        have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
            (cocompact (EuclideanSpace ℝ (Fin 2))) atTop := tendsto_norm_cocompact_atTop
        have hsq : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
            (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
        exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq
      w_convex := fun y ϑ ϑ' t _ ↦ by
        dsimp [ξ]
        rw [(hw_grad_theta y ϑ t).gradient, hw_formula, hw_formula, inner_sub_right]
        linarith
      alpha0_pos := by norm_num
      attainability := fun y t _ ↦ by
        rw [hw_formula]
        simp only [inner_zero_right, add_zero, ξ, Q]
        linarith
      alpha1_pos := by positivity
      sigma_nonneg := by norm_num
      sigma_lt_one := by norm_num
      gradQ_bound := fun y ↦ by
        rw [show gradient ξ.Q y = y from (hQ_grad y).gradient]
        dsimp [ξ, Q]
        have hs : √(‖y‖ ^ 2 / 2) = ‖y‖ / √2 := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        rw [← Real.sqrt_eq_rpow, hs, mul_div_cancel₀ _ (by positivity)]
      deltaF_nonneg := zero_le_one
      f_bound := fun _ _ ↦ by dsimp [ξ, f]; rw [he₀_norm]
      admissible_iff_const := fun _ ↦ Iff.rfl }
  have hΔ : ((1 : ℝ) * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
    have hpow : (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
    rw [hpow, one_mul, Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v hv ↦ by
      simp only [star_trivial, one_mulVec, dotProduct, Fin.sum_univ_two]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> simp_all)
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)⟩
  have hplant : IsDisturbedPlantSol F f x θ := by
    refine (isDisturbedPlantSol_iff F f x θ).2 fun t _ ↦ ?_
    have hexp : HasDerivAt (fun s ↦ 1 + (1 / 4 : ℝ) * Real.exp (-s))
        (-(1 / 4 : ℝ) * Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t :=
        HasDerivAt.neg (hasDerivAt_id t)
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-s))
          ((1 / 4 : ℝ) * (Real.exp (-t) * (-1))) t :=
        HasDerivAt.const_mul (1 / 4 : ℝ) (HasDerivAt.exp hneg)
      convert (hasDerivAt_const t (1 : ℝ)).add h1 using 1
      ring
    have hx_deriv := (hexp.smul_const e₀).add_const ((1 / 4 : ℝ) • e₁)
    refine hx_deriv.congr_deriv ?_
    dsimp [F, x, θ, f]
    module
  have hQ_lt : ∀ t ∈ Ici (0 : ℝ), Q (x t) < 1 := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnorm_sq : ‖x t‖ ^ 2 = (1 + (1 / 4 : ℝ) * Real.exp (-t)) ^ 2 + (1 / 4 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, horth, horth_rev]
      ring
    dsimp [Q]
    rw [hnorm_sq]
    nlinarith
  have hdeadzone : IsDeadzoneSGLaw F Q 1 1 x θ := by
    refine isDeadzoneSGLaw_of_hasDerivAt (fun t ht ↦
        ((isDisturbedPlantSol_iff F f x θ).1 hplant t ht).continuousAt.continuousWithinAt)
      hA.gradW_loc_bdd fun t ht ↦ ?_
    have hnot : ¬ (1 : ℝ) ≤ Q (x t) := not_le.mpr (hQ_lt t ht)
    simp only [hnot, ↓reduceIte]
    exact hasDerivAt_const t _
  exact ⟨hA, hΔ, hI, by norm_num, hplant, hdeadzone⟩

end Theorem2Proof

end Papers.arxiv_2503_20378
