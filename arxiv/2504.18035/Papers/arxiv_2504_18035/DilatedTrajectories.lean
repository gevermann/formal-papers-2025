module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.TimeDilation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory Invariance, Jacobian, and Compact-Box Bounds for Time-Dilated Trajectories

Auxiliary state-space equivalences, state Jacobian of `dilatedField`, Carathéodory exponential
and Lyapunov dissipation inequalities, and uniform compact-box invariance for Carathéodory
solutions of the time-dilated control system (`\eqref{3iscdalpha}`, `\eqref{3iscdxi}`) in
Section 9 (`sec:3iscdtimecontrol`) of D Bhanu Prakash and D K K Vamsi, *Dynamics and Control of
Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III Functional Response and
Intra-specific Competition among Predators* (`arXiv:2504.18035v1`).

## Main declarations

- `Papers.arxiv_2504_18035.State2`, `Papers.arxiv_2504_18035.State3`,
  `Papers.arxiv_2504_18035.toState2`, `Papers.arxiv_2504_18035.toState3`,
  `Papers.arxiv_2504_18035.inner_toState2`, `Papers.arxiv_2504_18035.norm_toState2_sq`:
  Hilbert-space state carriers and inner-product identities.
- `Papers.arxiv_2504_18035.dilatedField_jacobian_fderiv`: Fréchet derivative of `dilatedField`
  in the state variables `(x, y)`.
- `Papers.arxiv_2504_18035.hasDerivAt_integral_mul_exp_zero`,
  `Papers.arxiv_2504_18035.lyapunovSum_le_trap_of_ae_deriv`,
  `Papers.arxiv_2504_18035.integrableOn_dilatedField_of_continuousOn`,
  `Papers.arxiv_2504_18035.dilated_traj_mem_posQuad_and_box`: Carathéodory positivity persistence
  and uniform compact-box confinement via the Lyapunov function `W = x + y/δ`.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 3 (`sec:3iscdposi`) & Section 9 (`sec:3iscdtimecontrol`): uniform compact confinement
  and state Jacobian for Carathéodory solutions of `\eqref{3iscdalpha}` and `\eqref{3iscdxi}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2504_18035

/-! ### 1. Hilbert-Space State Carriers and Jacobian of `dilatedField` -/

section StateSpacesAndJacobian

/-- Euclidean 2D state space `WithLp 2 (ℝ × ℝ)` for `(x, y)`. -/
abbrev State2 : Type := WithLp 2 (ℝ × ℝ)

/-- Euclidean 3D augmented state space `WithLp 2 (State2 × ℝ)` for `(x, y, s)`. -/
abbrev State3 : Type := WithLp 2 (State2 × ℝ)

/-- Continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] State2`. -/
noncomputable def toState2 : (ℝ × ℝ) ≃L[ℝ] State2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm

/-- Continuous linear equivalence `(State2 × ℝ) ≃L[ℝ] State3`. -/
noncomputable def toState3 : (State2 × ℝ) ≃L[ℝ] State3 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ State2 ℝ).symm

/-- Inner product on `State2` in Cartesian coordinates. -/
theorem inner_toState2 (p q : ℝ × ℝ) :
    inner ℝ (toState2 p) (toState2 q) = p.1 * q.1 + p.2 * q.2 := by
  change inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 q) = _
  rw [WithLp.prod_inner_apply]
  change q.1 * p.1 + q.2 * p.2 = p.1 * q.1 + p.2 * q.2
  ring

/-- Squared Euclidean norm on `State2` in Cartesian coordinates. -/
theorem norm_toState2_sq (p : ℝ × ℝ) : ‖toState2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toState2]; ring

/-- Fréchet derivative of `p ↦ dilatedField γ δ m ε α ξ p` represented by its `2 × 2` Jacobian
matrix. -/
theorem dilatedField_jacobian_fderiv (γ δ m ε α ξ : ℝ) (p : ℝ × ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then 1 + α * ξ - 2 * (1 + α * ξ) / γ * p.1 - 2 * p.1 * p.2 + 3 * p.1 ^ 2 -
          4 / γ * p.1 ^ 3
        else -p.1 ^ 2
      else
        if j = 0 then 2 * p.1 * p.2 * (δ - m - ε * p.2)
        else δ * (p.1 ^ 2 + ξ) - (1 + p.1 ^ 2 + α * ξ) * (m + 2 * ε * p.2)
    HasFDerivAt (dilatedField γ δ m ε α ξ) (ODE.prodMatrixCLM J) p := by
  intro J
  let fx : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fy : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fx p := fx.hasFDerivAt
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) fy p := fy.hasFDerivAt
  have hx2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) ((2 * p.1) • fx) p := by
    refine ((hasDerivAt_pow 2 p.1).comp_hasFDerivAt p hx).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, fx]; ring
  have hy2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) ((2 * p.2) • fy) p := by
    refine ((hasDerivAt_pow 2 p.2).comp_hasFDerivAt p hy).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, fy]; ring
  have h1_lin : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (1 - q.1 / γ)) ((1 - 2 * p.1 / γ) • fx) p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 / γ) (γ⁻¹ • fx) p :=
      (hx.const_mul γ⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ div_eq_inv_mul q.1 γ)
    refine (hx.fun_mul ((hasFDerivAt_const (1 : ℝ) p).fun_sub hdiv)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, fx]; ring
  have hden : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + q.1 ^ 2 + α * ξ) ((2 * p.1) • fx) p := by
    simpa using (hx2.const_add 1).add_const (α * ξ)
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ dilatedFst γ α ξ q.1 q.2)
      ((J 0 0) • fx + (J 0 1) • fy) p := by
    have hd := (h1_lin.fun_mul hden).fun_sub (hx2.fun_mul hy)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      rw [dilatedFst_def])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [J, Matrix.of_apply, Fin.isValue, ↓reduceIte, add_apply, sub_apply,
      smul_apply, smul_eq_mul, fx, fy]
    have h01 : (if (1 : Fin 2) = 0 then
        1 + α * ξ - 2 * (1 + α * ξ) / γ * p.1 - 2 * p.1 * p.2 + 3 * p.1 ^ 2 - 4 / γ * p.1 ^ 3
        else -p.1 ^ 2) = -p.1 ^ 2 := by simp
    rw [h01]
    ring
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ dilatedSnd δ m ε α ξ q.1 q.2)
      ((J 1 0) • fx + (J 1 1) • fy) p := by
    have hA : HasFDerivAt (fun q : ℝ × ℝ ↦ δ * (q.1 ^ 2 + ξ) * q.2)
        ((2 * δ * p.1 * p.2) • fx + (δ * (p.1 ^ 2 + ξ)) • fy) p := by
      have ha := ((hx2.add_const ξ).const_mul δ).fun_mul hy
      refine ha.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, smul_eq_mul, fx, fy]; ring
    have hB : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 + q.1 ^ 2 + α * ξ) * (m * q.2 + ε * q.2 ^ 2))
        ((2 * p.1 * (m * p.2 + ε * p.2 ^ 2)) • fx +
          ((1 + p.1 ^ 2 + α * ξ) * (m + 2 * ε * p.2)) • fy) p := by
      have hb := hden.fun_mul ((hy.const_mul m).fun_add (hy2.const_mul ε))
      refine hb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, smul_eq_mul, fx, fy]; ring
    refine ((hA.fun_sub hB).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      rw [dilatedSnd_def])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [J, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, add_apply, sub_apply,
      smul_apply, smul_eq_mul, fx, fy]
    ring
  exact hfst.prodMk hsnd

end StateSpacesAndJacobian

/-! ### 2. Carathéodory Positivity Persistence and Uniform Compact-Box Bounds -/

section CaratheodoryBoxBounds

/-- Exponential integrating-factor formula for absolutely continuous solutions of
`x'(s) = r(s) x(s)` a.e. on `[0, S]`. -/
theorem hasDerivAt_integral_mul_exp_zero {r : ℝ → ℝ} {x : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 S)
    (hr_int : IntegrableOn r (Icc 0 S))
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 S), HasDerivAt x (r s * x s) s) :
    ∀ s ∈ Icc 0 S, x s = x 0 * Real.exp (∫ u in (0 : ℝ)..s, r u) := by
  intro s hs
  have hr_i : IntervalIntegrable r volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hr_int
  let K : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  let Φ : ℝ → ℝ := fun t ↦ x t * Real.exp (-K t)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 S :=
    hx_ac.mul
      ((hr_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
        fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hd_zero : ∀ᵐ t ∂volume.restrict (Icc 0 S), deriv Φ t = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral hr_i,
      (ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with t htK htx ht
    have hK_d := htK (by rwa [uIcc_of_le hS]) 0 (by rw [uIcc_of_le hS]; exact left_mem_Icc.mpr hS)
    have hdΦ : HasDerivAt Φ ((r t * x t - x t * r t) * Real.exp (-K t)) t :=
      ((htx ht).mul hK_d.neg.exp).congr_deriv (by simp only [K, Pi.neg_apply]; ring)
    rw [hdΦ.deriv]
    ring
  have hsub : Φ s - Φ 0 = ∫ t in (0 : ℝ)..s, deriv Φ t :=
    (hΦ_ac.mono (c := 0) (d := s)
      (by
        rw [uIcc_of_le hS, uIcc_of_le hs.1]
        exact Icc_subset_Icc_right hs.2)).integral_deriv_eq_sub.symm
  have hint0 : ∫ t in (0 : ℝ)..s, deriv Φ t = 0 := by
    have hz : (∫ t in (0 : ℝ)..s, deriv Φ t) = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd_zero] with t ht hmem
      rw [uIoc_of_le hs.1] at hmem
      exact ht ⟨hmem.1.le, hmem.2.trans hs.2⟩
    simpa only [intervalIntegral.integral_zero] using hz
  have hΦs : Φ s = x 0 := by linarith [show Φ 0 = x 0 by simp [Φ, K]]
  calc x s = Φ s * Real.exp (K s) := by
        simp only [Φ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = x 0 * Real.exp (∫ u in (0 : ℝ)..s, r u) := by rw [hΦs]

/-- Uniform Lyapunov upper bound `x(s) + y(s)/δ ≤ B` along absolutely continuous trajectories
whose derivatives satisfy `x' = lam * rescaledFst` and `y' = lam * rescaledSnd` a.e. -/
theorem lyapunovSum_le_trap_of_ae_deriv {γ δ m ε : ℝ} {S M_lyap B : ℝ}
    {x y lam α_ctrl ξ_ctrl : ℝ → ℝ}
    (hS : 0 ≤ S) (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 S)
    (hy_ac : AbsolutelyContinuousOnInterval y 0 S)
    (hy_nn : ∀ s ∈ Icc 0 S, 0 ≤ y s)
    (hlam_int : IntegrableOn lam (Icc 0 S))
    (hlam_nn : ∀ s ∈ Icc 0 S, 0 ≤ lam s)
    (hα_nn : ∀ s ∈ Icc 0 S, 0 ≤ α_ctrl s)
    (hξ_nn : ∀ s ∈ Icc 0 S, 0 ≤ ξ_ctrl s)
    (hM_bd : ∀ s ∈ Icc 0 S, lyapunovBound γ δ m ε (ξ_ctrl s) 1 ≤ M_lyap)
    (hB : max M_lyap (x 0 + y 0 / δ) ≤ B)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 S),
      HasDerivAt x (lam s * rescaledFst γ (α_ctrl s) (ξ_ctrl s) (x s) (y s)) s)
    (hy_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 S),
      HasDerivAt y (lam s * rescaledSnd δ m ε (α_ctrl s) (ξ_ctrl s) (x s) (y s)) s) :
    ∀ s ∈ Icc 0 S, x s + y s / δ ≤ B := by
  intro s hs
  let W : ℝ → ℝ := fun t ↦ x t + y t / δ
  have hW_ac : AbsolutelyContinuousOnInterval W 0 S :=
    hx_ac.add ((hy_ac.const_mul δ⁻¹).congr fun t _ ↦ by rw [div_eq_inv_mul])
  have hlam_i : IntervalIntegrable lam volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hlam_int
  let K : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, lam u
  let Φ : ℝ → ℝ := fun t ↦ (W t - M_lyap) * Real.exp (K t)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 S :=
    (hW_ac.sub (LipschitzWith.const M_lyap).lipschitzOnWith.absolutelyContinuousOnInterval).mul
      ((hlam_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
        fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hd_nonpos : ∀ᵐ t ∂volume.restrict (Icc 0 S), deriv Φ t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral hlam_i,
      (ae_restrict_iff' measurableSet_Icc).mp hx_deriv,
      (ae_restrict_iff' measurableSet_Icc).mp hy_deriv] with t htK htx hty ht
    have hK_d := htK (by rwa [uIcc_of_le hS]) 0 (by rw [uIcc_of_le hS]; exact left_mem_Icc.mpr hS)
    have hW_d : HasDerivAt W
        (lam t * (rescaledFst γ (α_ctrl t) (ξ_ctrl t) (x t) (y t) +
          rescaledSnd δ m ε (α_ctrl t) (ξ_ctrl t) (x t) (y t) / δ)) t := by
      have h := (htx ht).fun_add ((hty ht).div_const δ)
      refine h.congr_deriv ?_
      ring
    have hdΦ : HasDerivAt Φ
        (lam t * (rescaledFst γ (α_ctrl t) (ξ_ctrl t) (x t) (y t) +
          rescaledSnd δ m ε (α_ctrl t) (ξ_ctrl t) (x t) (y t) / δ + (W t - M_lyap)) *
          Real.exp (K t)) t := by
      have h := (hW_d.sub_const M_lyap).mul hK_d.exp
      refine h.congr_deriv ?_
      dsimp only [K]; ring
    rw [hdΦ.deriv]
    have hdiss := lyapunovSum_dissipation_le (m := m) (K := 1) (x t) hγ hδ hε (hα_nn t ht)
      (hξ_nn t ht) (hy_nn t ht)
    have hM := hM_bd t ht
    have hsum_le : rescaledFst γ (α_ctrl t) (ξ_ctrl t) (x t) (y t) +
        rescaledSnd δ m ε (α_ctrl t) (ξ_ctrl t) (x t) (y t) / δ + (W t - M_lyap) ≤ 0 := by
      dsimp only [W]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hlam_nn t ht) hsum_le) (Real.exp_nonneg _)
  have hint_le : Φ s - Φ 0 ≤ 0 := by
    have hmono := hΦ_ac.mono (c := 0) (d := s)
      (by rw [uIcc_of_le hS, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    rw [← hmono.integral_deriv_eq_sub]
    have hle : (∫ t in (0 : ℝ)..s, deriv Φ t) ≤ ∫ _ in (0 : ℝ)..s, (0 : ℝ) :=
      intervalIntegral.integral_mono_ae_restrict hs.1 hmono.intervalIntegrable_deriv
        intervalIntegrable_const ((ae_restrict_iff' measurableSet_Icc).mpr (by
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd_nonpos] with t ht hmem
          exact ht ⟨hmem.1, hmem.2.trans hs.2⟩))
    simpa only [intervalIntegral.integral_zero] using hle
  have hK_nn : 0 ≤ K s := intervalIntegral.integral_nonneg hs.1 fun u hu ↦
    hlam_nn u ⟨hu.1, hu.2.trans hs.2⟩
  have hexp_le : Real.exp (-K s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hΦ0 : Φ 0 = W 0 - M_lyap := by simp [Φ, K]
  have hWs : W s ≤ M_lyap + (W 0 - M_lyap) * Real.exp (-K s) := by
    have hle : (W s - M_lyap) * Real.exp (K s) ≤ W 0 - M_lyap := by linarith
    calc W s = M_lyap + ((W s - M_lyap) * Real.exp (K s)) * Real.exp (-K s) := by
          simp only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
      _ ≤ M_lyap + (W 0 - M_lyap) * Real.exp (-K s) := by gcongr
  have hconv : M_lyap + (W 0 - M_lyap) * Real.exp (-K s) ≤ max M_lyap (W 0) := by
    have h1 : M_lyap ≤ max M_lyap (W 0) := le_max_left _ _
    have h2 : W 0 ≤ max M_lyap (W 0) := le_max_right _ _
    nlinarith [Real.exp_pos (-K s), sub_nonneg.mpr hexp_le]
  exact (hWs.trans hconv).trans (by simpa [W] using hB)

/-- Bochner integrability of `r ↦ dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r)` on `[0, S]`
for bounded measurable controls and a continuous trajectory `z`. -/
theorem integrableOn_dilatedField_of_continuousOn {γ δ m ε ξ_max S : ℝ}
    {α_ctrl ξ_ctrl : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    (hα_meas : AEStronglyMeasurable α_ctrl (volume.restrict (Icc 0 S)))
    (hξ_meas : AEStronglyMeasurable ξ_ctrl (volume.restrict (Icc 0 S)))
    (hα_bdd : ∃ Mα, ∀ s, |α_ctrl s| ≤ Mα)
    (hξ_nn : ∀ s, 0 ≤ ξ_ctrl s) (hξ_le : ∀ s, ξ_ctrl s ≤ ξ_max)
    (hz_cont : ContinuousOn z (Icc 0 S)) :
    IntegrableOn (fun r ↦ dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r)) (Icc 0 S) := by
  have hfm := aestronglyMeasurable_dilatedField (γ := γ) (δ := δ) (m := m) (ε := ε)
    hα_meas hξ_meas hz_cont
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  obtain ⟨Mα, hMα⟩ := hα_bdd
  have hMz0 : 0 ≤ max Mz 0 := le_max_right _ _
  have hMα0 : 0 ≤ max Mα 0 := le_max_right _ _
  have hξ_max_nn : 0 ≤ ξ_max := (hξ_nn 0).trans (hξ_le 0)
  let M_den : ℝ := 1 + (max Mz 0) ^ 2 + max Mα 0 * ξ_max
  let C₁ : ℝ := max Mz 0 * (1 + max Mz 0 / γ) * M_den + (max Mz 0) ^ 2 * max Mz 0
  let C₂ : ℝ := δ * ((max Mz 0) ^ 2 + ξ_max) * max Mz 0 +
    M_den * (|m| * max Mz 0 + ε * (max Mz 0) ^ 2)
  refine (integrableOn_const (C := max C₁ C₂) (hs := measure_Icc_lt_top.ne)).mono' hfm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hx1 : |(z r).1| ≤ max Mz 0 := ((le_max_left _ _).trans (hMz r hr)).trans (le_max_left _ _)
  have hy1 : |(z r).2| ≤ max Mz 0 := ((le_max_right _ _).trans (hMz r hr)).trans (le_max_left _ _)
  have hα1 : |α_ctrl r| ≤ max Mα 0 := (hMα r).trans (le_max_left _ _)
  have hξ1 : |ξ_ctrl r| ≤ ξ_max := by rw [abs_of_nonneg (hξ_nn r)]; exact hξ_le r
  have hden : |1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r| ≤ M_den := by
    calc |1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r|
        ≤ |1 + (z r).1 ^ 2| + |α_ctrl r * ξ_ctrl r| := abs_add_le _ _
      _ ≤ (|1| + |(z r).1 ^ 2|) + |α_ctrl r| * |ξ_ctrl r| := by
          rw [abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ M_den := by rw [abs_one, abs_pow]; dsimp [M_den]; gcongr
  have h1g : |1 - (z r).1 / γ| ≤ 1 + max Mz 0 / γ := by
    calc |1 - (z r).1 / γ| ≤ |1| + |(z r).1 / γ| := abs_sub _ _
      _ = 1 + |(z r).1| / γ := by rw [abs_one, abs_div, abs_of_pos hγ]
      _ ≤ 1 + max Mz 0 / γ := by gcongr
  have h1 : |dilatedFst γ (α_ctrl r) (ξ_ctrl r) (z r).1 (z r).2| ≤ C₁ := by
    rw [dilatedFst_def]
    have hs := abs_sub ((z r).1 * (1 - (z r).1 / γ) * (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r))
      ((z r).1 ^ 2 * (z r).2)
    simp only [abs_mul, abs_pow] at hs
    have hp1 := mul_le_mul (mul_le_mul hx1 h1g (abs_nonneg _) hMz0) hden (abs_nonneg _)
      (mul_nonneg hMz0 (by positivity))
    have hp2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1 2) hy1 (abs_nonneg _)
      (pow_nonneg hMz0 2)
    dsimp [C₁]; linarith
  have h2 : |dilatedSnd δ m ε (α_ctrl r) (ξ_ctrl r) (z r).1 (z r).2| ≤ C₂ := by
    rw [dilatedSnd_def]
    have hA : |δ * ((z r).1 ^ 2 + ξ_ctrl r) * (z r).2| ≤
        δ * ((max Mz 0) ^ 2 + ξ_max) * max Mz 0 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hδ.le) hy1 (abs_nonneg _) (by positivity)
      calc |(z r).1 ^ 2 + ξ_ctrl r| ≤ |(z r).1 ^ 2| + |ξ_ctrl r| := abs_add_le _ _
        _ ≤ (max Mz 0) ^ 2 + ξ_max := by rw [abs_pow]; gcongr
    have hB : |m * (z r).2 + ε * (z r).2 ^ 2| ≤ |m| * max Mz 0 + ε * (max Mz 0) ^ 2 := by
      calc |m * (z r).2 + ε * (z r).2 ^ 2| ≤ |m * (z r).2| + |ε * (z r).2 ^ 2| := abs_add_le _ _
        _ = |m| * |(z r).2| + ε * |(z r).2| ^ 2 := by rw [abs_mul, abs_mul, abs_pow, abs_of_pos hε]
        _ ≤ |m| * max Mz 0 + ε * (max Mz 0) ^ 2 := by gcongr
    have hs := abs_sub (δ * ((z r).1 ^ 2 + ξ_ctrl r) * (z r).2)
      ((1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r) * (m * (z r).2 + ε * (z r).2 ^ 2))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ] at hs
    rw [abs_mul, abs_mul, abs_of_pos hδ] at hA
    have hp := mul_le_mul hden hB (abs_nonneg _) (by positivity)
    dsimp [C₂]; linarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

/-- Positive-quadrant persistence and uniform compact-box confinement `[0, B] × [0, δ B]` for any
Carathéodory solution of the time-dilated system starting in `posQuad`. -/
theorem dilated_traj_mem_posQuad_and_box {γ δ m ε ξ_max S M_lyap B : ℝ}
    {α_ctrl ξ_ctrl : ℝ → ℝ} {z : ℝ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    (hS : 0 ≤ S) (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hz₀ : z₀ ∈ posQuad)
    (hα_meas : AEStronglyMeasurable α_ctrl (volume.restrict (Icc 0 S)))
    (hξ_meas : AEStronglyMeasurable ξ_ctrl (volume.restrict (Icc 0 S)))
    (hα_nn : ∀ s, 0 ≤ α_ctrl s) (hα_bdd : ∃ Mα, ∀ s, |α_ctrl s| ≤ Mα)
    (hξ_nn : ∀ s, 0 ≤ ξ_ctrl s) (hξ_le : ∀ s, ξ_ctrl s ≤ ξ_max)
    (hM_bd : ∀ s ∈ Icc 0 S, lyapunovBound γ δ m ε (ξ_ctrl s) 1 ≤ M_lyap)
    (hB : max M_lyap (lyapunovSum δ z₀) ≤ B)
    (hz_cont : ContinuousOn z (Icc 0 S))
    (hz_sol : ∀ s ∈ Icc 0 S, z s = z₀ + ∫ r in (0 : ℝ)..s,
      dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r)) :
    (∀ s ∈ Icc 0 S, z s ∈ posQuad) ∧ (∀ s ∈ Icc 0 S, z s ∈ Icc 0 B ×ˢ Icc 0 (δ * B)) := by
  have hint := integrableOn_dilatedField_of_continuousOn (m := m) hγ hδ hε hα_meas hξ_meas
    hα_bdd hξ_nn hξ_le hz_cont
  have h_int : IntervalIntegrable (fun r ↦ dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r))
      volume 0 S := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hint
  have hz_ac : AbsolutelyContinuousOnInterval z 0 S :=
    (LipschitzWith.const z₀ |>.lipschitzOnWith.absolutelyContinuousOnInterval.add
      (h_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
      (fun t ht ↦ by rw [uIcc_of_le hS] at ht; exact (hz_sol t ht).symm)
  let x : ℝ → ℝ := fun s ↦ (z s).1
  let y : ℝ → ℝ := fun s ↦ (z s).2
  have hx_ac : AbsolutelyContinuousOnInterval x 0 S :=
    LipschitzWith.prod_fst.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _)
      hz_ac
  have hy_ac : AbsolutelyContinuousOnInterval y 0 S :=
    LipschitzWith.prod_snd.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _)
      hz_ac
  have hz_d : ∀ᵐ s ∂volume.restrict (Icc 0 S),
      HasDerivAt z (dilatedField γ δ m ε (α_ctrl s) (ξ_ctrl s) (z s)) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s, s ≠ (0 : ℝ) := by simp [ae_iff]
    have hneS : ∀ᵐ s, s ≠ S := by simp [ae_iff]
    filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral h_int, hne0, hneS]
      with s hs hs0 hsS hmem
    have hs_oo : s ∈ Ioo 0 S :=
      ⟨lt_of_le_of_ne hmem.1 hs0.symm, lt_of_le_of_ne hmem.2 hsS⟩
    have hd := (hs (uIcc_of_le hS ▸ hmem) 0
      (uIcc_of_le hS ▸ left_mem_Icc.mpr hS)).const_add z₀
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs_oo.1 hs_oo.2] with t ht
    exact hz_sol t ht
  let rx : ℝ → ℝ := fun s ↦
    (1 - x s / γ) * (1 + x s ^ 2 + α_ctrl s * ξ_ctrl s) - x s * y s
  let ry : ℝ → ℝ := fun s ↦
    δ * (x s ^ 2 + ξ_ctrl s) - (1 + x s ^ 2 + α_ctrl s * ξ_ctrl s) * (m + ε * y s)
  have hx_cont : ContinuousOn x (Icc 0 S) := continuous_fst.comp_continuousOn hz_cont
  have hy_cont : ContinuousOn y (Icc 0 S) := continuous_snd.comp_continuousOn hz_cont
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  obtain ⟨Mα, hMα⟩ := hα_bdd
  have hMz0 : 0 ≤ max Mx 0 := le_max_right _ _
  have hMy0 : 0 ≤ max My 0 := le_max_right _ _
  have hMα0 : 0 ≤ max Mα 0 := le_max_right _ _
  have hξ_max_nn : 0 ≤ ξ_max := (hξ_nn 0).trans (hξ_le 0)
  have hrx_int : IntegrableOn rx (Icc 0 S) := by
    have hmeas : AEStronglyMeasurable rx (volume.restrict (Icc 0 S)) := by
      have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
        aestronglyMeasurable_const
      have hxm := hx_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc
      have hym := hy_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc
      have hx_div : AEStronglyMeasurable (fun s ↦ x s / γ) (volume.restrict (Icc 0 S)) :=
        hxm.mul_const γ⁻¹ |>.congr (Eventually.of_forall fun s ↦ (div_eq_mul_inv (x s) γ).symm)
      exact ((hc1.sub hx_div).mul ((hc1.add (hxm.pow 2)).add (hα_meas.mul hξ_meas))).sub
        (hxm.mul hym)
    let Crx : ℝ :=
      (1 + max Mx 0 / γ) * (1 + (max Mx 0) ^ 2 + max Mα 0 * ξ_max) + max Mx 0 * max My 0
    refine (integrableOn_const (C := Crx) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hx1 : |x s| ≤ max Mx 0 := (hMx s hs).trans (le_max_left _ _)
    have hy1 : |y s| ≤ max My 0 := (hMy s hs).trans (le_max_left _ _)
    have hα1 : |α_ctrl s| ≤ max Mα 0 := (hMα s).trans (le_max_left _ _)
    have hξ1 : |ξ_ctrl s| ≤ ξ_max := by rw [abs_of_nonneg (hξ_nn s)]; exact hξ_le s
    have h1 : |1 - x s / γ| ≤ 1 + max Mx 0 / γ := by
      calc |1 - x s / γ| ≤ |1| + |x s / γ| := abs_sub _ _
        _ = 1 + |x s| / γ := by rw [abs_one, abs_div, abs_of_pos hγ]
        _ ≤ 1 + max Mx 0 / γ := by gcongr
    have h2 : |1 + x s ^ 2 + α_ctrl s * ξ_ctrl s| ≤ 1 + (max Mx 0) ^ 2 + max Mα 0 * ξ_max := by
      calc |1 + x s ^ 2 + α_ctrl s * ξ_ctrl s|
          ≤ |1 + x s ^ 2| + |α_ctrl s * ξ_ctrl s| := abs_add_le _ _
        _ ≤ (|1| + |x s ^ 2|) + |α_ctrl s| * |ξ_ctrl s| := by
            rw [abs_mul]; gcongr; exact abs_add_le _ _
        _ ≤ 1 + (max Mx 0) ^ 2 + max Mα 0 * ξ_max := by rw [abs_one, abs_pow]; gcongr
    have hxy : |x s * y s| ≤ max Mx 0 * max My 0 := by
      rw [abs_mul]; exact mul_le_mul hx1 hy1 (abs_nonneg _) (le_trans (abs_nonneg _) hx1)
    rw [Real.norm_eq_abs]
    calc |rx s| ≤ |(1 - x s / γ) * (1 + x s ^ 2 + α_ctrl s * ξ_ctrl s)| + |x s * y s| :=
          abs_sub _ _
      _ = |1 - x s / γ| * |1 + x s ^ 2 + α_ctrl s * ξ_ctrl s| + |x s * y s| := by rw [abs_mul]
      _ ≤ Crx := by dsimp [Crx]; gcongr
  have hry_int : IntegrableOn ry (Icc 0 S) := by
    have hmeas : AEStronglyMeasurable ry (volume.restrict (Icc 0 S)) := by
      have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
        aestronglyMeasurable_const
      have hxm := hx_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc
      have hym := hy_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc
      exact (aestronglyMeasurable_const.mul ((hxm.pow 2).add hξ_meas)).sub
        (((hc1.add (hxm.pow 2)).add (hα_meas.mul hξ_meas)).mul
          (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hym)))
    let Cry : ℝ := δ * ((max Mx 0) ^ 2 + ξ_max) +
      (1 + (max Mx 0) ^ 2 + max Mα 0 * ξ_max) * (|m| + ε * max My 0)
    refine (integrableOn_const (C := Cry) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hx1 : |x s| ≤ max Mx 0 := (hMx s hs).trans (le_max_left _ _)
    have hy1 : |y s| ≤ max My 0 := (hMy s hs).trans (le_max_left _ _)
    have hα1 : |α_ctrl s| ≤ max Mα 0 := (hMα s).trans (le_max_left _ _)
    have hξ1 : |ξ_ctrl s| ≤ ξ_max := by rw [abs_of_nonneg (hξ_nn s)]; exact hξ_le s
    have hA : |δ * (x s ^ 2 + ξ_ctrl s)| ≤ δ * ((max Mx 0) ^ 2 + ξ_max) := by
      rw [abs_mul, abs_of_pos hδ]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      calc |x s ^ 2 + ξ_ctrl s| ≤ |x s ^ 2| + |ξ_ctrl s| := abs_add_le _ _
        _ ≤ (max Mx 0) ^ 2 + ξ_max := by rw [abs_pow]; gcongr
    have h2 : |1 + x s ^ 2 + α_ctrl s * ξ_ctrl s| ≤ 1 + (max Mx 0) ^ 2 + max Mα 0 * ξ_max := by
      calc |1 + x s ^ 2 + α_ctrl s * ξ_ctrl s|
          ≤ |1 + x s ^ 2| + |α_ctrl s * ξ_ctrl s| := abs_add_le _ _
        _ ≤ (|1| + |x s ^ 2|) + |α_ctrl s| * |ξ_ctrl s| := by
            rw [abs_mul]; gcongr; exact abs_add_le _ _
        _ ≤ 1 + (max Mx 0) ^ 2 + max Mα 0 * ξ_max := by rw [abs_one, abs_pow]; gcongr
    have hB : |m + ε * y s| ≤ |m| + ε * max My 0 := by
      calc |m + ε * y s| ≤ |m| + |ε * y s| := abs_add_le _ _
        _ = |m| + ε * |y s| := by rw [abs_mul, abs_of_pos hε]
        _ ≤ |m| + ε * max My 0 := by gcongr
    rw [Real.norm_eq_abs]
    calc |ry s| ≤ |δ * (x s ^ 2 + ξ_ctrl s)| +
            |(1 + x s ^ 2 + α_ctrl s * ξ_ctrl s) * (m + ε * y s)| := abs_sub _ _
      _ = |δ * (x s ^ 2 + ξ_ctrl s)| + |1 + x s ^ 2 + α_ctrl s * ξ_ctrl s| * |m + ε * y s| := by
            rw [abs_mul, abs_mul, abs_of_pos hδ]
      _ ≤ Cry := by dsimp [Cry]; gcongr
  have hx_d : ∀ᵐ s ∂volume.restrict (Icc 0 S), HasDerivAt x (rx s * x s) s := by
    filter_upwards [hz_d] with s hs
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hs).congr_deriv
      (by change (dilatedField γ δ m ε (α_ctrl s) (ξ_ctrl s) (z s)).1 = rx s * x s
          rw [dilatedField_apply, dilatedFst_def]; dsimp only [rx]; ring)
  have hy_d : ∀ᵐ s ∂volume.restrict (Icc 0 S), HasDerivAt y (ry s * y s) s := by
    filter_upwards [hz_d] with s hs
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hs).congr_deriv
      (by change (dilatedField γ δ m ε (α_ctrl s) (ξ_ctrl s) (z s)).2 = ry s * y s
          rw [dilatedField_apply, dilatedSnd_def]; dsimp only [ry]; ring)
  have hx_exp := hasDerivAt_integral_mul_exp_zero hS hx_ac hrx_int hx_d
  have hy_exp := hasDerivAt_integral_mul_exp_zero hS hy_ac hry_int hy_d
  have hz0 : z 0 = z₀ := by simpa using hz_sol 0 (left_mem_Icc.mpr hS)
  have hx_pos : ∀ s ∈ Icc 0 S, 0 < x s := fun s hs ↦ by
    rw [hx_exp s hs]; exact mul_pos (by simp [x, hz0, hz₀.1]) (Real.exp_pos _)
  have hy_pos : ∀ s ∈ Icc 0 S, 0 < y s := fun s hs ↦ by
    rw [hy_exp s hs]; exact mul_pos (by simp [y, hz0, hz₀.2]) (Real.exp_pos _)
  let w : ℝ → ℝ := fun s ↦ 1 + x s ^ 2 + α_ctrl s * ξ_ctrl s
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 S)) := by
    have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
      aestronglyMeasurable_const
    exact (hc1.add ((hx_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc).pow 2)).add
      (hα_meas.mul hξ_meas)
  have hw_nn : ∀ s ∈ Icc 0 S, 0 ≤ w s := fun s _ ↦ by
    dsimp only [w]; nlinarith [sq_nonneg (x s), mul_nonneg (hα_nn s) (hξ_nn s)]
  have hw_int : IntegrableOn w (Icc 0 S) := by
    let Cw : ℝ := 1 + (max Mx 0) ^ 2 + max Mα 0 * ξ_max
    refine (integrableOn_const (C := Cw) (hs := measure_Icc_lt_top.ne)).mono' hw_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hx1 : |x s| ≤ max Mx 0 := (hMx s hs).trans (le_max_left _ _)
    have hα1 : |α_ctrl s| ≤ max Mα 0 := (hMα s).trans (le_max_left _ _)
    have hxsq : x s ^ 2 ≤ (max Mx 0) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx1 2
    have hαξ : α_ctrl s * ξ_ctrl s ≤ max Mα 0 * ξ_max :=
      mul_le_mul ((le_abs_self _).trans hα1) (hξ_le s) (hξ_nn s) hMα0
    rw [Real.norm_of_nonneg (hw_nn s hs)]; dsimp [w, Cw]; linarith
  have hx_d' : ∀ᵐ s ∂volume.restrict (Icc 0 S),
      HasDerivAt x (w s * rescaledFst γ (α_ctrl s) (ξ_ctrl s) (x s) (y s)) s := by
    filter_upwards [hx_d] with s hs
    refine hs.congr_deriv ?_
    have hden : 1 + x s ^ 2 + α_ctrl s * ξ_ctrl s ≠ 0 := by
      nlinarith [sq_nonneg (x s), mul_nonneg (hα_nn s) (hξ_nn s)]
    dsimp only [rx, w]; rw [rescaledFst_def]; field_simp [hden]
  have hy_d' : ∀ᵐ s ∂volume.restrict (Icc 0 S),
      HasDerivAt y (w s * rescaledSnd δ m ε (α_ctrl s) (ξ_ctrl s) (x s) (y s)) s := by
    filter_upwards [hy_d] with s hs
    refine hs.congr_deriv ?_
    have hden : 1 + x s ^ 2 + ξ_ctrl s * α_ctrl s ≠ 0 := by
      nlinarith [sq_nonneg (x s), mul_nonneg (hα_nn s) (hξ_nn s)]
    dsimp only [ry, w]; rw [rescaledSnd_def]; field_simp [hden]; ring
  have hM_bd' : ∀ s ∈ Icc 0 S, lyapunovBound γ δ m ε (ξ_ctrl s) 1 ≤ B := fun s hs ↦
    (hM_bd s hs).trans ((le_max_left _ _).trans hB)
  have hB0 : max B (lyapunovSum δ (x 0, y 0)) ≤ B := by
    have h0 : lyapunovSum δ (x 0, y 0) ≤ B := by
      simpa only [x, y, hz0] using (le_max_right M_lyap (lyapunovSum δ z₀)).trans hB
    exact max_le le_rfl h0
  have htrap := lyapunovSum_le_trap_of_ae_deriv hS hγ hδ hε hx_ac hy_ac
    (fun s hs ↦ (hy_pos s hs).le) hw_int hw_nn (fun s _ ↦ hα_nn s) (fun s _ ↦ hξ_nn s) hM_bd'
    hB0 hx_d' hy_d'
  refine ⟨fun s hs ↦ ⟨hx_pos s hs, hy_pos s hs⟩, fun s hs ↦ ?_⟩
  have hW := htrap s hs
  refine ⟨⟨(hx_pos s hs).le, by linarith [div_nonneg (hy_pos s hs).le hδ.le]⟩,
    ⟨(hy_pos s hs).le, ?_⟩⟩
  rw [mul_comm, ← div_le_iff₀ hδ]
  linarith [(hx_pos s hs).le]

end CaratheodoryBoxBounds

end Papers.arxiv_2504_18035

end
