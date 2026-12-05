module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Henneking, Sreeram Venkat, Omar
   Ghattas, "Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems
   With Application to Digital Twins for Tsunami Early Warning", arXiv:2501.14911,
   https://arxiv.org/abs/2501.14911, DOI: https://doi.org/10.1016/j.jcp.2026.114682. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.Optimization.Control.Controllability.Basic

import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Continuous and Discrete LTI Systems and p2o / p2q Maps

Continuous-time and discrete-time linear time-invariant (LTI) systems, parameter-to-observable
(`p2oMatrix`) and parameter-to-QoI (`p2qMatrix`) block lower-triangular Toeplitz maps, Forward
Euler and RK4 time-stepping matrices, and multi-rate subsampled p2q operators.

## Main declarations

- **Continuous LTI**: `contLtiOutput`, `contLtiQoI`, `contLtiOutput_eq_duhamel`,
  `contLtiOutput_eq_duhamel_of_classical`, `contLtiOutput_zeroInit_eq_duhamel`,
  `contLtiQoI_eq_duhamel`, `contLtiQoI_eq_duhamel_of_classical`, `contLtiQoI_zeroInit_eq_duhamel`,
  `isInhomogeneousMildSolution_sub_realOperator`, `contLtiOutput_sub_unforced_eq_zeroInit`,
  `contLtiQoI_sub_unforced_eq_zeroInit`, `contLtiOutput_zeroInit_shift`,
  `contLtiQoI_zeroInit_shift`.
- **Discrete LTI & block Toeplitz maps**: `discreteLtiState`, `discreteLtiObs`, `discreteLtiQoI`,
  `discreteLtiState_eq_unforced_add_zeroInit`, `discreteLtiObs_zeroInit_eq_sum`,
  `discreteLtiObs_zeroInit_eq_sum_reflect`, `discreteLtiQoI_zeroInit_eq_sum`, `p2oMatrix`,
  `p2qMatrix`, `p2oMatrix_mulVec_eq_discreteLtiObs`, `p2qMatrix_mulVec_eq_discreteLtiQoI`,
  `isBlockToeplitz_p2oMatrix`, `isBlockLowerTriangular_p2oMatrix`, `isBlockToeplitz_p2qMatrix`,
  `isBlockLowerTriangular_p2qMatrix`.
- **Time-stepping & multi-rate p2q**: `eulerLtiTransition`, `eulerLtiInput`, `eulerLti_step_eq`,
  `discreteLtiState_eulerLti_succ`, `rk4LtiTransition`, `rk4LtiInput`, `rk4Step_linearLti_eq`,
  `discreteLtiState_rk4Lti_succ`, `stridedP2QMatrix`, `stridedP2QMatrix_one_eq_p2qMatrix`,
  `stridedP2QMatrix_mulVec_eq_subsampled`.
- **Non-vacuity witnesses**: `contLti_real_nonvacuity_witness`,
  `discreteLti_fin2_nonvacuity_witness`.

## Source correspondence

- `JCP-tsunami-paper.tex` (Section 2): `\label{eq:LTI}`, `\label{eq:LTI-qoi}`
  (continuous LTI & Duhamel); `\label{eq:LTI-time-stepping}`, `\label{eq:LTI-time-discrete}`
  (`discreteLtiState`, `discreteLtiObs`, convolution sums); `\label{eq:LTI-matrix}`,
  `\label{eq:ShiftInvariance}`, `\label{eq:p2o}` (`p2oMatrix`); `\label{eq:p2q}`, eq. `(2.16)`,
  and multi-rate Remark (`discreteLtiQoI`, `p2qMatrix`, `stridedP2QMatrix`); fn. 2 (Forward Euler).
- `JCP-tsunami-paper.tex` (Section 5, RK4): `rk4LtiTransition`,
  `rk4LtiInput`, `rk4Step_linearLti_eq`, `discreteLtiState_rk4Lti_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2501_14911

open scoped Matrix

/-! ### 1. Continuous LTI system, Duhamel formula, and shift invariance -/

section ContinuousLTI

open MeasureTheory Set TauCeti.Semigroups

section ContMaps

variable {W Y : Type*} [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Continuous-time LTI observable output `d(t) = B (w t)` for observation operator `B`. -/
def contLtiOutput (B : W →L[ℝ] Y) (w : ℝ → W) (t : ℝ) : Y := B (w t)

/-- Function-level unfolding of `contLtiOutput`. -/
theorem contLtiOutput_def (B : W →L[ℝ] Y) (w : ℝ → W) : contLtiOutput B w = fun t ↦ B (w t) := rfl

@[simp, grind =]
theorem contLtiOutput_apply (B : W →L[ℝ] Y) (w : ℝ → W) (t : ℝ) : contLtiOutput B w t = B (w t) :=
  rfl

/-- Continuous-time LTI quantity of interest `q(t) = Bq (w t)` for QoI operator `Bq`. -/
def contLtiQoI (Bq : W →L[ℝ] Y) (w : ℝ → W) (t : ℝ) : Y := Bq (w t)

/-- Function-level unfolding of `contLtiQoI`. -/
theorem contLtiQoI_def (Bq : W →L[ℝ] Y) (w : ℝ → W) : contLtiQoI Bq w = fun t ↦ Bq (w t) := rfl

@[simp, grind =]
theorem contLtiQoI_apply (Bq : W →L[ℝ] Y) (w : ℝ → W) (t : ℝ) : contLtiQoI Bq w t = Bq (w t) :=
  rfl

end ContMaps

section ContDuhamel

variable {W M Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommMonoid M] [Module ℝ M] [TopologicalSpace M]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

private lemma clm_mild_eq_duhamel {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W}
    (L : W →L[ℝ] Y) {m : ℝ → M} {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) w₀ w) {t : ℝ} (ht : 0 ≤ t) :
    L (w t) = L (S.realOperator t w₀ + ∫ s in Ioc 0 t, S.realOperator (t - s) (C (m s))) := by
  have hc : CompleteSpace W := hw.completeSpace
  rw [hw.eq_duhamel ht, S.duhamel_apply]

/-- Mild-solution Duhamel representation for `contLtiOutput` at nonnegative time `0 ≤ t`. -/
theorem contLtiOutput_eq_duhamel {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W}
    {B : W →L[ℝ] Y} {m : ℝ → M} {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) w₀ w) {t : ℝ} (ht : 0 ≤ t) :
    contLtiOutput B w t =
      B (S.realOperator t w₀ + ∫ s in Ioc 0 t, S.realOperator (t - s) (C (m s))) :=
  clm_mild_eq_duhamel B hw ht

/-- Classical-solution Duhamel representation for `contLtiOutput` under continuous forcing `m` on
`[0, ∞)` when `W` is complete. -/
theorem contLtiOutput_eq_duhamel_of_classical [CompleteSpace W]
    {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W} {B : W →L[ℝ] Y} {m : ℝ → M}
    (hm : ContinuousOn m (Ici 0)) {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousClassicalSolution S.generator (fun s ↦ C (m s)) w₀ w) {t : ℝ}
    (ht : 0 ≤ t) :
    contLtiOutput B w t =
      B (S.realOperator t w₀ + ∫ s in Ioc 0 t, S.realOperator (t - s) (C (m s))) :=
  contLtiOutput_eq_duhamel
    (hw.isInhomogeneousMildSolution S.isClosed_generator (C.continuous.comp_continuousOn hm)) ht

/-- Zero-initial-state specialization of `contLtiOutput_eq_duhamel` (`w₀ = 0`). -/
theorem contLtiOutput_zeroInit_eq_duhamel {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W}
    {B : W →L[ℝ] Y} {m : ℝ → M} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) 0 w) {t : ℝ} (ht : 0 ≤ t) :
    contLtiOutput B w t = B (∫ s in Ioc 0 t, S.realOperator (t - s) (C (m s))) := by
  simpa only [map_zero, zero_add] using contLtiOutput_eq_duhamel hw ht

/-- Mild-solution Duhamel representation for `contLtiQoI` at nonnegative time `0 ≤ t`. -/
theorem contLtiQoI_eq_duhamel {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W}
    {Bq : W →L[ℝ] Y} {m : ℝ → M} {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) w₀ w) {t : ℝ} (ht : 0 ≤ t) :
    contLtiQoI Bq w t =
      Bq (S.realOperator t w₀ + ∫ s in Ioc 0 t, S.realOperator (t - s) (C (m s))) :=
  clm_mild_eq_duhamel Bq hw ht

/-- Classical-solution Duhamel representation for `contLtiQoI` under continuous forcing `m` on
`[0, ∞)` when `W` is complete. -/
theorem contLtiQoI_eq_duhamel_of_classical [CompleteSpace W]
    {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W} {Bq : W →L[ℝ] Y} {m : ℝ → M}
    (hm : ContinuousOn m (Ici 0)) {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousClassicalSolution S.generator (fun s ↦ C (m s)) w₀ w) {t : ℝ}
    (ht : 0 ≤ t) :
    contLtiQoI Bq w t =
      Bq (S.realOperator t w₀ + ∫ s in Ioc 0 t, S.realOperator (t - s) (C (m s))) :=
  contLtiQoI_eq_duhamel
    (hw.isInhomogeneousMildSolution S.isClosed_generator (C.continuous.comp_continuousOn hm)) ht

/-- Zero-initial-state specialization of `contLtiQoI_eq_duhamel` (`w₀ = 0`). -/
theorem contLtiQoI_zeroInit_eq_duhamel {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W}
    {Bq : W →L[ℝ] Y} {m : ℝ → M} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) 0 w) {t : ℝ} (ht : 0 ≤ t) :
    contLtiQoI Bq w t = Bq (∫ s in Ioc 0 t, S.realOperator (t - s) (C (m s))) := by
  simpa only [map_zero, zero_add] using contLtiQoI_eq_duhamel hw ht

/-- Subtracting the homogeneous orbit `t ↦ S.realOperator t w₀` from an inhomogeneous mild
solution with initial state `w₀` yields an inhomogeneous mild solution with initial state `0`. -/
theorem isInhomogeneousMildSolution_sub_realOperator {S : StronglyContinuousSemigroup W}
    {C : M →L[ℝ] W} {m : ℝ → M} {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) w₀ w) :
    IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) 0
      (fun t ↦ w t - S.realOperator t w₀) := by
  have hc : CompleteSpace W := hw.completeSpace
  have hsub := hw.sub (S.isMildSolution_realOperator w₀).isInhomogeneousMildSolution_zero
  rw [sub_zero, sub_self] at hsub; exact hsub

end ContDuhamel

section ContUnforcedSub

variable {W M Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommMonoid M] [Module ℝ M] [TopologicalSpace M]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Subtracting the unforced initial-state response `B (S.realOperator t w₀)` reduces
`contLtiOutput` with initial state `w₀` to the zero-initial-state Duhamel response on `[0, ∞)`. -/
theorem contLtiOutput_sub_unforced_eq_zeroInit
    {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W} {B : W →L[ℝ] Y}
    {m : ℝ → M} {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) w₀ w) {t : ℝ} (ht : 0 ≤ t) :
    contLtiOutput B w t - B (S.realOperator t w₀) =
      contLtiOutput B (S.duhamel (fun s ↦ C (m s)) 0) t := by
  have hc : CompleteSpace W := hw.completeSpace
  rw [contLtiOutput_apply, contLtiOutput_apply, hw.eq_duhamel ht,
    S.duhamel_eq_realOperator_add_duhamel_zero, map_add, add_sub_cancel_left]

/-- Subtracting the unforced initial-state QoI response `Bq (S.realOperator t w₀)` reduces
`contLtiQoI` with initial state `w₀` to the zero-initial-state Duhamel response on `[0, ∞)`. -/
theorem contLtiQoI_sub_unforced_eq_zeroInit
    {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W} {Bq : W →L[ℝ] Y}
    {m : ℝ → M} {w₀ : W} {w : ℝ → W}
    (hw : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m s)) w₀ w) {t : ℝ} (ht : 0 ≤ t) :
    contLtiQoI Bq w t - Bq (S.realOperator t w₀) =
      contLtiQoI Bq (S.duhamel (fun s ↦ C (m s)) 0) t := by
  have hc : CompleteSpace W := hw.completeSpace
  rw [contLtiQoI_apply, contLtiQoI_apply, hw.eq_duhamel ht,
    S.duhamel_eq_realOperator_add_duhamel_zero, map_add, add_sub_cancel_left]

end ContUnforcedSub

section ContShift

variable {W M Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [AddCommMonoid M] [Module ℝ M] [TopologicalSpace M]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

private lemma duhamel_zeroInit_shift (S : StronglyContinuousSemigroup W) (C : M →L[ℝ] W)
    {m₁ m₂ : ℝ → M} (hm₁ : ContinuousOn m₁ (Ici 0)) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hm₂_zero : ∀ s : ℝ, 0 ≤ s → s < τ → m₂ s = 0)
    (hm₂_shift : ∀ s : ℝ, 0 ≤ s → m₂ (τ + s) = m₁ s) :
    S.duhamel (fun s ↦ C (m₂ s)) 0 (τ + t) = S.duhamel (fun s ↦ C (m₁ s)) 0 t := by
  rw [S.duhamel_apply, S.duhamel_apply, map_zero, map_zero, zero_add, zero_add]
  let φ₁ : ℝ → W := fun u ↦ S.realOperator (t - u) (C (m₁ u))
  let φ₂ : ℝ → W := fun s ↦ S.realOperator (τ + t - s) (C (m₂ s))
  let ψ : ℝ → W := fun s ↦ φ₁ (s - τ)
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((C.continuous.comp_continuousOn hm₁).mono Icc_subset_Ici_self)
  have hψ_cont : ContinuousOn ψ (Icc τ (τ + t)) :=
    hφ₁_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add'.mpr hs.2⟩
  have hφ₂_zero : EqOn φ₂ 0 (Ioo 0 τ) := fun s hs ↦ by
    simp only [φ₂, Pi.zero_apply, hm₂_zero s hs.1.le hs.2, map_zero]
  have hφ₂_int_l : IntegrableOn φ₂ (Ioc 0 τ) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_zero (μ := volume) (s := Ioo 0 τ)).congr_fun hφ₂_zero.symm
      measurableSet_Ioo
  have hφ₂_eq_ψ : EqOn φ₂ ψ (Ioc τ (τ + t)) := fun s hs ↦ by
    have hsu : 0 ≤ s - τ := sub_nonneg.mpr hs.1.le
    have hts : τ + t - s = t - (s - τ) := by ring
    simp only [φ₂, ψ, φ₁, hts]
    rw [← add_sub_cancel τ s, hm₂_shift (s - τ) hsu, add_sub_cancel_left]
  have hφ₂_int_r : IntegrableOn φ₂ (Ioc τ (τ + t)) volume :=
    (hψ_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      |>.congr_fun hφ₂_eq_ψ.symm measurableSet_Ioc
  have hiiv_l := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr hφ₂_int_l
  have hiiv_r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right ht)).mpr hφ₂_int_r
  have hint_l : (∫ s in (0 : ℝ)..τ, φ₂ s) = 0 := by
    rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hφ₂_zero hs
  have hint_r : (∫ s in τ..(τ + t), φ₂ s) = ∫ u in Ioc 0 t, φ₁ u := by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right ht),
      setIntegral_congr_fun measurableSet_Ioc hφ₂_eq_ψ,
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right ht),
      intervalIntegral.integral_comp_sub_right φ₁ τ, sub_self, add_sub_cancel_left,
      intervalIntegral.integral_of_le ht]
  rw [← intervalIntegral.integral_of_le (add_nonneg hτ ht),
    ← intervalIntegral.integral_add_adjacent_intervals hiiv_l hiiv_r, hint_l, zero_add, hint_r]

/-- Time-shift invariance of `contLtiOutput` from zero initial state on `[0, ∞)`: if `m₂ = 0` on
`[0, τ)` and `m₂ (τ + s) = m₁ s` for `s ≥ 0`, then the output for `m₂` at `τ + t` equals that for
`m₁` at `t`. -/
theorem contLtiOutput_zeroInit_shift
    {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W} {B : W →L[ℝ] Y}
    {m₁ m₂ : ℝ → M} (hm₁ : ContinuousOn m₁ (Ici 0)) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hm₂_zero : ∀ s : ℝ, 0 ≤ s → s < τ → m₂ s = 0)
    (hm₂_shift : ∀ s : ℝ, 0 ≤ s → m₂ (τ + s) = m₁ s) :
    contLtiOutput B (S.duhamel (fun s ↦ C (m₂ s)) 0) (τ + t) =
      contLtiOutput B (S.duhamel (fun s ↦ C (m₁ s)) 0) t := by
  simp only [contLtiOutput_apply]
  exact congrArg B (duhamel_zeroInit_shift S C hm₁ hτ ht hm₂_zero hm₂_shift)

/-- Time-shift invariance of `contLtiQoI` from zero initial state on `[0, ∞)`. -/
theorem contLtiQoI_zeroInit_shift
    {S : StronglyContinuousSemigroup W} {C : M →L[ℝ] W} {Bq : W →L[ℝ] Y}
    {m₁ m₂ : ℝ → M} (hm₁ : ContinuousOn m₁ (Ici 0)) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hm₂_zero : ∀ s : ℝ, 0 ≤ s → s < τ → m₂ s = 0)
    (hm₂_shift : ∀ s : ℝ, 0 ≤ s → m₂ (τ + s) = m₁ s) :
    contLtiQoI Bq (S.duhamel (fun s ↦ C (m₂ s)) 0) (τ + t) =
      contLtiQoI Bq (S.duhamel (fun s ↦ C (m₁ s)) 0) t := by
  simp only [contLtiQoI_apply]
  exact congrArg Bq (duhamel_zeroInit_shift S C hm₁ hτ ht hm₂_zero hm₂_shift)

end ContShift

end ContinuousLTI

/-! ### 2. Discrete LTI system and p2o / p2q block lower-triangular Toeplitz maps -/

section DiscreteLTI

private lemma fin_val_sub_of_le {n : ℕ} {i j : Fin n} (h : (j : ℕ) ≤ i) :
    ((i - j : Fin n) : ℕ) = (i : ℕ) - j := by
  have hi := i.isLt
  rw [Fin.val_sub, show n - j.val + i.val = (i.val - j.val) + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

section DiscreteStateAndObs

variable {R iw im io : Type*} [CommRing R] [Fintype iw]

/-- Discrete-time LTI state trajectory `w_0 = w₀`, `w_{k+1} = A *ᵥ w_k + C *ᵥ m_k`. -/
def discreteLtiState [Fintype im] (A : Matrix iw iw R) (C : Matrix iw im R)
    (w₀ : iw → R) (m : ℕ → im → R) : ℕ → iw → R := Matrix.controlTrajectory A C w₀ m

/-- Function-level unfolding of `discreteLtiState`. -/
theorem discreteLtiState_def [Fintype im] (A : Matrix iw iw R) (C : Matrix iw im R)
    (w₀ : iw → R) (m : ℕ → im → R) :
    discreteLtiState A C w₀ m = Matrix.controlTrajectory A C w₀ m := rfl

@[simp, grind =]
theorem discreteLtiState_apply [Fintype im] (A : Matrix iw iw R) (C : Matrix iw im R)
    (w₀ : iw → R) (m : ℕ → im → R) (k : ℕ) :
    discreteLtiState A C w₀ m k = Matrix.controlTrajectory A C w₀ m k := rfl

/-- Initial state equation `w_0 = w₀` for `discreteLtiState`. -/
theorem discreteLtiState_zero [Fintype im] (A : Matrix iw iw R) (C : Matrix iw im R)
    (w₀ : iw → R) (m : ℕ → im → R) : discreteLtiState A C w₀ m 0 = w₀ := rfl

/-- One-step transition `w_{k+1} = A *ᵥ w_k + C *ᵥ m_k` for `discreteLtiState`. -/
theorem discreteLtiState_succ [Fintype im] (A : Matrix iw iw R) (C : Matrix iw im R)
    (w₀ : iw → R) (m : ℕ → im → R) (k : ℕ) :
    discreteLtiState A C w₀ m (k + 1) = A *ᵥ discreteLtiState A C w₀ m k + C *ᵥ m k := rfl

/-- Discrete-time LTI observable vector `d_k = B *ᵥ w_k` at step `k`. -/
def discreteLtiObs (B : Matrix io iw R) (w : ℕ → iw → R) (k : ℕ) : io → R := B *ᵥ w k

/-- Function-level unfolding of `discreteLtiObs`. -/
theorem discreteLtiObs_def (B : Matrix io iw R) (w : ℕ → iw → R) :
    discreteLtiObs B w = fun k ↦ B *ᵥ w k := rfl

@[simp, grind =]
theorem discreteLtiObs_apply (B : Matrix io iw R) (w : ℕ → iw → R) (k : ℕ) :
    discreteLtiObs B w k = B *ᵥ w k := rfl

/-- Discrete-time LTI QoI vector `q_k = Bq *ᵥ w_k` at step `k`. -/
def discreteLtiQoI (Bq : Matrix io iw R) (w : ℕ → iw → R) (k : ℕ) : io → R := Bq *ᵥ w k

/-- Function-level unfolding of `discreteLtiQoI`. -/
theorem discreteLtiQoI_def (Bq : Matrix io iw R) (w : ℕ → iw → R) :
    discreteLtiQoI Bq w = fun k ↦ Bq *ᵥ w k := rfl

@[simp, grind =]
theorem discreteLtiQoI_apply (Bq : Matrix io iw R) (w : ℕ → iw → R) (k : ℕ) :
    discreteLtiQoI Bq w k = Bq *ᵥ w k := rfl

/-- Superposition decomposing `discreteLtiState` into unforced plus zero-init response. -/
theorem discreteLtiState_eq_unforced_add_zeroInit [Fintype im] (A : Matrix iw iw R)
    (C : Matrix iw im R) (w₀ : iw → R) (m : ℕ → im → R) (k : ℕ) :
    discreteLtiState A C w₀ m k = discreteLtiState A C w₀ 0 k + discreteLtiState A C 0 m k :=
  Matrix.controlTrajectory_eq_zero_control_add_zero_init A C w₀ m k

end DiscreteStateAndObs

section DiscreteP2OAndP2Q

variable {R iw im id iq : Type*} [CommRing R] [Fintype iw] [DecidableEq iw]

private lemma mulVec_controlTrajectory_zeroInit_sum [Fintype im]
    (A : Matrix iw iw R) (L : Matrix id iw R) (C : Matrix iw im R) (m : ℕ → im → R) (k : ℕ) :
    L *ᵥ Matrix.controlTrajectory A C 0 m (k + 1) =
      ∑ j ∈ Finset.range (k + 1), (L * A ^ (k - j) * C) *ᵥ m j := by
  rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
    ← Matrix.mulVecLin_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    show k + 1 - 1 - j = k - j by omega]

/-- Convolution sum formula for the zero-initial-state discrete LTI observable at step `k + 1`. -/
theorem discreteLtiObs_zeroInit_eq_sum [Fintype im] (A : Matrix iw iw R) (B : Matrix id iw R)
    (C : Matrix iw im R) (m : ℕ → im → R) (k : ℕ) :
    discreteLtiObs B (discreteLtiState A C 0 m) (k + 1) =
      ∑ j ∈ Finset.range (k + 1), (B * A ^ (k - j) * C) *ᵥ m j :=
  mulVec_controlTrajectory_zeroInit_sum A B C m k

/-- Reversed-index convolution sum `∑ i ∈ range (k + 1), (B * A ^ i * C) *ᵥ m (k - i)`. -/
theorem discreteLtiObs_zeroInit_eq_sum_reflect [Fintype im] (A : Matrix iw iw R)
    (B : Matrix id iw R) (C : Matrix iw im R) (m : ℕ → im → R) (k : ℕ) :
    discreteLtiObs B (discreteLtiState A C 0 m) (k + 1) =
      ∑ i ∈ Finset.range (k + 1), (B * A ^ i * C) *ᵥ m (k - i) := by
  rw [discreteLtiObs_zeroInit_eq_sum, ← Finset.sum_range_reflect
    (fun i ↦ (B * A ^ i * C) *ᵥ m (k - i)) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hj_le]

/-- Convolution sum formula for the zero-initial-state discrete LTI QoI at step `k + 1`. -/
theorem discreteLtiQoI_zeroInit_eq_sum [Fintype im] (A : Matrix iw iw R) (Bq : Matrix iq iw R)
    (C : Matrix iw im R) (m : ℕ → im → R) (k : ℕ) :
    discreteLtiQoI Bq (discreteLtiState A C 0 m) (k + 1) =
      ∑ j ∈ Finset.range (k + 1), (Bq * A ^ (k - j) * C) *ᵥ m j :=
  mulVec_controlTrajectory_zeroInit_sum A Bq C m k

/-- Discrete parameter-to-observable (p2o) matrix over `Nt` steps: block lower-triangular Toeplitz
matrix with `(i, j)`-th block `B * A ^ (i - j) * C` for `j ≤ i`. -/
def p2oMatrix {Nt : ℕ} (A : Matrix iw iw R) (B : Matrix id iw R) (C : Matrix iw im R) :
    Matrix (Fin Nt × id) (Fin Nt × im) R :=
  Matrix.blockLowerToeplitz (fun d : Fin Nt ↦ B * A ^ (d : ℕ) * C)

/-- Unfolding of `p2oMatrix` into `Matrix.blockLowerToeplitz`. -/
theorem p2oMatrix_def {Nt : ℕ} (A : Matrix iw iw R) (B : Matrix id iw R) (C : Matrix iw im R) :
    p2oMatrix (Nt := Nt) A B C =
      Matrix.blockLowerToeplitz (fun d : Fin Nt ↦ B * A ^ (d : ℕ) * C) := rfl

@[simp, grind =]
theorem p2oMatrix_apply {Nt : ℕ} (A : Matrix iw iw R) (B : Matrix id iw R) (C : Matrix iw im R)
    (i j : Fin Nt) (a : id) (b : im) :
    p2oMatrix (Nt := Nt) A B C (i, a) (j, b) =
      if (j : ℕ) ≤ i then (B * A ^ ((i : ℕ) - j) * C) a b else 0 := by
  rw [p2oMatrix_def, Matrix.blockLowerToeplitz_apply]
  split_ifs with h <;> [rw [fin_val_sub_of_le h]; rfl]

/-- Discrete parameter-to-QoI (p2q) matrix over `Nt` steps: block lower-triangular Toeplitz matrix
with `(i, j)`-th block `Bq * A ^ (i - j) * C` for `j ≤ i`. -/
def p2qMatrix {Nt : ℕ} (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R) :
    Matrix (Fin Nt × iq) (Fin Nt × im) R :=
  Matrix.blockLowerToeplitz (fun d : Fin Nt ↦ Bq * A ^ (d : ℕ) * C)

/-- Unfolding of `p2qMatrix` into `Matrix.blockLowerToeplitz`. -/
theorem p2qMatrix_def {Nt : ℕ} (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R) :
    p2qMatrix (Nt := Nt) A Bq C =
      Matrix.blockLowerToeplitz (fun d : Fin Nt ↦ Bq * A ^ (d : ℕ) * C) := rfl

@[simp, grind =]
theorem p2qMatrix_apply {Nt : ℕ} (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R)
    (i j : Fin Nt) (a : iq) (b : im) :
    p2qMatrix (Nt := Nt) A Bq C (i, a) (j, b) =
      if (j : ℕ) ≤ i then (Bq * A ^ ((i : ℕ) - j) * C) a b else 0 := by
  rw [p2qMatrix_def, Matrix.blockLowerToeplitz_apply]
  split_ifs with h <;> [rw [fin_val_sub_of_le h]; rfl]

private lemma blockLowerToeplitz_pow_mulVec_eq [Fintype im]
    {Nt : ℕ} (A : Matrix iw iw R) (L : Matrix id iw R) (C : Matrix iw im R)
    (mVec : Fin Nt × im → R) (i : Fin Nt) (a : id) :
    (Matrix.blockLowerToeplitz (fun d : Fin Nt ↦ L * A ^ (d : ℕ) * C) *ᵥ mVec) (i, a) =
      (L *ᵥ Matrix.controlTrajectory A C 0
        (fun j ↦ if h : j < Nt then fun b ↦ mVec (⟨j, h⟩, b) else 0) ((i : ℕ) + 1)) a := by
  rw [Matrix.blockLowerToeplitz_mulVec, mulVec_controlTrajectory_zeroInit_sum, Finset.sum_apply]
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ fun j hj ↦ ?_
  · intro j hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro j₁ _ j₂ _ h; exact Fin.ext h
  · intro j hj
    have hj_le : j ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨⟨j, lt_of_le_of_lt hj_le i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le⟩, rfl⟩
  · have hj_le : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hj).2
    rw [fin_val_sub_of_le hj_le]; simp [j.isLt]

/-- The matrix-vector product `p2oMatrix A B C *ᵥ mVec` at block `i` agrees with
`discreteLtiObs B` along the zero-initial-state rollout at step `i + 1`. -/
theorem p2oMatrix_mulVec_eq_discreteLtiObs [Fintype im] {Nt : ℕ} (A : Matrix iw iw R)
    (B : Matrix id iw R) (C : Matrix iw im R) (mVec : Fin Nt × im → R) (i : Fin Nt) (a : id) :
    (p2oMatrix A B C *ᵥ mVec) (i, a) =
      discreteLtiObs B (discreteLtiState A C 0
        (fun j ↦ if h : j < Nt then fun b ↦ mVec (⟨j, h⟩, b) else 0)) ((i : ℕ) + 1) a :=
  blockLowerToeplitz_pow_mulVec_eq A B C mVec i a

/-- The matrix-vector product `p2qMatrix A Bq C *ᵥ mVec` at block `i` agrees with
`discreteLtiQoI Bq` along the zero-initial-state rollout at step `i + 1`. -/
theorem p2qMatrix_mulVec_eq_discreteLtiQoI [Fintype im] {Nt : ℕ} (A : Matrix iw iw R)
    (Bq : Matrix iq iw R) (C : Matrix iw im R) (mVec : Fin Nt × im → R) (i : Fin Nt) (a : iq) :
    (p2qMatrix A Bq C *ᵥ mVec) (i, a) =
      discreteLtiQoI Bq (discreteLtiState A C 0
        (fun j ↦ if h : j < Nt then fun b ↦ mVec (⟨j, h⟩, b) else 0)) ((i : ℕ) + 1) a :=
  blockLowerToeplitz_pow_mulVec_eq A Bq C mVec i a

/-- The p2o matrix `p2oMatrix A B C` is block Toeplitz (time-shift invariant). -/
theorem isBlockToeplitz_p2oMatrix {Nt : ℕ} (A : Matrix iw iw R) (B : Matrix id iw R)
    (C : Matrix iw im R) : Matrix.IsBlockToeplitz (p2oMatrix (Nt := Nt) A B C) :=
  Matrix.isBlockToeplitz_blockLowerToeplitz _

/-- The p2o matrix `p2oMatrix A B C` is block lower-triangular (causal). -/
theorem isBlockLowerTriangular_p2oMatrix {Nt : ℕ} (A : Matrix iw iw R) (B : Matrix id iw R)
    (C : Matrix iw im R) : Matrix.IsBlockLowerTriangular (p2oMatrix (Nt := Nt) A B C) :=
  Matrix.isBlockLowerTriangular_blockLowerToeplitz _

/-- The p2q matrix `p2qMatrix A Bq C` is block Toeplitz (time-shift invariant). -/
theorem isBlockToeplitz_p2qMatrix {Nt : ℕ} (A : Matrix iw iw R) (Bq : Matrix iq iw R)
    (C : Matrix iw im R) : Matrix.IsBlockToeplitz (p2qMatrix (Nt := Nt) A Bq C) :=
  Matrix.isBlockToeplitz_blockLowerToeplitz _

/-- The p2q matrix `p2qMatrix A Bq C` is block lower-triangular (causal). -/
theorem isBlockLowerTriangular_p2qMatrix {Nt : ℕ} (A : Matrix iw iw R) (Bq : Matrix iq iw R)
    (C : Matrix iw im R) : Matrix.IsBlockLowerTriangular (p2qMatrix (Nt := Nt) A Bq C) :=
  Matrix.isBlockLowerTriangular_blockLowerToeplitz _

end DiscreteP2OAndP2Q

end DiscreteLTI

/-! ### 3. Time-stepping discretizations (Forward Euler and RK4) and multi-rate p2q map -/

section TimeStepping

variable {iw im : Type*}

/-- Forward Euler state transition matrix `1 + dt • Ah`. -/
noncomputable def eulerLtiTransition [DecidableEq iw]
    (dt : ℝ) (Ah : Matrix iw iw ℝ) : Matrix iw iw ℝ := 1 + dt • Ah

/-- Unfolding of `eulerLtiTransition`. -/
theorem eulerLtiTransition_def [DecidableEq iw] (dt : ℝ) (Ah : Matrix iw iw ℝ) :
    eulerLtiTransition dt Ah = 1 + dt • Ah := rfl

@[simp, grind =]
theorem eulerLtiTransition_apply [DecidableEq iw] (dt : ℝ) (Ah : Matrix iw iw ℝ) (i j : iw) :
    eulerLtiTransition dt Ah i j = (if i = j then 1 else 0) + dt * Ah i j := by
  simp [eulerLtiTransition_def, Matrix.one_apply]

/-- Forward Euler input matrix `dt • Ch`. -/
noncomputable def eulerLtiInput (dt : ℝ) (Ch : Matrix iw im ℝ) : Matrix iw im ℝ := dt • Ch

/-- Unfolding of `eulerLtiInput`. -/
theorem eulerLtiInput_def (dt : ℝ) (Ch : Matrix iw im ℝ) : eulerLtiInput dt Ch = dt • Ch := rfl

@[simp, grind =]
theorem eulerLtiInput_apply (dt : ℝ) (Ch : Matrix iw im ℝ) (i : iw) (j : im) :
    eulerLtiInput dt Ch i j = dt * Ch i j := rfl

/-- Single-step algebraic identity for the Forward Euler LTI matrices. -/
theorem eulerLti_step_eq [Fintype iw] [DecidableEq iw] [Fintype im]
    (Ah : Matrix iw iw ℝ) (Ch : Matrix iw im ℝ) (dt : ℝ) (w_k : iw → ℝ) (m_k : im → ℝ) :
    eulerLtiTransition dt Ah *ᵥ w_k + eulerLtiInput dt Ch *ᵥ m_k =
      w_k + dt • (Ah *ᵥ w_k + Ch *ᵥ m_k) := by
  rw [eulerLtiTransition_def, eulerLtiInput_def, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, add_assoc, smul_add]

/-- Forward Euler LTI trajectory step `w_{k+1} = w_k + dt • (Ah *ᵥ w_k + Ch *ᵥ m_k)`. -/
theorem discreteLtiState_eulerLti_succ [Fintype iw] [DecidableEq iw] [Fintype im]
    (Ah : Matrix iw iw ℝ) (Ch : Matrix iw im ℝ) (dt : ℝ) (w₀ : iw → ℝ) (m : ℕ → im → ℝ)
    (k : ℕ) : discreteLtiState (eulerLtiTransition dt Ah) (eulerLtiInput dt Ch) w₀ m (k + 1) =
      discreteLtiState (eulerLtiTransition dt Ah) (eulerLtiInput dt Ch) w₀ m k +
        dt • (Ah *ᵥ discreteLtiState (eulerLtiTransition dt Ah) (eulerLtiInput dt Ch) w₀ m k +
          Ch *ᵥ m k) := by rw [discreteLtiState_succ]; exact eulerLti_step_eq Ah Ch dt _ _

section RK4

variable [Fintype iw] [DecidableEq iw]

/-- Classical RK4 state transition matrix `1 + dt • Ah + ... + (dt^4 / 24) • Ah^4`. -/
noncomputable def rk4LtiTransition (dt : ℝ) (Ah : Matrix iw iw ℝ) : Matrix iw iw ℝ :=
  1 + dt • Ah + (dt ^ 2 / 2) • Ah ^ 2 + (dt ^ 3 / 6) • Ah ^ 3 + (dt ^ 4 / 24) • Ah ^ 4

/-- Unfolding of `rk4LtiTransition`. -/
theorem rk4LtiTransition_def (dt : ℝ) (Ah : Matrix iw iw ℝ) : rk4LtiTransition dt Ah =
    1 + dt • Ah + (dt ^ 2 / 2) • Ah ^ 2 + (dt ^ 3 / 6) • Ah ^ 3 + (dt ^ 4 / 24) • Ah ^ 4 := rfl

@[simp, grind =]
theorem rk4LtiTransition_apply (dt : ℝ) (Ah : Matrix iw iw ℝ) (i j : iw) :
    rk4LtiTransition dt Ah i j =
      (if i = j then 1 else 0) + dt * Ah i j + dt ^ 2 / 2 * (Ah ^ 2) i j +
        dt ^ 3 / 6 * (Ah ^ 3) i j + dt ^ 4 / 24 * (Ah ^ 4) i j := by
  simp [rk4LtiTransition_def, Matrix.one_apply]

/-- Classical RK4 input matrix `dt • Ch + (dt^2/2) • (Ah*Ch) + ... + (dt^4/24) • (Ah^3*Ch)`. -/
noncomputable def rk4LtiInput (dt : ℝ) (Ah : Matrix iw iw ℝ) (Ch : Matrix iw im ℝ) :
    Matrix iw im ℝ :=
  dt • Ch + (dt ^ 2 / 2) • (Ah * Ch) + (dt ^ 3 / 6) • (Ah ^ 2 * Ch) +
    (dt ^ 4 / 24) • (Ah ^ 3 * Ch)

/-- Unfolding of `rk4LtiInput`. -/
theorem rk4LtiInput_def (dt : ℝ) (Ah : Matrix iw iw ℝ) (Ch : Matrix iw im ℝ) :
    rk4LtiInput dt Ah Ch = dt • Ch + (dt ^ 2 / 2) • (Ah * Ch) +
      (dt ^ 3 / 6) • (Ah ^ 2 * Ch) + (dt ^ 4 / 24) • (Ah ^ 3 * Ch) := rfl

@[simp, grind =]
theorem rk4LtiInput_apply (dt : ℝ) (Ah : Matrix iw iw ℝ) (Ch : Matrix iw im ℝ) (i : iw) (j : im) :
    rk4LtiInput dt Ah Ch i j =
      dt * Ch i j + dt ^ 2 / 2 * (Ah * Ch) i j +
        dt ^ 3 / 6 * (Ah ^ 2 * Ch : Matrix _ _ _) i j +
        dt ^ 4 / 24 * (Ah ^ 3 * Ch : Matrix _ _ _) i j := rfl

private lemma mulVecLin_pow_apply (Ah : Matrix iw iw ℝ) (n : ℕ) (z : iw → ℝ) :
    (Ah.mulVecLin ^ n) z = (Ah ^ n) *ᵥ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ']

/-- Exact equivalence between one classical RK4 step on `f _ z := Ah.mulVecLin z + Ch *ᵥ m_k` and
`rk4LtiTransition dt Ah *ᵥ w_k + rk4LtiInput dt Ah Ch *ᵥ m_k`. -/
theorem rk4Step_linearLti_eq [Fintype im]
    (Ah : Matrix iw iw ℝ) (Ch : Matrix iw im ℝ) (dt t : ℝ) (w_k : iw → ℝ) (m_k : im → ℝ) :
    rk4Step (fun _ z ↦ Ah.mulVecLin z + Ch *ᵥ m_k) dt t w_k =
      rk4LtiTransition dt Ah *ᵥ w_k + rk4LtiInput dt Ah Ch *ᵥ m_k := by
  rw [rk4Step_of_affine Ah.mulVecLin (Ch *ᵥ m_k) dt t w_k (fun _ _ ↦ rfl),
    rk4LtiTransition_def, rk4LtiInput_def, Matrix.mulVecLin_apply, map_add,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, mulVecLin_pow_apply, mulVecLin_pow_apply]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, ← pow_two, ← pow_succ]
  module

/-- Discrete LTI rollout with RK4 matrices matches step-by-step `rk4Step` integration with
piecewise-constant parameter `m k`. -/
theorem discreteLtiState_rk4Lti_succ [Fintype im] (Ah : Matrix iw iw ℝ) (Ch : Matrix iw im ℝ)
    (dt t : ℝ) (w₀ : iw → ℝ) (m : ℕ → im → ℝ) (k : ℕ) :
    discreteLtiState (rk4LtiTransition dt Ah) (rk4LtiInput dt Ah Ch) w₀ m (k + 1) =
      rk4Step (fun _ z ↦ Ah.mulVecLin z + Ch *ᵥ m k) dt t
        (discreteLtiState (rk4LtiTransition dt Ah) (rk4LtiInput dt Ah Ch) w₀ m k) := by
  rw [discreteLtiState_succ, rk4Step_linearLti_eq]

end RK4

end TimeStepping

section MultiRate

variable {R iw im iq : Type*} [CommRing R] [Fintype iw] [DecidableEq iw]

/-- Multi-rate strided parameter-to-QoI matrix mapping `Ntm` parameter steps to `Ntq` QoI steps
at stride `stride`, with entry `(i, a), (j, b)` equal to `(Bq * A ^ (stride * (i + 1) - 1 - j) * C)
a b` if `j < stride * (i + 1)` and `0` otherwise. -/
def stridedP2QMatrix {Ntm Ntq : ℕ} (stride : ℕ)
    (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R) :
    Matrix (Fin Ntq × iq) (Fin Ntm × im) R :=
  Matrix.of fun p q ↦ if (q.1 : ℕ) < stride * ((p.1 : ℕ) + 1) then
    (Bq * A ^ (stride * ((p.1 : ℕ) + 1) - 1 - (q.1 : ℕ)) * C) p.2 q.2 else 0

/-- Unfolding of `stridedP2QMatrix`. -/
theorem stridedP2QMatrix_def {Ntm Ntq : ℕ} (stride : ℕ)
    (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R) :
    stridedP2QMatrix (Ntm := Ntm) (Ntq := Ntq) stride A Bq C = Matrix.of fun p q ↦
      if (q.1 : ℕ) < stride * ((p.1 : ℕ) + 1) then
        (Bq * A ^ (stride * ((p.1 : ℕ) + 1) - 1 - (q.1 : ℕ)) * C) p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem stridedP2QMatrix_apply {Ntm Ntq : ℕ} (stride : ℕ)
    (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R)
    (i : Fin Ntq) (j : Fin Ntm) (a : iq) (b : im) :
    stridedP2QMatrix (Ntm := Ntm) (Ntq := Ntq) stride A Bq C (i, a) (j, b) =
      if (j : ℕ) < stride * ((i : ℕ) + 1) then
        (Bq * A ^ (stride * ((i : ℕ) + 1) - 1 - (j : ℕ)) * C) a b else 0 := rfl

/-- When `stride = 1` and `Ntq = Ntm`, `stridedP2QMatrix` reduces to `p2qMatrix`. -/
theorem stridedP2QMatrix_one_eq_p2qMatrix {Nt : ℕ}
    (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R) :
    (stridedP2QMatrix 1 A Bq C : Matrix (Fin Nt × iq) (Fin Nt × im) R) = p2qMatrix A Bq C := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [stridedP2QMatrix_apply, p2qMatrix_apply, one_mul, Nat.lt_succ_iff, Nat.add_sub_cancel]

/-- The matrix-vector product `stridedP2QMatrix stride A Bq C *ᵥ mVec` at QoI step `i` equals
evaluating `discreteLtiQoI Bq` along the zero-initial-state trajectory at step `stride * (i + 1)`
with the zero-extended parameter sequence. -/
theorem stridedP2QMatrix_mulVec_eq_subsampled [Fintype im] {Ntm Ntq : ℕ} (stride : ℕ)
    (A : Matrix iw iw R) (Bq : Matrix iq iw R) (C : Matrix iw im R)
    (mVec : Fin Ntm × im → R) (i : Fin Ntq) (a : iq) :
    (stridedP2QMatrix stride A Bq C *ᵥ mVec) (i, a) =
      discreteLtiQoI Bq (discreteLtiState A C 0
        (fun j ↦ if h : j < Ntm then fun b ↦ mVec (⟨j, h⟩, b) else 0))
        (stride * ((i : ℕ) + 1)) a := by
  let mExt : ℕ → im → R := fun j ↦ if h : j < Ntm then fun b ↦ mVec (⟨j, h⟩, b) else 0
  rcases Nat.eq_zero_or_pos stride with rfl | hstride
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stridedP2QMatrix_apply]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, stride * ((i : ℕ) + 1) = k + 1 :=
      ⟨stride * ((i : ℕ) + 1) - 1, (Nat.sub_add_cancel (Nat.mul_pos hstride (Nat.succ_pos _))).symm⟩
    rw [hk, discreteLtiQoI_zeroInit_eq_sum]
    have hsplit_lhs : (stridedP2QMatrix stride A Bq C *ᵥ mVec) (i, a) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin Ntm ↦ (j : ℕ) < k + 1),
          ((Bq * A ^ (k - (j : ℕ)) * C) *ᵥ fun b ↦ mVec (j, b)) a := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [stridedP2QMatrix_apply, hk]
      split_ifs with hjk <;> [simp [Matrix.mulVec, dotProduct]; simp]
    have hsplit_rhs :
        (∑ j ∈ Finset.range (k + 1), (Bq * A ^ (k - j) * C) *ᵥ mExt j) a =
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ j < Ntm),
          ((Bq * A ^ (k - j) * C) *ᵥ mExt j) a := by
      rw [Finset.sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjn <;> [rfl; simp [mExt, hjn]]
    rw [hsplit_lhs, hsplit_rhs]
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ fun j _ ↦ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, j.isLt⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro j hj
      obtain ⟨hjk, hjn⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hjk⟩, rfl⟩
    · simp [mExt, j.isLt]

end MultiRate

/-! ### 4. Non-vacuity witnesses -/

section Witnesses

open MeasureTheory Set TauCeti.Semigroups

/-- Concrete non-vacuous witness for the continuous LTI system on `ℝ`. -/
theorem contLti_real_nonvacuity_witness :
    let S := StronglyContinuousSemigroup.id ℝ
    let C := ContinuousLinearMap.id ℝ ℝ
    let B := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let Bq := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let m₁ : ℝ → ℝ := fun _ ↦ 1
    let m₂ : ℝ → ℝ := fun s ↦ if s < 1 then 0 else 1
    let w : ℝ → ℝ := fun t ↦ 3 + t
    IsInhomogeneousClassicalSolution S.generator (fun s ↦ C (m₁ s)) 3 w ∧
      IsInhomogeneousMildSolution S.generator (fun s ↦ C (m₁ s)) 3 w ∧
      (∀ t : ℝ, 0 ≤ t → contLtiOutput B w t = 3 * (3 + t)) ∧
      (∀ t : ℝ, 0 ≤ t → contLtiQoI Bq w t = 2 * (3 + t)) ∧
      (∀ t : ℝ, 0 ≤ t → contLtiOutput B w t - B (S.realOperator t 3) =
        contLtiOutput B (S.duhamel (fun s ↦ C (m₁ s)) 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → contLtiOutput B (S.duhamel (fun s ↦ C (m₂ s)) 0) (1 + t) =
        contLtiOutput B (S.duhamel (fun s ↦ C (m₁ s)) 0) t) := by
  extract_lets S C B Bq m₁ m₂ w
  have hgen0 : ∀ y : S.generator.domain, S.generator y = 0 := fun y ↦
    LinearPMap.congr_fun StronglyContinuousSemigroup.id_generator_eq_zero y.property trivial
  have hdu_const : ∀ x t : ℝ, 0 ≤ t → S.duhamel (fun s ↦ C (m₁ s)) x t = x + t := by
    intro x t ht
    have hid : ∀ r : ℝ, S.realOperator r = ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
      rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
    simp only [StronglyContinuousSemigroup.duhamel_apply, hid, ContinuousLinearMap.id_apply,
      C, m₁, setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, mul_one]
  have hcl : IsInhomogeneousClassicalSolution S.generator (fun s ↦ C (m₁ s)) 3 w :=
    (S.isInhomogeneousClassicalSolution_duhamel (StronglyContinuousSemigroup.mem_id_domain 3)
      continuousOn_const ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦
        ⟨StronglyContinuousSemigroup.mem_id_domain 1, hgen0 _⟩⟩).congr
      (Set.eqOn_refl _ _) fun _ ht ↦ hdu_const 3 _ ht
  have hmild : IsInhomogeneousMildSolution S.generator (fun s ↦ C (m₁ s)) 3 w :=
    hcl.isInhomogeneousMildSolution S.isClosed_generator continuousOn_const
  refine ⟨hcl, hmild, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [B, w]
  · simp [Bq, w]
  · exact contLtiOutput_sub_unforced_eq_zeroInit hmild ht
  · exact contLtiOutput_zeroInit_shift (S := S) (C := C) (B := B) continuousOn_const zero_le_one ht
      (fun s _ hs ↦ by simp [m₂, hs])
      (fun s hs ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)).trans rfl)

private lemma matrix_ne_zero_of_entry {α β R : Type*} [Zero R] {M : Matrix α β R}
    (i : α) (j : β) (h : M i j ≠ 0) : M ≠ 0 :=
  fun hM ↦ h (by rw [hM]; rfl)

/-- Concrete non-vacuous `Fin 2` state LTI system witness over `ℝ` constructed from a harmonic
oscillator `Ah` discretized by RK4 at `dt = 1`, proving `p2oMatrix`, `p2qMatrix`, and
`stridedP2QMatrix` are nonzero, block Toeplitz, block lower-triangular, and match
`Matrix.controlTrajectory` rollout and `rk4Step`. -/
theorem discreteLti_fin2_nonvacuity_witness :
    let Ah : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
    let Ch : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun | 0, 0 => 0 | 1, 0 => 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := rk4LtiTransition 1 Ah
    let C : Matrix (Fin 2) (Fin 1) ℝ := rk4LtiInput 1 Ah Ch
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 0
    let Bq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 2
    let F : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := p2oMatrix A B C
    let Fq : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := p2qMatrix A Bq C
    let FqSub : Matrix (Fin 1 × Fin 1) (Fin 2 × Fin 1) ℝ := stridedP2QMatrix 2 A Bq C
    let mVec : Fin 2 × Fin 1 → ℝ := fun | (0, 0) => 1 | (1, 0) => 2
    let m : ℕ → Fin 1 → ℝ := fun | 0 => (fun _ ↦ 1) | 1 => (fun _ ↦ 2) | _ => 0
    F ≠ 0 ∧ Fq ≠ 0 ∧ FqSub ≠ 0 ∧
      Matrix.IsBlockToeplitz F ∧ Matrix.IsBlockLowerTriangular F ∧
      Matrix.IsBlockToeplitz Fq ∧ Matrix.IsBlockLowerTriangular Fq ∧
      (∀ (i : Fin 2), (F *ᵥ mVec) (i, 0) =
        discreteLtiObs B (discreteLtiState A C 0 m) ((i : ℕ) + 1) 0) ∧
      (∀ (i : Fin 2), (Fq *ᵥ mVec) (i, 0) =
        discreteLtiQoI Bq (discreteLtiState A C 0 m) ((i : ℕ) + 1) 0) ∧
      (FqSub *ᵥ mVec) (0, 0) = discreteLtiQoI Bq (discreteLtiState A C 0 m) 2 0 ∧
      rk4Step (fun _ z ↦ Ah.mulVecLin z + Ch *ᵥ m 0) 1 0 0 =
        Matrix.controlTrajectory A C 0 m 1 ∧
      (F *ᵥ mVec) (0, 0) = (11 : ℝ) / 24 ∧ (F *ᵥ mVec) (1, 0) = (119 : ℝ) / 64 := by
  extract_lets Ah Ch A C B Bq F Fq FqSub mVec m
  have hAh2 : Ah ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Ah, Matrix.mul_apply, Fin.sum_univ_two]
  have hAh3 : Ah ^ 3 = -Ah := by rw [pow_succ, hAh2, neg_one_mul]
  have hAh4 : Ah ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hAh2, neg_mul_neg, one_mul]
  have hA_eq : A = (13 / 24 : ℝ) • 1 + (5 / 6 : ℝ) • Ah := by
    simp only [A, rk4LtiTransition_def, hAh2, hAh3, hAh4]; module
  have hC_eq : C = (5 / 6 : ℝ) • Ch + (11 / 24 : ℝ) • (Ah * Ch) := by
    simp only [C, rk4LtiInput_def, hAh2, hAh3, Matrix.neg_mul, Matrix.one_mul]; module
  have hA00 : A 0 0 = 13 / 24 := by simp [hA_eq, Ah]
  have hA01 : A 0 1 = 5 / 6 := by simp [hA_eq, Ah]
  have hC0 : C 0 0 = 11 / 24 := by simp [hC_eq, Ah, Ch, Matrix.mul_apply, Fin.sum_univ_two]
  have hC1 : C 1 0 = 5 / 6 := by simp [hC_eq, Ah, Ch, Matrix.mul_apply, Fin.sum_univ_two]
  have hF00 : F (0, 0) (0, 0) = 11 / 24 := by
    simp [F, B, Matrix.mul_apply, Fin.sum_univ_two, hC0]
  have hFq00 : Fq (0, 0) (0, 0) = 17 / 8 := by
    simp [Fq, Bq, Matrix.mul_apply, Fin.sum_univ_two, hC0, hC1]; norm_num
  have hFqSub00 : FqSub (0, 0) (1, 0) = 17 / 8 := by
    simp [FqSub, Bq, Matrix.mul_apply, Fin.sum_univ_two, hC0, hC1]; norm_num
  have hm_eq : m = fun j ↦ if h : j < 2 then fun b ↦ mVec (⟨j, h⟩, b) else 0 := by
    ext j b; fin_cases b; rcases j with _ | _ | j <;> simp [m, mVec]
  have hF_mv0 : (F *ᵥ mVec) (0, 0) = 11 / 24 := by
    simp [F, B, mVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, hC0]
  have hF_mv1 : (F *ᵥ mVec) (1, 0) = 119 / 64 := by
    simp [F, B, mVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, hA00, hA01, hC0, hC1]; norm_num
  refine ⟨matrix_ne_zero_of_entry (0, 0) (0, 0) (by rw [hF00]; norm_num),
    matrix_ne_zero_of_entry (0, 0) (0, 0) (by rw [hFq00]; norm_num),
    matrix_ne_zero_of_entry (0, 0) (1, 0) (by rw [hFqSub00]; norm_num),
    isBlockToeplitz_p2oMatrix A B C, isBlockLowerTriangular_p2oMatrix A B C,
    isBlockToeplitz_p2qMatrix A Bq C, isBlockLowerTriangular_p2qMatrix A Bq C,
    ?_, ?_, ?_, ?_, hF_mv0, hF_mv1⟩
  · intro i; rw [hm_eq]; exact p2oMatrix_mulVec_eq_discreteLtiObs A B C mVec i 0
  · intro i; rw [hm_eq]; exact p2qMatrix_mulVec_eq_discreteLtiQoI A Bq C mVec i 0
  · rw [hm_eq]; exact stridedP2QMatrix_mulVec_eq_subsampled 2 A Bq C mVec 0 0
  · rw [← discreteLtiState_apply, discreteLtiState_rk4Lti_succ Ah Ch 1 0 0 m 0,
      discreteLtiState_zero]

end Witnesses

end Papers.arxiv_2501_14911
