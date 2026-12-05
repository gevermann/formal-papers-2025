module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13123.AdjointOptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.ODE.Gronwall

/-!
# Reduced Gradients, First-Order Optimality, and $L^2$-Lipschitz Stability

This module formalizes the reduced Gâteaux derivatives of $F(E)$ and $J(E)$, first-order
variational optimality conditions, a clinical benchmark witness for the channel-2 smoothing weight
in the printed adjoint ODE, and uniform $L^2$ boundedness and $L^2$-Lipschitz stability on
$V_1(E^*)$ under standard Lean axioms:

1. **Exact reduced gradients**: `misfitGradient`, `tikhonovGradient`, continuity on $[0, T]$, and
   exact vanishing on noiseless observations.
2. **Adjoint sensitivity duality and Gâteaux differentiability**: integration-by-parts duality,
   exact directional derivatives of `dataMisfitFunctional` and `tikhonovFunctional`, agreement with
   $\partial_E L(\lambda, u, E)$, and variational inequality / Euler--Lagrange equations.
3. **Channel-2 smoothing-weight witness**: Table 1 benchmark over $[0, 363]$ where using
   ${z_1}_\zeta$ in place of ${z_2}_\zeta$ yields a strictly incorrect directional derivative.
4. **$L^2$ boundedness and $L^2$-Lipschitz stability on $V_1(E^*)$**: explicit positive constants
   $N_1$, $N_2$, and $D = |\gamma| + N_2$ with proofs of `\label{6.21}` and `\label{2.10}`.

## Source correspondence

* Section 4, `\label{Frder2}`: `misfitGradient`,
  `tikhonovGradient`, `integral_misfitChannel_forwardSensitivity_eq_misfitGradient`,
  `hasDerivAt_dataMisfitFunctional`, `hasDerivAt_tikhonovFunctional`,
  `hasDerivAt_tikhonovFunctional_eq_partial_lagrangian`,
  `variational_ineq_tikhonovGradient_of_isMinOn_admissible`,
  `integral_tikhonovGradient_mul_eq_zero_of_interior_isMinOn`.
* Section 6, `\label{2.10}`: `supNeighborhood`, `misfitGradBoundConst`,
  `misfitGradLipConst`, `tikhonovGradLipConst`, `l2_norm_misfitGradient_le`,
  `l2_norm_misfitGradient_sub_le`, `l2_norm_tikhonovGradient_sub_le`.

## Formalization Notes

* In `arXiv:2508.13123` (v1), Section 4, line 916, the viral-load misfit term in
  the third adjoint equation writes ${z_1}_\zeta$ rather than ${z_2}_\zeta$. Theorem
  `printed_z1_adjoint_gradient_discrepancy_table1` exhibits a Table 1 clinical benchmark over
  $[0, 363]$ with $z_1 \ne z_2$ where `printedZ1AdjointGradient` strictly disagrees with the true
  directional derivative of `dataMisfitFunctional`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_13123

private lemma abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) :
    |a * b| ≤ A * B := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hA

private lemma continuousOn_inner_stateVec {s : Set ℝ} {a b : ℝ → StateVec}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) : ContinuousOn (fun t ↦ ⟪a t, b t⟫_ℝ) s := by
  have hc (i : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn ha).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hb)
  exact (((hc 0).add (hc 1)).add (hc 2)).congr fun _ _ ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma hasDerivAt_inner_stateVec {a b : ℝ → StateVec} {a' b' : StateVec} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ ⟪a s, b s⟫_ℝ) (⟪a', b t⟫_ℝ + ⟪a t, b'⟫_ℝ) t := by
  have hc (i : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t ha).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hb)
  rw [show (fun s ↦ ⟪a s, b s⟫_ℝ) =
      ((fun s ↦ a s 0 * b s 0) + fun s ↦ a s 1 * b s 1) + fun s ↦ a s 2 * b s 2 from
    funext fun _ ↦ by simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]]
  exact (((hc 0).add (hc 1)).add (hc 2)).congr_deriv
    (by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring)

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) c₁ 0 :=
  (((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).mul_const c₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)).congr_deriv (by simp)

private lemma deriv_nonneg_of_min_Icc {φ : ℝ → ℝ} {D δ : ℝ} (hδ : 0 < δ)
    (hderiv : HasDerivAt φ D 0) (hmin : ∀ ε ∈ Set.Icc 0 δ, φ 0 ≤ φ ε) : 0 ≤ D := by
  by_contra! hD
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1
    ((Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hderiv))
      (by linarith : 0 < -D / 2))
  let ε := min (r / 2) (δ / 2); have hε : 0 < ε := lt_min (half_pos hr_pos) (half_pos hδ)
  have hlt : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hb : |φ ε - φ 0 - ε * D| ≤ (-D / 2) * ε := by
    simpa [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hε] using hr hlt
  nlinarith [le_of_abs_le hb, hmin ε ⟨hε.le, (min_le_right _ _).trans (half_le_self hδ.le)⟩]

private lemma deriv_eq_zero_of_local_min {φ : ℝ → ℝ} {D δ : ℝ} (hδ : 0 < δ)
    (hderiv : HasDerivAt φ D 0) (hmin : ∀ ε : ℝ, |ε| ≤ δ → φ 0 ≤ φ ε) : D = 0 := by
  have hpos := deriv_nonneg_of_min_Icc hδ hderiv
    fun ε hε ↦ hmin ε (by rw [abs_of_nonneg hε.1]; exact hε.2)
  have hderiv_neg : HasDerivAt (fun ε : ℝ ↦ φ (-ε)) (-D) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1
      ((Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hderiv)) hc)
    refine Metric.eventually_nhds_iff.2 ⟨r, hr_pos, fun ε hε ↦ ?_⟩
    have hb := hr (by simpa [Real.dist_eq] using hε : dist (-ε) 0 < r)
    simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_neg] at hb ⊢
    simpa [show φ (-ε) - φ (-0) - ε * -D = φ (-ε) - φ 0 - -ε * D by simp] using hb
  have hneg := deriv_nonneg_of_min_Icc hδ hderiv_neg fun ε hε ↦ by
    simpa using hmin (-ε) (by rw [abs_neg, abs_of_nonneg hε.1]; exact hε.2)
  linarith

private lemma integral_sq_pos_of_ne_zero {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (hne : g t₀ ≠ 0) :
    0 < ∫ t in (0 : ℝ)..T, (g t) ^ 2 := by
  let c := (g t₀) ^ 2 / 2; have hc : 0 < c := half_pos (sq_pos_of_ne_zero hne)
  have hg2 : ContinuousOn (fun t ↦ (g t) ^ 2) (Set.Icc 0 T) := hg.pow 2
  have hc_lt : c < (g t₀) ^ 2 := by dsimp only [c]; linarith [sq_pos_of_ne_zero hne]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hg2 t₀ ht₀ (isOpen_Ioi.mem_nhds hc_lt))
  obtain ⟨a, b, ha0, hab, hbT, hsub⟩ :
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ ∀ t ∈ Set.Icc a b, c ≤ (g t) ^ 2 := by
    rcases lt_or_eq_of_le ht₀.2 with hlt | heq
    · refine ⟨t₀, min T (t₀ + δ / 2), ht₀.1, lt_min hlt (by linarith), min_le_left _ _,
        fun t ht ↦ (hδ ⟨?_, ht₀.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩).le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2.trans (min_le_right T (t₀ + δ / 2))]
    · refine ⟨max 0 (T - δ / 2), T, le_max_left _ _, max_lt hT (by linarith), le_rfl,
        fun t ht ↦ (hδ ⟨?_, (le_max_left _ _).trans ht.1, ht.2⟩).le⟩
      rw [heq, Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
      linarith [(le_max_right 0 (T - δ / 2)).trans ht.1]
  have hi1 := (hg2.mono (Set.Icc_subset_Icc_right (hab.le.trans hbT))).intervalIntegrable_of_Icc
    (μ := volume) ha0
  have hi2 := (hg2.mono (Set.Icc_subset_Icc ha0 hbT)).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hi3 := (hg2.mono (Set.Icc_subset_Icc_left (ha0.trans hab.le))).intervalIntegrable_of_Icc
    (μ := volume) hbT
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals hi2 hi3
  have hnn1 := intervalIntegral.integral_nonneg (μ := volume) ha0 fun t _ ↦ sq_nonneg (g t)
  have hnn3 := intervalIntegral.integral_nonneg (μ := volume) hbT fun t _ ↦ sq_nonneg (g t)
  have hmid : (b - a) * c ≤ ∫ t in a..b, (g t) ^ 2 := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume)) hi2 hsub
  nlinarith [mul_pos (sub_pos.2 hab) hc]

private lemma l2_norm_le_of_abs_le {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hpt : ∀ t ∈ Set.Icc 0 T, |f t| ≤ C) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (f t) ^ 2) ≤ Real.sqrt T * C := by
  have hi : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume 0 T :=
    (hf.pow 2).intervalIntegrable_of_Icc hT
  have hint : (∫ t in (0 : ℝ)..T, (f t) ^ 2) ≤ T * C ^ 2 := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hT hi (intervalIntegrable_const (μ := volume)) fun t ht ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt t ht) 2
  exact (Real.sqrt_le_sqrt hint).trans_eq (by rw [Real.sqrt_mul hT, Real.sqrt_sq hC])

/-! ### 1. Exact Reduced Gradients of the Misfit and Tikhonov Functionals -/

/-- Reduced $L^2([0, T])$ gradient $F'(E)(t) = d(t)\lambda_2(t)u_2(t)$ of `dataMisfitFunctional`. -/
def misfitGradient (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  d t * adjointTrajectory P d E g₁ g₂ z₁ z₂ (forwardTrajectory P d E u₀ T) T t 1 *
    forwardTrajectory P d E u₀ T t 1

theorem misfitGradient_def (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (E : ℝ → ℝ) : misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E = fun t ↦
      d t * adjointTrajectory P d E g₁ g₂ z₁ z₂ (forwardTrajectory P d E u₀ T) T t 1 *
        forwardTrajectory P d E u₀ T t 1 := by rfl

@[simp]
theorem misfitGradient_apply (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (E : ℝ → ℝ) (t : ℝ) : misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t =
      d t * adjointTrajectory P d E g₁ g₂ z₁ z₂ (forwardTrajectory P d E u₀ T) T t 1 *
        forwardTrajectory P d E u₀ T t 1 := by rfl

/-- Vanishing of `misfitGradient` at the terminal time $t = T$. -/
theorem misfitGradient_terminal (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (E : ℝ → ℝ) : misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E T = 0 := by simp

/-- Reduced $L^2([0, T])$ gradient $J'(E)(t) = \gamma(E(t) - E_0(t)) + d(t)\lambda_2(t)u_2(t)$. -/
def tikhonovGradient (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (u₀ : StateVec) (T γ : ℝ)
    (E : ℝ → ℝ) (t : ℝ) : ℝ := γ * (E t - E₀ t) + misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t

theorem tikhonovGradient_def (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (u₀ : StateVec)
    (T γ : ℝ) (E : ℝ → ℝ) : tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E = fun t ↦
      γ * (E t - E₀ t) + misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t := by rfl

@[simp]
theorem tikhonovGradient_apply (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (u₀ : StateVec)
    (T γ : ℝ) (E : ℝ → ℝ) (t : ℝ) : tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t =
      γ * (E t - E₀ t) + misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t := by rfl

/-- Pointwise formula $J'(E)(t) = \gamma(E(t) - E_0(t)) + d(t)\lambda_2(t)u_2(t)$. -/
theorem tikhonovGradient_eq (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (u₀ : StateVec)
    (T γ : ℝ) (E : ℝ → ℝ) (t : ℝ) : tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t =
      γ * (E t - E₀ t) +
        d t * adjointTrajectory P d E g₁ g₂ z₁ z₂ (forwardTrajectory P d E u₀ T) T t 1 *
          forwardTrajectory P d E u₀ T t 1 := by rfl

/-- Continuity of `misfitGradient` on $[0, T]$. -/
theorem continuousOn_misfitGradient (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T)
    {d g₁ g₂ z₁ z₂ E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (hE : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) :
    ContinuousOn (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E) (Set.Icc 0 T) := by
  have hu := isForwardSolution_forwardTrajectory P hT hd hE hE_nn hu₀
  have hlam := isAdjointSolution_adjointTrajectory P hT hd.1 hE hg₁ hg₂ hz₁ hz₂ hu.continuousOn
    (fun _ ht ↦ forwardTrajectory_tcell_sum_pos P hT hd hE hE_nn hu₀ ht)
    (fun _ ht ↦ forwardTrajectory_two_pos P hT hd hE hE_nn hu₀ ht)
  rw [misfitGradient_def]
  exact (hd.1.mul ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
    hlam.continuousOn)).mul ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
    hu.continuousOn)

/-- Continuity of `tikhonovGradient` on $[0, T]$. -/
theorem continuousOn_tikhonovGradient (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (γ : ℝ) (hE : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) :
    ContinuousOn (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E) (Set.Icc 0 T) := by
  rw [tikhonovGradient_def]
  exact (continuousOn_const.mul (hE.sub hE₀)).add
    (continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE hE_nn)

/-- On noiseless observations $g_1 = u_1 + u_2$ and $g_2 = u_3$, `adjointTrajectory` vanishes
identically on $[0, T]$. -/
theorem adjointTrajectory_eq_zero_of_exact (P : HIVRates) {T : ℝ}
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hg₁ : ∀ t ∈ Set.Icc 0 T, g₁ t = u t 0 + u t 1) (hg₂ : ∀ t ∈ Set.Icc 0 T, g₂ t = u t 2) :
    ∀ t ∈ Set.Icc 0 T, adjointTrajectory P d E g₁ g₂ z₁ z₂ u T t = 0 := by
  have hzero : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T (fun _ ↦ 0) :=
    (isAdjointSolution_iff _ _ _ _ _ _ _ _ _ _).2 ⟨rfl, fun t ht ↦ by
      have hf0 : hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t 0 = 0 := by
        ext i; fin_cases i <;> simp [hg₁ t ht, hg₂ t ht]
      rw [hf0]; exact hasDerivWithinAt_const t (Set.Icc 0 T) (0 : StateVec)⟩
  exact fun t ht ↦ (eq_adjointTrajectory_of_isAdjointSolution P hd hE hu hzero t ht).symm

/-- Exact vanishing $F'(E^*)(t) = 0$ on $[0, T]$ when the observations match $u(E^*)$. -/
theorem misfitGradient_eq_zero_of_exact (P : HIVRates) {T : ℝ}
    {d EStar g₁ g₂ z₁ z₂ : ℝ → ℝ} {u₀ : StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hEStar : ContinuousOn EStar (Set.Icc 0 T))
    (hg₁ : ∀ t ∈ Set.Icc 0 T,
      g₁ t = forwardTrajectory P d EStar u₀ T t 0 + forwardTrajectory P d EStar u₀ T t 1)
    (hg₂ : ∀ t ∈ Set.Icc 0 T, g₂ t = forwardTrajectory P d EStar u₀ T t 2) :
    ∀ t ∈ Set.Icc 0 T, misfitGradient P d g₁ g₂ z₁ z₂ u₀ T EStar t = 0 := fun t ht ↦ by
  simp [misfitGradient_apply, adjointTrajectory_eq_zero_of_exact P (z₁ := z₁) (z₂ := z₂) hd hEStar
    (continuousOn_forwardTrajectory P d EStar u₀ T) hg₁ hg₂ t ht]

/-! ### 2. Adjoint Sensitivity Duality, Gâteaux Derivatives, and Optimality Conditions -/

/-- Adjoint sensitivity integration-by-parts duality identity identifying the linearized
observation-misfit pairing with $\int_0^T F'(E)(t)\bar{E}(t)\,dt$. -/
theorem integral_misfitChannel_forwardSensitivity_eq_misfitGradient (P : HIVRates)
    [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E EBar : ℝ → ℝ}
    (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (hE : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    let u := forwardTrajectory P d E u₀ T
    let w := forwardSensitivity P d E EBar u₀ T
    (∫ t in (0 : ℝ)..T,
        ((1 / ((u t 0 + u t 1) * Real.log 10) *
            (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t) * (w t 0 + w t 1) +
          (1 / (u t 2 * Real.log 10) *
            (log10 (u t 2) - log10 (g₂ t)) * z₂ t) * w t 2)) =
      ∫ t in (0 : ℝ)..T, misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t * EBar t := by
  intro u w; let lam := adjointTrajectory P d E g₁ g₂ z₁ z₂ u T
  have hu_sol := isForwardSolution_forwardTrajectory P hT hd hE hE_nn hu₀
  have hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1 :=
    fun _ ht ↦ forwardTrajectory_tcell_sum_pos P hT hd hE hE_nn hu₀ ht
  have hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2 :=
    fun _ ht ↦ forwardTrajectory_two_pos P hT hd hE hE_nn hu₀ ht
  have hlam_sol := isAdjointSolution_adjointTrajectory P hT hd.1 hE hg₁ hg₂ hz₁ hz₂
    hu_sol.continuousOn hu01 hu2
  have hw_cont := continuousOn_forwardSensitivity P d E EBar u₀ T
  have hlog10_ne : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcu (i : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu_sol.continuousOn
  have hcw (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hw_cont
  let m : ℝ → ℝ := fun t ↦
    (1 / ((u t 0 + u t 1) * Real.log 10) * (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t) *
      (w t 0 + w t 1) +
    (1 / (u t 2 * Real.log 10) * (log10 (u t 2) - log10 (g₂ t)) * z₂ t) * w t 2
  have hm_int : IntervalIntegrable m volume 0 T :=
    (((((continuousOn_const.div (((hcu 0).add (hcu 1)).mul continuousOn_const)
        fun t ht ↦ mul_ne_zero (hu01 t ht).ne' hlog10_ne).mul
      ((continuousOn_log10.comp ((hcu 0).add (hcu 1)) hu01).sub hg₁.continuousOn_log10)).mul
      hz₁).mul ((hcw 0).add (hcw 1))).add
    ((((continuousOn_const.div ((hcu 2).mul continuousOn_const)
        fun t ht ↦ mul_ne_zero (hu2 t ht).ne' hlog10_ne).mul
      ((continuousOn_log10.comp (hcu 2) hu2).sub hg₂.continuousOn_log10)).mul hz₂).mul
      (hcw 2))).intervalIntegrable_of_Icc hT
  have hgrad_int : IntervalIntegrable
      (fun t ↦ misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t * EBar t) volume 0 T :=
    ((continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE hE_nn).mul
      hEBar).intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (continuousOn_inner_stateVec hlam_sol.continuousOn hw_cont)
    (fun t ht ↦ (hasDerivAt_inner_stateVec (hlam_sol.hasDerivAt ht)
      (hasDerivAt_forwardSensitivity P hd.1 hE hEBar u₀ ht)).congr_deriv
      (inner_hivAdjointVectorField_add_hivLinearizedField P d E g₁ g₂ z₁ z₂ u EBar t (lam t) (w t)))
    (hm_int.sub hgrad_int)
  change (∫ t in (0 : ℝ)..T, (m t - misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t * EBar t)) =
      ⟪lam T, w T⟫_ℝ - ⟪lam 0, w 0⟫_ℝ at hftc
  have hlamT : lam T = 0 := adjointTrajectory_terminal P d E g₁ g₂ z₁ z₂ u T
  have hw0 : w 0 = 0 := forwardSensitivity_zero P d E EBar u₀ T
  rw [intervalIntegral.integral_sub hm_int hgrad_int, hlamT, hw0, inner_zero_left,
    inner_zero_right, sub_self] at hftc
  linarith

/-- Exact Gâteaux differentiability at $\varepsilon = 0$ of `dataMisfitFunctional` around any
continuous control $E$ valued in $(0, 11]$ on $[0, T]$. -/
theorem hasDerivAt_dataMisfitFunctional (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) (hE : ContinuousOn E (Set.Icc 0 T))
    (hE_mem : ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Ioc (0 : ℝ) 11)
    (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    HasDerivAt
      (fun ε : ℝ ↦ dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T (fun t ↦ E t + ε * EBar t))
      (∫ t in (0 : ℝ)..T, misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t * EBar t) 0 := by
  have hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t := fun t ht ↦ (hE_mem t ht).1.le
  obtain ⟨ε₀, hε₀, C, hC, hrem⟩ := exists_quadratic_remainder_forwardTrajectory P hT hd hE
    (fun t ht ↦ (hE_mem t ht).1) (fun t ht ↦ (hE_mem t ht).2) hEBar hu₀
  rw [show (fun ε : ℝ ↦ dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T (fun t ↦ E t + ε * EBar t)) =
      fun ε ↦ stateDataMisfit g₁ g₂ z₁ z₂ T (forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T)
    from funext fun _ ↦ dataMisfitFunctional_def _ _ _ _ _ _ _ _ _]
  exact (hasDerivAt_stateDataMisfit_of_quadratic_remainder hT hg₁ hg₂ hz₁ hz₂
    (continuousOn_forwardTrajectory P d E u₀ T) (continuousOn_forwardSensitivity P d E EBar u₀ T)
    (fun _ ht ↦ forwardTrajectory_tcell_sum_pos P hT hd hE hE_nn hu₀ ht)
    (fun _ ht ↦ forwardTrajectory_two_pos P hT hd hE hE_nn hu₀ ht)
    (uFam := fun ε ↦ forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T)
    (fun _ _ ↦ by simp) hε₀ hC
    (fun ε _ ↦ continuousOn_forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T)
    fun ε hε t ht ↦ (hrem ε hε).2 t ht).congr_deriv
    (integral_misfitChannel_forwardSensitivity_eq_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀
      hE hE_nn hEBar)

/-- Specialization of `hasDerivAt_dataMisfitFunctional` to admissible controls $E \in M_E$. -/
theorem hasDerivAt_dataMisfitFunctional_admissible (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (hE : E ∈ admissibleControlSet T) (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    HasDerivAt
      (fun ε : ℝ ↦ dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T (fun t ↦ E t + ε * EBar t))
      (∫ t in (0 : ℝ)..T, misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t * EBar t) 0 :=
  hasDerivAt_dataMisfitFunctional P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE.1
    (fun _ ht ↦ ⟨pos_of_mem_admissibleControlSet hE ht,
      (le_ten_of_mem_admissibleControlSet hE ht).trans (by norm_num)⟩) hEBar

/-- Exact Gâteaux differentiability at $\varepsilon = 0$ of `tikhonovFunctional` around any
continuous control $E$ valued in $(0, 11]$ on $[0, T]$. -/
theorem hasDerivAt_tikhonovFunctional (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (γ : ℝ) (hE : ContinuousOn E (Set.Icc 0 T))
    (hE_mem : ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Ioc (0 : ℝ) 11)
    (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    HasDerivAt
      (fun ε : ℝ ↦ tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ (fun t ↦ E t + ε * EBar t))
      (∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t * EBar t) 0 := by
  have hd_mis := hasDerivAt_dataMisfitFunctional P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE hE_mem hEBar
  have hi0 : IntervalIntegrable (fun t ↦ (E t - E₀ t) ^ 2) volume 0 T :=
    ((hE.sub hE₀).pow 2).intervalIntegrable_of_Icc hT
  have hi1 : IntervalIntegrable (fun t ↦ (E t - E₀ t) * EBar t) volume 0 T :=
    ((hE.sub hE₀).mul hEBar).intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable (fun t ↦ (EBar t) ^ 2) volume 0 T :=
    (hEBar.pow 2).intervalIntegrable_of_Icc hT
  have hd_reg : HasDerivAt
      (fun ε : ℝ ↦ (γ / 2) * ∫ t in (0 : ℝ)..T, (E t + ε * EBar t - E₀ t) ^ 2)
      (∫ t in (0 : ℝ)..T, γ * (E t - E₀ t) * EBar t) 0 := by
    rw [show (fun ε : ℝ ↦ (γ / 2) * ∫ t in (0 : ℝ)..T, (E t + ε * EBar t - E₀ t) ^ 2) =
        fun ε : ℝ ↦ ((γ / 2) * ∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) +
          ε * (∫ t in (0 : ℝ)..T, γ * (E t - E₀ t) * EBar t) +
          ε ^ 2 * ((γ / 2) * ∫ t in (0 : ℝ)..T, (EBar t) ^ 2) from funext fun ε ↦ by
      rw [show (fun t ↦ (E t + ε * EBar t - E₀ t) ^ 2) =
            fun t ↦ (E t - E₀ t) ^ 2 + (2 * ε) * ((E t - E₀ t) * EBar t) + ε ^ 2 * (EBar t) ^ 2 from
          funext fun _ ↦ by ring,
        intervalIntegral.integral_add (hi0.add (hi1.const_mul (2 * ε))) (hi2.const_mul (ε ^ 2)),
        intervalIntegral.integral_add hi0 (hi1.const_mul (2 * ε)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show (∫ t in (0 : ℝ)..T, γ * (E t - E₀ t) * EBar t) =
            γ * ∫ t in (0 : ℝ)..T, (E t - E₀ t) * EBar t from by
          rw [show (fun t ↦ γ * (E t - E₀ t) * EBar t) = fun t ↦ γ * ((E t - E₀ t) * EBar t) from
            funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]]; ring]
    exact hasDerivAt_quad_zero _ _ _
  rw [show (fun ε : ℝ ↦ tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ (fun t ↦ E t + ε * EBar t)) =
      fun ε : ℝ ↦ dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T (fun t ↦ E t + ε * EBar t) +
        (γ / 2) * ∫ t in (0 : ℝ)..T, (E t + ε * EBar t - E₀ t) ^ 2 from
    funext fun _ ↦ tikhonovFunctional_def _ _ _ _ _ _ _ _ _ _ _]
  have hi_mis : IntervalIntegrable
      (fun t ↦ misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t * EBar t) volume 0 T :=
    ((continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE
      fun t ht ↦ (hE_mem t ht).1.le).mul hEBar).intervalIntegrable_of_Icc hT
  have hi_r : IntervalIntegrable (fun t ↦ γ * (E t - E₀ t) * EBar t) volume 0 T := by
    simpa [mul_assoc] using hi1.const_mul γ
  refine (hd_mis.add hd_reg).congr_deriv ?_
  rw [← intervalIntegral.integral_add hi_mis hi_r]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [tikhonovGradient_apply]; ring

/-- Specialization of `hasDerivAt_tikhonovFunctional` to admissible controls $E \in M_E$. -/
theorem hasDerivAt_tikhonovFunctional_admissible (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (γ : ℝ) (hE : E ∈ admissibleControlSet T) (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    HasDerivAt
      (fun ε : ℝ ↦ tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ (fun t ↦ E t + ε * EBar t))
      (∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t * EBar t) 0 :=
  hasDerivAt_tikhonovFunctional P hT hd hg₁ hg₂ hz₁ hz₂ hE₀ hu₀ γ hE.1
    (fun _ ht ↦ ⟨pos_of_mem_admissibleControlSet hE ht,
      (le_ten_of_mem_admissibleControlSet hE ht).trans (by norm_num)⟩) hEBar

/-- Exact Lagrangian reduction identity `\label{derfunc}`: along $u = u(E)$ and
$\lambda = \lambda(E)$, $J'(E)(\bar{E}) = \partial_E L(\lambda, u, E)(\bar{E})$. -/
theorem hasDerivAt_tikhonovFunctional_eq_partial_lagrangian (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 < T) {d g₁ g₂ z₁ z₂ E₀ E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (γ : ℝ) (hE : ContinuousOn E (Set.Icc 0 T))
    (hE_mem : ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Ioc (0 : ℝ) 11)
    (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    let u := forwardTrajectory P d E u₀ T
    let lam := adjointTrajectory P d E g₁ g₂ z₁ z₂ u T
    let D := ∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t * EBar t
    HasDerivAt
        (fun ε : ℝ ↦ tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ (fun t ↦ E t + ε * EBar t)) D 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦ allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam u (fun t ↦ E t + ε * EBar t))
        D 0 := by
  intro u lam D
  have hu_sol := isForwardSolution_forwardTrajectory P hT.le hd hE
    (fun t ht ↦ (hE_mem t ht).1.le) hu₀
  exact ⟨hasDerivAt_tikhonovFunctional P hT.le hd hg₁ hg₂ hz₁ hz₂ hE₀ hu₀ γ hE hE_mem hEBar,
    hasDerivAt_allAtOnceLagrangian_E P hT γ hd.1 hE₀ hE hEBar
      (continuousOn_adjointTrajectory P d E g₁ g₂ z₁ z₂ u T) hu_sol.continuousOn
      (continuousOn_hivVectorField_along P hd.1 hE hu_sol.continuousOn)
      fun _ ht ↦ hu_sol.hasDerivAt ht⟩

/-- First-order variational inequality on $M_E$: if $E \in M_E$ minimizes `tikhonovFunctional`
over $M_E$, then $\int_0^T J'(E)(t)(E_1(t) - E(t))\,dt \ge 0$ for all $E_1 \in M_E$. -/
theorem variational_ineq_tikhonovGradient_of_isMinOn_admissible (P : HIVRates)
    [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ E : ℝ → ℝ}
    (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (γ : ℝ) (hE : E ∈ admissibleControlSet T)
    (hmin : IsMinOn (tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ) (admissibleControlSet T) E)
    {E₁ : ℝ → ℝ} (hE₁ : E₁ ∈ admissibleControlSet T) :
    0 ≤ ∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t * (E₁ t - E t) := by
  refine deriv_nonneg_of_min_Icc zero_lt_one (hasDerivAt_tikhonovFunctional_admissible
    (EBar := fun t ↦ E₁ t - E t) P hT hd hg₁ hg₂ hz₁ hz₂ hE₀ hu₀ γ hE (hE₁.1.sub hE.1))
    fun ε hε ↦ ?_
  rw [show (fun t ↦ E t + (0 : ℝ) * (E₁ t - E t)) = E from funext fun _ ↦ by simp]
  refine isMinOn_iff.1 hmin _ ?_
  rw [show (fun t ↦ E t + ε * (E₁ t - E t)) = ((1 - ε) • E + ε • E₁) from
    funext fun t ↦ by simp [Pi.add_apply, Pi.smul_apply]; ring]
  exact convex_admissibleControlSet T hE hE₁ (sub_nonneg.2 hε.2) hε.1 (sub_add_cancel 1 ε)

/-- Weak Euler--Lagrange equation `\label{grad1new}` at an interior admissible minimizer taking
values in $(1, 10)$. -/
theorem integral_tikhonovGradient_mul_eq_zero_of_interior_isMinOn (P : HIVRates)
    [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ E : ℝ → ℝ}
    (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (γ : ℝ) (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_int : ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Ioo (1 : ℝ) 10)
    (hmin : IsMinOn (tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ) (admissibleControlSet T) E)
    {EBar : ℝ → ℝ} (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t * EBar t) = 0 := by
  have hne : (Set.Icc 0 T).Nonempty := ⟨0, left_mem_Icc.2 hT⟩
  obtain ⟨t₁, ht₁, hmin1⟩ := isCompact_Icc.exists_isMinOn hne
    (hE_cont.sub (continuousOn_const (c := (1 : ℝ))))
  obtain ⟨t₂, ht₂, hmin2⟩ := isCompact_Icc.exists_isMinOn hne
    ((continuousOn_const (c := (10 : ℝ))).sub hE_cont)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hEBar
  let B := max B₀ 1; have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  let m := min (E t₁ - 1) (10 - E t₂)
  have hm_pos : 0 < m := lt_min (sub_pos.2 (hE_int t₁ ht₁).1) (sub_pos.2 (hE_int t₂ ht₂).2)
  let δ := m / (2 * B); have hδ_pos : 0 < δ := div_pos hm_pos (mul_pos zero_lt_two hB_pos)
  refine deriv_eq_zero_of_local_min hδ_pos (hasDerivAt_tikhonovFunctional_admissible P hT hd hg₁
    hg₂ hz₁ hz₂ hE₀ hu₀ γ (mem_admissibleControlSet_iff.2
      ⟨hE_cont, fun t ht ↦ Set.Ioo_subset_Icc_self (hE_int t ht)⟩) hEBar) fun ε hε ↦ ?_
  rw [show (fun t ↦ E t + (0 : ℝ) * EBar t) = E from funext fun _ ↦ by simp]
  refine isMinOn_iff.1 hmin _ (mem_admissibleControlSet_iff.2
    ⟨hE_cont.add (continuousOn_const.mul hEBar), fun t ht ↦ ?_⟩)
  have hpert : |ε * EBar t| ≤ m / 2 := (abs_mul_le hε
    ((Real.norm_eq_abs _ ▸ hB₀ t ht).trans (le_max_left B₀ 1)) hδ_pos.le).trans_eq
    (by dsimp only [δ, B]; field_simp [hB_pos.ne'])
  have hm1 : m ≤ E t - 1 := (min_le_left _ _).trans (isMinOn_iff.1 hmin1 t ht)
  have hm2 : m ≤ 10 - E t := (min_le_right _ _).trans (isMinOn_iff.1 hmin2 t ht)
  exact ⟨by linarith [neg_le_of_abs_le hpert], by linarith [le_of_abs_le hpert]⟩

/-- Pointwise Euler--Lagrange equation $J'(E)(t) = 0$ on $[0, T]$ ($T > 0$) at any interior
admissible minimizer $E$. -/
theorem tikhonovGradient_eq_zero_of_interior_isMinOn (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 < T) {d g₁ g₂ z₁ z₂ E₀ E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (γ : ℝ) (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_int : ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Ioo (1 : ℝ) 10)
    (hmin : IsMinOn (tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ) (admissibleControlSet T) E) :
    ∀ t ∈ Set.Icc 0 T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t = 0 := by
  have hG_cont := continuousOn_tikhonovGradient P hT.le hd hg₁ hg₂ hz₁ hz₂ hE₀ hu₀ γ hE_cont
    fun t ht ↦ (zero_lt_one.trans (hE_int t ht).1).le
  have hint0 := integral_tikhonovGradient_mul_eq_zero_of_interior_isMinOn P hT.le hd hg₁ hg₂
    hz₁ hz₂ hE₀ hu₀ γ hE_cont hE_int hmin hG_cont
  intro t ht; by_contra hne
  have := integral_sq_pos_of_ne_zero hT hG_cont ht hne
  have : (∫ s in (0 : ℝ)..T, (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E s) ^ 2) = 0 := by
    simpa [sq] using hint0
  linarith

/-! ### 3. Channel-2 Smoothing-Weight Discrepancy Witness in `\label{adjoint}` -/

/-- Reduced gradient when the third adjoint equation uses smoothing weight $z_1$ instead of $z_2$
(`\label{adjoint}`, line 916). -/
def printedZ1AdjointGradient (P : HIVRates) (d g₁ g₂ z₁ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (E : ℝ → ℝ) (t : ℝ) : ℝ := misfitGradient P d g₁ g₂ z₁ z₁ u₀ T E t

theorem printedZ1AdjointGradient_def (P : HIVRates) (d g₁ g₂ z₁ : ℝ → ℝ) (u₀ : StateVec)
    (T : ℝ) (E : ℝ → ℝ) :
    printedZ1AdjointGradient P d g₁ g₂ z₁ u₀ T E = misfitGradient P d g₁ g₂ z₁ z₁ u₀ T E := by rfl

@[simp]
theorem printedZ1AdjointGradient_apply (P : HIVRates) (d g₁ g₂ z₁ : ℝ → ℝ) (u₀ : StateVec)
    (T : ℝ) (E : ℝ → ℝ) (t : ℝ) : printedZ1AdjointGradient P d g₁ g₂ z₁ u₀ T E t =
      misfitGradient P d g₁ g₂ z₁ z₁ u₀ T E t := by rfl

/-- On the Table 1 clinical benchmark over $[0, 363]$ with admissible control $E \equiv 2$, exact
$g_1 = u_1 + u_2$, perturbed $g_2 = 10 u_3$, and strict smoothing weights $z_1 \equiv 1/4$ and
$z_2 \equiv 3/4$, `printedZ1AdjointGradient` strictly disagrees with the true Gâteaux derivative
of `dataMisfitFunctional`. -/
theorem printed_z1_adjoint_gradient_discrepancy_table1 :
    let d : ℝ → ℝ := fun _ ↦ table1DeathRate
    let T : ℝ := 363
    let E : ℝ → ℝ := fun _ ↦ 2
    let u : ℝ → StateVec := forwardTrajectory table1Rates d E paperInitState T
    let g₁ : ℝ → ℝ := fun t ↦ u t 0 + u t 1
    let g₂ : ℝ → ℝ := fun t ↦ 10 * u t 2
    let z₁ : ℝ → ℝ := fun _ ↦ 1 / 4
    let z₂ : ℝ → ℝ := fun _ ↦ 3 / 4
    IsAdmissibleDeathRate T d ∧ E ∈ admissibleControlSet T ∧ IsAdmissibleInitState paperInitState ∧
      IsAdmissibleObservation T g₁ ∧ IsAdmissibleObservation T g₂ ∧
      IsStrictSmoothingWeight T z₁ ∧ IsStrictSmoothingWeight T z₂ ∧
      ∃ EBar : ℝ → ℝ, ContinuousOn EBar (Set.Icc 0 T) ∧
        HasDerivAt
          (fun ε : ℝ ↦ dataMisfitFunctional table1Rates d g₁ g₂ z₁ z₂ paperInitState T
            (fun t ↦ E t + ε * EBar t))
          (∫ t in (0 : ℝ)..T,
            misfitGradient table1Rates d g₁ g₂ z₁ z₂ paperInitState T E t * EBar t) 0 ∧
        (∫ t in (0 : ℝ)..T,
            printedZ1AdjointGradient table1Rates d g₁ g₂ z₁ paperInitState T E t * EBar t) ≠
          (∫ t in (0 : ℝ)..T,
            misfitGradient table1Rates d g₁ g₂ z₁ z₂ paperInitState T E t * EBar t) ∧
        ¬ HasDerivAt
          (fun ε : ℝ ↦ dataMisfitFunctional table1Rates d g₁ g₂ z₁ z₂ paperInitState T
            (fun t ↦ E t + ε * EBar t))
          (∫ t in (0 : ℝ)..T,
            printedZ1AdjointGradient table1Rates d g₁ g₂ z₁ paperInitState T E t * EBar t) 0 := by
  intro d T E u g₁ g₂ z₁ z₂
  have hT_pos : (0 : ℝ) < T := by norm_num [T]
  have hT : (0 : ℝ) ≤ T := hT_pos.le
  have hd : IsAdmissibleDeathRate T d := isAdmissibleDeathRate_const T table1DeathRate_pos
  have hE : E ∈ admissibleControlSet T := const_mem_admissibleControlSet T (by norm_num)
  have hu₀ := isAdmissibleInitState_paperInitState
  have hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t := fun _ ht ↦ (pos_of_mem_admissibleControlSet hE ht).le
  have hu_c : ContinuousOn u (Set.Icc 0 T) :=
    continuousOn_forwardTrajectory table1Rates d E paperInitState T
  have hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1 :=
    fun _ ht ↦ forwardTrajectory_tcell_sum_pos table1Rates hT hd hE.1 hE_nn hu₀ ht
  have hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2 :=
    fun _ ht ↦ forwardTrajectory_two_pos table1Rates hT hd hE.1 hE_nn hu₀ ht
  have hg₁ : IsAdmissibleObservation T g₁ := (isAdmissibleObservation_iff T g₁).2
    ⟨((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hu_c).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hu_c), hu01⟩
  have hg₂ : IsAdmissibleObservation T g₂ := (isAdmissibleObservation_iff T g₂).2
    ⟨continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hu_c),
      fun t ht ↦ mul_pos (by norm_num) (hu2 t ht)⟩
  have hz₁ : IsStrictSmoothingWeight T z₁ := isStrictSmoothingWeight_const T (by norm_num)
  have hz₂ : IsStrictSmoothingWeight T z₂ := isStrictSmoothingWeight_const T (by norm_num)
  refine ⟨hd, hE, hu₀, hg₁, hg₂, hz₁, hz₂, ?_⟩
  have hz₁_c := ((isStrictSmoothingWeight_iff T z₁).1 hz₁).1
  have hz₂_c := ((isStrictSmoothingWeight_iff T z₂).1 hz₂).1
  let lam₁ := adjointTrajectory table1Rates d E g₁ g₂ z₁ z₁ u T
  let lam₂ := adjointTrajectory table1Rates d E g₁ g₂ z₁ z₂ u T
  have hlam₁ := isAdjointSolution_adjointTrajectory table1Rates hT hd.1 hE.1 hg₁ hg₂ hz₁_c hz₁_c
    hu_c hu01 hu2
  have hlam₂ := isAdjointSolution_adjointTrajectory table1Rates hT hd.1 hE.1 hg₁ hg₂ hz₁_c hz₂_c
    hu_c hu01 hu2
  have hscale : IsAdjointSolution table1Rates d E g₁ g₂ z₁ z₂ u T (fun t ↦ (3 : ℝ) • lam₁ t) :=
    (isAdjointSolution_iff _ _ _ _ _ _ _ _ _ _).2 ⟨by simp [lam₁], fun t ht ↦
      (((isAdjointSolution_iff _ _ _ _ _ _ _ _ _ _).1 hlam₁).2 t ht).const_smul (3 : ℝ)
        |>.congr_deriv (by
          ext i; fin_cases i <;> (dsimp only [lam₁]; simp [g₁, z₁, z₂, PiLp.smul_apply]; ring))⟩
  have hlam_eq := eq_adjointTrajectory_of_isAdjointSolution table1Rates hd.1 hE.1 hu_c hscale
  have hex_ne : ∃ t₀ ∈ Set.Icc 0 T,
      misfitGradient table1Rates d g₁ g₂ z₁ z₂ paperInitState T E t₀ ≠ 0 := by
    by_contra! hall
    have hlam2_1 : ∀ t ∈ Set.Ioc 0 T, lam₂ t 1 = 0 := fun t ht ↦
      (((mul_eq_zero.1 (hall t ⟨ht.1.le, ht.2⟩ : d t * lam₂ t 1 * u t 1 = 0)).resolve_right
        (forwardTrajectory_one_pos table1Rates hd hE.1 hE_nn hu₀ ht).ne') |> mul_eq_zero.1)
        |>.resolve_left table1DeathRate_pos.ne'
    have hlam2_2 : ∀ r ∈ Set.Ioc 0 T, lam₂ r 2 = 0 := fun r hr ↦ by
      rcases lt_or_eq_of_le hr.2 with hlt | rfl
      · have hev : (fun s ↦ lam₂ s 1) =ᶠ[𝓝 r] (fun _ ↦ (0 : ℝ)) :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hlt) fun s hs ↦ hlam2_1 s ⟨hs.1, hs.2.le⟩
        have heq := ((hlam₂.hasDerivWithinAt_coord 1 ⟨hr.1.le, hr.2⟩).hasDerivAt
          (Icc_mem_nhds hr.1 hlt)).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev)
        have h1 : lam₂ r 1 = 0 := hlam2_1 r hr
        rw [hivAdjointVectorField_one] at heq
        change -(lam₂ r 2) * table1Rates.ρ + d r * lam₂ r 1 * E r +
          1 / ((u r 0 + u r 1) * Real.log 10) *
            (log10 (u r 0 + u r 1) - log10 (u r 0 + u r 1)) * z₁ r = 0 at heq
        simp only [h1, sub_self, mul_zero, zero_mul, add_zero] at heq
        exact neg_eq_zero.1 ((mul_eq_zero.1 heq).resolve_right
          (IsPhysiologicalRates.ρ_pos (P := table1Rates)).ne')
      · simp [lam₂]
    have hlamT0 : lam₂ T = 0 := adjointTrajectory_terminal table1Rates d E g₁ g₂ z₁ z₂ u T
    have hevT : (fun r ↦ lam₂ r 2) =ᶠ[𝓝[Set.Icc 0 T] T] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hT_pos))) fun r ⟨hI, h0⟩ ↦ hlam2_2 r ⟨h0, hI.2⟩
    have hfT : hivAdjointVectorField table1Rates d E g₁ g₂ z₁ z₂ u T (lam₂ T) 2 = 0 :=
      ((hlam₂.hasDerivWithinAt_coord 2 ⟨hT, le_rfl⟩).derivWithin
        (uniqueDiffOn_Icc hT_pos T ⟨hT, le_rfl⟩)).symm.trans
        (((hasDerivWithinAt_const T (Set.Icc 0 T) (0 : ℝ)).congr_of_eventuallyEq hevT
          (by simp [hlamT0])).derivWithin (uniqueDiffOn_Icc hT_pos T ⟨hT, le_rfl⟩))
    have huT2 : 0 < u T 2 := hu2 T ⟨hT, le_rfl⟩
    have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hld : log10 (u T 2) - log10 (10 * u T 2) = -1 := by
      rw [log10_def, log10_def, Real.log_mul (by norm_num) huT2.ne']; field_simp [hlog10.ne']; ring
    rw [hivAdjointVectorField_two, hlamT0] at hfT
    simp only [PiLp.zero_apply, zero_mul, mul_zero, sub_self, add_zero, zero_add, g₂, z₂,
      hld] at hfT
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero (mul_pos huT2 hlog10).ne') (by norm_num))
      (by norm_num) hfT
  obtain ⟨t₀, ht₀, hne_t₀⟩ := hex_ne
  let EBar := misfitGradient table1Rates d g₁ g₂ z₁ z₂ paperInitState T E
  have hEBar : ContinuousOn EBar (Set.Icc 0 T) :=
    continuousOn_misfitGradient table1Rates hT hd hg₁ hg₂ hz₁_c hz₂_c hu₀ hE.1 hE_nn
  have hderiv_true := hasDerivAt_dataMisfitFunctional_admissible table1Rates hT hd hg₁ hg₂
    hz₁_c hz₂_c hu₀ hE hEBar
  have hI_pos : 0 < ∫ t in (0 : ℝ)..T, EBar t * EBar t := by
    simpa [sq] using integral_sq_pos_of_ne_zero hT_pos hEBar ht₀ hne_t₀
  have hprint_eq : (∫ t in (0 : ℝ)..T,
        printedZ1AdjointGradient table1Rates d g₁ g₂ z₁ paperInitState T E t * EBar t) =
      (1 / 3 : ℝ) * ∫ t in (0 : ℝ)..T, EBar t * EBar t := by
    rw [show (∫ t in (0 : ℝ)..T,
          printedZ1AdjointGradient table1Rates d g₁ g₂ z₁ paperInitState T E t * EBar t) =
        ∫ t in (0 : ℝ)..T, (1 / 3 : ℝ) * (EBar t * EBar t) from
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hT] at ht
        have hl := congrArg (fun v : StateVec ↦ v 1) (hlam_eq t ht)
        simp only [PiLp.smul_apply, smul_eq_mul] at hl
        change d t * lam₁ t 1 * u t 1 * (d t * lam₂ t 1 * u t 1) =
          (1 / 3 : ℝ) * (d t * lam₂ t 1 * u t 1 * (d t * lam₂ t 1 * u t 1))
        rw [← hl]; ring, intervalIntegral.integral_const_mul]
  have hint_ne : (∫ t in (0 : ℝ)..T,
        printedZ1AdjointGradient table1Rates d g₁ g₂ z₁ paperInitState T E t * EBar t) ≠
      ∫ t in (0 : ℝ)..T, EBar t * EBar t := by rw [hprint_eq]; linarith
  exact ⟨EBar, hEBar, hderiv_true, hint_ne, fun hbad ↦ hint_ne (hbad.unique hderiv_true)⟩

/-! ### 4. Uniform $L^2$ Boundedness and $L^2$-Lipschitz Continuity on $V_1(E^*)$ -/

/-- Open uniform neighborhood $V_\varepsilon(E^*)$ on $[0, T]$ (`\label{6.21}`, line 1238). -/
def supNeighborhood (T ε : ℝ) (EStar : ℝ → ℝ) : Set (ℝ → ℝ) :=
  { E | ContinuousOn E (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, |E t - EStar t| < ε }

theorem supNeighborhood_def (T ε : ℝ) (EStar : ℝ → ℝ) : supNeighborhood T ε EStar =
    { E | ContinuousOn E (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, |E t - EStar t| < ε } := by rfl

@[simp, grind =]
theorem mem_supNeighborhood_iff {T ε : ℝ} {EStar E : ℝ → ℝ} : E ∈ supNeighborhood T ε EStar ↔
    ContinuousOn E (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, |E t - EStar t| < ε := by rfl

theorem self_mem_supNeighborhood {T ε : ℝ} (hε : 0 < ε) {EStar : ℝ → ℝ}
    (hEStar : ContinuousOn EStar (Set.Icc 0 T)) : EStar ∈ supNeighborhood T ε EStar :=
  ⟨hEStar, fun _ _ ↦ by simpa using hε⟩

/-- Convexity of `supNeighborhood T ε EStar`. -/
theorem convex_supNeighborhood (T ε : ℝ) (EStar : ℝ → ℝ) :
    Convex ℝ (supNeighborhood T ε EStar) := by
  intro E₁ hE₁ E₂ hE₂ a b ha hb hab
  refine ⟨(hE₁.1.const_smul a).add (hE₂.1.const_smul b), fun t ht ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hE₂.2 t ht
  · change |a * E₁ t + b * E₂ t - EStar t| < ε
    have hsplit : a * E₁ t + b * E₂ t - EStar t = a * (E₁ t - EStar t) + b * (E₂ t - EStar t) := by
      have : (a + b) * EStar t = EStar t := by rw [hab, one_mul]
      linarith
    rw [hsplit]
    calc |a * (E₁ t - EStar t) + b * (E₂ t - EStar t)|
        ≤ a * |E₁ t - EStar t| + b * |E₂ t - EStar t| := by
          simpa [abs_mul, abs_of_pos ha_pos, abs_of_nonneg hb] using
            abs_add_le (a * (E₁ t - EStar t)) (b * (E₂ t - EStar t))
      _ < a * ε + b * ε := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hE₁.2 t ht) ha_pos)
          (mul_le_mul_of_nonneg_left (hE₂.2 t ht).le hb)
      _ = ε := by rw [← add_mul, hab, one_mul]

/-- Every $E \in V_1(E^*)$ around a $[1, 10]$-valued $E^*$ takes values in $(0, 11)$ on $[0, T]$. -/
theorem mem_Ioo_zero_eleven_of_mem_supNeighborhood_one {T : ℝ} {EStar E : ℝ → ℝ}
    (hEStar : ∀ t ∈ Set.Icc 0 T, EStar t ∈ Set.Icc (1 : ℝ) 10)
    (hE : E ∈ supNeighborhood T 1 EStar) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    E t ∈ Set.Ioo (0 : ℝ) 11 := by
  obtain ⟨hl, hu⟩ := abs_lt.1 (hE.2 t ht); obtain ⟨h1, h10⟩ := hEStar t ht
  exact ⟨by linarith, by linarith⟩

/-- Cauchy--Schwarz inequality $|\int_0^T a b| \le \|a\|_{L^2}\|b\|_{L^2}$ on $[0, T]$. -/
theorem abs_integral_mul_le_l2_norm {T : ℝ} (hT : 0 ≤ T) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T)) :
    |∫ t in (0 : ℝ)..T, a t * b t| ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, (a t) ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..T, (b t) ^ 2) := by
  let A := ∫ t in (0 : ℝ)..T, (a t) ^ 2; let B := ∫ t in (0 : ℝ)..T, (b t) ^ 2
  let I := ∫ t in (0 : ℝ)..T, a t * b t
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (a t)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (b t)
  have hiA : IntervalIntegrable (fun t ↦ (a t) ^ 2) volume 0 T :=
    (ha.pow 2).intervalIntegrable_of_Icc hT
  have hiB : IntervalIntegrable (fun t ↦ (b t) ^ 2) volume 0 T :=
    (hb.pow 2).intervalIntegrable_of_Icc hT
  have hiI : IntervalIntegrable (fun t ↦ a t * b t) volume 0 T :=
    (ha.mul hb).intervalIntegrable_of_Icc hT
  have hquad (c : ℝ) : 0 ≤ A - (2 * c) * I + c ^ 2 * B := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (a t - c * b t) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    rwa [show (fun t ↦ (a t - c * b t) ^ 2) =
        fun t ↦ ((a t) ^ 2 - (2 * c) * (a t * b t)) + c ^ 2 * (b t) ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hiA.sub (hiI.const_mul (2 * c))) (hiB.const_mul (c ^ 2)),
      intervalIntegral.integral_sub hiA (hiI.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  have hI2 : I ^ 2 ≤ A * B := by
    by_cases hB0 : B = 0
    · by_cases hI0 : I = 0
      · simp [hI0, hB0]
      · have hq := hquad ((A + 1) / (2 * I)); rw [hB0, mul_zero, add_zero] at hq
        have : 2 * ((A + 1) / (2 * I)) * I = A + 1 := by field_simp [hI0]
        linarith
    · have hq := hquad (I / B)
      rw [show A - 2 * (I / B) * I + (I / B) ^ 2 * B = A - I ^ 2 / B by field_simp [hB0]; ring]
        at hq
      exact (div_le_iff₀ (lt_of_le_of_ne hB_nn (Ne.symm hB0))).1 (by linarith)
  rw [← Real.sqrt_sq_eq_abs I, ← Real.sqrt_mul hA_nn B]; exact Real.sqrt_le_sqrt hI2

/-- Minkowski $L^2$ triangle inequality on $[0, T]$ for continuous functions. -/
theorem l2_norm_add_le {T : ℝ} (hT : 0 ≤ T) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (a t + b t) ^ 2) ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, (a t) ^ 2) + Real.sqrt (∫ t in (0 : ℝ)..T, (b t) ^ 2) := by
  let A := ∫ t in (0 : ℝ)..T, (a t) ^ 2; let B := ∫ t in (0 : ℝ)..T, (b t) ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (a t)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (b t)
  have hiA : IntervalIntegrable (fun t ↦ (a t) ^ 2) volume 0 T :=
    (ha.pow 2).intervalIntegrable_of_Icc hT
  have hiB : IntervalIntegrable (fun t ↦ (b t) ^ 2) volume 0 T :=
    (hb.pow 2).intervalIntegrable_of_Icc hT
  have hiI : IntervalIntegrable (fun t ↦ a t * b t) volume 0 T :=
    (ha.mul hb).intervalIntegrable_of_Icc hT
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_l2_norm hT ha hb)
  have hexp : (∫ t in (0 : ℝ)..T, (a t + b t) ^ 2) =
      A + 2 * (∫ t in (0 : ℝ)..T, a t * b t) + B := by
    rw [show (fun t ↦ (a t + b t) ^ 2) = fun t ↦ ((a t) ^ 2 + 2 * (a t * b t)) + (b t) ^ 2 from
      funext fun _ ↦ by ring, intervalIntegral.integral_add (hiA.add (hiI.const_mul 2)) hiB,
      intervalIntegral.integral_add hiA (hiI.const_mul 2), intervalIntegral.integral_const_mul]
  have hsq : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
    nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
  exact (Real.sqrt_le_sqrt (by linarith : ∫ t in (0 : ℝ)..T, (a t + b t) ^ 2 ≤
    (Real.sqrt A + Real.sqrt B) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))

/-- Uniform supremum norm $\sup_{t \in [0, T]} |f(t)|$ on $[0, T]$. -/
def supNormIcc (T : ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun t ↦ |f t|) '' Set.Icc 0 T)

theorem supNormIcc_def (T : ℝ) (f : ℝ → ℝ) :
    supNormIcc T f = sSup ((fun t ↦ |f t|) '' Set.Icc 0 T) := by rfl

theorem supNormIcc_nonneg (T : ℝ) (f : ℝ → ℝ) : 0 ≤ supNormIcc T f :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

theorem abs_le_supNormIcc {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |f t| ≤ supNormIcc T f :=
  le_csSup (isCompact_Icc.bddAbove_image hf.abs) (Set.mem_image_of_mem (fun s ↦ |f s|) ht)

private def chBound (m U G : ℝ) : ℝ := max ((max |log10 m| |log10 U| + G) / (m * Real.log 10)) 0

private def chLip (m U G : ℝ) : ℝ :=
  max (1 / (m * Real.log 10) ^ 2 + (max |log10 m| |log10 U| + G) / (m ^ 2 * Real.log 10)) 0

private lemma abs_log10_le_max {m U x : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hxU : x ≤ U) :
    |log10 x| ≤ max |log10 m| |log10 U| := by
  have h1 := strictMonoOn_log10.monotoneOn hm (hm.trans_le hmx) hmx
  have h2 := strictMonoOn_log10.monotoneOn (hm.trans_le hmx) ((hm.trans_le hmx).trans_le hxU) hxU
  rcases le_or_gt 0 (log10 x) with h0 | h0
  · rw [abs_of_nonneg h0]; exact (h2.trans (le_abs_self _)).trans (le_max_right _ _)
  · rw [abs_of_neg h0]; exact ((neg_le_neg h1).trans (neg_le_abs _)).trans (le_max_left _ _)

private lemma misfit_channel_bound {m U G x g : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hxU : x ≤ U)
    (hg : |log10 g| ≤ G) :
    |1 / (x * Real.log 10) * (log10 x - log10 g)| ≤ chBound m U G := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl := (abs_sub (log10 x) (log10 g)).trans (add_le_add (abs_log10_le_max hm hmx hxU) hg)
  have hd := one_div_le_one_div_of_le (mul_pos hm hlog10) (mul_le_mul_of_nonneg_right hmx hlog10.le)
  refine le_trans ?_ (le_max_left _ 0)
  rw [abs_mul, abs_of_pos (one_div_pos.2 (mul_pos (hm.trans_le hmx) hlog10)),
    show (max |log10 m| |log10 U| + G) / (m * Real.log 10) =
      1 / (m * Real.log 10) * (max |log10 m| |log10 U| + G) by ring]
  exact mul_le_mul hd hl (abs_nonneg _) (one_div_nonneg.2 (mul_pos hm hlog10).le)

private lemma misfit_channel_lip {m U G x y g : ℝ} (hm : 0 < m) (hmx : m ≤ x)
    (hmy : m ≤ y) (hyU : y ≤ U) (hg : |log10 g| ≤ G) :
    |1 / (x * Real.log 10) * (log10 x - log10 g) -
        1 / (y * Real.log 10) * (log10 y - log10 g)| ≤ chLip m U G * |x - y| := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hx : 0 < x := hm.trans_le hmx; have hy : 0 < y := hm.trans_le hmy
  have hm_log : 0 < m * Real.log 10 := mul_pos hm hlog10
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ 0) (abs_nonneg _))
  rw [show 1 / (x * Real.log 10) * (log10 x - log10 g) -
        1 / (y * Real.log 10) * (log10 y - log10 g) =
      (log10 x - log10 y) / (x * Real.log 10) +
        (log10 y - log10 g) * (y - x) / (x * y * Real.log 10) by
    field_simp [hx.ne', hy.ne', hlog10.ne']; ring]
  have ht1 : |(log10 x - log10 y) / (x * Real.log 10)| ≤ 1 / (m * Real.log 10) ^ 2 * |x - y| := by
    rw [abs_div, abs_of_pos (mul_pos hx hlog10)]
    exact (div_le_div₀ (div_nonneg (abs_nonneg _) hm_log.le) (abs_log10_sub_le hm hmx hmy) hm_log
      (mul_le_mul_of_nonneg_right hmx hlog10.le)).trans_eq (by field_simp [hm_log.ne'])
  have ht2 : |(log10 y - log10 g) * (y - x) / (x * y * Real.log 10)| ≤
      (max |log10 m| |log10 U| + G) / (m ^ 2 * Real.log 10) * |x - y| := by
    have hl := (abs_sub (log10 y) (log10 g)).trans (add_le_add (abs_log10_le_max hm hmy hyU) hg)
    rw [abs_div, abs_mul, abs_sub_comm y x, abs_of_pos (mul_pos (mul_pos hx hy) hlog10)]
    exact (div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hl) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hl (abs_nonneg _)) (mul_pos (pow_pos hm 2) hlog10)
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul hmx hmy hm.le hx.le) hlog10.le))
      |>.trans_eq (by ring)
  linarith [abs_add_le ((log10 x - log10 y) / (x * Real.log 10))
    ((log10 y - log10 g) * (y - x) / (x * y * Real.log 10))]

private lemma backward_gronwall_sub {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {g F : ℝ → StateVec} {a : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (hF : ContinuousOn F (Set.Icc 0 T)) (ha : ContinuousOn a (Set.Icc 0 T))
    (ha_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ a s) (hint : ∀ t ∈ Set.Icc 0 T, g t = -∫ s in t..T, F s)
    (hpt : ∀ s ∈ Set.Icc 0 T, ‖F s‖ ≤ a s + L * ‖g s‖) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖g t‖ ≤ (∫ s in (0 : ℝ)..T, a s) * Real.exp (L * T) := by
  let φ : ℝ → ℝ := fun r ↦ ‖g (T - r)‖
  have hmaps : Set.MapsTo (fun r ↦ T - r) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun r hr ↦ ⟨sub_nonneg.2 hr.2, sub_le_self T hr.1⟩
  have hrev_c : ContinuousOn (fun r ↦ T - r) (Set.Icc 0 T) :=
    ((continuous_const (y := T)).sub continuous_id).continuousOn
  have hφ_c : ContinuousOn φ (Set.Icc 0 T) := (hg.comp hrev_c hmaps).norm
  have hF_rev : ContinuousOn (fun s ↦ F (T - s)) (Set.Icc 0 T) := hF.comp hrev_c hmaps
  have ha_rev : ContinuousOn (fun s ↦ a (T - s)) (Set.Icc 0 T) := ha.comp hrev_c hmaps
  let A := ∫ s in (0 : ℝ)..T, a s
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hT ha_nn
  have hφ_le : ∀ r ∈ Set.Icc 0 T, φ r ≤ A + L * ∫ s in (0 : ℝ)..r, φ s := fun r hr ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left F T (a := 0) (b := r)
    rw [sub_zero] at hcomp
    have hsub : Set.Icc 0 r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
    have hiF : IntervalIntegrable (fun s ↦ ‖F (T - s)‖) volume 0 r :=
      (hF_rev.norm.mono hsub).intervalIntegrable_of_Icc hr.1
    have hia : IntervalIntegrable (fun s ↦ a (T - s)) volume 0 r :=
      (ha_rev.mono hsub).intervalIntegrable_of_Icc hr.1
    have hiφ : IntervalIntegrable φ volume 0 r := (hφ_c.mono hsub).intervalIntegrable_of_Icc hr.1
    have ha_mono : (∫ s in (0 : ℝ)..r, a (T - s)) ≤ A := by
      have hc := intervalIntegral.integral_comp_sub_left a T (a := 0) (b := r); rw [sub_zero] at hc
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((ha.mono (Set.Icc_subset_Icc_right (sub_le_self T hr.1))).intervalIntegrable_of_Icc
          (μ := volume) (sub_nonneg.2 hr.2))
        ((ha.mono (Set.Icc_subset_Icc_left (sub_nonneg.2 hr.2))).intervalIntegrable_of_Icc
          (μ := volume) (sub_le_self T hr.1))
      have := intervalIntegral.integral_nonneg (μ := volume) (sub_nonneg.2 hr.2)
        fun x hx ↦ ha_nn x ⟨hx.1, hx.2.trans (sub_le_self T hr.1)⟩
      dsimp only [A]; linarith
    calc φ r = ‖∫ s in (0 : ℝ)..r, F (T - s)‖ := by
          dsimp only [φ]; rw [hint (T - r) (hmaps hr), ← hcomp, norm_neg]
      _ ≤ ∫ s in (0 : ℝ)..r, ‖F (T - s)‖ := intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, (a (T - s) + L * φ s) :=
          intervalIntegral.integral_mono_on hr.1 hiF (hia.add (hiφ.const_mul L))
            fun s hs ↦ hpt (T - s) (hmaps (hsub hs))
      _ ≤ A + L * ∫ s in (0 : ℝ)..r, φ s := by
          rw [intervalIntegral.integral_add hia (hiφ.const_mul L),
            intervalIntegral.integral_const_mul]; exact add_le_add ha_mono le_rfl
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_c hL hφ_le (T - t) (hmaps ht)
  rw [sub_zero] at hgron
  simpa [φ, A, sub_sub_cancel] using hgron.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmaps ht).2 hL)) hA_nn)

/-- Control-independent uniform upper bound on $\|\lambda(t)\|$ for controls in $[0, 11]$. -/
def adjointBoundConst (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) : ℝ :=
  let T₀ := max T 0; let M := hivStateBound P u₀ T₀
  let B₁ := chBound (u₀ 0 * Real.exp (-(P.β₁ * M + P.μ) * T₀)) (2 * M)
    (supNormIcc T fun s ↦ log10 (g₁ s))
  let B₂ := chBound (u₀ 2 * Real.exp (-(P.β₂ * M + P.c) * T₀)) M
    (supNormIcc T fun s ↦ log10 (g₂ s))
  (T₀ * (2 * B₁ * supNormIcc T z₁ + B₂ * supNormIcc T z₂)) *
    Real.exp (hivAdjointLipConst P (supNormIcc T d) 11 M * T₀) + 1

theorem adjointBoundConst_pos (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    0 < adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T := by
  have := supNormIcc_nonneg T z₁; have := supNormIcc_nonneg T z₂
  dsimp only [adjointBoundConst, chBound]; positivity

/-- Uniform Grönwall bound on `adjointTrajectory` across $[0, 11]$-valued continuous controls. -/
theorem norm_adjointTrajectory_le_boundConst (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) (hE : ContinuousOn E (Set.Icc 0 T))
    (hE_mem : ∀ s ∈ Set.Icc 0 T, E s ∈ Set.Icc (0 : ℝ) 11) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖adjointTrajectory P d E g₁ g₂ z₁ z₂ (forwardTrajectory P d E u₀ T) T t‖ ≤
      adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T := by
  have hE_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E s := fun s hs ↦ (hE_mem s hs).1
  let u := forwardTrajectory P d E u₀ T; let M := hivStateBound P u₀ T
  let m₁ := u₀ 0 * Real.exp (-(P.β₁ * M + P.μ) * T)
  let m₂ := u₀ 2 * Real.exp (-(P.β₂ * M + P.c) * T)
  have hu₀_iff := (isAdmissibleInitState_iff u₀).1 hu₀
  have hm₁ : 0 < m₁ := mul_pos hu₀_iff.1 (Real.exp_pos _)
  have hm₂ : 0 < m₂ := mul_pos hu₀_iff.2.2 (Real.exp_pos _)
  let B₁ := chBound m₁ (2 * M) (supNormIcc T fun s ↦ log10 (g₁ s))
  let B₂ := chBound m₂ M (supNormIcc T fun s ↦ log10 (g₂ s))
  let srcMax := 2 * B₁ * supNormIcc T z₁ + B₂ * supNormIcc T z₂
  have hsrc_nn : 0 ≤ srcMax := by
    have := supNormIcc_nonneg T z₁; have := supNormIcc_nonneg T z₂
    dsimp only [srcMax, B₁, B₂, chBound]; positivity
  have hsrc : ∀ s ∈ Set.Icc 0 T, ‖hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s 0‖ ≤ srcMax :=
    fun s hs ↦ by
      have huM := norm_forwardTrajectory_le_of_nonneg P hT hd hE hE_nn hu₀ hs
      have hu01_up : u s 0 + u s 1 ≤ 2 * M := by
        linarith [(le_abs_self _).trans ((coord_le_norm (u s) 0).trans huM),
          (le_abs_self _).trans ((coord_le_norm (u s) 1).trans huM)]
      have hc1 := abs_mul_le (misfit_channel_bound hm₁
        (forwardTrajectory_tcell_sum_lower_bound P hT hd hE hE_nn hu₀ hs) hu01_up
        (abs_le_supNormIcc hg₁.continuousOn_log10 hs)) (abs_le_supNormIcc hz₁ hs) (le_max_right _ 0)
      have hc2 := abs_mul_le (misfit_channel_bound hm₂
        (forwardTrajectory_two_lower_bound P hT hd hE hE_nn hu₀ hs)
        ((le_abs_self _).trans ((coord_le_norm (u s) 2).trans huM))
        (abs_le_supNormIcc hg₂.continuousOn_log10 hs)) (abs_le_supNormIcc hz₂ hs) (le_max_right _ 0)
      have hsum := norm_le_sum_abs (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s 0)
      simp only [hivAdjointVectorField_zero, hivAdjointVectorField_one, hivAdjointVectorField_two,
        PiLp.zero_apply, zero_mul, mul_zero, sub_self, add_zero, zero_add, neg_zero] at hsum
      dsimp only [srcMax, B₁, B₂]; linarith
  exact (norm_adjointTrajectory_le P hT hd.1 (fun s hs ↦ abs_le_supNormIcc hd.1 hs) hE
    (fun s hs ↦ by rw [abs_of_nonneg (hE_nn s hs)]; exact (hE_mem s hs).2) hg₁ hg₂ hz₁ hz₂
    (continuousOn_forwardTrajectory P d E u₀ T)
    (fun s hs ↦ norm_forwardTrajectory_le_of_nonneg P hT hd hE hE_nn hu₀ hs)
    (fun s hs ↦ forwardTrajectory_tcell_sum_pos P hT hd hE hE_nn hu₀ hs)
    (fun s hs ↦ forwardTrajectory_two_pos P hT hd hE hE_nn hu₀ hs) hsrc_nn hsrc ht).trans
    (by dsimp only [adjointBoundConst]; rw [max_eq_left hT]; linarith)

/-- Explicit $L^2$-to-$L^\infty$ Lipschitz constant for `adjointTrajectory` on $[0, 11]$. -/
def adjointL2LipConst (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) : ℝ :=
  let T₀ := max T 0; let M := hivStateBound P u₀ T₀
  let Λ := adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T
  let K₁ := chLip (u₀ 0 * Real.exp (-(P.β₁ * M + P.μ) * T₀)) (2 * M)
    (supNormIcc T fun s ↦ log10 (g₁ s))
  let K₂ := chLip (u₀ 2 * Real.exp (-(P.β₂ * M + P.c) * T₀)) M
    (supNormIcc T fun s ↦ log10 (g₂ s))
  let Cu := (4 * |P.β₁| + 2 * |P.β₂|) * Λ + 4 * K₁ * supNormIcc T z₁ + K₂ * supNormIcc T z₂
  let dMax := supNormIcc T d
  (T₀ * Cu * forwardL2LipConst P dMax u₀ T + dMax * Λ * Real.sqrt T₀) *
    Real.exp (hivAdjointLipConst P dMax 11 M * T₀) + 1

theorem adjointL2LipConst_pos (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    0 < adjointL2LipConst P d g₁ g₂ z₁ z₂ u₀ T := by
  have := supNormIcc_nonneg T z₁; have := supNormIcc_nonneg T z₂; have := supNormIcc_nonneg T d
  have := adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T
  have := forwardL2LipConst_pos P (supNormIcc T d) u₀ T
  dsimp only [adjointL2LipConst, chLip]; positivity

/-- Uniform $L^2$-to-$L^\infty$ Lipschitz bound on `adjointTrajectory` across $[0, 11]$-valued
controls. -/
theorem norm_adjointTrajectory_sub_le_l2 (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (hE₁ : ContinuousOn E₁ (Set.Icc 0 T)) (hE₁_mem : ∀ s ∈ Set.Icc 0 T, E₁ s ∈ Set.Icc (0 : ℝ) 11)
    (hE₂ : ContinuousOn E₂ (Set.Icc 0 T)) (hE₂_mem : ∀ s ∈ Set.Icc 0 T, E₂ s ∈ Set.Icc (0 : ℝ) 11)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖adjointTrajectory P d E₁ g₁ g₂ z₁ z₂ (forwardTrajectory P d E₁ u₀ T) T t -
        adjointTrajectory P d E₂ g₁ g₂ z₁ z₂ (forwardTrajectory P d E₂ u₀ T) T t‖ ≤
      adjointL2LipConst P d g₁ g₂ z₁ z₂ u₀ T *
        Real.sqrt (∫ s in (0 : ℝ)..T, (E₁ s - E₂ s) ^ 2) := by
  have hE₁_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E₁ s := fun s hs ↦ (hE₁_mem s hs).1
  have hE₂_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E₂ s := fun s hs ↦ (hE₂_mem s hs).1
  let u₁ := forwardTrajectory P d E₁ u₀ T; let u₂ := forwardTrajectory P d E₂ u₀ T
  let lam₁ := adjointTrajectory P d E₁ g₁ g₂ z₁ z₂ u₁ T
  let lam₂ := adjointTrajectory P d E₂ g₁ g₂ z₁ z₂ u₂ T
  let M := hivStateBound P u₀ T; let dMax := supNormIcc T d
  let Λ := adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T
  have hΛ_pos := adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T
  have hdMax_nn := supNormIcc_nonneg T d
  let m₁ := u₀ 0 * Real.exp (-(P.β₁ * M + P.μ) * T)
  let m₂ := u₀ 2 * Real.exp (-(P.β₂ * M + P.c) * T)
  have hu₀_iff := (isAdmissibleInitState_iff u₀).1 hu₀
  have hm₁ : 0 < m₁ := mul_pos hu₀_iff.1 (Real.exp_pos _)
  have hm₂ : 0 < m₂ := mul_pos hu₀_iff.2.2 (Real.exp_pos _)
  let K₁ := chLip m₁ (2 * M) (supNormIcc T fun s ↦ log10 (g₁ s))
  let K₂ := chLip m₂ M (supNormIcc T fun s ↦ log10 (g₂ s))
  let Cu := (4 * |P.β₁| + 2 * |P.β₂|) * Λ + 4 * K₁ * supNormIcc T z₁ + K₂ * supNormIcc T z₂
  have hCu_nn : 0 ≤ Cu := by
    have := supNormIcc_nonneg T z₁; have := supNormIcc_nonneg T z₂
    dsimp only [Cu, K₁, K₂, chLip]; positivity
  have hu₁_c := continuousOn_forwardTrajectory P d E₁ u₀ T
  have hu₂_c := continuousOn_forwardTrajectory P d E₂ u₀ T
  have hu₁_01 : ∀ s ∈ Set.Icc 0 T, 0 < u₁ s 0 + u₁ s 1 :=
    fun _ hs ↦ forwardTrajectory_tcell_sum_pos P hT hd hE₁ hE₁_nn hu₀ hs
  have hu₁_2 : ∀ s ∈ Set.Icc 0 T, 0 < u₁ s 2 :=
    fun _ hs ↦ forwardTrajectory_two_pos P hT hd hE₁ hE₁_nn hu₀ hs
  have hu₂_01 : ∀ s ∈ Set.Icc 0 T, 0 < u₂ s 0 + u₂ s 1 :=
    fun _ hs ↦ forwardTrajectory_tcell_sum_pos P hT hd hE₂ hE₂_nn hu₀ hs
  have hu₂_2 : ∀ s ∈ Set.Icc 0 T, 0 < u₂ s 2 :=
    fun _ hs ↦ forwardTrajectory_two_pos P hT hd hE₂ hE₂_nn hu₀ hs
  have hsol₁ := isAdjointSolution_adjointTrajectory P hT hd.1 hE₁ hg₁ hg₂ hz₁ hz₂ hu₁_c hu₁_01 hu₁_2
  have hsol₂ := isAdjointSolution_adjointTrajectory P hT hd.1 hE₂ hg₁ hg₂ hz₁ hz₂ hu₂_c hu₂_01 hu₂_2
  have hF₁_c := continuousOn_hivAdjointVectorField_along P hd.1 hE₁ hg₁ hg₂ hz₁ hz₂ hu₁_c hu₁_01
    hu₁_2 hsol₁.continuousOn
  have hF₂_c := continuousOn_hivAdjointVectorField_along P hd.1 hE₂ hg₁ hg₂ hz₁ hz₂ hu₂_c hu₂_01
    hu₂_2 hsol₂.continuousOn
  let a : ℝ → ℝ := fun s ↦ Cu * ‖u₁ s - u₂ s‖ + dMax * Λ * |E₁ s - E₂ s|
  have ha_c : ContinuousOn a (Set.Icc 0 T) :=
    (continuousOn_const.mul (hu₁_c.sub hu₂_c).norm).add (continuousOn_const.mul (hE₁.sub hE₂).abs)
  have hint_diff : ∀ r ∈ Set.Icc 0 T, lam₁ r - lam₂ r =
      -∫ s in r..T, (hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s (lam₁ s) -
        hivAdjointVectorField P d E₂ g₁ g₂ z₁ z₂ u₂ s (lam₂ s)) := fun r hr ↦ by
    have hsub : Set.Icc r T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left hr.1
    change adjointTrajectory P d E₁ g₁ g₂ z₁ z₂ u₁ T r -
      adjointTrajectory P d E₂ g₁ g₂ z₁ z₂ u₂ T r = _
    rw [hsol₁.eq_neg_integral hd.1 hE₁ hg₁ hg₂ hz₁ hz₂ hu₁_c hu₁_01 hu₁_2 hr,
      hsol₂.eq_neg_integral hd.1 hE₂ hg₁ hg₂ hz₁ hz₂ hu₂_c hu₂_01 hu₂_2 hr,
      intervalIntegral.integral_sub ((hF₁_c.mono hsub).intervalIntegrable_of_Icc hr.2)
        ((hF₂_c.mono hsub).intervalIntegrable_of_Icc hr.2)]; abel
  have hpt : ∀ s ∈ Set.Icc 0 T,
      ‖hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s (lam₁ s) -
          hivAdjointVectorField P d E₂ g₁ g₂ z₁ z₂ u₂ s (lam₂ s)‖ ≤
        a s + hivAdjointLipConst P dMax 11 M * ‖lam₁ s - lam₂ s‖ := fun s hs ↦ by
    let x := lam₂ s
    have hE₁_abs : |E₁ s| ≤ 11 := by rw [abs_of_nonneg (hE₁_nn s hs)]; exact (hE₁_mem s hs).2
    have hp1 := norm_hivAdjointVectorField_sub_le (g₁ := g₁) (g₂ := g₂) (z₁ := z₁) (z₂ := z₂) P
      (abs_le_supNormIcc hd.1 hs) hE₁_abs
      (norm_forwardTrajectory_le_of_nonneg P hT hd hE₁ hE₁_nn hu₀ hs) (lam₁ s) x
    have hx (i : Fin 3) : |x i| ≤ Λ := (coord_le_norm x i).trans
      (norm_adjointTrajectory_le_boundConst P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₂ hE₂_mem hs)
    have hdu (i : Fin 3) : |u₁ s i - u₂ s i| ≤ ‖u₁ s - u₂ s‖ := coord_le_norm (u₁ s - u₂ s) i
    have hdu01 : |(u₁ s 0 + u₁ s 1) - (u₂ s 0 + u₂ s 1)| ≤ 2 * ‖u₁ s - u₂ s‖ := by
      rw [show (u₁ s 0 + u₁ s 1) - (u₂ s 0 + u₂ s 1) = (u₁ s 0 - u₂ s 0) + (u₁ s 1 - u₂ s 1) by
        ring]
      linarith [abs_add_le (u₁ s 0 - u₂ s 0) (u₁ s 1 - u₂ s 1), hdu 0, hdu 1]
    have hu₂M := norm_forwardTrajectory_le_of_nonneg P hT hd hE₂ hE₂_nn hu₀ hs
    have hu₂_up01 : u₂ s 0 + u₂ s 1 ≤ 2 * M := by
      linarith [(le_abs_self _).trans ((coord_le_norm (u₂ s) 0).trans hu₂M),
        (le_abs_self _).trans ((coord_le_norm (u₂ s) 1).trans hu₂M)]
    let δ₁ := (1 / ((u₁ s 0 + u₁ s 1) * Real.log 10) * (log10 (u₁ s 0 + u₁ s 1) - log10 (g₁ s)) -
      1 / ((u₂ s 0 + u₂ s 1) * Real.log 10) * (log10 (u₂ s 0 + u₂ s 1) - log10 (g₁ s))) * z₁ s
    let δ₂ := (1 / (u₁ s 2 * Real.log 10) * (log10 (u₁ s 2) - log10 (g₂ s)) -
      1 / (u₂ s 2 * Real.log 10) * (log10 (u₂ s 2) - log10 (g₂ s))) * z₂ s
    have hch1 : |δ₁| ≤ (2 * K₁ * supNormIcc T z₁) * ‖u₁ s - u₂ s‖ :=
      (abs_mul_le ((misfit_channel_lip hm₁
        (forwardTrajectory_tcell_sum_lower_bound P hT hd hE₁ hE₁_nn hu₀ hs)
        (forwardTrajectory_tcell_sum_lower_bound P hT hd hE₂ hE₂_nn hu₀ hs) hu₂_up01
        (abs_le_supNormIcc hg₁.continuousOn_log10 hs)).trans
        (mul_le_mul_of_nonneg_left hdu01 (le_max_right _ 0))) (abs_le_supNormIcc hz₁ hs)
        (mul_nonneg (le_max_right _ 0) (by positivity))).trans_eq (by dsimp only [K₁]; ring)
    have hch2 : |δ₂| ≤ (K₂ * supNormIcc T z₂) * ‖u₁ s - u₂ s‖ :=
      (abs_mul_le ((misfit_channel_lip hm₂
        (forwardTrajectory_two_lower_bound P hT hd hE₁ hE₁_nn hu₀ hs)
        (forwardTrajectory_two_lower_bound P hT hd hE₂ hE₂_nn hu₀ hs)
        ((le_abs_self _).trans ((coord_le_norm (u₂ s) 2).trans hu₂M))
        (abs_le_supNormIcc hg₂.continuousOn_log10 hs)).trans
        (mul_le_mul_of_nonneg_left (hdu 2) (le_max_right _ 0))) (abs_le_supNormIcc hz₂ hs)
        (mul_nonneg (le_max_right _ 0) (norm_nonneg _))).trans_eq (by dsimp only [K₂]; ring)
    let Lx := x 0 * P.β₁ - x 1 * P.β₁ + P.β₂ * x 2
    have hLx : |Lx| ≤ (2 * |P.β₁| + |P.β₂|) * Λ := by
      have ha0 := (abs_mul_le (hx 0) le_rfl hΛ_pos.le).trans_eq (mul_comm Λ |P.β₁|)
      have ha1 := (abs_mul_le (hx 1) le_rfl hΛ_pos.le).trans_eq (mul_comm Λ |P.β₁|)
      have ha2 := abs_mul_le (le_rfl : |P.β₂| ≤ |P.β₂|) (hx 2) (abs_nonneg P.β₂)
      dsimp only [Lx]
      linarith [abs_add_le (x 0 * P.β₁ - x 1 * P.β₁) (P.β₂ * x 2),
        abs_sub (x 0 * P.β₁) (x 1 * P.β₁)]
    let diff2 := hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s x -
      hivAdjointVectorField P d E₂ g₁ g₂ z₁ z₂ u₂ s x
    have hc0 : |diff2 0| ≤
        ((2 * |P.β₁| + |P.β₂|) * Λ + 2 * K₁ * supNormIcc T z₁) * ‖u₁ s - u₂ s‖ := by
      rw [show diff2 0 = Lx * (u₁ s 2 - u₂ s 2) + δ₁ by simp [diff2, Lx, δ₁, PiLp.sub_apply]; ring]
      linarith [abs_add_le (Lx * (u₁ s 2 - u₂ s 2)) δ₁,
        abs_mul_le hLx (hdu 2) (by positivity)]
    have hc1 : |diff2 1| ≤
        dMax * Λ * |E₁ s - E₂ s| + (2 * K₁ * supNormIcc T z₁) * ‖u₁ s - u₂ s‖ := by
      rw [show diff2 1 = d s * x 1 * (E₁ s - E₂ s) + δ₁ by
        simp [diff2, δ₁, PiLp.sub_apply]; ring]
      linarith [abs_add_le (d s * x 1 * (E₁ s - E₂ s)) δ₁,
        abs_mul_le (abs_mul_le (abs_le_supNormIcc hd.1 hs) (hx 1) hdMax_nn)
          (le_rfl : |E₁ s - E₂ s| ≤ |E₁ s - E₂ s|) (mul_nonneg hdMax_nn hΛ_pos.le)]
    have hc2 : |diff2 2| ≤
        ((2 * |P.β₁| + |P.β₂|) * Λ + K₂ * supNormIcc T z₂) * ‖u₁ s - u₂ s‖ := by
      rw [show diff2 2 = Lx * (u₁ s 0 - u₂ s 0) + δ₂ by simp [diff2, Lx, δ₂, PiLp.sub_apply]; ring]
      linarith [abs_add_le (Lx * (u₁ s 0 - u₂ s 0)) δ₂,
        abs_mul_le hLx (hdu 0) (by positivity)]
    have hp2 : ‖diff2‖ ≤ a s := by have := norm_le_sum_abs diff2; dsimp only [a, Cu]; linarith
    have htri : ‖hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s (lam₁ s) -
          hivAdjointVectorField P d E₂ g₁ g₂ z₁ z₂ u₂ s (lam₂ s)‖ ≤
        ‖hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s (lam₁ s) -
          hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s x‖ + ‖diff2‖ := by
      simpa [diff2, x, sub_add_sub_cancel] using
        norm_add_le (hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s (lam₁ s) -
          hivAdjointVectorField P d E₁ g₁ g₂ z₁ z₂ u₁ s x) diff2
    linarith
  have hgron := backward_gronwall_sub hT (hivAdjointLipConst_pos P dMax 11 M).le
    (hsol₁.continuousOn.sub hsol₂.continuousOn) (hF₁_c.sub hF₂_c) ha_c
    (fun s _ ↦ by dsimp only [a]; positivity) hint_diff hpt ht
  let N_E := Real.sqrt (∫ s in (0 : ℝ)..T, (E₁ s - E₂ s) ^ 2)
  have hNE_nn : 0 ≤ N_E := Real.sqrt_nonneg _
  have hd_le : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax := fun s hs ↦
    (le_abs_self _).trans (abs_le_supNormIcc hd.1 hs)
  have hi_abs : IntervalIntegrable (fun s ↦ |E₁ s - E₂ s|) volume 0 T :=
    (hE₁.sub hE₂).abs.intervalIntegrable_of_Icc hT
  have hint_a : (∫ s in (0 : ℝ)..T, a s) ≤
      (T * Cu * forwardL2LipConst P dMax u₀ T + dMax * Λ * Real.sqrt T) * N_E := by
    have ha_le : ∀ s ∈ Set.Icc 0 T,
        a s ≤ Cu * forwardL2LipConst P dMax u₀ T * N_E + dMax * Λ * |E₁ s - E₂ s| := fun s hs ↦ by
      have hm := mul_le_mul_of_nonneg_left
        (norm_forwardTrajectory_sub_le_l2 P hT hd hd_le hE₁ hE₁_mem hE₂ hE₂_mem hu₀ hs) hCu_nn
      dsimp only [a, u₁, u₂, N_E] at hm ⊢; linarith
    have hmono := intervalIntegral.integral_mono_on hT (ha_c.intervalIntegrable_of_Icc hT)
      ((intervalIntegrable_const (μ := volume)).add (hi_abs.const_mul (dMax * Λ))) ha_le
    rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
      (hi_abs.const_mul (dMax * Λ)), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hcs := mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_mul_sqrt_sq hT (hE₁.sub hE₂))
      (mul_nonneg hdMax_nn hΛ_pos.le)
    simp only [Pi.sub_apply] at hcs; dsimp only [dMax, Λ, N_E] at hmono hcs ⊢; linarith
  exact (hgron.trans (mul_le_mul_of_nonneg_right hint_a (Real.exp_pos _).le)).trans
    (by dsimp only [adjointL2LipConst]; rw [max_eq_left hT]; nlinarith)

/-- Explicit positive bound constant $N_1 > 0$ for $\|F'(E)\|_{L^2}$ on $V_1(E^*)$. -/
def misfitGradBoundConst (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) : ℝ :=
  Real.sqrt (max T 0) *
    (supNormIcc T d * adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T * hivStateBound P u₀ (max T 0)) + 1

theorem misfitGradBoundConst_pos (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    0 < misfitGradBoundConst P d g₁ g₂ z₁ z₂ u₀ T := by
  have := supNormIcc_nonneg T d; have := adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T
  have := hivStateBound_pos P u₀ (le_max_right T 0); dsimp only [misfitGradBoundConst]; positivity

/-- Explicit positive $L^2$-Lipschitz constant $N_2 > 0$ for $F'(E)$ on $V_1(E^*)$. -/
def misfitGradLipConst (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) : ℝ :=
  let dMax := supNormIcc T d
  Real.sqrt (max T 0) *
    (dMax * hivStateBound P u₀ (max T 0) * adjointL2LipConst P d g₁ g₂ z₁ z₂ u₀ T +
      dMax * adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T * forwardL2LipConst P dMax u₀ T) + 1

theorem misfitGradLipConst_pos (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    0 < misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T := by
  have := supNormIcc_nonneg T d; have := hivStateBound_pos P u₀ (le_max_right T 0)
  have := adjointL2LipConst_pos P d g₁ g₂ z₁ z₂ u₀ T
  have := adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T
  have := forwardL2LipConst_pos P (supNormIcc T d) u₀ T
  dsimp only [misfitGradLipConst]; positivity

/-- Explicit positive $L^2$-Lipschitz constant $D = |\gamma| + N_2 > 0$ for $J'(E)$ on
$V_1(E^*)$. -/
def tikhonovGradLipConst (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T γ : ℝ) : ℝ :=
  |γ| + misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T

theorem tikhonovGradLipConst_def (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec)
    (T γ : ℝ) : tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ =
      |γ| + misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T := by rfl

theorem tikhonovGradLipConst_pos (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec)
    (T γ : ℝ) : 0 < tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ :=
  add_pos_of_nonneg_of_pos (abs_nonneg γ) (misfitGradLipConst_pos P d g₁ g₂ z₁ z₂ u₀ T)

theorem tikhonovGradLipConst_of_nonneg (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec)
    (T : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ =
      γ + misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T := by
  rw [tikhonovGradLipConst_def, abs_of_nonneg hγ]

/-- Proof of the first estimate in `\label{6.21}`: $\|F'(E)\|_{L^2([0, T])} \le N_1$ for all
$E \in V_1(E^*)$. -/
theorem l2_norm_misfitGradient_le (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T)
    {d g₁ g₂ z₁ z₂ EStar E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (hEStar : ∀ t ∈ Set.Icc 0 T, EStar t ∈ Set.Icc (1 : ℝ) 10)
    (hE : E ∈ supNeighborhood T 1 EStar) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E t) ^ 2) ≤
      misfitGradBoundConst P d g₁ g₂ z₁ z₂ u₀ T := by
  have hE_Icc : ∀ s ∈ Set.Icc 0 T, E s ∈ Set.Icc (0 : ℝ) 11 := fun s hs ↦
    Set.Ioo_subset_Icc_self (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE hs)
  have hE_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E s := fun s hs ↦ (hE_Icc s hs).1
  let B := supNormIcc T d * adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T * hivStateBound P u₀ T
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (supNormIcc_nonneg T d)
    (adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T).le) (hivStateBound_pos P u₀ hT).le
  exact (l2_norm_le_of_abs_le hT hB_nn
    (continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE.1 hE_nn) fun t ht ↦
      abs_mul_le (abs_mul_le (abs_le_supNormIcc hd.1 ht) ((coord_le_norm _ 1).trans
        (norm_adjointTrajectory_le_boundConst P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE.1 hE_Icc ht))
        (supNormIcc_nonneg T d)) ((coord_le_norm _ 1).trans
        (norm_forwardTrajectory_le_of_nonneg P hT hd hE.1 hE_nn hu₀ ht))
        (mul_nonneg (supNormIcc_nonneg T d) (adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T).le)).trans
    (by dsimp only [misfitGradBoundConst, B]; rw [max_eq_left hT]; linarith)

/-- Proof of the second estimate in `\label{6.21}`:
$\|F'(E_1) - F'(E_2)\|_{L^2} \le N_2 \|E_1 - E_2\|_{L^2}$ for all $E_1, E_2 \in V_1(E^*)$. -/
theorem l2_norm_misfitGradient_sub_le (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ EStar E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (hEStar : ∀ t ∈ Set.Icc 0 T, EStar t ∈ Set.Icc (1 : ℝ) 10)
    (hE₁ : E₁ ∈ supNeighborhood T 1 EStar) (hE₂ : E₂ ∈ supNeighborhood T 1 EStar) :
    Real.sqrt (∫ t in (0 : ℝ)..T,
        (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
          misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t) ^ 2) ≤
      misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T *
        Real.sqrt (∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2) := by
  have hE₁_Icc : ∀ s ∈ Set.Icc 0 T, E₁ s ∈ Set.Icc (0 : ℝ) 11 := fun s hs ↦
    Set.Ioo_subset_Icc_self (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE₁ hs)
  have hE₂_Icc : ∀ s ∈ Set.Icc 0 T, E₂ s ∈ Set.Icc (0 : ℝ) 11 := fun s hs ↦
    Set.Ioo_subset_Icc_self (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE₂ hs)
  let dMax := supNormIcc T d
  let K := dMax * hivStateBound P u₀ T * adjointL2LipConst P d g₁ g₂ z₁ z₂ u₀ T +
    dMax * adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T * forwardL2LipConst P dMax u₀ T
  let N_E := Real.sqrt (∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2)
  have hNE_nn : 0 ≤ N_E := Real.sqrt_nonneg _; have hdMax_nn := supNormIcc_nonneg T d
  have hK_nn : 0 ≤ K := by
    have := (hivStateBound_pos P u₀ hT).le; have := (adjointL2LipConst_pos P d g₁ g₂ z₁ z₂ u₀ T).le
    have := (adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T).le
    have := (forwardL2LipConst_pos P dMax u₀ T).le; dsimp only [K]; positivity
  have hG₁ := continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₁.1
    fun s hs ↦ (hE₁_Icc s hs).1
  have hG₂ := continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₂.1
    fun s hs ↦ (hE₂_Icc s hs).1
  exact (l2_norm_le_of_abs_le hT (mul_nonneg hK_nn hNE_nn) (hG₁.sub hG₂) fun t ht ↦ by
    let u₁ := forwardTrajectory P d E₁ u₀ T; let u₂ := forwardTrajectory P d E₂ u₀ T
    let lam₁ := adjointTrajectory P d E₁ g₁ g₂ z₁ z₂ u₁ T
    let lam₂ := adjointTrajectory P d E₂ g₁ g₂ z₁ z₂ u₂ T
    have hp1 : |d t * (lam₁ t 1 - lam₂ t 1) * u₁ t 1| ≤
        dMax * hivStateBound P u₀ T * adjointL2LipConst P d g₁ g₂ z₁ z₂ u₀ T * N_E :=
      (abs_mul_le (abs_mul_le (abs_le_supNormIcc hd.1 ht) ((coord_le_norm (lam₁ t - lam₂ t) 1).trans
        (norm_adjointTrajectory_sub_le_l2 P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₁.1 hE₁_Icc hE₂.1 hE₂_Icc
          ht)) hdMax_nn) ((coord_le_norm (u₁ t) 1).trans
        (norm_forwardTrajectory_le_of_nonneg P hT hd hE₁.1 (fun s hs ↦ (hE₁_Icc s hs).1) hu₀ ht))
        (mul_nonneg hdMax_nn (mul_nonneg (adjointL2LipConst_pos P d g₁ g₂ z₁ z₂ u₀ T).le
          hNE_nn))).trans_eq (by dsimp only [dMax, N_E]; ring)
    have hp2 : |d t * lam₂ t 1 * (u₁ t 1 - u₂ t 1)| ≤
        dMax * adjointBoundConst P d g₁ g₂ z₁ z₂ u₀ T * forwardL2LipConst P dMax u₀ T * N_E :=
      (abs_mul_le (abs_mul_le (abs_le_supNormIcc hd.1 ht) ((coord_le_norm (lam₂ t) 1).trans
        (norm_adjointTrajectory_le_boundConst P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₂.1 hE₂_Icc ht))
        hdMax_nn) ((coord_le_norm (u₁ t - u₂ t) 1).trans (norm_forwardTrajectory_sub_le_l2 P hT hd
        (fun s hs ↦ (le_abs_self _).trans (abs_le_supNormIcc hd.1 hs)) hE₁.1 hE₁_Icc hE₂.1 hE₂_Icc
        hu₀ ht)) (mul_nonneg hdMax_nn (adjointBoundConst_pos P d g₁ g₂ z₁ z₂ u₀ T).le)).trans_eq
        (by dsimp only [dMax, N_E]; ring)
    change |misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
        misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t| ≤ K * N_E
    rw [show misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
          misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t =
        d t * (lam₁ t 1 - lam₂ t 1) * u₁ t 1 + d t * lam₂ t 1 * (u₁ t 1 - u₂ t 1) by
      simp only [misfitGradient_apply]; dsimp only [u₁, u₂, lam₁, lam₂]; ring]
    have := abs_add_le (d t * (lam₁ t 1 - lam₂ t 1) * u₁ t 1) (d t * lam₂ t 1 * (u₁ t 1 - u₂ t 1))
    dsimp only [K]; linarith).trans
    (by dsimp only [misfitGradLipConst, K, dMax]; rw [max_eq_left hT]; nlinarith)

/-- Proof of `\label{2.10}` on $V_1(E^*)$:
$\|J'(E_1) - J'(E_2)\|_{L^2} \le (|\gamma| + N_2)\|E_1 - E_2\|_{L^2}$. -/
theorem l2_norm_tikhonovGradient_sub_le (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ EStar E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) (γ : ℝ)
    (hEStar : ∀ t ∈ Set.Icc 0 T, EStar t ∈ Set.Icc (1 : ℝ) 10)
    (hE₁ : E₁ ∈ supNeighborhood T 1 EStar) (hE₂ : E₂ ∈ supNeighborhood T 1 EStar) :
    Real.sqrt (∫ t in (0 : ℝ)..T,
        (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ t -
          tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ t) ^ 2) ≤
      tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ *
        Real.sqrt (∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2) := by
  have hG₁ := continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₁.1
    fun s hs ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE₁ hs).1.le
  have hG₂ := continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₂.1
    fun s hs ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE₂ hs).1.le
  rw [show (fun t ↦ (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ t -
        tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ t) ^ 2) =
      fun t ↦ (γ * (E₁ t - E₂ t) +
        (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
          misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t)) ^ 2 from
    funext fun t ↦ by simp only [tikhonovGradient_apply]; ring]
  have hmink := l2_norm_add_le hT (a := fun t ↦ γ * (E₁ t - E₂ t))
    (b := fun t ↦ misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
      misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t)
    (continuousOn_const.mul (hE₁.1.sub hE₂.1)) (hG₁.sub hG₂)
  have hreg : Real.sqrt (∫ t in (0 : ℝ)..T, (γ * (E₁ t - E₂ t)) ^ 2) =
      |γ| * Real.sqrt (∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2) := by
    rw [show (fun t ↦ (γ * (E₁ t - E₂ t)) ^ 2) = fun t ↦ γ ^ 2 * (E₁ t - E₂ t) ^ 2 from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul,
      Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq_eq_abs]
  have hmis := l2_norm_misfitGradient_sub_le P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar hE₁ hE₂
  rw [tikhonovGradLipConst_def, add_mul]; linarith

/-- Strong monotonicity / lower secant bound on `tikhonovGradient` over $V_1(E^*)$:
$(\gamma - N_2)\|E_1 - E_2\|_{L^2}^2 \le \langle J'(E_1) - J'(E_2), E_1 - E_2\rangle_{L^2}$. -/
theorem strong_monotonicity_tikhonovGradient_sub (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ EStar E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) (γ : ℝ)
    (hEStar : ∀ t ∈ Set.Icc 0 T, EStar t ∈ Set.Icc (1 : ℝ) 10)
    (hE₁ : E₁ ∈ supNeighborhood T 1 EStar) (hE₂ : E₂ ∈ supNeighborhood T 1 EStar) :
    (γ - misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T) * (∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2) ≤
      ∫ t in (0 : ℝ)..T,
        (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ t -
          tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ t) * (E₁ t - E₂ t) := by
  have hG₁ := continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₁.1
    fun s hs ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE₁ hs).1.le
  have hG₂ := continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE₂.1
    fun s hs ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE₂ hs).1.le
  have hdE : ContinuousOn (fun t ↦ E₁ t - E₂ t) (Set.Icc 0 T) := hE₁.1.sub hE₂.1
  have hi_reg : IntervalIntegrable (fun t ↦ γ * (E₁ t - E₂ t) ^ 2) volume 0 T :=
    (continuousOn_const.mul (hdE.pow 2)).intervalIntegrable_of_Icc hT
  have hi_mis : IntervalIntegrable (fun t ↦ (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
      misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t) * (E₁ t - E₂ t)) volume 0 T :=
    ((hG₁.sub hG₂).mul hdE).intervalIntegrable_of_Icc hT
  have hsplit : (∫ t in (0 : ℝ)..T,
        (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ t -
          tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ t) * (E₁ t - E₂ t)) =
      γ * (∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2) +
        ∫ t in (0 : ℝ)..T, (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
          misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t) * (E₁ t - E₂ t) := by
    rw [show (fun t ↦ (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ t -
          tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ t) * (E₁ t - E₂ t)) =
        fun t ↦ γ * (E₁ t - E₂ t) ^ 2 + (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
          misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t) * (E₁ t - E₂ t) from
      funext fun t ↦ by simp only [tikhonovGradient_apply]; ring,
      intervalIntegral.integral_add hi_reg hi_mis, intervalIntegral.integral_const_mul]
  have hsq_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hmis_abs : |∫ t in (0 : ℝ)..T, (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₁ t -
        misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E₂ t) * (E₁ t - E₂ t)| ≤
      misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T * ∫ t in (0 : ℝ)..T, (E₁ t - E₂ t) ^ 2 :=
    ((abs_integral_mul_le_l2_norm hT (hG₁.sub hG₂) hdE).trans (mul_le_mul_of_nonneg_right
      (l2_norm_misfitGradient_sub_le P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar hE₁ hE₂)
      (Real.sqrt_nonneg _))).trans_eq (by rw [mul_assoc, ← sq, Real.sq_sqrt hsq_nn])
  rw [hsplit]; linarith [neg_le_of_abs_le hmis_abs]

end Papers.arxiv_2508_13123
