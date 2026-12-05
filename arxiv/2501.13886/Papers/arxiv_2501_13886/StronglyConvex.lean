module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali El Kadi, Omar Saadi, "On
   the Almost Sure Convergence of the Stochastic Three Points Algorithm", arXiv:2501.13886,
   https://arxiv.org/abs/2501.13886. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2501_13886.Setup

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Independence.CondExp

/-!
# Linear Convergence of Adaptive Stochastic Three Points for Strongly Convex Objectives

Formalizes the convergence analysis of the Stochastic Three Points (STP) algorithm with adaptive
directional-derivative step sizes for smooth, strongly convex objectives in Lean with standard
axioms. Under `L`-smoothness, `μ`-strong convexity, unit-ball-supported search directions with
Euclidean search-distribution constant `μ_D ∈ (0, 1)`, and finite-difference decay parameter
`h > 1 / √(1 - μ_D^2 μ / L)`, the objective gap `f(θ^T) - f(θ*)` decays geometrically both in
expectation and almost surely.

## Main declarations

* `uniqueMinimizer`, `isMinOn_uniqueMinimizer`, `eq_uniqueMinimizer_of_isMinOn`,
  `apply_uniqueMinimizer_eq_ciInf`: unique global minimizer of a `μ`-strongly convex function.
* `ae_adaptive_stp_step_le`, `ae_adaptive_stp_step_le_of_pos`: almost-sure single-step objective
  decrease inequality for the adaptive STP algorithm.
* `integral_adaptive_stp_succ_sub_le`, `integral_adaptive_stp_sub_le_sum`: one-step and telescoped
  expected suboptimality bounds under strong convexity.
* `integral_adaptive_stp_sub_le`, `integral_adaptive_stp_sub_ciInf_le`,
  `integral_adaptive_stp_sub_le_of_eq_div_sqrt`, `integral_adaptive_stp_sub_isBigO_of_eq_div_sqrt`,
  `tendsto_integral_adaptive_stp_ciInf`: geometric convergence rate in expectation and
  `O((1 - μ K^2 / (d L))^T)` dimension-explicit complexity bound.
* `ae_adaptive_stp_sub_isLittleO_pow`, `ae_forall_adaptive_stp_sub_isLittleO_pow`,
  `ae_adaptive_stp_sub_isLittleO_pow_of_eq_div_sqrt`, `ae_tendsto_adaptive_stp_ciInf`,
  `ae_tendsto_adaptive_stp_uniqueMinimizer`: almost-sure geometric convergence rate
  `o((1 - s μ_D^2 μ / L)^T)` for all `s ∈ (0, 1)` and `μ_D = K / √d` specialization.
* `exists_stronglyConvex_adaptive_stp_benchmark`: non-degenerate `d = 2` benchmark witness.

## Source correspondence

Read against `iclr2025_conference.tex`:

* `\label{sec5}` (unique minimizer remark): `uniqueMinimizer`, `isMinOn_uniqueMinimizer`,
  `eq_uniqueMinimizer_of_isMinOn`, `apply_uniqueMinimizer_eq_ciInf`.
* `\label{Lemma5}`: `ae_adaptive_stp_step_le`, `ae_adaptive_stp_step_le_of_pos`.
* `\label{Lemma6}`: `integral_adaptive_stp_succ_sub_le`, `integral_adaptive_stp_sub_le_sum`.
* `\label{Thm7}`, `\label{eq-strong-exp}`: `integral_adaptive_stp_sub_le`,
  `integral_adaptive_stp_sub_ciInf_le`, `integral_adaptive_stp_sub_le_of_eq_div_sqrt`,
  `integral_adaptive_stp_sub_isBigO_of_eq_div_sqrt`, `tendsto_integral_adaptive_stp_ciInf`.
* `\label{Thm6}`: `ae_adaptive_stp_sub_isLittleO_pow`, `ae_forall_adaptive_stp_sub_isLittleO_pow`,
  `ae_adaptive_stp_sub_isLittleO_pow_of_eq_div_sqrt`, `ae_tendsto_adaptive_stp_ciInf`,
  `ae_tendsto_adaptive_stp_uniqueMinimizer`.

## Formalization Notes

None in the strongly convex adaptive STP convergence section formalized in this module.
-/

public section

namespace Papers.arxiv_2501_13886

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Unique minimizer and contraction rate parameters -/

section MinimizerAndParameters

variable {d : ℕ} {μ L μD K h : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {D : Measure (EuclideanSpace ℝ (Fin d))}

/-- Canonical unique global minimizer `θ*` of a `μ`-strongly convex function `f` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniqueMinimizer (hsc : IsStronglyConvex μ f) : EuclideanSpace ℝ (Fin d) :=
  hsc.existsUnique_isMinOn.choose

theorem uniqueMinimizer_def (hsc : IsStronglyConvex μ f) :
    uniqueMinimizer hsc = hsc.existsUnique_isMinOn.choose := by rfl

/-- `uniqueMinimizer hsc` is a global minimizer of `f` on `Set.univ`. -/
theorem isMinOn_uniqueMinimizer (hsc : IsStronglyConvex μ f) :
    IsMinOn f univ (uniqueMinimizer hsc) := hsc.existsUnique_isMinOn.choose_spec.1

/-- Any global minimizer `θStar` of a `μ`-strongly convex function `f` coincides with
`uniqueMinimizer hsc`. -/
theorem eq_uniqueMinimizer_of_isMinOn (hsc : IsStronglyConvex μ f)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f univ θStar) :
    θStar = uniqueMinimizer hsc := hsc.existsUnique_isMinOn.choose_spec.2 θStar hmin

/-- Characterization of global minimizers of a `μ`-strongly convex function `f` on `Set.univ`. -/
theorem isMinOn_univ_iff_eq_uniqueMinimizer (hsc : IsStronglyConvex μ f)
    {θStar : EuclideanSpace ℝ (Fin d)} : IsMinOn f univ θStar ↔ θStar = uniqueMinimizer hsc :=
  ⟨eq_uniqueMinimizer_of_isMinOn hsc, fun h ↦ h ▸ isMinOn_uniqueMinimizer hsc⟩

/-- Pointwise optimality `f (uniqueMinimizer hsc) ≤ f θ` for all `θ`. -/
theorem apply_uniqueMinimizer_le (hsc : IsStronglyConvex μ f) (θ : EuclideanSpace ℝ (Fin d)) :
    f (uniqueMinimizer hsc) ≤ f θ := isMinOn_iff.mp (isMinOn_uniqueMinimizer hsc) θ (mem_univ θ)

/-- Nonnegativity of the objective gap `0 ≤ f θ - f (uniqueMinimizer hsc)`. -/
theorem sub_apply_uniqueMinimizer_nonneg (hsc : IsStronglyConvex μ f)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ f θ - f (uniqueMinimizer hsc) :=
  sub_nonneg.mpr (apply_uniqueMinimizer_le hsc θ)

/-- The value at `uniqueMinimizer hsc` equals the global infimum `⨅ θ, f θ`. -/
theorem apply_uniqueMinimizer_eq_ciInf (hsc : IsStronglyConvex μ f) :
    f (uniqueMinimizer hsc) = ⨅ θ, f θ :=
  (isMinOn_univ_iff_eq_ciInf hsc.bddBelow).mp (isMinOn_uniqueMinimizer hsc)

private lemma rpow_neg_two_mul_natCast (hh : 0 < h) (t : ℕ) :
    h ^ (-(2 * (t : ℝ))) = (h ^ 2)⁻¹ ^ t := by
  rw [show -(2 * (t : ℝ)) = (-2 : ℝ) * (t : ℝ) by ring, Real.rpow_mul hh.le, Real.rpow_natCast]
  congr 1; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hh.le, Real.rpow_natCast]

/-- Positivity of the contraction factor `1 - μD ^ 2 * μ / L` when `μD < 1`. -/
theorem one_sub_sq_mul_div_pos [NeZero d] (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hD : IsEuclideanSearchDistribution D μD) (hμD_lt : μD < 1) : 0 < 1 - μD ^ 2 * μ / L := by
  have hμD_pos : 0 < μD := (isEuclideanSearchDistribution_iff.mp hD).pos
  have hμL : μ / L ≤ 1 := (div_le_one (hsc.pos_of_isLSmooth hf)).mpr (hsc.le_of_isLSmooth hf)
  have hsq_lt : μD ^ 2 < 1 := by nlinarith
  have hprod_le : μD ^ 2 * (μ / L) ≤ μD ^ 2 := mul_le_of_le_one_right (sq_nonneg μD) hμL
  linarith [show μD ^ 2 * μ / L = μD ^ 2 * (μ / L) by ring]

/-- Upper bound `1 - μD ^ 2 * μ / L < 1` on the contraction factor. -/
theorem one_sub_sq_mul_div_lt_one [NeZero d] (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hD : IsEuclideanSearchDistribution D μD) : 1 - μD ^ 2 * μ / L < 1 := by
  have hμD_pos : 0 < μD := (isEuclideanSearchDistribution_iff.mp hD).pos
  have hμ_pos : 0 < μ := (isStronglyConvex_iff.mp hsc).1
  have hL_pos : 0 < L := hsc.pos_of_isLSmooth hf
  linarith [show 0 < μD ^ 2 * μ / L by positivity]

/-- If `1 / √(1 - μD ^ 2 * μ / L) < h`, then `1 < h` and `0 < h ^ 2 * (1 - μD ^ 2 * μ / L) - 1`. -/
theorem one_lt_and_mul_sub_one_pos_of_one_div_sqrt_lt [NeZero d] (hf : IsLSmooth L f)
    (hsc : IsStronglyConvex μ f) (hD : IsEuclideanSearchDistribution D μD) (hμD_lt : μD < 1)
    (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h) :
    1 < h ∧ 0 < h ^ 2 * (1 - μD ^ 2 * μ / L) - 1 := by
  set r := 1 - μD ^ 2 * μ / L
  have hr_pos : 0 < r := one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  have hr_lt : r < 1 := one_sub_sq_mul_div_lt_one hf hsc hD
  have hrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hrt_lt : Real.sqrt r < 1 := by nlinarith [Real.sq_sqrt hr_pos.le, hrt_pos]
  have hmul : 1 < h * Real.sqrt r := (div_lt_iff₀ hrt_pos).mp hh
  have hsq : 1 < h ^ 2 * r := by
    have hsq' : 1 < (h * Real.sqrt r) ^ 2 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt hr_pos.le] at hsq'
  exact ⟨((one_lt_div hrt_pos).mpr hrt_lt).trans hh, sub_pos.mpr hsq⟩

/-- When `μD = K / √d` for a Euclidean search distribution `D` in positive dimension `[NeZero d]`,
the proportionality constant `K` is automatically strictly positive. -/
theorem pos_of_isEuclideanSearchDistribution_of_eq_div_sqrt [NeZero d]
    (hD : IsEuclideanSearchDistribution D μD) (hμD_eq : μD = K / Real.sqrt d) : 0 < K := by
  have hrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hμD_pos : 0 < μD := (isEuclideanSearchDistribution_iff.mp hD).pos
  rw [hμD_eq] at hμD_pos; exact (div_pos_iff_of_pos_right hrt_pos).mp hμD_pos

end MinimizerAndParameters

/-! ### Section 2: Almost-sure single-step decrease for adaptive STP -/

section SingleStepDecrease

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {D : Measure (EuclideanSpace ℝ (Fin d))} {L h : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {θ₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {hs : ∀ t ≥ 1, Measurable (s t)} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma ae_norm_direction_le_one (hS : IsIIDSample P D s) (hB : IsUnitBallSupported D)
    {t : ℕ} (ht : 1 ≤ t) : ∀ᵐ ω ∂P, ‖s t ω‖ ≤ 1 := by
  have hS' := isIIDSample_iff.mp hS
  have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  change P ((s t) ⁻¹' {u | ‖u‖ ≤ 1}ᶜ) = 0
  rw [← Measure.map_apply (hS'.2.2.1 t ht) hm.compl, (hS'.2.2.2.2 t ht).map_eq]
  exact isUnitBallSupported_iff.mp hB

private lemma grad_eq_zero_of_bddBelow_of_isLSmooth_zero (hbdd : BddBelow (range f))
    (hf : IsLSmooth 0 f) (x : EuclideanSpace ℝ (Fin d)) : ∇ f x = 0 := by
  have hlin : ∀ y : EuclideanSpace ℝ (Fin d), f y = f 0 + ⟪∇ f 0, y⟫ := fun y ↦ by
    have h := hf.abs_sub_sub_inner_le_of_nonneg le_rfl 0 y
    rw [sub_zero, show (0 : ℝ) / 2 * ‖y‖ ^ 2 = 0 by ring] at h
    linarith [le_abs_self (f y - f 0 - ⟪∇ f 0, y⟫), neg_abs_le (f y - f 0 - ⟪∇ f 0, y⟫)]
  have hg0 : ∇ f 0 = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hbdd
    have hnsq : 0 < ‖∇ f 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    set R := (max (f 0 - m) 0 + 1) / ‖∇ f 0‖ ^ 2
    have hlow : m ≤ f (-(R • ∇ f 0)) := hm ⟨-(R • ∇ f 0), rfl⟩
    rw [hlin (-(R • ∇ f 0)), inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnsq.ne'] at hlow
    linarith [le_max_left (f 0 - m) 0]
  have hlip := hf.lipschitz_grad x 0
  rw [hg0, sub_zero, zero_mul] at hlip
  exact norm_le_zero_iff.mp hlip

private lemma pointwise_adaptive_decrease_of_pos (hf : IsLSmooth L f) (hL : 0 < L) (hh : 0 < h)
    (t : ℕ) (x u y : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ 1)
    (hy_add : f y ≤ f (x + directionalStepSize f L h t x u • u))
    (hy_sub : f y ≤ f (x - directionalStepSize f L h t x u • u)) :
    f y ≤ f x - |⟪∇ f x, u⟫| ^ 2 / (2 * L) + L / 8 * h ^ (-(2 * (t : ℝ))) := by
  set δ := h ^ (-(t : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hh _
  have hLδ_pos : 0 < L * δ := mul_pos hL hδ_pos
  set αt := directionalStepSize f L h t x u
  have hαt_eq : αt = |f (x + δ • u) - f x| / (L * δ) := directionalStepSize_def f L h t x u
  have hαt_nonneg : 0 ≤ αt := by rw [hαt_eq]; positivity
  have h1 := hf.apply_le_add_inner_add_div_norm_sq_of_nonneg hL.le x (x + αt • u)
  have h2 := hf.apply_le_add_inner_add_div_norm_sq_of_nonneg hL.le x (x - αt • u)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hαt_nonneg,
    mul_pow] at h1
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hαt_nonneg, mul_pow] at h2
  have hstep1 : f y ≤ f x - αt * |⟪∇ f x, u⟫| + L / 2 * (αt ^ 2 * ‖u‖ ^ 2) := by
    rcases le_total 0 ⟪∇ f x, u⟫ with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith
    · rw [abs_of_nonpos hneg]; linarith
  have hu_sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  set G := |⟪∇ f x, u⟫|
  have hstep2 : f y ≤ f x - G ^ 2 / (2 * L) + L / 2 * (αt - G / L) ^ 2 := by
    have hle : αt ^ 2 * ‖u‖ ^ 2 ≤ αt ^ 2 * 1 := mul_le_mul_of_nonneg_left hu_sq (sq_nonneg αt)
    have hcomp_sq : f x - αt * G + L / 2 * αt ^ 2 =
        f x - G ^ 2 / (2 * L) + L / 2 * (αt - G / L) ^ 2 := by field_simp [hL.ne']; ring
    nlinarith
  have hdiff_eq : αt - G / L = (|f (x + δ • u) - f x| - |⟪∇ f x, δ • u⟫|) / (L * δ) := by
    rw [hαt_eq, real_inner_smul_right, abs_mul, abs_of_pos hδ_pos]
    dsimp only [G]; field_simp [hL.ne', hδ_pos.ne']
  have habs_diff : |αt - G / L| ≤ δ / 2 := by
    rw [hdiff_eq, abs_div, abs_of_pos hLδ_pos]
    have hrev := abs_abs_sub_abs_le (f (x + δ • u) - f x) ⟪∇ f x, δ • u⟫
    have hsm := hf.abs_sub_sub_inner_le_of_nonneg hL.le x (x + δ • u)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le, mul_pow] at hsm
    have hsm' : |f (x + δ • u) - f x - ⟪∇ f x, δ • u⟫| ≤ L / 2 * δ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hu_sq (sq_nonneg δ)]
    calc |(|f (x + δ • u) - f x| - |⟪∇ f x, δ • u⟫|)| / (L * δ)
        ≤ (L / 2 * δ ^ 2) / (L * δ) := div_le_div_of_nonneg_right (hrev.trans hsm') hLδ_pos.le
      _ = δ / 2 := by field_simp [hL.ne', hδ_pos.ne']
  have hsq_err : (αt - G / L) ^ 2 ≤ δ ^ 2 / 4 := by
    rw [← sq_abs (αt - G / L)]; nlinarith [mul_self_le_mul_self (abs_nonneg _) habs_diff]
  have hδ_sq : δ ^ 2 = h ^ (-(2 * (t : ℝ))) := by
    dsimp only [δ]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
  rw [← hδ_sq]; nlinarith

/-- Almost-sure single-step decrease of the adaptive STP algorithm when `0 < L` and `1 < h`:
`f (θ^{t+1}) ≤ f (θ^t) - |⟪∇ f (θ^t), s_t⟫| ^ 2 / (2 L) + (L / 8) h ^ (-2 t)` almost surely. -/
theorem ae_adaptive_stp_step_le_of_pos (hf : IsLSmooth L f) (hL : 0 < L)
    (hB : IsUnitBallSupported D) (hh : 1 < h) (hS : IsIIDSample P D s)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂P, f (θ (t + 1) ω) ≤
      f (θ t ω) - |⟪∇ f (θ t ω), s t ω⟫| ^ 2 / (2 * L) + L / 8 * h ^ (-(2 * (t : ℝ))) := by
  filter_upwards [ae_norm_direction_le_one hS hB ht] with ω hω
  exact pointwise_adaptive_decrease_of_pos hf hL (zero_lt_one.trans hh) t
    (θ t ω) (s t ω) (θ (t + 1) ω) hω (hθ.apply_succ_le_add ht ω) (hθ.apply_succ_le_sub ht ω)

/-- Almost-sure single-step decrease of the adaptive STP algorithm for any lower-bounded
`L`-smooth objective in positive dimension (`[NeZero d]`) with `1 < h`. -/
theorem ae_adaptive_stp_step_le [NeZero d] (hbdd : BddBelow (range f)) (hf : IsLSmooth L f)
    (hB : IsUnitBallSupported D) (hh : 1 < h) (hS : IsIIDSample P D s)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂P, f (θ (t + 1) ω) ≤
      f (θ t ω) - |⟪∇ f (θ t ω), s t ω⟫| ^ 2 / (2 * L) + L / 8 * h ^ (-(2 * (t : ℝ))) := by
  rcases eq_or_lt_of_le hf.nonneg with hL0 | hL_pos
  · subst hL0
    filter_upwards [ae_norm_direction_le_one hS hB ht] with ω _
    have hg0 : ∇ f (θ t ω) = 0 := grad_eq_zero_of_bddBelow_of_isLSmooth_zero hbdd hf (θ t ω)
    have hmon : f (θ (t + 1) ω) ≤ f (θ t ω) := hθ.apply_succ_le ht ω
    rw [show |⟪∇ f (θ t ω), s t ω⟫| ^ 2 / (2 * (0 : ℝ)) = 0 by simp [hg0],
      show (0 : ℝ) / 8 * h ^ (-(2 * (t : ℝ))) = 0 by ring]; linarith
  · exact ae_adaptive_stp_step_le_of_pos hf hL_pos hB hh hS hθ ht

end SingleStepDecrease

/-! ### Section 3: Telescoped expected suboptimality under strong convexity -/

section ExpectedContraction

variable {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {D : Measure (EuclideanSpace ℝ (Fin d))} {L μ μD h : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {θ₁ θStar : EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {hs : ∀ t ≥ 1, Measurable (s t)} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma norm_grad_sq_le_two_mul_sub (hf : IsLSmooth L f) (hL : 0 < L)
    (hmin : IsMinOn f univ θStar) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - f θStar) := by
  set y := x - L⁻¹ • ∇ f x
  have hlow : f θStar ≤ f y := isMinOn_iff.mp hmin y (mem_univ y)
  have hupp := hf.apply_le_add_inner_add_div_norm_sq x y
  rw [show y - x = -(L⁻¹ • ∇ f x) by dsimp only [y]; abel, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    mul_pow] at hupp
  have halg : -(L⁻¹ * ‖∇ f x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖∇ f x‖ ^ 2) =
      -(1 / (2 * L)) * ‖∇ f x‖ ^ 2 := by field_simp [hL.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (1 / (2 * L)) * ‖∇ f x‖ ^ 2 ≤ f x - f θStar) (mul_pos two_pos hL).le
  linarith [show 2 * L * (1 / (2 * L) * ‖∇ f x‖ ^ 2) = ‖∇ f x‖ ^ 2 by field_simp [hL.ne']]

omit [NeZero d] in
private lemma sq_mul_norm_sq_le_integral_inner_sq (hD : IsEuclideanSearchDistribution D μD)
    (v : EuclideanSpace ℝ (Fin d)) : μD ^ 2 * ‖v‖ ^ 2 ≤ ∫ u, |⟪v, u⟫| ^ 2 ∂D := by
  have hDs := isEuclideanSearchDistribution_iff.mp hD
  have : IsProbabilityMeasure D := hDs.isProbabilityMeasure
  have hi_abs := hDs.integrable_abs_inner v
  have hi_sq : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ |⟪v, u⟫| ^ 2) D := by
    have hcont := ((continuous_abs.comp (innerSL ℝ v).continuous).pow 2)
    refine (hDs.integrable_norm_sq.const_mul (‖v‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm v u)]
  set m := ∫ u, |⟪v, u⟫| ∂D
  have hvar_nonneg : 0 ≤ ∫ u, (|⟪v, u⟫| - m) ^ 2 ∂D := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ u, (|⟪v, u⟫| - m) ^ 2 ∂D = (∫ u, |⟪v, u⟫| ^ 2 ∂D) - m ^ 2 := by
    have h1 := integral_add (μ := D) (hi_sq.sub (hi_abs.const_mul (2 * m)))
      (integrable_const (m ^ 2))
    have h2 := integral_sub (μ := D) hi_sq (hi_abs.const_mul (2 * m))
    simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at h1 h2
    rw [show (fun u : EuclideanSpace ℝ (Fin d) ↦ (|⟪v, u⟫| - m) ^ 2) =
      fun u ↦ (|⟪v, u⟫| ^ 2 - (2 * m) * |⟪v, u⟫|) + m ^ 2 from funext fun _ ↦ by ring]
    dsimp only [m] at h1 h2 ⊢; linarith
  have hlow : μD * ‖v‖ ≤ m := by
    simpa [coe_normSeminorm] using hDs.mul_norm_le_integral_abs_inner v
  nlinarith [mul_self_le_mul_self (mul_nonneg hDs.pos.le (norm_nonneg v)) hlow]

/-- One-step expected suboptimality contraction for the adaptive STP algorithm under `L`-smoothness
and `μ`-strong convexity. -/
theorem integral_adaptive_stp_succ_sub_le (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hmin : IsMinOn f univ θStar) (hD : IsEuclideanSearchDistribution D μD)
    (hB : IsUnitBallSupported D) (hh : 1 < h) (hS : IsIIDSample P D s)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (f (θ (t + 1) ω) - f θStar) ∂P ≤
      (1 - μD ^ 2 * μ / L) * ∫ ω, (f (θ t ω) - f θStar) ∂P + L / 8 * h ^ (-(2 * (t : ℝ))) := by
  have hS' := isIIDSample_iff.mp hS
  have : IsProbabilityMeasure P := hS'.1
  have : IsProbabilityMeasure D := hS'.2.1
  have hL_pos : 0 < L := hsc.pos_of_isLSmooth hf
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ min (|⟪∇ f p.1, p.2⟫| ^ 2) (‖∇ f p.1‖ ^ 2)
  have hg_cont : Continuous g := ((continuous_abs.comp (continuous_inner.comp
    ((hf.continuous_grad.comp continuous_fst).prodMk continuous_snd))).pow 2).min
    ((continuous_norm.comp (hf.continuous_grad.comp continuous_fst)).pow 2)
  have hint_grad_sq : Integrable (fun ω ↦ ‖∇ f (θ t ω)‖ ^ 2) P := by
    have hm := ((continuous_norm.comp hf.continuous_grad).pow 2).measurable.comp (hθ.measurable ht)
    refine (integrable_const (2 * L * (f θ₁ - f θStar))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (norm_grad_sq_le_two_mul_sub hf hL_pos hmin (θ t ω)).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hθ.apply_le_init ht ω) (f θStar)) (mul_pos two_pos hL_pos).le)
  have hint_g : Integrable (fun ω ↦ g (θ t ω, s t ω)) P := by
    have hm := hg_cont.measurable.comp ((hθ.measurable ht).prodMk (hs t ht))
    refine hint_grad_sq.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_right _ _
  have hae_g_eq : (fun ω ↦ g (θ t ω, s t ω)) =ᵐ[P] fun ω ↦ |⟪∇ f (θ t ω), s t ω⟫| ^ 2 := by
    filter_upwards [ae_norm_direction_le_one hS hB ht] with ω hω
    have hcs : |⟪∇ f (θ t ω), s t ω⟫| ≤ ‖∇ f (θ t ω)‖ := (abs_real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    exact min_eq_left (pow_le_pow_left₀ (abs_nonneg _) hcs 2)
  have hint_inner_sq : Integrable (fun ω ↦ |⟪∇ f (θ t ω), s t ω⟫| ^ 2) P := hint_g.congr hae_g_eq
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((stpFiltration s hs).le t) ((isAdaptiveSTPTrajectory_iff.mp hθ).2.1 t ht) (hs t ht)
    (hS.indep_stpFiltration hs ht) hg_cont.measurable.stronglyMeasurable hint_g
  have hcond_ge : (fun ω ↦ μD ^ 2 * ‖∇ f (θ t ω)‖ ^ 2) ≤ᵐ[P]
      P[fun ω ↦ g (θ t ω, s t ω) | stpFiltration s hs t] := by
    filter_upwards [hfreeze] with ω hω
    rw [hω]; change μD ^ 2 * ‖∇ f (θ t ω)‖ ^ 2 ≤ ∫ u, g (θ t ω, u) ∂(P.map (s t))
    have hslice : ∫ u, g (θ t ω, u) ∂D = ∫ u, |⟪∇ f (θ t ω), u⟫| ^ 2 ∂D := by
      refine integral_congr_ae ?_; filter_upwards [isUnitBallSupported_iff.mp hB] with u hu
      have hcs : |⟪∇ f (θ t ω), u⟫| ≤ ‖∇ f (θ t ω)‖ := (abs_real_inner_le_norm _ _).trans
        (by simpa using mul_le_mul_of_nonneg_left hu (norm_nonneg _))
      exact min_eq_left (pow_le_pow_left₀ (abs_nonneg _) hcs 2)
    rw [(hS'.2.2.2.2 t ht).map_eq, hslice]; exact sq_mul_norm_sq_le_integral_inner_sq hD _
  have hint_tower : μD ^ 2 * ∫ ω, ‖∇ f (θ t ω)‖ ^ 2 ∂P ≤ ∫ ω, |⟪∇ f (θ t ω), s t ω⟫| ^ 2 ∂P := by
    have hle := integral_mono_ae (hint_grad_sq.const_mul (μD ^ 2)) integrable_condExp hcond_ge
    rwa [integral_const_mul, integral_condExp ((stpFiltration s hs).le t),
      integral_congr_ae hae_g_eq] at hle
  have hint_curr : Integrable (fun ω ↦ f (θ t ω) - f θStar) P :=
    (hθ.integrable_apply hf.continuous hsc.bddBelow ht).sub (integrable_const (f θStar))
  have hint_succ : Integrable (fun ω ↦ f (θ (t + 1) ω) - f θStar) P :=
    (hθ.integrable_apply hf.continuous hsc.bddBelow (by omega)).sub (integrable_const (f θStar))
  have hpl_int : 2 * μ * ∫ ω, (f (θ t ω) - f θStar) ∂P ≤ ∫ ω, ‖∇ f (θ t ω)‖ ^ 2 ∂P := by
    rw [← integral_const_mul]; exact integral_mono (hint_curr.const_mul (2 * μ)) hint_grad_sq
      fun ω ↦ hsc.two_mul_sub_le_norm_grad_sq_of_isMinOn hmin (θ t ω)
  set c := L / 8 * h ^ (-(2 * (t : ℝ)))
  have hae_step : (fun ω ↦ f (θ (t + 1) ω) - f θStar) ≤ᵐ[P]
      fun ω ↦ (f (θ t ω) - f θStar) - |⟪∇ f (θ t ω), s t ω⟫| ^ 2 / (2 * L) + c := by
    filter_upwards [ae_adaptive_stp_step_le_of_pos hf hL_pos hB hh hS hθ ht] with ω hω
    dsimp only [c]; linarith
  have hint_rhs : Integrable
      (fun ω ↦ (f (θ t ω) - f θStar) - |⟪∇ f (θ t ω), s t ω⟫| ^ 2 / (2 * L) + c) P :=
    (hint_curr.sub (hint_inner_sq.div_const (2 * L))).add (integrable_const c)
  have hstep_int := integral_mono_ae hint_succ hint_rhs hae_step
  have hrhs_eq : ∫ ω, ((f (θ t ω) - f θStar) - |⟪∇ f (θ t ω), s t ω⟫| ^ 2 / (2 * L) + c) ∂P =
      (∫ ω, (f (θ t ω) - f θStar) ∂P) - (∫ ω, |⟪∇ f (θ t ω), s t ω⟫| ^ 2 ∂P) / (2 * L) + c := by
    have h1 := integral_add (μ := P) (hint_curr.sub (hint_inner_sq.div_const (2 * L)))
      (integrable_const c)
    have h2 := integral_sub (μ := P) hint_curr (hint_inner_sq.div_const (2 * L))
    simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at h1 h2
    rw [integral_div] at h2; linarith
  rw [hrhs_eq] at hstep_int
  have hdiv_ge : (μD ^ 2 * μ / L) * ∫ ω, (f (θ t ω) - f θStar) ∂P ≤
      (∫ ω, |⟪∇ f (θ t ω), s t ω⟫| ^ 2 ∂P) / (2 * L) := by
    have hdiv := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpl_int (sq_nonneg μD)).trans hint_tower)
      (mul_pos two_pos hL_pos).le
    rwa [show μD ^ 2 * (2 * μ * ∫ ω, (f (θ t ω) - f θStar) ∂P) / (2 * L) =
      (μD ^ 2 * μ / L) * ∫ ω, (f (θ t ω) - f θStar) ∂P by field_simp [hL_pos.ne']] at hdiv
  linarith [one_sub_mul (μD ^ 2 * μ / L) (∫ ω, (f (θ t ω) - f θStar) ∂P)]

/-- Telescoped expected suboptimality bound after `T ≥ 2` iterations of the adaptive STP algorithm
for `L`-smooth, `μ`-strongly convex objectives with `μ_D < 1` and `1 < h`. -/
theorem integral_adaptive_stp_sub_le_sum (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hmin : IsMinOn f univ θStar) (hD : IsEuclideanSearchDistribution D μD)
    (hB : IsUnitBallSupported D) (hμD_lt : μD < 1) (hh : 1 < h) (hS : IsIIDSample P D s)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {T : ℕ} (hT : 2 ≤ T) :
    ∫ ω, (f (θ T ω) - f θStar) ∂P ≤
      (1 - μD ^ 2 * μ / L) ^ (T - 1) * (f θ₁ - f θStar) +
        L / 8 * ∑ i ∈ Finset.Icc 1 (T - 1),
          (1 - μD ^ 2 * μ / L) ^ (T - 1 - i) * h ^ (-(2 * (i : ℝ))) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.mp hS).1
  set r := 1 - μD ^ 2 * μ / L
  have hr_nonneg : 0 ≤ r := (one_sub_sq_mul_div_pos hf hsc hD hμD_lt).le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  induction k with
  | zero =>
    have hstep := integral_adaptive_stp_succ_sub_le hf hsc hmin hD hB hh hS hθ (t := 1) le_rfl
    rw [show (fun ω ↦ f (θ 1 ω) - f θStar) = fun _ ↦ f θ₁ - f θStar from
      funext fun ω ↦ by rw [hθ.init_eq ω], integral_const, probReal_univ, one_smul] at hstep
    simpa [r] using hstep
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left (ih (by omega)) hr_nonneg
    have hstep := integral_adaptive_stp_succ_sub_le hf hsc hmin hD hB hh hS hθ
      (t := k + 2) (by omega)
    have hsum_eq : r * (r ^ (k + 2 - 1) * (f θ₁ - f θStar) +
        L / 8 * ∑ i ∈ Finset.Icc 1 (k + 2 - 1), r ^ (k + 2 - 1 - i) * h ^ (-(2 * (i : ℝ)))) +
          L / 8 * h ^ (-(2 * ((k + 2 : ℕ) : ℝ))) =
        r ^ (k + 1 + 2 - 1) * (f θ₁ - f θStar) + L / 8 * ∑ i ∈ Finset.Icc 1 (k + 1 + 2 - 1),
          r ^ (k + 1 + 2 - 1 - i) * h ^ (-(2 * (i : ℝ))) := by
      rw [show k + 2 - 1 = k + 1 by omega, show k + 1 + 2 - 1 = k + 2 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1)]
      have hpow_top : r * r ^ (k + 1) = r ^ (k + 2) := by rw [← pow_succ']
      have hsum_mul : r * ∑ i ∈ Finset.Icc 1 (k + 1), r ^ (k + 1 - i) * h ^ (-(2 * (i : ℝ))) =
          ∑ i ∈ Finset.Icc 1 (k + 1), r ^ (k + 2 - i) * h ^ (-(2 * (i : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ k + 1 := (Finset.mem_Icc.mp hi).2
        rw [show k + 2 - i = (k + 1 - i) + 1 by omega, pow_succ', mul_assoc]
      rw [show r ^ (k + 2 - (k + 1 + 1)) = 1 by simp, one_mul,
        show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring]
      calc r * (r ^ (k + 1) * (f θ₁ - f θStar) +
            L / 8 * ∑ i ∈ Finset.Icc 1 (k + 1), r ^ (k + 1 - i) * h ^ (-(2 * (i : ℝ)))) +
            L / 8 * h ^ (-(2 * ((k + 2 : ℕ) : ℝ)))
          = (r * r ^ (k + 1)) * (f θ₁ - f θStar) +
              L / 8 * (r * ∑ i ∈ Finset.Icc 1 (k + 1), r ^ (k + 1 - i) * h ^ (-(2 * (i : ℝ))) +
                h ^ (-(2 * ((k + 2 : ℕ) : ℝ)))) := by ring
        _ = r ^ (k + 2) * (f θ₁ - f θStar) +
              L / 8 * (∑ i ∈ Finset.Icc 1 (k + 1), r ^ (k + 2 - i) * h ^ (-(2 * (i : ℝ))) +
                h ^ (-(2 * ((k + 2 : ℕ) : ℝ)))) := by rw [hpow_top, hsum_mul]
    rw [show k + 1 + 2 = k + 2 + 1 by omega]
    dsimp only [r] at hmul hsum_eq ⊢; linarith

end ExpectedContraction

/-! ### Section 4: Geometric convergence rate in expectation -/

section ExpectationRate

variable {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {D : Measure (EuclideanSpace ℝ (Fin d))} {L μ μD K h : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {θ₁ θStar : EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {hs : ∀ t ≥ 1, Measurable (s t)} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma geom_sum_Icc_le {q : ℝ} (hq_pos : 0 ≤ q) (hq_lt : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, q ^ i ≤ q / (1 - q) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have htele : ∀ m : ℕ, (1 - q) * ∑ j ∈ Finset.range m, q ^ j = 1 - q ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hbij : ∑ i ∈ Finset.Icc 1 n, q ^ i = ∑ j ∈ Finset.range n, q ^ (j + 1) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hi; congr 1; omega
  rw [hbij, show ∑ j ∈ Finset.range n, q ^ (j + 1) = q * ∑ j ∈ Finset.range n, q ^ j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' q j]
  have hsum_le : ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) :=
    (le_div_iff₀' h1q_pos).mpr (by rw [htele n]; linarith [pow_nonneg hq_pos n])
  exact (mul_le_mul_of_nonneg_left hsum_le hq_pos).trans_eq (mul_one_div q (1 - q))

/-- Geometric convergence in expectation of the adaptive STP algorithm for `L`-smooth, `μ`-strongly
convex objectives when `μ_D < 1` and `h > 1 / √(1 - μ_D^2 μ / L)`:
for every `T ≥ 2`, `𝔼[f(θ^T) - f(θ*)] ≤ (1 - μ_D^2 μ / L)^{T - 1} *
  (f(θ^1) - f(θ*) + (L / 8) / (h^2 (1 - μ_D^2 μ / L) - 1))`. -/
theorem integral_adaptive_stp_sub_le (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hmin : IsMinOn f univ θStar) (hD : IsEuclideanSearchDistribution D μD)
    (hB : IsUnitBallSupported D) (hμD_lt : μD < 1)
    (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h)
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ)
    {T : ℕ} (hT : 2 ≤ T) :
    ∫ ω, (f (θ T ω) - f θStar) ∂P ≤
      (1 - μD ^ 2 * μ / L) ^ (T - 1) *
        (f θ₁ - f θStar + L / 8 * (1 / (h ^ 2 * (1 - μD ^ 2 * μ / L) - 1))) := by
  obtain ⟨hh1, hden_pos⟩ := one_lt_and_mul_sub_one_pos_of_one_div_sqrt_lt hf hsc hD hμD_lt hh
  have hh_pos : 0 < h := zero_lt_one.trans hh1
  have hL_pos : 0 < L := hsc.pos_of_isLSmooth hf
  set r := 1 - μD ^ 2 * μ / L
  have hr_pos : 0 < r := one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  have hsum_bound := integral_adaptive_stp_sub_le_sum hf hsc hmin hD hB hμD_lt hh1 hS hθ hT
  set q := 1 / (h ^ 2 * r)
  have hhr_gt_one : 1 < h ^ 2 * r := by linarith
  have hhr_pos : 0 < h ^ 2 * r := zero_lt_one.trans hhr_gt_one
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (T - 1), r ^ (T - 1 - i) * h ^ (-(2 * (i : ℝ))) =
      r ^ (T - 1) * ∑ i ∈ Finset.Icc 1 (T - 1), q ^ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [rpow_neg_two_mul_natCast hh_pos i, show r ^ (T - 1) = r ^ (T - 1 - i) * r ^ i by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).2],
      show q ^ i = (r ^ i)⁻¹ * (h ^ 2)⁻¹ ^ i by
        dsimp only [q]; rw [one_div, mul_inv, mul_comm ((h ^ 2)⁻¹) (r⁻¹), mul_pow, inv_pow]]
    calc r ^ (T - 1 - i) * (h ^ 2)⁻¹ ^ i
        = r ^ (T - 1 - i) * (r ^ i * (r ^ i)⁻¹) * (h ^ 2)⁻¹ ^ i := by
            rw [mul_inv_cancel₀ (pow_ne_zero i hr_pos.ne'), mul_one]
      _ = r ^ (T - 1 - i) * r ^ i * ((r ^ i)⁻¹ * (h ^ 2)⁻¹ ^ i) := by ring
  have hgeom := geom_sum_Icc_le (by positivity : 0 ≤ q) ((div_lt_one hhr_pos).mpr hhr_gt_one)
    (T - 1)
  rw [show q / (1 - q) = 1 / (h ^ 2 * r - 1) by
    dsimp only [q]; field_simp [hhr_pos.ne', hden_pos.ne']] at hgeom
  have htail_le : L / 8 * ∑ i ∈ Finset.Icc 1 (T - 1), r ^ (T - 1 - i) * h ^ (-(2 * (i : ℝ))) ≤
      L / 8 * (r ^ (T - 1) * (1 / (h ^ 2 * r - 1))) := by
    rw [hsum_eq]; exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr_pos.le (T - 1))) (by positivity)
  linarith

/-- Infimum formulation of the geometric expectation bound without referencing an explicit
minimizer point: `𝔼[f(θ^T)] - ⨅ θ, f θ ≤ (1 - μ_D^2 μ / L)^{T - 1} (f(θ^1) - ⨅ θ, f θ + ...)`. -/
theorem integral_adaptive_stp_sub_ciInf_le (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hD : IsEuclideanSearchDistribution D μD) (hB : IsUnitBallSupported D)
    (hμD_lt : μD < 1) (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h) (hS : IsIIDSample P D s)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {T : ℕ} (hT : 2 ≤ T) :
    (∫ ω, f (θ T ω) ∂P) - ⨅ x, f x ≤ (1 - μD ^ 2 * μ / L) ^ (T - 1) *
      (f θ₁ - (⨅ x, f x) + L / 8 * (1 / (h ^ 2 * (1 - μD ^ 2 * μ / L) - 1))) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.mp hS).1
  have hbound := integral_adaptive_stp_sub_le hf hsc (isMinOn_uniqueMinimizer hsc)
    hD hB hμD_lt hh hS hθ hT
  have hint : Integrable (fun ω ↦ f (θ T ω)) P :=
    hθ.integrable_apply hf.continuous hsc.bddBelow (by omega)
  rwa [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    apply_uniqueMinimizer_eq_ciInf hsc] at hbound

omit [NeZero d] in
private lemma rate_eq_of_eq_div_sqrt (hμD_eq : μD = K / Real.sqrt d) :
    1 - μD ^ 2 * μ / L = 1 - μ * K ^ 2 / ((d : ℝ) * L) := by
  rw [hμD_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Explicit non-asymptotic bound when `μ_D = K / √d` and `h = 2 / √(1 - μ_D^2 μ / L)`:
`𝔼[f(θ^T) - f(θ*)] ≤ ((f(θ^1) - f(θ*) + L / 24) / (1 - μ K^2 / (d L))) * (1 - μ K^2 / (d L))^T`. -/
theorem integral_adaptive_stp_sub_le_of_eq_div_sqrt (hf : IsLSmooth L f)
    (hsc : IsStronglyConvex μ f) (hmin : IsMinOn f univ θStar)
    (hD : IsEuclideanSearchDistribution D μD) (hB : IsUnitBallSupported D)
    (hμD_lt : μD < 1) (hμD_eq : μD = K / Real.sqrt d)
    (hh : h = 2 / Real.sqrt (1 - μD ^ 2 * μ / L))
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {T : ℕ} (hT : 2 ≤ T) :
    ∫ ω, (f (θ T ω) - f θStar) ∂P ≤
      ((f θ₁ - f θStar + L / 24) / (1 - μ * K ^ 2 / ((d : ℝ) * L))) *
        (1 - μ * K ^ 2 / ((d : ℝ) * L)) ^ T := by
  set r := 1 - μD ^ 2 * μ / L
  have hr_pos : 0 < r := one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  have hh_lt : 1 / Real.sqrt r < h := by
    rw [hh]; exact div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr hr_pos)
  have hbound := integral_adaptive_stp_sub_le hf hsc hmin hD hB hμD_lt hh_lt hS hθ hT
  have hden : h ^ 2 * r - 1 = 3 := by
    rw [hh, div_pow, Real.sq_sqrt hr_pos.le, div_mul_cancel₀ _ hr_pos.ne']; norm_num
  have hpow : r ^ (T - 1) = r ^ T / r := by
    rw [eq_div_iff hr_pos.ne', ← pow_succ, show T - 1 + 1 = T by omega]
  have hr_eq : r = 1 - μ * K ^ 2 / ((d : ℝ) * L) := rate_eq_of_eq_div_sqrt hμD_eq
  calc ∫ ω, (f (θ T ω) - f θStar) ∂P
      ≤ r ^ (T - 1) * (f θ₁ - f θStar + L / 8 * (1 / (h ^ 2 * r - 1))) := hbound
    _ = ((f θ₁ - f θStar + L / 24) / r) * r ^ T := by rw [hden, hpow]; ring
    _ = ((f θ₁ - f θStar + L / 24) / (1 - μ * K ^ 2 / ((d : ℝ) * L))) *
          (1 - μ * K ^ 2 / ((d : ℝ) * L)) ^ T := by rw [hr_eq]

/-- Dimension-explicit `O((1 - μ K^2 / (d L))^T)` convergence rate in expectation when
`μ_D = K / √d` and `h = 2 / √(1 - μ_D^2 μ / L)`. -/
theorem integral_adaptive_stp_sub_isBigO_of_eq_div_sqrt (hf : IsLSmooth L f)
    (hsc : IsStronglyConvex μ f) (hmin : IsMinOn f univ θStar)
    (hD : IsEuclideanSearchDistribution D μD) (hB : IsUnitBallSupported D)
    (hμD_lt : μD < 1) (hμD_eq : μD = K / Real.sqrt d)
    (hh : h = 2 / Real.sqrt (1 - μD ^ 2 * μ / L))
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    (fun T : ℕ ↦ ∫ ω, (f (θ T ω) - f θStar) ∂P) =O[atTop]
      (fun T : ℕ ↦ (1 - μ * K ^ 2 / ((d : ℝ) * L)) ^ T) := by
  set r := 1 - μ * K ^ 2 / ((d : ℝ) * L)
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [← rate_eq_of_eq_div_sqrt hμD_eq]
    exact one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  refine IsBigO.of_bound ((f θ₁ - f θStar + L / 24) / r) (eventually_atTop.mpr ⟨2, fun T hT ↦ ?_⟩)
  have hnonneg : 0 ≤ ∫ ω, (f (θ T ω) - f θStar) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (isMinOn_iff.mp hmin (θ T ω) (mem_univ _))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (pow_nonneg hr_pos.le T)]
  exact integral_adaptive_stp_sub_le_of_eq_div_sqrt hf hsc hmin hD hB hμD_lt hμD_eq hh hS hθ hT

/-- Convergence of the expected objective value `𝔼[f(θ^T)]` to `⨅ θ, f θ` as `T → ∞`. -/
theorem tendsto_integral_adaptive_stp_ciInf (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hD : IsEuclideanSearchDistribution D μD) (hB : IsUnitBallSupported D)
    (hμD_lt : μD < 1) (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h)
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    Tendsto (fun T : ℕ ↦ ∫ ω, f (θ T ω) ∂P) atTop (𝓝 (⨅ x, f x)) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.mp hS).1
  set r := 1 - μD ^ 2 * μ / L
  have hr_pos : 0 < r := one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  have hr_lt : r < 1 := one_sub_sq_mul_div_lt_one hf hsc hD
  set C := f θ₁ - (⨅ x, f x) + L / 8 * (1 / (h ^ 2 * r - 1))
  have hgeom : Tendsto (fun k : ℕ ↦ r ^ (k + 2 - 1) * C) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).comp
      (tendsto_add_atTop_nat 1)).mul_const C)
  have hlim_sub : Tendsto (fun T : ℕ ↦ (∫ ω, f (θ T ω) ∂P) - ⨅ x, f x) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    refine squeeze_zero (fun k ↦ ?_)
      (fun k ↦ integral_adaptive_stp_sub_ciInf_le hf hsc hD hB hμD_lt hh hS hθ (by omega)) hgeom
    have hint : Integrable (fun ω ↦ f (θ (k + 2) ω)) P :=
      hθ.integrable_apply hf.continuous hsc.bddBelow (by omega)
    have hge := integral_mono (integrable_const _) hint fun ω ↦ ciInf_le hsc.bddBelow (θ (k + 2) ω)
    rw [integral_const, probReal_univ, one_smul] at hge; exact sub_nonneg.mpr hge
  simpa using hlim_sub.add_const (⨅ x, f x)

end ExpectationRate

/-! ### Section 5: Almost-sure geometric convergence rate -/

section AlmostSureRate

variable {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {D : Measure (EuclideanSpace ℝ (Fin d))} {L μ μD K h : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {θ₁ θStar : EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {hs : ∀ t ≥ 1, Measurable (s t)} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Almost-sure linear convergence rate of the adaptive STP algorithm for `L`-smooth, `μ`-strongly
convex objectives when `μ_D < 1` and `h > 1 / √(1 - μ_D^2 μ / L)`:
for every `sParam ∈ (0, 1)`, `f(θ^T) - f(θ*) = o((1 - sParam * μ_D^2 μ / L)^T)` almost surely. -/
theorem ae_adaptive_stp_sub_isLittleO_pow (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hmin : IsMinOn f univ θStar) (hD : IsEuclideanSearchDistribution D μD)
    (hB : IsUnitBallSupported D) (hμD_lt : μD < 1)
    (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h)
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ)
    {sParam : ℝ} (hsParam : sParam ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
      (fun T : ℕ ↦ (1 - sParam * (μD ^ 2 * μ / L)) ^ T) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.mp hS).1
  set β := μD ^ 2 * μ / L
  have hr_pos : 0 < 1 - β := one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  have hr_lt : 1 - β < 1 := one_sub_sq_mul_div_lt_one hf hsc hD
  have hβ_pos : 0 < β := by linarith
  set a := 1 - sParam * β
  have hr_lt_a : 1 - β < a := by dsimp only [a]; nlinarith [hsParam.2]
  have ha_pos : 0 < a := hr_pos.trans hr_lt_a
  set q := (1 - β) / a
  let g : ℕ → Ω → ℝ := fun k ω ↦ (f (θ (k + 2) ω) - f θStar) / a ^ (k + 2)
  have hg_int : ∀ k, Integrable (g k) P := fun k ↦
    ((hθ.integrable_apply hf.continuous hsc.bddBelow (by omega)).sub
      (integrable_const (f θStar))).div_const (a ^ (k + 2))
  have hg_nonneg : ∀ k, 0 ≤ᵐ[P] g k := fun k ↦ Eventually.of_forall fun ω ↦ div_nonneg
    (sub_nonneg.mpr (isMinOn_iff.mp hmin (θ (k + 2) ω) (mem_univ _))) (pow_pos ha_pos (k + 2)).le
  set C := f θ₁ - f θStar + L / 8 * (1 / (h ^ 2 * (1 - β) - 1))
  have hsum_int : Summable (fun k ↦ ∫ ω, g k ω ∂P) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦ div_nonneg
        (sub_nonneg.mpr (isMinOn_iff.mp hmin (θ (k + 2) ω) (mem_univ _)))
        (pow_pos ha_pos (k + 2)).le) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (div_pos hr_pos ha_pos).le
        ((div_lt_one ha_pos).mpr hr_lt_a)).mul_left (C * (1 - β) / a ^ 2))
    dsimp only [g]; rw [integral_div]
    have hdiv := div_le_div_of_nonneg_right
      (integral_adaptive_stp_sub_le hf hsc hmin hD hB hμD_lt hh hS hθ (T := k + 2) (by omega))
      (pow_pos ha_pos (k + 2)).le
    have halg : (1 - β) ^ (k + 2 - 1) * C / a ^ (k + 2) = (C * (1 - β) / a ^ 2) * q ^ k := by
      rw [show k + 2 - 1 = k + 1 by omega]; dsimp only [q]
      rw [div_pow, pow_succ (1 - β) k, show a ^ (k + 2) = a ^ k * a ^ 2 by ring]
      field_simp [ha_pos.ne', (pow_pos ha_pos k).ne']
    exact hdiv.trans_eq halg
  filter_upwards [MeasureTheory.ae_summable_of_nonneg_of_summable_integral hg_int hg_nonneg
    hsum_int] with ω hω_sum
  have htend : Tendsto (fun T : ℕ ↦ (f (θ T ω) - f θStar) / a ^ T) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).mp hω_sum.tendsto_atTop_zero
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [htend.eventually (Iio_mem_nhds hc)] with T hT_lt
  have haT_pos : 0 < a ^ T := pow_pos ha_pos T
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (isMinOn_iff.mp hmin (θ T ω) (mem_univ _))),
    Real.norm_of_nonneg haT_pos.le]
  exact ((div_lt_iff₀ haT_pos).mp hT_lt).le

/-- Simultaneous almost-sure linear convergence rate uniformly over all `sParam ∈ (0, 1)`. -/
theorem ae_forall_adaptive_stp_sub_isLittleO_pow (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hmin : IsMinOn f univ θStar) (hD : IsEuclideanSearchDistribution D μD)
    (hB : IsUnitBallSupported D) (hμD_lt : μD < 1)
    (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h)
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    ∀ᵐ ω ∂P, ∀ sParam ∈ Ioo (0 : ℝ) 1, (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
      (fun T : ℕ ↦ (1 - sParam * (μD ^ 2 * μ / L)) ^ T) := by
  set β := μD ^ 2 * μ / L
  have hr_pos : 0 < 1 - β := one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  have hr_lt : 1 - β < 1 := one_sub_sq_mul_div_lt_one hf hsc hD
  have hβ_pos : 0 < β := by linarith
  let sSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hsSeq_mem : ∀ n : ℕ, sSeq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos_den).mpr (by linarith)
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos_den
    exact ⟨by dsimp [sSeq]; linarith, by dsimp [sSeq]; linarith⟩
  have hae_seq := fun n ↦
    ae_adaptive_stp_sub_isLittleO_pow hf hsc hmin hD hB hμD_lt hh hS hθ (hsSeq_mem n)
  filter_upwards [ae_all_iff.mpr hae_seq] with ω hω sParam hsParam
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - sParam))
  have h1s_pos : 0 < 1 - sParam := sub_pos.mpr hsParam.2
  have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
  have hrec_lt : 1 / ((n : ℝ) + 2) < 1 - sParam := by
    rw [div_lt_iff₀ hn2_pos]
    linarith [(div_lt_iff₀' h1s_pos).mp (hn.trans (by linarith : (n : ℝ) < (n : ℝ) + 2))]
  have hs_lt : sParam < sSeq n := by dsimp [sSeq]; linarith
  have hbase_le : 1 - sSeq n * β ≤ 1 - sParam * β := by nlinarith
  have hbase_nonneg : 0 ≤ 1 - sSeq n * β := by nlinarith [(hsSeq_mem n).2]
  have hbase_pos : 0 ≤ 1 - sParam * β := by nlinarith [hsParam.2]
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [(isLittleO_iff.mp (hω n)) hc] with T hT
  rw [Real.norm_of_nonneg (pow_nonneg hbase_nonneg T)] at hT
  rw [Real.norm_of_nonneg (pow_nonneg hbase_pos T)]
  exact hT.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hbase_le T) hc.le)

/-- Dimension-explicit almost-sure linear convergence rate `o((1 - sParam * μ K^2 / (d L))^T)`
for every `sParam ∈ (0, 1)` when `μ_D = K / √d`. -/
theorem ae_adaptive_stp_sub_isLittleO_pow_of_eq_div_sqrt (hf : IsLSmooth L f)
    (hsc : IsStronglyConvex μ f) (hmin : IsMinOn f univ θStar)
    (hD : IsEuclideanSearchDistribution D μD) (hB : IsUnitBallSupported D)
    (hμD_lt : μD < 1) (hμD_eq : μD = K / Real.sqrt d)
    (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h)
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ)
    {sParam : ℝ} (hsParam : sParam ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
      (fun T : ℕ ↦ (1 - sParam * (μ * K ^ 2 / ((d : ℝ) * L))) ^ T) := by
  have hrate : μD ^ 2 * μ / L = μ * K ^ 2 / ((d : ℝ) * L) := by
    rw [hμD_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  simpa only [hrate] using
    ae_adaptive_stp_sub_isLittleO_pow hf hsc hmin hD hB hμD_lt hh hS hθ hsParam

/-- Almost-sure convergence of `f(θ^T)` to the global infimum `⨅ θ, f θ` under adaptive STP. -/
theorem ae_tendsto_adaptive_stp_ciInf (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hD : IsEuclideanSearchDistribution D μD) (hB : IsUnitBallSupported D)
    (hμD_lt : μD < 1) (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h)
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ f (θ T ω)) atTop (𝓝 (⨅ x, f x)) := by
  have hs_half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set β := μD ^ 2 * μ / L
  have hr_pos : 0 < 1 - β := one_sub_sq_mul_div_pos hf hsc hD hμD_lt
  have hr_lt : 1 - β < 1 := one_sub_sq_mul_div_lt_one hf hsc hD
  set a := 1 - (1 / 2 : ℝ) * β
  have ha_pos : 0 ≤ a := by dsimp [a]; linarith
  have ha_tend := tendsto_pow_atTop_nhds_zero_of_lt_one ha_pos (by dsimp [a]; linarith)
  filter_upwards [ae_adaptive_stp_sub_isLittleO_pow hf hsc (isMinOn_uniqueMinimizer hsc)
    hD hB hμD_lt hh hS hθ hs_half] with ω hω
  have hsub_tend : Tendsto (fun T : ℕ ↦ f (θ T ω) - f (uniqueMinimizer hsc)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(isLittleO_iff.mp hω) zero_lt_one,
      ha_tend.eventually (Iio_mem_nhds hε)] with T hT1 hT2
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg ha_pos T)] at hT1
    rw [dist_zero_right]; exact hT1.trans_lt hT2
  rw [← apply_uniqueMinimizer_eq_ciInf hsc]
  simpa using hsub_tend.add_const (f (uniqueMinimizer hsc))

/-- Almost-sure convergence of `θ^T` to `uniqueMinimizer hsc` in `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_tendsto_adaptive_stp_uniqueMinimizer (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f)
    (hD : IsEuclideanSearchDistribution D μD) (hB : IsUnitBallSupported D)
    (hμD_lt : μD < 1) (hh : 1 / Real.sqrt (1 - μD ^ 2 * μ / L) < h)
    (hS : IsIIDSample P D s) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ θ T ω) atTop (𝓝 (uniqueMinimizer hsc)) := by
  have hμ_pos : 0 < μ := (isStronglyConvex_iff.mp hsc).1
  filter_upwards [ae_tendsto_adaptive_stp_ciInf hf hsc hD hB hμD_lt hh hS hθ] with ω hω
  rw [← apply_uniqueMinimizer_eq_ciInf hsc] at hω
  have hupper : Tendsto (fun T : ℕ ↦ (f (θ T ω) - f (uniqueMinimizer hsc)) / (μ / 2))
      atTop (𝓝 0) := by simpa using (hω.sub_const (f (uniqueMinimizer hsc))).div_const (μ / 2)
  have hnorm_sq_tend : Tendsto (fun T : ℕ ↦ ‖θ T ω - uniqueMinimizer hsc‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun T ↦ ?_) hupper
    have hdiv := div_le_div_of_nonneg_right
      (hsc.strongConvexOn.half_mul_norm_sub_sq_le_of_isMin (isMinOn_uniqueMinimizer hsc) (θ T ω))
      (half_pos hμ_pos).le
    rwa [mul_div_cancel_left₀ _ (half_pos hμ_pos).ne'] at hdiv
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tend
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hrt)

end AlmostSureRate

/-! ### Section 6: Non-degenerate two-dimensional benchmark instantiation -/

section BenchmarkWitness

private noncomputable def benchmarkObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 / 2 * ‖x‖ ^ 2
private noncomputable def benchmarkBasis0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def benchmarkBasis1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
private noncomputable def benchmarkMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac benchmarkBasis0 + (1 / 2 : ℝ≥0∞) • Measure.dirac benchmarkBasis1

private lemma isProbabilityMeasure_benchmarkMeasure : IsProbabilityMeasure benchmarkMeasure := by
  refine ⟨?_⟩
  simp only [benchmarkMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma isLSmooth_and_isStronglyConvex_benchmarkObjective :
    IsLSmooth 1 benchmarkObjective ∧ IsStronglyConvex 1 benchmarkObjective ∧
      IsMinOn benchmarkObjective univ 0 := by
  have hdiff : Differentiable ℝ benchmarkObjective := fun x ↦
    (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [benchmarkObjective])
  have hgrad : ∀ x, ∇ benchmarkObjective x = x := fun x ↦ by
    have hEq : benchmarkObjective = fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * ‖y‖ ^ 2 + 0 :=
      funext fun y ↦ by simp [benchmarkObjective]
    simpa [hEq] using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) 1 0 x
  refine ⟨isLSmooth_iff.mpr ⟨hdiff, fun x y ↦ by simp [hgrad]⟩,
    isStronglyConvex_iff.mpr ⟨zero_lt_one, hdiff, fun x y ↦ ?_⟩, fun x _ ↦ ?_⟩
  · rw [hgrad, benchmarkObjective, benchmarkObjective, inner_sub_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm x y]; linarith
  · change 1 / 2 * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 / 2 * ‖x‖ ^ 2
    rw [norm_zero]; nlinarith [sq_nonneg ‖x‖]

/-- Non-degenerate two-dimensional benchmark witness (`d = 2`) jointly instantiating all
assumptions of the strongly convex adaptive STP convergence theorems (`L = μ = 1`,
`μ_D = 1 / 2 = (1 / √2) / √2 < 1`, `θ₁ ≠ θ*`, and infinite-product `stpAdaptiveIterate`). -/
theorem exists_stronglyConvex_adaptive_stp_benchmark :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (D : Measure (EuclideanSpace ℝ (Fin 2)))
      (θ₁ θStar : EuclideanSpace ℝ (Fin 2)) (h : ℝ),
      θ₁ ≠ θStar ∧ IsLSmooth 1 f ∧ IsStronglyConvex 1 f ∧ IsMinOn f univ θStar ∧
      IsEuclideanSearchDistribution D (1 / 2) ∧ IsUnitBallSupported D ∧
      (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) = (1 / Real.sqrt 2) / Real.sqrt 2 ∧
      h = 2 / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 * 1 / 1) ∧
      (∀ᵐ ω ∂canonicalMeasure D, ∀ sParam ∈ Ioo (0 : ℝ) 1,
        (fun T : ℕ ↦ f (stpAdaptiveIterate f 1 h θ₁ canonicalDirections T ω) - f θStar) =o[atTop]
          (fun T : ℕ ↦ (1 - sParam * ((1 : ℝ) * (1 / Real.sqrt 2) ^ 2 / ((2 : ℝ) * 1))) ^ T)) ∧
      ((fun T : ℕ ↦ ∫ ω, (f (stpAdaptiveIterate f 1 h θ₁ canonicalDirections T ω) - f θStar)
        ∂canonicalMeasure D) =O[atTop]
        (fun T : ℕ ↦ (1 - (1 : ℝ) * (1 / Real.sqrt 2) ^ 2 / ((2 : ℝ) * 1)) ^ T)) := by
  let : IsProbabilityMeasure benchmarkMeasure := isProbabilityMeasure_benchmarkMeasure
  obtain ⟨hf, hsc, hmin⟩ := isLSmooth_and_isStronglyConvex_benchmarkObjective
  have hb0_norm : ‖benchmarkBasis0‖ = 1 := by simp [benchmarkBasis0]
  have hb1_norm : ‖benchmarkBasis1‖ = 1 := by simp [benchmarkBasis1]
  have hb0_ne : benchmarkBasis0 ≠ 0 := fun h0 ↦ by simp [h0] at hb0_norm
  have hB : IsUnitBallSupported benchmarkMeasure := by
    rw [isUnitBallSupported_iff, ae_iff]; simp [benchmarkMeasure, hb0_norm, hb1_norm]
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hD : IsEuclideanSearchDistribution benchmarkMeasure (1 / 2) := by
    rw [isEuclideanSearchDistribution_iff, isSearchDistribution_iff]
    refine ⟨this, integrable_norm_sq_of_isUnitBallSupported hB, isVectorNorm_normSeminorm 2,
      by norm_num, fun v ↦ ?_⟩
    rw [coe_normSeminorm]
    have hint0 := (integrable_dirac (f := fun s : EuclideanSpace ℝ (Fin 2) ↦ |⟪v, s⟫|)
      (a := benchmarkBasis0) eNorm_lt_top).smul_measure hhalf_ne
    have hint1 := (integrable_dirac (f := fun s : EuclideanSpace ℝ (Fin 2) ↦ |⟪v, s⟫|)
      (a := benchmarkBasis1) eNorm_lt_top).smul_measure hhalf_ne
    have hint_eval : ∫ s, |⟪v, s⟫| ∂benchmarkMeasure =
        1 / 2 * (|⟪v, benchmarkBasis0⟫| + |⟪v, benchmarkBasis1⟫|) := by
      simp only [benchmarkMeasure]; rw [integral_add_measure hint0 hint1, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]; simp; ring
    rw [hint_eval, show ⟪v, benchmarkBasis0⟫ = v 0 by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [benchmarkBasis0],
      show ⟪v, benchmarkBasis1⟫ = v 1 by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [benchmarkBasis1]]
    have hnorm_sq : ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hsum_sq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
    nlinarith [norm_nonneg v, add_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
  set h := 2 / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 * 1 / 1)
  have hμD_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hK_eq : (1 / 2 : ℝ) = (1 / Real.sqrt 2) / Real.sqrt 2 := by
    rw [div_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs_meas := (isIIDSample_iff.mp (isIIDSample_canonical benchmarkMeasure)).2.2.1
  have hθ := isAdaptiveSTPTrajectory_stpAdaptiveIterate hf.continuous 1 h
    benchmarkBasis0 canonicalDirections hs_meas
  have hS := isIIDSample_canonical benchmarkMeasure
  have hh_gt : 1 / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 * 1 / 1) < h :=
    div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr (by norm_num))
  have hae := ae_forall_adaptive_stp_sub_isLittleO_pow hf hsc hmin hD hB hμD_lt hh_gt hS hθ
  have hrate_eq : (1 / 2 : ℝ) ^ 2 * 1 / 1 =
      (1 : ℝ) * (1 / Real.sqrt 2) ^ 2 / ((2 : ℝ) * 1) := by
    rw [show (1 / Real.sqrt 2) ^ 2 = 1 / 2 by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]; norm_num
  have hbigO := integral_adaptive_stp_sub_isBigO_of_eq_div_sqrt hf hsc hmin hD hB
    hμD_lt (K := 1 / Real.sqrt 2) (by simpa using hK_eq) rfl hS hθ
  exact ⟨benchmarkObjective, benchmarkMeasure, benchmarkBasis0, 0, h, hb0_ne, hf, hsc, hmin,
    hD, hB, hμD_lt, hK_eq, rfl, by simpa only [hrate_eq] using hae, by simpa using hbigO⟩

end BenchmarkWitness

end Papers.arxiv_2501_13886
