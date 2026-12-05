module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19036.AdvectionDiffusion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Initial Data Regularity, Fourier Coefficient Decay, and the 1-Periodic Bump

This module formalizes the initial Fourier coefficient map, piecewise-smoothness regularity
classes `PiecewiseContinuousOn` and `PiecewiseContDiffSuccOn`, the $O(|\eta|^{-p})$ coefficient
decay bound, absolute and uniform convergence for every $p \ge 1$ (via integration by parts and
Parseval's identity in $L^2([0, P])$), real-valuedness and pure-advection translation of the
Fourier series solution, a sharp $p = 1$ non-$C^1$ witness (`periodicTriangleWave`), and the
$1$-periodic $C^\infty$ bump initial condition `periodicBump` from `arXiv:2503.19036`.

## Main declarations

* `initialFourierCoeff`, `initialFourierCoeff_eq_fourierCoeffOn`,
  `initialFourierCoeff_eq_fourierCoeff`, `initialFourierCoeff_ofReal_neg`:
  Fourier coefficients of $P$-periodic initial data and conjugate symmetry for real data.
* `PiecewiseContinuousOn`, `PiecewiseContDiffSuccOn`, `ContDiff.piecewiseContDiffSuccOn`:
  piecewise continuity of $\partial_x^p u_0$ paired with global $C^{p-1}$ regularity.
* `fourierCoeffOn_iteratedDeriv_of_piecewiseContDiffSuccOn`,
  `exists_abs_pow_mul_norm_initialFourierCoeff_le`,
  `isBigO_initialFourierCoeff_of_piecewiseContDiffSuccOn`:
  $O(|\eta|^{-p})$ Fourier decay under `PiecewiseContDiffSuccOn`.
* `summable_norm_initialFourierCoeff_of_piecewiseContDiffSuccOn`,
  `summable_modalAmplitude_mul_spatialFourierMode_of_piecewiseContDiffSuccOn`,
  `tendstoUniformly_fourierPartialSumSolution_initialFourierCoeff`,
  `fourierSolutionSeries_zero_nu_initialFourierCoeff`,
  `fourierSolutionSeries_ofReal_eq_re`:
  absolute and uniform convergence for every $p \ge 1$, exact initial-datum reproduction, pure
  advection translation at $\nu = 0$, and real-valuedness for real initial data.
* `periodicTriangleWave`, `piecewiseContDiffSuccOn_periodicTriangleWave`:
  a sharp $p = 1$ witness that is piecewise $C^1$ yet not differentiable at $0$.
* `periodicBump`, `periodic_periodicBump`, `contDiff_periodicBump`,
  `exists_abs_pow_mul_norm_initialFourierCoeff_periodicBump_le`,
  `tendstoUniformly_fourierPartialSumSolution_periodicBump`:
  the $1$-periodic $C^\infty$ bump function and super-polynomial Fourier decay.

All theorems in this module are proved under standard Lean axioms.

## Source correspondence

* `main.tex`, Section 2:
  * Initial Fourier coefficients — `initialFourierCoeff`,
    `initialFourierCoeff_eq_fourierCoeffOn`, `initialFourierCoeff_eq_fourierCoeff`.
  * Coefficient decay $b_\eta(0) = O(|\eta|^{-p})$ and $p \ge 1$ absolute/uniform convergence —
    `PiecewiseContinuousOn`, `PiecewiseContDiffSuccOn`,
    `exists_abs_pow_mul_norm_initialFourierCoeff_le`,
    `isBigO_initialFourierCoeff_of_piecewiseContDiffSuccOn`,
    `summable_norm_initialFourierCoeff_of_piecewiseContDiffSuccOn`,
    `tendstoUniformly_fourierPartialSumSolution_initialFourierCoeff`,
    `fourierSolutionSeries_zero_nu_initialFourierCoeff`.
* `main.tex`, Section 8:
  * Smooth $1$-periodic bump initial condition and partial-sum approximation — `periodicBump`,
    `contDiff_periodicBump`, `exists_abs_pow_mul_norm_initialFourierCoeff_periodicBump_le`,
    `tendstoUniformly_fourierPartialSumSolution_periodicBump`.

## Formalization Notes

None for the statements formalized in this module.
-/

@[expose] public section

noncomputable section

open scoped Topology Interval ComplexConjugate
open Filter MeasureTheory Set

namespace Papers.arxiv_2503_19036

/-! ### 1. Initial Fourier Coefficients and Piecewise Regularity Classes -/

/-- Fourier series coefficients of the `P`-periodic initial datum `u₀`. -/
def initialFourierCoeff (P : ℝ) (u₀ : ℝ → ℂ) (η : ℤ) : ℂ :=
  (1 / (P : ℂ)) * ∫ x in (0 : ℝ)..P,
    u₀ x * Complex.exp (-Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (x : ℂ))

/-- Function-level definitional formula for `initialFourierCoeff`. -/
theorem initialFourierCoeff_def (P : ℝ) (u₀ : ℝ → ℂ) :
    initialFourierCoeff P u₀ = fun η : ℤ ↦ (1 / (P : ℂ)) * ∫ x in (0 : ℝ)..P,
      u₀ x * Complex.exp (-Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (x : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `initialFourierCoeff`. -/
@[simp, grind =]
theorem initialFourierCoeff_apply (P : ℝ) (u₀ : ℝ → ℂ) (η : ℤ) :
    initialFourierCoeff P u₀ η = (1 / (P : ℂ)) * ∫ x in (0 : ℝ)..P,
      u₀ x * Complex.exp (-Complex.I * (2 * Real.pi * (η : ℂ) / (P : ℂ)) * (x : ℂ)) :=
  rfl

/-- Identification of `initialFourierCoeff` with Mathlib's `fourierCoeffOn` on `(0, P]`. -/
theorem initialFourierCoeff_eq_fourierCoeffOn {P : ℝ} (hP : 0 < P) (u₀ : ℝ → ℂ) (η : ℤ) :
    initialFourierCoeff P u₀ η = fourierCoeffOn hP u₀ η := by
  rw [initialFourierCoeff_apply, fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul]
  simp only [one_div, Complex.ofReal_inv]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, mul_comm]
  congr 2; push_cast; ring

/-- Identification of `initialFourierCoeff` with `fourierCoeff` on `AddCircle P` for `P`-periodic
`u₀`. -/
theorem initialFourierCoeff_eq_fourierCoeff {P : ℝ} [hP : Fact (0 < P)] {u₀ : ℝ → ℂ}
    (hper : Function.Periodic u₀ P) (η : ℤ) :
    initialFourierCoeff P u₀ η = fourierCoeff hper.lift η := by
  rw [initialFourierCoeff_eq_fourierCoeffOn hP.out, TauCeti.fourierCoeff_eq_fourierCoeffOn 0]
  simp only [zero_add]
  congr 1

/-- Conjugate symmetry of Fourier coefficients for real-valued initial data. -/
theorem initialFourierCoeff_ofReal_neg (P : ℝ) (u₀ : ℝ → ℝ) (η : ℤ) :
    initialFourierCoeff P (fun x ↦ (u₀ x : ℂ)) (-η) =
      starRingEnd ℂ (initialFourierCoeff P (fun x ↦ (u₀ x : ℂ)) η) := by
  simp only [initialFourierCoeff_apply, map_mul, map_div₀, map_one, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1
  congr 1
  ext x
  rw [← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, map_div₀, map_intCast, Int.cast_neg, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat]
  ring

/-- A function `g : ℝ → ℂ` is piecewise continuous on `[a, b]` (`a < b`) if there is a finite
strictly increasing partition `a = t₀ < t₁ < ... < tₖ = b` (`k ≥ 1`) such that on each open
subinterval `(tⱼ, tⱼ₊₁)`, `g` agrees with a function continuous on `[tⱼ, tⱼ₊₁]`. -/
def PiecewiseContinuousOn (g : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (t : Fin (k + 1) → ℝ),
    StrictMono t ∧ t 0 = a ∧ t (Fin.last k) = b ∧
      ∀ j : Fin k, ∃ h : ℝ → ℂ,
        ContinuousOn h (Set.Icc (t j.castSucc) (t j.succ)) ∧
        Set.EqOn g h (Set.Ioo (t j.castSucc) (t j.succ))

/-- A function `u₀ : ℝ → ℂ` has continuous derivatives up to order `m` and a piecewise continuous
`(m + 1)`-st derivative on `[a, b]` if `u₀` is `C^m` on `ℝ` and there is a finite partition of
`[a, b]` on whose open subintervals `iteratedDeriv m u₀` is differentiable with derivative
extending continuously to each closed subinterval. -/
def PiecewiseContDiffSuccOn (m : ℕ) (u₀ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ContDiff ℝ m u₀ ∧
    ∃ (k : ℕ) (_ : 0 < k) (t : Fin (k + 1) → ℝ),
      StrictMono t ∧ t 0 = a ∧ t (Fin.last k) = b ∧
        ∀ j : Fin k,
          (∀ x ∈ Set.Ioo (t j.castSucc) (t j.succ),
            DifferentiableAt ℝ (iteratedDeriv m u₀) x) ∧
          ∃ h : ℝ → ℂ,
            ContinuousOn h (Set.Icc (t j.castSucc) (t j.succ)) ∧
            Set.EqOn (iteratedDeriv (m + 1) u₀) h (Set.Ioo (t j.castSucc) (t j.succ))

/-- Any globally `C^(m + 1)` function satisfies `PiecewiseContDiffSuccOn m` on every nontrivial
interval `[a, b]`. -/
theorem ContDiff.piecewiseContDiffSuccOn {m : ℕ} {u₀ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hu : ContDiff ℝ (m + 1) u₀) : PiecewiseContDiffSuccOn m u₀ a b := by
  refine ⟨hu.of_le (by exact_mod_cast Nat.le_succ m), 1, Nat.one_pos, ![a, b], ?_, rfl, rfl,
    fun j ↦ ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j
    exact hab
  · fin_cases j
    have hlt : (m : WithTop ℕ∞) < (m + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self m
    refine ⟨fun x _ ↦ (hu.differentiable_iteratedDeriv m hlt) x,
      iteratedDeriv (m + 1) u₀,
      (hu.continuous_iteratedDeriv (m + 1) le_rfl).continuousOn, fun _ _ ↦ rfl⟩

/-- Every `PiecewiseContDiffSuccOn m` function has piecewise continuous `(m + 1)`-st derivative on
the same interval. -/
theorem PiecewiseContDiffSuccOn.piecewiseContinuousOn {m : ℕ} {u₀ : ℝ → ℂ} {a b : ℝ}
    (h : PiecewiseContDiffSuccOn m u₀ a b) :
    PiecewiseContinuousOn (iteratedDeriv (m + 1) u₀) a b := by
  rcases h with ⟨_, k, hk, t, hmono, ht0, htk, hp⟩
  exact ⟨k, hk, t, hmono, ht0, htk, fun j ↦ (hp j).2⟩

private lemma piecewiseContinuousOn_properties {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hg : PiecewiseContinuousOn g a b) :
    IntervalIntegrable g volume a b ∧
      MemLp g 2 (volume.restrict (Set.Ioc a b)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), ‖g x‖ ≤ M := by
  rcases hg with ⟨k, hk, t, hmono, rfl, rfl, hp⟩
  choose h hcont heq using hp
  have hbound : ∀ j : Fin k, ∃ Mj : ℝ, ∀ x ∈ Set.Icc (t j.castSucc) (t j.succ), ‖h j x‖ ≤ Mj :=
    fun j ↦ isCompact_Icc.exists_bound_of_continuousOn (hcont j)
  choose M hM using hbound
  let Mmax : ℝ := ∑ j : Fin k, max (M j) 0
  have hMmax : 0 ≤ Mmax := Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hMj : ∀ j : Fin k, ∀ x ∈ Set.Icc (t j.castSucc) (t j.succ), ‖h j x‖ ≤ Mmax := fun j x hx ↦
    (hM j x hx).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (f := fun i : Fin k ↦ max (M i) 0) (fun i _ ↦ le_max_right _ _) (Finset.mem_univ j)))
  let gclean : ℝ → ℂ := fun x ↦
    ∑ j : Fin k, (Set.Ioo (t j.castSucc) (t j.succ)).indicator (h j) x
  have hdisj :
      Pairwise (Function.onFun Disjoint fun j : Fin k ↦ Set.Ioo (t j.castSucc) (t j.succ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · linarith [hxi.2, hxj.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [hxj.2, hxi.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  have hgclean_meas : AEStronglyMeasurable gclean volume := by
    have hterm : ∀ j : Fin k,
        AEStronglyMeasurable
          (fun x ↦ (Set.Ioo (t j.castSucc) (t j.succ)).indicator (h j) x) volume := fun j ↦
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (((hcont j).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hterm j
  have hgclean_bound : ∀ x : ℝ, ‖gclean x‖ ≤ Mmax := fun x ↦ by
    by_cases hx : ∃ j : Fin k, x ∈ Set.Ioo (t j.castSucc) (t j.succ)
    · rcases hx with ⟨j₀, hj₀⟩
      have hval : gclean x = h j₀ x := by
        simp only [gclean]
        rw [Finset.sum_eq_single j₀ (fun j _ hne ↦
          Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hj₀) _)
          (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), Set.indicator_of_mem hj₀]
      rw [hval]
      exact hMj j₀ x (Set.Ioo_subset_Icc_self hj₀)
    · push Not at hx
      rw [show gclean x = 0 from Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hx j) _,
        norm_zero]
      exact hMmax
  have hae_eq : g =ᵐ[volume.restrict (Set.Ioc (t 0) (t (Fin.last k)))] gclean := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hS0 : ∀ᵐ x ∂volume, x ∉ (Finset.image t Finset.univ : Set ℝ) := by
      rw [ae_iff]; simp only [Classical.not_not]
      exact (Finset.finite_toSet (Finset.image t Finset.univ)).measure_zero volume
    filter_upwards [hS0] with x hxS hxIoc
    have hnot : ∀ i : Fin (k + 1), x ≠ t i := fun i hi ↦
      hxS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
    let A : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ x < t i
    have hAne : A.Nonempty := ⟨Fin.last k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_ne hxIoc.2 (hnot (Fin.last k))⟩⟩
    let imin := A.min' hAne
    have hxmin : x < t imin := (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
    have himin_pos : 0 < imin := by
      rcases eq_or_ne imin 0 with h0 | hne
      · exfalso; rw [h0] at hxmin; linarith [hxIoc.1]
      · exact Fin.pos_of_ne_zero hne
    let j₀ : Fin k := ⟨imin.1 - 1, by omega⟩
    have hj_succ : j₀.succ = imin := by
      ext; change imin.1 - 1 + 1 = imin.1; have hpos : 0 < imin.1 := himin_pos; omega
    have hj_lt : j₀.castSucc < imin := hj_succ ▸ Fin.castSucc_lt_succ
    have hj_le : t j₀.castSucc ≤ x := by
      simpa [A] using fun hmem ↦ not_le_of_gt hj_lt (Finset.min'_le A _ hmem)
    have hj₀ : x ∈ Set.Ioo (t j₀.castSucc) (t j₀.succ) :=
      ⟨lt_of_le_of_ne hj_le (hnot j₀.castSucc).symm, by rwa [hj_succ]⟩
    have hval : gclean x = h j₀ x := by
      simp only [gclean]
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hj₀) _)
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), Set.indicator_of_mem hj₀]
    exact (heq j₀ hj₀).trans hval.symm
  have hmemLp : MemLp g 2 (volume.restrict (Set.Ioc (t 0) (t (Fin.last k)))) :=
    (MemLp.of_bound hgclean_meas.restrict Mmax (ae_of_all _ hgclean_bound)).ae_eq hae_eq.symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hmemLp.integrable one_le_two),
    hmemLp, Mmax, hMmax, ?_⟩
  filter_upwards [hae_eq] with x hx
  rw [hx]
  exact hgclean_bound x

private lemma norm_fourierCoeffOn_le_of_ae_bound {P : ℝ} (hP : 0 < P) {g : ℝ → ℂ} {M : ℝ}
    (_hM0 : 0 ≤ M) (hM : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 P)), ‖g x‖ ≤ M) (η : ℤ) :
    ‖fourierCoeffOn hP g η‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, norm_mul, one_div,
    Complex.ofReal_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
  have hint_le : ‖∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) • g x‖ ≤ M * P := by
    rw [intervalIntegral.integral_of_le hP.le]
    calc
      ‖∫ x in Set.Ioc (0 : ℝ) P, fourier (-η) (x : AddCircle P) • g x‖
        ≤ ∫ x in Set.Ioc (0 : ℝ) P, ‖fourier (-η) (x : AddCircle P) • g x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) P, M := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrableOn_const (by simp)) ?_
          filter_upwards [hM] with x hx
          have hfn : ‖fourier (-η) (x : AddCircle P)‖ = 1 := by
            rw [fourier_coe_apply, Complex.norm_exp]
            have hre : (2 * ↑Real.pi * Complex.I * ↑(-η) * ↑x / ↑P).re = 0 := by
              rw [show (2 * ↑Real.pi * Complex.I * ↑(-η) * ↑x / ↑P : ℂ) =
                  Complex.I * ((2 * Real.pi * (-η : ℝ) * x / P : ℝ) : ℂ) by push_cast; ring,
                Complex.I_mul_re, Complex.ofReal_im, neg_zero]
            rw [hre, Real.exp_zero]
          rw [norm_smul, hfn, one_mul]
          exact hx
      _ = M * P := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hP.le, sub_zero, mul_comm]
  calc
    P⁻¹ * ‖∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) • g x‖
      ≤ P⁻¹ * (M * P) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hP.le)
    _ = M := by field_simp

/-- Zero-order (`p = 0`) Fourier coefficient bound for piecewise continuous functions on
`[0, P]`. -/
theorem norm_initialFourierCoeff_le_of_piecewiseContinuousOn {P : ℝ} (hP : 0 < P) {u₀ : ℝ → ℂ}
    (hu : PiecewiseContinuousOn u₀ 0 P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℤ, ‖initialFourierCoeff P u₀ η‖ ≤ C := by
  obtain ⟨_, _, M, hM0, hM⟩ := piecewiseContinuousOn_properties hP hu
  exact ⟨M, hM0, fun η ↦ by
    rw [initialFourierCoeff_eq_fourierCoeffOn hP]
    exact norm_fourierCoeffOn_le_of_ae_bound hP hM0 hM η⟩

/-- Integration-by-parts identity for a `P`-periodic function with continuous `m`-th derivative
and piecewise continuous `(m + 1)`-st derivative on `[0, P]`. -/
theorem fourierCoeffOn_iteratedDeriv_of_piecewiseContDiffSuccOn {P : ℝ} (hP : 0 < P)
    {m : ℕ} {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P)
    (hu : PiecewiseContDiffSuccOn m u₀ 0 P) (η : ℤ) :
    fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η =
      (2 * Real.pi * Complex.I * η / P) ^ (m + 1) * initialFourierCoeff P u₀ η := by
  let _ : Fact (0 < P) := ⟨hP⟩
  have hcm : ContDiff ℝ m u₀ := hu.1
  have hm_coeff : fourierCoeffOn hP (iteratedDeriv m u₀) η =
      (2 * Real.pi * Complex.I * η / P) ^ m * initialFourierCoeff P u₀ η := by
    rw [initialFourierCoeff_eq_fourierCoeffOn hP]
    convert TauCeti.fourierCoeffOn_iteratedDeriv hcm hper 0 η le_rfl using 2 <;> simp [zero_add]
  rcases hu with ⟨_, k, hk, t, hmono, ht0, htk, hp⟩
  have hint_g : IntervalIntegrable (iteratedDeriv (m + 1) u₀) volume 0 P :=
    (piecewiseContinuousOn_properties hP ⟨k, hk, t, hmono, ht0, htk, fun j ↦ (hp j).2⟩).1
  let f : ℝ → ℂ := iteratedDeriv m u₀
  let g : ℝ → ℂ := iteratedDeriv (m + 1) u₀
  have hf_cont : Continuous f := hcm.continuous_iteratedDeriv m le_rfl
  let t' : ℕ → ℝ := fun i ↦ if hi : i ≤ k then t ⟨i, Nat.lt_succ_of_le hi⟩ else t (Fin.last k)
  have ht'_val : ∀ (i : ℕ) (hi : i ≤ k), t' i = t ⟨i, Nat.lt_succ_of_le hi⟩ := fun i hi ↦ by
    simp [t', hi]
  have ht'0 : t' 0 = 0 := (ht'_val 0 (Nat.zero_le k)).trans ht0
  have ht'k : t' k = P := (ht'_val k le_rfl).trans htk
  have ht'_mem : ∀ {i : ℕ} (hi : i ≤ k), t' i ∈ Set.Icc 0 P := fun {i} hi ↦ by
    rw [ht'_val i hi, ← ht0, ← htk]
    exact ⟨hmono.monotone (Fin.zero_le _), hmono.monotone (Fin.le_last _)⟩
  have hint_sub : ∀ {i : ℕ} (hi : i < k), IntervalIntegrable g volume (t' i) (t' (i + 1)) :=
    fun {i} hi ↦ hint_g.mono_set (by
      rw [Set.uIcc_of_le hP.le]
      exact Set.uIcc_subset_Icc (ht'_mem (le_of_lt hi)) (ht'_mem hi))
  have hcont_four : Continuous fun x : ℝ ↦ fourier (-η) (x : AddCircle P) :=
    (fourier (-η)).continuous.comp (AddCircle.continuous_mk' P)
  have hpiece : ∀ i ∈ Finset.range k,
      ∫ x in t' i..t' (i + 1), fourier (-η) (x : AddCircle P) * g x =
        fourier (-η) (t' (i + 1) : AddCircle P) * f (t' (i + 1)) -
          fourier (-η) (t' i : AddCircle P) * f (t' i) -
          ∫ x in t' i..t' (i + 1),
            (-2 * Real.pi * Complex.I * η / P) * fourier (-η) (x : AddCircle P) * f x := by
    intro i hi'
    have hi : i < k := Finset.mem_range.mp hi'
    let j : Fin k := ⟨i, hi⟩
    have ha : t' i = t j.castSucc := ht'_val i (le_of_lt hi)
    have hb : t' (i + 1) = t j.succ := ht'_val (i + 1) hi
    have hab : t' i < t' (i + 1) := by rw [ha, hb]; exact hmono Fin.castSucc_lt_succ
    have hdiff : ∀ x ∈ Set.Ioo (min (t' i) (t' (i + 1))) (max (t' i) (t' (i + 1))),
        HasDerivAt f (g x) x := by
      intro x hx
      rw [min_eq_left hab.le, max_eq_right hab.le, ha, hb] at hx
      change HasDerivAt (iteratedDeriv m u₀) (iteratedDeriv (m + 1) u₀ x) x
      rw [iteratedDeriv_succ]
      exact ((hp j).1 x hx).hasDerivAt
    have hint_u' : IntervalIntegrable
        (fun x ↦ (-2 * Real.pi * Complex.I * η / P) * fourier (-η) (x : AddCircle P))
        volume (t' i) (t' (i + 1)) :=
      (continuous_const.mul hcont_four).intervalIntegrable _ _
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcont_four.continuousOn
      hf_cont.continuousOn (fun x _ ↦ hasDerivAt_fourier_neg P η x) hdiff hint_u' (hint_sub hi)
  have hsum_g :
      ∑ i ∈ Finset.range k, ∫ x in t' i..t' (i + 1), fourier (-η) (x : AddCircle P) * g x =
        ∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) * g x := by
    have hsum_eq := intervalIntegral.sum_integral_adjacent_intervals (a := t') (n := k)
      (f := fun x ↦ fourier (-η) (x : AddCircle P) * g x) fun i hi ↦
        (hint_sub hi).continuousOn_mul hcont_four.continuousOn
    simpa [ht'0, ht'k] using hsum_eq
  have hsum_f :
      ∑ i ∈ Finset.range k, ∫ x in t' i..t' (i + 1),
          (-2 * Real.pi * Complex.I * η / P) * fourier (-η) (x : AddCircle P) * f x =
        (-2 * Real.pi * Complex.I * η / P) *
          ∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) * f x := by
    have hconst : ∀ i,
        ∫ x in t' i..t' (i + 1),
            (-2 * Real.pi * Complex.I * η / P) * fourier (-η) (x : AddCircle P) * f x =
          (-2 * Real.pi * Complex.I * η / P) *
            ∫ x in t' i..t' (i + 1), fourier (-η) (x : AddCircle P) * f x := fun i ↦ by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with x; ring
    simp_rw [hconst, ← Finset.mul_sum]
    congr 1
    rw [← ht'0, ← ht'k]
    refine intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ ?_
    exact Continuous.intervalIntegrable (by fun_prop) (t' i) (t' (i + 1))
  have htele :
      ∑ i ∈ Finset.range k,
        (fourier (-η) (t' (i + 1) : AddCircle P) * f (t' (i + 1)) -
          fourier (-η) (t' i : AddCircle P) * f (t' i)) = 0 := by
    rw [Finset.sum_range_sub (fun i ↦ fourier (-η) (t' i : AddCircle P) * f (t' i)) k,
      ht'0, ht'k]
    have hP0 : (P : AddCircle P) = ((0 : ℝ) : AddCircle P) := by simp
    have hfP : f P = f 0 := (hper.iteratedDeriv m).eq
    rw [hP0, hfP, sub_self]
  have htot :
      ∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) * g x =
        (2 * Real.pi * Complex.I * η / P) *
          ∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) * f x := by
    let u₁ : ℕ → ℂ := fun i ↦
      fourier (-η) (t' (i + 1) : AddCircle P) * f (t' (i + 1)) -
        fourier (-η) (t' i : AddCircle P) * f (t' i)
    let u₂ : ℕ → ℂ := fun i ↦
      ∫ x in t' i..t' (i + 1),
        (-2 * Real.pi * Complex.I * η / P) * fourier (-η) (x : AddCircle P) * f x
    calc
      ∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) * g x
        = ∑ i ∈ Finset.range k,
            ∫ x in t' i..t' (i + 1), fourier (-η) (x : AddCircle P) * g x := hsum_g.symm
      _ = ∑ i ∈ Finset.range k, (u₁ i - u₂ i) := Finset.sum_congr rfl hpiece
      _ = (∑ i ∈ Finset.range k, u₁ i) - ∑ i ∈ Finset.range k, u₂ i :=
          Finset.sum_sub_distrib (f := u₁) (g := u₂)
      _ = (2 * Real.pi * Complex.I * η / P) *
            ∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) * f x := by
          rw [htele, hsum_f, zero_sub]
          ring
  have hcoeff_eq : ∀ F : ℝ → ℂ, fourierCoeffOn hP F η =
      (P : ℂ)⁻¹ * ∫ x in (0 : ℝ)..P, fourier (-η) (x : AddCircle P) * F x := fun F ↦ by
    rw [fourierCoeffOn_eq_integral]
    simp only [Complex.real_smul, one_div, Complex.ofReal_inv, smul_eq_mul]
    have hsub : P - 0 = P := sub_zero P
    congr 1
    · simp [hsub]
    · congr 1; ext x; congr 1; simp [hsub]
  have hstep : fourierCoeffOn hP g η =
      (2 * Real.pi * Complex.I * η / P) * fourierCoeffOn hP f η := by
    rw [hcoeff_eq g, hcoeff_eq f, htot]
    ring
  rw [hstep, hm_coeff, pow_succ']
  ring

/-- Fourier coefficient decay `O(|η|^{-(m+1)})` for `P`-periodic functions whose `m`-th
derivative is continuous and `(m + 1)`-st derivative is piecewise continuous on `[0, P]`. -/
theorem exists_abs_pow_mul_norm_initialFourierCoeff_le {P : ℝ} (hP : 0 < P) {m : ℕ}
    {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P) (hu : PiecewiseContDiffSuccOn m u₀ 0 P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℤ, |(η : ℝ)| ^ (m + 1) * ‖initialFourierCoeff P u₀ η‖ ≤ C := by
  obtain ⟨_, _, M, hM0, hM⟩ := piecewiseContinuousOn_properties hP hu.piecewiseContinuousOn
  refine ⟨(P / (2 * Real.pi)) ^ (m + 1) * M, by positivity, fun η ↦ ?_⟩
  rcases eq_or_ne η 0 with rfl | hη
  · simp only [Int.cast_zero, abs_zero, zero_pow (Nat.succ_ne_zero m), zero_mul]
    positivity
  · have hid := fourierCoeffOn_iteratedDeriv_of_piecewiseContDiffSuccOn hP hper hu η
    have hb := norm_fourierCoeffOn_le_of_ae_bound hP hM0 hM η
    rw [hid, norm_mul, norm_pow] at hb
    have hnorm : ‖(2 * Real.pi * Complex.I * η / P : ℂ)‖ = 2 * Real.pi * |(η : ℝ)| / P := by
      simp [abs_of_pos hP, abs_of_pos Real.pi_pos]
    rw [hnorm, div_pow, mul_pow] at hb
    have hηpos : 0 < |(η : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hη)
    have hfac : |(η : ℝ)| ^ (m + 1) * ‖initialFourierCoeff P u₀ η‖ =
        (P / (2 * Real.pi)) ^ (m + 1) *
          ((2 * Real.pi) ^ (m + 1) * |(η : ℝ)| ^ (m + 1) / P ^ (m + 1) *
            ‖initialFourierCoeff P u₀ η‖) := by
      rw [div_pow]; field_simp
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Asymptotic `BigO` form of the Fourier coefficient decay `b_η(0) = O(|η|^{-(m+1)})`. -/
theorem isBigO_initialFourierCoeff_of_piecewiseContDiffSuccOn {P : ℝ} (hP : 0 < P) {m : ℕ}
    {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P) (hu : PiecewiseContDiffSuccOn m u₀ 0 P) :
    (fun η : ℤ ↦ initialFourierCoeff P u₀ η) =O[cofinite]
      (fun η : ℤ ↦ (|(η : ℝ)| ^ (m + 1))⁻¹) := by
  obtain ⟨C, _, hC⟩ := exists_abs_pow_mul_norm_initialFourierCoeff_le hP hper hu
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun η hη ↦ ?_
  by_contra hη0
  have hne : η ≠ 0 := by simpa using hη0
  have hpow : 0 < |(η : ℝ)| ^ (m + 1) := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hne)) _
  apply hη
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpow.le), ← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]
  exact hC η

/-- Smooth `C^p` corollary for the Fourier coefficient decay `O(|η|^{-p})`. -/
theorem exists_abs_pow_mul_norm_initialFourierCoeff_le_of_contDiff {P : ℝ} (hP : 0 < P) {p : ℕ}
    {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P) (hu : ContDiff ℝ p u₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℤ, |(η : ℝ)| ^ p * ‖initialFourierCoeff P u₀ η‖ ≤ C := by
  cases p with
  | zero =>
    have hpc : PiecewiseContinuousOn u₀ 0 P :=
      ⟨1, Nat.one_pos, ![0, P], Fin.strictMono_iff_lt_succ.2 (fun j ↦ by fin_cases j; exact hP),
        rfl, rfl, fun j ↦ by fin_cases j; exact ⟨u₀, hu.continuous.continuousOn, fun _ _ ↦ rfl⟩⟩
    obtain ⟨M, hM0, hM⟩ := norm_initialFourierCoeff_le_of_piecewiseContinuousOn hP hpc
    exact ⟨M, hM0, fun η ↦ by simpa using hM η⟩
  | succ m =>
    exact exists_abs_pow_mul_norm_initialFourierCoeff_le hP hper
      (ContDiff.piecewiseContDiffSuccOn hP hu)

/-- Abstract `O(|η|^{-p})` coefficient decay guarantees summability for `p ≥ 2`. -/
theorem summable_norm_of_abs_pow_mul_le {b₀ : ℤ → ℂ} {p : ℕ} (hp : 2 ≤ p) {C : ℝ}
    (hC : ∀ η : ℤ, |(η : ℝ)| ^ p * ‖b₀ η‖ ≤ C) :
    Summable fun η : ℤ ↦ ‖b₀ η‖ := by
  have hite : Summable fun η : ℤ ↦ if η = 0 then ‖b₀ 0‖ else 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun η hη ↦ ?_
    simp only [Finset.mem_singleton] at hη
    simp [hη]
  have hsum : Summable fun η : ℤ ↦ max C 0 * |(η : ℝ)| ^ (-(p : ℝ)) :=
    (Real.summable_abs_int_rpow (by exact_mod_cast hp)).mul_left (max C 0)
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_) (hsum.add hite)
  rcases eq_or_ne η 0 with rfl | hη
  · have hp0 : p ≠ 0 := by omega
    simp [hp0]
  · have hpos : 0 < |(η : ℝ)| ^ p := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hη)) _
    have hle : ‖b₀ η‖ ≤ max C 0 * |(η : ℝ)| ^ (-(p : ℝ)) := by
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos,
        mul_comm]
      exact (hC η).trans (le_max_left _ _)
    exact hle.trans (le_add_of_nonneg_right (by split_ifs <;> simp))

private lemma summable_ite_zero_aux (a : ℝ) : Summable fun η : ℤ ↦ if η = 0 then a else 0 := by
  refine summable_of_ne_finset_zero (s := {0}) fun η hη ↦ ?_
  simp only [Finset.mem_singleton] at hη
  simp [hη]

/-- Summability of Fourier coefficients for `P`-periodic `C^m` initial data with piecewise
continuous `(m + 1)`-st derivative on `[0, P]` (so `p = m + 1 ≥ 1`), via integration by parts
and Parseval's identity in `L^2([0, P])`. -/
theorem summable_norm_initialFourierCoeff_of_piecewiseContDiffSuccOn {P : ℝ} (hP : 0 < P)
    {m : ℕ} {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P) (hu : PiecewiseContDiffSuccOn m u₀ 0 P) :
    Summable fun η : ℤ ↦ ‖initialFourierCoeff P u₀ η‖ := by
  have hgL2 : MemLp (iteratedDeriv (m + 1) u₀) 2 (volume.restrict (Set.Ioc 0 P)) :=
    (piecewiseContinuousOn_properties hP hu.piecewiseContinuousOn).2.1
  have hparseval : Summable fun η : ℤ ↦ ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖ ^ 2 :=
    (hasSum_sq_fourierCoeffOn hP hgL2).summable
  have hinv2 : Summable fun η : ℤ ↦ ((η : ℝ) ^ 2)⁻¹ := by
    simpa [one_div] using Real.summable_one_div_int_pow.mpr one_lt_two
  let Cfac : ℝ := (P / (2 * Real.pi)) ^ (m + 1)
  have hCfac : 0 ≤ Cfac := by positivity
  have hbound : Summable fun η : ℤ ↦
      Cfac * (2⁻¹ * (((η : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖ ^ 2)) :=
    ((hinv2.add hparseval).mul_left 2⁻¹).mul_left Cfac
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_)
    (hbound.add (summable_ite_zero_aux ‖initialFourierCoeff P u₀ 0‖))
  rcases eq_or_ne η 0 with rfl | hη
  · simp only [↓reduceIte]
    exact le_add_of_nonneg_left (by positivity)
  · have hid := fourierCoeffOn_iteratedDeriv_of_piecewiseContDiffSuccOn hP hper hu η
    have hnorm : ‖(2 * Real.pi * Complex.I * η / P : ℂ)‖ = 2 * Real.pi * |(η : ℝ)| / P := by
      simp [abs_of_pos hP, abs_of_pos Real.pi_pos]
    have h1 : (1 : ℝ) ≤ |(η : ℝ)| ^ m := by
      have : (1 : ℝ) ≤ |(η : ℝ)| := by exact_mod_cast Int.one_le_abs hη
      exact one_le_pow₀ this
    have hηpos : 0 < |(η : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hη)
    have hpow_le : |(η : ℝ)| ≤ |(η : ℝ)| ^ (m + 1) := by
      rw [pow_succ']
      exact le_mul_of_one_le_right hηpos.le h1
    have hcoeff_eq : ‖initialFourierCoeff P u₀ η‖ =
        Cfac * (|(η : ℝ)| ^ (m + 1))⁻¹ * ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖ := by
      rw [hid, norm_mul, norm_pow, hnorm, div_pow, mul_pow]
      simp only [Cfac]
      rw [div_pow]
      field_simp
    have hcoeff_le : ‖initialFourierCoeff P u₀ η‖ ≤
        Cfac * (|(η : ℝ)|⁻¹ * ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖) := by
      rw [hcoeff_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCfac
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (inv_le_inv₀ (pow_pos hηpos _) hηpos).mpr hpow_le
    have hamgm : |(η : ℝ)|⁻¹ * ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖ ≤
        2⁻¹ * (((η : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖ ^ 2) := by
      have hsq : 0 ≤ (|(η : ℝ)|⁻¹ - ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖) ^ 2 :=
        sq_nonneg _
      have hinv_sq : (|(η : ℝ)|⁻¹) ^ 2 = ((η : ℝ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      linarith
    have hle : ‖initialFourierCoeff P u₀ η‖ ≤
        Cfac * (2⁻¹ * (((η : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn hP (iteratedDeriv (m + 1) u₀) η‖ ^ 2)) :=
      hcoeff_le.trans (mul_le_mul_of_nonneg_left hamgm hCfac)
    refine hle.trans (le_add_of_nonneg_right ?_)
    split_ifs <;> positivity

/-- Absolute convergence of the Fourier series solution at every `(x, t) ∈ ℝ × [0, ∞)` for
`ν ≥ 0` under `PiecewiseContDiffSuccOn m u₀ 0 P` (`p = m + 1 ≥ 1`). -/
theorem summable_modalAmplitude_mul_spatialFourierMode_of_piecewiseContDiffSuccOn
    {P c ν : ℝ} (hP : 0 < P) (hν : 0 ≤ ν) {m : ℕ} {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P)
    (hu : PiecewiseContDiffSuccOn m u₀ 0 P) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun η : ℤ ↦
      ‖modalAmplitude P c ν (initialFourierCoeff P u₀) η t * spatialFourierMode P η x‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_)
    (summable_norm_initialFourierCoeff_of_piecewiseContDiffSuccOn hP hper hu)
  rw [norm_mul, norm_spatialFourierMode, mul_one]
  exact norm_modalAmplitude_le hν (initialFourierCoeff P u₀) η ht

/-- Uniform convergence on `ℝ × [0, ∞)` of the Fourier series and its partial sums to
`fourierSolutionSeries` and agreement with the initial datum `u₀` at `t = 0`, for all `p ≥ 1`. -/
theorem tendstoUniformly_fourierPartialSumSolution_initialFourierCoeff {P c ν : ℝ} (hP : 0 < P)
    (hν : 0 ≤ ν) {m : ℕ} {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P)
    (hu : PiecewiseContDiffSuccOn m u₀ 0 P) :
    TendstoUniformly
      (fun (M : ℕ) (p : ℝ × Set.Ici (0 : ℝ)) ↦
        fourierPartialSumSolution P c ν M (initialFourierCoeff P u₀) p.1 p.2)
      (fun (p : ℝ × Set.Ici (0 : ℝ)) ↦
        fourierSolutionSeries P c ν (initialFourierCoeff P u₀) p.1 p.2) atTop ∧
    ∀ x : ℝ, fourierSolutionSeries P c ν (initialFourierCoeff P u₀) x 0 = u₀ x := by
  have hb := summable_norm_initialFourierCoeff_of_piecewiseContDiffSuccOn hP hper hu
  refine ⟨tendstoUniformly_fourierPartialSumSolution hν hb, fun x ↦ ?_⟩
  let _ : Fact (0 < P) := ⟨hP⟩
  have hcont_lift : Continuous hper.lift :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hu.1.continuous
  let fC : C(AddCircle P, ℂ) := ⟨hper.lift, hcont_lift⟩
  have hcoeff_sum : Summable (fourierCoeff fC) := by
    refine .of_norm ?_
    refine hb.congr fun η ↦ ?_
    rw [initialFourierCoeff_eq_fourierCoeff hper η]
    rfl
  have hsum := has_pointwise_sum_fourier_series_of_summable hcoeff_sum (x : AddCircle P)
  rw [fourierSolutionSeries_zero_time]
  have hterm : (fun η : ℤ ↦ initialFourierCoeff P u₀ η * spatialFourierMode P η x) =
      fun η : ℤ ↦ fourierCoeff fC η • fourier η (x : AddCircle P) := by
    ext η
    rw [initialFourierCoeff_eq_fourierCoeff hper η, spatialFourierMode_eq_fourier, smul_eq_mul]
    rfl
  rw [hterm]
  exact hsum.tsum_eq.trans (hper.lift_coe x)

/-- At zero diffusion (`ν = 0`), the Fourier series solution reduces to pure translation
`u₀(x - c t)` of the `P`-periodic initial datum `u₀`. -/
theorem fourierSolutionSeries_zero_nu_initialFourierCoeff {P c : ℝ} (hP : 0 < P) {m : ℕ}
    {u₀ : ℝ → ℂ} (hper : Function.Periodic u₀ P) (hu : PiecewiseContDiffSuccOn m u₀ 0 P)
    (x t : ℝ) :
    fourierSolutionSeries P c 0 (initialFourierCoeff P u₀) x t = u₀ (x - c * t) := by
  rw [fourierSolutionSeries_zero_nu]
  exact (tendstoUniformly_fourierPartialSumSolution_initialFourierCoeff hP le_rfl hper hu).2
    (x - c * t)

/-- Real-valuedness of `fourierPartialSumSolution` when `u₀` is real-valued. -/
theorem fourierPartialSumSolution_ofReal_eq_re {P c ν : ℝ} (M : ℕ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    (fourierPartialSumSolution P c ν M (initialFourierCoeff P fun y ↦ (u₀ y : ℂ)) x t).im = 0 := by
  let b₀ := initialFourierCoeff P (fun y ↦ (u₀ y : ℂ))
  let term : ℤ → ℂ := fun η ↦ modalAmplitude P c ν b₀ η t * spatialFourierMode P η x
  have hconj : ∀ η : ℤ, term (-η) = starRingEnd ℂ (term η) := fun η ↦ by
    simp only [term, modalAmplitude_apply, map_mul, ← Complex.exp_conj,
      advectionDiffusionEigenvalue_neg, Complex.conj_ofReal, spatialFourierMode_neg]
    have hbneg : b₀ (-η) = starRingEnd ℂ (b₀ η) := initialFourierCoeff_ofReal_neg P u₀ η
    rw [hbneg]
  have hbij : ∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term (-η) =
      ∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term η :=
    Finset.sum_bijective Neg.neg neg_involutive.bijective (fun η ↦ by
      simp only [Finset.mem_Icc]
      constructor <;> intro h <;> omega) (fun _ _ ↦ rfl)
  have him : (∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term η).im =
      -(∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term η).im := by
    calc
      (∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term η).im
        = (∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term (-η)).im := congrArg Complex.im hbij.symm
      _ = (∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), starRingEnd ℂ (term η)).im := by
          simp_rw [hconj]
      _ = (starRingEnd ℂ (∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term η)).im := by
          rw [map_sum]
      _ = -(∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term η).im := Complex.conj_im _
  change (∑ η ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term η).im = 0
  linarith

/-- Real-valuedness of `fourierSolutionSeries` when `u₀` is real-valued, `ν ≥ 0`, `t ≥ 0`,
and the initial Fourier coefficients are absolutely summable. -/
theorem fourierSolutionSeries_ofReal_eq_re {P c ν : ℝ} (hν : 0 ≤ ν) {u₀ : ℝ → ℝ}
    (hb : Summable fun η : ℤ ↦ ‖initialFourierCoeff P (fun y ↦ (u₀ y : ℂ)) η‖)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (fourierSolutionSeries P c ν (initialFourierCoeff P fun y ↦ (u₀ y : ℂ)) x t).im = 0 := by
  have htend := (tendstoUniformly_fourierPartialSumSolution (P := P) (c := c) hν hb).tendsto_at
    (x, ⟨t, ht⟩)
  have him_tend := Complex.continuous_im.continuousAt.tendsto.comp htend
  have him_zero : Tendsto (fun M : ℕ ↦
      (fourierPartialSumSolution P c ν M
        (initialFourierCoeff P fun y ↦ (u₀ y : ℂ)) x t).im) atTop (nhds (0 : ℝ)) := by
    simp_rw [fourierPartialSumSolution_ofReal_eq_re]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique him_tend him_zero

/-! ### 2. Sharp `p = 1` Witness and the 1-Periodic Smooth Bump Initial Condition -/

/-- A 1-periodic piecewise-linear triangle wave `x ↦ |x - ⌊x + 1/2⌋|` witnessing the sharp
`p = 1` class (`PiecewiseContDiffSuccOn 0`, continuous and piecewise `C^1` on `[0, 1]`, but not
differentiable at `0`). -/
def periodicTriangleWave (x : ℝ) : ℝ :=
  |x - (⌊x + 1 / 2⌋ : ℝ)|

/-- The triangle wave is 1-periodic. -/
theorem periodic_periodicTriangleWave : Function.Periodic periodicTriangleWave 1 := fun x ↦ by
  simp only [periodicTriangleWave]
  have hfl : ⌊x + 1 + 1 / 2⌋ = ⌊x + 1 / 2⌋ + 1 := by
    rw [show x + 1 + 1 / 2 = (x + 1 / 2) + ((1 : ℤ) : ℝ) by norm_num; ring, Int.floor_add_intCast]
  rw [hfl, Int.cast_add, Int.cast_one]
  ring_nf

/-- Continuity (in fact 1-Lipschitz continuity) of `periodicTriangleWave`. -/
theorem continuous_periodicTriangleWave : Continuous periodicTriangleWave := by
  have h1 : ∀ x y : ℝ, |periodicTriangleWave x - periodicTriangleWave y| ≤ |x - y| := by
    have hmin : ∀ x : ℝ, ∀ k : ℤ, periodicTriangleWave x ≤ |x - (k : ℝ)| := by
      intro x k
      simp only [periodicTriangleWave]
      let m := ⌊x + 1 / 2⌋
      have hm1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le _
      have hm2 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hhalf : |x - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases eq_or_ne k m with rfl | hne
      · exact le_rfl
      · have hsep : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
          have : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.mpr hne)
          exact_mod_cast this
        have htri : |(k : ℝ) - (m : ℝ)| ≤ |x - (m : ℝ)| + |x - (k : ℝ)| := by
          have : (k : ℝ) - (m : ℝ) = (x - (m : ℝ)) - (x - (k : ℝ)) := by ring
          rw [this]
          exact abs_sub _ _
        linarith
    intro x y
    rw [abs_sub_le_iff]
    constructor
    · calc
        periodicTriangleWave x - periodicTriangleWave y
          ≤ |x - (⌊y + 1 / 2⌋ : ℝ)| - |y - (⌊y + 1 / 2⌋ : ℝ)| :=
            sub_le_sub_right (hmin x ⌊y + 1 / 2⌋) _
        _ ≤ |(x - (⌊y + 1 / 2⌋ : ℝ)) - (y - (⌊y + 1 / 2⌋ : ℝ))| := abs_sub_abs_le_abs_sub _ _
        _ = |x - y| := by ring_nf
    · calc
        periodicTriangleWave y - periodicTriangleWave x
          ≤ |y - (⌊x + 1 / 2⌋ : ℝ)| - |x - (⌊x + 1 / 2⌋ : ℝ)| :=
            sub_le_sub_right (hmin y ⌊x + 1 / 2⌋) _
        _ ≤ |(y - (⌊x + 1 / 2⌋ : ℝ)) - (x - (⌊x + 1 / 2⌋ : ℝ))| := abs_sub_abs_le_abs_sub _ _
        _ = |x - y| := by rw [abs_sub_comm]; ring_nf
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (h1 y x) hy

/-- The complexified triangle wave satisfies `PiecewiseContDiffSuccOn 0` on `[0, 1]` (so `p = 1`)
yet is not differentiable at `0`, witnessing that `p = 1` is genuinely weaker than `C^1`. -/
theorem piecewiseContDiffSuccOn_periodicTriangleWave :
    PiecewiseContDiffSuccOn 0 (fun x ↦ (periodicTriangleWave x : ℂ)) 0 1 ∧
      ¬ DifferentiableAt ℝ periodicTriangleWave 0 := by
  have hcont : Continuous (fun x ↦ (periodicTriangleWave x : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_periodicTriangleWave
  have h012 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), periodicTriangleWave x = x := by
    intro x hx
    have hfl : ⌊x + 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1],
      by norm_num; linarith [hx.2]⟩
    rw [periodicTriangleWave, hfl, Int.cast_zero, sub_zero, abs_of_nonneg hx.1.le]
  have h121 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, periodicTriangleWave x = 1 - x := by
    intro x hx
    have hfl : ⌊x + 1 / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1],
      by norm_num; linarith [hx.2]⟩
    rw [periodicTriangleWave, hfl, Int.cast_one, abs_sub_comm,
      abs_of_nonneg (by linarith [hx.2] : 0 ≤ 1 - x)]
  refine ⟨⟨contDiff_zero.mpr hcont, 2, Nat.two_pos, ![0, 1 / 2, 1], ?_, rfl, rfl, fun j ↦ ?_⟩, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_
    fin_cases j <;> norm_num
  · fin_cases j
    · refine ⟨fun x hx ↦ ?_, fun _ ↦ (1 : ℂ), continuousOn_const, fun x hx ↦ ?_⟩
      · have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa using hx
        have heq : (fun y ↦ (periodicTriangleWave y : ℂ)) =ᶠ[𝓝 x] fun y ↦ (y : ℂ) :=
          Filter.Eventually.mono (isOpen_Ioo.mem_nhds (s := Set.Ioo 0 (1 / 2)) hx')
            fun y hy ↦ by simp [h012 y hy]
        exact (Complex.ofRealCLM.differentiableAt (x := x)).congr_of_eventuallyEq heq
      · have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa using hx
        have heq : (fun y ↦ (periodicTriangleWave y : ℂ)) =ᶠ[𝓝 x] fun y ↦ (y : ℂ) :=
          Filter.Eventually.mono (isOpen_Ioo.mem_nhds (s := Set.Ioo 0 (1 / 2)) hx')
            fun y hy ↦ by simp [h012 y hy]
        have hd : deriv (fun y ↦ (periodicTriangleWave y : ℂ)) x = 1 := by
          rw [heq.deriv_eq]
          exact Complex.ofRealCLM.hasDerivAt.deriv
        simpa [iteratedDeriv_one] using hd
    · refine ⟨fun x hx ↦ ?_, fun _ ↦ (-1 : ℂ), continuousOn_const, fun x hx ↦ ?_⟩
      · have hx' : x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa using hx
        have heq : (fun y ↦ (periodicTriangleWave y : ℂ)) =ᶠ[𝓝 x] fun y ↦ ((1 - y : ℝ) : ℂ) :=
          Filter.Eventually.mono (isOpen_Ioo.mem_nhds (s := Set.Ioo (1 / 2) 1) hx')
            fun y hy ↦ by simp [h121 y hy]
        exact (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).ofReal_comp.differentiableAt
          ).congr_of_eventuallyEq heq
      · have hx' : x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa using hx
        have heq : (fun y ↦ (periodicTriangleWave y : ℂ)) =ᶠ[𝓝 x] fun y ↦ ((1 - y : ℝ) : ℂ) :=
          Filter.Eventually.mono (isOpen_Ioo.mem_nhds (s := Set.Ioo (1 / 2) 1) hx')
            fun y hy ↦ by simp [h121 y hy]
        have hd : deriv (fun y ↦ (periodicTriangleWave y : ℂ)) x = -1 := by
          rw [heq.deriv_eq]
          simpa using (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).ofReal_comp).deriv
        simpa [iteratedDeriv_one] using hd
  · intro hdiff
    have hsym : ∀ y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), periodicTriangleWave y = |y| := fun y hy ↦ by
      have hfl : ⌊y + 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1],
        by norm_num; linarith [hy.2]⟩
      rw [periodicTriangleWave, hfl, Int.cast_zero, sub_zero]
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have hda : DifferentiableAt ℝ (fun y : ℝ ↦ |y|) 0 :=
      hdiff.congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds (s := Set.Ioo (-1 / 2) (1 / 2)) h0mem)
          fun y hy ↦ (hsym y hy).symm)
    exact not_differentiableAt_abs_zero hda

/-- The 1-periodic smooth bump function `u₀`:
`u₀(x) = exp (1 / ((2 * (x - ⌊x⌋) - 1)^2 - 1))` for `x ∉ ℤ`, and `u₀(x) = 0` for `x ∈ ℤ`. -/
def periodicBump (x : ℝ) : ℝ :=
  by classical
     exact if _hx : ∃ k : ℤ, x = k then 0 else Real.exp (1 / ((2 * (x - (⌊x⌋ : ℝ)) - 1) ^ 2 - 1))

/-- Value of `periodicBump` at any integer `k : ℤ`. -/
@[simp]
theorem periodicBump_of_int (k : ℤ) : periodicBump (k : ℝ) = 0 := by
  classical
  change (if _hx : ∃ m : ℤ, (k : ℝ) = m then 0 else _) = 0
  exact dite_eq_left ⟨k, rfl⟩

/-- Value of `periodicBump` at a non-integer `x : ℝ`. -/
theorem periodicBump_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k) :
    periodicBump x = Real.exp (1 / ((2 * (x - (⌊x⌋ : ℝ)) - 1) ^ 2 - 1)) := by
  classical
  change (if _hx : ∃ m : ℤ, x = m then 0 else _) = _
  exact dite_eq_right hx

/-- `periodicBump` is 1-periodic on `ℝ`. -/
theorem periodic_periodicBump : Function.Periodic periodicBump 1 := fun x ↦ by
  by_cases hx : ∃ k : ℤ, x = k
  · rcases hx with ⟨k, rfl⟩
    rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, periodicBump_of_int,
      periodicBump_of_int]
  · have hx1 : ¬ ∃ m : ℤ, x + 1 = m := by
      rintro ⟨m, hm⟩
      exact hx ⟨m - 1, by push_cast; linarith⟩
    rw [periodicBump_of_not_int hx, periodicBump_of_not_int hx1]
    have hfl : ⌊x + 1⌋ = ⌊x⌋ + 1 := by
      rw [show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
    rw [hfl, Int.cast_add, Int.cast_one]
    ring_nf

/-- Nonnegativity of `periodicBump`. -/
theorem periodicBump_nonneg (x : ℝ) : 0 ≤ periodicBump x := by
  by_cases hx : ∃ k : ℤ, x = k
  · rcases hx with ⟨k, rfl⟩; simp
  · rw [periodicBump_of_not_int hx]
    exact (Real.exp_pos _).le

/-- Pointwise upper bound `periodicBump x ≤ exp (-1)` (attained at `x = 1/2`). -/
theorem periodicBump_le_exp_neg_one (x : ℝ) : periodicBump x ≤ Real.exp (-1) := by
  by_cases hx : ∃ k : ℤ, x = k
  · rcases hx with ⟨k, rfl⟩
    simp [(Real.exp_pos _).le]
  · rw [periodicBump_of_not_int hx, Real.exp_le_exp]
    have ht0 : 0 < x - (⌊x⌋ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) fun heq ↦ hx ⟨⌊x⌋, by linarith⟩
    have ht1 : x - (⌊x⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one x]
    have hden : (2 * (x - (⌊x⌋ : ℝ)) - 1) ^ 2 - 1 < 0 := by nlinarith
    have hge : -1 ≤ (2 * (x - (⌊x⌋ : ℝ)) - 1) ^ 2 - 1 := by
      nlinarith [sq_nonneg (2 * (x - (⌊x⌋ : ℝ)) - 1)]
    rw [div_le_iff_of_neg hden]
    linarith

/-- Peak value `periodicBump 2⁻¹ = exp (-1) > 0`. -/
@[simp]
theorem periodicBump_half : periodicBump (2⁻¹ : ℝ) = Real.exp (-1) := by
  have hx : ¬ ∃ k : ℤ, (2⁻¹ : ℝ) = k := by
    rintro ⟨k, hk⟩
    have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have h2 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have hfl : ⌊(2⁻¹ : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  rw [periodicBump_of_not_int hx, hfl]
  norm_num

private def bumpPiece (k : ℤ) (x : ℝ) : ℝ :=
  expNegInvGlue (4 * (x - k)) * expNegInvGlue (4 * (k + 1 - x))

private lemma contDiff_bumpPiece (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (bumpPiece k) :=
  ((expNegInvGlue.contDiff (n := ⊤)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ((expNegInvGlue.contDiff (n := ⊤)).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma bumpPiece_eq_zero_of_notMem_Ioo {k : ℤ} {x : ℝ}
    (hx : x ∉ Set.Ioo (k : ℝ) (k + 1)) : bumpPiece k x = 0 := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hle | hge
  · have h0 : 4 * (x - (k : ℝ)) ≤ 0 := by linarith
    simp [bumpPiece, expNegInvGlue.zero_of_nonpos h0]
  · have h0 : 4 * ((k : ℝ) + 1 - x) ≤ 0 := by linarith
    simp [bumpPiece, expNegInvGlue.zero_of_nonpos h0]

private lemma bumpPiece_eq_periodicBump {k : ℤ} {x : ℝ} (hx : x ∈ Set.Ioo (k : ℝ) (k + 1)) :
    bumpPiece k x = periodicBump x := by
  have hnotint : ¬ ∃ m : ℤ, x = m := by
    rintro ⟨m, rfl⟩
    have hm1 : k < m := by exact_mod_cast hx.1
    have hm2 : m < k + 1 := by exact_mod_cast hx.2
    omega
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
  rw [periodicBump_of_not_int hnotint, hfl]
  have ha : 0 < 4 * (x - k) := by linarith [hx.1]
  have hb : 0 < 4 * (k + 1 - x) := by linarith [hx.2]
  simp only [bumpPiece, expNegInvGlue, not_le.mpr ha, not_le.mpr hb, ↓reduceIte,
    ← Real.exp_add]
  congr 1
  have ht0 : x - k ≠ 0 := by linarith [hx.1]
  have ht1 : k + 1 - x ≠ 0 := by linarith [hx.2]
  have hden : (2 * (x - k) - 1) ^ 2 - 1 = -4 * (x - k) * (k + 1 - x) := by ring
  rw [hden]
  field_simp
  ring

/-- `periodicBump` is infinitely smooth (`C^∞`) everywhere on `ℝ`. -/
@[fun_prop]
theorem contDiff_periodicBump {n : ℕ∞} : ContDiff ℝ n periodicBump := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  let k₀ : ℤ := ⌊x⌋
  let U : Set ℝ := Set.Ioo ((k₀ : ℝ) - 1) ((k₀ : ℝ) + 2)
  have hxU : x ∈ U := ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  let S : ℝ → ℝ := fun y ↦ bumpPiece (k₀ - 1) y + bumpPiece k₀ y + bumpPiece (k₀ + 1) y
  have hS : ContDiff ℝ (⊤ : ℕ∞) S :=
    ((contDiff_bumpPiece (k₀ - 1)).add (contDiff_bumpPiece k₀)).add (contDiff_bumpPiece (k₀ + 1))
  have hEq : periodicBump =ᶠ[𝓝 x] S := by
    refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds (s := U) hxU) fun y hy ↦ ?_
    rcases lt_trichotomy y (k₀ : ℝ) with hy1 | rfl | hy2
    · have hyI : y ∈ Set.Ioo ((k₀ - 1 : ℤ) : ℝ) ((k₀ - 1 : ℤ) + 1) := by
        push_cast; exact ⟨hy.1, by linarith [hy1]⟩
      have h2 : y ∉ Set.Ioo (k₀ : ℝ) (k₀ + 1) := by simp [hy1.le]
      have h3 : y ∉ Set.Ioo ((k₀ + 1 : ℤ) : ℝ) ((k₀ + 1 : ℤ) + 1) := by
        push_cast; simp [show y ≤ (k₀ : ℝ) + 1 by linarith]
      simp only [S, bumpPiece_eq_zero_of_notMem_Ioo h2, bumpPiece_eq_zero_of_notMem_Ioo h3,
        add_zero, bumpPiece_eq_periodicBump hyI]
    · have h1 : (k₀ : ℝ) ∉ Set.Ioo ((k₀ - 1 : ℤ) : ℝ) ((k₀ - 1 : ℤ) + 1) := by
        push_cast; simp
      have h2 : (k₀ : ℝ) ∉ Set.Ioo (k₀ : ℝ) (k₀ + 1) := by simp
      have h3 : (k₀ : ℝ) ∉ Set.Ioo ((k₀ + 1 : ℤ) : ℝ) ((k₀ + 1 : ℤ) + 1) := by
        push_cast; simp
      simp [S, bumpPiece_eq_zero_of_notMem_Ioo h1, bumpPiece_eq_zero_of_notMem_Ioo h2,
        bumpPiece_eq_zero_of_notMem_Ioo h3]
    · rcases lt_trichotomy y ((k₀ : ℝ) + 1) with hy3 | hy3 | hy3
      · have hyI : y ∈ Set.Ioo (k₀ : ℝ) (k₀ + 1) := ⟨hy2, hy3⟩
        have h1 : y ∉ Set.Ioo ((k₀ - 1 : ℤ) : ℝ) ((k₀ - 1 : ℤ) + 1) := by
          push_cast; simp [hy2.le]
        have h3 : y ∉ Set.Ioo ((k₀ + 1 : ℤ) : ℝ) ((k₀ + 1 : ℤ) + 1) := by
          push_cast; simp [hy3.le]
        simp only [S, bumpPiece_eq_zero_of_notMem_Ioo h1, bumpPiece_eq_zero_of_notMem_Ioo h3,
          zero_add, add_zero, bumpPiece_eq_periodicBump hyI]
      · rw [hy3]
        have heq : (k₀ : ℝ) + 1 = ((k₀ + 1 : ℤ) : ℝ) := by push_cast; ring
        have h1 : (k₀ : ℝ) + 1 ∉ Set.Ioo ((k₀ - 1 : ℤ) : ℝ) ((k₀ - 1 : ℤ) + 1) := by
          push_cast; simp
        have h2 : (k₀ : ℝ) + 1 ∉ Set.Ioo (k₀ : ℝ) (k₀ + 1) := by simp
        have h3 : (k₀ : ℝ) + 1 ∉ Set.Ioo ((k₀ + 1 : ℤ) : ℝ) ((k₀ + 1 : ℤ) + 1) := by
          push_cast; simp
        rw [heq, periodicBump_of_int, ← heq]
        simp [S, bumpPiece_eq_zero_of_notMem_Ioo h1, bumpPiece_eq_zero_of_notMem_Ioo h2,
          bumpPiece_eq_zero_of_notMem_Ioo h3]
      · have hyI : y ∈ Set.Ioo ((k₀ + 1 : ℤ) : ℝ) ((k₀ + 1 : ℤ) + 1) := by
          push_cast; exact ⟨hy3, by linarith [hy.2]⟩
        have h1 : y ∉ Set.Ioo ((k₀ - 1 : ℤ) : ℝ) ((k₀ - 1 : ℤ) + 1) := by
          push_cast; simp [show (k₀ : ℝ) ≤ y by linarith]
        have h2 : y ∉ Set.Ioo (k₀ : ℝ) (k₀ + 1) := by simp [hy3.le]
        simp only [S, bumpPiece_eq_zero_of_notMem_Ioo h1, bumpPiece_eq_zero_of_notMem_Ioo h2,
          zero_add, bumpPiece_eq_periodicBump hyI]
  exact (hS.contDiffAt.congr_of_eventuallyEq hEq).of_le (by exact_mod_cast le_top)

/-- Rapid (super-polynomial) decay of the Fourier coefficients of `periodicBump`. -/
theorem exists_abs_pow_mul_norm_initialFourierCoeff_periodicBump_le (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : ℤ, |(η : ℝ)| ^ p *
        ‖initialFourierCoeff 1 (fun x ↦ (periodicBump x : ℂ)) η‖ ≤ C := by
  have hper : Function.Periodic (fun x ↦ (periodicBump x : ℂ)) 1 := fun x ↦ by
    simp [periodic_periodicBump x]
  have hsm : ContDiff ℝ p (fun x ↦ (periodicBump x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_periodicBump
  exact exists_abs_pow_mul_norm_initialFourierCoeff_le_of_contDiff one_pos hper hsm

/-- Exact Fourier series reproduction and uniform partial-sum convergence for the 1-periodic
smooth bump initial condition. -/
theorem tendstoUniformly_fourierPartialSumSolution_periodicBump {c ν : ℝ} (hν : 0 ≤ ν) :
    TendstoUniformly
      (fun (M : ℕ) (p : ℝ × Set.Ici (0 : ℝ)) ↦
        fourierPartialSumSolution 1 c ν M
          (initialFourierCoeff 1 fun x ↦ (periodicBump x : ℂ)) p.1 p.2)
      (fun (p : ℝ × Set.Ici (0 : ℝ)) ↦
        fourierSolutionSeries 1 c ν
          (initialFourierCoeff 1 fun x ↦ (periodicBump x : ℂ)) p.1 p.2) atTop ∧
    ∀ x : ℝ, fourierSolutionSeries 1 c ν
      (initialFourierCoeff 1 fun x ↦ (periodicBump x : ℂ)) x 0 = (periodicBump x : ℂ) := by
  have hper : Function.Periodic (fun x ↦ (periodicBump x : ℂ)) 1 := fun x ↦ by
    simp [periodic_periodicBump x]
  have hsm : ContDiff ℝ (1 : ℕ) (fun x ↦ (periodicBump x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_periodicBump
  exact tendstoUniformly_fourierPartialSumSolution_initialFourierCoeff one_pos hν hper
    (ContDiff.piecewiseContDiffSuccOn one_pos hsm)

end Papers.arxiv_2503_19036
