module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.Analysis.FractionalCalculus.CaputoFabrizio
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Caputo–Fabrizio Time-Fractional Derivative and Quadrature

Formalization of the Caputo–Fabrizio fractional derivative without singular kernel (Losada–Nieto
normalization $M(\alpha) = 1$, instantiated from `MeasureTheory.caputoFabrizioDeriv`) and the
first-order exponential quadrature scheme of Qureshi–Rangaig–Baleanu used in Z. I. Ali and
M. A. Abebe, *A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model*
(`arXiv:2512.06214`, Sections 2.2 and 2.4).
-/

namespace Papers.arxiv_2512_06214

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Caputo–Fabrizio Kernel and Fractional Derivative -/

/-- The exponential Caputo–Fabrizio kernel
`(1 / (1 - α)) * Real.exp (-(α / (1 - α)) * (t - s))` for order `α ∈ (0, 1)`. -/
@[expose] def caputoFabrizioKernel (α t s : ℝ) : ℝ :=
  (1 / (1 - α)) * Real.exp (-(α / (1 - α)) * (t - s))

/-- Definitional unfolding of `caputoFabrizioKernel`. -/
lemma caputoFabrizioKernel_def (α t s : ℝ) :
    caputoFabrizioKernel α t s = (1 / (1 - α)) * Real.exp (-(α / (1 - α)) * (t - s)) := rfl

@[simp, grind =]
lemma caputoFabrizioKernel_self (α t : ℝ) :
    caputoFabrizioKernel α t t = 1 / (1 - α) := by
  simp [caputoFabrizioKernel_def]

lemma caputoFabrizioKernel_nonneg {α : ℝ} (hα : α < 1) (t s : ℝ) :
    0 ≤ caputoFabrizioKernel α t s := by
  rw [caputoFabrizioKernel_def]
  have h1 : 0 < 1 - α := sub_pos.mpr hα
  positivity

lemma continuous_caputoFabrizioKernel (α t : ℝ) :
    Continuous (fun s ↦ caputoFabrizioKernel α t s) := by
  simp only [caputoFabrizioKernel_def]
  fun_prop

/-- The Caputo–Fabrizio time-fractional derivative of order `α ∈ (0, 1)` (Losada–Nieto
normalization `M(α) = 1`), instantiated from `MeasureTheory.caputoFabrizioDeriv`. -/
abbrev caputoFabrizioDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.caputoFabrizioDeriv (fun _ ↦ 1) α 0 f t

lemma caputoFabrizioDeriv_eq_intervalIntegral {α t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ) :
    caputoFabrizioDeriv α f t = ∫ s in (0 : ℝ)..t, caputoFabrizioKernel α t s * deriv f s := by
  rw [caputoFabrizioDeriv, MeasureTheory.caputoFabrizioDeriv_def, smul_eq_mul,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [caputoFabrizioKernel_def, smul_eq_mul, mul_assoc]

lemma caputoFabrizioDeriv_of_nonpos {α : ℝ} (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    caputoFabrizioDeriv α f t = 0 :=
  MeasureTheory.caputoFabrizioDeriv_of_le ht f

@[grind =]
lemma caputoFabrizioDeriv_zero (α : ℝ) (f : ℝ → ℝ) :
    caputoFabrizioDeriv α f 0 = 0 :=
  MeasureTheory.caputoFabrizioDeriv_same (fun _ ↦ 1) α 0 f

lemma caputoFabrizioDeriv_const (α c t : ℝ) :
    caputoFabrizioDeriv α (fun _ ↦ c) t = 0 :=
  MeasureTheory.caputoFabrizioDeriv_const (fun _ ↦ 1) α 0 c t

/-- Congruence of `caputoFabrizioDeriv` for functions agreeing on `Ioo 0 t`. -/
lemma caputoFabrizioDeriv_congr {α t : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Ioo 0 t)) :
    caputoFabrizioDeriv α f t = caputoFabrizioDeriv α g t :=
  MeasureTheory.caputoFabrizioDeriv_congr hfg

/-- Linearity of `caputoFabrizioDeriv` under scalar multiplication. -/
lemma caputoFabrizioDeriv_smul (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoFabrizioDeriv α (fun s ↦ c * f s) t = c * caputoFabrizioDeriv α f t :=
  MeasureTheory.caputoFabrizioDeriv_const_smul (fun _ ↦ 1) α 0 c f t

/-- Additivity of `caputoFabrizioDeriv` on integrable functions differentiable on `Ioo 0 t`. -/
lemma caputoFabrizioDeriv_add {α t : ℝ} {f g : ℝ → ℝ}
    (hf : MeasureTheory.CaputoFabrizioIntegrable α 0 f t)
    (hg : MeasureTheory.CaputoFabrizioIntegrable α 0 g t)
    (hf_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ f s)
    (hg_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ g s) :
    caputoFabrizioDeriv α (fun s ↦ f s + g s) t =
      caputoFabrizioDeriv α f t + caputoFabrizioDeriv α g t :=
  MeasureTheory.caputoFabrizioDeriv_add hf hg hf_diff hg_diff

/-- Exact evaluation of `caputoFabrizioDeriv` on an affine function `s ↦ a * s + b` for
`α ∈ (0, 1)` and `0 ≤ t`. -/
theorem caputoFabrizioDeriv_linear {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a b : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    caputoFabrizioDeriv α (fun s ↦ a * s + b) t =
      (a / α) * (1 - Real.exp (-(α / (1 - α)) * t)) := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hderiv : ∀ s : ℝ, deriv (fun x ↦ a * x + b) s = a := fun s ↦ by simp
  rw [caputoFabrizioDeriv_eq_intervalIntegral ht]
  simp_rw [hderiv, caputoFabrizioKernel_def]
  have hanti : ∀ s : ℝ, HasDerivAt
      (fun u ↦ (a / α) * Real.exp (-(α / (1 - α)) * (t - u)))
      ((1 / (1 - α)) * Real.exp (-(α / (1 - α)) * (t - s)) * a) s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ -(α / (1 - α)) * (t - u)) (α / (1 - α)) s := by
      have := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-(α / (1 - α)))
      simpa using this
    convert (h1.exp).const_mul (a / α) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  ring

/-! ### 2. Qureshi–Rangaig–Baleanu Quadrature and First-Order Error Bound -/

/-- Discrete Qureshi–Rangaig–Baleanu quadrature for the Caputo–Fabrizio derivative
`{}^c_0 D^\alpha_t f(n * Δτ)` (`\eqref{eq12}`, line 260):
`((exp (α / (1 - α) * Δτ) - 1) / (Δτ * α)) *
  ∑ k ∈ Finset.Icc 1 n,
    (f ((n + 1 - k) * Δτ) - f ((n - k) * Δτ)) * exp (-(α / (1 - α)) * k * Δτ)`. -/
def cfQuadrature (α Δτ : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) *
    ∑ k ∈ Finset.Icc 1 n,
      (f (((n + 1 - k : ℕ) : ℝ) * Δτ) - f (((n - k : ℕ) : ℝ) * Δτ)) *
        Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ)

/-- Definitional unfolding of `cfQuadrature`. -/
lemma cfQuadrature_def (α Δτ : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    cfQuadrature α Δτ f n =
      ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) *
        ∑ k ∈ Finset.Icc 1 n,
          (f (((n + 1 - k : ℕ) : ℝ) * Δτ) - f (((n - k : ℕ) : ℝ) * Δτ)) *
            Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ) := by
  rw [cfQuadrature]

@[simp, grind =]
lemma cfQuadrature_zero (α Δτ : ℝ) (f : ℝ → ℝ) : cfQuadrature α Δτ f 0 = 0 := by
  simp [cfQuadrature_def]

lemma cfQuadrature_const (α Δτ c : ℝ) (n : ℕ) :
    cfQuadrature α Δτ (fun _ ↦ c) n = 0 := by
  simp [cfQuadrature_def]

lemma cfQuadrature_add (α Δτ : ℝ) (f g : ℝ → ℝ) (n : ℕ) :
    cfQuadrature α Δτ (fun t ↦ f t + g t) n =
      cfQuadrature α Δτ f n + cfQuadrature α Δτ g n := by
  simp only [cfQuadrature_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma cfQuadrature_smul (α Δτ c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    cfQuadrature α Δτ (fun t ↦ c * f t) n = c * cfQuadrature α Δτ f n := by
  rw [cfQuadrature_def, cfQuadrature_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma cfQuadrature_eq_sum_range (α Δτ : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    cfQuadrature α Δτ f n =
      ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) *
        ∑ j ∈ Finset.range n,
          (f (((j + 1 : ℕ) : ℝ) * Δτ) - f ((j : ℝ) * Δτ)) *
            Real.exp (-(α / (1 - α)) * ((n - j : ℕ) : ℝ) * Δτ) := by
  rw [cfQuadrature_def]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n j⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : n + 1 - k = n - k + 1 := by omega
    have hk2 : n - (n - k) = k := by omega
    rw [hk1, hk2]

private lemma intervalIntegral_cfKernel_step {α Δτ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (n j : ℕ) (hj : j < n) :
    ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
        caputoFabrizioKernel α ((n : ℝ) * Δτ) s =
      ((Real.exp ((α / (1 - α)) * Δτ) - 1) / α) *
        Real.exp (-(α / (1 - α)) * ((n - j : ℕ) : ℝ) * Δτ) := by
  have h1α : (1 - α) ≠ 0 := (sub_pos.mpr hα1).ne'
  have hc : α / (1 - α) ≠ 0 := div_ne_zero hα0.ne' h1α
  have hanti : ∀ s : ℝ, HasDerivAt
      (fun u ↦ (1 / α) * Real.exp (-(α / (1 - α)) * ((n : ℝ) * Δτ - u)))
      (caputoFabrizioKernel α ((n : ℝ) * Δτ) s) s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ -(α / (1 - α)) * ((n : ℝ) * Δτ - u)) (α / (1 - α)) s := by
      have := ((hasDerivAt_const s ((n : ℝ) * Δτ)).sub (hasDerivAt_id s)).const_mul
        (-(α / (1 - α)))
      simpa using this
    have h2 := (h1.exp).const_mul (1 / α)
    convert h2 using 1
    rw [caputoFabrizioKernel_def]
    field_simp [hα0.ne', h1α]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
    ((continuous_caputoFabrizioKernel α ((n : ℝ) * Δτ)).intervalIntegrable _ _)]
  have hnj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hj.le
  have hexp1 : Real.exp (-(α / (1 - α)) * ((n : ℝ) * Δτ - ((j + 1 : ℕ) : ℝ) * Δτ)) =
      Real.exp ((α / (1 - α)) * Δτ) *
        Real.exp (-(α / (1 - α)) * ((n - j : ℕ) : ℝ) * Δτ) := by
    rw [← Real.exp_add]; congr 1; rw [hnj, Nat.cast_add, Nat.cast_one]; ring
  have hexp0 : Real.exp (-(α / (1 - α)) * ((n : ℝ) * Δτ - (j : ℝ) * Δτ)) =
      Real.exp (-(α / (1 - α)) * ((n - j : ℕ) : ℝ) * Δτ) := by
    congr 1; rw [hnj]; ring
  rw [hexp1, hexp0]
  ring

/-- Exactness of `cfQuadrature` on affine functions `t ↦ a * t + b`. -/
theorem cfQuadrature_linear {α Δτ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔτ : 0 < Δτ)
    (a b : ℝ) (n : ℕ) :
    cfQuadrature α Δτ (fun t ↦ a * t + b) n =
      caputoFabrizioDeriv α (fun t ↦ a * t + b) ((n : ℝ) * Δτ) := by
  rw [cfQuadrature_eq_sum_range, caputoFabrizioDeriv_linear hα0 hα1 a b (by positivity)]
  induction n with
  | zero => simp
  | succ n _ =>
    have hsum : ∑ j ∈ Finset.range (n + 1),
        (a * (((j + 1 : ℕ) : ℝ) * Δτ) + b - (a * ((j : ℝ) * Δτ) + b)) *
          Real.exp (-(α / (1 - α)) * ((n + 1 - j : ℕ) : ℝ) * Δτ) =
        (a * Δτ) * ∑ j ∈ Finset.range (n + 1),
          Real.exp (-(α / (1 - α)) * ((n + 1 - j : ℕ) : ℝ) * Δτ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum]
    set q := Real.exp (-(α / (1 - α)) * Δτ)
    have hq_ne : q ≠ 1 := by
      have harg : -(α / (1 - α)) * Δτ < 0 := by
        have h1 : 0 < 1 - α := sub_pos.mpr hα1
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hα0 h1)) hΔτ
      exact (Real.exp_lt_one_iff.mpr harg).ne
    have hgeom : ∑ j ∈ Finset.range (n + 1),
        Real.exp (-(α / (1 - α)) * ((n + 1 - j : ℕ) : ℝ) * Δτ) =
        q * (1 - q ^ (n + 1)) / (1 - q) := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          Real.exp (-(α / (1 - α)) * ((n + 1 - j : ℕ) : ℝ) * Δτ) = q ^ (n + 1 - j) := by
        intro j _
        dsimp only [q]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm]
      have hrev : ∑ j ∈ Finset.range (n + 1), q ^ (n + 1 - j) =
          ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) := by
        refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj; congr 1; omega
      rw [hrev]
      have hmul : ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) =
          q * ∑ k ∈ Finset.range (n + 1), q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, geom_sum_eq hq_ne]
      have : (q ^ (n + 1) - 1) / (q - 1) = (1 - q ^ (n + 1)) / (1 - q) := by
        field_simp [sub_ne_zero.mpr hq_ne, sub_ne_zero.mpr hq_ne.symm]; ring
      rw [this]; ring
    rw [hgeom]
    have hq_inv : Real.exp ((α / (1 - α)) * Δτ) = q⁻¹ := by
      dsimp only [q]; rw [← Real.exp_neg]; congr 1; ring
    have hq_pow : q ^ (n + 1) = Real.exp (-(α / (1 - α)) * (((n + 1 : ℕ) : ℝ) * Δτ)) := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq_pos : q ≠ 0 := (Real.exp_pos _).ne'
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne.symm
    rw [hq_inv, hq_pow]
    field_simp [hΔτ.ne', hα0.ne', hq_pos, h1q]

/-- **First-order truncation error bound for the Qureshi–Rangaig–Baleanu quadrature**
(Section 2.4, `\eqref{eq12}` and line 265): for `α ∈ (0, 1)`, `Δτ > 0`, `n : ℕ`, and
`f ∈ C^2([0, n * Δτ])` with `|iteratedDeriv 2 f t| ≤ M₂` on `[0, n * Δτ]`,
`|cfQuadrature α Δτ f n - caputoFabrizioDeriv α f (n * Δτ)| ≤ (1 / α) * M₂ * Δτ`. -/
theorem abs_cfQuadrature_sub_caputoFabrizioDeriv_le {α Δτ M₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΔτ : 0 < Δτ) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 ((n : ℝ) * Δτ)))
    (hM₂ : ∀ t ∈ Icc 0 ((n : ℝ) * Δτ), |iteratedDeriv 2 f t| ≤ M₂) :
    |cfQuadrature α Δτ f n - caputoFabrizioDeriv α f ((n : ℝ) * Δτ)| ≤ (1 / α) * M₂ * Δτ := by
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _)
    (hM₂ 0 ⟨le_rfl, mul_nonneg (Nat.cast_nonneg n) hΔτ.le⟩)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [cfQuadrature_zero, CharP.cast_eq_zero, zero_mul, caputoFabrizioDeriv_zero,
      sub_self, abs_zero]
    positivity
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hf_diff : ∀ t ∈ Icc 0 ((n : ℝ) * Δτ), DifferentiableWithinAt ℝ f (Icc 0 ((n : ℝ) * Δτ)) t :=
    fun t ht ↦ (hf t ht).differentiableWithinAt (by norm_num)
  have hf'_diff : ∀ t ∈ Ioo 0 ((n : ℝ) * Δτ), DifferentiableAt ℝ (deriv f) t := by
    intro t ht
    have hf2 : ContDiffAt ℝ 2 f t :=
      hf.contDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    exact (hf2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf'_cont : ContinuousOn (derivWithin f (Icc 0 ((n : ℝ) * Δτ))) (Icc 0 ((n : ℝ) * Δτ)) :=
    (hf.derivWithin (uniqueDiffOn_Icc (mul_pos (Nat.cast_pos.mpr hn) hΔτ))
      (m := 1) (by norm_num)).continuousOn
  have h_cf_split : caputoFabrizioDeriv α f ((n : ℝ) * Δτ) =
      ∑ j ∈ Finset.range n, ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
        caputoFabrizioKernel α ((n : ℝ) * Δτ) s * deriv f s := by
    rw [caputoFabrizioDeriv_eq_intervalIntegral (by positivity)]
    have heq : ∫ s in (0 : ℝ)..(n : ℝ) * Δτ,
          caputoFabrizioKernel α ((n : ℝ) * Δτ) s * deriv f s =
        ∫ s in (0 : ℝ)..(n : ℝ) * Δτ,
          caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
            derivWithin f (Icc 0 ((n : ℝ) * Δτ)) s := by
      rw [intervalIntegral.integral_of_le (mul_nonneg (Nat.cast_nonneg n) hΔτ.le),
        intervalIntegral.integral_of_le (mul_nonneg (Nat.cast_nonneg n) hΔτ.le)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [Measure.ae_ne volume ((n : ℝ) * Δτ)] with s hsn hs
      rw [derivWithin_of_mem_nhds
        (mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs.1, lt_of_le_of_ne hs.2 hsn⟩)
          Ioo_subset_Icc_self)]
    have hint_within : ∀ j < n, IntervalIntegrable
        (fun s ↦ caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
          derivWithin f (Icc 0 ((n : ℝ) * Δτ)) s) volume
        ((j : ℝ) * Δτ) (((j + 1 : ℕ) : ℝ) * Δτ) := by
      intro j hj
      have hsub : uIcc ((j : ℝ) * Δτ) (((j + 1 : ℕ) : ℝ) * Δτ) ⊆ Icc 0 ((n : ℝ) * Δτ) := by
        rw [uIcc_of_le (by push_cast; nlinarith)]
        intro x hx
        exact ⟨le_trans (by positivity) hx.1,
          hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔτ.le)⟩
      exact ((continuous_caputoFabrizioKernel α _).continuousOn.mul
        (hf'_cont.mono hsub)).intervalIntegrable
    have hint_all : ∀ k ≤ n, ∫ s in (0 : ℝ)..(k : ℝ) * Δτ,
          caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
            derivWithin f (Icc 0 ((n : ℝ) * Δτ)) s =
        ∑ j ∈ Finset.range k, ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
          caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
            derivWithin f (Icc 0 ((n : ℝ) * Δτ)) s := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk), Nat.cast_succ]
        have hsub0 : uIcc 0 ((k : ℝ) * Δτ) ⊆ Icc 0 ((n : ℝ) * Δτ) := by
          rw [uIcc_of_le (by positivity)]
          intro x hx
          exact ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_of_succ_le hk)) hΔτ.le)⟩
        have hi1 : IntervalIntegrable
            (fun s ↦ caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
              derivWithin f (Icc 0 ((n : ℝ) * Δτ)) s) volume 0 ((k : ℝ) * Δτ) :=
          ((continuous_caputoFabrizioKernel α _).continuousOn.mul
            (hf'_cont.mono hsub0)).intervalIntegrable
        have hi2 := hint_within k hk
        simpa [Nat.cast_succ] using (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [heq, hint_all n le_rfl]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hle : (j : ℝ) * Δτ ≤ ((j + 1 : ℕ) : ℝ) * Δτ := by push_cast; nlinarith
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [Measure.ae_ne volume ((n : ℝ) * Δτ), Measure.ae_ne volume (0 : ℝ)] with
      s hsn hs0 hs
    have hs_mem : s ∈ Ioo 0 ((n : ℝ) * Δτ) :=
      ⟨lt_of_le_of_ne (le_trans (by positivity) hs.1.le) hs0.symm,
        lt_of_le_of_ne (hs.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔτ.le)) hsn⟩
    rw [derivWithin_of_mem_nhds
      (mem_of_superset (isOpen_Ioo.mem_nhds hs_mem) Ioo_subset_Icc_self)]
  have h_quad_split : cfQuadrature α Δτ f n =
      ∑ j ∈ Finset.range n, ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
        caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
          ((f (((j + 1 : ℕ) : ℝ) * Δτ) - f ((j : ℝ) * Δτ)) / Δτ) := by
    rw [cfQuadrature_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [intervalIntegral.integral_mul_const, intervalIntegral_cfKernel_step hα0 hα1 n j hj]
    field_simp [hΔτ.ne', hα0.ne']
  rw [h_quad_split, h_cf_split, ← Finset.sum_sub_distrib]
  have h_step_bound : ∀ j ∈ Finset.range n,
      |(∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
          caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
            ((f (((j + 1 : ℕ) : ℝ) * Δτ) - f ((j : ℝ) * Δτ)) / Δτ)) -
        (∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
          caputoFabrizioKernel α ((n : ℝ) * Δτ) s * deriv f s)| ≤
      (M₂ * Δτ) * ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
        caputoFabrizioKernel α ((n : ℝ) * Δτ) s := by
    intro j hj
    rw [Finset.mem_range] at hj
    set a := (j : ℝ) * Δτ
    set b := ((j + 1 : ℕ) : ℝ) * Δτ
    have hab : a < b := by dsimp only [a, b]; push_cast; nlinarith
    have hsub_ab : Icc a b ⊆ Icc 0 ((n : ℝ) * Δτ) := fun x hx ↦
      ⟨le_trans (by dsimp only [a]; positivity) hx.1,
        hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔτ.le)⟩
    have hf_cont_ab : ContinuousOn f (Icc a b) :=
      hf.continuousOn.mono hsub_ab
    have hf_diff_ab : ∀ x ∈ Ioo a b, HasDerivAt f (deriv f x) x := by
      intro x hx
      have hx0 : x ∈ Ioo 0 ((n : ℝ) * Δτ) := ⟨lt_of_le_of_lt (by positivity) hx.1,
        lt_of_lt_of_le hx.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔτ.le)⟩
      exact (hf.contDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds hx0)
        Ioo_subset_Icc_self)).differentiableAt (by norm_num) |>.hasDerivAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab hf_cont_ab hf_diff_ab
    have hslope : (f b - f a) / Δτ = deriv f ξ := by
      have hba : b - a = Δτ := by dsimp only [a, b]; push_cast; ring
      rw [← hba]; exact hξ_eq.symm
    have hi_const : IntervalIntegrable (fun s ↦ caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
        ((f b - f a) / Δτ)) volume a b :=
      ((continuous_caputoFabrizioKernel α _).mul_const _).intervalIntegrable _ _
    have hi_deriv : IntervalIntegrable (fun s ↦ caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
        deriv f s) volume a b := by
      have heq_w : IntervalIntegrable (fun s ↦ caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
          derivWithin f (Icc 0 ((n : ℝ) * Δτ)) s) volume a b :=
        ((continuous_caputoFabrizioKernel α _).continuousOn.mul
          (hf'_cont.mono (by rw [uIcc_of_le hab.le]; exact hsub_ab))).intervalIntegrable
      refine heq_w.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      have hne_end : ∀ᵐ s ∂volume, s ≠ (n : ℝ) * Δτ := Measure.ae_ne volume _
      have hne_zero : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := Measure.ae_ne volume _
      filter_upwards [hne_end, hne_zero] with s hsn hs0 hs
      rw [uIoc_of_le hab.le] at hs
      have hs_mem : s ∈ Ioo 0 ((n : ℝ) * Δτ) := by
        have hs_le := hsub_ab ⟨hs.1.le, hs.2⟩
        exact ⟨lt_of_le_of_ne hs_le.1 hs0.symm, lt_of_le_of_ne hs_le.2 hsn⟩
      rw [derivWithin_of_mem_nhds
        (mem_of_superset (isOpen_Ioo.mem_nhds hs_mem) Ioo_subset_Icc_self)]
    rw [← intervalIntegral.integral_sub hi_const hi_deriv,
      intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le,
      ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_ae_restrict
      ((hi_const.sub hi_deriv).1.abs)
      (((continuous_caputoFabrizioKernel α _).const_mul (M₂ * Δτ)).intervalIntegrable a b).1 ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    have hne_b : ∀ᵐ s ∂volume, s ≠ b := Measure.ae_ne volume _
    filter_upwards [hne_b] with s hsb hs
    have hs_oo : s ∈ Ioo a b := ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    rw [hslope, ← mul_sub, abs_mul, abs_of_nonneg (caputoFabrizioKernel_nonneg hα1 _ _),
      mul_comm (M₂ * Δτ)]
    refine mul_le_mul_of_nonneg_left ?_ (caputoFabrizioKernel_nonneg hα1 _ _)
    have h_deriv_bound : ∀ x ∈ Ioo 0 ((n : ℝ) * Δτ), ‖deriv (deriv f) x‖ ≤ M₂ := by
      intro x hx
      rw [Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_succ']
      exact hM₂ x (Ioo_subset_Icc_self hx)
    have h_mvt : |deriv f ξ - deriv f s| ≤ M₂ * |ξ - s| := by
      have hconv : Convex ℝ (Ioo 0 ((n : ℝ) * Δτ)) := convex_Ioo 0 ((n : ℝ) * Δτ)
      have hξ0 : ξ ∈ Ioo 0 ((n : ℝ) * Δτ) := ⟨lt_of_le_of_lt (by positivity) hξ_mem.1,
        lt_of_lt_of_le hξ_mem.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔτ.le)⟩
      have hs0 : s ∈ Ioo 0 ((n : ℝ) * Δτ) := ⟨lt_of_le_of_lt (by positivity) hs_oo.1,
        lt_of_lt_of_le hs_oo.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔτ.le)⟩
      simpa only [Real.norm_eq_abs] using
        hconv.norm_image_sub_le_of_norm_deriv_le hf'_diff h_deriv_bound hs0 hξ0
    have h_dist : |ξ - s| ≤ Δτ := by
      have hba : b - a = Δτ := by dsimp only [a, b]; push_cast; ring
      rw [abs_le]
      constructor <;> linarith [hξ_mem.1, hξ_mem.2, hs_oo.1, hs_oo.2]
    exact h_mvt.trans (mul_le_mul_of_nonneg_left h_dist hM₂_nn)
  have h_total_ker : ∑ j ∈ Finset.range n,
      ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
        caputoFabrizioKernel α ((n : ℝ) * Δτ) s ≤ 1 / α := by
    have h_sum_int : ∀ k ≤ n, ∑ j ∈ Finset.range k,
        ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
          caputoFabrizioKernel α ((n : ℝ) * Δτ) s =
        ∫ s in (0 : ℝ)..(k : ℝ) * Δτ, caputoFabrizioKernel α ((n : ℝ) * Δτ) s := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk), Nat.cast_succ]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_caputoFabrizioKernel α _).intervalIntegrable _ _)
          ((continuous_caputoFabrizioKernel α _).intervalIntegrable _ _))
    rw [h_sum_int n le_rfl]
    have h_ev := caputoFabrizioDeriv_linear hα0 hα1 1 0 (t := (n : ℝ) * Δτ) (by positivity)
    have h_kern_eq : ∫ s in (0 : ℝ)..(n : ℝ) * Δτ, caputoFabrizioKernel α ((n : ℝ) * Δτ) s =
        (1 / α) * (1 - Real.exp (-(α / (1 - α)) * ((n : ℝ) * Δτ))) := by
      have h1 : ∀ s : ℝ, deriv (fun x : ℝ ↦ 1 * x + 0) s = 1 := fun s ↦ by simp
      rw [caputoFabrizioDeriv_eq_intervalIntegral (by positivity)] at h_ev
      simpa [h1] using h_ev
    rw [h_kern_eq]
    have h_le1 : 1 - Real.exp (-(α / (1 - α)) * ((n : ℝ) * Δτ)) ≤ 1 := by
      linarith [Real.exp_pos (-(α / (1 - α)) * ((n : ℝ) * Δτ))]
    nlinarith [div_pos one_pos hα0]
  calc |∑ j ∈ Finset.range n,
          ((∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
              caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
                ((f (((j + 1 : ℕ) : ℝ) * Δτ) - f ((j : ℝ) * Δτ)) / Δτ)) -
            (∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
              caputoFabrizioKernel α ((n : ℝ) * Δτ) s * deriv f s))|
      ≤ ∑ j ∈ Finset.range n,
          |(∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
              caputoFabrizioKernel α ((n : ℝ) * Δτ) s *
                ((f (((j + 1 : ℕ) : ℝ) * Δτ) - f ((j : ℝ) * Δτ)) / Δτ)) -
            (∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
              caputoFabrizioKernel α ((n : ℝ) * Δτ) s * deriv f s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n,
          (M₂ * Δτ) * ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
            caputoFabrizioKernel α ((n : ℝ) * Δτ) s := Finset.sum_le_sum h_step_bound
    _ = (M₂ * Δτ) * ∑ j ∈ Finset.range n,
          ∫ s in (j : ℝ) * Δτ..((j + 1 : ℕ) : ℝ) * Δτ,
            caputoFabrizioKernel α ((n : ℝ) * Δτ) s := (Finset.mul_sum _ _ _).symm
    _ ≤ (M₂ * Δτ) * (1 / α) := mul_le_mul_of_nonneg_left h_total_ker (mul_nonneg hM₂_nn hΔτ.le)
    _ = (1 / α) * M₂ * Δτ := by ring

/-- Unconditional non-degenerate witness instantiating `abs_cfQuadrature_sub_caputoFabrizioDeriv_le`
on `α = 1 / 2`, `Δτ = 1 / 10`, `n = 2`, `f t = t ^ 2`, and `M₂ = 2`. -/
theorem cfQuadrature_error_witness :
    |cfQuadrature (1 / 2) (1 / 10) (fun t : ℝ ↦ t ^ 2) 2 -
      caputoFabrizioDeriv (1 / 2) (fun t : ℝ ↦ t ^ 2) (1 / 5)| ≤ 2 / 5 := by
  have hM₂ : ∀ t ∈ Icc (0 : ℝ) (((2 : ℕ) : ℝ) * (1 / 10)),
      |iteratedDeriv 2 (fun u : ℝ ↦ u ^ 2) t| ≤ 2 := by
    intro t _
    have hd1 : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := by
      ext u
      have h : HasDerivAt (fun x : ℝ ↦ x * x) (1 * u + u * 1) u :=
        (hasDerivAt_id u).mul (hasDerivAt_id u)
      have h' : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        convert h using 1
        · ext x; ring
        · ring
      exact h'.deriv
    have hd2 : deriv (fun u : ℝ ↦ 2 * u) t = 2 := by simp
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2]
    norm_num
  have h := abs_cfQuadrature_sub_caputoFabrizioDeriv_le
    (α := 1 / 2) (Δτ := 1 / 10) (M₂ := 2) (n := 2) (f := fun t : ℝ ↦ t ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by fun_prop) hM₂
  convert h using 2 <;> norm_num

end

end

end Papers.arxiv_2512_06214
