module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Smain Amari,
   "Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics",
   arXiv:2512.20119 (v1), https://arxiv.org/abs/2512.20119. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hypergeometric Representation and North-Pole Uniqueness for Associated Legendre Solutions

This module constructs the canonical north-pole-regular solution of the associated Legendre
differential equation on `(0, π)` via the Gauss hypergeometric function `ordinaryHypergeometric`
and proves that every solution regular at `θ = 0⁺` is a scalar multiple of this canonical
solution, under standard Lean axioms.

## Main Definitions
- `Papers.«arxiv-2512.20119».IsAssocLegendreSol`: `C²` solutions of the associated Legendre ODE.
- `Papers.«arxiv-2512.20119».IsRegularAtNorthPole` / `IsRegularAtSouthPole`: boundedness near
  `0⁺` and `π⁻`.
- `Papers.«arxiv-2512.20119».assocLegendreHypergeom`: canonical hypergeometric solution
  `(sin θ)^|m| · ₂F₁(|m| - ν, ν + |m| + 1; |m| + 1; sin²(θ/2))`.

## Main Results
- `isAssocLegendreSol_assocLegendreHypergeom`: the canonical hypergeometric function solves the
  associated Legendre ODE on `(0, π)`.
- `isRegularAtNorthPole_assocLegendreHypergeom` and `exists_assocLegendreHypergeom_ne_zero`:
  north-pole boundedness and nontriviality on `(0, π)`.
- `eq_const_mul_assocLegendreHypergeom_of_isRegularAtNorthPole`: uniqueness up to a scalar
  multiple of north-pole-regular solutions via Wronskian barrier estimates and Picard–Lindelöf
  ODE uniqueness.
-/

namespace Papers.arxiv_2512_20119

open Filter Topology Real

public section

/-! ### Core Definitions and Basic API -/

/-- A `C²` function `Θ : ℝ → ℝ` on `(0, π)` solves the associated Legendre equation with
parameters `(ν, m)`. -/
@[expose]
def IsAssocLegendreSol (ν m : ℝ) (Θ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 Θ (Set.Ioo 0 π) ∧
    ∀ θ ∈ Set.Ioo 0 π,
      (1 / Real.sin θ) * deriv (fun s ↦ Real.sin s * deriv Θ s) θ +
        (ν * (ν + 1) - m ^ 2 / Real.sin θ ^ 2) * Θ θ = 0

/-- Definitional unfolding lemma for `IsAssocLegendreSol`. -/
theorem isAssocLegendreSol_def (ν m : ℝ) (Θ : ℝ → ℝ) :
    IsAssocLegendreSol ν m Θ ↔
      ContDiffOn ℝ 2 Θ (Set.Ioo 0 π) ∧
        ∀ θ ∈ Set.Ioo 0 π,
          (1 / Real.sin θ) * deriv (fun s ↦ Real.sin s * deriv Θ s) θ +
            (ν * (ν + 1) - m ^ 2 / Real.sin θ ^ 2) * Θ θ = 0 :=
  Iff.rfl

/-- Regularity (local boundedness) of `Θ` at the north pole `θ = 0⁺`. -/
@[expose]
def IsRegularAtNorthPole (Θ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ θ in 𝓝[>] (0 : ℝ), |Θ θ| ≤ C

/-- Definitional unfolding lemma for `IsRegularAtNorthPole`. -/
theorem isRegularAtNorthPole_def (Θ : ℝ → ℝ) :
    IsRegularAtNorthPole Θ ↔ ∃ C : ℝ, ∀ᶠ θ in 𝓝[>] (0 : ℝ), |Θ θ| ≤ C :=
  Iff.rfl

/-- Regularity (local boundedness) of `Θ` at the south pole `θ = π⁻`. -/
@[expose]
def IsRegularAtSouthPole (Θ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ θ in 𝓝[<] π, |Θ θ| ≤ C

/-- Definitional unfolding lemma for `IsRegularAtSouthPole`. -/
theorem isRegularAtSouthPole_def (Θ : ℝ → ℝ) :
    IsRegularAtSouthPole Θ ↔ ∃ C : ℝ, ∀ᶠ θ in 𝓝[<] π, |Θ θ| ≤ C :=
  Iff.rfl

/-- Canonical north-pole regular associated Legendre solution constructed via the Gauss
hypergeometric function `₂F₁`. -/
@[expose]
noncomputable def assocLegendreHypergeom (ν m θ : ℝ) : ℝ :=
  (Real.sin θ) ^ |m| *
    ordinaryHypergeometric (|m| - ν) (ν + |m| + 1) (|m| + 1) (Real.sin (θ / 2) ^ 2)

/-- Unapplied definitional equation for `assocLegendreHypergeom`. -/
theorem assocLegendreHypergeom_def (ν m : ℝ) :
    assocLegendreHypergeom ν m = fun θ ↦
      (Real.sin θ) ^ |m| *
        ordinaryHypergeometric (|m| - ν) (ν + |m| + 1) (|m| + 1) (Real.sin (θ / 2) ^ 2) := by
  rfl

/-- Pointwise evaluation of `assocLegendreHypergeom`. -/
@[simp]
theorem assocLegendreHypergeom_apply (ν m θ : ℝ) :
    assocLegendreHypergeom ν m θ =
      (Real.sin θ) ^ |m| *
        ordinaryHypergeometric (|m| - ν) (ν + |m| + 1) (|m| + 1) (Real.sin (θ / 2) ^ 2) := by
  rfl

private lemma hasDerivAt_deriv_of_contDiffOn {Θ : ℝ → ℝ}
    (hC : ContDiffOn ℝ 2 Θ (Set.Ioo 0 π)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt Θ (deriv Θ θ) θ ∧ HasDerivAt (deriv Θ) (deriv (deriv Θ) θ) θ :=
  ⟨(hC.contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by norm_num) |>.hasDerivAt,
   ((hC.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).contDiffAt
     (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by norm_num) |>.hasDerivAt⟩

private lemma differentiableAt_sin_mul_deriv {Θ : ℝ → ℝ}
    (hC : ContDiffOn ℝ 2 Θ (Set.Ioo 0 π)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    DifferentiableAt ℝ (fun s ↦ Real.sin s * deriv Θ s) θ :=
  Real.differentiableAt_sin.mul (hasDerivAt_deriv_of_contDiffOn hC hθ).2.differentiableAt

/-- Scaling a solution of the associated Legendre ODE produces a solution. -/
theorem IsAssocLegendreSol.const_mul {ν m : ℝ} {Θ : ℝ → ℝ}
    (h : IsAssocLegendreSol ν m Θ) (c : ℝ) :
    IsAssocLegendreSol ν m (fun θ ↦ c * Θ θ) := by
  rcases h with ⟨hC, hode⟩
  refine ⟨contDiffOn_const.mul hC, fun θ hθ ↦ ?_⟩
  have hprod : (fun s ↦ Real.sin s * deriv (fun t ↦ c * Θ t) s) =ᶠ[𝓝 θ]
      fun s ↦ c * (Real.sin s * deriv Θ s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    rw [deriv_const_mul c (hasDerivAt_deriv_of_contDiffOn hC hs).1.differentiableAt]
    ring
  rw [hprod.deriv_eq, deriv_const_mul c (differentiableAt_sin_mul_deriv hC hθ)]
  linear_combination c * hode θ hθ

/-- Adding two solutions of the associated Legendre ODE produces a solution. -/
theorem IsAssocLegendreSol.add {ν m : ℝ} {Θ₁ Θ₂ : ℝ → ℝ}
    (h₁ : IsAssocLegendreSol ν m Θ₁) (h₂ : IsAssocLegendreSol ν m Θ₂) :
    IsAssocLegendreSol ν m (fun θ ↦ Θ₁ θ + Θ₂ θ) := by
  rcases h₁ with ⟨hC₁, hode₁⟩
  rcases h₂ with ⟨hC₂, hode₂⟩
  refine ⟨hC₁.add hC₂, fun θ hθ ↦ ?_⟩
  have hprod : (fun s ↦ Real.sin s * deriv (fun t ↦ Θ₁ t + Θ₂ t) s) =ᶠ[𝓝 θ]
      fun s ↦ Real.sin s * deriv Θ₁ s + Real.sin s * deriv Θ₂ s := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    rw [deriv_fun_add (hasDerivAt_deriv_of_contDiffOn hC₁ hs).1.differentiableAt
      (hasDerivAt_deriv_of_contDiffOn hC₂ hs).1.differentiableAt]
    ring
  rw [hprod.deriv_eq, deriv_fun_add (differentiableAt_sin_mul_deriv hC₁ hθ)
    (differentiableAt_sin_mul_deriv hC₂ hθ)]
  linarith [hode₁ θ hθ, hode₂ θ hθ]

/-- Subtracting two solutions of the associated Legendre ODE produces a solution. -/
theorem IsAssocLegendreSol.sub {ν m : ℝ} {Θ₁ Θ₂ : ℝ → ℝ}
    (h₁ : IsAssocLegendreSol ν m Θ₁) (h₂ : IsAssocLegendreSol ν m Θ₂) :
    IsAssocLegendreSol ν m (fun θ ↦ Θ₁ θ - Θ₂ θ) := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.const_mul (-1))

/-- The associated Legendre ODE is invariant under `m ↦ -m`. -/
theorem IsAssocLegendreSol.neg_m {ν m : ℝ} {Θ : ℝ → ℝ}
    (h : IsAssocLegendreSol ν m Θ) : IsAssocLegendreSol ν (-m) Θ := by
  simpa [IsAssocLegendreSol, neg_sq] using h

/-- The associated Legendre ODE is invariant under `ν ↦ -ν - 1`. -/
theorem IsAssocLegendreSol.refl_nu {ν m : ℝ} {Θ : ℝ → ℝ}
    (h : IsAssocLegendreSol ν m Θ) : IsAssocLegendreSol (-ν - 1) m Θ := by
  refine ⟨h.1, fun θ hθ ↦ ?_⟩
  rw [show (-ν - 1) * (-ν - 1 + 1) = ν * (ν + 1) by ring]
  exact h.2 θ hθ

/-- Congruence on `(0, π)` preserves `IsAssocLegendreSol`. -/
theorem IsAssocLegendreSol.congr_on {ν m : ℝ} {Θ₁ Θ₂ : ℝ → ℝ}
    (h₁ : IsAssocLegendreSol ν m Θ₁) (heq : ∀ θ ∈ Set.Ioo 0 π, Θ₁ θ = Θ₂ θ) :
    IsAssocLegendreSol ν m Θ₂ := by
  rcases h₁ with ⟨hC₁, hode₁⟩
  have heqOn : Set.EqOn Θ₂ Θ₁ (Set.Ioo 0 π) := fun θ hθ ↦ (heq θ hθ).symm
  refine ⟨hC₁.congr heqOn, fun θ hθ ↦ ?_⟩
  have hinner : ∀ s ∈ Set.Ioo 0 π, deriv Θ₁ s = deriv Θ₂ s := fun s hs ↦ by
    have hev : Θ₁ =ᶠ[𝓝 s] Θ₂ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact heq u hu
    exact hev.deriv_eq
  have hprod : (fun s ↦ Real.sin s * deriv Θ₁ s) =ᶠ[𝓝 θ]
      fun s ↦ Real.sin s * deriv Θ₂ s := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    rw [hinner s hs]
  rw [← hprod.deriv_eq, ← heq θ hθ]
  exact hode₁ θ hθ

/-- North-pole regularity is preserved under scalar multiplication. -/
theorem IsRegularAtNorthPole.const_mul {Θ : ℝ → ℝ}
    (h : IsRegularAtNorthPole Θ) (c : ℝ) :
    IsRegularAtNorthPole (fun θ ↦ c * Θ θ) := by
  rcases h with ⟨C, hC⟩
  refine ⟨|c| * C, hC.mono fun θ hθ ↦ ?_⟩
  rw [abs_mul]
  gcongr

/-- South-pole regularity is preserved under scalar multiplication. -/
theorem IsRegularAtSouthPole.const_mul {Θ : ℝ → ℝ}
    (h : IsRegularAtSouthPole Θ) (c : ℝ) :
    IsRegularAtSouthPole (fun θ ↦ c * Θ θ) := by
  rcases h with ⟨C, hC⟩
  refine ⟨|c| * C, hC.mono fun θ hθ ↦ ?_⟩
  rw [abs_mul]
  gcongr

/-- Sectoral specialization `ν = |m|`: `assocLegendreHypergeom |m| m θ = (sin θ)^|m|`. -/
theorem assocLegendreHypergeom_sectoral (m θ : ℝ) :
    assocLegendreHypergeom |m| m θ = (Real.sin θ) ^ |m| := by
  rw [assocLegendreHypergeom_apply, sub_self, ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hsum : (∑' n : ℕ,
      (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 0 *
        (ascPochhammer ℝ n).eval (|m| + |m| + 1) *
        ((ascPochhammer ℝ n).eval (|m| + 1))⁻¹) •
          (Real.sin (θ / 2) ^ 2) ^ n)) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  rw [hsum, mul_one]

/-- Sectoral specialization for `0 ≤ m`: `assocLegendreHypergeom m m θ = (sin θ)^m`. -/
theorem assocLegendreHypergeom_sectoral_of_nonneg {m : ℝ} (hm : 0 ≤ m) (θ : ℝ) :
    assocLegendreHypergeom m m θ = (Real.sin θ) ^ m := by
  simpa [abs_of_nonneg hm] using assocLegendreHypergeom_sectoral m θ

/-! ### Step A: Hypergeometric Power Series Calculus and the Associated Legendre ODE -/

private lemma ordinaryHypergeometricSeries_radius_ge_one {a b c : ℝ} (hc : 0 < c) :
    1 ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
  by_cases ha : ∃ k : ℕ, (k : ℝ) = -a
  · rcases ha with ⟨k, hk⟩
    rw [show a = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  · by_cases hb : ∃ k : ℕ, (k : ℝ) = -b
    · rcases hb with ⟨k, hk⟩
      rw [show b = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    · have habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -c := fun kn ↦
        ⟨fun h ↦ ha ⟨kn, h⟩, fun h ↦ hb ⟨kn, h⟩,
          fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) kn]⟩
      rw [ordinaryHypergeometricSeries_radius_eq_one (𝔸 := ℝ) a b c habc]

private lemma hypergeom_coeff_recurrence {a b c : ℝ} (hc : 0 < c) (n : ℕ) :
    ((n + 1 : ℝ) * (c + n)) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  unfold ordinaryHypergeometricCoefficient
  have hcn : (ascPochhammer ℝ n).eval c ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcn1 : c + (n : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ascPochhammer_succ_right]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
  field_simp [hcn, hcn1, hnf, hn1]

private lemma radius_shift_deriv {u : ℕ → ℝ}
    (hr : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u).radius) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (n + 1 : ℝ) * u (n + 1))).radius := by
  refine le_of_forall_lt fun s hs ↦ ?_
  set r : NNReal := s.toNNReal
  have hsr : (r : ENNReal) = s := ENNReal.coe_toNNReal (ne_top_of_lt hs)
  rw [← hsr] at hs ⊢
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast hs
  obtain ⟨r₁, hrr₁, hr₁1⟩ := exists_between hr1'
  obtain ⟨r', hr₁r', hr'1⟩ := exists_between hr₁1
  have hr₁_nn : 0 ≤ r₁ := le_trans r.coe_nonneg hrr₁.le
  have hr'_pos : 0 < r' := lt_of_le_of_lt hr₁_nn hr₁r'
  let ρ₁ : NNReal := ⟨r₁, hr₁_nn⟩
  let ρ : NNReal := ⟨r', hr'_pos.le⟩
  have hρ_lt : (ρ : ENNReal) < (FormalMultilinearSeries.ofScalars ℝ u).radius :=
    lt_of_lt_of_le (by exact_mod_cast hr'1) hr
  obtain ⟨C, hC0, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℝ u).norm_mul_pow_le_of_lt_radius hρ_lt
  have hratio : r₁ / r' < 1 := (div_lt_one hr'_pos).2 hr₁r'
  have hratio_nn : 0 ≤ r₁ / r' := div_nonneg hr₁_nn hr'_pos.le
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) * (r₁ / r') ^ n)) atTop (𝓝 0) := by
    simpa [pow_one, add_mul] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 hratio_nn hratio).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio)
  obtain ⟨M, hM⟩ := htend.bddAbove_range.imp fun M hM n ↦ hM ⟨n, rfl⟩
  have hle : (ρ₁ : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (n + 1 : ℝ) * u (n + 1))).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (M * C / r') fun n ↦ ?_
    have hbound : |u (n + 1)| * r' ^ (n + 1) ≤ C := by
      have hρ_val : (ρ : ℝ) = r' := rfl
      rw [← hρ_val]
      simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hC (n + 1)
    have hρ₁ : (ρ₁ : ℝ) = r₁ := rfl
    have hstep : ‖FormalMultilinearSeries.ofScalars ℝ (fun k ↦ (k + 1 : ℝ) * u (k + 1)) n‖ *
        (ρ₁ : ℝ) ^ n = ((n + 1 : ℝ) * (r₁ / r') ^ n) * (|u (n + 1)| * r' ^ (n + 1)) / r' := by
      rw [hρ₁]
      simp only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
      rw [div_pow, pow_succ]
      field_simp [hr'_pos.ne']
    rw [hstep]
    have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
    gcongr
    exact hM n
  exact lt_of_lt_of_le (by exact_mod_cast hrr₁) hle

private lemma summable_norm_of_radius_ge_one {u : ℕ → ℝ}
    (hr : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u).radius) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖u n‖ * r ^ n) := by
  let ρ : NNReal := ⟨r, hr0⟩
  have hρ : (ρ : ENNReal) < (FormalMultilinearSeries.ofScalars ℝ u).radius :=
    lt_of_lt_of_le (by exact_mod_cast hr1) hr
  have hs := (FormalMultilinearSeries.ofScalars ℝ u).summable_norm_mul_pow hρ
  change Summable (fun n : ℕ ↦ ‖u n‖ * (ρ : ℝ) ^ n)
  simpa [Real.norm_eq_abs] using hs

private lemma hasDerivAt_tsum_pow_of_radius_ge_one {u : ℕ → ℝ}
    (hr : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u).radius) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, u n * x ^ n)
      (∑' n : ℕ, ((n + 1 : ℝ) * u (n + 1)) * t ^ n) t := by
  obtain ⟨r, htr, hr1⟩ := exists_between ht
  have hr0 : 0 ≤ r := le_trans (abs_nonneg t) htr.le
  have hsum_d : Summable (fun n : ℕ ↦ ‖(n + 1 : ℝ) * u (n + 1)‖ * r ^ n) :=
    summable_norm_of_radius_ge_one (radius_shift_deriv hr) hr0 hr1
  have hsum_b : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else ‖(n : ℝ) * u n‖ * r ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using hsum_d
  have hsum_0 : Summable (fun n : ℕ ↦ u n * (0 : ℝ) ^ n) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hn)]
  have hbound_y : ∀ (n : ℕ) {y : ℝ}, ‖y‖ ≤ r →
      ‖u n * ((n : ℝ) * y ^ (n - 1))‖ ≤
        if n = 0 then (0 : ℝ) else ‖(n : ℝ) * u n‖ * r ^ (n - 1) := by
    intro n y hy
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, norm_mul, norm_pow]
      calc ‖u (k + 1)‖ * (‖(k : ℝ) + 1‖ * ‖y‖ ^ k)
          = ‖(k : ℝ) + 1‖ * ‖u (k + 1)‖ * ‖y‖ ^ k := by ring
        _ ≤ ‖(k : ℝ) + 1‖ * ‖u (k + 1)‖ * r ^ k := by gcongr
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-r) r :=
    ⟨neg_lt_zero.mpr (lt_of_le_of_lt (abs_nonneg t) htr), lt_of_le_of_lt (abs_nonneg t) htr⟩
  have hder := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
    (u := fun (n : ℕ) ↦ if n = 0 then (0 : ℝ) else ‖(n : ℝ) * u n‖ * r ^ (n - 1))
    (g := fun (n : ℕ) (x : ℝ) ↦ u n * x ^ n)
    (g' := fun (n : ℕ) (x : ℝ) ↦ u n * ((n : ℝ) * x ^ (n - 1)))
    hsum_b isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (u n))
    (fun n y hy ↦ hbound_y n (abs_lt.mpr hy).le) h0mem hsum_0 (abs_lt.mp htr)
  have htsum_eq : (∑' n : ℕ, u n * ((n : ℝ) * t ^ (n - 1))) =
      ∑' n : ℕ, ((n + 1 : ℝ) * u (n + 1)) * t ^ n := by
    rw [(Summable.of_norm_bounded hsum_b fun n ↦ hbound_y n htr.le).tsum_eq_zero_add]
    simp [mul_comm, mul_left_comm]
  rwa [htsum_eq] at hder

private lemma hypergeom_contDiffOn {a b c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ ⊤ (ordinaryHypergeometric a b c : ℝ → ℝ) (Set.Ioo (-1) 1) := by
  have hr := ordinaryHypergeometricSeries_radius_ge_one (a := a) (b := b) hc
  have hfp := (ordinaryHypergeometricSeries ℝ a b c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one hr)
  have han : AnalyticOnNhd ℝ (ordinaryHypergeometric a b c : ℝ → ℝ) (Set.Ioo (-1) 1) := by
    intro x hx
    refine hfp.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le
      (by simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_lt_one.mpr (abs_lt.mpr hx)) hr
  exact (han.contDiffOn isOpen_Ioo.uniqueDiffOn).of_le le_top

private lemma hypergeom_ode {a b c : ℝ} (hc : 0 < c) {t : ℝ} (ht : |t| < 1) :
    t * (1 - t) * deriv (deriv (ordinaryHypergeometric a b c : ℝ → ℝ)) t +
      (c - (a + b + 1) * t) * deriv (ordinaryHypergeometric a b c : ℝ → ℝ) t -
      a * b * ordinaryHypergeometric a b c t = 0 := by
  let u : ℕ → ℝ := ordinaryHypergeometricCoefficient a b c
  let u₁ : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * u (n + 1)
  let u₂ : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * u₁ (n + 1)
  have hr₀ : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u).radius :=
    ordinaryHypergeometricSeries_radius_ge_one hc
  have hr₁ : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u₁).radius := radius_shift_deriv hr₀
  have hr₂ : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u₂).radius := radius_shift_deriv hr₁
  have hEq : (ordinaryHypergeometric a b c : ℝ → ℝ) = fun x ↦ ∑' n : ℕ, u n * x ^ n :=
    funext fun x ↦ by
      rw [ordinaryHypergeometric_eq_tsum]
      simp [u]
  have hd₁_all : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (ordinaryHypergeometric a b c : ℝ → ℝ) x = ∑' n : ℕ, u₁ n * x ^ n := fun x hx ↦ by
    rw [hEq]
    exact (hasDerivAt_tsum_pow_of_radius_ge_one hr₀ (abs_lt.mpr hx)).deriv
  have hd₂ : deriv (deriv (ordinaryHypergeometric a b c : ℝ → ℝ)) t =
      ∑' n : ℕ, u₂ n * t ^ n := by
    have hev : deriv (ordinaryHypergeometric a b c : ℝ → ℝ) =ᶠ[𝓝 t]
        fun x ↦ ∑' n : ℕ, u₁ n * x ^ n := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with x hx
      exact hd₁_all x hx
    rw [hev.deriv_eq]
    exact (hasDerivAt_tsum_pow_of_radius_ge_one hr₁ ht).deriv
  have hsum₀ : Summable (fun n : ℕ ↦ u n * t ^ n) :=
    Summable.of_norm (by simpa [norm_mul, norm_pow] using
      summable_norm_of_radius_ge_one hr₀ (abs_nonneg t) ht)
  have hsum₁ : Summable (fun n : ℕ ↦ u₁ n * t ^ n) :=
    Summable.of_norm (by simpa [norm_mul, norm_pow] using
      summable_norm_of_radius_ge_one hr₁ (abs_nonneg t) ht)
  have hsum₂ : Summable (fun n : ℕ ↦ u₂ n * t ^ n) :=
    Summable.of_norm (by simpa [norm_mul, norm_pow] using
      summable_norm_of_radius_ge_one hr₂ (abs_nonneg t) ht)
  have hs_A : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * (n : ℝ) * u (n + 1)) * t ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hsum₂.mul_left t).congr fun n ↦ ?_
    simp only [u₂, u₁, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hs_B : Summable (fun n : ℕ ↦ ((n : ℝ) * ((n : ℝ) - 1) * u n) * t ^ n) := by
    rw [← summable_nat_add_iff 2]
    refine (hsum₂.mul_left (t ^ 2)).congr fun n ↦ ?_
    simp only [u₂, u₁, Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring
  have hs_C : Summable (fun n : ℕ ↦ (c * u₁ n) * t ^ n) :=
    (hsum₁.mul_left c).congr fun n ↦ by ring
  have hs_D : Summable (fun n : ℕ ↦ ((a + b + 1) * ((n : ℝ) * u n)) * t ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hsum₁.mul_left ((a + b + 1) * t)).congr fun n ↦ ?_
    simp only [u₁, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hs_E : Summable (fun n : ℕ ↦ (a * b * u n) * t ^ n) :=
    (hsum₀.mul_left (a * b)).congr fun n ↦ by ring
  have htu₂ : t * ∑' n : ℕ, u₂ n * t ^ n =
      ∑' n : ℕ, ((n + 1 : ℝ) * (n : ℝ) * u (n + 1)) * t ^ n := by
    rw [← tsum_mul_left, hs_A.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    congr 1
    ext n
    simp only [u₂, u₁, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have ht2u₂ : t ^ 2 * ∑' n : ℕ, u₂ n * t ^ n =
      ∑' n : ℕ, ((n : ℝ) * ((n : ℝ) - 1) * u n) * t ^ n := by
    rw [← tsum_mul_left, hs_B.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [((summable_nat_add_iff 1).mpr hs_B).tsum_eq_zero_add]
    simp only [Nat.cast_add, Nat.cast_one, zero_add, sub_self, mul_zero, zero_mul]
    congr 1
    ext n
    simp only [u₂, u₁, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have htu₁ : t * ∑' n : ℕ, u₁ n * t ^ n = ∑' n : ℕ, ((n : ℝ) * u n) * t ^ n := by
    have hs_u : Summable (fun n : ℕ ↦ ((n : ℝ) * u n) * t ^ n) := by
      rw [← summable_nat_add_iff 1]
      refine (hsum₁.mul_left t).congr fun n ↦ ?_
      simp only [u₁, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [← tsum_mul_left, hs_u.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    congr 1
    ext n
    simp only [u₁, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [hd₂, hd₁_all t (abs_lt.mp ht), hEq]
  have hsplit :
      t * (1 - t) * (∑' n : ℕ, u₂ n * t ^ n) +
        (c - (a + b + 1) * t) * (∑' n : ℕ, u₁ n * t ^ n) -
        a * b * (∑' n : ℕ, u n * t ^ n) =
      (t * ∑' n : ℕ, u₂ n * t ^ n) - (t ^ 2 * ∑' n : ℕ, u₂ n * t ^ n) +
        (c * ∑' n : ℕ, u₁ n * t ^ n) - (a + b + 1) * (t * ∑' n : ℕ, u₁ n * t ^ n) -
        (a * b * ∑' n : ℕ, u n * t ^ n) := by ring
  have htsum_C : (∑' n : ℕ, c * (u₁ n * t ^ n)) = ∑' n : ℕ, (c * u₁ n) * t ^ n := by
    congr 1
    ext n
    ring
  have htsum_D : (∑' n : ℕ, (a + b + 1) * ((n : ℝ) * u n * t ^ n)) =
      ∑' n : ℕ, ((a + b + 1) * ((n : ℝ) * u n)) * t ^ n := by
    congr 1
    ext n
    ring
  have htsum_E : (∑' n : ℕ, a * b * (u n * t ^ n)) = ∑' n : ℕ, (a * b * u n) * t ^ n := by
    congr 1
    ext n
    ring
  rw [hsplit, htu₂, ht2u₂, htu₁, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    htsum_C, htsum_D, htsum_E,
    ← hs_A.tsum_sub hs_B, ← (hs_A.sub hs_B).tsum_add hs_C,
    ← ((hs_A.sub hs_B).add hs_C).tsum_sub hs_D,
    ← (((hs_A.sub hs_B).add hs_C).sub hs_D).tsum_sub hs_E]
  convert tsum_zero with n
  have hrec := hypergeom_coeff_recurrence (a := a) (b := b) hc n
  change ((n + 1 : ℝ) * (c + n)) * u (n + 1) = (a + n) * (b + n) * u n at hrec
  simp only [u₁]
  linear_combination (t ^ n) * hrec

private lemma sin_half_sq_eq (θ : ℝ) : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
  linarith

private lemma sin_half_sq_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Real.sin (θ / 2) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [sin_half_sq_eq]
  have h1 : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ.2.le hθ.1
  have h2 : -1 < Real.cos θ := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (le_refl π) hθ.2
  exact ⟨by linarith, by linarith⟩

/-- The canonical hypergeometric function `assocLegendreHypergeom ν m` solves the associated
Legendre ODE on `(0, π)`. -/
theorem isAssocLegendreSol_assocLegendreHypergeom (ν m : ℝ) :
    IsAssocLegendreSol ν m (assocLegendreHypergeom ν m) := by
  set α : ℝ := |m|
  set a : ℝ := α - ν
  set b : ℝ := ν + α + 1
  set c : ℝ := α + 1
  have hc : 0 < c := by positivity
  let u : ℝ → ℝ := ordinaryHypergeometric a b c
  let t : ℝ → ℝ := fun θ ↦ Real.sin (θ / 2) ^ 2
  have ht_eq : t = fun θ ↦ (1 - Real.cos θ) / 2 := funext sin_half_sq_eq
  have ht_smooth : ContDiff ℝ ⊤ t := by
    rw [ht_eq]
    exact (contDiff_const.sub Real.contDiff_cos).div_const 2
  have hu_smooth : ContDiffOn ℝ ⊤ u (Set.Ioo (-1) 1) := hypergeom_contDiffOn hc
  have hsin_pos : ∀ θ ∈ Set.Ioo 0 π, 0 < Real.sin θ := fun _ hθ ↦
    Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hmaps : Set.MapsTo t (Set.Ioo 0 π) (Set.Ioo (-1) 1) := fun θ hθ ↦
    ⟨by linarith [(sin_half_sq_mem_Ioo hθ).1], (sin_half_sq_mem_Ioo hθ).2⟩
  have hC : ContDiffOn ℝ 2 (assocLegendreHypergeom ν m) (Set.Ioo 0 π) :=
    ((Real.contDiff_sin.contDiffOn.of_le le_top).rpow_const_of_ne
      fun θ hθ ↦ (hsin_pos θ hθ).ne').mul
      ((hu_smooth.comp ht_smooth.contDiffOn hmaps).of_le le_top)
  refine ⟨hC, fun θ hθ ↦ ?_⟩
  have hs : 0 < Real.sin θ := hsin_pos θ hθ
  have hs_ne : Real.sin θ ≠ 0 := hs.ne'
  have ht_Ioo : t θ ∈ Set.Ioo (0 : ℝ) 1 := sin_half_sq_mem_Ioo hθ
  have ht_abs : |t θ| < 1 := abs_lt.mpr ⟨by linarith [ht_Ioo.1], ht_Ioo.2⟩
  have ht_deriv : ∀ φ : ℝ, HasDerivAt t (Real.sin φ / 2) φ := fun φ ↦ by
    rw [ht_eq]
    simpa using ((hasDerivAt_const φ (1 : ℝ)).sub (Real.hasDerivAt_cos φ)).div_const 2
  have hu_deriv : ∀ φ ∈ Set.Ioo 0 π,
      HasDerivAt u (deriv u (t φ)) (t φ) ∧
        HasDerivAt (deriv u) (deriv (deriv u) (t φ)) (t φ) := fun φ hφ ↦ by
    have h2 : ContDiffOn ℝ 2 u (Set.Ioo (-1) 1) := hu_smooth.of_le le_top
    exact ⟨(h2.contDiffAt (isOpen_Ioo.mem_nhds (hmaps hφ))).differentiableAt (by norm_num)
        |>.hasDerivAt,
      ((h2.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).contDiffAt
        (isOpen_Ioo.mem_nhds (hmaps hφ))).differentiableAt (by norm_num) |>.hasDerivAt⟩
  have hd_sα : ∀ φ ∈ Set.Ioo 0 π, HasDerivAt (fun x ↦ (Real.sin x) ^ α)
      (α * (Real.sin φ) ^ (α - 1) * Real.cos φ) φ := fun φ hφ ↦ by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sin φ).rpow_const (p := α) (Or.inl (hsin_pos φ hφ).ne')
  have hev : (fun φ ↦ Real.sin φ * deriv (assocLegendreHypergeom ν m) φ) =ᶠ[𝓝 θ]
      fun φ ↦ α * (Real.sin φ) ^ α * Real.cos φ * u (t φ) +
        (1 / 2) * (Real.sin φ) ^ (α + 2) * deriv u (t φ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with φ hφ
    have hsp : 0 < Real.sin φ := hsin_pos φ hφ
    have hd_ut : HasDerivAt (fun x ↦ u (t x)) (deriv u (t φ) * (Real.sin φ / 2)) φ :=
      (hu_deriv φ hφ).1.comp φ (ht_deriv φ)
    have hd_prod : HasDerivAt (assocLegendreHypergeom ν m)
        ((α * (Real.sin φ) ^ (α - 1) * Real.cos φ) * u (t φ) +
          (Real.sin φ) ^ α * (deriv u (t φ) * (Real.sin φ / 2))) φ := by
      rw [assocLegendreHypergeom_def]
      exact (hd_sα φ hφ).fun_mul hd_ut
    rw [hd_prod.deriv]
    have hp1 : Real.sin φ * (Real.sin φ) ^ (α - 1) = (Real.sin φ) ^ α := by
      calc Real.sin φ * (Real.sin φ) ^ (α - 1)
          = (Real.sin φ) ^ (1 : ℝ) * (Real.sin φ) ^ (α - 1) := by rw [Real.rpow_one]
        _ = (Real.sin φ) ^ (1 + (α - 1)) := (Real.rpow_add hsp 1 (α - 1)).symm
        _ = (Real.sin φ) ^ α := by ring_nf
    have hp2 : Real.sin φ * (Real.sin φ) ^ α * Real.sin φ = (Real.sin φ) ^ (α + 2) := by
      rw [Real.rpow_add hsp, Real.rpow_two]
      ring
    linear_combination α * Real.cos φ * u (t φ) * hp1 + (1 / 2) * deriv u (t φ) * hp2
  rw [hev.deriv_eq]
  have hd_sα2 : HasDerivAt (fun x ↦ (Real.sin x) ^ (α + 2))
      ((α + 2) * (Real.sin θ) ^ (α + 1) * Real.cos θ) θ := by
    have := (Real.hasDerivAt_sin θ).rpow_const (p := α + 2) (Or.inl hs_ne)
    rw [show α + 2 - 1 = α + 1 by ring] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hd_ut : HasDerivAt (fun x ↦ u (t x)) (deriv u (t θ) * (Real.sin θ / 2)) θ :=
    (hu_deriv θ hθ).1.comp θ (ht_deriv θ)
  have hd_u't : HasDerivAt (fun x ↦ deriv u (t x))
      (deriv (deriv u) (t θ) * (Real.sin θ / 2)) θ :=
    (hu_deriv θ hθ).2.comp θ (ht_deriv θ)
  have hd_term1 : HasDerivAt (fun φ ↦ α * (Real.sin φ) ^ α * Real.cos φ * u (t φ))
      ((((α * (α * (Real.sin θ) ^ (α - 1) * Real.cos θ)) * Real.cos θ +
        (α * (Real.sin θ) ^ α) * (-Real.sin θ)) * u (t θ)) +
        (α * (Real.sin θ) ^ α * Real.cos θ) * (deriv u (t θ) * (Real.sin θ / 2))) θ :=
    (((hd_sα θ hθ).const_mul α).fun_mul (Real.hasDerivAt_cos θ)).fun_mul hd_ut
  have hd_term2 : HasDerivAt (fun φ ↦ (1 / 2) * (Real.sin φ) ^ (α + 2) * deriv u (t φ))
      (((1 / 2) * ((α + 2) * (Real.sin θ) ^ (α + 1) * Real.cos θ)) * deriv u (t θ) +
        ((1 / 2) * (Real.sin θ) ^ (α + 2)) * (deriv (deriv u) (t θ) * (Real.sin θ / 2))) θ :=
    (hd_sα2.const_mul (1 / 2)).fun_mul hd_u't
  rw [(hd_term1.fun_add hd_term2).deriv, assocLegendreHypergeom_apply]
  have hp_sub : (Real.sin θ) ^ (α - 1) = (Real.sin θ) ^ α / Real.sin θ := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  have hp_add1 : (Real.sin θ) ^ (α + 1) = (Real.sin θ) ^ α * Real.sin θ := by
    rw [Real.rpow_add hs, Real.rpow_one]
  have hp_add2 : (Real.sin θ) ^ (α + 2) = (Real.sin θ) ^ α * Real.sin θ ^ 2 := by
    rw [Real.rpow_add hs, Real.rpow_two]
  rw [hp_sub, hp_add1, hp_add2]
  have hode := hypergeom_ode (a := a) (b := b) hc ht_abs
  set u₀ : ℝ := u (t θ)
  set u₁ : ℝ := deriv u (t θ)
  set u₂ : ℝ := deriv (deriv u) (t θ)
  have ht_val : t θ = (1 - Real.cos θ) / 2 := sin_half_sq_eq θ
  have ht_prod : t θ * (1 - t θ) = Real.sin θ ^ 2 / 4 := by
    rw [ht_val]
    linear_combination -(Real.sin_sq_add_cos_sq θ) / 4
  have hfac :
      (1 / Real.sin θ) *
          ((((α * (α * ((Real.sin θ) ^ α / Real.sin θ) * Real.cos θ)) * Real.cos θ +
            (α * (Real.sin θ) ^ α) * (-Real.sin θ)) * u₀) +
            (α * (Real.sin θ) ^ α * Real.cos θ) * (u₁ * (Real.sin θ / 2)) +
            (((1 / 2) * ((α + 2) * ((Real.sin θ) ^ α * Real.sin θ) * Real.cos θ)) * u₁ +
              ((1 / 2) * ((Real.sin θ) ^ α * Real.sin θ ^ 2)) * (u₂ * (Real.sin θ / 2)))) +
        (ν * (ν + 1) - m ^ 2 / Real.sin θ ^ 2) * ((Real.sin θ) ^ α * u₀) =
      (Real.sin θ) ^ α *
        (t θ * (1 - t θ) * u₂ + (c - (a + b + 1) * t θ) * u₁ - a * b * u₀) := by
    rw [ht_prod, ht_val, show m ^ 2 = α ^ 2 from (sq_abs m).symm]
    have hs2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    field_simp [hs_ne, hs2]
    linear_combination (16 * α ^ 2 * u₀) * Real.cos_sq' θ
  rw [hfac, hode, mul_zero]

/-- Asymptotic normalization at the north pole: `assocLegendreHypergeom ν m θ / (sin θ)^|m| → 1`
as `θ → 0⁺`. -/
theorem tendsto_assocLegendreHypergeom_div_sin_rpow_zero (ν m : ℝ) :
    Tendsto (fun θ ↦ assocLegendreHypergeom ν m θ / (Real.sin θ) ^ |m|) (𝓝[>] 0) (𝓝 1) := by
  have hu_cont : ContinuousAt
      (ordinaryHypergeometric (|m| - ν) (ν + |m| + 1) (|m| + 1) : ℝ → ℝ) 0 :=
    (hypergeom_contDiffOn (by positivity)).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have ht_tend : Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu_tend : Tendsto (fun θ : ℝ ↦
      ordinaryHypergeometric (|m| - ν) (ν + |m| + 1) (|m| + 1) (Real.sin (θ / 2) ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, ordinaryHypergeometric_zero] using hu_cont.tendsto.comp ht_tend
  refine hu_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  rw [assocLegendreHypergeom_apply, mul_div_cancel_left₀ _
    (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _).ne']

/-- The canonical hypergeometric solution `assocLegendreHypergeom ν m` is regular at `θ = 0⁺`. -/
theorem isRegularAtNorthPole_assocLegendreHypergeom (ν m : ℝ) :
    IsRegularAtNorthPole (assocLegendreHypergeom ν m) := by
  have h1 := tendsto_assocLegendreHypergeom_div_sin_rpow_zero ν m
  refine ⟨2, ?_⟩
  filter_upwards [h1.eventually (Metric.ball_mem_nhds (1 : ℝ) zero_lt_one),
    Ioo_mem_nhdsGT Real.pi_pos] with θ hθ hIoo
  rw [Real.dist_eq] at hθ
  have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
  have hpow_pos : 0 < (Real.sin θ) ^ |m| := Real.rpow_pos_of_pos hsp _
  have hpow_le : (Real.sin θ) ^ |m| ≤ 1 :=
    Real.rpow_le_one hsp.le (Real.sin_le_one θ) (abs_nonneg m)
  have hrat : |assocLegendreHypergeom ν m θ / ((Real.sin θ) ^ |m|)| ≤ 2 := by
    linarith [abs_sub_abs_le_abs_sub (assocLegendreHypergeom ν m θ / ((Real.sin θ) ^ |m|)) 1,
      abs_one (α := ℝ)]
  rw [abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos] at hrat
  nlinarith

/-- The canonical hypergeometric solution `assocLegendreHypergeom ν m` is not identically zero on
`(0, π)`. -/
theorem exists_assocLegendreHypergeom_ne_zero (ν m : ℝ) :
    ∃ θ ∈ Set.Ioo 0 π, assocLegendreHypergeom ν m θ ≠ 0 := by
  have h1 := tendsto_assocLegendreHypergeom_div_sin_rpow_zero ν m
  obtain ⟨θ, hIoo, hgt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT Real.pi_pos)
    (h1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  refine ⟨θ, hIoo, fun h0 ↦ ?_⟩
  rw [h0, zero_div] at hgt
  linarith

/-! ### Step B: Uniqueness of North-Pole Regular Solutions -/

private lemma wronskian_const {ν m : ℝ} {Θ₁ Θ₂ : ℝ → ℝ}
    (h₁ : IsAssocLegendreSol ν m Θ₁) (h₂ : IsAssocLegendreSol ν m Θ₂) :
    ∃ C_W : ℝ, ∀ θ ∈ Set.Ioo 0 π,
      Real.sin θ * (Θ₁ θ * deriv Θ₂ θ - deriv Θ₁ θ * Θ₂ θ) = C_W := by
  let W : ℝ → ℝ := fun θ ↦ Real.sin θ * (Θ₁ θ * deriv Θ₂ θ - deriv Θ₁ θ * Θ₂ θ)
  have hW_deriv : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt W 0 θ := fun θ hθ ↦ by
    have hW_eq : W = fun s ↦
        Θ₁ s * (Real.sin s * deriv Θ₂ s) - (Real.sin s * deriv Θ₁ s) * Θ₂ s := by
      ext s
      simp only [W]
      ring
    rw [hW_eq]
    have hW' := ((hasDerivAt_deriv_of_contDiffOn h₁.1 hθ).1.mul
      (differentiableAt_sin_mul_deriv h₂.1 hθ).hasDerivAt).sub
      ((differentiableAt_sin_mul_deriv h₁.1 hθ).hasDerivAt.mul
      (hasDerivAt_deriv_of_contDiffOn h₂.1 hθ).1)
    have hs_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have he1 : deriv (fun s ↦ Real.sin s * deriv Θ₁ s) θ =
        -Real.sin θ * (ν * (ν + 1) - m ^ 2 / Real.sin θ ^ 2) * Θ₁ θ := by
      have hode1 := h₁.2 θ hθ
      field_simp [hs_ne] at hode1 ⊢
      linarith
    have he2 : deriv (fun s ↦ Real.sin s * deriv Θ₂ s) θ =
        -Real.sin θ * (ν * (ν + 1) - m ^ 2 / Real.sin θ ^ 2) * Θ₂ θ := by
      have hode2 := h₂.2 θ hθ
      field_simp [hs_ne] at hode2 ⊢
      linarith
    convert hW' using 1
    rw [he1, he2]
    ring
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun θ hθ ↦ (hW_deriv θ hθ).differentiableAt.differentiableWithinAt)
    (fun θ hθ ↦ (hW_deriv θ hθ).deriv)

private lemma assocLegendreSol_eq_zero_of_eq_zero_at {ν m : ℝ} {h : ℝ → ℝ}
    (hh : IsAssocLegendreSol ν m h) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 π)
    (h0 : h t₀ = 0) (hd0 : deriv h t₀ = 0) :
    ∀ θ ∈ Set.Ioo 0 π, h θ = 0 := by
  intro θ hθ
  set a : ℝ := min (t₀ / 2) (θ / 2)
  set b : ℝ := max ((t₀ + π) / 2) ((θ + π) / 2)
  have ha_pos : 0 < a := lt_min (by linarith [ht₀.1]) (by linarith [hθ.1])
  have hb_lt : b < π := max_lt (by linarith [ht₀.2]) (by linarith [hθ.2])
  have ht₀_mem : t₀ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith [ht₀.1]),
     lt_of_lt_of_le (by linarith [ht₀.2]) (le_max_left _ _)⟩
  have hθ_mem : θ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [hθ.1]),
     lt_of_lt_of_le (by linarith [hθ.2]) (le_max_right _ _)⟩
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 π := fun t ht ↦
    ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 hb_lt⟩
  obtain ⟨t_min, ht_min, hmin_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨t₀, ht₀_mem.1.le, ht₀_mem.2.le⟩ Real.continuous_sin.continuousOn
  set s₀ : ℝ := Real.sin t_min
  have hs₀_pos : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi (hsub ht_min).1 (hsub ht_min).2
  let M : ℝ := 1 + 1 / s₀ + |ν * (ν + 1)| + m ^ 2 / s₀ ^ 2
  let K : NNReal := ⟨M, by positivity⟩
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p ↦
    (p.2, -(Real.cos t / Real.sin t) * p.2 - (ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2) * p.1)
  have hlip : ∀ t ∈ Set.Ioo a b, LipschitzOnWith K (v t) Set.univ := fun t ht ↦ by
    rw [lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    have hs_ge : s₀ ≤ Real.sin t := hmin_le ⟨ht.1.le, ht.2.le⟩
    have hs_pos : 0 < Real.sin t := lt_of_lt_of_le hs₀_pos hs_ge
    have hc_le : |Real.cos t / Real.sin t| ≤ 1 / s₀ := by
      rw [abs_div, abs_of_pos hs_pos]
      exact div_le_div₀ zero_le_one (Real.abs_cos_le_one t) hs₀_pos hs_ge
    have hq_le : |ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2| ≤ |ν * (ν + 1)| + m ^ 2 / s₀ ^ 2 := by
      calc |ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2|
          ≤ |ν * (ν + 1)| + |m ^ 2 / Real.sin t ^ 2| := abs_sub _ _
        _ = |ν * (ν + 1)| + m ^ 2 / Real.sin t ^ 2 := by
            rw [abs_of_nonneg (div_nonneg (sq_nonneg m) (sq_nonneg (Real.sin t)))]
        _ ≤ |ν * (ν + 1)| + m ^ 2 / s₀ ^ 2 := by gcongr
    rw [Prod.dist_eq, Prod.dist_eq]
    have hnn : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_trans dist_nonneg (le_max_left _ _)
    refine max_le ?_ ?_
    · have hM1 : 1 ≤ M := by
        dsimp [M]
        linarith [show 0 ≤ 1 / s₀ + |ν * (ν + 1)| + m ^ 2 / s₀ ^ 2 by positivity]
      calc dist (v t p).1 (v t q).1 = dist p.2 q.2 := rfl
        _ ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
        _ ≤ (K : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) := by
            change max (dist p.1 q.1) (dist p.2 q.2) ≤ M * max (dist p.1 q.1) (dist p.2 q.2)
            nlinarith
    · have hv_diff : (v t p).2 - (v t q).2 =
          -(Real.cos t / Real.sin t) * (p.2 - q.2) -
            (ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2) * (p.1 - q.1) := by
        simp only [v]
        ring
      rw [Real.dist_eq, hv_diff]
      have hd1 : |p.1 - q.1| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [← Real.dist_eq]
        exact le_max_left _ _
      have hd2 : |p.2 - q.2| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [← Real.dist_eq]
        exact le_max_right _ _
      calc |-(Real.cos t / Real.sin t) * (p.2 - q.2) -
              (ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2) * (p.1 - q.1)|
          ≤ |-(Real.cos t / Real.sin t) * (p.2 - q.2)| +
              |(ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2) * (p.1 - q.1)| := abs_sub _ _
        _ = |Real.cos t / Real.sin t| * |p.2 - q.2| +
              |ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2| * |p.1 - q.1| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ (1 / s₀) * max (dist p.1 q.1) (dist p.2 q.2) +
              (|ν * (ν + 1)| + m ^ 2 / s₀ ^ 2) * max (dist p.1 q.1) (dist p.2 q.2) := by gcongr
        _ ≤ (K : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) := by
            change _ ≤ M * max (dist p.1 q.1) (dist p.2 q.2)
            dsimp [M]
            nlinarith
  have hf : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ (h s, deriv h s)) (v t (h t, deriv h t)) t ∧
        (h t, deriv h t) ∈ Set.univ := fun t ht ↦ by
    have htI : t ∈ Set.Ioo 0 π := hsub ⟨ht.1.le, ht.2.le⟩
    have ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_contDiffOn hh.1 htI
    refine ⟨HasDerivAt.prodMk hd1 ?_, Set.mem_univ _⟩
    have hode := hh.2 t htI
    rw [((Real.hasDerivAt_sin t).fun_mul hd2).deriv] at hode
    have hs_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi htI.1 htI.2).ne'
    have hdd : deriv (deriv h) t =
        -(Real.cos t / Real.sin t) * deriv h t - (ν * (ν + 1) - m ^ 2 / Real.sin t ^ 2) * h t := by
      field_simp [hs_ne] at hode ⊢
      linarith
    rwa [← hdd]
  have hg : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun _ : ℝ ↦ (0 : ℝ × ℝ)) (v t (0 : ℝ × ℝ)) t ∧
        (0 : ℝ × ℝ) ∈ Set.univ := fun t _ ↦ by
    refine ⟨?_, Set.mem_univ _⟩
    have hv0 : v t (0 : ℝ × ℝ) = 0 := by
      ext
      · simp [v]
      · simp [v]
    rw [hv0]
    exact hasDerivAt_const t (0 : ℝ × ℝ)
  exact congrArg Prod.fst (ODE_solution_unique_of_mem_Ioo hlip ht₀_mem hf hg
    (Prod.ext h0 hd0) hθ_mem)

/-- Every solution of the associated Legendre equation that is regular at the north pole `θ = 0⁺`
is a scalar multiple of `assocLegendreHypergeom ν m` on `(0, π)`. -/
theorem eq_const_mul_assocLegendreHypergeom_of_isRegularAtNorthPole {ν m : ℝ} {Θ : ℝ → ℝ}
    (hsol : IsAssocLegendreSol ν m Θ) (hreg : IsRegularAtNorthPole Θ) :
    ∃ C : ℝ, ∀ θ ∈ Set.Ioo 0 π, Θ θ = C * assocLegendreHypergeom ν m θ := by
  let Θ₁ := assocLegendreHypergeom ν m
  have hsol₁ : IsAssocLegendreSol ν m Θ₁ := isAssocLegendreSol_assocLegendreHypergeom ν m
  obtain ⟨C_W, hW⟩ := wronskian_const hsol₁ hsol
  have htend := tendsto_assocLegendreHypergeom_div_sin_rpow_zero ν m
  obtain ⟨δ', hδ'_pos, hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  set δ : ℝ := min (δ' / 2) (π / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_lt_pi2 : δ < π / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hδ_lt_pi : δ < π := by linarith [Real.pi_pos]
  have hΘ₁_bounds : ∀ s ∈ Set.Ioc 0 δ,
      (1 / 2) * (Real.sin s) ^ |m| ≤ Θ₁ s ∧ Θ₁ s ≤ 2 * (Real.sin s) ^ |m| ∧ 0 < Θ₁ s := by
    intro s hs
    have hs_dist : dist s 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have ⟨hlo, hhi⟩ := hδ'_prop ⟨hs_dist, hs.1⟩
    have hsp : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 (lt_of_le_of_lt hs.2 hδ_lt_pi)
    have hpow : 0 < (Real.sin s) ^ |m| := Real.rpow_pos_of_pos hsp _
    have hlo' : (1 / 2) * (Real.sin s) ^ |m| ≤ Θ₁ s := (le_div_iff₀ hpow).mp hlo.le
    exact ⟨hlo', (div_le_iff₀ hpow).mp hhi.le, by linarith⟩
  let q : ℝ → ℝ := fun s ↦ Θ s / Θ₁ s
  have hq_deriv : ∀ s ∈ Set.Ioc 0 δ, HasDerivAt q (C_W / (Real.sin s * Θ₁ s ^ 2)) s := by
    intro s hs
    have hsI : s ∈ Set.Ioo 0 π := ⟨hs.1, lt_of_le_of_lt hs.2 hδ_lt_pi⟩
    have hΘ₁_pos := (hΘ₁_bounds s hs).2.2
    have hd := (hasDerivAt_deriv_of_contDiffOn hsol.1 hsI).1.div
      (hasDerivAt_deriv_of_contDiffOn hsol₁.1 hsI).1 hΘ₁_pos.ne'
    have hsp : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hsI.1 hsI.2).ne'
    convert hd using 1
    field_simp [hsp, hΘ₁_pos.ne']
    linear_combination -(hW s hsI)
  have hCW_zero : C_W = 0 := by
    by_contra hne
    rcases hreg with ⟨B, hB⟩
    let σ : ℝ := if 0 < C_W then 1 else -1
    have hσC : σ * C_W = |C_W| := by
      dsimp [σ]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_nonpos (le_of_not_gt h)]
    have hσ_abs : |σ| = 1 := by
      dsimp [σ]
      split_ifs
      · norm_num
      · norm_num
    have hCW_pos : 0 < |C_W| := abs_pos.mpr hne
    by_cases hm : m = 0
    · let g : ℝ → ℝ := fun s ↦ σ * q s - (|C_W| / 4) * Real.log s
      have hg_deriv : ∀ s ∈ Set.Ioc 0 δ,
          HasDerivAt g (|C_W| / (Real.sin s * Θ₁ s ^ 2) - (|C_W| / 4) * s⁻¹) s := fun s hs ↦ by
        convert ((hq_deriv s hs).const_mul σ).sub
          ((Real.hasDerivAt_log hs.1.ne').const_mul (|C_W| / 4)) using 1
        rw [← mul_div_assoc, hσC]
      have hg_mono : MonotoneOn g (Set.Ioc 0 δ) :=
        monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ)
          (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Ioc] at hs
            exact (hg_deriv s ⟨hs.1, hs.2.le⟩).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Ioc] at hs
            have hs' : s ∈ Set.Ioc 0 δ := ⟨hs.1, hs.2.le⟩
            rw [(hg_deriv s hs').deriv]
            have hsp : 0 < Real.sin s :=
              Real.sin_pos_of_pos_of_lt_pi hs.1 (lt_of_lt_of_le hs.2 hδ_lt_pi.le)
            have hΘ₁_le : Θ₁ s ≤ 2 := by simpa [hm] using (hΘ₁_bounds s hs').2.1
            have hΘ₁_pos := (hΘ₁_bounds s hs').2.2
            have hden_le : Real.sin s * Θ₁ s ^ 2 ≤ 4 * s := by
              calc Real.sin s * Θ₁ s ^ 2 ≤ s * 2 ^ 2 :=
                  mul_le_mul (Real.sin_le hs.1.le) (by nlinarith) (sq_nonneg _) hs.1.le
                _ = 4 * s := by ring
            have hdiv := div_le_div_of_nonneg_left hCW_pos.le (by positivity) hden_le
            linarith [show (|C_W| / 4) * s⁻¹ = |C_W| / (4 * s) by ring]
      have htend_bot : Tendsto (fun s ↦ g δ + (|C_W| / 4) * Real.log s) (𝓝[>] 0) atBot :=
        tendsto_const_nhds.add_atBot
          (Tendsto.const_mul_atBot (by positivity) Real.tendsto_log_nhdsGT_zero)
      obtain ⟨s, hs, hBs, hlt⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hδ_pos)
        (Filter.Eventually.and hB
          (htend_bot.eventually (Iio_mem_atBot (-(2 * (|B| + 1))))))).exists
      have hsq : σ * q s ≤ g δ + (|C_W| / 4) * Real.log s := by
        have hgs : σ * q s - (|C_W| / 4) * Real.log s ≤ g δ := hg_mono hs ⟨hδ_pos, le_rfl⟩ hs.2
        linarith
      have hΘ₁_ge : (1 / 2 : ℝ) ≤ Θ₁ s := by simpa [hm] using (hΘ₁_bounds s hs).1
      have hΘ₁_pos := (hΘ₁_bounds s hs).2.2
      have habs_q : 2 * (|B| + 1) < |q s| := by
        have : -(σ * q s) ≤ |q s| := by
          calc -(σ * q s) ≤ |σ * q s| := neg_le_abs _
            _ = |q s| := by rw [abs_mul, hσ_abs, one_mul]
        linarith
      have habs_Θ : |Θ s| = |q s| * Θ₁ s := by
        dsimp [q]
        rw [abs_div, abs_of_pos hΘ₁_pos, div_mul_cancel₀ _ hΘ₁_pos.ne']
      have hgtB : |B| + 1 < |Θ s| := by nlinarith [abs_nonneg B]
      linarith [le_abs_self B]
    · set α : ℝ := |m|
      have hα_pos : 0 < α := abs_pos.mpr hm
      let g : ℝ → ℝ := fun s ↦ σ * q s + (|C_W| / (8 * α)) * s ^ (-(2 * α))
      have hg_deriv : ∀ s ∈ Set.Ioc 0 δ,
          HasDerivAt g
            (|C_W| / (Real.sin s * Θ₁ s ^ 2) - |C_W| / (4 * s ^ (2 * α + 1))) s := fun s hs ↦ by
        have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (-(2 * α)))
            (-(2 * α) * s ^ (-(2 * α) - 1)) s := by
          simpa using (hasDerivAt_id s).rpow_const (p := -(2 * α)) (Or.inl hs.1.ne')
        convert ((hq_deriv s hs).const_mul σ).add (hd_pow.const_mul (|C_W| / (8 * α))) using 1
        rw [← mul_div_assoc, hσC, show -(2 * α) - 1 = -(2 * α + 1) by ring, Real.rpow_neg hs.1.le]
        field_simp [hα_pos.ne']
        ring
      have hg_mono : MonotoneOn g (Set.Ioc 0 δ) :=
        monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ)
          (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Ioc] at hs
            exact (hg_deriv s ⟨hs.1, hs.2.le⟩).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Ioc] at hs
            have hs' : s ∈ Set.Ioc 0 δ := ⟨hs.1, hs.2.le⟩
            rw [(hg_deriv s hs').deriv]
            have hsp : 0 < Real.sin s :=
              Real.sin_pos_of_pos_of_lt_pi hs.1 (lt_of_lt_of_le hs.2 hδ_lt_pi.le)
            have hΘ₁_le : Θ₁ s ≤ 2 * s ^ α := by
              linarith [(hΘ₁_bounds s hs').2.1,
                Real.rpow_le_rpow hsp.le (Real.sin_le hs.1.le) hα_pos.le]
            have hΘ₁_pos := (hΘ₁_bounds s hs').2.2
            have hsq_pow : (s ^ α) ^ 2 * s = s ^ (2 * α + 1) := by
              rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_mul hs.1.le,
                Real.rpow_add hs.1, Real.rpow_one]
              ring_nf
            have hden_le : Real.sin s * Θ₁ s ^ 2 ≤ 4 * s ^ (2 * α + 1) := by
              calc Real.sin s * Θ₁ s ^ 2 ≤ s * (2 * s ^ α) ^ 2 :=
                  mul_le_mul (Real.sin_le hs.1.le)
                    (sq_le_sq' (by linarith [Real.rpow_pos_of_pos hs.1 α]) hΘ₁_le)
                    (sq_nonneg _) hs.1.le
                _ = 4 * ((s ^ α) ^ 2 * s) := by ring
                _ = 4 * s ^ (2 * α + 1) := by rw [hsq_pow]
            linarith [div_le_div_of_nonneg_left hCW_pos.le (by positivity) hden_le]
      have hpow_zero : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) (𝓝 0) :=
        ((Real.continuous_rpow_const hα_pos.le).tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans
          (by rw [Real.zero_rpow hα_pos.ne'])
      have hpow_neg_top : Tendsto (fun s : ℝ ↦ s ^ (-α)) (𝓝[>] 0) atTop := by
        have h1 : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow_zero ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact Real.rpow_pos_of_pos hs α
        refine (tendsto_inv_nhdsGT_zero.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [Real.rpow_neg hs.le]
      set c₂ : ℝ := (1 / 2) * (2 / π) ^ α
      have htend_top : Tendsto (fun s : ℝ ↦
          c₂ * (|C_W| / (8 * α)) * s ^ (-α) - |g δ| * 2 * s ^ α) (𝓝[>] 0) atTop := by
        simpa [sub_eq_add_neg] using
          (Tendsto.const_mul_atTop (by positivity) hpow_neg_top).atTop_add
            (by simpa using (hpow_zero.const_mul (|g δ| * 2)).neg)
      obtain ⟨s, hs, hBs, hbig⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hδ_pos)
        (Filter.Eventually.and hB
          (htend_top.eventually (Ioi_mem_atTop (|B| + 1))))).exists
      have hneg_sq : (|C_W| / (8 * α)) * s ^ (-(2 * α)) - g δ ≤ -(σ * q s) := by
        have hmono := hg_mono hs ⟨hδ_pos, le_rfl⟩ hs.2
        dsimp [g] at hmono
        linarith
      have hΘ₁_pos := (hΘ₁_bounds s hs).2.2
      have hs0 : 0 < s := hs.1
      have hΘ₁_lo : c₂ * s ^ α ≤ Θ₁ s := by
        have hpow_ge := Real.rpow_le_rpow (by positivity)
          (Real.mul_le_sin hs0.le (le_trans hs.2 hδ_lt_pi2.le)) hα_pos.le
        rw [Real.mul_rpow (by positivity) hs0.le] at hpow_ge
        calc c₂ * s ^ α = (1 / 2) * ((2 / π) ^ α * s ^ α) := by ring
          _ ≤ (1 / 2) * (Real.sin s) ^ α := by gcongr
          _ ≤ Θ₁ s := (hΘ₁_bounds s hs).1
      have hΘ₁_hi : Θ₁ s ≤ 2 * s ^ α := by
        have hsp := Real.sin_pos_of_pos_of_lt_pi hs0 (lt_of_le_of_lt hs.2 hδ_lt_pi)
        linarith [(hΘ₁_bounds s hs).2.1, Real.rpow_le_rpow hsp.le (Real.sin_le hs0.le) hα_pos.le]
      have hpow_prod : s ^ (-(2 * α)) * s ^ α = s ^ (-α) := by
        rw [← Real.rpow_add hs0]
        ring_nf
      have h1 : -(σ * q s) * Θ₁ s ≤ |Θ s| := by
        have hΘ_eq : -(σ * Θ s) = -(σ * q s) * Θ₁ s := by
          dsimp [q]
          field_simp [hΘ₁_pos.ne']
        calc -(σ * q s) * Θ₁ s = -(σ * Θ s) := hΘ_eq.symm
          _ ≤ |σ * Θ s| := neg_le_abs _
          _ = |Θ s| := by rw [abs_mul, hσ_abs, one_mul]
      have h2 := mul_le_mul_of_nonneg_right hneg_sq hΘ₁_pos.le
      have h3 : c₂ * (|C_W| / (8 * α)) * s ^ (-α) ≤
          (|C_W| / (8 * α)) * s ^ (-(2 * α)) * Θ₁ s := by
        have hrew : c₂ * (|C_W| / (8 * α)) * s ^ (-α) =
            (|C_W| / (8 * α)) * s ^ (-(2 * α)) * (c₂ * s ^ α) := by
          rw [← hpow_prod]
          ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hΘ₁_lo (by positivity)
      have h4 : g δ * Θ₁ s ≤ |g δ| * (2 * s ^ α) :=
        mul_le_mul (le_abs_self _) hΘ₁_hi hΘ₁_pos.le (abs_nonneg _)
      linarith [le_abs_self B]
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hq_deriv s ⟨hs.1, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      simp only [Pi.zero_apply]
      rw [(hq_deriv s ⟨hs.1, hs.2.le⟩).deriv, hCW_zero, zero_div])
  refine ⟨C, fun θ hθ ↦ ?_⟩
  let h : ℝ → ℝ := fun s ↦ Θ s - C * Θ₁ s
  have hh_loc : ∀ s ∈ Set.Ioo 0 δ, h s = 0 := fun s hs ↦ by
    have hpos := (hΘ₁_bounds s ⟨hs.1, hs.2.le⟩).2.2
    simp [h, (div_eq_iff hpos.ne').mp (hC s hs)]
  have ht₀_loc : δ / 2 ∈ Set.Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hhd0 : deriv h (δ / 2) = 0 := by
    have hev : h =ᶠ[𝓝 (δ / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_loc] with s hs
      exact hh_loc s hs
    rw [hev.deriv_eq, deriv_const]
  have hzero := assocLegendreSol_eq_zero_of_eq_zero_at (hsol.sub (hsol₁.const_mul C))
    ⟨by linarith, by linarith⟩ (hh_loc _ ht₀_loc) hhd0 θ hθ
  linarith

end

end Papers.arxiv_2512_20119
