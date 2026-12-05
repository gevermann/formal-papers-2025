module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2507_21227.CharacteristicFubini

/-!
# Monotone Picard Iteration and ODE Comparison Theorem

Monotone Picard iteration `(picardV, picardW)` for `v'' = -κ e^{-2v}` and comparison theorem
showing `u(τ, λ) ≤ v(τ)` and `L⁺ u(τ, λ) ≤ v'(τ)` on `cauchyDevOn τ₀ a b` when `K ≥ κ ≥ 0`,
formalized from Simão Correia, José Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an
expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».picardV`, `Papers.«arxiv-2507.21227».picardW`: Picard displacement
  and velocity iterates for `v'' = -κ e^{-2v}` with initial values `(v₀, w₀)` at `τ₀`.
- `Papers.«arxiv-2507.21227».ode_le_picard_and_tendsto`: lower bound `v ≤ picardV n` and uniform
  factorial convergence `(picardV n, picardW n) → (v, v')` on `[τ₀, τ₁]`.
- `Papers.«arxiv-2507.21227».characteristic_le_picard`,
  `Papers.«arxiv-2507.21227».characteristic_le_ode_on_cauchyDevOn`: inductive Picard upper
  bound and ODE comparison `u ≤ v`, `L⁺ u ≤ v'` on `cauchyDevOn τ₀ a b`.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`): Picard comparison
  `\label{estimates}`–`\label{limitfunctions}`.
- `Expanding_rod.tex`, Section 4 (`\label{section4}`): Picard comparison on `𝒟'`
  (`\label{arguing}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Monotone Picard Iteration and ODE Comparison Theorem -/

private def picardPair (τ₀ v₀ w₀ κ : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ ↦ v₀, fun _ ↦ w₀)
  | n + 1 =>
    let prev := picardPair τ₀ v₀ w₀ κ n
    (fun τ ↦ v₀ + ∫ s in τ₀..τ, prev.2 s,
     fun τ ↦ w₀ - κ * ∫ s in τ₀..τ, Real.exp (-2 * prev.1 s))

/-- Picard displacement iterate `v_n(τ)` for `v'' = -κ e^{-2v}`, `v(τ₀) = v₀`, `v'(τ₀) = w₀`. -/
def picardV (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  (picardPair τ₀ v₀ w₀ κ n).1 τ

/-- Picard velocity iterate `w_n(τ)` for `v'' = -κ e^{-2v}`, `v(τ₀) = v₀`, `v'(τ₀) = w₀`. -/
def picardW (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  (picardPair τ₀ v₀ w₀ κ n).2 τ

/-- Zeroth Picard displacement iterate `v_0(τ) = v₀`. -/
@[simp] theorem picardV_zero (τ₀ v₀ w₀ κ τ : ℝ) : picardV τ₀ v₀ w₀ κ 0 τ = v₀ := by rfl

/-- Recursive integral step for `picardV`: `v_{n+1}(τ) = v₀ + ∫_{τ₀}^τ w_n(s) ds`. -/
@[simp] theorem picardV_succ (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) (τ : ℝ) :
    picardV τ₀ v₀ w₀ κ (n + 1) τ = v₀ + ∫ s in τ₀..τ, picardW τ₀ v₀ w₀ κ n s := by rfl

/-- Zeroth Picard velocity iterate `w_0(τ) = w₀`. -/
@[simp] theorem picardW_zero (τ₀ v₀ w₀ κ τ : ℝ) : picardW τ₀ v₀ w₀ κ 0 τ = w₀ := by rfl

/-- Recursive integral step for `picardW`:
`w_{n+1}(τ) = w₀ - κ ∫_{τ₀}^τ e^{-2 v_n(s)} ds`. -/
@[simp] theorem picardW_succ (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) (τ : ℝ) :
    picardW τ₀ v₀ w₀ κ (n + 1) τ =
      w₀ - κ * ∫ s in τ₀..τ, Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s) := by rfl

/-- Initial condition `v_n(τ₀) = v₀` for every Picard iterate `n`. -/
@[simp] theorem picardV_at_left (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) : picardV τ₀ v₀ w₀ κ n τ₀ = v₀ := by
  cases n <;> simp

/-- Initial condition `w_n(τ₀) = w₀` for every Picard iterate `n`. -/
@[simp] theorem picardW_at_left (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) : picardW τ₀ v₀ w₀ κ n τ₀ = w₀ := by
  cases n <;> simp

/-- Global continuity of both Picard iterates `(v_n, w_n)` on `ℝ`. -/
theorem continuous_picardVW (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) :
    Continuous (picardV τ₀ v₀ w₀ κ n) ∧ Continuous (picardW τ₀ v₀ w₀ κ n) := by
  induction n with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    exact ⟨continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ ih.2.intervalIntegrable (μ := volume) a b) τ₀),
      continuous_const.sub (continuous_const.mul (intervalIntegral.continuous_primitive
        (fun a b ↦ (Real.continuous_exp.comp
          (continuous_const.mul ih.1)).intervalIntegrable (μ := volume) a b) τ₀))⟩

/-- Continuity of `picardV` on `ℝ`. -/
theorem continuous_picardV (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) : Continuous (picardV τ₀ v₀ w₀ κ n) :=
  (continuous_picardVW τ₀ v₀ w₀ κ n).1

/-- Continuity of `picardW` on `ℝ`. -/
theorem continuous_picardW (τ₀ v₀ w₀ κ : ℝ) (n : ℕ) : Continuous (picardW τ₀ v₀ w₀ κ n) :=
  (continuous_picardVW τ₀ v₀ w₀ κ n).2

/-- Monotonicity `v_{n+1}(τ) ≤ v_n(τ)` and `w_{n+1}(τ) ≤ w_n(τ)` for `τ₀ ≤ τ`, `κ ≥ 0`,
and `w₀ ≤ 0`. -/
theorem picardVW_succ_le {τ₀ v₀ w₀ κ : ℝ} (hκ : 0 ≤ κ) (hw₀ : w₀ ≤ 0) :
    ∀ (n : ℕ) ⦃τ : ℝ⦄, τ₀ ≤ τ →
      picardV τ₀ v₀ w₀ κ (n + 1) τ ≤ picardV τ₀ v₀ w₀ κ n τ ∧
        picardW τ₀ v₀ w₀ κ (n + 1) τ ≤ picardW τ₀ v₀ w₀ κ n τ
  | 0, τ, hτ => by
    simp only [picardV_succ, picardW_zero, picardV_zero, picardW_succ,
      intervalIntegral.integral_const, smul_eq_mul]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτ) hw₀
    have h2 := mul_nonneg hκ (mul_nonneg (sub_nonneg.mpr hτ) (Real.exp_pos (-2 * v₀)).le)
    exact ⟨by linarith, by linarith⟩
  | n + 1, τ, hτ => by
    have ih := fun (s : ℝ) (hs : τ₀ ≤ s) ↦ picardVW_succ_le (v₀ := v₀) hκ hw₀ n hs
    refine ⟨?_, ?_⟩
    · simp only [picardV_succ]
      have hmono := intervalIntegral.integral_mono_on hτ
        ((continuous_picardW τ₀ v₀ w₀ κ (n + 1)).intervalIntegrable (μ := volume) τ₀ τ)
        ((continuous_picardW τ₀ v₀ w₀ κ n).intervalIntegrable (μ := volume) τ₀ τ)
        (fun s hs ↦ (ih s hs.1).2)
      linarith
    · simp only [picardW_succ]
      have hmono := intervalIntegral.integral_mono_on hτ
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_picardV τ₀ v₀ w₀ κ n))).intervalIntegrable (μ := volume) τ₀ τ)
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_picardV τ₀ v₀ w₀ κ (n + 1)))).intervalIntegrable (μ := volume) τ₀ τ)
        fun s hs ↦ Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (ih s hs.1).1 (by norm_num : (-2 : ℝ) ≤ 0))
      dsimp only [Function.comp_def, Pi.mul_def] at hmono
      linarith [mul_le_mul_of_nonneg_left hmono hκ]

/-- Antitonicity of `n ↦ picardV τ₀ v₀ w₀ κ n τ` when `κ ≥ 0`, `w₀ ≤ 0`, `τ₀ ≤ τ`. -/
theorem picardV_antitone_nat {τ₀ v₀ w₀ κ τ : ℝ} (hκ : 0 ≤ κ) (hw₀ : w₀ ≤ 0) (hτ : τ₀ ≤ τ) :
    Antitone (fun n ↦ picardV τ₀ v₀ w₀ κ n τ) :=
  antitone_nat_of_succ_le fun n ↦ (picardVW_succ_le hκ hw₀ n hτ).1

/-- Antitonicity of `n ↦ picardW τ₀ v₀ w₀ κ n τ` when `κ ≥ 0`, `w₀ ≤ 0`, `τ₀ ≤ τ`. -/
theorem picardW_antitone_nat {τ₀ v₀ w₀ κ τ : ℝ} (hκ : 0 ≤ κ) (hw₀ : w₀ ≤ 0) (hτ : τ₀ ≤ τ) :
    Antitone (fun n ↦ picardW τ₀ v₀ w₀ κ n τ) :=
  antitone_nat_of_succ_le fun n ↦ (picardVW_succ_le hκ hw₀ n hτ).2

private theorem ftc_sub_Icc {f g : ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hf : ContinuousOn f (Set.Icc τ₀ τ₁)) (hg : ContinuousOn g (Set.Icc τ₀ τ₁))
    (hd : ∀ s ∈ Set.Icc τ₀ τ₁, HasDerivWithinAt f (g s) (Set.Icc τ₀ τ₁) s)
    {τ : ℝ} (hτ : τ ∈ Set.Icc τ₀ τ₁) : f τ = f τ₀ + ∫ s in τ₀..τ, g s := by
  have hsub : Set.Icc τ₀ τ ⊆ Set.Icc τ₀ τ₁ := Set.Icc_subset_Icc_right hτ.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 (hf.mono hsub)
    (fun s hs ↦ ((hd s (hsub (Set.Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)) (ii_Icc hτ.1 (hg.mono hsub))
  linarith

/-- Lower comparison and convergence of Picard iterates to any `C^2` ODE solution of
`v'' = -κ e^{-2v}` on `[τ₀, τ₁]`. -/
theorem ode_le_picard_and_tendsto {v v' : ℝ → ℝ} {τ₀ τ₁ κ : ℝ} (hτ : τ₀ ≤ τ₁) (hκ : 0 ≤ κ)
    (hw₀ : v' τ₀ ≤ 0)
    (hv_deriv : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivWithinAt v (v' τ) (Set.Icc τ₀ τ₁) τ)
    (hv'_deriv : ∀ τ ∈ Set.Icc τ₀ τ₁,
      HasDerivWithinAt v' (-κ * Real.exp (-2 * v τ)) (Set.Icc τ₀ τ₁) τ) :
    (∀ n, ∀ τ ∈ Set.Icc τ₀ τ₁,
      v τ ≤ picardV τ₀ (v τ₀) (v' τ₀) κ n τ ∧ v' τ ≤ picardW τ₀ (v τ₀) (v' τ₀) κ n τ) ∧
      (∀ τ ∈ Set.Icc τ₀ τ₁,
        Tendsto (fun n ↦ picardV τ₀ (v τ₀) (v' τ₀) κ n τ) atTop (𝓝 (v τ)) ∧
          Tendsto (fun n ↦ picardW τ₀ (v τ₀) (v' τ₀) κ n τ) atTop (𝓝 (v' τ))) := by
  let v₀ := v τ₀; let w₀ := v' τ₀
  have hv_cont : ContinuousOn v (Set.Icc τ₀ τ₁) := fun τ hτm ↦ (hv_deriv τ hτm).continuousWithinAt
  have hv'_cont : ContinuousOn v' (Set.Icc τ₀ τ₁) :=
    fun τ hτm ↦ (hv'_deriv τ hτm).continuousWithinAt
  have hv'_anti : AntitoneOn v' (Set.Icc τ₀ τ₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc τ₀ τ₁) hv'_cont
      (fun τ hτm ↦ (hv'_deriv τ (interior_subset hτm)).mono interior_subset)
      (fun τ _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (Real.exp_pos _).le)
  have hv'_le_w₀ : ∀ τ ∈ Set.Icc τ₀ τ₁, v' τ ≤ w₀ := fun τ hτm ↦ hv'_anti ⟨le_rfl, hτ⟩ hτm hτm.1
  have hv_anti : AntitoneOn v (Set.Icc τ₀ τ₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc τ₀ τ₁) hv_cont
      (fun τ hτm ↦ (hv_deriv τ (interior_subset hτm)).mono interior_subset)
      (fun τ hτm ↦ (hv'_le_w₀ τ (interior_subset hτm)).trans hw₀)
  have hv_le_v₀ : ∀ τ ∈ Set.Icc τ₀ τ₁, v τ ≤ v₀ := fun τ hτm ↦ hv_anti ⟨le_rfl, hτ⟩ hτm hτm.1
  have hv_eq_int : ∀ τ ∈ Set.Icc τ₀ τ₁, v τ = v₀ + ∫ s in τ₀..τ, v' s := fun τ hτm ↦
    ftc_sub_Icc hv_cont hv'_cont hv_deriv hτm
  have hv'_eq_int : ∀ τ ∈ Set.Icc τ₀ τ₁, v' τ = w₀ - κ * ∫ s in τ₀..τ, Real.exp (-2 * v s) :=
    fun τ hτm ↦ by
      have hftc := ftc_sub_Icc hv'_cont (continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (hv_cont.const_smul (-2 : ℝ)))) hv'_deriv hτm
      dsimp only [Pi.mul_def, Function.comp_def] at hftc
      change v' τ = w₀ + ∫ s in τ₀..τ, -κ * Real.exp (-2 * v s) at hftc
      rw [intervalIntegral.integral_const_mul] at hftc; linarith
  have hlower : ∀ n, ∀ τ ∈ Set.Icc τ₀ τ₁,
      v τ ≤ picardV τ₀ v₀ w₀ κ n τ ∧ v' τ ≤ picardW τ₀ v₀ w₀ κ n τ := by
    intro n; induction n with
    | zero => exact fun τ hτm ↦ ⟨hv_le_v₀ τ hτm, hv'_le_w₀ τ hτm⟩
    | succ n ih =>
      intro τ hτm
      have hint_v' := ii_Icc hτm.1 (hv'_cont.mono (Set.Icc_subset_Icc_right hτm.2))
      have hint_exp := ii_Icc hτm.1 (Real.continuous_exp.comp_continuousOn ((hv_cont.mono
        (Set.Icc_subset_Icc_right hτm.2)).const_smul (-2 : ℝ)))
      refine ⟨?_, ?_⟩
      · rw [hv_eq_int τ hτm, picardV_succ]
        have hmono := intervalIntegral.integral_mono_on hτm.1 hint_v'
          ((continuous_picardW τ₀ v₀ w₀ κ n).intervalIntegrable (μ := volume) τ₀ τ)
          fun s hs ↦ (ih s ⟨hs.1, hs.2.trans hτm.2⟩).2
        linarith
      · rw [hv'_eq_int τ hτm, picardW_succ]
        have hmono := intervalIntegral.integral_mono_on hτm.1
          ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_picardV τ₀ v₀ w₀ κ n))).intervalIntegrable (μ := volume) τ₀ τ) hint_exp
          fun s hs ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (ih s ⟨hs.1, hs.2.trans hτm.2⟩).1 (by norm_num))
        dsimp only [Function.comp_def, Pi.mul_def] at hmono
        have hmono' : ∫ s in τ₀..τ, Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s) ≤
            ∫ s in τ₀..τ, Real.exp (-2 * v s) := by
          simpa [Function.comp_def, smul_eq_mul] using hmono
        linarith [mul_le_mul_of_nonneg_left hmono' hκ]
  let M : ℝ := max (v₀ - v τ₁) (w₀ - v' τ₁)
  let C : ℝ := max 1 (κ * (2 * Real.exp (-2 * v τ₁)))
  have hC_ge_one : 1 ≤ C := le_max_left _ _; have hC_nonneg : 0 ≤ C := zero_le_one.trans hC_ge_one
  have hbound : ∀ n, ∀ τ ∈ Set.Icc τ₀ τ₁,
      (picardV τ₀ v₀ w₀ κ n τ - v τ) + (picardW τ₀ v₀ w₀ κ n τ - v' τ) ≤
        2 * M * (C * (τ - τ₀)) ^ n / (Nat.factorial n : ℝ) := by
    intro n; induction n with
    | zero =>
      intro τ hτm
      simp only [picardV_zero, picardW_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      have hdv : v₀ - v τ ≤ M :=
        (by linarith [hv_anti hτm ⟨hτ, le_rfl⟩ hτm.2] : v₀ - v τ ≤ v₀ - v τ₁).trans
          (le_max_left _ _)
      have hdw : w₀ - v' τ ≤ M :=
        (by linarith [hv'_anti hτm ⟨hτ, le_rfl⟩ hτm.2] : w₀ - v' τ ≤ w₀ - v' τ₁).trans
          (le_max_right _ _)
      linarith
    | succ n ih =>
      intro τ hτm
      have hint_v := ii_Icc hτm.1 (hv'_cont.mono (Set.Icc_subset_Icc_right hτm.2))
      have hint_expv : IntervalIntegrable (fun s ↦ Real.exp (-2 * v s)) volume τ₀ τ :=
        ii_Icc hτm.1 (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const (c := (-2 : ℝ))).mul
            (hv_cont.mono (Set.Icc_subset_Icc_right hτm.2))))
      have hint_expp : IntervalIntegrable
          (fun s ↦ Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s)) volume τ₀ τ :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_picardV τ₀ v₀ w₀ κ n))).intervalIntegrable
          (μ := volume) τ₀ τ
      have hint_W :=
        ((continuous_picardW τ₀ v₀ w₀ κ n).intervalIntegrable (μ := volume) τ₀ τ).sub hint_v
      have hint_V :=
        (((continuous_picardV τ₀ v₀ w₀ κ n).intervalIntegrable (μ := volume) τ₀ τ).sub
          (ii_Icc hτm.1 (hv_cont.mono (Set.Icc_subset_Icc_right hτm.2)))).const_mul C
      have hV_diff : picardV τ₀ v₀ w₀ κ (n + 1) τ - v τ =
          ∫ s in τ₀..τ, (picardW τ₀ v₀ w₀ κ n s - v' s) := by
        rw [picardV_succ, hv_eq_int τ hτm, intervalIntegral.integral_sub
          ((continuous_picardW τ₀ v₀ w₀ κ n).intervalIntegrable (μ := volume) τ₀ τ) hint_v]; ring
      have hW_le : picardW τ₀ v₀ w₀ κ (n + 1) τ - v' τ ≤
          ∫ s in τ₀..τ, C * (picardV τ₀ v₀ w₀ κ n s - v s) := by
        have hW_diff : picardW τ₀ v₀ w₀ κ (n + 1) τ - v' τ =
            ∫ s in τ₀..τ,
              κ * (Real.exp (-2 * v s) - Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s)) := by
          rw [picardW_succ, hv'_eq_int τ hτm]
          rw [show (w₀ - κ * ∫ s in τ₀..τ, Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s)) -
                (w₀ - κ * ∫ s in τ₀..τ, Real.exp (-2 * v s)) =
              κ * ((∫ s in τ₀..τ, Real.exp (-2 * v s)) -
                (∫ s in τ₀..τ, Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s))) by ring]
          rw [← intervalIntegral.integral_sub hint_expv hint_expp,
            ← intervalIntegral.integral_const_mul]
        rw [hW_diff]
        refine intervalIntegral.integral_mono_on hτm.1 ((hint_expv.sub hint_expp).const_mul κ)
          hint_V fun s hs ↦ ?_
        have hsIcc : s ∈ Set.Icc τ₀ τ₁ := ⟨hs.1, hs.2.trans hτm.2⟩
        have hvs_le := hv_anti hsIcc ⟨hτ, le_rfl⟩ hsIcc.2
        have hvs_pic := (hlower n s hsIcc).1
        have hexp := abs_exp_sub_exp_le (by linarith : -2 * v s ≤ -2 * v τ₁)
          (by linarith : -2 * picardV τ₀ v₀ w₀ κ n s ≤ -2 * v τ₁)
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
          show (-2 * v s) - (-2 * picardV τ₀ v₀ w₀ κ n s) =
            2 * (picardV τ₀ v₀ w₀ κ n s - v s) by ring, abs_of_nonneg (by linarith)] at hexp
        calc κ * (Real.exp (-2 * v s) - Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s))
            ≤ κ * (Real.exp (-2 * v τ₁) * (2 * (picardV τ₀ v₀ w₀ κ n s - v s))) :=
              mul_le_mul_of_nonneg_left hexp hκ
          _ = (κ * (2 * Real.exp (-2 * v τ₁))) * (picardV τ₀ v₀ w₀ κ n s - v s) := by ring
          _ ≤ C * (picardV τ₀ v₀ w₀ κ n s - v s) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hvs_pic)
      have hint_rhs : IntervalIntegrable
          (fun s ↦ C * (2 * M * (C * (s - τ₀)) ^ n / (Nat.factorial n : ℝ))) volume τ₀ τ :=
        Continuous.intervalIntegrable (by fun_prop) τ₀ τ
      have hsum_le : (picardV τ₀ v₀ w₀ κ (n + 1) τ - v τ) +
          (picardW τ₀ v₀ w₀ κ (n + 1) τ - v' τ) ≤
          ∫ s in τ₀..τ, C * (2 * M * (C * (s - τ₀)) ^ n / (Nat.factorial n : ℝ)) := by
        calc (picardV τ₀ v₀ w₀ κ (n + 1) τ - v τ) + (picardW τ₀ v₀ w₀ κ (n + 1) τ - v' τ)
            ≤ (∫ s in τ₀..τ, (picardW τ₀ v₀ w₀ κ n s - v' s)) +
                ∫ s in τ₀..τ, C * (picardV τ₀ v₀ w₀ κ n s - v s) := by linarith
          _ = ∫ s in τ₀..τ,
                ((picardW τ₀ v₀ w₀ κ n s - v' s) + C * (picardV τ₀ v₀ w₀ κ n s - v s)) :=
              (intervalIntegral.integral_add hint_W hint_V).symm
          _ ≤ ∫ s in τ₀..τ, C * (2 * M * (C * (s - τ₀)) ^ n / (Nat.factorial n : ℝ)) :=
              intervalIntegral.integral_mono_on hτm.1 (hint_W.add hint_V) hint_rhs fun s hs ↦ by
                have hsIcc : s ∈ Set.Icc τ₀ τ₁ := ⟨hs.1, hs.2.trans hτm.2⟩
                have hC1 := le_mul_of_one_le_left (sub_nonneg.mpr (hlower n s hsIcc).2) hC_ge_one
                exact (by linarith : _ ≤ C * ((picardV τ₀ v₀ w₀ κ n s - v s) +
                  (picardW τ₀ v₀ w₀ κ n s - v' s))).trans
                  (mul_le_mul_of_nonneg_left (ih s hsIcc) hC_nonneg)
      have hint_eval :
          ∫ s in τ₀..τ, C * (2 * M * (C * (s - τ₀)) ^ n / (Nat.factorial n : ℝ)) =
            2 * M * (C * (τ - τ₀)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        have hre : (fun s : ℝ ↦ C * (2 * M * (C * (s - τ₀)) ^ n / (Nat.factorial n : ℝ))) =
            fun s ↦ (C * (2 * M * C ^ n / (Nat.factorial n : ℝ))) * (s - τ₀) ^ n := by
          ext s; rw [mul_pow]; ring
        rw [hre, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ n) τ₀, sub_self, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_pow]
        push_cast; field_simp; ring
      linarith
  refine ⟨hlower, fun τ hτm ↦ ?_⟩
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ 2 * M * (C * (τ - τ₀)) ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc'] using
      (Real.summable_pow_div_factorial (C * (τ - τ₀))).tendsto_atTop_zero.const_mul (2 * M)
  have htendV := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun n ↦ sub_nonneg.mpr (hlower n τ hτm).1)
    (fun n ↦ by linarith [sub_nonneg.mpr (hlower n τ hτm).2, hbound n τ hτm])
  have htendW := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun n ↦ sub_nonneg.mpr (hlower n τ hτm).2)
    (fun n ↦ by linarith [sub_nonneg.mpr (hlower n τ hτm).1, hbound n τ hτm])
  exact ⟨by simpa using htendV.add_const (v τ), by simpa using htendW.add_const (v' τ)⟩

private theorem u_along_nullPlus_eq {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {τ₀ τ₁ a b τ y : ℝ}
    (hIcc_J : Set.Icc τ₀ τ₁ ⊆ J) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hdev : (τ, y) ∈ cauchyDevOn τ₀ a b) (hτ_le : τ ≤ τ₁) :
    u (τ, y) = u (τ₀, (y - τ) + τ₀) + ∫ s in τ₀..τ, nullPlusOn J u (s, (y - τ) + s) := by
  rw [mem_cauchyDevOn_iff] at hdev; let η : ℝ := y - τ
  have hmaps : MapsTo (fun r ↦ (r, η + r)) (Set.Icc τ₀ τ) (J ×ˢ rodInterval) := fun r hr ↦
    ⟨hIcc_J ⟨hr.1, hr.2.trans hτ_le⟩, mem_rodInterval_iff.mpr
      ⟨by dsimp only [η]; linarith [ha, hdev.2.1, hr.1],
       by dsimp only [η]; linarith [hb, hdev.2.2, hr.2]⟩⟩
  have hcurve : ContinuousOn (fun r ↦ (r, η + r)) (Set.Icc τ₀ τ) :=
    continuousOn_id.prodMk (continuousOn_const.add continuousOn_id)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdev.1
    (hu.continuousOn.comp hcurve hmaps)
    (fun r hr ↦ (hasDerivWithinAt_along_nullPlus hJ hu hmaps
      (Set.Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (((continuousOn_nullPlusOn hJ hu).comp hcurve hmaps).intervalIntegrable_of_Icc hdev.1)
  dsimp only [Function.comp_def, η] at hftc
  rw [show y - τ + τ = y by ring] at hftc; linarith

/-- Inductive Picard upper bound on `cauchyDevOn τ₀ a b ∩ ({τ | τ ≤ τ₁} ×ˢ Set.univ)` for any
`C^1` characteristic wave solution with `K ≥ κ ≥ 0`. -/
theorem characteristic_le_picard {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {τ₀ τ₁ a b v₀ w₀ κ : ℝ}
    (hT : 0 < T) (hK : ContinuousOn K (stripDomain T)) (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) K u)
    (hτ₀ : τ₀ ∈ timeInterval T) (hτ₁ : τ₁ ∈ timeInterval T)
    (ha : a ∈ rodInterval) (hb : b ∈ rodInterval) (hκ : 0 ≤ κ) (hw₀ : w₀ ≤ 0)
    (hK_ge : ∀ p ∈ cauchyDevOn τ₀ a b, p.1 ≤ τ₁ → κ ≤ K p)
    (hinit_u : ∀ y ∈ Set.Icc a b, u (τ₀, y) ≤ v₀)
    (hinit_plus : ∀ y ∈ Set.Icc a b, nullPlusOn (timeInterval T) u (τ₀, y) ≤ w₀) :
    ∀ n : ℕ, ∀ p ∈ cauchyDevOn τ₀ a b, p.1 ≤ τ₁ →
      u p ≤ picardV τ₀ v₀ w₀ κ n p.1 ∧
        nullPlusOn (timeInterval T) u p ≤ picardW τ₀ v₀ w₀ κ n p.1 := by
  rw [mem_rodInterval_iff] at ha hb
  let J : Set ℝ := timeInterval T; have hJ := uniqueDiffOn_timeInterval hT
  have hS_eq : stripDomain T = J ×ˢ rodInterval := stripDomain_def T
  have hu' : ContDiffOn ℝ 1 u (J ×ˢ rodInterval) := by rwa [← hS_eq]
  have hK' : ContinuousOn K (J ×ˢ rodInterval) := by rwa [← hS_eq]
  have hIcc_J : Set.Icc τ₀ τ₁ ⊆ J := fun s hs ↦
    Icc_subset_timeInterval hτ₁ ⟨(mem_timeInterval_iff.mp hτ₀).1.trans hs.1, hs.2⟩
  have hmem_strip : ∀ q ∈ cauchyDevOn τ₀ a b, q.1 ≤ τ₁ → q ∈ J ×ˢ rodInterval := by
    rintro ⟨s, y⟩ hq hs_le; rw [mem_cauchyDevOn_iff] at hq
    exact ⟨hIcc_J ⟨hq.1, hs_le⟩, mem_rodInterval_iff.mpr
      ⟨by linarith [ha.1, hq.1, hq.2.1], by linarith [hb.2, hq.1, hq.2.2]⟩⟩
  have hplus_step : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc τ₀ τ₁) →
      ∀ {τ y : ℝ}, (τ, y) ∈ cauchyDevOn τ₀ a b → τ ≤ τ₁ →
      (∀ s ∈ Set.Icc τ₀ τ, f s ≤ K (s, y + τ - s) * Real.exp (-2 * u (s, y + τ - s))) →
      nullPlusOn J u (τ, y) ≤ w₀ - ∫ s in τ₀..τ, f s := fun {f} hf τ y hq hq_le hle ↦ by
    have hm := hmem_strip (τ, y) hq hq_le; rw [mem_cauchyDevOn_iff] at hq; let ξ : ℝ := y + τ
    have hy0_ab : ξ - τ₀ ∈ Set.Icc a b := ⟨by linarith [hq.1, hq.2.1], by linarith [hq.2.2]⟩
    have hwave := hw.nullPlus_along_minus hq.1 (hIcc_J ⟨le_rfl, hq.1.trans hq_le⟩)
      (hIcc_J ⟨hq.1, hq_le⟩) (mem_rodInterval_iff.mpr ⟨ha.1.trans hy0_ab.1, hy0_ab.2.trans hb.2⟩)
      (by simpa [ξ] using hm.2)
    have hmaps_l : MapsTo (fun s ↦ (s, ξ - s)) (Set.Icc τ₀ τ) (J ×ˢ rodInterval) := fun s hs ↦
      hmem_strip _ (mem_cauchyDevOn_iff.mpr ⟨hs.1, by dsimp only [ξ]; linarith [hq.2.1, hs.2],
        by dsimp only [ξ]; linarith [hq.2.2, hs.2]⟩) (hs.2.trans hq_le)
    have hmono := intervalIntegral.integral_mono_on hq.1
      (ii_Icc hq.1 (hf.mono (Set.Icc_subset_Icc_right hq_le)))
      (ii_Icc hq.1 ((hK'.mul (Real.continuous_exp.comp_continuousOn
        (hu'.continuousOn.const_smul (-2 : ℝ)))).comp
        (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)) hmaps_l))
      (fun s hs ↦ by simpa [ξ] using hle s hs)
    have hmono' : ∫ s in τ₀..τ, f s ≤
        ∫ s in τ₀..τ, K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s)) := by
      simpa [Function.comp_def, Pi.mul_def, smul_eq_mul] using hmono
    have hL0 := hinit_plus (ξ - τ₀) hy0_ab
    change nullPlusOn J u (τ, ξ - τ) - nullPlusOn J u (τ₀, ξ - τ₀) = _ at hwave
    rw [show ξ - τ = y by dsimp only [ξ]; ring] at hwave; linarith
  have hu_step : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc τ₀ τ₁) →
      ∀ {τ y : ℝ}, (τ, y) ∈ cauchyDevOn τ₀ a b → τ ≤ τ₁ →
      (∀ s ∈ Set.Icc τ₀ τ, nullPlusOn J u (s, (y - τ) + s) ≤ g s) →
      u (τ, y) ≤ v₀ + ∫ s in τ₀..τ, g s := fun {g} hg τ y hdev hτ_le hle ↦ by
    have hueq := u_along_nullPlus_eq hJ hu' hIcc_J ha.1 hb.2 hdev hτ_le
    rw [mem_cauchyDevOn_iff] at hdev
    have hmaps_r : MapsTo (fun s ↦ (s, (y - τ) + s)) (Set.Icc τ₀ τ) (J ×ˢ rodInterval) :=
      fun s hs ↦ hmem_strip _ (mem_cauchyDevOn_iff.mpr ⟨hs.1,
        by linarith [hdev.2.1, hs.2], by linarith [hdev.2.2, hs.2]⟩) (hs.2.trans hτ_le)
    have hmono := intervalIntegral.integral_mono_on hdev.1
      (ii_Icc hdev.1 ((continuousOn_nullPlusOn hJ hu').comp (continuousOn_id.prodMk
        (continuousOn_const.add continuousOn_id)) hmaps_r))
      (ii_Icc hdev.1 (hg.mono (Set.Icc_subset_Icc_right hτ_le))) hle
    have hmono' : ∫ s in τ₀..τ, nullPlusOn J u (s, (y - τ) + s) ≤ ∫ s in τ₀..τ, g s := by
      simpa [Function.comp_def] using hmono
    have hu0 := hinit_u ((y - τ) + τ₀) ⟨by linarith [hdev.2.1], by linarith [hdev.1, hdev.2.2]⟩
    linarith
  have hplus0 : ∀ ⦃τ' y' : ℝ⦄, (τ', y') ∈ cauchyDevOn τ₀ a b → τ' ≤ τ₁ →
      nullPlusOn J u (τ', y') ≤ w₀ := fun τ' y' hq hq_le ↦ by
    have hq_m := mem_cauchyDevOn_iff.mp hq
    simpa using hplus_step (f := fun _ ↦ (0 : ℝ)) continuousOn_const hq hq_le fun s hs ↦
      mul_nonneg (hκ.trans (hK_ge _ (mem_cauchyDevOn_iff.mpr ⟨hs.1,
        by linarith [hq_m.2.1, hs.2], by linarith [hq_m.2.2, hs.2]⟩) (hs.2.trans hq_le)))
        (Real.exp_pos _).le
  intro n; induction n with
  | zero =>
    rintro ⟨τ, y⟩ hdev hτ_le; simp only [picardV_zero, picardW_zero]
    refine ⟨?_, hplus0 hdev hτ_le⟩; have hdev_m := mem_cauchyDevOn_iff.mp hdev
    have hle := hu_step (g := fun _ ↦ w₀) continuousOn_const hdev hτ_le fun s hs ↦
      hplus0 (mem_cauchyDevOn_iff.mpr ⟨hs.1, by linarith [hdev_m.2.1, hs.2],
        by linarith [hdev_m.2.2, hs.2]⟩) (hs.2.trans hτ_le)
    have hnonpos : ∫ _s in τ₀..τ, w₀ ≤ 0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdev_m.1) hw₀
    linarith
  | succ n ih =>
    rintro ⟨τ, y⟩ hdev hτ_le; have hdev_m := mem_cauchyDevOn_iff.mp hdev
    refine ⟨?_, ?_⟩
    · rw [picardV_succ]
      exact hu_step (continuous_picardW τ₀ v₀ w₀ κ n).continuousOn hdev hτ_le fun s hs ↦
        (ih _ (mem_cauchyDevOn_iff.mpr ⟨hs.1, by linarith [hdev_m.2.1, hs.2],
          by linarith [hdev_m.2.2, hs.2]⟩) (hs.2.trans hτ_le)).2
    · have hle := hplus_step (f := fun s ↦ κ * Real.exp (-2 * picardV τ₀ v₀ w₀ κ n s))
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_picardV τ₀ v₀ w₀ κ n)))).continuousOn
        hdev hτ_le fun s hs ↦ by
          have hs_dev : (s, y + τ - s) ∈ cauchyDevOn τ₀ a b := mem_cauchyDevOn_iff.mpr
            ⟨hs.1, by linarith [hdev_m.2.1, hs.2], by linarith [hdev_m.2.2, hs.2]⟩
          have hK_pos := hK_ge _ hs_dev (hs.2.trans hτ_le)
          exact mul_le_mul hK_pos (Real.exp_le_exp.mpr (by
            have := (ih _ hs_dev (hs.2.trans hτ_le)).1; linarith)) (Real.exp_pos _).le
            (hκ.trans hK_pos)
      rw [intervalIntegral.integral_const_mul] at hle; rw [picardW_succ]; exact hle

/-- Unified monotone Picard comparison theorem on `cauchyDevOn τ₀ a b`: any `C^1`
characteristic wave solution with `κ ≤ K` (`κ ≥ 0`), `u(τ₀, y) ≤ v τ₀`, and
`L⁺ u(τ₀, y) ≤ v' τ₀ ≤ 0` on `[a, b]` satisfies `u p ≤ v p.1` and `L⁺ u p ≤ v' p.1` on
`cauchyDevOn τ₀ a b ∩ ({τ | τ ≤ τ₁} ×ˢ Set.univ)` for any `C^2` ODE solution `v'' = -κ e^{-2v}`
on `[τ₀, τ₁]`. -/
theorem characteristic_le_ode_on_cauchyDevOn {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    {v v' : ℝ → ℝ} {τ₀ τ₁ a b κ : ℝ} (hT : 0 < T) (hK : ContinuousOn K (stripDomain T))
    (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) K u)
    (hτ₀ : τ₀ ∈ timeInterval T) (hτ₁ : τ₁ ∈ timeInterval T) (hτ : τ₀ ≤ τ₁)
    (ha : a ∈ rodInterval) (hb : b ∈ rodInterval) (hκ : 0 ≤ κ)
    (hK_ge : ∀ p ∈ cauchyDevOn τ₀ a b, p.1 ≤ τ₁ → κ ≤ K p)
    (hinit_u : ∀ y ∈ Set.Icc a b, u (τ₀, y) ≤ v τ₀)
    (hinit_plus : ∀ y ∈ Set.Icc a b, nullPlusOn (timeInterval T) u (τ₀, y) ≤ v' τ₀)
    (hw₀ : v' τ₀ ≤ 0)
    (hv_deriv : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivWithinAt v (v' τ) (Set.Icc τ₀ τ₁) τ)
    (hv'_deriv : ∀ τ ∈ Set.Icc τ₀ τ₁,
      HasDerivWithinAt v' (-κ * Real.exp (-2 * v τ)) (Set.Icc τ₀ τ₁) τ) :
    ∀ p ∈ cauchyDevOn τ₀ a b, p.1 ≤ τ₁ →
      u p ≤ v p.1 ∧ nullPlusOn (timeInterval T) u p ≤ v' p.1 := by
  have hpic := characteristic_le_picard hT hK hu hw hτ₀ hτ₁ ha hb hκ hw₀ hK_ge hinit_u hinit_plus
  have hode := (ode_le_picard_and_tendsto hτ hκ hw₀ hv_deriv hv'_deriv).2
  intro p hp hp_le
  obtain ⟨htV, htW⟩ := hode p.1 ⟨(mem_cauchyDevOn_iff.mp hp).1, hp_le⟩
  exact ⟨ge_of_tendsto htV (Eventually.of_forall fun n ↦ (hpic n p hp hp_le).1),
    ge_of_tendsto htW (Eventually.of_forall fun n ↦ (hpic n p hp hp_le).2)⟩

end Papers.arxiv_2507_21227
