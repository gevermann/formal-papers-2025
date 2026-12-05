module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19878.ModulationAndSwitching

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hybrid Firing Map, Trajectory Boundedness, and Absence of Equilibria

This module formalizes the first half of Section III (`Dynamics`, lines 181--203) of Medvedev,
Proskurnikov, and Zhusubaliyev (`arXiv:2502.19878v1`), using standard Lean axioms: the
discrete-time impulsive firing map `Q`, the recursive firing schedule `t_n` and inter-firing
continuous state trajectory `x(t)`, coordinatewise nonnegativity and strict positivity, uniform
orbit and trajectory boundedness under standing condition **C3**, and the absence of discrete or
continuous equilibria.

## Main declarations

- **Discrete firing map and hybrid trajectory**:
  - `Papers.«arxiv-2502.19878».firingMap`, `Papers.«arxiv-2502.19878».firingTimes`,
    `Papers.«arxiv-2502.19878».hybridTrajectory`,
    `Papers.«arxiv-2502.19878».hybridTrajectory_at_firingTimes`,
    `Papers.«arxiv-2502.19878».hybridTrajectory_right_limit_eq_firingMap`,
    `Papers.«arxiv-2502.19878».hasDerivAt_hybridTrajectory`,
    `Papers.«arxiv-2502.19878».strictMono_firingTimes`,
    `Papers.«arxiv-2502.19878».firingTimes_lower_bound`,
    `Papers.«arxiv-2502.19878».tendsto_firingTimes_atTop`.
- **Positivity, uniform boundedness, and absence of equilibria**:
  - `Papers.«arxiv-2502.19878».firingMap_nonneg`,
    `Papers.«arxiv-2502.19878».iterate_firingMap_nonneg`,
    `Papers.«arxiv-2502.19878».continuous_exp_matrix3`,
    `Papers.«arxiv-2502.19878».exp_smul_wienerMatrix_col0_pos`,
    `Papers.«arxiv-2502.19878».firingMap_pos`,
    `Papers.«arxiv-2502.19878».iterate_firingMap_pos`,
    `Papers.«arxiv-2502.19878».exp_smul_wienerMatrix_diag`,
    `Papers.«arxiv-2502.19878».exists_invariant_box_firingMap`,
    `Papers.«arxiv-2502.19878».uniform_bound_iterate_firingMap`,
    `Papers.«arxiv-2502.19878».uniform_bound_hybridTrajectory`,
    `Papers.«arxiv-2502.19878».no_equilibrium_firingMap`,
    `Papers.«arxiv-2502.19878».no_continuous_equilibrium`.

## Source correspondence

- `EMBC25.tex`, Section III (`Dynamics`, lines 181--203):
  - `\label{eq:map}` and `\label{eq:1d}` (lines 182--191): `firingMap`, `firingTimes`,
    `hybridTrajectory`, `hybridTrajectory_at_firingTimes`,
    `hybridTrajectory_right_limit_eq_firingMap`, `hasDerivAt_hybridTrajectory`,
    `strictMono_firingTimes`, `firingTimes_lower_bound`, `tendsto_firingTimes_atTop`.
  - Positivity, boundedness under **C3**, and absence of equilibria (lines 193--203):
    `firingMap_nonneg`, `firingMap_pos`, `exists_invariant_box_firingMap`,
    `uniform_bound_iterate_firingMap`, `uniform_bound_hybridTrajectory`,
    `no_equilibrium_firingMap`, `no_continuous_equilibrium`.

-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2502_19878

/-! ### 1. Discrete firing map and hybrid trajectory -/

/-- Discrete-time impulsive firing map
`Q(ξ) = exp(Φ(C ξ) • A) *ᵥ (ξ + F(C ξ) • B)` mapping the pre-firing state `X_n = x(t_n⁻)`
to the next pre-firing state `X_{n+1} = x(t_{n+1}⁻)`. -/
noncomputable def firingMap (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  NormedSpace.exp (Φ (linearOutput ξ) • A) *ᵥ (ξ + F (linearOutput ξ) • inputVec)

/-- Definitional expansion of `firingMap`. -/
theorem firingMap_def (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (ξ : Fin 3 → ℝ) :
    firingMap A F Φ ξ =
      NormedSpace.exp (Φ (linearOutput ξ) • A) *ᵥ (ξ + F (linearOutput ξ) • inputVec) := by
  rfl

/-- Evaluation rule for `firingMap`. -/
@[simp, grind =]
theorem firingMap_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (ξ : Fin 3 → ℝ) :
    firingMap A F Φ ξ =
      NormedSpace.exp (Φ (linearOutput ξ) • A) *ᵥ (ξ + F (linearOutput ξ) • inputVec) := by
  rfl

/-- Recursive sequence of feedback firing instants `t_0 = t₀`, `t_{n+1} = t_n + Φ(C X_n)`
generated from initial pre-firing state `X₀`. -/
noncomputable def firingTimes (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | n + 1 => firingTimes A F Φ X₀ t₀ n + Φ (linearOutput ((firingMap A F Φ)^[n] X₀))

/-- Initial firing instant `firingTimes A F Φ X₀ t₀ 0 = t₀`. -/
@[simp, grind =]
theorem firingTimes_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) :
    firingTimes A F Φ X₀ t₀ 0 = t₀ := by
  rfl

/-- Step recurrence `t_{n+1} = t_n + Φ(C X_n)` for `firingTimes`. -/
@[simp, grind =]
theorem firingTimes_succ (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) (n : ℕ) :
    firingTimes A F Φ X₀ t₀ (n + 1) =
      firingTimes A F Φ X₀ t₀ n + Φ (linearOutput ((firingMap A F Φ)^[n] X₀)) := by
  rfl

/-- Continuous-time hybrid trajectory segment `x(t) = exp((t - t_n) • A) *ᵥ (X_n + F(C X_n) • B)`
on the `n`-th inter-firing interval. -/
noncomputable def hybridTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) (n : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  wienerTrajectory A (firingTimes A F Φ X₀ t₀ n)
    ((firingMap A F Φ)^[n] X₀ + F (linearOutput ((firingMap A F Φ)^[n] X₀)) • inputVec) t

/-- Definitional expansion of `hybridTrajectory`. -/
theorem hybridTrajectory_def (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) (n : ℕ) (t : ℝ) :
    hybridTrajectory A F Φ X₀ t₀ n t =
      wienerTrajectory A (firingTimes A F Φ X₀ t₀ n)
        ((firingMap A F Φ)^[n] X₀ + F (linearOutput ((firingMap A F Φ)^[n] X₀)) • inputVec) t := by
  rfl

/-- At the left endpoint `t = t_n`, `hybridTrajectory` equals the post-jump state
`X_n + F(C X_n) • B`. -/
@[simp, grind =]
theorem hybridTrajectory_at_firingTimes (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) (n : ℕ) :
    hybridTrajectory A F Φ X₀ t₀ n (firingTimes A F Φ X₀ t₀ n) =
      (firingMap A F Φ)^[n] X₀ + F (linearOutput ((firingMap A F Φ)^[n] X₀)) • inputVec := by
  simp [hybridTrajectory]

/-- Evaluating the `n`-th inter-firing trajectory segment at the next firing instant `t_{n+1}`
recovers the `(n + 1)`-st pre-firing state `X_{n+1} = Q^[n + 1] X₀`. -/
theorem hybridTrajectory_right_limit_eq_firingMap (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) (n : ℕ) :
    hybridTrajectory A F Φ X₀ t₀ n (firingTimes A F Φ X₀ t₀ (n + 1)) =
      (firingMap A F Φ)^[n + 1] X₀ := by
  rw [hybridTrajectory_def, wienerTrajectory_def, firingTimes_succ, add_sub_cancel_left,
    Function.iterate_succ_apply', firingMap_apply]

/-- On each inter-firing segment, `hybridTrajectory` solves the continuous linear ODE
`ẋ(t) = A *ᵥ x(t)`. -/
theorem hasDerivAt_hybridTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X₀ : Fin 3 → ℝ) (t₀ : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (hybridTrajectory A F Φ X₀ t₀ n)
      (A *ᵥ hybridTrajectory A F Φ X₀ t₀ n t) t := by
  exact hasDerivAt_wienerTrajectory A _ _ t

/-- Coordinatewise nonnegativity of a single firing step `firingMap` for Metzler gains `0 ≤ g₁, g₂`
and nonnegative modulation values at `linearOutput ξ`. -/
theorem firingMap_nonneg (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    {F Φ : ℝ → ℝ} {ξ : Fin 3 → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (hΦ : 0 ≤ Φ (linearOutput ξ)) (hF : 0 ≤ F (linearOutput ξ)) (i : Fin 3) :
    0 ≤ firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ ξ i := by
  have hv : ∀ j : Fin 3, 0 ≤ (ξ + F (linearOutput ξ) • inputVec) j := by
    intro j
    match j with
    | 0 =>
      simp only [Pi.add_apply, Pi.smul_apply, inputVec_zero, smul_eq_mul, mul_one]
      exact add_nonneg (hξ 0) hF
    | 1 =>
      simp only [Pi.add_apply, Pi.smul_apply, inputVec_one, smul_eq_mul, mul_zero, add_zero]
      exact hξ 1
    | 2 =>
      simp only [Pi.add_apply, Pi.smul_apply, inputVec_two, smul_eq_mul, mul_zero, add_zero]
      exact hξ 2
  exact (isEntrywiseNonneg_exp_smul_wienerMatrix a₁ a₂ a₃ hg₁ hg₂ hΦ).mulVec_nonneg hv i

/-- Coordinatewise nonnegativity along all discrete iterates `(firingMap ...)^[n] X₀` starting from
a nonnegative initial state `X₀` when `Φ` and `F` are nonnegative on `[0, ∞)`. -/
theorem iterate_firingMap_nonneg (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    {F Φ : ℝ → ℝ} (hΦ : ∀ z ≥ 0, 0 ≤ Φ z) (hF : ∀ z ≥ 0, 0 ≤ F z)
    {X₀ : Fin 3 → ℝ} (hX₀ : ∀ i, 0 ≤ X₀ i) (n : ℕ) (i : Fin 3) :
    0 ≤ ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀) i := by
  induction n generalizing i with
  | zero => exact hX₀ i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hout : 0 ≤ linearOutput ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀) := by
      rw [linearOutput_apply]
      exact ih 2
    exact firingMap_nonneg a₁ a₂ a₃ hg₁ hg₂ ih (hΦ _ hout) (hF _ hout) i

/-- When `0 ≤ g₁`, `0 ≤ g₂`, `X₀` is coordinatewise nonnegative, `Φ` is strictly positive on
`[0, ∞)`, and `F` is nonnegative on `[0, ∞)`, the sequence of firing times `firingTimes` is
strictly increasing. -/
theorem strictMono_firingTimes (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    {F Φ : ℝ → ℝ} (hΦ : ∀ z ≥ 0, 0 < Φ z) (hF : ∀ z ≥ 0, 0 ≤ F z)
    {X₀ : Fin 3 → ℝ} (hX₀ : ∀ i, 0 ≤ X₀ i) (t₀ : ℝ) :
    StrictMono (firingTimes (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X₀ t₀) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [firingTimes_succ]
  have hout : 0 ≤ linearOutput ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀) := by
    rw [linearOutput_apply]
    exact iterate_firingMap_nonneg a₁ a₂ a₃ hg₁ hg₂ (fun z hz ↦ (hΦ z hz).le) hF hX₀ n 2
  linarith [hΦ _ hout]

/-- Under bounded positive modulation (`IsBoundedPositiveModulation`), the `n`-th firing time
satisfies `t₀ + n * Φ₁ ≤ t_n`. -/
theorem firingTimes_lower_bound (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    {F Φ : ℝ → ℝ} {F₁ F₂ Φ₁ Φ₂ : ℝ}
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    {X₀ : Fin 3 → ℝ} (hX₀ : ∀ i, 0 ≤ X₀ i) (t₀ : ℝ) (n : ℕ) :
    t₀ + (n : ℝ) * Φ₁ ≤ firingTimes (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X₀ t₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [firingTimes_succ, Nat.cast_succ]
    have hout : 0 ≤ linearOutput ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀) := by
      rw [linearOutput_apply]
      refine iterate_firingMap_nonneg a₁ a₂ a₃ hg₁ hg₂ (fun z hz ↦ ?_) (fun z hz ↦ ?_) hX₀ n 2
      · exact (hc3.pos_of_nonneg hz).1.le
      · exact (hc3.pos_of_nonneg hz).2.le
    have hstep : Φ₁ ≤ Φ (linearOutput ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀)) :=
      (hc3.2.2.2.2.1 _ hout).1
    linarith

/-- Under bounded positive modulation (`0 < Φ₁ ≤ Φ(·)`), the sequence of firing instants diverges
to `+∞`, ruling out Zeno accumulation of firing times. -/
theorem tendsto_firingTimes_atTop (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    {F Φ : ℝ → ℝ} {F₁ F₂ Φ₁ Φ₂ : ℝ}
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    {X₀ : Fin 3 → ℝ} (hX₀ : ∀ i, 0 ≤ X₀ i) (t₀ : ℝ) :
    Tendsto (firingTimes (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X₀ t₀) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ t₀ + (n : ℝ) * Φ₁) atTop atTop :=
    tendsto_atTop_add_const_left atTop t₀ (tendsto_natCast_atTop_atTop.atTop_mul_const hc3.1)
  exact tendsto_atTop_mono (firingTimes_lower_bound a₁ a₂ a₃ hg₁ hg₂ hc3 hX₀ t₀) hlin

/-! ### 2. Strict positivity, uniform boundedness, and absence of equilibria -/

private noncomputable def toEndCLM3 :
    Matrix (Fin 3) (Fin 3) ℝ ≃ₐ[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i
    change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = T x i
    rw [Matrix.toLin'_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]
    rfl
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) c) x) i =
      (algebraMap ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private lemma continuous_toEndCLM3 : Continuous toEndCLM3 :=
  toEndCLM3.toLinearMap.continuous_of_finiteDimensional

private lemma continuous_toEndCLM3_symm : Continuous toEndCLM3.symm :=
  toEndCLM3.symm.toLinearMap.continuous_of_finiteDimensional

private lemma summable_expSeries_matrix3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • M ^ k) := by
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM3 M) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM3 M)
  have h := hsum_end.hasSum.map toEndCLM3.symm.toAddMonoidHom continuous_toEndCLM3_symm
  exact ⟨_, by simpa [Function.comp_def, map_smul, map_pow] using h⟩

private lemma toEndCLM3_map_exp (M : Matrix (Fin 3) (Fin 3) ℝ) :
    toEndCLM3 (NormedSpace.exp M) = NormedSpace.exp (toEndCLM3 M) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM3 M) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM3 M)
  have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • M ^ k)
      (toEndCLM3.symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM3 M) ^ k)) := by
    have h := hsum_end.hasSum.map toEndCLM3.symm.toAddMonoidHom continuous_toEndCLM3_symm
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

/-- Continuity of the matrix exponential on `3 × 3` real matrices with the entrywise topology. -/
theorem continuous_exp_matrix3 :
    Continuous (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) := by
  have hexp_end : Continuous
      (NormedSpace.exp : ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) :=
    continuous_iff_continuousAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  have hEq : (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) =
      fun M ↦ toEndCLM3.symm (NormedSpace.exp (toEndCLM3 M)) := by
    funext M
    rw [← toEndCLM3_map_exp, AlgEquiv.symm_apply_apply]
  rw [hEq]
  exact continuous_toEndCLM3_symm.comp (hexp_end.comp continuous_toEndCLM3)

private lemma exp_matrix3_eq_tsum (M : Matrix (Fin 3) (Fin 3) ℝ) :
    NormedSpace.exp M = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • M ^ k := by
  rw [NormedSpace.exp_eq_tsum ℝ]

private lemma tsum_matrix3_apply {f : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (hf : Summable f)
    (i j : Fin 3) :
    (∑' k, f k) i j = ∑' k, f k i j := by
  let evalIJ : Matrix (Fin 3) (Fin 3) ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact ((hf.hasSum.map evalIJ (continuous_apply_apply i j)).tsum_eq).symm

/-- For strictly positive gains `0 < g₁`, `0 < g₂` and strictly positive elapsed time `0 < t`,
every entry in the first column of `exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)` is strictly
positive. -/
theorem exp_smul_wienerMatrix_col0_pos (a₁ a₂ a₃ : ℝ) {g₁ g₂ t : ℝ}
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (ht : 0 < t) (i : Fin 3) :
    0 < NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) i 0 := by
  let c : ℝ := |a₁| + |a₂| + |a₃| + 1
  set A : Matrix (Fin 3) (Fin 3) ℝ := wienerMatrix a₁ a₂ a₃ g₁ g₂
  set B : Matrix (Fin 3) (Fin 3) ℝ := A + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hc1 : 0 < -a₁ + c := by
    change 0 < -a₁ + (|a₁| + |a₂| + |a₃| + 1)
    linarith [le_abs_self a₁, abs_nonneg a₂, abs_nonneg a₃]
  have hc2 : 0 < -a₂ + c := by
    change 0 < -a₂ + (|a₁| + |a₂| + |a₃| + 1)
    linarith [le_abs_self a₂, abs_nonneg a₁, abs_nonneg a₃]
  have hc3 : 0 < -a₃ + c := by
    change 0 < -a₃ + (|a₁| + |a₂| + |a₃| + 1)
    linarith [le_abs_self a₃, abs_nonneg a₁, abs_nonneg a₂]
  have hB : B.IsEntrywiseNonneg := by
    intro r s
    fin_cases r <;> fin_cases s <;>
      simp [B, A, hc1.le, hc2.le, hc3.le, hg₁.le, hg₂.le]
  have hB2_pos : 0 < (B ^ 2) i 0 := by
    match i with
    | 0 =>
      have h00 : (B ^ 2) 0 0 = (-a₁ + c) * (-a₁ + c) := by
        simp [sq, B, A, Matrix.mul_apply, Fin.sum_univ_three]
      rw [h00]; positivity
    | 1 =>
      have h10 : (B ^ 2) 1 0 = g₁ * ((-a₁ + c) + (-a₂ + c)) := by
        simp [sq, B, A, Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [h10]; positivity
    | 2 =>
      have h20 : (B ^ 2) 2 0 = g₂ * g₁ := by
        simp [sq, B, A, Matrix.mul_apply, Fin.sum_univ_three]
      rw [h20]; positivity
  have htB : (t • B).IsEntrywiseNonneg := hB.smul ht.le
  have hsplit : t • A = (-(t * c)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • B := by
    simp [B, smul_add, smul_smul, add_comm]
  have hcomm : Commute ((-(t * c)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (t • B) :=
    (Commute.one_left (t • B)).smul_left (-(t * c))
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  refine mul_pos (Real.exp_pos _) ?_
  rw [exp_matrix3_eq_tsum (t • B), tsum_matrix3_apply (summable_expSeries_matrix3 (t • B)) i 0]
  have hsum_entry : Summable (fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹) • (t • B) ^ k) i 0) := by
    let evalI0 : Matrix (Fin 3) (Fin 3) ℝ →+ ℝ :=
      { toFun := fun M ↦ M i 0
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨_, (summable_expSeries_matrix3 (t • B)).hasSum.map evalI0 (continuous_apply_apply i 0)⟩
  have hnonneg_term : ∀ k : ℕ, 0 ≤ (((k.factorial : ℝ)⁻¹) • (t • B) ^ k) i 0 := fun k ↦
    ((htB.pow k).smul (inv_nonneg.mpr (Nat.cast_nonneg _))) i 0
  have hterm2 : 0 < (((Nat.factorial 2 : ℝ)⁻¹) • (t • B) ^ 2) i 0 := by
    have hpow : ((t • B) ^ 2) i 0 = t ^ 2 * (B ^ 2) i 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three]; ring
    simp only [Matrix.smul_apply, smul_eq_mul, hpow]
    positivity
  exact hterm2.trans_le (hsum_entry.le_tsum 2 fun k _ ↦ hnonneg_term k)

/-- **Strict positivity after one firing**: for strictly positive gains `0 < g₁`, `0 < g₂`,
nonnegative state `ξ`, and strictly positive modulation values `0 < Φ(C ξ)` and `0 < F(C ξ)`,
every coordinate of `firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ ξ` is strictly positive. -/
theorem firingMap_pos (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    {F Φ : ℝ → ℝ} {ξ : Fin 3 → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (hΦ : 0 < Φ (linearOutput ξ)) (hF : 0 < F (linearOutput ξ)) (i : Fin 3) :
    0 < firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ ξ i := by
  set E := NormedSpace.exp (Φ (linearOutput ξ) • wienerMatrix a₁ a₂ a₃ g₁ g₂)
  set v := ξ + F (linearOutput ξ) • inputVec
  have hE_nonneg : E.IsEntrywiseNonneg :=
    isEntrywiseNonneg_exp_smul_wienerMatrix a₁ a₂ a₃ hg₁.le hg₂.le hΦ.le
  have hv0 : 0 < v 0 := by
    simp only [v, Pi.add_apply, Pi.smul_apply, inputVec_zero, smul_eq_mul, mul_one]
    linarith [hξ 0]
  have hv1 : 0 ≤ v 1 := by
    simp only [v, Pi.add_apply, Pi.smul_apply, inputVec_one, smul_eq_mul, mul_zero, add_zero]
    exact hξ 1
  have hv2 : 0 ≤ v 2 := by
    simp only [v, Pi.add_apply, Pi.smul_apply, inputVec_two, smul_eq_mul, mul_zero, add_zero]
    exact hξ 2
  rw [firingMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have ht0 : 0 < E i 0 * v 0 :=
    mul_pos (exp_smul_wienerMatrix_col0_pos a₁ a₂ a₃ hg₁ hg₂ hΦ i) hv0
  have ht1 : 0 ≤ E i 1 * v 1 := mul_nonneg (hE_nonneg i 1) hv1
  have ht2 : 0 ≤ E i 2 * v 2 := mul_nonneg (hE_nonneg i 2) hv2
  linarith

/-- Every positive discrete iterate `(firingMap ...)^[n] X₀` (`n ≥ 1`) has strictly positive
coordinates when `0 < g₁`, `0 < g₂`, `X₀` is nonnegative, and `Φ, F > 0` on `[0, ∞)`. -/
theorem iterate_firingMap_pos (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    {F Φ : ℝ → ℝ} (hΦ : ∀ z ≥ 0, 0 < Φ z) (hF : ∀ z ≥ 0, 0 < F z)
    {X₀ : Fin 3 → ℝ} (hX₀ : ∀ i, 0 ≤ X₀ i) {n : ℕ} (hn : 0 < n) (i : Fin 3) :
    0 < ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀) i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply']
  have hnonneg : ∀ j, 0 ≤ ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[m] X₀) j :=
    iterate_firingMap_nonneg a₁ a₂ a₃ hg₁.le hg₂.le
      (fun z hz ↦ (hΦ z hz).le) (fun z hz ↦ (hF z hz).le) hX₀ m
  have hout : 0 ≤ linearOutput ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[m] X₀) := by
    rw [linearOutput_apply]; exact hnonneg 2
  exact firingMap_pos a₁ a₂ a₃ hg₁ hg₂ hnonneg (hΦ _ hout) (hF _ hout) i

/-- Diagonal entries of `exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)` for arbitrary decay rates and
gains. -/
theorem exp_smul_wienerMatrix_diag (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) 0 0 = Real.exp (-a₁ * t) ∧
      NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) 1 1 = Real.exp (-a₂ * t) ∧
      NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) 2 2 = Real.exp (-a₃ * t) := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  have hcomm : ∀ u : ℝ, NormedSpace.exp (u • A) * A = A * NormedSpace.exp (u • A) := fun u ↦
    ((Commute.refl A).smul_left u).exp_left.eq
  have hd0 : ∀ u : ℝ, HasDerivAt
      (fun s : ℝ ↦ Real.exp (a₁ * s) * NormedSpace.exp (s • A) 0 0) 0 u := by
    intro u
    have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (a₁ * s)) (Real.exp (a₁ * u) * a₁) u := by
      simpa using ((hasDerivAt_id u).const_mul a₁).exp
    have he2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) 0 0)
        (-a₁ * NormedSpace.exp (u • A) 0 0) u := by
      have h := Matrix.hasDerivAt_exp_smul_const_apply A u 0 0
      rw [hcomm] at h
      simpa [Matrix.mul_apply, Fin.sum_univ_three, A] using h
    convert he1.mul he2 using 1
    ring
  have hd1 : ∀ u : ℝ, HasDerivAt
      (fun s : ℝ ↦ Real.exp (a₂ * s) * NormedSpace.exp (s • A) 1 1) 0 u := by
    intro u
    have hlt := isLowerTriangular_exp_smul_wienerMatrix a₁ a₂ a₃ g₁ g₂ u
    have h01 : NormedSpace.exp (u • A) 0 1 = 0 := hlt (by decide : (0 : Fin 3) < 1)
    have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (a₂ * s)) (Real.exp (a₂ * u) * a₂) u := by
      simpa using ((hasDerivAt_id u).const_mul a₂).exp
    have he2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) 1 1)
        (-a₂ * NormedSpace.exp (u • A) 1 1) u := by
      have h := Matrix.hasDerivAt_exp_smul_const_apply A u 1 1
      rw [hcomm] at h
      simpa [Matrix.mul_apply, Fin.sum_univ_three, A, h01] using h
    convert he1.mul he2 using 1
    ring
  have hd2 : ∀ u : ℝ, HasDerivAt
      (fun s : ℝ ↦ Real.exp (a₃ * s) * NormedSpace.exp (s • A) 2 2) 0 u := by
    intro u
    have hlt := isLowerTriangular_exp_smul_wienerMatrix a₁ a₂ a₃ g₁ g₂ u
    have h12 : NormedSpace.exp (u • A) 1 2 = 0 := hlt (by decide : (1 : Fin 3) < 2)
    have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (a₃ * s)) (Real.exp (a₃ * u) * a₃) u := by
      simpa using ((hasDerivAt_id u).const_mul a₃).exp
    have he2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) 2 2)
        (-a₃ * NormedSpace.exp (u • A) 2 2) u := by
      have h := Matrix.hasDerivAt_exp_smul_const_apply A u 2 2
      rw [hcomm] at h
      simpa [Matrix.mul_apply, Fin.sum_univ_three, A, h12] using h
    convert he1.mul he2 using 1
    ring
  have hc0 : Real.exp (a₁ * t) * NormedSpace.exp (t • A) 0 0 = 1 := by
    have := is_const_of_deriv_eq_zero (fun u ↦ (hd0 u).differentiableAt)
      (fun u ↦ (hd0 u).deriv) t 0
    simpa [NormedSpace.exp_zero] using this
  have hc1 : Real.exp (a₂ * t) * NormedSpace.exp (t • A) 1 1 = 1 := by
    have := is_const_of_deriv_eq_zero (fun u ↦ (hd1 u).differentiableAt)
      (fun u ↦ (hd1 u).deriv) t 0
    simpa [NormedSpace.exp_zero] using this
  have hc2 : Real.exp (a₃ * t) * NormedSpace.exp (t • A) 2 2 = 1 := by
    have := is_const_of_deriv_eq_zero (fun u ↦ (hd2 u).differentiableAt)
      (fun u ↦ (hd2 u).deriv) t 0
    simpa [NormedSpace.exp_zero] using this
  refine ⟨?_, ?_, ?_⟩
  · calc NormedSpace.exp (t • A) 0 0
        = Real.exp (-a₁ * t) * (Real.exp (a₁ * t) * NormedSpace.exp (t • A) 0 0) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-a₁ * t) := by rw [hc0, mul_one]
  · calc NormedSpace.exp (t • A) 1 1
        = Real.exp (-a₂ * t) * (Real.exp (a₂ * t) * NormedSpace.exp (t • A) 1 1) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-a₂ * t) := by rw [hc1, mul_one]
  · calc NormedSpace.exp (t • A) 2 2
        = Real.exp (-a₃ * t) * (Real.exp (a₃ * t) * NormedSpace.exp (t • A) 2 2) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-a₃ * t) := by rw [hc2, mul_one]

private lemma exp_smul_wienerMatrix_subdiag_le {a₁ a₂ a₃ g₁ g₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (ht : 0 ≤ t) :
    NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) 1 0 ≤ g₁ / a₂ ∧
      NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) 2 1 ≤ g₂ / a₃ ∧
      NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) 2 0 ≤ g₁ * g₂ / (a₂ * a₃) := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  have hcomm : ∀ u : ℝ, NormedSpace.exp (u • A) * A = A * NormedSpace.exp (u • A) := fun u ↦
    ((Commute.refl A).smul_left u).exp_left.eq
  have h10_step : ∀ {u : ℝ}, 0 ≤ u → NormedSpace.exp (u • A) 1 0 ≤ g₁ / a₂ := by
    intro u hu
    let φ : ℝ → ℝ := fun s ↦ Real.exp (a₂ * s) * NormedSpace.exp (s • A) 1 0 -
      (g₁ / a₂) * Real.exp (a₂ * s)
    have hderiv : ∀ s : ℝ, HasDerivAt φ
        (g₁ * Real.exp (a₂ * s) * (Real.exp (-a₁ * s) - 1)) s := by
      intro s
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (a₂ * r)) (Real.exp (a₂ * s) * a₂) s := by
        simpa using ((hasDerivAt_id s).const_mul a₂).exp
      have he2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) 1 0)
          (g₁ * NormedSpace.exp (s • A) 0 0 - a₂ * NormedSpace.exp (s • A) 1 0) s := by
        have h := Matrix.hasDerivAt_exp_smul_const_apply A s 1 0
        rw [hcomm] at h
        convert h using 1
        simp [Matrix.mul_apply, Fin.sum_univ_three, A]; ring
      have hdiag0 : NormedSpace.exp (s • A) 0 0 = Real.exp (-a₁ * s) :=
        (exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ s).1
      convert (he1.mul he2).sub (he1.const_mul (g₁ / a₂)) using 1
      rw [hdiag0]
      have ha₂_ne : a₂ ≠ 0 := ha₂.ne'
      field_simp
      ring
    have hanti : AntitoneOn φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      have hs0 : 0 ≤ s := hs.le
      have hexp1 : Real.exp (-a₁ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hmul : 0 ≤ g₁ * Real.exp (a₂ * s) := mul_nonneg hg₁ (Real.exp_pos _).le
      nlinarith
    have hle := hanti (le_rfl : (0 : ℝ) ≤ 0) hu hu
    have hφ0 : φ 0 = -(g₁ / a₂) := by simp [φ, NormedSpace.exp_zero]
    have hφu : φ u ≤ 0 := by
      have : -(g₁ / a₂) ≤ 0 := neg_nonpos.mpr (div_nonneg hg₁ ha₂.le)
      linarith
    dsimp [φ] at hφu
    have hexp_pos : 0 < Real.exp (a₂ * u) := Real.exp_pos _
    have hmul : Real.exp (a₂ * u) * NormedSpace.exp (u • A) 1 0 ≤
        Real.exp (a₂ * u) * (g₁ / a₂) := by linarith
    exact le_of_mul_le_mul_left hmul hexp_pos
  have h21_step : ∀ {u : ℝ}, 0 ≤ u → NormedSpace.exp (u • A) 2 1 ≤ g₂ / a₃ := by
    intro u hu
    let φ : ℝ → ℝ := fun s ↦ Real.exp (a₃ * s) * NormedSpace.exp (s • A) 2 1 -
      (g₂ / a₃) * Real.exp (a₃ * s)
    have hderiv : ∀ s : ℝ, HasDerivAt φ
        (g₂ * Real.exp (a₃ * s) * (Real.exp (-a₂ * s) - 1)) s := by
      intro s
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (a₃ * r)) (Real.exp (a₃ * s) * a₃) s := by
        simpa using ((hasDerivAt_id s).const_mul a₃).exp
      have he2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) 2 1)
          (g₂ * NormedSpace.exp (s • A) 1 1 - a₃ * NormedSpace.exp (s • A) 2 1) s := by
        have h := Matrix.hasDerivAt_exp_smul_const_apply A s 2 1
        rw [hcomm] at h
        convert h using 1
        simp [Matrix.mul_apply, Fin.sum_univ_three, A]; ring
      have hdiag1 : NormedSpace.exp (s • A) 1 1 = Real.exp (-a₂ * s) :=
        (exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ s).2.1
      convert (he1.mul he2).sub (he1.const_mul (g₂ / a₃)) using 1
      rw [hdiag1]
      have ha₃_ne : a₃ ≠ 0 := ha₃.ne'
      field_simp
      ring
    have hanti : AntitoneOn φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      have hs0 : 0 ≤ s := hs.le
      have hexp2 : Real.exp (-a₂ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hmul : 0 ≤ g₂ * Real.exp (a₃ * s) := mul_nonneg hg₂ (Real.exp_pos _).le
      nlinarith
    have hle := hanti (le_rfl : (0 : ℝ) ≤ 0) hu hu
    have hφ0 : φ 0 = -(g₂ / a₃) := by simp [φ, NormedSpace.exp_zero]
    have hφu : φ u ≤ 0 := by
      have : -(g₂ / a₃) ≤ 0 := neg_nonpos.mpr (div_nonneg hg₂ ha₃.le)
      linarith
    dsimp [φ] at hφu
    have hexp_pos : 0 < Real.exp (a₃ * u) := Real.exp_pos _
    have hmul : Real.exp (a₃ * u) * NormedSpace.exp (u • A) 2 1 ≤
        Real.exp (a₃ * u) * (g₂ / a₃) := by linarith
    exact le_of_mul_le_mul_left hmul hexp_pos
  have h20_step : ∀ {u : ℝ}, 0 ≤ u → NormedSpace.exp (u • A) 2 0 ≤ g₁ * g₂ / (a₂ * a₃) := by
    intro u hu
    let φ : ℝ → ℝ := fun s ↦ Real.exp (a₃ * s) * NormedSpace.exp (s • A) 2 0 -
      (g₁ * g₂ / (a₂ * a₃)) * Real.exp (a₃ * s)
    have hderiv : ∀ s : ℝ, HasDerivAt φ
        (g₂ * Real.exp (a₃ * s) * (NormedSpace.exp (s • A) 1 0 - g₁ / a₂)) s := by
      intro s
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (a₃ * r)) (Real.exp (a₃ * s) * a₃) s := by
        simpa using ((hasDerivAt_id s).const_mul a₃).exp
      have he2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) 2 0)
          (g₂ * NormedSpace.exp (s • A) 1 0 - a₃ * NormedSpace.exp (s • A) 2 0) s := by
        have h := Matrix.hasDerivAt_exp_smul_const_apply A s 2 0
        rw [hcomm] at h
        convert h using 1
        simp [Matrix.mul_apply, Fin.sum_univ_three, A]; ring
      convert (he1.mul he2).sub (he1.const_mul (g₁ * g₂ / (a₂ * a₃))) using 1
      have ha₃_ne : a₃ ≠ 0 := ha₃.ne'
      field_simp
      ring
    have hanti : AntitoneOn φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      have h10_s : NormedSpace.exp (s • A) 1 0 ≤ g₁ / a₂ := h10_step hs.le
      have hmul : 0 ≤ g₂ * Real.exp (a₃ * s) := mul_nonneg hg₂ (Real.exp_pos _).le
      nlinarith
    have hle := hanti (le_rfl : (0 : ℝ) ≤ 0) hu hu
    have hφ0 : φ 0 = -(g₁ * g₂ / (a₂ * a₃)) := by simp [φ, NormedSpace.exp_zero]
    have hφu : φ u ≤ 0 := by
      have : -(g₁ * g₂ / (a₂ * a₃)) ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith
    dsimp [φ] at hφu
    have hexp_pos : 0 < Real.exp (a₃ * u) := Real.exp_pos _
    have hmul : Real.exp (a₃ * u) * NormedSpace.exp (u • A) 2 0 ≤
        Real.exp (a₃ * u) * (g₁ * g₂ / (a₂ * a₃)) := by linarith
    exact le_of_mul_le_mul_left hmul hexp_pos
  exact ⟨h10_step ht, h21_step ht, h20_step ht⟩

private lemma one_sub_exp_neg_mul_pos {a Φ₁ : ℝ} (ha : 0 < a) (hΦ₁ : 0 < Φ₁) :
    0 < 1 - Real.exp (-a * Φ₁) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

private lemma invariant_box_step {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    {B : Fin 3 → ℝ}
    (hB0 : F₂ * Real.exp (-a₁ * Φ₁) / (1 - Real.exp (-a₁ * Φ₁)) ≤ B 0)
    (hB1 : ((g₁ / a₂) * (B 0 + F₂) + 1) / (1 - Real.exp (-a₂ * Φ₁)) ≤ B 1)
    (hB2 : ((g₁ * g₂ / (a₂ * a₃)) * (B 0 + F₂) + (g₂ / a₃) * B 1 + 1) /
      (1 - Real.exp (-a₃ * Φ₁)) ≤ B 2)
    {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B i) (i : Fin 3) :
    0 ≤ firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ x i ∧
      firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ x i ≤ B i := by
  have hout : 0 ≤ linearOutput x := by rw [linearOutput_apply]; exact (hx 2).1
  obtain ⟨hΦ1, _⟩ := hc3.2.2.2.2.1 (linearOutput x) hout
  obtain ⟨hF1, hF2⟩ := hc3.2.2.2.2.2 (linearOutput x) hout
  have hΦ_pos : 0 < Φ (linearOutput x) := hc3.1.trans_le hΦ1
  have hF_pos : 0 < F (linearOutput x) := hc3.2.2.1.trans_le hF1
  refine ⟨firingMap_nonneg a₁ a₂ a₃ hg₁ hg₂ (fun j ↦ (hx j).1) hΦ_pos.le hF_pos.le i, ?_⟩
  let t : ℝ := Φ (linearOutput x)
  let lam : ℝ := F (linearOutput x)
  let A : Matrix (Fin 3) (Fin 3) ℝ := wienerMatrix a₁ a₂ a₃ g₁ g₂
  let E : Matrix (Fin 3) (Fin 3) ℝ := NormedSpace.exp (t • A)
  have hlt : E.IsLowerTriangular := isLowerTriangular_exp_smul_wienerMatrix a₁ a₂ a₃ g₁ g₂ t
  have hdiag := exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ t
  have h00 : E 0 0 = Real.exp (-a₁ * t) := hdiag.1
  have h11 : E 1 1 = Real.exp (-a₂ * t) := hdiag.2.1
  have h22 : E 2 2 = Real.exp (-a₃ * t) := hdiag.2.2
  have hsub := exp_smul_wienerMatrix_subdiag_le ha₁ ha₂ ha₃ hg₁ hg₂ hΦ_pos.le
  have h10_le : E 1 0 ≤ g₁ / a₂ := hsub.1
  have h21_le : E 2 1 ≤ g₂ / a₃ := hsub.2.1
  have h20_le : E 2 0 ≤ g₁ * g₂ / (a₂ * a₃) := hsub.2.2
  have he1 := one_sub_exp_neg_mul_pos ha₁ hc3.1
  have he2 := one_sub_exp_neg_mul_pos ha₂ hc3.1
  have he3 := one_sub_exp_neg_mul_pos ha₃ hc3.1
  have hexp1_le : Real.exp (-a₁ * t) ≤ Real.exp (-a₁ * Φ₁) :=
    Real.exp_le_exp.mpr (by nlinarith [show t = Φ (linearOutput x) from rfl])
  have hexp2_le : Real.exp (-a₂ * t) ≤ Real.exp (-a₂ * Φ₁) :=
    Real.exp_le_exp.mpr (by nlinarith [show t = Φ (linearOutput x) from rfl])
  have hexp3_le : Real.exp (-a₃ * t) ≤ Real.exp (-a₃ * Φ₁) :=
    Real.exp_le_exp.mpr (by nlinarith [show t = Φ (linearOutput x) from rfl])
  have hv0 : 0 ≤ x 0 + lam ∧ x 0 + lam ≤ B 0 + F₂ :=
    ⟨add_nonneg (hx 0).1 hF_pos.le, add_le_add (hx 0).2 hF2⟩
  match i with
  | 0 =>
    have hrow0 : firingMap A F Φ x 0 = Real.exp (-a₁ * t) * (x 0 + lam) := by
      have h01 : E 0 1 = 0 := hlt (by decide : (0 : Fin 3) < 1)
      have h02 : E 0 2 = 0 := hlt (by decide : (0 : Fin 3) < 2)
      rw [firingMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change E 0 0 * (x 0 + lam * 1) + E 0 1 * (x 1 + lam * 0) + E 0 2 * (x 2 + lam * 0) = _
      rw [h00, h01, h02]
      ring
    change firingMap A F Φ x 0 ≤ B 0
    rw [hrow0]
    have hmul : Real.exp (-a₁ * t) * (x 0 + lam) ≤ Real.exp (-a₁ * Φ₁) * (B 0 + F₂) :=
      mul_le_mul hexp1_le hv0.2 hv0.1 (Real.exp_pos _).le
    rw [div_le_iff₀ he1] at hB0
    linarith
  | 1 =>
    have hrow1 : firingMap A F Φ x 1 = E 1 0 * (x 0 + lam) + Real.exp (-a₂ * t) * x 1 := by
      have h12 : E 1 2 = 0 := hlt (by decide : (1 : Fin 3) < 2)
      rw [firingMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change E 1 0 * (x 0 + lam * 1) + E 1 1 * (x 1 + lam * 0) + E 1 2 * (x 2 + lam * 0) = _
      rw [h11, h12]
      ring
    change firingMap A F Φ x 1 ≤ B 1
    rw [hrow1]
    have hm10 : E 1 0 * (x 0 + lam) ≤ (g₁ / a₂) * (B 0 + F₂) :=
      mul_le_mul h10_le hv0.2 hv0.1 (by positivity)
    have hm11 : Real.exp (-a₂ * t) * x 1 ≤ Real.exp (-a₂ * Φ₁) * B 1 :=
      mul_le_mul hexp2_le (hx 1).2 (hx 1).1 (Real.exp_pos _).le
    rw [div_le_iff₀ he2] at hB1
    linarith
  | 2 =>
    have hrow2 : firingMap A F Φ x 2 =
        E 2 0 * (x 0 + lam) + E 2 1 * x 1 + Real.exp (-a₃ * t) * x 2 := by
      rw [firingMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change E 2 0 * (x 0 + lam * 1) + E 2 1 * (x 1 + lam * 0) + E 2 2 * (x 2 + lam * 0) = _
      rw [h22]
      ring
    change firingMap A F Φ x 2 ≤ B 2
    rw [hrow2]
    have hm20 : E 2 0 * (x 0 + lam) ≤ (g₁ * g₂ / (a₂ * a₃)) * (B 0 + F₂) :=
      mul_le_mul h20_le hv0.2 hv0.1 (by positivity)
    have hm21 : E 2 1 * x 1 ≤ (g₂ / a₃) * B 1 :=
      mul_le_mul h21_le (hx 1).2 (hx 1).1 (by positivity)
    have hm22 : Real.exp (-a₃ * t) * x 2 ≤ Real.exp (-a₃ * Φ₁) * B 2 :=
      mul_le_mul hexp3_le (hx 2).2 (hx 2).1 (Real.exp_pos _).le
    rw [div_le_iff₀ he3] at hB2
    linarith

/-- **Existence of an invariant box**: when `0 < a₁, a₂, a₃`, `0 ≤ g₁, g₂`, and `(F, Φ)`
satisfies `IsBoundedPositiveModulation`, there exist positive upper bounds `B 0, B 1, B 2 > 0`
defining a
forward-invariant rectangular box `[0, B 0] × [0, B 1] × [0, B 2]` for `firingMap`. -/
theorem exists_invariant_box_firingMap {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂) :
    ∃ B : Fin 3 → ℝ, (∀ i, 0 < B i) ∧
      ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ B i) →
        ∀ i, 0 ≤ firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ x i ∧
          firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ x i ≤ B i := by
  have he1 := one_sub_exp_neg_mul_pos ha₁ hc3.1
  have he2 := one_sub_exp_neg_mul_pos ha₂ hc3.1
  have he3 := one_sub_exp_neg_mul_pos ha₃ hc3.1
  let b0 : ℝ := F₂ * Real.exp (-a₁ * Φ₁) / (1 - Real.exp (-a₁ * Φ₁))
  let b1 : ℝ := ((g₁ / a₂) * (b0 + F₂) + 1) / (1 - Real.exp (-a₂ * Φ₁))
  let b2 : ℝ := ((g₁ * g₂ / (a₂ * a₃)) * (b0 + F₂) + (g₂ / a₃) * b1 + 1) /
    (1 - Real.exp (-a₃ * Φ₁))
  have hb0 : 0 < b0 := div_pos (mul_pos (hc3.2.2.1.trans_le hc3.2.2.2.1) (Real.exp_pos _)) he1
  have hb1 : 0 < b1 := by
    have : 0 ≤ (g₁ / a₂) * (b0 + F₂) := by have := hc3.2.2.1.trans_le hc3.2.2.2.1; positivity
    exact div_pos (by linarith) he2
  have hb2 : 0 < b2 := by
    have hF2 : 0 < F₂ := hc3.2.2.1.trans_le hc3.2.2.2.1
    have : 0 ≤ (g₁ * g₂ / (a₂ * a₃)) * (b0 + F₂) + (g₂ / a₃) * b1 := by positivity
    exact div_pos (by linarith) he3
  refine ⟨![b0, b1, b2], ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hb0, hb1, hb2]
  · intro x hx i
    exact invariant_box_step (B := ![b0, b1, b2]) ha₁ ha₂ ha₃ hg₁ hg₂ hc3 le_rfl le_rfl le_rfl hx i

/-- **Uniform orbit boundedness**: under bounded positive modulation, every discrete orbit
`(firingMap ...)^[n] X₀`
starting from a coordinatewise nonnegative initial state `X₀` remains uniformly bounded across all
`n : ℕ`. -/
theorem uniform_bound_iterate_firingMap {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    {X₀ : Fin 3 → ℝ} (hX₀ : ∀ i, 0 ≤ X₀ i) :
    ∃ B : Fin 3 → ℝ, (∀ i, 0 < B i) ∧
      ∀ n : ℕ, ∀ i : Fin 3,
        0 ≤ ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀) i ∧
          ((firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ)^[n] X₀) i ≤ B i := by
  have he1 := one_sub_exp_neg_mul_pos ha₁ hc3.1
  have he2 := one_sub_exp_neg_mul_pos ha₂ hc3.1
  have he3 := one_sub_exp_neg_mul_pos ha₃ hc3.1
  let b0 : ℝ := max (F₂ * Real.exp (-a₁ * Φ₁) / (1 - Real.exp (-a₁ * Φ₁))) (X₀ 0)
  let b1 : ℝ := max (((g₁ / a₂) * (b0 + F₂) + 1) / (1 - Real.exp (-a₂ * Φ₁))) (X₀ 1)
  let b2 : ℝ := max (((g₁ * g₂ / (a₂ * a₃)) * (b0 + F₂) + (g₂ / a₃) * b1 + 1) /
    (1 - Real.exp (-a₃ * Φ₁))) (X₀ 2)
  have hb0 : 0 < b0 := lt_of_lt_of_le
    (div_pos (mul_pos (hc3.2.2.1.trans_le hc3.2.2.2.1) (Real.exp_pos _)) he1) (le_max_left _ _)
  have hb1 : 0 < b1 := by
    have hF2 : 0 < F₂ := hc3.2.2.1.trans_le hc3.2.2.2.1
    have : 0 ≤ (g₁ / a₂) * (b0 + F₂) := by positivity
    exact lt_of_lt_of_le (div_pos (by linarith) he2) (le_max_left _ _)
  have hb2 : 0 < b2 := by
    have hF2 : 0 < F₂ := hc3.2.2.1.trans_le hc3.2.2.2.1
    have : 0 ≤ (g₁ * g₂ / (a₂ * a₃)) * (b0 + F₂) + (g₂ / a₃) * b1 := by positivity
    exact lt_of_lt_of_le (div_pos (by linarith) he3) (le_max_left _ _)
  refine ⟨![b0, b1, b2], ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hb0, hb1, hb2]
  · intro n
    induction n with
    | zero =>
      intro i
      refine ⟨hX₀ i, ?_⟩
      match i with
      | 0 => exact le_max_right _ _
      | 1 => exact le_max_right _ _
      | 2 => exact le_max_right _ _
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact invariant_box_step (B := ![b0, b1, b2]) ha₁ ha₂ ha₃ hg₁ hg₂ hc3
        (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) ih i

/-- **Uniform continuous-time hybrid trajectory boundedness**: under bounded positive modulation,
for every nonnegative
initial pre-firing state `X₀`, there exist positive bounds `M 0, M 1, M 2 > 0` bounding
`hybridTrajectory ... n t i` uniformly for all `n : ℕ` and all `t ≥ firingTimes ... n`. -/
theorem uniform_bound_hybridTrajectory {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    {X₀ : Fin 3 → ℝ} (hX₀ : ∀ i, 0 ≤ X₀ i) (t₀ : ℝ) :
    ∃ M : Fin 3 → ℝ, (∀ i, 0 < M i) ∧
      ∀ n : ℕ, ∀ t ≥ firingTimes (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X₀ t₀ n, ∀ i : Fin 3,
        0 ≤ hybridTrajectory (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X₀ t₀ n t i ∧
          hybridTrajectory (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X₀ t₀ n t i ≤ M i := by
  obtain ⟨B, hB_pos, hB⟩ := uniform_bound_iterate_firingMap ha₁ ha₂ ha₃ hg₁ hg₂ hc3 hX₀
  let m0 : ℝ := B 0 + F₂
  let m1 : ℝ := (g₁ / a₂) * (B 0 + F₂) + B 1 + 1
  let m2 : ℝ := (g₁ * g₂ / (a₂ * a₃)) * (B 0 + F₂) + (g₂ / a₃) * B 1 + B 2 + 1
  have hF2 : 0 < F₂ := hc3.2.2.1.trans_le hc3.2.2.2.1
  have hB0_pos : 0 < B 0 := hB_pos 0
  have hB1_pos : 0 < B 1 := hB_pos 1
  have hB2_pos : 0 < B 2 := hB_pos 2
  have hm0 : 0 < m0 := add_pos hB0_pos hF2
  have hm1 : 0 < m1 := by
    have : 0 ≤ (g₁ / a₂) * (B 0 + F₂) := by positivity
    dsimp [m1]; linarith
  have hm2 : 0 < m2 := by
    have : 0 ≤ (g₁ * g₂ / (a₂ * a₃)) * (B 0 + F₂) + (g₂ / a₃) * B 1 := by positivity
    dsimp [m2]; linarith
  refine ⟨![m0, m1, m2], ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hm0, hm1, hm2]
  · intro n t ht i
    let A : Matrix (Fin 3) (Fin 3) ℝ := wienerMatrix a₁ a₂ a₃ g₁ g₂
    let Xn : Fin 3 → ℝ := (firingMap A F Φ)^[n] X₀
    have hout : 0 ≤ linearOutput Xn := by rw [linearOutput_apply]; exact (hB n 2).1
    have hFn : 0 ≤ F (linearOutput Xn) ∧ F (linearOutput Xn) ≤ F₂ :=
      ⟨(hc3.pos_of_nonneg hout).2.le, (hc3.2.2.2.2.2 _ hout).2⟩
    have hv : ∀ j : Fin 3, 0 ≤ (Xn + F (linearOutput Xn) • inputVec) j := by
      intro j
      match j with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, inputVec_zero, smul_eq_mul, mul_one]
        exact add_nonneg (hB n 0).1 hFn.1
      | 1 =>
        simp only [Pi.add_apply, Pi.smul_apply, inputVec_one, smul_eq_mul, mul_zero, add_zero]
        exact (hB n 1).1
      | 2 =>
        simp only [Pi.add_apply, Pi.smul_apply, inputVec_two, smul_eq_mul, mul_zero, add_zero]
        exact (hB n 2).1
    refine ⟨wienerTrajectory_nonneg a₁ a₂ a₃ hg₁ hg₂ ht hv i, ?_⟩
    let τ : ℝ := t - firingTimes A F Φ X₀ t₀ n
    have hτ : 0 ≤ τ := sub_nonneg.mpr ht
    let E : Matrix (Fin 3) (Fin 3) ℝ := NormedSpace.exp (τ • A)
    have hlt : E.IsLowerTriangular := isLowerTriangular_exp_smul_wienerMatrix a₁ a₂ a₃ g₁ g₂ τ
    have hdiag := exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ τ
    have h00 : E 0 0 = Real.exp (-a₁ * τ) := hdiag.1
    have h11 : E 1 1 = Real.exp (-a₂ * τ) := hdiag.2.1
    have h22 : E 2 2 = Real.exp (-a₃ * τ) := hdiag.2.2
    have hsub := exp_smul_wienerMatrix_subdiag_le ha₁ ha₂ ha₃ hg₁ hg₂ hτ
    have h10_le : E 1 0 ≤ g₁ / a₂ := hsub.1
    have h21_le : E 2 1 ≤ g₂ / a₃ := hsub.2.1
    have h20_le : E 2 0 ≤ g₁ * g₂ / (a₂ * a₃) := hsub.2.2
    have hexp1 : Real.exp (-a₁ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : Real.exp (-a₂ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp3 : Real.exp (-a₃ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hv0 : 0 ≤ Xn 0 + F (linearOutput Xn) ∧ Xn 0 + F (linearOutput Xn) ≤ B 0 + F₂ :=
      ⟨add_nonneg (hB n 0).1 hFn.1, add_le_add (hB n 0).2 hFn.2⟩
    match i with
    | 0 =>
      have hrow0 : hybridTrajectory A F Φ X₀ t₀ n t 0 =
          Real.exp (-a₁ * τ) * (Xn 0 + F (linearOutput Xn)) := by
        have h01 : E 0 1 = 0 := hlt (by decide : (0 : Fin 3) < 1)
        have h02 : E 0 2 = 0 := hlt (by decide : (0 : Fin 3) < 2)
        rw [hybridTrajectory_def, wienerTrajectory_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        change E 0 0 * (Xn 0 + F (linearOutput Xn) * 1) +
          E 0 1 * (Xn 1 + F (linearOutput Xn) * 0) +
          E 0 2 * (Xn 2 + F (linearOutput Xn) * 0) = _
        rw [h00, h01, h02]
        ring
      change hybridTrajectory A F Φ X₀ t₀ n t 0 ≤ m0
      rw [hrow0]
      have : Real.exp (-a₁ * τ) * (Xn 0 + F (linearOutput Xn)) ≤ 1 * (B 0 + F₂) :=
        mul_le_mul hexp1 hv0.2 hv0.1 zero_le_one
      dsimp only [m0]
      linarith
    | 1 =>
      have hrow1 : hybridTrajectory A F Φ X₀ t₀ n t 1 =
          E 1 0 * (Xn 0 + F (linearOutput Xn)) + Real.exp (-a₂ * τ) * Xn 1 := by
        have h12 : E 1 2 = 0 := hlt (by decide : (1 : Fin 3) < 2)
        rw [hybridTrajectory_def, wienerTrajectory_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        change E 1 0 * (Xn 0 + F (linearOutput Xn) * 1) +
          E 1 1 * (Xn 1 + F (linearOutput Xn) * 0) +
          E 1 2 * (Xn 2 + F (linearOutput Xn) * 0) = _
        rw [h11, h12]
        ring
      change hybridTrajectory A F Φ X₀ t₀ n t 1 ≤ m1
      rw [hrow1]
      have hm10 : E 1 0 * (Xn 0 + F (linearOutput Xn)) ≤ (g₁ / a₂) * (B 0 + F₂) :=
        mul_le_mul h10_le hv0.2 hv0.1 (by positivity)
      have hm11 : Real.exp (-a₂ * τ) * Xn 1 ≤ 1 * B 1 :=
        mul_le_mul hexp2 (hB n 1).2 (hB n 1).1 zero_le_one
      dsimp only [m1]
      linarith
    | 2 =>
      have hrow2 : hybridTrajectory A F Φ X₀ t₀ n t 2 =
          E 2 0 * (Xn 0 + F (linearOutput Xn)) + E 2 1 * Xn 1 +
            Real.exp (-a₃ * τ) * Xn 2 := by
        rw [hybridTrajectory_def, wienerTrajectory_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        change E 2 0 * (Xn 0 + F (linearOutput Xn) * 1) +
          E 2 1 * (Xn 1 + F (linearOutput Xn) * 0) +
          E 2 2 * (Xn 2 + F (linearOutput Xn) * 0) = _
        rw [h22]
        ring
      change hybridTrajectory A F Φ X₀ t₀ n t 2 ≤ m2
      rw [hrow2]
      have hm20 : E 2 0 * (Xn 0 + F (linearOutput Xn)) ≤
          (g₁ * g₂ / (a₂ * a₃)) * (B 0 + F₂) :=
        mul_le_mul h20_le hv0.2 hv0.1 (by positivity)
      have hm21 : E 2 1 * Xn 1 ≤ (g₂ / a₃) * B 1 :=
        mul_le_mul h21_le (hB n 1).2 (hB n 1).1 (by positivity)
      have hm22 : Real.exp (-a₃ * τ) * Xn 2 ≤ 1 * B 2 :=
        mul_le_mul hexp3 (hB n 2).2 (hB n 2).1 zero_le_one
      dsimp only [m2]
      linarith

/-- **Absence of equilibria**: under bounded positive modulation, `0` is not a fixed point of
`firingMap`, and any
nonnegative fixed point `X = firingMap ... X` satisfies `X ≠ 0` and `A *ᵥ X ≠ 0`. -/
theorem no_equilibrium_firingMap {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂) :
    firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ 0 ≠ 0 ∧
      ∀ X : Fin 3 → ℝ, (∀ i, 0 ≤ X i) →
        firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X →
          X ≠ 0 ∧ wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ X ≠ 0 := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  have hzero_ne : firingMap A F Φ 0 ≠ 0 := by
    intro h0
    have hcoord0 : firingMap A F Φ 0 0 = 0 := congrFun h0 0
    have hlt := isLowerTriangular_exp_smul_wienerMatrix a₁ a₂ a₃ g₁ g₂ (Φ 0)
    have h01 : NormedSpace.exp (Φ 0 • A) 0 1 = 0 := hlt (by decide : (0 : Fin 3) < 1)
    have h02 : NormedSpace.exp (Φ 0 • A) 0 2 = 0 := hlt (by decide : (0 : Fin 3) < 2)
    have hdiag0 := (exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ (Φ 0)).1
    have hF0 : 0 < F 0 := (hc3.pos_of_nonneg le_rfl).2
    have hpos0 : 0 < firingMap A F Φ 0 0 := by
      have : firingMap A F Φ 0 0 = Real.exp (-a₁ * Φ 0) * F 0 := by
        simp [firingMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h02, hdiag0, A]
      rw [this]
      exact mul_pos (Real.exp_pos _) hF0
    linarith
  refine ⟨hzero_ne, fun X _ hfix ↦ ?_⟩
  have hX_ne : X ≠ 0 := by
    rintro rfl
    exact hzero_ne hfix
  refine ⟨hX_ne, fun hAX ↦ hX_ne ?_⟩
  have hunit : IsUnit A := isUnit_wienerMatrix ha₁ ha₂ ha₃ g₁ g₂
  have hmul : A⁻¹ *ᵥ (A *ᵥ X) = A⁻¹ *ᵥ 0 := congrArg (A⁻¹ *ᵥ ·) hAX
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hmul

/-- **Absence of constant continuous solutions**: under bounded positive modulation, no nonnegative
vector `X` can remain
constant across an impulsive bolus jump and inter-firing continuous evolution. -/
theorem no_continuous_equilibrium (a₁ a₂ a₃ g₁ g₂ : ℝ) {F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    (t₀ : ℝ) {X : Fin 3 → ℝ} (hX : ∀ i, 0 ≤ X i) :
    ¬ ∀ t : ℝ,
      wienerTrajectory (wienerMatrix a₁ a₂ a₃ g₁ g₂) t₀
        (X + F (linearOutput X) • inputVec) t = X := by
  intro hconst
  have hat0 := congrFun (hconst t₀) 0
  simp only [wienerTrajectory_self, Pi.add_apply, Pi.smul_apply, inputVec_zero, smul_eq_mul,
    mul_one, add_eq_left] at hat0
  have hout : 0 ≤ linearOutput X := by rw [linearOutput_apply]; exact hX 2
  have hF_pos : 0 < F (linearOutput X) := (hc3.pos_of_nonneg hout).2
  linarith

end Papers.arxiv_2502_19878
