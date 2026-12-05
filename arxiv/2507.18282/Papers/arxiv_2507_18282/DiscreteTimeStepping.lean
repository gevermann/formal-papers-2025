module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Ngan Le, Donald W. Schwendeman, "EigenWave: An Optimal O(N) Method for Computing
   Eigenvalues and Eigenvectors by Time-Filtering the Wave Equation", arXiv:2507.18282,
   https://arxiv.org/abs/2507.18282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineFilter
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Discrete Time-Stepping, Discrete WaveHoltz Filter, and Adjusted Target Frequency

This module formalizes the discrete time-stepping analysis of the EigenWave algorithm under
standard Lean axioms: divided difference operators in time, the explicit and implicit three-level
time-stepping schemes, exact modal solutions and stability/instability thresholds, the discrete
WaveHoltz filter and EigenWave spectral theorem, the adjusted target frequency restoring the peak
at `λ = ω` for `N_ITS ≥ 5`, convergence to the continuous filter, and a concrete instantiation on
the one-dimensional finite-difference Dirichlet Laplacian.

## Source correspondence

Corresponds to Section 4 (`tex/discreteApproximations.tex`) and Appendix A
(`tex/discreteAnalysis.tex`) of `arXiv:2507.18282`.
-/

@[expose] public section

namespace Papers.arxiv_2507_18282

open Filter Matrix Real Set
open scoped Topology

private lemma cos_add_sub_two_mul (θ : ℝ) (n : ℤ) :
    Real.cos (((n : ℝ) + 1) * θ) + Real.cos (((n : ℝ) - 1) * θ) =
      2 * Real.cos θ * Real.cos ((n : ℝ) * θ) := by
  rw [add_mul, one_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]; ring

private lemma cos_step_recurrence (θ : ℝ) (m : ℕ) :
    Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
      2 * Real.cos θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ) - Real.cos ((m : ℝ) * θ) := by
  have h1 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have h2 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

/-! ### 1. Divided Difference Operators in Time -/

section DividedDifferences

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Forward divided difference operator in time with step `dt`. -/
noncomputable def diffPlusTime (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  dt⁻¹ • (W (n + 1) - W n)

/-- Backward divided difference operator in time with step `dt`. -/
noncomputable def diffMinusTime (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  dt⁻¹ • (W n - W (n - 1))

/-- Centered first-order divided difference operator in time with step `dt`. -/
noncomputable def diffCenterTime (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  (2 * dt)⁻¹ • (W (n + 1) - W (n - 1))

/-- Centered second-order divided difference operator in time with step `dt`. -/
noncomputable def diffSecondTime (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  (dt ^ 2)⁻¹ • (W (n + 1) - (2 : ℝ) • W n + W (n - 1))

/-- Definitional unfolding of `diffPlusTime`. -/
theorem diffPlusTime_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    diffPlusTime dt W n = dt⁻¹ • (W (n + 1) - W n) := rfl

/-- Definitional unfolding of `diffMinusTime`. -/
theorem diffMinusTime_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    diffMinusTime dt W n = dt⁻¹ • (W n - W (n - 1)) := rfl

/-- Definitional unfolding of `diffCenterTime`. -/
theorem diffCenterTime_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    diffCenterTime dt W n = (2 * dt)⁻¹ • (W (n + 1) - W (n - 1)) := rfl

/-- Definitional unfolding of `diffSecondTime`. -/
theorem diffSecondTime_def (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    diffSecondTime dt W n = (dt ^ 2)⁻¹ • (W (n + 1) - (2 : ℝ) • W n + W (n - 1)) := rfl

/-- Composition of forward and backward time differences equals the second time difference. -/
theorem diffPlusTime_diffMinusTime_eq_diffSecondTime (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    diffPlusTime dt (diffMinusTime dt W) n = diffSecondTime dt W n := by
  simp only [diffPlusTime_def, diffMinusTime_def, diffSecondTime_def, add_sub_cancel_right]
  rw [← smul_sub, smul_smul, ← mul_inv, ← sq]
  congr 1; rw [two_smul]; abel

/-- For nonzero `dt`, vanishing centered time difference at `0` means `W 1 = W (-1)`. -/
theorem diffCenterTime_zero_eq_zero_iff {dt : ℝ} (hdt : dt ≠ 0) (W : ℤ → V) :
    diffCenterTime dt W 0 = 0 ↔ W 1 = W (-1) := by
  simp only [diffCenterTime_def, zero_add, zero_sub, smul_eq_zero, inv_eq_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, hdt, or_self, false_or, sub_eq_zero]

/-- The second time difference commutes with scaling by a fixed vector. -/
theorem diffSecondTime_smul (dt : ℝ) (c : ℤ → ℝ) (Φ : V) (n : ℤ) :
    diffSecondTime dt (fun k ↦ c k • Φ) n = diffSecondTime dt c n • Φ := by
  simp only [diffSecondTime_def, smul_eq_mul]
  rw [smul_smul, ← sub_smul, ← add_smul, smul_smul]

end DividedDifferences

/-! ### 2. Explicit Three-Level Scheme -/

section ExplicitScheme

/-- Explicit three-level time-stepping recurrence for the semi-discrete wave equation. -/
noncomputable def explicitWaveStep {I : Type*} [Fintype I] (L : Matrix I I ℝ) (dt : ℝ)
    (V : I → ℝ) : ℕ → (I → ℝ)
  | 0 => V
  | 1 => V + (dt ^ 2 / 2) • (L *ᵥ V)
  | n + 2 => (2 : ℝ) • explicitWaveStep L dt V (n + 1) - explicitWaveStep L dt V n +
      dt ^ 2 • (L *ᵥ explicitWaveStep L dt V (n + 1))

/-- Matrix form of the explicit three-level wave propagator at time level `n`. -/
noncomputable def explicitWaveStepMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (dt : ℝ) : ℕ → Matrix I I ℝ
  | 0 => 1
  | 1 => 1 + (dt ^ 2 / 2) • L
  | n + 2 => (2 : ℝ) • explicitWaveStepMatrix L dt (n + 1) - explicitWaveStepMatrix L dt n +
      dt ^ 2 • (L * explicitWaveStepMatrix L dt (n + 1))

/-- The explicit propagator matrix acts on initial data `V` as `explicitWaveStep`. -/
theorem explicitWaveStepMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (dt : ℝ) (V : I → ℝ) :
    ∀ n : ℕ, explicitWaveStepMatrix L dt n *ᵥ V = explicitWaveStep L dt V n
  | 0 => by simp [explicitWaveStepMatrix, explicitWaveStep]
  | 1 => by simp [explicitWaveStepMatrix, explicitWaveStep, add_mulVec, Matrix.smul_mulVec]
  | n + 2 => by
    simp only [explicitWaveStepMatrix, explicitWaveStep, add_mulVec, sub_mulVec,
      Matrix.smul_mulVec, ← mulVec_mulVec]
    rw [explicitWaveStepMatrix_mulVec L dt V (n + 1), explicitWaveStepMatrix_mulVec L dt V n]

/-- First-step formula derived from the explicit three-level scheme and initial conditions. -/
theorem explicitScheme_first_step {I : Type*} [Fintype I] {L : Matrix I I ℝ} {dt : ℝ}
    (hdt : dt ≠ 0) {V : I → ℝ} {W : ℤ → (I → ℝ)}
    (h0 : W 0 = V) (hvel : diffCenterTime dt W 0 = 0)
    (hstep0 : diffPlusTime dt (diffMinusTime dt W) 0 = L *ᵥ W 0) :
    W 1 = V + (dt ^ 2 / 2) • (L *ᵥ V) := by
  have hsym : W 1 = W (-1) := (diffCenterTime_zero_eq_zero_iff hdt W).mp hvel
  rw [diffPlusTime_diffMinusTime_eq_diffSecondTime, diffSecondTime_def] at hstep0
  have hmul : W 1 - (2 : ℝ) • W 0 + W (-1) = dt ^ 2 • (L *ᵥ W 0) := by
    have h := congrArg (dt ^ 2 • ·) hstep0
    rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hdt), one_smul] at h
  rw [← hsym, h0] at hmul
  ext i; have hi := congrFun hmul i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- Any solution of the explicit three-level scheme coincides with `explicitWaveStep`. -/
theorem eq_explicitWaveStep_of_explicitScheme {I : Type*} [Fintype I] {L : Matrix I I ℝ} {dt : ℝ}
    (hdt : dt ≠ 0) {V : I → ℝ} {W : ℤ → (I → ℝ)}
    (h0 : W 0 = V) (hvel : diffCenterTime dt W 0 = 0)
    (hstep : ∀ n : ℕ, diffPlusTime dt (diffMinusTime dt W) n = L *ᵥ W n) :
    ∀ n : ℕ, W n = explicitWaveStep L dt V n
  | 0 => h0
  | 1 => by rw [Nat.cast_one]; exact explicitScheme_first_step hdt h0 hvel (hstep 0)
  | n + 2 => by
    have hsn := hstep (n + 1)
    rw [diffPlusTime_diffMinusTime_eq_diffSecondTime, diffSecondTime_def] at hsn
    have hmul : W ((n + 2 : ℕ) : ℤ) - (2 : ℝ) • W (n + 1 : ℕ) + W (n : ℕ) =
        dt ^ 2 • (L *ᵥ W (n + 1 : ℕ)) := by
      have h := congrArg (dt ^ 2 • ·) hsn
      simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hdt), one_smul] at h
      rwa [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
        show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega] at h
    rw [explicitWaveStep, ← eq_explicitWaveStep_of_explicitScheme hdt h0 hvel hstep (n + 1),
      ← eq_explicitWaveStep_of_explicitScheme hdt h0 hvel hstep n]
    ext i; have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- The even-in-time extension of `explicitWaveStep` solves the explicit three-level scheme. -/
theorem explicitWaveStep_satisfies_explicitScheme {I : Type*} [Fintype I] (L : Matrix I I ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (V : I → ℝ) :
    let W : ℤ → (I → ℝ) := fun k ↦ explicitWaveStep L dt V k.natAbs
    W 0 = V ∧ diffCenterTime dt W 0 = 0 ∧
      ∀ n : ℕ, diffPlusTime dt (diffMinusTime dt W) n = L *ᵥ W n := by
  intro W
  refine ⟨rfl, (diffCenterTime_zero_eq_zero_iff hdt W).mpr rfl, fun n ↦ ?_⟩
  rw [diffPlusTime_diffMinusTime_eq_diffSecondTime, diffSecondTime_def]
  cases n with
  | zero =>
    change (dt ^ 2)⁻¹ • (explicitWaveStep L dt V 1 - (2 : ℝ) • explicitWaveStep L dt V 0 +
      explicitWaveStep L dt V 1) = L *ᵥ explicitWaveStep L dt V 0
    simp only [explicitWaveStep]; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  | succ m =>
    change (dt ^ 2)⁻¹ • (explicitWaveStep L dt V (((m + 1 : ℕ) : ℤ) + 1).natAbs -
      (2 : ℝ) • explicitWaveStep L dt V ((m + 1 : ℕ) : ℤ).natAbs +
      explicitWaveStep L dt V (((m + 1 : ℕ) : ℤ) - 1).natAbs) =
      L *ᵥ explicitWaveStep L dt V ((m + 1 : ℕ) : ℤ).natAbs
    rw [show (((m + 1 : ℕ) : ℤ) + 1).natAbs = m + 2 by omega,
      show (((m + 1 : ℕ) : ℤ) - 1).natAbs = m by omega, Int.natAbs_natCast, explicitWaveStep]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring

/-- Adjusted frequency for the explicit three-level wave scheme. -/
noncomputable def explicitAdjustedFreq (lam dt : ℝ) : ℝ :=
  (2 / dt) * Real.arcsin (lam * dt / 2)

/-- Definitional unfolding of `explicitAdjustedFreq`. -/
theorem explicitAdjustedFreq_def (lam dt : ℝ) :
    explicitAdjustedFreq lam dt = (2 / dt) * Real.arcsin (lam * dt / 2) := rfl

private lemma cos_explicitAdjustedFreq_mul_dt {lam dt : ℝ} (hdt : dt ≠ 0)
    (hcfl : |lam * dt| ≤ 2) :
    Real.cos (explicitAdjustedFreq lam dt * dt) = 1 - (lam * dt) ^ 2 / 2 := by
  have hmem : lam * dt / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(abs_le.mp hcfl).1], by linarith [(abs_le.mp hcfl).2]⟩
  rw [show explicitAdjustedFreq lam dt * dt = 2 * Real.arcsin (lam * dt / 2) by
      rw [explicitAdjustedFreq_def]; field_simp,
    Real.cos_two_mul', Real.sin_arcsin hmem.1 hmem.2]
  have hsq := Real.cos_sq_add_sin_sq (Real.arcsin (lam * dt / 2))
  rw [Real.sin_arcsin hmem.1 hmem.2] at hsq; linarith

/-- Under the CFL bound `|lam * dt| ≤ 2`, the adjusted cosine mode solves the scalar explicit
three-level difference equation. -/
theorem explicitAdjustedFreq_solves_scalar {lam dt : ℝ} (hdt : 0 < dt) (hcfl : |lam * dt| ≤ 2)
    (c : ℝ) :
    let w : ℤ → ℝ := fun n ↦ c * Real.cos (explicitAdjustedFreq lam dt * ((n : ℝ) * dt))
    w 0 = c ∧ w 1 = w (-1) ∧
      ∀ n : ℤ, diffPlusTime dt (diffMinusTime dt w) n = -(lam ^ 2) * w n := by
  intro w
  refine ⟨by simp [w], by simp [w], fun n ↦ ?_⟩
  rw [diffPlusTime_diffMinusTime_eq_diffSecondTime, diffSecondTime_def]
  set θ := explicitAdjustedFreq lam dt * dt
  have hcos := cos_explicitAdjustedFreq_mul_dt hdt.ne' hcfl
  have hw : ∀ k : ℤ, w k = c * Real.cos ((k : ℝ) * θ) := fun k ↦ by
    simp only [w, θ]; congr 2; ring
  rw [hw (n + 1), hw n, hw (n - 1), Int.cast_add, Int.cast_sub, Int.cast_one]
  have hcomb : c * Real.cos (((n : ℝ) + 1) * θ) - (2 : ℝ) • (c * Real.cos ((n : ℝ) * θ)) +
      c * Real.cos (((n : ℝ) - 1) * θ) = c * (2 * Real.cos θ - 2) * Real.cos ((n : ℝ) * θ) := by
    simp only [smul_eq_mul]; linarith [congrArg (c * ·) (cos_add_sub_two_mul θ n)]
  rw [hcomb, hcos, smul_eq_mul]; have hdt0 := hdt.ne'; field_simp; ring

/-- On an eigenvector `L *ᵥ Φ = -(lam^2) • Φ`, `explicitWaveStep` preserves the eigenvector with
exact cosine amplitude under the CFL bound `|lam * dt| ≤ 2`. -/
theorem explicitWaveStep_eigenvector {I : Type*} [Fintype I] {L : Matrix I I ℝ} {lam dt : ℝ}
    {Φ : I → ℝ} (hΦ : L *ᵥ Φ = -(lam ^ 2) • Φ) (hcfl : |lam * dt| ≤ 2) :
    ∀ n : ℕ, explicitWaveStep L dt Φ n =
      Real.cos (explicitAdjustedFreq lam dt * ((n : ℝ) * dt)) • Φ := by
  by_cases hdt : dt = 0
  · subst hdt
    intro n; induction n using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 | 1 => simp [explicitWaveStep]
      | m + 2 =>
        simp only [explicitWaveStep, ih (m + 1) (by omega), ih m (by omega), mul_zero,
          Real.cos_zero, one_smul, zero_pow two_ne_zero, zero_smul, add_zero]
        rw [two_smul, add_sub_cancel_right]
  · set θ := explicitAdjustedFreq lam dt * dt
    have hcos : Real.cos θ = 1 - (lam * dt) ^ 2 / 2 := cos_explicitAdjustedFreq_mul_dt hdt hcfl
    have hstep : ∀ n : ℕ, explicitWaveStep L dt Φ n = Real.cos ((n : ℝ) * θ) • Φ := fun n ↦ by
      induction n using Nat.strongRecOn with
      | ind k ih =>
        match k with
        | 0 => simp [explicitWaveStep]
        | 1 =>
          simp only [explicitWaveStep, hΦ, Nat.cast_one, one_mul, hcos]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        | m + 2 =>
          simp only [explicitWaveStep, ih (m + 1) (by omega), ih m (by omega), mulVec_smul, hΦ,
            cos_step_recurrence θ m, hcos]
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    intro n; rw [hstep n]; congr 2; simp only [θ]; ring

/-- CFL instability sharpness: when `lam * dt > 2`, the explicit characteristic polynomial has a
real root of modulus strictly greater than `1`, yielding exponential growth. -/
theorem explicitScheme_cfl_instability {lam dt : ℝ} (hgt : 2 < lam * dt) :
    ∃ κ : ℝ, κ ^ 2 - (2 - (lam * dt) ^ 2) * κ + 1 = 0 ∧ 1 < |κ| ∧
      Filter.Tendsto (fun n : ℕ ↦ |κ ^ n|) Filter.atTop Filter.atTop := by
  set s := (lam * dt) ^ 2
  have hs : 4 < s := by simp only [s]; nlinarith
  have hdisc : 0 < s * (s - 4) := by nlinarith
  set κ := ((2 - s) - Real.sqrt (s * (s - 4))) / 2
  have hκ_lt : κ < -1 := by simp only [κ]; linarith [Real.sqrt_pos.mpr hdisc]
  have habs : 1 < |κ| := by rw [abs_of_neg (by linarith)]; linarith
  refine ⟨κ, ?_, habs, by simpa [abs_pow] using tendsto_pow_atTop_atTop_of_one_lt habs⟩
  have hsq : Real.sqrt (s * (s - 4)) ^ 2 = s * (s - 4) := Real.sq_sqrt hdisc.le
  simp only [κ]; nlinarith

end ExplicitScheme

/-! ### 3. Implicit Trapezoidal Three-Level Scheme and Adjusted Frequency -/

section ImplicitScheme

/-- Implicit step matrix `I - (dt^2 / 2) L` for the trapezoidal three-level wave scheme. -/
noncomputable def implicitStepMatrix {I : Type*} [DecidableEq I] (L : Matrix I I ℝ) (dt : ℝ) :
    Matrix I I ℝ :=
  1 - (dt ^ 2 / 2) • L

/-- Definitional unfolding of `implicitStepMatrix`. -/
theorem implicitStepMatrix_def {I : Type*} [DecidableEq I] (L : Matrix I I ℝ) (dt : ℝ) :
    implicitStepMatrix L dt = 1 - (dt ^ 2 / 2) • L := rfl

/-- Action of `implicitStepMatrix L dt` on an eigenvector of `L`. -/
theorem implicitStepMatrix_mulVec_eigenvector {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} {lam : ℝ} {Φ : I → ℝ} (hΦ : L *ᵥ Φ = -(lam ^ 2) • Φ) (dt : ℝ) :
    implicitStepMatrix L dt *ᵥ Φ = (1 + lam ^ 2 * dt ^ 2 / 2) • Φ := by
  rw [implicitStepMatrix_def, sub_mulVec, one_mulVec, Matrix.smul_mulVec, hΦ]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- If `-L` is positive semidefinite, then `implicitStepMatrix L dt` is positive definite for
every time step `dt`. -/
theorem posDef_implicitStepMatrix {I : Type*} [DecidableEq I] {L : Matrix I I ℝ}
    (hL : (-L).PosSemidef) (dt : ℝ) :
    (implicitStepMatrix L dt).PosDef := by
  rw [show implicitStepMatrix L dt = 1 + (dt ^ 2 / 2) • (-L) by
    rw [implicitStepMatrix_def, smul_neg, sub_eq_add_neg]]
  exact Matrix.PosDef.one.add_posSemidef (hL.smul (by positivity))

/-- If `-L` is positive semidefinite, then `implicitStepMatrix L dt` is invertible for every
time step `dt`. -/
theorem isUnit_implicitStepMatrix {I : Type*} [Fintype I] [DecidableEq I] {L : Matrix I I ℝ}
    (hL : (-L).PosSemidef) (dt : ℝ) :
    IsUnit (implicitStepMatrix L dt) :=
  (posDef_implicitStepMatrix hL dt).isUnit

/-- Action of `(implicitStepMatrix L dt)⁻¹` on an eigenvector of `L`. -/
theorem implicitStepMatrix_inv_mulVec_eigenvector {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} {lam dt : ℝ} {Φ : I → ℝ}
    (hM : IsUnit (implicitStepMatrix L dt)) (hΦ : L *ᵥ Φ = -(lam ^ 2) • Φ) :
    (implicitStepMatrix L dt)⁻¹ *ᵥ Φ = (1 + lam ^ 2 * dt ^ 2 / 2)⁻¹ • Φ := by
  set M := implicitStepMatrix L dt
  set c := 1 + lam ^ 2 * dt ^ 2 / 2
  have hc : 0 < c := by positivity
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have h1 : c • (M⁻¹ *ᵥ Φ) = Φ := by
    rw [← mulVec_smul, ← implicitStepMatrix_mulVec_eigenvector hΦ dt, mulVec_mulVec, hinv,
      one_mulVec]
  calc
    M⁻¹ *ᵥ Φ = c⁻¹ • (c • (M⁻¹ *ᵥ Φ)) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    _ = c⁻¹ • Φ := by rw [h1]

/-- Implicit trapezoidal three-level time-stepping recurrence. -/
noncomputable def implicitWaveStep {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (dt : ℝ) (V : I → ℝ) : ℕ → (I → ℝ)
  | 0 => V
  | 1 => (implicitStepMatrix L dt)⁻¹ *ᵥ V
  | n + 2 => (2 : ℝ) • ((implicitStepMatrix L dt)⁻¹ *ᵥ implicitWaveStep L dt V (n + 1)) -
      implicitWaveStep L dt V n

/-- Matrix form of the implicit three-level wave propagator at time level `n`. -/
noncomputable def implicitWaveStepMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (dt : ℝ) : ℕ → Matrix I I ℝ
  | 0 => 1
  | 1 => (implicitStepMatrix L dt)⁻¹
  | n + 2 => (2 : ℝ) • ((implicitStepMatrix L dt)⁻¹ * implicitWaveStepMatrix L dt (n + 1)) -
      implicitWaveStepMatrix L dt n

/-- The implicit propagator matrix acts on initial data `V` as `implicitWaveStep`. -/
theorem implicitWaveStepMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (dt : ℝ) (V : I → ℝ) :
    ∀ n : ℕ, implicitWaveStepMatrix L dt n *ᵥ V = implicitWaveStep L dt V n
  | 0 => by simp [implicitWaveStepMatrix, implicitWaveStep]
  | 1 => rfl
  | n + 2 => by
    simp only [implicitWaveStepMatrix, implicitWaveStep, sub_mulVec, Matrix.smul_mulVec]
    rw [← mulVec_mulVec, implicitWaveStepMatrix_mulVec L dt V (n + 1),
      implicitWaveStepMatrix_mulVec L dt V n]

private lemma implicitScheme_step_iff {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} {dt : ℝ} (hdt : dt ≠ 0) (W : ℤ → (I → ℝ)) (n : ℤ) :
    diffPlusTime dt (diffMinusTime dt W) n = (1 / 2 : ℝ) • (L *ᵥ (W (n + 1) + W (n - 1))) ↔
      implicitStepMatrix L dt *ᵥ (W (n + 1) + W (n - 1)) = (2 : ℝ) • W n := by
  rw [diffPlusTime_diffMinusTime_eq_diffSecondTime, diffSecondTime_def, implicitStepMatrix_def,
    sub_mulVec, one_mulVec, Matrix.smul_mulVec]
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  constructor <;> intro h <;> ext i <;>
    (have hi := congrFun h i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at hi ⊢)
  · have := congrArg (dt ^ 2 * ·) hi; field_simp at this ⊢; linarith
  · field_simp; linarith

/-- First-step implicit linear system derived from the implicit scheme and initial conditions. -/
theorem implicitScheme_first_step {I : Type*} [Fintype I] [DecidableEq I] {L : Matrix I I ℝ}
    {dt : ℝ} (hdt : dt ≠ 0) {W : ℤ → (I → ℝ)}
    (hvel : diffCenterTime dt W 0 = 0)
    (hstep0 : diffPlusTime dt (diffMinusTime dt W) 0 =
      (1 / 2 : ℝ) • (L *ᵥ (W 1 + W (-1)))) :
    implicitStepMatrix L dt *ᵥ W 1 = W 0 := by
  have hsym : W 1 = W (-1) := (diffCenterTime_zero_eq_zero_iff hdt W).mp hvel
  have hM := (implicitScheme_step_iff hdt W 0).mp (by simpa using hstep0)
  rw [zero_add, zero_sub, ← hsym, ← two_smul ℝ (W 1), mulVec_smul] at hM
  ext i; have hi := congrFun hM i; simp only [Pi.smul_apply, smul_eq_mul] at hi; linarith

/-- Any solution of the implicit three-level scheme coincides with `implicitWaveStep` when the
implicit step matrix is invertible. -/
theorem eq_implicitWaveStep_of_implicitScheme {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} {dt : ℝ} (hdt : dt ≠ 0) (hM : IsUnit (implicitStepMatrix L dt))
    {V : I → ℝ} {W : ℤ → (I → ℝ)}
    (h0 : W 0 = V) (hvel : diffCenterTime dt W 0 = 0)
    (hstep : ∀ n : ℕ, diffPlusTime dt (diffMinusTime dt W) n =
      (1 / 2 : ℝ) • (L *ᵥ (W ((n : ℤ) + 1) + W ((n : ℤ) - 1)))) :
    ∀ n : ℕ, W n = implicitWaveStep L dt V n
  | 0 => h0
  | 1 => by
    have h1 := implicitScheme_first_step hdt hvel (by simpa using hstep 0)
    have hinv := Matrix.nonsing_inv_mul (implicitStepMatrix L dt)
      ((Matrix.isUnit_iff_isUnit_det _).mp hM)
    rw [h0] at h1
    rw [Nat.cast_one, implicitWaveStep, ← h1, mulVec_mulVec, hinv, one_mulVec]
  | n + 2 => by
    have hsn := (implicitScheme_step_iff hdt W (n + 1 : ℕ)).mp (hstep (n + 1))
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega] at hsn
    have hinv := Matrix.nonsing_inv_mul (implicitStepMatrix L dt)
      ((Matrix.isUnit_iff_isUnit_det _).mp hM)
    have hmul : W (n + 2 : ℕ) + W (n : ℕ) =
        (2 : ℝ) • ((implicitStepMatrix L dt)⁻¹ *ᵥ W (n + 1 : ℕ)) := by
      simpa [mulVec_mulVec, hinv, one_mulVec, mulVec_smul] using
        congrArg ((implicitStepMatrix L dt)⁻¹ *ᵥ ·) hsn
    rw [implicitWaveStep, ← eq_implicitWaveStep_of_implicitScheme hdt hM h0 hvel hstep (n + 1),
      ← eq_implicitWaveStep_of_implicitScheme hdt hM h0 hvel hstep n]
    ext i; have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- The even-in-time extension of `implicitWaveStep` solves the implicit three-level scheme. -/
theorem implicitWaveStep_satisfies_implicitScheme {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) {dt : ℝ} (hdt : dt ≠ 0) (hM : IsUnit (implicitStepMatrix L dt))
    (V : I → ℝ) :
    let W : ℤ → (I → ℝ) := fun k ↦ implicitWaveStep L dt V k.natAbs
    W 0 = V ∧ diffCenterTime dt W 0 = 0 ∧ implicitStepMatrix L dt *ᵥ W 1 = W 0 ∧
      ∀ n : ℕ, diffPlusTime dt (diffMinusTime dt W) n =
        (1 / 2 : ℝ) • (L *ᵥ (W ((n : ℤ) + 1) + W ((n : ℤ) - 1))) := by
  intro W
  have hmul_inv := Matrix.mul_nonsing_inv (implicitStepMatrix L dt)
    ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hstep1 : implicitStepMatrix L dt *ᵥ W 1 = W 0 := by
    change implicitStepMatrix L dt *ᵥ ((implicitStepMatrix L dt)⁻¹ *ᵥ V) = V
    rw [mulVec_mulVec, hmul_inv, one_mulVec]
  refine ⟨rfl, (diffCenterTime_zero_eq_zero_iff hdt W).mpr rfl, hstep1, fun n ↦ ?_⟩
  rw [implicitScheme_step_iff hdt W n]
  cases n with
  | zero =>
    change implicitStepMatrix L dt *ᵥ (W 1 + W (-1)) = (2 : ℝ) • W 0
    rw [show W (-1) = W 1 from rfl, ← two_smul ℝ (W 1), mulVec_smul, hstep1]
  | succ m =>
    change implicitStepMatrix L dt *ᵥ (implicitWaveStep L dt V (((m + 1 : ℕ) : ℤ) + 1).natAbs +
      implicitWaveStep L dt V (((m + 1 : ℕ) : ℤ) - 1).natAbs) =
      (2 : ℝ) • implicitWaveStep L dt V ((m + 1 : ℕ) : ℤ).natAbs
    rw [show (((m + 1 : ℕ) : ℤ) + 1).natAbs = m + 2 by omega,
      show (((m + 1 : ℕ) : ℤ) - 1).natAbs = m by omega, Int.natAbs_natCast, implicitWaveStep,
      sub_add_cancel, mulVec_smul, mulVec_mulVec, hmul_inv, one_mulVec]

/-- Adjusted frequency `Λ̃(λ, Δt)` for the implicit trapezoidal three-level wave scheme. -/
noncomputable def implicitAdjustedFreq (lam dt : ℝ) : ℝ :=
  (2 / dt) * Real.arcsin ((lam * dt / 2) / Real.sqrt (1 + (lam * dt) ^ 2 / 2))

/-- Definitional unfolding of `implicitAdjustedFreq`. -/
theorem implicitAdjustedFreq_def (lam dt : ℝ) :
    implicitAdjustedFreq lam dt =
      (2 / dt) * Real.arcsin ((lam * dt / 2) / Real.sqrt (1 + (lam * dt) ^ 2 / 2)) := rfl

private noncomputable def implicitAngleMap (x : ℝ) : ℝ :=
  Real.arcsin (x / Real.sqrt (1 + 2 * x ^ 2))

private lemma implicitAdjustedFreq_eq_angleMap (lam dt : ℝ) :
    implicitAdjustedFreq lam dt = (2 / dt) * implicitAngleMap (lam * dt / 2) := by
  rw [implicitAdjustedFreq_def, implicitAngleMap,
    show 1 + (lam * dt) ^ 2 / 2 = 1 + 2 * (lam * dt / 2) ^ 2 by ring]

private lemma abs_div_sqrt_one_add_two_sq_lt (x : ℝ) :
    |x / Real.sqrt (1 + 2 * x ^ 2)| < Real.sqrt 2 / 2 := by
  have hpos : 0 < 1 + 2 * x ^ 2 := by positivity
  have hsq_lt : |x / Real.sqrt (1 + 2 * x ^ 2)| ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
    rw [sq_abs, div_pow, Real.sq_sqrt hpos.le, div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), div_lt_div_iff₀ hpos (by positivity)]
    nlinarith
  nlinarith [abs_nonneg (x / Real.sqrt (1 + 2 * x ^ 2)), Real.sqrt_nonneg 2]

private lemma abs_div_sqrt_one_add_two_sq_lt_one (x : ℝ) :
    |x / Real.sqrt (1 + 2 * x ^ 2)| < 1 := by
  have h2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith [abs_div_sqrt_one_add_two_sq_lt x]

private lemma implicitAngleMap_lt_pi_div_four (x : ℝ) :
    implicitAngleMap x < Real.pi / 4 := by
  have hlt : x / Real.sqrt (1 + 2 * x ^ 2) < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]; exact (le_abs_self _).trans_lt (abs_div_sqrt_one_add_two_sq_lt x)
  calc
    implicitAngleMap x < Real.arcsin (Real.sin (Real.pi / 4)) :=
      Real.arcsin_lt_arcsin (abs_lt.mp (abs_div_sqrt_one_add_two_sq_lt_one x)).1.le hlt
        (Real.sin_le_one _)
    _ = Real.pi / 4 :=
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma hasDerivAt_implicitAngleMap (x : ℝ) :
    HasDerivAt implicitAngleMap (1 / ((1 + 2 * x ^ 2) * Real.sqrt (1 + x ^ 2))) x := by
  have hv_pos : 0 < 1 + 2 * x ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + 2 * x ^ 2) := Real.sqrt_pos.mpr hv_pos
  have hu1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t ^ 2) (4 * x) x := by
    simpa [mul_assoc, mul_left_comm, mul_comm, show (2 : ℝ) * 2 = 4 by norm_num] using
      ((hasDerivAt_pow 2 x).const_mul 2).const_add 1
  have hdiv := (hasDerivAt_id x).div (hu1.sqrt hv_pos.ne') hsq_pos.ne'
  have hlt1 := abs_lt.mp (abs_div_sqrt_one_add_two_sq_lt_one x)
  have hcomp := (Real.hasDerivAt_arcsin hlt1.1.ne' hlt1.2.ne).comp x hdiv
  have h1sub : Real.sqrt (1 - (x / Real.sqrt (1 + 2 * x ^ 2)) ^ 2) =
      Real.sqrt (1 + x ^ 2) / Real.sqrt (1 + 2 * x ^ 2) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ 1 + x ^ 2), div_pow, Real.sq_sqrt hv_pos.le]
    congr 1; field_simp; ring
  refine hcomp.congr_deriv ?_
  rw [h1sub, Real.sq_sqrt hv_pos.le]
  have h1x : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : Real.sqrt (1 + 2 * x ^ 2) ^ 2 = 1 + 2 * x ^ 2 := Real.sq_sqrt hv_pos.le
  simp only [id_eq]
  field_simp
  rw [mul_comm (x ^ 2) 2, hsq2]; ring

/-- Exact cosine identity for the implicit adjusted frequency. -/
theorem cos_implicitAdjustedFreq_mul_dt (lam : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    Real.cos (implicitAdjustedFreq lam dt * dt) = (1 + (lam * dt) ^ 2 / 2)⁻¹ := by
  set x := lam * dt / 2
  have hmem := abs_lt.mp (abs_div_sqrt_one_add_two_sq_lt_one x)
  have hv : 0 < 1 + 2 * x ^ 2 := by positivity
  rw [show implicitAdjustedFreq lam dt * dt = 2 * implicitAngleMap x by
      rw [implicitAdjustedFreq_eq_angleMap]; simp only [x]; field_simp,
    implicitAngleMap, Real.cos_two_mul']
  have hsin := Real.sin_arcsin hmem.1.le hmem.2.le
  have hsq := Real.cos_sq_add_sin_sq (Real.arcsin (x / Real.sqrt (1 + 2 * x ^ 2)))
  rw [hsin] at hsq
  have h2x : 1 + (lam * dt) ^ 2 / 2 = 1 + 2 * x ^ 2 := by simp only [x]; ring
  rw [show Real.cos (Real.arcsin (x / Real.sqrt (1 + 2 * x ^ 2))) ^ 2 -
      Real.sin (Real.arcsin (x / Real.sqrt (1 + 2 * x ^ 2))) ^ 2 =
      1 - 2 * (x / Real.sqrt (1 + 2 * x ^ 2)) ^ 2 by rw [hsin]; linarith,
    div_pow, Real.sq_sqrt hv.le, h2x]
  field_simp; ring

/-- Unconditional stability of the implicit scheme: both complex characteristic roots lie on the
unit circle for every `lam : ℝ` and every `dt > 0`. -/
theorem implicitScheme_unconditional_stability (lam : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    let θ : ℝ := implicitAdjustedFreq lam dt * dt
    let κp : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let κm : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
    let a : ℂ := (1 + (lam * dt) ^ 2 / 2 : ℝ)
    (a * κp ^ 2 - 2 * κp + a = 0 ∧ ‖κp‖ = 1) ∧
    (a * κm ^ 2 - 2 * κm + a = 0 ∧ ‖κm‖ = 1) := by
  intro θ κp κm a
  have hcos : Real.cos θ = (1 + (lam * dt) ^ 2 / 2)⁻¹ :=
    cos_implicitAdjustedFreq_mul_dt lam hdt.ne'
  have ha0 : (1 + (lam * dt) ^ 2 / 2 : ℝ) ≠ 0 := by positivity
  have hsum : κp + κm = (2 * Real.cos θ : ℝ) := by
    simp only [κp, κm, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  have hprod : κp * κm = 1 := by
    simp only [κp, κm, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have ha_cos : a * (2 * Real.cos θ : ℝ) = 2 := by
    simp only [a, hcos]
    have hreal : (1 + (lam * dt) ^ 2 / 2) * (2 * (1 + (lam * dt) ^ 2 / 2)⁻¹) = 2 := by
      field_simp
    exact_mod_cast hreal
  refine ⟨⟨?_, Complex.norm_exp_ofReal_mul_I θ⟩,
    ⟨?_, by simpa [κm, neg_mul] using Complex.norm_exp_ofReal_mul_I (-θ)⟩⟩
  · calc a * κp ^ 2 - 2 * κp + a = a * κp ^ 2 - 2 * κp + a * (κp * κm) := by rw [hprod, mul_one]
      _ = κp * (a * (κp + κm) - 2) := by ring
      _ = 0 := by rw [hsum, ha_cos, sub_self, mul_zero]
  · calc a * κm ^ 2 - 2 * κm + a = a * κm ^ 2 - 2 * κm + a * (κp * κm) := by rw [hprod, mul_one]
      _ = κm * (a * (κp + κm) - 2) := by ring
      _ = 0 := by rw [hsum, ha_cos, sub_self, mul_zero]

/-- The cosine mode at `implicitAdjustedFreq lam dt` solves the scalar implicit equation. -/
theorem implicitAdjustedFreq_solves_scalar (lam : ℝ) {dt : ℝ} (hdt : 0 < dt) (c : ℝ) :
    let w : ℤ → ℝ := fun n ↦ c * Real.cos (implicitAdjustedFreq lam dt * ((n : ℝ) * dt))
    w 0 = c ∧ w 1 = w (-1) ∧
      ∀ n : ℤ, diffPlusTime dt (diffMinusTime dt w) n =
        -(lam ^ 2) * ((1 / 2) * (w (n + 1) + w (n - 1))) := by
  intro w
  refine ⟨by simp [w], by simp [w], fun n ↦ ?_⟩
  rw [diffPlusTime_diffMinusTime_eq_diffSecondTime, diffSecondTime_def]
  set θ := implicitAdjustedFreq lam dt * dt
  have hcos : Real.cos θ = (1 + (lam * dt) ^ 2 / 2)⁻¹ :=
    cos_implicitAdjustedFreq_mul_dt lam hdt.ne'
  have hw : ∀ k : ℤ, w k = c * Real.cos ((k : ℝ) * θ) := fun k ↦ by
    simp only [w, θ]; congr 2; ring
  rw [hw (n + 1), hw n, hw (n - 1), Int.cast_add, Int.cast_sub, Int.cast_one]
  have hsum : c * Real.cos (((n : ℝ) + 1) * θ) + c * Real.cos (((n : ℝ) - 1) * θ) =
      2 * Real.cos θ * (c * Real.cos ((n : ℝ) * θ)) := by
    linarith [congrArg (c * ·) (cos_add_sub_two_mul θ n)]
  have hden : 1 + (lam * dt) ^ 2 / 2 ≠ 0 := by positivity
  have hdt0 := hdt.ne'
  rw [show c * Real.cos (((n : ℝ) + 1) * θ) - (2 : ℝ) • (c * Real.cos ((n : ℝ) * θ)) +
      c * Real.cos (((n : ℝ) - 1) * θ) =
      (c * Real.cos (((n : ℝ) + 1) * θ) + c * Real.cos (((n : ℝ) - 1) * θ)) -
      2 * (c * Real.cos ((n : ℝ) * θ)) by simp only [smul_eq_mul]; ring,
    hsum, hcos, smul_eq_mul]
  field_simp; ring

/-- On an eigenvector `L *ᵥ Φ = -(lam^2) • Φ`, `implicitWaveStep` preserves the eigenvector with
exact cosine amplitude at frequency `implicitAdjustedFreq lam dt`. -/
theorem implicitWaveStep_eigenvector {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} {lam dt : ℝ} {Φ : I → ℝ}
    (hM : IsUnit (implicitStepMatrix L dt)) (hΦ : L *ᵥ Φ = -(lam ^ 2) • Φ) :
    ∀ n : ℕ, implicitWaveStep L dt Φ n =
      Real.cos (implicitAdjustedFreq lam dt * ((n : ℝ) * dt)) • Φ := by
  by_cases hdt : dt = 0
  · subst hdt
    have hM1 : implicitStepMatrix L 0 = 1 := by simp [implicitStepMatrix]
    have hinv1 : (1 : Matrix I I ℝ)⁻¹ = 1 := by simp
    intro n; induction n using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp [implicitWaveStep]
      | 1 => simp [implicitWaveStep, hM1, hinv1]
      | m + 2 =>
        simp only [implicitWaveStep, ih (m + 1) (by omega), ih m (by omega), hM1, hinv1,
          one_mulVec, mul_zero, Real.cos_zero, one_smul]
        rw [two_smul, add_sub_cancel_right]
  · set θ := implicitAdjustedFreq lam dt * dt
    have hcos := cos_implicitAdjustedFreq_mul_dt lam hdt
    have hinv : (implicitStepMatrix L dt)⁻¹ *ᵥ Φ = Real.cos θ • Φ := by
      rw [implicitStepMatrix_inv_mulVec_eigenvector hM hΦ, hcos]; congr 2; ring
    have hstep : ∀ n : ℕ, implicitWaveStep L dt Φ n = Real.cos ((n : ℝ) * θ) • Φ := fun n ↦ by
      induction n using Nat.strongRecOn with
      | ind k ih =>
        match k with
        | 0 => simp [implicitWaveStep]
        | 1 => simp [implicitWaveStep, hinv]
        | m + 2 =>
          simp only [implicitWaveStep, ih (m + 1) (by omega), ih m (by omega), mulVec_smul, hinv,
            cos_step_recurrence θ m]
          ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    intro n; rw [hstep n]; congr 2; simp only [θ]; ring

/-- Nonnegativity of `implicitAdjustedFreq` for `0 ≤ lam` and `0 < dt`. -/
theorem implicitAdjustedFreq_nonneg {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 < dt) :
    0 ≤ implicitAdjustedFreq lam dt := by
  rw [implicitAdjustedFreq_def]
  exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity))

/-- Universal upper bound `implicitAdjustedFreq lam dt < π / (2 * dt)` for `dt > 0`. -/
theorem implicitAdjustedFreq_lt_pi_div_two_mul_dt (lam : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    implicitAdjustedFreq lam dt < Real.pi / (2 * dt) := by
  rw [implicitAdjustedFreq_eq_angleMap]
  convert mul_lt_mul_of_pos_left (implicitAngleMap_lt_pi_div_four (lam * dt / 2))
    (by positivity : (0 : ℝ) < 2 / dt) using 1
  field_simp; ring

/-- Strict inequality `implicitAdjustedFreq lam dt < lam` for `0 < lam` and `0 < dt`. -/
theorem implicitAdjustedFreq_lt_self {lam dt : ℝ} (hlam : 0 < lam) (hdt : 0 < dt) :
    implicitAdjustedFreq lam dt < lam := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ x - implicitAngleMap x) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuousOn_id.sub
        (fun x _ ↦ (hasDerivAt_implicitAngleMap x).continuousAt.continuousWithinAt))
    intro x hx; rw [interior_Ici] at hx
    rw [((hasDerivAt_id x).sub (hasDerivAt_implicitAngleMap x)).deriv, sub_pos,
      div_lt_one (by positivity)]
    have h2 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
    nlinarith [Set.mem_Ioi.mp hx]
  have hxpos : 0 < lam * dt / 2 := by positivity
  have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxpos.le) hxpos
  dsimp only at hlt
  rw [show implicitAngleMap 0 = 0 by simp [implicitAngleMap], sub_zero, sub_pos] at hlt
  rw [implicitAdjustedFreq_eq_angleMap]
  convert mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 / dt) using 1
  field_simp

/-- Continuity of `implicitAdjustedFreq` in `lam` for every `dt`. -/
theorem continuous_implicitAdjustedFreq (dt : ℝ) :
    Continuous (fun lam : ℝ ↦ implicitAdjustedFreq lam dt) := by
  rw [show (fun lam : ℝ ↦ implicitAdjustedFreq lam dt) =
      fun lam ↦ (2 / dt) * implicitAngleMap (lam * dt / 2) from
    funext fun lam ↦ implicitAdjustedFreq_eq_angleMap lam dt]
  have hg : Continuous implicitAngleMap :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_implicitAngleMap x).continuousAt
  exact continuous_const.mul (hg.comp ((continuous_id.mul continuous_const).div_const 2))

/-- Strict monotonicity of `implicitAdjustedFreq` in `lam` for `dt > 0`. -/
theorem strictMono_implicitAdjustedFreq {dt : ℝ} (hdt : 0 < dt) :
    StrictMono (fun lam : ℝ ↦ implicitAdjustedFreq lam dt) := by
  have hg : StrictMono implicitAngleMap :=
    strictMono_of_deriv_pos fun x ↦ by rw [(hasDerivAt_implicitAngleMap x).deriv]; positivity
  intro a b hab
  dsimp only
  rw [implicitAdjustedFreq_eq_angleMap, implicitAdjustedFreq_eq_angleMap]
  exact mul_lt_mul_of_pos_left (hg (by nlinarith)) (by positivity)

/-- Strict monotonicity of `implicitAdjustedFreq` on `[0, ∞)` for `dt > 0`. -/
theorem strictMonoOn_implicitAdjustedFreq {dt : ℝ} (hdt : 0 < dt) :
    StrictMonoOn (fun lam : ℝ ↦ implicitAdjustedFreq lam dt) (Set.Ici 0) :=
  (strictMono_implicitAdjustedFreq hdt).strictMonoOn _

/-- Small-step limit `implicitAdjustedFreq lam dt → lam` as `dt → 0+`. -/
theorem tendsto_implicitAdjustedFreq_zero (lam : ℝ) :
    Filter.Tendsto (fun dt : ℝ ↦ implicitAdjustedFreq lam dt) (𝓝[>] 0) (𝓝 lam) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [implicitAdjustedFreq]
  · have hd0 : HasDerivAt implicitAngleMap 1 0 := by simpa using hasDerivAt_implicitAngleMap 0
    have h0 : implicitAngleMap 0 = 0 := by simp [implicitAngleMap]
    have hslope : Filter.Tendsto (fun x : ℝ ↦ implicitAngleMap x / x) (𝓝[≠] 0) (𝓝 1) :=
      (hasDerivAt_iff_tendsto_slope.mp hd0).congr fun x ↦ by
        simp [slope_def_field, h0, div_eq_inv_mul]
    have hmap : Filter.Tendsto (fun dt : ℝ ↦ lam * dt / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun dt : ℝ ↦ lam * dt / 2) :=
          (continuous_const.mul continuous_id).div_const 2
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with dt hdt
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact div_ne_zero (mul_ne_zero hlam (Set.mem_Ioi.mp hdt).ne') two_ne_zero
    have hcomp := (hslope.comp hmap).const_mul lam
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    have hdt0 := (Set.mem_Ioi.mp hdt).ne'
    rw [implicitAdjustedFreq_eq_angleMap]; simp only [Function.comp_apply]; field_simp

end ImplicitScheme

/-! ### 4. Discrete WaveHoltz Filter and EigenWave Operators -/

section DiscreteFilterAndOperators

/-- Discrete WaveHoltz filter function `β_d(μ, ω, N_t)` over `N_p` periods with `N_t` uniform
trapezoidal steps and optimal baseline parameter. -/
noncomputable def discreteWaveHoltzBeta (ω : ℝ) (N_p N_t : ℕ) (mu : ℝ) : ℝ :=
  let T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
  let dt : ℝ := T_f / (N_t : ℝ)
  Real.discreteCosineFilter ω T_f (Real.optimalDiscreteFilterAlpha (ω * dt)) dt N_t
    (fun n ↦ dt * Real.uniformTrapWeight N_t n) mu

/-- Time-corrected discrete WaveHoltz filter `β̃_d(λ, ω, N_t)` for implicit time-stepping. -/
noncomputable def correctedDiscreteWaveHoltzBeta (ω : ℝ) (N_p N_t : ℕ) (lam : ℝ) : ℝ :=
  let T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
  discreteWaveHoltzBeta ω N_p N_t (implicitAdjustedFreq lam (T_f / (N_t : ℝ)))

/-- Definitional unfolding of `discreteWaveHoltzBeta`. -/
theorem discreteWaveHoltzBeta_def (ω : ℝ) (N_p N_t : ℕ) (mu : ℝ) :
    discreteWaveHoltzBeta ω N_p N_t mu =
      Real.discreteCosineFilter ω ((N_p : ℝ) * (2 * Real.pi / ω))
        (Real.optimalDiscreteFilterAlpha (ω * (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))))
        (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ)) N_t
        (fun n ↦ (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ)) * Real.uniformTrapWeight N_t n)
        mu := rfl

/-- Definitional unfolding of `correctedDiscreteWaveHoltzBeta`. -/
theorem correctedDiscreteWaveHoltzBeta_def (ω : ℝ) (N_p N_t : ℕ) (lam : ℝ) :
    correctedDiscreteWaveHoltzBeta ω N_p N_t lam =
      discreteWaveHoltzBeta ω N_p N_t
        (implicitAdjustedFreq lam (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))) := rfl

/-- Tangent-ratio formula for the optimal discrete baseline parameter on `(0, π) \ {π / 2}`. -/
theorem optimalDiscreteFilterAlpha_eq_tan_ratio {ω : ℝ} (hω : 0 < ω) {N_p N_t : ℕ}
    (hNp : 1 ≤ N_p) (hsub : 2 * N_p < N_t) (hne : N_t ≠ 4 * N_p) :
    let dt := ((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ)
    Real.optimalDiscreteFilterAlpha (ω * dt) = Real.tan (ω * dt / 2) / Real.tan (ω * dt) := by
  intro dt
  have hθ : ω * dt = 2 * Real.pi * (N_p : ℝ) / (N_t : ℝ) := by simp only [dt]; field_simp
  have hNt_pos : (0 : ℝ) < N_t := by exact_mod_cast (by omega : 0 < N_t)
  have hmem : ω * dt ∈ Set.Ioo 0 Real.pi := by
    rw [hθ]; refine ⟨by positivity, ?_⟩; rw [div_lt_iff₀ hNt_pos]
    have hlt : 2 * (N_p : ℝ) < (N_t : ℝ) := by exact_mod_cast hsub
    nlinarith [Real.pi_pos]
  have hne2 : ω * dt ≠ Real.pi / 2 := by
    rw [hθ]; intro heq
    have hpi := Real.pi_ne_zero
    have h4 : 4 * (N_p : ℝ) = (N_t : ℝ) := by
      have := congrArg (· * (2 * (N_t : ℝ))) heq; field_simp at this; nlinarith
    exact hne (by exact_mod_cast h4.symm)
  exact Real.optimalDiscreteFilterAlpha_eq_tan_div_tan hmem hne2

/-- Discrete EigenWave operator matrix using implicit trapezoidal time-stepping. -/
noncomputable def implicitEigenWaveMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (ω : ℝ) (N_p N_t : ℕ) : Matrix I I ℝ :=
  let T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
  let dt : ℝ := T_f / (N_t : ℝ)
  let α : ℝ := Real.optimalDiscreteFilterAlpha (ω * dt)
  (2 / T_f) • ∑ n ∈ Finset.range (N_t + 1),
    (dt * Real.uniformTrapWeight N_t n * (Real.cos (ω * ((n : ℝ) * dt)) - α / 2)) •
      implicitWaveStepMatrix L dt n

/-- Discrete EigenWave operator matrix using explicit three-level time-stepping. -/
noncomputable def explicitEigenWaveMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (ω : ℝ) (N_p N_t : ℕ) : Matrix I I ℝ :=
  let T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
  let dt : ℝ := T_f / (N_t : ℝ)
  let α : ℝ := Real.optimalDiscreteFilterAlpha (ω * dt)
  (2 / T_f) • ∑ n ∈ Finset.range (N_t + 1),
    (dt * Real.uniformTrapWeight N_t n * (Real.cos (ω * ((n : ℝ) * dt)) - α / 2)) •
      explicitWaveStepMatrix L dt n

/-- Action of `implicitEigenWaveMatrix` as trapezoidal quadrature on `implicitWaveStep`. -/
theorem implicitEigenWaveMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (ω : ℝ) (N_p N_t : ℕ) (V : I → ℝ) :
    let T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
    let dt : ℝ := T_f / (N_t : ℝ)
    let α : ℝ := Real.optimalDiscreteFilterAlpha (ω * dt)
    implicitEigenWaveMatrix L ω N_p N_t *ᵥ V =
      (2 / T_f) • ∑ n ∈ Finset.range (N_t + 1),
        (dt * Real.uniformTrapWeight N_t n * (Real.cos (ω * ((n : ℝ) * dt)) - α / 2)) •
          implicitWaveStep L dt V n := by
  simp only [implicitEigenWaveMatrix, Matrix.smul_mulVec, sum_mulVec,
    implicitWaveStepMatrix_mulVec]

/-- Action of `explicitEigenWaveMatrix` as trapezoidal quadrature on `explicitWaveStep`. -/
theorem explicitEigenWaveMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (ω : ℝ) (N_p N_t : ℕ) (V : I → ℝ) :
    let T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
    let dt : ℝ := T_f / (N_t : ℝ)
    let α : ℝ := Real.optimalDiscreteFilterAlpha (ω * dt)
    explicitEigenWaveMatrix L ω N_p N_t *ᵥ V =
      (2 / T_f) • ∑ n ∈ Finset.range (N_t + 1),
        (dt * Real.uniformTrapWeight N_t n * (Real.cos (ω * ((n : ℝ) * dt)) - α / 2)) •
          explicitWaveStep L dt V n := by
  simp only [explicitEigenWaveMatrix, Matrix.smul_mulVec, sum_mulVec,
    explicitWaveStepMatrix_mulVec]

/-- Discrete EigenWave Spectral Theorem (implicit): every eigenvector of `L` is an exact
eigenvector of `implicitEigenWaveMatrix` with eigenvalue `correctedDiscreteWaveHoltzBeta`. -/
theorem implicitEigenWaveMatrix_mulVec_eigenvector {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} {ω lam : ℝ} {N_p N_t : ℕ} {Φ : I → ℝ}
    (hM : IsUnit (implicitStepMatrix L (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))))
    (hΦ : L *ᵥ Φ = -(lam ^ 2) • Φ) :
    implicitEigenWaveMatrix L ω N_p N_t *ᵥ Φ =
      correctedDiscreteWaveHoltzBeta ω N_p N_t lam • Φ := by
  rw [implicitEigenWaveMatrix_mulVec]
  simp_rw [implicitWaveStep_eigenvector hM hΦ, smul_smul, ← Finset.sum_smul, smul_smul]
  rw [correctedDiscreteWaveHoltzBeta_def, discreteWaveHoltzBeta_def,
    Real.discreteCosineFilter_def]

/-- Modal expansion of `implicitEigenWaveMatrix` on a linear combination of eigenvectors. -/
theorem implicitEigenWaveMatrix_mulVec_sum_eigenvectors {I J : Type*} [Fintype I] [DecidableEq I]
    (s : Finset J) {L : Matrix I I ℝ} {ω : ℝ} {N_p N_t : ℕ}
    (hM : IsUnit (implicitStepMatrix L (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))))
    (c lam : J → ℝ) (Φ : J → I → ℝ) (hΦ : ∀ j ∈ s, L *ᵥ Φ j = -(lam j ^ 2) • Φ j) :
    implicitEigenWaveMatrix L ω N_p N_t *ᵥ (∑ j ∈ s, c j • Φ j) =
      ∑ j ∈ s, (correctedDiscreteWaveHoltzBeta ω N_p N_t (lam j) * c j) • Φ j := by
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mulVec_smul, implicitEigenWaveMatrix_mulVec_eigenvector hM (hΦ j hj), smul_smul, mul_comm]

/-- Discrete EigenWave Spectral Theorem (explicit): under the CFL condition, every eigenvector of
`L` is an exact eigenvector of `explicitEigenWaveMatrix`. -/
theorem explicitEigenWaveMatrix_mulVec_eigenvector {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} {ω lam : ℝ} {N_p N_t : ℕ} {Φ : I → ℝ}
    (hcfl : |lam * (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))| ≤ 2)
    (hΦ : L *ᵥ Φ = -(lam ^ 2) • Φ) :
    explicitEigenWaveMatrix L ω N_p N_t *ᵥ Φ =
      discreteWaveHoltzBeta ω N_p N_t
        (explicitAdjustedFreq lam (((N_p : ℝ) * (2 * Real.pi / ω)) / (N_t : ℝ))) • Φ := by
  rw [explicitEigenWaveMatrix_mulVec]
  simp_rw [explicitWaveStep_eigenvector hΦ hcfl, smul_smul, ← Finset.sum_smul, smul_smul]
  rw [discreteWaveHoltzBeta_def, Real.discreteCosineFilter_def]

end DiscreteFilterAndOperators

/-! ### 5. Adjusted Target Frequency `ω̃` and Peak Restoration -/

section AdjustedTargetFrequency

/-- Adjusted target frequency `ω̃` restoring the discrete implicit filter peak to `λ = ω`. -/
noncomputable def adjustedTargetFreq (ω : ℝ) (N_ITS : ℕ) : ℝ :=
  (ω * Real.pi / (N_ITS : ℝ)) *
    Real.sqrt ((1 - 2 * Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2) /
      Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2)

/-- Definitional unfolding of `adjustedTargetFreq`. -/
theorem adjustedTargetFreq_def (ω : ℝ) (N_ITS : ℕ) :
    adjustedTargetFreq ω N_ITS =
      (ω * Real.pi / (N_ITS : ℝ)) *
        Real.sqrt ((1 - 2 * Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2) /
          Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2) := rfl

/-- Linear homogeneity of `adjustedTargetFreq` in `ω`. -/
theorem adjustedTargetFreq_eq_mul_one (ω : ℝ) (N_ITS : ℕ) :
    adjustedTargetFreq ω N_ITS = ω * adjustedTargetFreq 1 N_ITS := by
  simp only [adjustedTargetFreq_def, one_mul]; ring

private lemma sin_pi_div_nat_pos_and_lt {N_ITS : ℕ} (hN : 5 ≤ N_ITS) :
    0 < Real.sin (Real.pi / (N_ITS : ℝ)) ∧
      Real.sin (Real.pi / (N_ITS : ℝ)) < Real.sqrt 2 / 2 := by
  have hNr : (5 : ℝ) ≤ (N_ITS : ℝ) := by exact_mod_cast hN
  have hpos : 0 < Real.pi / (N_ITS : ℝ) := by positivity
  have hlt : Real.pi / (N_ITS : ℝ) < Real.pi / 4 :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]), ?_⟩
  rw [← Real.sin_pi_div_four]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hpos])
    (by linarith [Real.pi_pos]) hlt

private lemma one_sub_two_sin_sq_pos {N_ITS : ℕ} (hN : 5 ≤ N_ITS) :
    0 < 1 - 2 * Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2 := by
  obtain ⟨_, hlt⟩ := sin_pi_div_nat_pos_and_lt hN
  have hsq : Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2 < (Real.sqrt 2 / 2) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hlt
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] at hsq; linarith

/-- Positivity of `adjustedTargetFreq ω N_ITS` for `ω > 0` and `N_ITS ≥ 5`. -/
theorem adjustedTargetFreq_pos {ω : ℝ} (hω : 0 < ω) {N_ITS : ℕ} (hN : 5 ≤ N_ITS) :
    0 < adjustedTargetFreq ω N_ITS := by
  have hNr : (0 : ℝ) < N_ITS := by exact_mod_cast (by omega : 0 < N_ITS)
  rw [adjustedTargetFreq_def]
  exact mul_pos (by positivity)
    (Real.sqrt_pos.mpr (div_pos (one_sub_two_sin_sq_pos hN)
      (sq_pos_of_pos (sin_pi_div_nat_pos_and_lt hN).1)))

/-- Dimensionless ratio invariance: replacing `ω` by `ω̃` preserves `ω * dt = 2 * π / N_ITS`,
`dt / T_f = 1 / N_t`, and the optimal baseline parameter `α_d`. -/
theorem adjustedTargetFreq_ratio_invariance {ω : ℝ} (hω : 0 < ω) {N_p N_ITS : ℕ}
    (hNp : 1 ≤ N_p) (hN : 5 ≤ N_ITS) :
    let ω' := adjustedTargetFreq ω N_ITS
    let N_t := N_p * N_ITS
    let T_f := (N_p : ℝ) * (2 * Real.pi / ω)
    let T' := (N_p : ℝ) * (2 * Real.pi / ω')
    let dt := T_f / (N_t : ℝ)
    let dt' := T' / (N_t : ℝ)
    ω' * dt' = 2 * Real.pi / (N_ITS : ℝ) ∧ ω' * dt' = ω * dt ∧
      dt' / T' = dt / T_f ∧ dt' / T' = 1 / (N_t : ℝ) ∧
      Real.optimalDiscreteFilterAlpha (ω' * dt') = Real.optimalDiscreteFilterAlpha (ω * dt) := by
  intro ω' N_t T_f T' dt dt'
  have hω' : 0 < ω' := adjustedTargetFreq_pos hω hN
  have hNp0 : (N_p : ℝ) ≠ 0 := by positivity
  have hN0 : (N_ITS : ℝ) ≠ 0 := by exact_mod_cast (by omega : N_ITS ≠ 0)
  have hT0 : T_f ≠ 0 := by simp only [T_f]; positivity
  have hT'0 : T' ≠ 0 := by simp only [T']; positivity
  have h1 : ω' * dt' = 2 * Real.pi / (N_ITS : ℝ) := by
    simp only [dt', T', N_t, Nat.cast_mul]; field_simp
  have h2 : ω * dt = 2 * Real.pi / (N_ITS : ℝ) := by
    simp only [dt, T_f, N_t, Nat.cast_mul]; field_simp
  have h3 : dt' / T' = 1 / (N_t : ℝ) := by simp only [dt']; field_simp
  have h4 : dt / T_f = 1 / (N_t : ℝ) := by simp only [dt]; field_simp
  exact ⟨h1, h1.trans h2.symm, h3.trans h4.symm, h3, by rw [h1, h2]⟩

/-- Exact fixed-frequency equation: `implicitAdjustedFreq ω dt̃ = adjustedTargetFreq ω N_ITS`. -/
theorem implicitAdjustedFreq_adjustedTargetFreq {ω : ℝ} (hω : 0 < ω) {N_ITS : ℕ}
    (hN : 5 ≤ N_ITS) :
    let ω' := adjustedTargetFreq ω N_ITS
    let dt' := 2 * Real.pi / (ω' * (N_ITS : ℝ))
    implicitAdjustedFreq ω dt' = ω' := by
  intro ω' dt'
  have hω' := adjustedTargetFreq_pos hω hN
  have hNr : (0 : ℝ) < N_ITS := by exact_mod_cast (by omega : 0 < N_ITS)
  obtain ⟨hsin_pos, _⟩ := sin_pi_div_nat_pos_and_lt hN
  have hnum_pos := one_sub_two_sin_sq_pos hN
  set s := Real.sin (Real.pi / (N_ITS : ℝ))
  set r := (1 - 2 * s ^ 2) / s ^ 2
  have hr_pos : 0 < r := div_pos hnum_pos (sq_pos_of_pos hsin_pos)
  have hx : ω * dt' / 2 = 1 / Real.sqrt r := by
    have hsqrt_ne := (Real.sqrt_pos.mpr hr_pos).ne'
    simp only [dt']; rw [show ω' = (ω * Real.pi / (N_ITS : ℝ)) * Real.sqrt r from rfl]; field_simp
  have harg : (ω * dt' / 2) / Real.sqrt (1 + (ω * dt') ^ 2 / 2) = s := by
    have h2 : 1 + (ω * dt') ^ 2 / 2 = 1 / (1 - 2 * s ^ 2) := by
      have hsq : (ω * dt' / 2) ^ 2 = r⁻¹ := by
        rw [hx, one_div, inv_pow, Real.sq_sqrt hr_pos.le]
      rw [show (ω * dt') ^ 2 / 2 = 2 * (ω * dt' / 2) ^ 2 by ring, hsq]
      simp only [r]; field_simp; ring
    rw [hx, h2, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 1), Real.sqrt_one,
      Real.sqrt_div hnum_pos.le, Real.sqrt_sq hsin_pos.le]
    have hnum_ne := (Real.sqrt_pos.mpr hnum_pos).ne'
    field_simp
  have hpi_le : Real.pi / (N_ITS : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by exact_mod_cast (by omega : 2 ≤ N_ITS))
  rw [implicitAdjustedFreq_def, harg,
    Real.arcsin_sin (by linarith [Real.pi_pos, div_pos Real.pi_pos hNr]) hpi_le]
  simp only [dt']; field_simp

/-- The adjusted target frequency is strictly smaller than `ω`. -/
theorem adjustedTargetFreq_lt_self {ω : ℝ} (hω : 0 < ω) {N_ITS : ℕ} (hN : 5 ≤ N_ITS) :
    adjustedTargetFreq ω N_ITS < ω := by
  have hω' := adjustedTargetFreq_pos hω hN
  have hNr : (0 : ℝ) < N_ITS := by exact_mod_cast (by omega : 0 < N_ITS)
  rw [← implicitAdjustedFreq_adjustedTargetFreq hω hN]
  exact implicitAdjustedFreq_lt_self hω (by positivity)

/-- Uniqueness of the positive solution to the fixed-frequency equation. -/
theorem adjustedTargetFreq_unique {ω ω_hat : ℝ} (hω : 0 < ω) (hω_hat : 0 < ω_hat)
    {N_ITS : ℕ} (hN : 5 ≤ N_ITS)
    (heq : implicitAdjustedFreq ω (2 * Real.pi / (ω_hat * (N_ITS : ℝ))) = ω_hat) :
    ω_hat = adjustedTargetFreq ω N_ITS := by
  have hNr : (0 : ℝ) < N_ITS := by exact_mod_cast (by omega : 0 < N_ITS)
  set dt_hat := 2 * Real.pi / (ω_hat * (N_ITS : ℝ))
  have hdt : 0 < dt_hat := by positivity
  set y := ω * dt_hat / 2
  have h2y : 1 + (ω * dt_hat) ^ 2 / 2 = 1 + 2 * y ^ 2 := by simp only [y]; ring
  have harcsin : Real.arcsin (y / Real.sqrt (1 + 2 * y ^ 2)) = Real.pi / (N_ITS : ℝ) := by
    rw [implicitAdjustedFreq_def, h2y] at heq
    have hmul := congrArg ((dt_hat / 2) * ·) heq
    have hL : (dt_hat / 2) * ((2 / dt_hat) * Real.arcsin (y / Real.sqrt (1 + 2 * y ^ 2))) =
        Real.arcsin (y / Real.sqrt (1 + 2 * y ^ 2)) := by field_simp
    have hR : (dt_hat / 2) * ω_hat = Real.pi / (N_ITS : ℝ) := by simp only [dt_hat]; field_simp
    linarith
  set s := Real.sin (Real.pi / (N_ITS : ℝ))
  have hsin_pos : 0 < s := (sin_pi_div_nat_pos_and_lt hN).1
  have hnum_pos : 0 < 1 - 2 * s ^ 2 := one_sub_two_sin_sq_pos hN
  have hmem := abs_lt.mp (abs_div_sqrt_one_add_two_sq_lt_one y)
  have hsin_eq : y / Real.sqrt (1 + 2 * y ^ 2) = s := by
    simpa [Real.sin_arcsin hmem.1.le hmem.2.le] using congrArg Real.sin harcsin
  have hy_sq : y ^ 2 * (1 - 2 * s ^ 2) = s ^ 2 := by
    have hsq := congrArg (· ^ 2) hsin_eq
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 2 * y ^ 2)] at hsq
    have hden : 1 + 2 * y ^ 2 ≠ 0 := by positivity
    field_simp at hsq; linarith
  have hω_sq : ω_hat ^ 2 = adjustedTargetFreq ω N_ITS ^ 2 := by
    have hy_val : y = ω * Real.pi / (ω_hat * (N_ITS : ℝ)) := by simp only [y, dt_hat]; field_simp
    rw [hy_val] at hy_sq
    change ω_hat ^ 2 = ((ω * Real.pi / (N_ITS : ℝ)) * Real.sqrt ((1 - 2 * s ^ 2) / s ^ 2)) ^ 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hnum_pos.le (sq_nonneg s))]
    field_simp at hy_sq ⊢; nlinarith
  nlinarith [adjustedTargetFreq_pos hω hN]

private lemma adjustedTargetFreq_uniformTrap_setup {ω : ℝ} (hω : 0 < ω) {N_p N_ITS : ℕ}
    (hNp : 1 ≤ N_p) (hN : 5 ≤ N_ITS) :
    let ω' := adjustedTargetFreq ω N_ITS
    let N_t := N_p * N_ITS
    let T' := (N_p : ℝ) * (2 * Real.pi / ω')
    let dt' := T' / (N_t : ℝ)
    1 ≤ N_t ∧ 0 < dt' ∧ T' = (N_t : ℝ) * dt' ∧
      (N_t : ℝ) * (ω' * dt') = 2 * Real.pi * (N_p : ℝ) ∧
      ω' * dt' ∈ Set.Ioo 0 Real.pi ∧ implicitAdjustedFreq ω dt' = ω' := by
  intro ω' N_t T' dt'
  have hω' : 0 < ω' := adjustedTargetFreq_pos hω hN
  have hNp0 : (N_p : ℝ) ≠ 0 := by positivity
  have hN0 : (N_ITS : ℝ) ≠ 0 := by exact_mod_cast (by omega : N_ITS ≠ 0)
  have hNt1 : 1 ≤ N_t := Nat.mul_pos hNp (by omega)
  have hNt0 : (N_t : ℝ) ≠ 0 := by positivity
  have hdt'_eq : dt' = 2 * Real.pi / (ω' * (N_ITS : ℝ)) := by
    simp only [dt', T', N_t, Nat.cast_mul]; field_simp
  have hθ_eq : ω' * dt' = 2 * Real.pi / (N_ITS : ℝ) := by rw [hdt'_eq]; field_simp
  have hNr : (5 : ℝ) ≤ N_ITS := by exact_mod_cast hN
  refine ⟨hNt1, by rw [hdt'_eq]; positivity, (mul_div_cancel₀ T' hNt0).symm, ?_, ?_, ?_⟩
  · simp only [N_t, Nat.cast_mul, hθ_eq]; field_simp
  · rw [hθ_eq]
    exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]⟩
  · rw [hdt'_eq]; exact implicitAdjustedFreq_adjustedTargetFreq hω hN

/-- Peak restoration: with `ω̃ = adjustedTargetFreq ω N_ITS`, the time-corrected discrete
WaveHoltz filter evaluates to `1` at `λ = ω`. -/
theorem correctedDiscreteWaveHoltzBeta_adjusted_self {ω : ℝ} (hω : 0 < ω) {N_p N_ITS : ℕ}
    (hNp : 1 ≤ N_p) (hN : 5 ≤ N_ITS) :
    correctedDiscreteWaveHoltzBeta (adjustedTargetFreq ω N_ITS) N_p (N_p * N_ITS) ω = 1 := by
  obtain ⟨hNt1, hdt_pos, hT, hωh, hθ, hfixed⟩ :=
    adjustedTargetFreq_uniformTrap_setup hω hNp hN
  rw [correctedDiscreteWaveHoltzBeta_def, hfixed, discreteWaveHoltzBeta_def]
  exact Real.discreteCosineFilter_uniformTrap_self hNt1 hdt_pos.ne' hT hωh hθ _

/-- Local-maximum optimality at `λ = ω` for the adjusted time-corrected discrete filter. -/
theorem isLocalMax_correctedDiscreteWaveHoltzBeta_adjusted {ω : ℝ} (hω : 0 < ω) {N_p N_ITS : ℕ}
    (hNp : 1 ≤ N_p) (hN : 5 ≤ N_ITS) :
    IsLocalMax (correctedDiscreteWaveHoltzBeta (adjustedTargetFreq ω N_ITS) N_p (N_p * N_ITS))
      ω := by
  obtain ⟨hNt1, hdt_pos, hT, hωh, hθ, hfixed⟩ :=
    adjustedTargetFreq_uniformTrap_setup hω hNp hN
  set ω' := adjustedTargetFreq ω N_ITS
  set dt' := ((N_p : ℝ) * (2 * Real.pi / ω')) / ((N_p * N_ITS : ℕ) : ℝ)
  have hmax : IsLocalMax (discreteWaveHoltzBeta ω' N_p (N_p * N_ITS))
      (implicitAdjustedFreq ω dt') := by
    rw [hfixed]
    exact Real.isLocalMax_discreteCosineFilter_uniformTrap_self hNt1 hdt_pos.ne' hT hωh hθ
  exact ((continuous_implicitAdjustedFreq dt').continuousAt (x := ω)).tendsto.eventually hmax

/-- Strict local-maximum optimality at `λ = ω`: on a punctured neighborhood of `ω`, the adjusted
time-corrected discrete filter lies strictly below its value at `ω`. -/
theorem eventually_lt_correctedDiscreteWaveHoltzBeta_adjusted {ω : ℝ} (hω : 0 < ω)
    {N_p N_ITS : ℕ} (hNp : 1 ≤ N_p) (hN : 5 ≤ N_ITS) :
    ∀ᶠ lam in 𝓝[≠] ω,
      correctedDiscreteWaveHoltzBeta (adjustedTargetFreq ω N_ITS) N_p (N_p * N_ITS) lam <
        correctedDiscreteWaveHoltzBeta (adjustedTargetFreq ω N_ITS) N_p (N_p * N_ITS) ω := by
  obtain ⟨hNt1, hdt_pos, hT, hωh, hθ, hfixed⟩ :=
    adjustedTargetFreq_uniformTrap_setup hω hNp hN
  set ω' := adjustedTargetFreq ω N_ITS
  set dt' := ((N_p : ℝ) * (2 * Real.pi / ω')) / ((N_p * N_ITS : ℕ) : ℝ)
  have hlt := Real.eventually_lt_discreteCosineFilter_uniformTrap_self hNt1 hdt_pos.ne' hT hωh hθ
  have htend : Filter.Tendsto (fun lam ↦ implicitAdjustedFreq lam dt') (𝓝[≠] ω) (𝓝[≠] ω') := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by rw [← hfixed]; exact (continuous_implicitAdjustedFreq dt').continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hlam ⊢
    rw [← hfixed]; exact (strictMono_implicitAdjustedFreq hdt_pos).injective.ne hlam
  filter_upwards [htend.eventually hlt] with lam hlam
  change discreteWaveHoltzBeta ω' N_p (N_p * N_ITS) (implicitAdjustedFreq lam dt') <
    discreteWaveHoltzBeta ω' N_p (N_p * N_ITS) (implicitAdjustedFreq ω dt')
  rw [hfixed]; exact hlam

/-- Scale invariance of `discreteWaveHoltzBeta`: `β_d(μ, ω, N_t) = β_d(μ / ω, 1, N_t)`. -/
theorem discreteWaveHoltzBeta_scale_invariant {ω : ℝ} (hω : 0 < ω) {N_p N_t : ℕ}
    (hNp : 1 ≤ N_p) (hNt : 1 ≤ N_t) (mu : ℝ) :
    discreteWaveHoltzBeta ω N_p N_t mu = discreteWaveHoltzBeta 1 N_p N_t (mu / ω) := by
  set T1 := (N_p : ℝ) * (2 * Real.pi / 1)
  set Tω := (N_p : ℝ) * (2 * Real.pi / ω)
  set dt1 := T1 / (N_t : ℝ)
  set dtω := Tω / (N_t : ℝ)
  have hNt0 : (N_t : ℝ) ≠ 0 := by positivity
  have hdt1 : dt1 ≠ 0 := by simp only [dt1, T1]; positivity
  have hdtω : dtω ≠ 0 := by simp only [dtω, Tω]; positivity
  have h1 : ω * dtω = 1 * dt1 := by simp only [dtω, dt1, Tω, T1]; field_simp
  have h2 : mu * dtω = (mu / ω) * dt1 := by simp only [dtω, dt1, Tω, T1]; field_simp
  rw [discreteWaveHoltzBeta_def, discreteWaveHoltzBeta_def,
    Real.discreteCosineFilter_uniformTrap_eq hNt hdtω (mul_div_cancel₀ Tω hNt0).symm,
    Real.discreteCosineFilter_uniformTrap_eq hNt hdt1 (mul_div_cancel₀ T1 hNt0).symm,
    show (ω - mu) * dtω = (1 - mu / ω) * dt1 by linarith,
    show (ω + mu) * dtω = (1 + mu / ω) * dt1 by linarith, h1, h2]

/-- Scale invariance of the adjusted time-corrected discrete filter as a function of `λ / ω`. -/
theorem correctedDiscreteWaveHoltzBeta_adjusted_scale_invariant {ω : ℝ} (hω : 0 < ω)
    {N_p N_ITS : ℕ} (hNp : 1 ≤ N_p) (hN : 5 ≤ N_ITS) (lam : ℝ) :
    correctedDiscreteWaveHoltzBeta (adjustedTargetFreq ω N_ITS) N_p (N_p * N_ITS) lam =
      correctedDiscreteWaveHoltzBeta (adjustedTargetFreq 1 N_ITS) N_p (N_p * N_ITS)
        (lam / ω) := by
  set ω1 := adjustedTargetFreq 1 N_ITS
  set ω' := adjustedTargetFreq ω N_ITS
  have hω1 : 0 < ω1 := adjustedTargetFreq_pos zero_lt_one hN
  have hω' : 0 < ω' := adjustedTargetFreq_pos hω hN
  have hhom : ω' = ω * ω1 := adjustedTargetFreq_eq_mul_one ω N_ITS
  have hNt : 1 ≤ N_p * N_ITS := Nat.mul_pos hNp (by omega)
  rw [correctedDiscreteWaveHoltzBeta_def, correctedDiscreteWaveHoltzBeta_def,
    discreteWaveHoltzBeta_scale_invariant hω' hNp hNt,
    discreteWaveHoltzBeta_scale_invariant hω1 hNp hNt]
  congr 1
  set dt1 := ((N_p : ℝ) * (2 * Real.pi / ω1)) / ((N_p * N_ITS : ℕ) : ℝ)
  have hdt1_ne : dt1 ≠ 0 := by simp only [dt1, Nat.cast_mul]; positivity
  rw [show ((N_p : ℝ) * (2 * Real.pi / adjustedTargetFreq ω N_ITS)) /
        ((N_p * N_ITS : ℕ) : ℝ) = dt1 / ω by
      simp only [dt1, ω1, adjustedTargetFreq_eq_mul_one ω N_ITS]; field_simp,
    hhom, implicitAdjustedFreq_def, implicitAdjustedFreq_def,
    show lam * (dt1 / ω) = (lam / ω) * dt1 by ring]
  field_simp

/-- Sharpness of `N_ITS ≥ 5`: for `2 ≤ N_ITS ≤ 4`, `1 - 2 sin^2(π / N_ITS) ≤ 0`. -/
theorem one_sub_two_sin_sq_nonpos_of_le_four {N_ITS : ℕ} (h2 : 2 ≤ N_ITS) (h4 : N_ITS ≤ 4) :
    1 - 2 * Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2 ≤ 0 := by
  have hle1 : Real.pi / 4 ≤ Real.pi / (N_ITS : ℝ) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast h4)
  have hle2 : Real.pi / (N_ITS : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast h2)
  have hsin : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi / (N_ITS : ℝ)) := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle2 hle1
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hsin
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] at hsq; linarith

/-- Sharpness of `N_ITS ≥ 5`: for `1 ≤ N_ITS ≤ 4`, `adjustedTargetFreq ω N_ITS = 0` and no
positive `ω̃` satisfies the fixed-frequency equation. -/
theorem adjustedTargetFreq_sharpness_le_four (ω : ℝ) {N_ITS : ℕ} (h1 : 1 ≤ N_ITS)
    (h4 : N_ITS ≤ 4) :
    adjustedTargetFreq ω N_ITS = 0 ∧
      ∀ ω_hat : ℝ, 0 < ω_hat →
        implicitAdjustedFreq ω (2 * Real.pi / (ω_hat * (N_ITS : ℝ))) ≠ ω_hat := by
  refine ⟨?_, fun ω_hat hω_hat ↦ ?_⟩
  · rw [adjustedTargetFreq_def]
    by_cases hN1 : N_ITS = 1
    · subst hN1; simp [Real.sin_pi]
    · have hnonpos : (1 - 2 * Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2) /
          Real.sin (Real.pi / (N_ITS : ℝ)) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (one_sub_two_sin_sq_nonpos_of_le_four (by omega) h4)
          (sq_nonneg _)
      rw [Real.sqrt_eq_zero_of_nonpos hnonpos, mul_zero]
  · have hNr_pos : (0 : ℝ) < N_ITS := by exact_mod_cast (by omega : 0 < N_ITS)
    have hNr_le : (N_ITS : ℝ) ≤ 4 := by exact_mod_cast h4
    have hlt := implicitAdjustedFreq_lt_pi_div_two_mul_dt ω
      (by positivity : 0 < 2 * Real.pi / (ω_hat * (N_ITS : ℝ)))
    have heq : Real.pi / (2 * (2 * Real.pi / (ω_hat * (N_ITS : ℝ)))) =
        ((N_ITS : ℝ) / 4) * ω_hat := by
      have hpi := Real.pi_ne_zero; field_simp; ring
    rw [heq] at hlt; nlinarith

end AdjustedTargetFrequency

/-! ### 6. Convergence to the Continuous Filter and 1D Dirichlet Laplacian Witness -/

section ConvergenceAndWitness

private lemma tendsto_inv_mul_trapezoidalCosSum {N : ℕ → ℕ} {ψ : ℕ → ℝ} {L : ℝ}
    (hN : ∀ᶠ k in Filter.atTop, 1 ≤ N k)
    (hψ : Filter.Tendsto ψ Filter.atTop (𝓝 0))
    (hNψ : Filter.Tendsto (fun k ↦ (N k : ℝ) * ψ k) Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun k ↦ (1 / (N k : ℝ)) * Real.trapezoidalCosSum (N k) (ψ k))
      Filter.atTop (𝓝 (Real.sinc L)) := by
  have hsmall : ∀ᶠ k in Filter.atTop, |ψ k| < Real.pi := by
    simpa [Real.dist_eq] using hψ.eventually (Metric.ball_mem_nhds 0 Real.pi_pos)
  have hhalf : Filter.Tendsto (fun k ↦ ψ k / 2) Filter.atTop (𝓝 0) := by
    simpa using hψ.div_const (2 : ℝ)
  have h2 : Filter.Tendsto (fun k ↦ Real.cos (ψ k / 2) / Real.sinc (ψ k / 2)) Filter.atTop
      (𝓝 1) := by
    have hdiv : Filter.Tendsto (fun k ↦ Real.cos (ψ k / 2) / Real.sinc (ψ k / 2)) Filter.atTop
        (𝓝 (Real.cos 0 / Real.sinc 0)) :=
      ((Real.continuous_cos.tendsto 0).comp hhalf).div
        ((Real.continuous_sinc.tendsto 0).comp hhalf) (by simp)
    simpa using hdiv
  have hlim : Filter.Tendsto
      (fun k ↦ Real.sinc ((N k : ℝ) * ψ k) * (Real.cos (ψ k / 2) / Real.sinc (ψ k / 2)))
      Filter.atTop (𝓝 (Real.sinc L)) := by
    simpa using ((Real.continuous_sinc.tendsto L).comp hNψ).mul h2
  refine hlim.congr' ?_
  filter_upwards [hN, hsmall] with k hNk hψk
  have hNk0 : (N k : ℝ) ≠ 0 := by positivity
  by_cases h0 : ψ k = 0
  · rw [h0, mul_zero, zero_div, Real.sinc_zero, Real.cos_zero, div_one, mul_one,
      Real.trapezoidalCosSum_of_mul_eq_two_pi_int hNk ⟨0, by ring⟩]; field_simp
  · have hsin : Real.sin (ψ k / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -(ψ k / 2)) (by linarith)
          (by linarith [(abs_lt.mp hψk).1, Real.pi_pos])
        rw [Real.sin_neg] at hpos; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [(abs_lt.mp hψk).2, Real.pi_pos])).ne'
    rw [Real.trapezoidalCosSum_eq_sin_mul_cos_div hNk hsin,
      Real.sinc_of_ne_zero (mul_ne_zero hNk0 h0),
      Real.sinc_of_ne_zero (div_ne_zero h0 two_ne_zero)]
    field_simp

/-- Convergence of the time-corrected discrete WaveHoltz filter to the continuous WaveHoltz filter
as the number of implicit time steps per period `N_ITS → ∞`. -/
theorem tendsto_correctedDiscreteWaveHoltzBeta {ω : ℝ} (hω : 0 < ω) {N_p : ℕ} (hNp : 1 ≤ N_p)
    (lam : ℝ) :
    Filter.Tendsto (fun N_ITS : ℕ ↦ correctedDiscreteWaveHoltzBeta ω N_p (N_p * N_ITS) lam)
      Filter.atTop (𝓝 (Real.cosineFilter ω ((N_p : ℝ) * (2 * Real.pi / ω)) (1 / 2) lam)) := by
  set T_f : ℝ := (N_p : ℝ) * (2 * Real.pi / ω)
  have hTf_pos : 0 < T_f := by positivity
  set N : ℕ → ℕ := fun k ↦ N_p * k
  set dt : ℕ → ℝ := fun k ↦ T_f / (N k : ℝ)
  set μ : ℕ → ℝ := fun k ↦ implicitAdjustedFreq lam (dt k)
  set α : ℕ → ℝ := fun k ↦ Real.optimalDiscreteFilterAlpha (ω * dt k)
  have hN1 : ∀ᶠ k in Filter.atTop, 1 ≤ N k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact Nat.mul_pos hNp hk
  have hdt_zero : Filter.Tendsto dt Filter.atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi / ω)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hNp0 : (N_p : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    simp only [dt, N, T_f, Nat.cast_mul]; field_simp
  have hdt_nhds : Filter.Tendsto dt Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdt_zero, by
      filter_upwards [hN1] with k hk; simp only [Set.mem_Ioi, dt]; positivity⟩
  have hμ : Filter.Tendsto μ Filter.atTop (𝓝 lam) :=
    (tendsto_implicitAdjustedFreq_zero lam).comp hdt_nhds
  have hα : Filter.Tendsto α Filter.atTop (𝓝 (1 / 2)) :=
    Real.tendsto_optimalDiscreteFilterAlpha_zero.comp (by simpa using hdt_zero.const_mul ω)
  have hterm : ∀ {f : ℕ → ℝ} {c : ℝ}, Filter.Tendsto f Filter.atTop (𝓝 c) →
      Filter.Tendsto (fun k ↦ (1 / (N k : ℝ)) * Real.trapezoidalCosSum (N k) (f k * dt k))
        Filter.atTop (𝓝 (Real.sinc (c * T_f))) := fun {f c} hf ↦
    tendsto_inv_mul_trapezoidalCosSum hN1 (by simpa using hf.mul hdt_zero)
      ((hf.mul_const T_f).congr' (by
        filter_upwards [hN1] with k hk
        have hNk0 : (N k : ℝ) ≠ 0 := by positivity
        simp only [dt]; field_simp))
  have hcomb := ((hterm ((tendsto_const_nhds (x := ω)).sub hμ)).add
    (hterm ((tendsto_const_nhds (x := ω)).add hμ))).sub (hα.mul (hterm hμ))
  rw [← Real.cosineFilter_eq_sinc ω hTf_pos.ne' (1 / 2) lam] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hN1] with k hk
  have hNk0 : (N k : ℝ) ≠ 0 := by positivity
  have hdt0 : dt k ≠ 0 := div_ne_zero hTf_pos.ne' hNk0
  rw [correctedDiscreteWaveHoltzBeta_def, discreteWaveHoltzBeta_def,
    Real.discreteCosineFilter_uniformTrap_eq hk hdt0 (mul_div_cancel₀ T_f hNk0).symm]
  simp only [μ, α, dt, N, T_f]; ring

/-- Concrete intended-domain witness: for the negative 1D finite-difference Dirichlet Laplacian,
the implicit step matrix is positive definite for every time step `dt`. -/
theorem posDef_implicitStepMatrix_neg_dirichletLaplacian1D (m : ℕ) {h : ℝ} (hh : h ≠ 0)
    (dt : ℝ) :
    (implicitStepMatrix (-Matrix.dirichletLaplacian1D m h) dt).PosDef := by
  refine posDef_implicitStepMatrix ?_ dt
  rw [neg_neg]
  exact (Matrix.posDef_dirichletLaplacian1D m hh).posSemidef

/-- Discrete sine modes are exact eigenvectors of `-Matrix.dirichletLaplacian1D m h`. -/
theorem neg_dirichletLaplacian1D_mulVec_discreteSineMode (m : ℕ) (h : ℝ) (k : Fin m) :
    (-Matrix.dirichletLaplacian1D m h) *ᵥ Matrix.discreteSineMode m k =
      -(((2 / h) * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))) ^ 2) •
        Matrix.discreteSineMode m k := by
  rw [neg_mulVec, Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec,
    Matrix.mulVec_poissonTridiag_discreteSineMode, smul_smul, ← neg_smul]
  congr 1; ring

/-- Concrete intended-domain spectral witness: `implicitEigenWaveMatrix` applied to the 1D
finite-difference Dirichlet Laplacian preserves every discrete sine eigenvector with zero
temporal error in the eigenvector. -/
theorem implicitEigenWaveMatrix_neg_dirichletLaplacian1D_discreteSineMode (m : ℕ) {h : ℝ}
    (hh : h ≠ 0) (k : Fin m) (ω : ℝ) (N_p N_t : ℕ) :
    let lam := (2 / h) * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))
    implicitEigenWaveMatrix (-Matrix.dirichletLaplacian1D m h) ω N_p N_t *ᵥ
        Matrix.discreteSineMode m k =
      correctedDiscreteWaveHoltzBeta ω N_p N_t lam • Matrix.discreteSineMode m k ∧
      Matrix.discreteSineMode m k ≠ 0 :=
  ⟨implicitEigenWaveMatrix_mulVec_eigenvector
      (posDef_implicitStepMatrix_neg_dirichletLaplacian1D m hh _).isUnit
      (neg_dirichletLaplacian1D_mulVec_discreteSineMode m h k),
    Matrix.discreteSineMode_ne_zero m k⟩

end ConvergenceAndWitness

end Papers.arxiv_2507_18282
