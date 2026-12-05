module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. McGinnis, Xinbo Li, Toshiyuki
   Ogawa, Yoichiro Mori, "Isochronal Phase Reduction and Speed Correction of a Pulse in a
   Stochastic Kinematic Model", arXiv:2508.09455 (v1), https://arxiv.org/abs/2508.09455v1, DOI:
   https://doi.org/10.1137/25m1787720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2508_09455.TorusCoordinates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise-Linear McKean–Keener Stationary Pulse and Multiplicative Noise

Piecewise-linear McKean caricature nonlinearity, voltage recovery branches, multiplicative noise
profile `h(w(ξ)) = e^{u(ξ)}`, analytic Keener wave speed `c(w)` and closed-form interface values,
explicit piecewise-exponential stationary traveling pulse on `AddCircle L`, and existence and
uniqueness of the period-matched wave speed `c₀`.

## Main declarations

* **McKean model, Erratum 4, and noise**: `mckeanNonlinearity`, `voltageBranchE`/`R`,
  `reactionE`/`R` with 1st/2nd derivatives, `line1016_printed_u_recovery_false`, `recoveredVoltage`,
  and `multNoiseProfile` (positivity, depolarization monotonicity).
* **Keener wave speed**: `keenerSpeed`, 1st/2nd derivatives, `strictAntiOn_keenerSpeed`,
  `interfaceValPlus`, `interfaceValMinus`, and closed-form inversion/uniqueness.
* **Stationary pulse & existence/uniqueness**: `relaxArcLength`, `excitedArcLength`, `pulsePeriod`,
  `stationaryPulseContMap`, `maxPulseSpeed`, `strictMonoOn_pulsePeriod`,
  `existsUnique_pulsePeriod_eq`, `exists_piecewiseLinear_stationaryPulse`, and
  `exists_benchmark_stationaryPulse` (`L = 10, α = 1/5, γ = 1/3`).

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`), Section 4 and
Figure 1 (lines 1002–1040, 1209–1228).

## Formalization Notes
Lines 1016 and 1034 write `u = g_E(w)`, `u = g_R(w)` for recovering `u` from `f_cub(u) - w = 0`,
conflating `g_E`/`g_R` with `1 - w`/`-w` (lines 1214–1218); see `line1016_printed_u_recovery_false`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open Set Filter Topology

/-! ### 1. McKean nonlinearity, voltage and reaction branches, Erratum 4, and noise profile -/
section McKeanModel

/-- Piecewise-linear McKean caricature of the cubic nonlinearity `f_cub(u)` with threshold `α`. -/
def mckeanNonlinearity (α u : ℝ) : ℝ := if u < α then -u else 1 - u
theorem mckeanNonlinearity_def (α u : ℝ) :
    mckeanNonlinearity α u = if u < α then -u else 1 - u := rfl
@[simp] theorem mckeanNonlinearity_of_lt {α u : ℝ} (h : u < α) :
    mckeanNonlinearity α u = -u := by simp [mckeanNonlinearity_def, h]
@[simp] theorem mckeanNonlinearity_of_le {α u : ℝ} (h : α ≤ u) :
    mckeanNonlinearity α u = 1 - u := by simp [mckeanNonlinearity_def, not_lt.mpr h]

/-- Stable excited voltage recovery branch `u = 1 - w` solving `f_cub(u) - w = 0` for `u > α`. -/
def voltageBranchE (w : ℝ) : ℝ := 1 - w
theorem voltageBranchE_def (w : ℝ) : voltageBranchE w = 1 - w := rfl
/-- Stable relaxation voltage recovery branch `u = -w` solving `f_cub(u) - w = 0` for `u < α`. -/
def voltageBranchR (w : ℝ) : ℝ := -w
theorem voltageBranchR_def (w : ℝ) : voltageBranchR w = -w := rfl
/-- For `w < 1 - α`, `voltageBranchE w = 1 - w` lies above `α` and solves `f_cub(u) - w = 0`. -/
theorem voltageBranchE_solves_mckean {α w : ℝ} (hw : w < 1 - α) :
    α < voltageBranchE w ∧ mckeanNonlinearity α (voltageBranchE w) - w = 0 := by
  have hgt : α < voltageBranchE w := by rw [voltageBranchE_def]; linarith
  exact ⟨hgt, by rw [mckeanNonlinearity_of_le hgt.le, voltageBranchE_def]; ring⟩

/-- For `-α < w`, `voltageBranchR w = -w` lies below `α` and solves `f_cub(u) - w = 0`. -/
theorem voltageBranchR_solves_mckean {α w : ℝ} (hw : -α < w) :
    voltageBranchR w < α ∧ mckeanNonlinearity α (voltageBranchR w) - w = 0 := by
  have hlt : voltageBranchR w < α := by rw [voltageBranchR_def]; linarith
  exact ⟨hlt, by rw [mckeanNonlinearity_of_lt hlt, voltageBranchR_def]; ring⟩

/-- Kinematic excited-region reaction branch `g_E(w) = 1 - (1 + γ) w` (with `β = 1`). -/
def reactionE (γ w : ℝ) : ℝ := 1 - (1 + γ) * w
theorem reactionE_def (γ w : ℝ) : reactionE γ w = 1 - (1 + γ) * w := rfl
/-- Kinematic relaxation-region reaction branch `g_R(w) = -(1 + γ) w` (with `β = 1`). -/
def reactionR (γ w : ℝ) : ℝ := -(1 + γ) * w
theorem reactionR_def (γ w : ℝ) : reactionR γ w = -(1 + γ) * w := rfl
theorem reactionE_eq_voltageBranchE_sub (γ w : ℝ) :
    reactionE γ w = voltageBranchE w - γ * w := by rw [reactionE_def, voltageBranchE_def]; ring
theorem reactionR_eq_voltageBranchR_sub (γ w : ℝ) :
    reactionR γ w = voltageBranchR w - γ * w := by rw [reactionR_def, voltageBranchR_def]; ring

/-- First derivative `g_E'(w) = -(1 + γ)` of the excited reaction branch. -/
theorem hasDerivAt_reactionE (γ w : ℝ) : HasDerivAt (reactionE γ) (-(1 + γ)) w := by
  unfold reactionE; simpa only [zero_sub, mul_one] using
    (hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_id' w).const_mul (1 + γ))

/-- First derivative `g_R'(w) = -(1 + γ)` of the relaxation reaction branch. -/
theorem hasDerivAt_reactionR (γ w : ℝ) : HasDerivAt (reactionR γ) (-(1 + γ)) w := by
  unfold reactionR; simpa only [mul_one] using (hasDerivAt_id' w).const_mul (-(1 + γ))
@[simp] theorem deriv_reactionE (γ w : ℝ) : deriv (reactionE γ) w = -(1 + γ) :=
  (hasDerivAt_reactionE γ w).deriv
@[simp] theorem deriv_reactionR (γ w : ℝ) : deriv (reactionR γ) w = -(1 + γ) :=
  (hasDerivAt_reactionR γ w).deriv
theorem hasDerivAt_deriv_reactionE (γ w : ℝ) : HasDerivAt (deriv (reactionE γ)) 0 w := by
  simpa only [funext (deriv_reactionE γ)] using hasDerivAt_const w (-(1 + γ))
theorem hasDerivAt_deriv_reactionR (γ w : ℝ) : HasDerivAt (deriv (reactionR γ)) 0 w := by
  simpa only [funext (deriv_reactionR γ)] using hasDerivAt_const w (-(1 + γ))

/-- Second derivative `g_E''(w) = 0` of the affine excited reaction branch. -/
theorem deriv_deriv_reactionE (γ w : ℝ) : deriv (deriv (reactionE γ)) w = 0 :=
  (hasDerivAt_deriv_reactionE γ w).deriv

/-- Second derivative `g_R''(w) = 0` of the affine relaxation reaction branch. -/
theorem deriv_deriv_reactionR (γ w : ℝ) : deriv (deriv (reactionR γ)) w = 0 :=
  (hasDerivAt_deriv_reactionR γ w).deriv

/-- Evaluating `f_cub(u) - w` at `g_E(w)` leaves residual `γ w ≠ 0` whenever `γ > 0`, `w ≠ 0`,
and `α < g_E(w)`. -/
theorem mckeanNonlinearity_reactionE_sub {α γ w : ℝ} (hγ : 0 < γ) (hw0 : w ≠ 0)
    (hw : α < reactionE γ w) : mckeanNonlinearity α (reactionE γ w) - w = γ * w ∧
      mckeanNonlinearity α (reactionE γ w) - w ≠ 0 := by
  have heq : mckeanNonlinearity α (reactionE γ w) - w = γ * w := by
    rw [mckeanNonlinearity_of_le hw.le, reactionE_def]; ring
  exact ⟨heq, heq ▸ mul_ne_zero hγ.ne' hw0⟩

/-- Evaluating `f_cub(u) - w` at `g_R(w)` leaves residual `γ w ≠ 0` whenever `γ > 0`, `w ≠ 0`,
and `g_R(w) < α`. -/
theorem mckeanNonlinearity_reactionR_sub {α γ w : ℝ} (hγ : 0 < γ) (hw0 : w ≠ 0)
    (hw : reactionR γ w < α) : mckeanNonlinearity α (reactionR γ w) - w = γ * w ∧
      mckeanNonlinearity α (reactionR γ w) - w ≠ 0 := by
  have heq : mckeanNonlinearity α (reactionR γ w) - w = γ * w := by
    rw [mckeanNonlinearity_of_lt hw, reactionR_def]; ring
  exact ⟨heq, heq ▸ mul_ne_zero hγ.ne' hw0⟩

/-- Counterexample to lines 1016 and 1034 of `main.tex` (`arXiv:2508.09455v1`, Erratum 4): at the
benchmark parameters `α = 1/5`, `γ = 1/3` and `w = 1/10`, `g_E(w)` and `g_R(w)` leave nonzero
residual `γ w`, whereas `voltageBranchE w = 1 - w` and `voltageBranchR w = -w` solve
`f_cub(u) - w = 0`. -/
theorem line1016_printed_u_recovery_false :
    ∃ α γ w : ℝ, α ∈ Ioo (0 : ℝ) (1 / 2) ∧ 0 < γ ∧ w ∈ Ioo (-α) (1 - α) ∧
      α < reactionE γ w ∧ reactionR γ w < α ∧
      mckeanNonlinearity α (reactionE γ w) - w = γ * w ∧
      mckeanNonlinearity α (reactionE γ w) - w ≠ 0 ∧
      mckeanNonlinearity α (reactionR γ w) - w = γ * w ∧
      mckeanNonlinearity α (reactionR γ w) - w ≠ 0 ∧
      mckeanNonlinearity α (voltageBranchE w) - w = 0 ∧
      mckeanNonlinearity α (voltageBranchR w) - w = 0 := by
  have hE : (1 / 5 : ℝ) < reactionE (1 / 3) (1 / 10) := by rw [reactionE_def]; norm_num
  have hR : reactionR (1 / 3) (1 / 10) < (1 / 5 : ℝ) := by rw [reactionR_def]; norm_num
  obtain ⟨hE1, hE2⟩ := mckeanNonlinearity_reactionE_sub (by norm_num) (by norm_num) hE
  obtain ⟨hR1, hR2⟩ := mckeanNonlinearity_reactionR_sub (by norm_num) (by norm_num) hR
  exact ⟨1 / 5, 1 / 3, 1 / 10, by norm_num, by norm_num, by norm_num, hE, hR, hE1, hE2, hR1, hR2,
    (voltageBranchE_solves_mckean (by norm_num)).2, (voltageBranchR_solves_mckean (by norm_num)).2⟩

section NoiseProfile
variable {L : ℝ} (hL : 0 < L)
/-- Decidability of membership in `excitedRegion hL xMinusStar xPlusStar` via `modL`. -/
scoped instance instDecidableMemExcitedRegion (xMinusStar xPlusStar ξ : AddCircle L) :
    Decidable (ξ ∈ excitedRegion hL xMinusStar xPlusStar) :=
  decidable_of_iff
    (0 < modL hL (ξ - xMinusStar) ∧ modL hL (ξ - xMinusStar) < modL hL (xPlusStar - xMinusStar))
    (excitedRegion_mem_iff_modL_sub hL xMinusStar xPlusStar ξ).symm

section NoiseDefs
variable (xMinusStar xPlusStar : AddCircle L) (w : AddCircle L → ℝ) (ξ : AddCircle L)
/-- Recovered voltage `u(ξ)` on `AddCircle L`: `1 - w(ξ)` on `E` and `-w(ξ)` outside `E`. -/
def recoveredVoltage : ℝ :=
  if ξ ∈ excitedRegion hL xMinusStar xPlusStar then voltageBranchE (w ξ) else voltageBranchR (w ξ)
theorem recoveredVoltage_def : recoveredVoltage hL xMinusStar xPlusStar w ξ =
    if ξ ∈ excitedRegion hL xMinusStar xPlusStar then voltageBranchE (w ξ)
    else voltageBranchR (w ξ) := rfl
/-- Multiplicative noise profile `h(w(ξ)) = e^{u(ξ)}` on `AddCircle L` (`e^{1-w}`/`e^{-w}`). -/
def multNoiseProfile : ℝ :=
  if ξ ∈ excitedRegion hL xMinusStar xPlusStar then Real.exp (1 - w ξ) else Real.exp (-w ξ)
theorem multNoiseProfile_def : multNoiseProfile hL xMinusStar xPlusStar w ξ =
    if ξ ∈ excitedRegion hL xMinusStar xPlusStar then Real.exp (1 - w ξ) else Real.exp (-w ξ) :=
  rfl

/-- `multNoiseProfile` equals `exp(recoveredVoltage ...)` everywhere on `AddCircle L`. -/
theorem multNoiseProfile_eq_exp_voltage : multNoiseProfile hL xMinusStar xPlusStar w ξ =
    Real.exp (recoveredVoltage hL xMinusStar xPlusStar w ξ) := by
  rw [multNoiseProfile_def, recoveredVoltage_def, voltageBranchE_def, voltageBranchR_def]
  split_ifs <;> rfl

/-- `multNoiseProfile` is strictly positive everywhere on `AddCircle L`. -/
theorem multNoiseProfile_pos : 0 < multNoiseProfile hL xMinusStar xPlusStar w ξ := by
  rw [multNoiseProfile_eq_exp_voltage]; exact Real.exp_pos _
end NoiseDefs

/-- On the excited arc `E_*`, `multNoiseProfile` evaluates to `exp(1 - w(ξ))`. -/
theorem multNoiseProfile_of_mem_excitedRegion {xMinusStar xPlusStar ξ : AddCircle L}
    (w : AddCircle L → ℝ) (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) :
    multNoiseProfile hL xMinusStar xPlusStar w ξ = Real.exp (1 - w ξ) := by
  simp [multNoiseProfile_def, hξ]

/-- On the relaxation arc `R_*`, `multNoiseProfile` evaluates to `exp(-w(ξ))`. -/
theorem multNoiseProfile_of_mem_relaxRegion {xMinusStar xPlusStar ξ : AddCircle L}
    (hne : xPlusStar ≠ xMinusStar) (w : AddCircle L → ℝ)
    (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) :
    multNoiseProfile hL xMinusStar xPlusStar w ξ = Real.exp (-w ξ) := by
  simp [multNoiseProfile_def, Set.disjoint_right.mp (disjoint_excitedRegion_relaxRegion hL hne) hξ]

/-- Strict depolarization monotonicity of `multNoiseProfile` (Section 4.4): at equal `w`-values,
the excited-arc noise amplitude `e^{1-w}` strictly exceeds the relaxation-arc amplitude `e^{-w}`. -/
theorem multNoiseProfile_excited_gt_relax {xMinusStar xPlusStar ξE ξR : AddCircle L}
    (hne : xPlusStar ≠ xMinusStar) (w : AddCircle L → ℝ)
    (hξE : ξE ∈ excitedRegion hL xMinusStar xPlusStar)
    (hξR : ξR ∈ relaxRegion hL xMinusStar xPlusStar) (hw : w ξE = w ξR) :
    multNoiseProfile hL xMinusStar xPlusStar w ξR <
      multNoiseProfile hL xMinusStar xPlusStar w ξE := by
  rw [multNoiseProfile_of_mem_excitedRegion hL w hξE,
    multNoiseProfile_of_mem_relaxRegion hL hne w hξR, hw]
  exact Real.exp_lt_exp.mpr (by linarith)
end NoiseProfile

/-- Scalar depolarization bound `exp(voltageBranchR v) < exp(voltageBranchE v)`. -/
theorem exp_voltageBranchR_lt_exp_voltageBranchE (v : ℝ) :
    Real.exp (voltageBranchR v) < Real.exp (voltageBranchE v) := by
  rw [voltageBranchR_def, voltageBranchE_def]; exact Real.exp_lt_exp.mpr (by linarith)
end McKeanModel

/-! ### 2. Keener wave speed function `c(w)` and closed-form interface values -/
section KeenerSpeed

/-- Analytic Keener interface wave speed function `c(w) = (1 - 2 α - 2 w) / √((α+w)(1-α-w))`. -/
def keenerSpeed (α w : ℝ) : ℝ := (1 - 2 * α - 2 * w) / Real.sqrt ((α + w) * (1 - α - w))
theorem keenerSpeed_def (α w : ℝ) :
    keenerSpeed α w = (1 - 2 * α - 2 * w) / Real.sqrt ((α + w) * (1 - α - w)) := rfl
/-- First derivative `c'(w) = -1 / (2 ((α + w)(1 - α - w))^{3/2})` of the Keener wave speed. -/
def keenerSpeedDeriv (α w : ℝ) : ℝ := -(1 / (2 * ((α + w) * (1 - α - w)) ^ ((3 : ℝ) / 2)))
theorem keenerSpeedDeriv_def (α w : ℝ) :
    keenerSpeedDeriv α w = -(1 / (2 * ((α + w) * (1 - α - w)) ^ ((3 : ℝ) / 2))) := rfl
/-- Second derivative `c''(w) = 3 (1 - 2 α - 2 w) / (4 ((α + w)(1 - α - w))^{5/2})`. -/
def keenerSpeedSecondDeriv (α w : ℝ) : ℝ :=
  3 * (1 - 2 * α - 2 * w) / (4 * ((α + w) * (1 - α - w)) ^ ((5 : ℝ) / 2))
theorem keenerSpeedSecondDeriv_def (α w : ℝ) : keenerSpeedSecondDeriv α w =
    3 * (1 - 2 * α - 2 * w) / (4 * ((α + w) * (1 - α - w)) ^ ((5 : ℝ) / 2)) := rfl

private lemma keenerRadicand_pos {α w : ℝ} (hw : w ∈ Ioo (-α) (1 - α)) :
    0 < (α + w) * (1 - α - w) := mul_pos (by linarith [hw.1]) (by linarith [hw.2])
private lemma hasDerivAt_keenerRadicand (α w : ℝ) :
    HasDerivAt (fun t ↦ (α + t) * (1 - α - t)) (1 - 2 * α - 2 * w) w := by
  convert ((hasDerivAt_const w α).fun_add (hasDerivAt_id' w)).fun_mul
    ((hasDerivAt_const w (1 - α)).fun_sub (hasDerivAt_id' w)) using 1; ring

/-- Antisymmetry `c(1 - 2 α - w) = -c(w)` of the Keener wave speed about `w = 1/2 - α`. -/
theorem keenerSpeed_symm (α w : ℝ) : keenerSpeed α (1 - 2 * α - w) = -keenerSpeed α w := by
  rw [keenerSpeed_def, keenerSpeed_def, ← neg_div]; congr 1 <;> [ring; (congr 1; ring)]

/-- Midpoint zero `c(1/2 - α) = 0` of the Keener wave speed. -/
theorem keenerSpeed_midpoint (α : ℝ) : keenerSpeed α (1 / 2 - α) = 0 := by
  rw [keenerSpeed_def, show 1 - 2 * α - 2 * (1 / 2 - α) = 0 by ring, zero_div]

/-- Exact first derivative `HasDerivAt (keenerSpeed α) (keenerSpeedDeriv α w) w` on `(-α, 1-α)`. -/
theorem hasDerivAt_keenerSpeed {α w : ℝ} (hw : w ∈ Ioo (-α) (1 - α)) :
    HasDerivAt (keenerSpeed α) (keenerSpeedDeriv α w) w := by
  set p := (α + w) * (1 - α - w); have hp : 0 < p := keenerRadicand_pos hw
  have hpH : 0 < p ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hp _
  have hn : HasDerivAt (fun t ↦ 1 - 2 * α - 2 * t) (-2) w := by
    simpa only [zero_sub, mul_one] using
      (hasDerivAt_const w (1 - 2 * α)).fun_sub ((hasDerivAt_id' w).const_mul 2)
  rw [show keenerSpeed α = fun t ↦ (1 - 2 * α - 2 * t) / ((α + t) * (1 - α - t)) ^ ((1 : ℝ) / 2)
    from funext fun _ ↦ by rw [keenerSpeed_def, Real.sqrt_eq_rpow]]
  have hsq : (p ^ ((1 : ℝ) / 2)) ^ 2 = p := by rw [sq, ← Real.rpow_add hp]; norm_num
  have hneg : p ^ ((1 : ℝ) / 2 - 1) = (p ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hp.le]
  have h32 : p ^ ((3 : ℝ) / 2) = p * p ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one]
  convert hn.fun_div ((hasDerivAt_keenerRadicand α w).rpow_const (p := (1 : ℝ) / 2)
    (Or.inl hp.ne')) hpH.ne' using 1
  rw [keenerSpeedDeriv_def, show (α + w) * (1 - α - w) = p from rfl, h32, hneg, hsq]
  have := hp.ne'; have := hpH.ne'; field_simp; rw [hsq]; dsimp only [p]; ring

/-- Strict negativity `c'(w) < 0` on `(-α, 1 - α)`. -/
theorem keenerSpeedDeriv_neg {α w : ℝ} (hw : w ∈ Ioo (-α) (1 - α)) :
    keenerSpeedDeriv α w < 0 :=
  neg_lt_zero.mpr (div_pos one_pos
    (mul_pos two_pos (Real.rpow_pos_of_pos (keenerRadicand_pos hw) _)))

/-- Strict antitonicity of the Keener wave speed `c(w)` on `(-α, 1 - α)`. -/
theorem strictAntiOn_keenerSpeed (α : ℝ) : StrictAntiOn (keenerSpeed α) (Ioo (-α) (1 - α)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (-α) (1 - α))
    (fun _ hw ↦ (hasDerivAt_keenerSpeed hw).continuousAt.continuousWithinAt) fun w hw ↦ ?_
  rw [interior_Ioo] at hw; rw [(hasDerivAt_keenerSpeed hw).deriv]; exact keenerSpeedDeriv_neg hw

/-- Exact second derivative `HasDerivAt (keenerSpeedDeriv α) (keenerSpeedSecondDeriv α w) w` on
`(-α, 1 - α)`. -/
theorem hasDerivAt_keenerSpeedDeriv {α w : ℝ} (hw : w ∈ Ioo (-α) (1 - α)) :
    HasDerivAt (keenerSpeedDeriv α) (keenerSpeedSecondDeriv α w) w := by
  set p := (α + w) * (1 - α - w); have hp : 0 < p := keenerRadicand_pos hw
  have hp1 : 0 < p ^ (((3 : ℝ) / 2) - 1) := Real.rpow_pos_of_pos hp _
  have hp3 : 0 < p ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hp _
  have hp5 : 0 < p ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hp _
  have hpow : (p ^ ((3 : ℝ) / 2)) ^ 2 = p ^ (((3 : ℝ) / 2) - 1) * p ^ ((5 : ℝ) / 2) := by
    rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; norm_num
  unfold keenerSpeedDeriv
  convert ((hasDerivAt_const w (1 : ℝ)).fun_div (((hasDerivAt_keenerRadicand α w).rpow_const
    (p := (3 : ℝ) / 2) (Or.inl hp.ne')).const_mul 2) (mul_pos two_pos hp3).ne').fun_neg using 1
  rw [keenerSpeedSecondDeriv_def, show (α + w) * (1 - α - w) = p from rfl, mul_pow, hpow]
  have := hp1.ne'; have := hp5.ne'; field_simp; ring

/-- Leading-interface recovery value `w_+(α, c₀)` solving `c(w_+) = c₀`. -/
def interfaceValPlus (α c₀ : ℝ) : ℝ := 1 / 2 - α - c₀ / (2 * Real.sqrt (c₀ ^ 2 + 4))
theorem interfaceValPlus_def (α c₀ : ℝ) :
    interfaceValPlus α c₀ = 1 / 2 - α - c₀ / (2 * Real.sqrt (c₀ ^ 2 + 4)) := rfl
/-- Trailing-interface recovery value `w_-(α, c₀)` solving `c(w_-) = -c₀`. -/
def interfaceValMinus (α c₀ : ℝ) : ℝ := 1 / 2 - α + c₀ / (2 * Real.sqrt (c₀ ^ 2 + 4))
theorem interfaceValMinus_def (α c₀ : ℝ) :
    interfaceValMinus α c₀ = 1 / 2 - α + c₀ / (2 * Real.sqrt (c₀ ^ 2 + 4)) := rfl
theorem interfaceValMinus_eq_symm (α c₀ : ℝ) :
    interfaceValMinus α c₀ = 1 - 2 * α - interfaceValPlus α c₀ := by
  rw [interfaceValMinus_def, interfaceValPlus_def]; ring

private lemma abs_speedRatio_lt_half (c₀ : ℝ) : |c₀ / (2 * Real.sqrt (c₀ ^ 2 + 4))| < 1 / 2 := by
  have hs : 0 < Real.sqrt (c₀ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos (mul_pos two_pos hs), div_lt_iff₀ (mul_pos two_pos hs)]
  have hlt : |c₀| < Real.sqrt (c₀ ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c₀) (by linarith)
  linarith

/-- Leading-interface value `w_+(α, c₀)` lies in the Keener domain `(-α, 1 - α)`. -/
theorem interfaceValPlus_mem_Ioo (α c₀ : ℝ) : interfaceValPlus α c₀ ∈ Ioo (-α) (1 - α) := by
  have h := abs_lt.mp (abs_speedRatio_lt_half c₀)
  rw [interfaceValPlus_def]; exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Trailing-interface value `w_-(α, c₀)` lies in the Keener domain `(-α, 1 - α)`. -/
theorem interfaceValMinus_mem_Ioo (α c₀ : ℝ) : interfaceValMinus α c₀ ∈ Ioo (-α) (1 - α) := by
  have h := abs_lt.mp (abs_speedRatio_lt_half c₀)
  rw [interfaceValMinus_def]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For positive speed `c₀ > 0`, `w_+(α, c₀) < w_-(α, c₀)`. -/
theorem interfaceValPlus_lt_interfaceValMinus (α : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    interfaceValPlus α c₀ < interfaceValMinus α c₀ := by
  have hpos := div_pos hc₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity : 0 < c₀ ^ 2 + 4)))
  rw [interfaceValPlus_def, interfaceValMinus_def]; linarith

/-- Exact leading-interface inversion `c(w_+(α, c₀)) = c₀`. -/
theorem keenerSpeed_interfaceValPlus (α c₀ : ℝ) : keenerSpeed α (interfaceValPlus α c₀) = c₀ := by
  have hq : 0 < c₀ ^ 2 + 4 := by positivity
  have hs : 0 < Real.sqrt (c₀ ^ 2 + 4) := Real.sqrt_pos.mpr hq
  have hrad : (α + interfaceValPlus α c₀) * (1 - α - interfaceValPlus α c₀) =
      (1 / Real.sqrt (c₀ ^ 2 + 4)) ^ 2 := by
    rw [interfaceValPlus_def]; have := hs.ne'; field_simp; nlinarith [Real.sq_sqrt hq.le]
  rw [keenerSpeed_def, hrad, Real.sqrt_sq (div_pos one_pos hs).le, interfaceValPlus_def]
  have := hs.ne'; field_simp; ring

/-- Exact trailing-interface inversion `c(w_-(α, c₀)) = -c₀`. -/
theorem keenerSpeed_interfaceValMinus (α c₀ : ℝ) :
    keenerSpeed α (interfaceValMinus α c₀) = -c₀ := by
  rw [interfaceValMinus_eq_symm, keenerSpeed_symm, keenerSpeed_interfaceValPlus]

/-- Uniqueness of the leading-interface solution `w = w_+(α, c₀)` in `(-α, 1 - α)`. -/
theorem eq_interfaceValPlus_of_keenerSpeed_eq {α c₀ w : ℝ} (hw : w ∈ Ioo (-α) (1 - α))
    (h : keenerSpeed α w = c₀) : w = interfaceValPlus α c₀ :=
  (strictAntiOn_keenerSpeed α).injOn hw (interfaceValPlus_mem_Ioo α c₀)
    (h.trans (keenerSpeed_interfaceValPlus α c₀).symm)

/-- Uniqueness of the trailing-interface solution `w = w_-(α, c₀)` in `(-α, 1 - α)`. -/
theorem eq_interfaceValMinus_of_keenerSpeed_eq {α c₀ w : ℝ} (hw : w ∈ Ioo (-α) (1 - α))
    (h : keenerSpeed α w = -c₀) : w = interfaceValMinus α c₀ :=
  (strictAntiOn_keenerSpeed α).injOn hw (interfaceValMinus_mem_Ioo α c₀)
    (h.trans (keenerSpeed_interfaceValMinus α c₀).symm)
end KeenerSpeed

/-! ### 3. Explicit piecewise-exponential stationary pulse and existence theorem -/
section StationaryPulse

/-- Relaxation arc length `L_R(α, γ, c₀) = (c₀ / (1 + γ)) log(w_- / w_+)`. -/
def relaxArcLength (α γ c₀ : ℝ) : ℝ :=
  c₀ / (1 + γ) * Real.log (interfaceValMinus α c₀ / interfaceValPlus α c₀)
theorem relaxArcLength_def (α γ c₀ : ℝ) : relaxArcLength α γ c₀ =
    c₀ / (1 + γ) * Real.log (interfaceValMinus α c₀ / interfaceValPlus α c₀) := rfl
/-- Excited arc length `L_E(α, γ, c₀) = (c₀/(1+γ)) log((M - w_+)/(M - w_-))`, `M = 1/(1+γ)`. -/
def excitedArcLength (α γ c₀ : ℝ) : ℝ :=
  c₀ / (1 + γ) * Real.log
    ((1 / (1 + γ) - interfaceValPlus α c₀) / (1 / (1 + γ) - interfaceValMinus α c₀))
theorem excitedArcLength_def (α γ c₀ : ℝ) : excitedArcLength α γ c₀ = c₀ / (1 + γ) * Real.log
    ((1 / (1 + γ) - interfaceValPlus α c₀) / (1 / (1 + γ) - interfaceValMinus α c₀)) := rfl
/-- Total period `L_R(α, γ, c₀) + L_E(α, γ, c₀)` matched by the stationary pulse at speed `c₀`. -/
def pulsePeriod (α γ c₀ : ℝ) : ℝ := relaxArcLength α γ c₀ + excitedArcLength α γ c₀
theorem pulsePeriod_def (α γ c₀ : ℝ) :
    pulsePeriod α γ c₀ = relaxArcLength α γ c₀ + excitedArcLength α γ c₀ := rfl

/-- Positivity `0 < L_R(α, γ, c₀)` of the relaxation arc length. -/
theorem relaxArcLength_pos {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hPos : 0 < interfaceValPlus α c₀) : 0 < relaxArcLength α γ c₀ :=
  mul_pos (div_pos hc₀ (by linarith))
    (Real.log_pos ((one_lt_div hPos).mpr (interfaceValPlus_lt_interfaceValMinus α hc₀)))

/-- Positivity `0 < L_E(α, γ, c₀)` of the excited arc length. -/
theorem excitedArcLength_pos {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hLt : interfaceValMinus α c₀ < 1 / (1 + γ)) : 0 < excitedArcLength α γ c₀ :=
  mul_pos (div_pos hc₀ (by linarith)) (Real.log_pos ((one_lt_div (sub_pos.mpr hLt)).mpr
    (by linarith [interfaceValPlus_lt_interfaceValMinus α hc₀])))

/-- Positivity `0 < pulsePeriod α γ c₀` of the total period. -/
theorem pulsePeriod_pos {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hPos : 0 < interfaceValPlus α c₀) (hLt : interfaceValMinus α c₀ < 1 / (1 + γ)) :
    0 < pulsePeriod α γ c₀ :=
  add_pos (relaxArcLength_pos hc₀ hγ hPos) (excitedArcLength_pos hc₀ hγ hLt)

/-- Strict inequality `L_R(α, γ, c₀) < pulsePeriod α γ c₀`. -/
theorem relaxArcLength_lt_pulsePeriod {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hLt : interfaceValMinus α c₀ < 1 / (1 + γ)) : relaxArcLength α γ c₀ < pulsePeriod α γ c₀ := by
  rw [pulsePeriod_def]; linarith [excitedArcLength_pos hc₀ hγ hLt]

/-- Piecewise-exponential stationary pulse profile on `ℝ` (`x_{+,*} = 0`, trailing `xMinusStar`). -/
def stationaryPulseReal (α γ c₀ xMinusStar r : ℝ) : ℝ :=
  if r ≤ xMinusStar then interfaceValPlus α c₀ * Real.exp (((1 + γ) / c₀) * r)
  else 1 / (1 + γ) - (1 / (1 + γ) - interfaceValMinus α c₀) *
    Real.exp (((1 + γ) / c₀) * (r - xMinusStar))
theorem stationaryPulseReal_def (α γ c₀ xMinusStar r : ℝ) :
    stationaryPulseReal α γ c₀ xMinusStar r =
      if r ≤ xMinusStar then interfaceValPlus α c₀ * Real.exp (((1 + γ) / c₀) * r)
      else 1 / (1 + γ) - (1 / (1 + γ) - interfaceValMinus α c₀) *
        Real.exp (((1 + γ) / c₀) * (r - xMinusStar)) := rfl
/-- Descent of `stationaryPulseReal` to `AddCircle L` via `modL hL`. -/
def stationaryPulseCircle {L : ℝ} (hL : 0 < L) (α γ c₀ xMinusStar : ℝ) (ξ : AddCircle L) : ℝ :=
  stationaryPulseReal α γ c₀ xMinusStar (modL hL ξ)
theorem stationaryPulseCircle_def {L : ℝ} (hL : 0 < L) (α γ c₀ xMinusStar : ℝ) (ξ : AddCircle L) :
    stationaryPulseCircle hL α γ c₀ xMinusStar ξ =
      stationaryPulseReal α γ c₀ xMinusStar (modL hL ξ) := rfl

/-- Points in `(0, xMinusStar)` project into the relaxation arc `R_{(x_{-,*}, 0)}`. -/
theorem coe_mem_relaxRegion_zero {L xMinusStar r : ℝ} (hL : 0 < L) (hx : xMinusStar ∈ Ioo 0 L)
    (hr : r ∈ Ioo 0 xMinusStar) :
    (r : AddCircle L) ∈ relaxRegion hL (xMinusStar : AddCircle L) 0 := by
  rw [relaxRegion_mem_iff_modL_sub, sub_zero, sub_zero,
    modL_coe_of_mem hL ⟨hr.1.le, hr.2.trans hx.2⟩, modL_coe_of_mem hL ⟨hx.1.le, hx.2⟩]; exact hr

/-- Points in `(xMinusStar, L)` project into the excited arc `E_{(x_{-,*}, 0)}`. -/
theorem coe_mem_excitedRegion_zero {L xMinusStar r : ℝ} (hL : 0 < L) (hx : xMinusStar ∈ Ioo 0 L)
    (hr : r ∈ Ioo xMinusStar L) :
    (r : AddCircle L) ∈ excitedRegion hL (xMinusStar : AddCircle L) 0 := by
  have hne : (xMinusStar : AddCircle L) ≠ 0 := by
    rw [← modL_pos_iff hL, modL_coe_of_mem hL ⟨hx.1.le, hx.2⟩]; exact hx.1
  rw [excitedRegion_mem_iff_modL_sub, ← QuotientAddGroup.mk_sub, zero_sub,
    modL_neg_of_ne_zero hL hne, modL_coe_of_mem hL ⟨hx.1.le, hx.2⟩,
    modL_coe_of_mem hL ⟨by linarith [hr.1], by linarith [hr.2, hx.1]⟩]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

private lemma exp_cancel_scale {γ c₀ a b : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ) (ha : 0 < a)
    (hb : 0 < b) : b * Real.exp (((1 + γ) / c₀) * (c₀ / (1 + γ) * Real.log (a / b))) = a := by
  have : 1 + γ ≠ 0 := by linarith
  have := hc₀.ne'
  rw [show (1 + γ) / c₀ * (c₀ / (1 + γ) * Real.log (a / b)) = Real.log (a / b) by field_simp,
    Real.exp_log (div_pos ha hb), mul_div_cancel₀ _ hb.ne']

/-- Evaluation of `stationaryPulseReal` at the leading interface `r = 0`. -/
theorem stationaryPulseReal_zero {α γ c₀ xMinusStar : ℝ} (hx : 0 ≤ xMinusStar) :
    stationaryPulseReal α γ c₀ xMinusStar 0 = interfaceValPlus α c₀ := by
  simp [stationaryPulseReal_def, hx]

/-- Evaluation of `stationaryPulseReal` at the trailing interface `r = L_R(α, γ, c₀)`. -/
theorem stationaryPulseReal_relaxArcLength {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hPos : 0 < interfaceValPlus α c₀) :
    stationaryPulseReal α γ c₀ (relaxArcLength α γ c₀) (relaxArcLength α γ c₀) =
      interfaceValMinus α c₀ := by
  simp only [stationaryPulseReal_def, le_refl, ↓reduceIte, relaxArcLength_def]
  exact exp_cancel_scale hc₀ hγ (hPos.trans (interfaceValPlus_lt_interfaceValMinus α hc₀)) hPos

/-- Periodicity matching of `stationaryPulseReal` at `r = pulsePeriod α γ c₀`. -/
theorem stationaryPulseReal_pulsePeriod {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hLt : interfaceValMinus α c₀ < 1 / (1 + γ)) :
    stationaryPulseReal α γ c₀ (relaxArcLength α γ c₀) (pulsePeriod α γ c₀) =
      interfaceValPlus α c₀ := by
  rw [stationaryPulseReal_def,
    ite_eq_right (not_le_of_gt (relaxArcLength_lt_pulsePeriod hc₀ hγ hLt)), pulsePeriod_def,
    add_sub_cancel_left, excitedArcLength_def, exp_cancel_scale hc₀ hγ
      (by linarith [interfaceValPlus_lt_interfaceValMinus α hc₀]) (sub_pos.mpr hLt)]; ring

/-- Global continuity of `stationaryPulseReal` on `ℝ` across the trailing interface `L_R`. -/
theorem continuous_stationaryPulseReal {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hPos : 0 < interfaceValPlus α c₀) :
    Continuous (stationaryPulseReal α γ c₀ (relaxArcLength α γ c₀)) := by
  refine Continuous.if_le
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))))
    continuous_id continuous_const fun r hr ↦ ?_
  subst hr; have hval := stationaryPulseReal_relaxArcLength hc₀ hγ hPos
  simp only [stationaryPulseReal_def, le_refl, ↓reduceIte] at hval
  rw [hval, sub_self, mul_zero, Real.exp_zero, mul_one]; ring

section PulseOnCircle
variable {L : ℝ} (hL : 0 < L) {α γ c₀ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
  (hPos : 0 < interfaceValPlus α c₀)
include hc₀ hγ hPos
/-- Evaluation of `stationaryPulseCircle` at `x_{+,*} = 0`. -/
theorem stationaryPulseCircle_zero :
    stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) 0 = interfaceValPlus α c₀ := by
  rw [stationaryPulseCircle_def, modL_zero,
    stationaryPulseReal_zero (relaxArcLength_pos hc₀ hγ hPos).le]

variable (hLt : interfaceValMinus α c₀ < 1 / (1 + γ))
include hLt

/-- Global continuity of the period-matched stationary pulse on `AddCircle L`. -/
theorem continuous_stationaryPulseCircle (hPer : pulsePeriod α γ c₀ = L) :
    Continuous (stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀)) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hends : stationaryPulseReal α γ c₀ (relaxArcLength α γ c₀) 0 =
      stationaryPulseReal α γ c₀ (relaxArcLength α γ c₀) L := by
    rw [← hPer, stationaryPulseReal_zero (relaxArcLength_pos hc₀ hγ hPos).le,
      stationaryPulseReal_pulsePeriod hc₀ hγ hLt]
  convert AddCircle.liftIco_zero_continuous hends
    (continuous_stationaryPulseReal hc₀ hγ hPos).continuousOn using 1
  ext ξ; rw [← coe_modL hL ξ, AddCircle.liftIco_zero_coe_apply ⟨modL_nonneg hL ξ, modL_lt hL ξ⟩,
    stationaryPulseCircle_def, modL_coe_of_mem hL ⟨modL_nonneg hL ξ, modL_lt hL ξ⟩]
/-- Bundled continuous map `w_* ∈ C(AddCircle L, ℝ)` for the period-matched stationary pulse. -/
def stationaryPulseContMap (hPer : pulsePeriod α γ c₀ = L) : C(AddCircle L, ℝ) :=
  ⟨stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀),
    continuous_stationaryPulseCircle hL hc₀ hγ hPos hLt hPer⟩
@[simp] theorem stationaryPulseContMap_apply (hPer : pulsePeriod α γ c₀ = L) (ξ : AddCircle L) :
    stationaryPulseContMap hL hc₀ hγ hPos hLt hPer ξ =
      stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) ξ := rfl

/-- Evaluation of `stationaryPulseCircle` at the trailing interface `x_{-,*} = L_R`. -/
theorem stationaryPulseCircle_relaxArcLength (hPer : pulsePeriod α γ c₀ = L) :
    stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) (relaxArcLength α γ c₀ : AddCircle L) =
      interfaceValMinus α c₀ := by
  rw [stationaryPulseCircle_def, modL_coe_of_mem hL
      ⟨(relaxArcLength_pos hc₀ hγ hPos).le, hPer ▸ relaxArcLength_lt_pulsePeriod hc₀ hγ hLt⟩,
    stationaryPulseReal_relaxArcLength hc₀ hγ hPos]

/-- Exact relaxation-region stationary ODE `c₀ w_*' + g_R(w_*) = 0` (`w_*' > 0`) on `(0, L_R)`. -/
theorem hasDerivAt_stationaryPulseCircle_relax {r : ℝ} (hPer : pulsePeriod α γ c₀ = L)
    (hr : r ∈ Ioo 0 (relaxArcLength α γ c₀)) :
    HasDerivAt (fun s : ℝ ↦
        stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) (s : AddCircle L))
      (-reactionR γ (stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) (r : AddCircle L)) /
        c₀) r ∧
      0 < -reactionR γ (stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) (r : AddCircle L)) /
        c₀ := by
  set xM := relaxArcLength α γ c₀
  have hxL : xM < L := hPer ▸ relaxArcLength_lt_pulsePeriod hc₀ hγ hLt
  have hval : ∀ s ∈ Ioo 0 xM, stationaryPulseCircle hL α γ c₀ xM (s : AddCircle L) =
      interfaceValPlus α c₀ * Real.exp (((1 + γ) / c₀) * s) := fun s hs ↦ by
    rw [stationaryPulseCircle_def, modL_coe_of_mem hL ⟨hs.1.le, hs.2.trans hxL⟩,
      stationaryPulseReal_def]; simp [hs.2.le]
  have hlin : HasDerivAt (fun s : ℝ ↦ ((1 + γ) / c₀) * s) ((1 + γ) / c₀) r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul ((1 + γ) / c₀)
  have heq : interfaceValPlus α c₀ * (Real.exp (((1 + γ) / c₀) * r) * ((1 + γ) / c₀)) =
      -reactionR γ (stationaryPulseCircle hL α γ c₀ xM (r : AddCircle L)) / c₀ := by
    rw [hval r hr, reactionR_def]; ring
  rw [← heq]; exact ⟨((hlin.exp).const_mul _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hval),
    mul_pos hPos (mul_pos (Real.exp_pos _) (div_pos (by linarith) hc₀))⟩

/-- Exact excited-region stationary ODE `c₀ w_*' + g_E(w_*) = 0` with `w_*' < 0` on `(L_R, L)`. -/
theorem hasDerivAt_stationaryPulseCircle_excited {r : ℝ} (hr : r ∈ Ioo (relaxArcLength α γ c₀) L) :
    HasDerivAt (fun s : ℝ ↦
        stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) (s : AddCircle L))
      (-reactionE γ (stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) (r : AddCircle L)) /
        c₀) r ∧
      -reactionE γ (stationaryPulseCircle hL α γ c₀ (relaxArcLength α γ c₀) (r : AddCircle L)) /
        c₀ < 0 := by
  set xM := relaxArcLength α γ c₀; set M := 1 / (1 + γ)
  have hval : ∀ s ∈ Ioo xM L, stationaryPulseCircle hL α γ c₀ xM (s : AddCircle L) =
      M - (M - interfaceValMinus α c₀) * Real.exp (((1 + γ) / c₀) * (s - xM)) := fun s hs ↦ by
    rw [stationaryPulseCircle_def, modL_coe_of_mem hL ⟨((relaxArcLength_pos hc₀ hγ hPos).trans
      hs.1).le, hs.2⟩, stationaryPulseReal_def]; simp [not_le_of_gt hs.1, M]
  have hlin : HasDerivAt (fun s : ℝ ↦ ((1 + γ) / c₀) * (s - xM)) ((1 + γ) / c₀) r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).sub_const xM).const_mul ((1 + γ) / c₀)
  have hder := (hasDerivAt_const r M).fun_sub ((hlin.exp).const_mul (M - interfaceValMinus α c₀))
  have heq : 0 - (M - interfaceValMinus α c₀) * (Real.exp (((1 + γ) / c₀) * (r - xM)) *
        ((1 + γ) / c₀)) =
      -reactionE γ (stationaryPulseCircle hL α γ c₀ xM (r : AddCircle L)) / c₀ := by
    rw [hval r hr, reactionE_def]; dsimp only [M]
    have : 1 + γ ≠ 0 := by linarith
    have := hc₀.ne'; field_simp; ring
  rw [← heq]; exact ⟨hder.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr)
    hval), by rw [zero_sub]; exact neg_lt_zero.mpr (mul_pos (sub_pos.mpr hLt)
      (mul_pos (Real.exp_pos _) (div_pos (by linarith) hc₀)))⟩
end PulseOnCircle

/-- Maximum admissible speed `c_max(α, γ)` keeping `w_+ > 0` and `w_- < 1 / (1 + γ)`. -/
def maxPulseSpeed (α γ : ℝ) : ℝ :=
  let δ := min (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α))
  4 * δ / Real.sqrt (1 - 4 * δ ^ 2)
theorem maxPulseSpeed_def (α γ : ℝ) :
    maxPulseSpeed α γ =
      let δ := min (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α))
      4 * δ / Real.sqrt (1 - 4 * δ ^ 2) := rfl

private lemma speedRatio_strictMono_nonneg {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) :
    c₁ / (2 * Real.sqrt (c₁ ^ 2 + 4)) < c₂ / (2 * Real.sqrt (c₂ ^ 2 + 4)) := by
  have hs₁ : 0 < Real.sqrt (c₁ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hs₂ : 0 < Real.sqrt (c₂ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ (mul_pos two_pos hs₁) (mul_pos two_pos hs₂)]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (hc₁.trans hlt.le) (mul_pos two_pos hs₁).le) ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]; nlinarith
private lemma continuous_speedRatio : Continuous (fun c : ℝ ↦ c / (2 * Real.sqrt (c ^ 2 + 4))) :=
  continuous_id.div (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add
    continuous_const))) fun _ ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))).ne'
private lemma continuousAt_pulsePeriod {α γ c₀ : ℝ} (hwp : 0 < interfaceValPlus α c₀)
    (hwm : 0 < interfaceValMinus α c₀) (hnum : 0 < 1 / (1 + γ) - interfaceValPlus α c₀)
    (hden : 0 < 1 / (1 + γ) - interfaceValMinus α c₀) : ContinuousAt (pulsePeriod α γ) c₀ :=
  have hP : Continuous (interfaceValPlus α) := continuous_const.sub continuous_speedRatio
  have hM : Continuous (interfaceValMinus α) := continuous_const.add continuous_speedRatio
  ((continuous_id.div_const (1 + γ)).continuousAt.mul ((hM.continuousAt.div hP.continuousAt
    hwp.ne').log (by dsimp only [Pi.div_apply]; exact (div_pos hwm hwp).ne'))).add
  ((continuous_id.div_const (1 + γ)).continuousAt.mul (((continuousAt_const.sub hP.continuousAt
    ).div (continuousAt_const.sub hM.continuousAt) (by dsimp only [Pi.sub_apply]; exact hden.ne')
    ).log (by dsimp only [Pi.div_apply, Pi.sub_apply]; exact (div_pos hnum hden).ne')))
private lemma tendsto_arcLength_atTop {cMax γ : ℝ} {num den : ℝ → ℝ} (hcMax : 0 < cMax) (hγ : 0 < γ)
    (hnumC : Continuous num) (hdenC : Continuous den) (hLnum : 0 < num cMax) (hden0 : den cMax = 0)
    (hdenPos : ∀ c ∈ Ioo 0 cMax, 0 < den c) :
    Tendsto (fun c ↦ c / (1 + γ) * Real.log (num c / den c)) (𝓝[<] cMax) atTop := by
  have hden : Tendsto den (𝓝[<] cMax) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within den
      (by rw [← hden0]; exact hdenC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hcMax) hdenPos)
  have hquot : Tendsto (fun c ↦ num c / den c) (𝓝[<] cMax) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using Filter.Tendsto.pos_mul_atTop hLnum
      (hnumC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_inv_nhdsGT_zero.comp hden)
  exact Filter.Tendsto.pos_mul_atTop (div_pos hcMax (by linarith))
    ((continuous_id.div_const (1 + γ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Real.tendsto_log_atTop.comp hquot)

section PulseExistence
variable {α γ : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hγα : 1 / 2 - α < 1 / (1 + γ))
include hα hγα
private lemma delta_bounds :
    0 < min (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α)) ∧
      min (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α)) < 1 / 2 :=
  ⟨lt_min (by linarith [hα.2]) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith [hα.1])⟩
private lemma speedRatio_at_maxPulseSpeed :
    maxPulseSpeed α γ / (2 * Real.sqrt (maxPulseSpeed α γ ^ 2 + 4)) =
      min (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α)) := by
  rw [maxPulseSpeed_def]; dsimp only
  set δ := min (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α))
  obtain ⟨hδ0, hδh⟩ := delta_bounds hα hγα; have h1m : 0 < 1 - 4 * δ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - 4 * δ ^ 2) := Real.sqrt_pos.mpr h1m
  have hsq : (4 * δ / Real.sqrt (1 - 4 * δ ^ 2)) ^ 2 + 4 = (2 / Real.sqrt (1 - 4 * δ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt h1m.le]; have := h1m.ne'; field_simp; ring
  rw [hsq, Real.sqrt_sq (div_pos two_pos hs).le]; have := hs.ne'; field_simp; ring

/-- Positivity `0 < c_max(α, γ)` of the maximum admissible stationary pulse speed. -/
theorem maxPulseSpeed_pos : 0 < maxPulseSpeed α γ := by
  obtain ⟨hδ0, hδh⟩ := delta_bounds hα hγα
  rw [maxPulseSpeed_def]; exact div_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))

/-- For `c₀ ∈ (0, c_max(α, γ))`, the leading-interface value satisfies `w_+(α, c₀) > 0`. -/
theorem interfaceValPlus_pos_of_mem_Ioo {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 0 (maxPulseSpeed α γ)) :
    0 < interfaceValPlus α c₀ := by
  have hrat := speedRatio_strictMono_nonneg hc₀.1.le hc₀.2
  rw [speedRatio_at_maxPulseSpeed hα hγα] at hrat
  rw [interfaceValPlus_def]; linarith [min_le_left (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α))]

/-- For `c₀ ∈ (0, c_max(α, γ))`, the trailing-interface value satisfies `w_-(α, c₀) < 1/(1+γ)`. -/
theorem interfaceValMinus_lt_inv_of_mem_Ioo {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 0 (maxPulseSpeed α γ)) :
    interfaceValMinus α c₀ < 1 / (1 + γ) := by
  have hrat := speedRatio_strictMono_nonneg hc₀.1.le hc₀.2
  rw [speedRatio_at_maxPulseSpeed hα hγα] at hrat
  rw [interfaceValMinus_def]; linarith [min_le_right (1 / 2 - α) (1 / (1 + γ) - (1 / 2 - α))]

/-- Continuity of `pulsePeriod α γ` on the admissible speed interval `(0, c_max(α, γ))`. -/
theorem continuousOn_pulsePeriod :
    ContinuousOn (pulsePeriod α γ) (Ioo 0 (maxPulseSpeed α γ)) := fun _ hc₀ ↦ by
  have hwp := interfaceValPlus_pos_of_mem_Ioo hα hγα hc₀
  exact (continuousAt_pulsePeriod hwp (hwp.trans (interfaceValPlus_lt_interfaceValMinus α hc₀.1))
    (by linarith [interfaceValPlus_lt_interfaceValMinus α hc₀.1,
      interfaceValMinus_lt_inv_of_mem_Ioo hα hγα hc₀])
    (sub_pos.mpr (interfaceValMinus_lt_inv_of_mem_Ioo hα hγα hc₀))).continuousWithinAt

/-- Small-speed limit `pulsePeriod α γ c₀ → 0` as `c₀ → 0⁺`. -/
theorem tendsto_pulsePeriod_nhdsGT_zero : Tendsto (pulsePeriod α γ) (𝓝[>] 0) (𝓝 0) := by
  have hwp0 : interfaceValPlus α 0 = 1 / 2 - α := by simp [interfaceValPlus_def]
  have hwm0 : interfaceValMinus α 0 = 1 / 2 - α := by simp [interfaceValMinus_def]
  have hcont : ContinuousAt (pulsePeriod α γ) 0 := continuousAt_pulsePeriod
    (by rw [hwp0]; linarith [hα.2]) (by rw [hwm0]; linarith [hα.2])
    (by rw [hwp0]; linarith) (by rw [hwm0]; linarith)
  have h0 : pulsePeriod α γ 0 = 0 := by
    simp [pulsePeriod_def, relaxArcLength_def, excitedArcLength_def]
  exact (show Tendsto (pulsePeriod α γ) (𝓝 0) (𝓝 0) by
    simpa only [h0] using hcont.tendsto).mono_left nhdsWithin_le_nhds
end PulseExistence

/-- Divergence `pulsePeriod α γ c₀ → +∞` as `c₀ → c_max(α, γ)⁻`. -/
theorem tendsto_pulsePeriod_nhdsLT_maxPulseSpeed {α γ : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hγ : 0 < γ) (hγα : 1 / 2 - α < 1 / (1 + γ)) :
    Tendsto (pulsePeriod α γ) (𝓝[<] (maxPulseSpeed α γ)) atTop := by
  set cMax := maxPulseSpeed α γ; have hcMax : 0 < cMax := maxPulseSpeed_pos hα hγα
  have hev : ∀ᶠ c in 𝓝[<] cMax, c ∈ Ioo 0 cMax := Ioo_mem_nhdsLT hcMax
  have hrat := speedRatio_at_maxPulseSpeed hα hγα
  have hP : Continuous (interfaceValPlus α) := continuous_const.sub continuous_speedRatio
  have hM : Continuous (interfaceValMinus α) := continuous_const.add continuous_speedRatio
  by_cases hle : 1 / 2 - α ≤ 1 / (1 + γ) - (1 / 2 - α)
  · have hmin := min_eq_left hle
    exact Filter.tendsto_atTop_mono' _ (hev.mono fun _ hc ↦ by
      have := excitedArcLength_pos hc.1 hγ (interfaceValMinus_lt_inv_of_mem_Ioo hα hγα hc)
      rw [pulsePeriod_def, relaxArcLength_def]; linarith)
      (tendsto_arcLength_atTop hcMax hγ hM hP (by rw [interfaceValMinus_def, hrat, hmin]; linarith
        [hα.2]) (by rw [interfaceValPlus_def, hrat, hmin, sub_self])
        fun _ hc ↦ interfaceValPlus_pos_of_mem_Ioo hα hγα hc)
  · have hmin := min_eq_right (le_of_not_ge hle)
    exact Filter.tendsto_atTop_mono' _ (hev.mono fun _ hc ↦ by
      have := relaxArcLength_pos hc.1 hγ (interfaceValPlus_pos_of_mem_Ioo hα hγα hc)
      rw [pulsePeriod_def, excitedArcLength_def]; linarith)
      (tendsto_arcLength_atTop (num := fun c ↦ 1 / (1 + γ) - interfaceValPlus α c)
        (den := fun c ↦ 1 / (1 + γ) - interfaceValMinus α c) hcMax hγ (continuous_const.sub hP)
        (continuous_const.sub hM) (by rw [interfaceValPlus_def, hrat, hmin]; linarith)
        (by rw [interfaceValMinus_def, hrat, hmin]; ring)
        fun _ hc ↦ sub_pos.mpr (interfaceValMinus_lt_inv_of_mem_Ioo hα hγα hc))

/-- Intermediate-value existence of a period-matched wave speed `c₀ ∈ (0, c_max(α, γ))` for any
domain length `L > 0`. -/
theorem exists_pulsePeriod_eq {L α γ : ℝ} (hL : 0 < L) (hα : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hγ : 0 < γ) (hγα : 1 / 2 - α < 1 / (1 + γ)) :
    ∃ c₀ ∈ Ioo 0 (maxPulseSpeed α γ), pulsePeriod α γ c₀ = L := by
  obtain ⟨c₁, hc₁, hlt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (maxPulseSpeed_pos hα hγα))
    ((tendsto_pulsePeriod_nhdsGT_zero hα hγα).eventually (Iio_mem_nhds hL))).exists
  obtain ⟨c₂, hc₂, hgt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hc₁.2)
    ((tendsto_pulsePeriod_nhdsLT_maxPulseSpeed hα hγ hγα).eventually (Ioi_mem_atTop L))).exists
  obtain ⟨c₀, hc₀, heq⟩ := intermediate_value_Ioo hc₂.1.le
    ((continuousOn_pulsePeriod hα hγα).mono fun _ h ↦ ⟨hc₁.1.trans_le h.1, h.2.trans_lt hc₂.2⟩)
    ⟨hlt, hgt⟩
  exact ⟨c₀, ⟨hc₁.1.trans hc₀.1, hc₀.2.trans hc₂.2⟩, heq⟩

/-- Strict monotonicity of `pulsePeriod α γ` on `(0, maxPulseSpeed α γ)` (line 1032). -/
theorem strictMonoOn_pulsePeriod {α γ : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hγ : 0 < γ)
    (hγα : 1 / 2 - α < 1 / (1 + γ)) :
    StrictMonoOn (pulsePeriod α γ) (Ioo 0 (maxPulseSpeed α γ)) := fun c₁ hc₁ c₂ hc₂ hlt ↦ by
  have hrat := speedRatio_strictMono_nonneg hc₁.1.le hlt
  have hwp1 := interfaceValPlus_pos_of_mem_Ioo hα hγα hc₁
  have hwp2 := interfaceValPlus_pos_of_mem_Ioo hα hγα hc₂
  have hwm1 := interfaceValMinus_lt_inv_of_mem_Ioo hα hγα hc₁
  have hwm2 := interfaceValMinus_lt_inv_of_mem_Ioo hα hγα hc₂
  have hp_lt : interfaceValPlus α c₂ < interfaceValPlus α c₁ := by
    rw [interfaceValPlus_def, interfaceValPlus_def]; linarith
  have hm_lt : interfaceValMinus α c₁ < interfaceValMinus α c₂ := by
    rw [interfaceValMinus_def, interfaceValMinus_def]; linarith
  have hlt1 := interfaceValPlus_lt_interfaceValMinus α hc₁.1
  have hR_lt : relaxArcLength α γ c₁ < relaxArcLength α γ c₂ := by
    rw [relaxArcLength_def, relaxArcLength_def]
    refine mul_lt_mul'' (div_lt_div_of_pos_right hlt (by linarith))
      (Real.log_lt_log (div_pos (hwp1.trans hlt1) hwp1)
        ((div_lt_div_iff₀ hwp1 hwp2).mpr (by nlinarith)))
      (div_pos hc₁.1 (by linarith)).le
      (Real.log_pos ((one_lt_div hwp1).mpr hlt1)).le
  have hE_lt : excitedArcLength α γ c₁ < excitedArcLength α γ c₂ := by
    rw [excitedArcLength_def, excitedArcLength_def]
    refine mul_lt_mul'' (div_lt_div_of_pos_right hlt (by linarith))
      (Real.log_lt_log (div_pos (by linarith) (sub_pos.mpr hwm1))
        ((div_lt_div_iff₀ (sub_pos.mpr hwm1) (sub_pos.mpr hwm2)).mpr (by nlinarith)))
      (div_pos hc₁.1 (by linarith)).le
      (Real.log_pos ((one_lt_div (sub_pos.mpr hwm1)).mpr (by linarith))).le
  rw [pulsePeriod_def, pulsePeriod_def]; linarith

/-- Existence and uniqueness of the period-matched stationary pulse wave speed
`c₀ ∈ (0, maxPulseSpeed α γ)` for a fixed domain length `L > 0` (line 1032). -/
theorem existsUnique_pulsePeriod_eq {L α γ : ℝ} (hL : 0 < L) (hα : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hγ : 0 < γ) (hγα : 1 / 2 - α < 1 / (1 + γ)) :
    ∃! c₀, c₀ ∈ Ioo 0 (maxPulseSpeed α γ) ∧ pulsePeriod α γ c₀ = L := by
  obtain ⟨c₀, hc₀, hPer⟩ := exists_pulsePeriod_eq hL hα hγ hγα
  exact ⟨c₀, ⟨hc₀, hPer⟩, fun c ⟨hc, hP⟩ ↦
    (strictMonoOn_pulsePeriod hα hγ hγα).injOn hc hc₀ (hP.trans hPer.symm)⟩

/-- Existence of an exact continuous piecewise-exponential stationary traveling pulse on
`AddCircle L` for the piecewise-linear McKean–Keener model (`L > 0`, `α ∈ (0, 1/2)`, `γ > 0`,
`1/2 - α < 1 / (1 + γ)`): matching both Keener interface speeds at `x_{+,*} = 0` and `x_{-,*}`,
strictly increasing on `(0, x_{-,*})` (`c₀ w_*' + g_R(w_*) = 0`), and strictly decreasing on
`(x_{-,*}, L)` (`c₀ w_*' + g_E(w_*) = 0`). -/
theorem exists_piecewiseLinear_stationaryPulse {L α γ : ℝ} (hL : 0 < L)
    (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hγ : 0 < γ) (hγα : 1 / 2 - α < 1 / (1 + γ)) :
    ∃ (c₀ xMinusStar : ℝ) (wStar : C(AddCircle L, ℝ)),
      0 < c₀ ∧ xMinusStar ∈ Ioo 0 L ∧
      wStar 0 = interfaceValPlus α c₀ ∧ keenerSpeed α (wStar 0) = c₀ ∧
      wStar (xMinusStar : AddCircle L) = interfaceValMinus α c₀ ∧
      -keenerSpeed α (wStar (xMinusStar : AddCircle L)) = c₀ ∧
      (∀ r ∈ Ioo 0 xMinusStar, HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle L))
          (-reactionR γ (wStar (r : AddCircle L)) / c₀) r ∧
        0 < -reactionR γ (wStar (r : AddCircle L)) / c₀) ∧
      (∀ r ∈ Ioo xMinusStar L, HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle L))
          (-reactionE γ (wStar (r : AddCircle L)) / c₀) r ∧
        -reactionE γ (wStar (r : AddCircle L)) / c₀ < 0) := by
  obtain ⟨c₀, hc₀_mem, hPer⟩ := exists_pulsePeriod_eq hL hα hγ hγα
  have hc₀ := hc₀_mem.1; have hPos := interfaceValPlus_pos_of_mem_Ioo hα hγα hc₀_mem
  have hLt := interfaceValMinus_lt_inv_of_mem_Ioo hα hγα hc₀_mem
  refine ⟨c₀, relaxArcLength α γ c₀, stationaryPulseContMap hL hc₀ hγ hPos hLt hPer, hc₀,
    ⟨relaxArcLength_pos hc₀ hγ hPos, hPer ▸ relaxArcLength_lt_pulsePeriod hc₀ hγ hLt⟩,
    stationaryPulseCircle_zero hL hc₀ hγ hPos,
    by rw [stationaryPulseContMap_apply, stationaryPulseCircle_zero hL hc₀ hγ hPos,
      keenerSpeed_interfaceValPlus],
    stationaryPulseCircle_relaxArcLength hL hc₀ hγ hPos hLt hPer,
    by rw [stationaryPulseContMap_apply,
      stationaryPulseCircle_relaxArcLength hL hc₀ hγ hPos hLt hPer,
      keenerSpeed_interfaceValMinus, neg_neg],
    fun _ hr ↦ hasDerivAt_stationaryPulseCircle_relax hL hc₀ hγ hPos hLt hPer hr,
    fun _ hr ↦ hasDerivAt_stationaryPulseCircle_excited hL hc₀ hγ hPos hLt hr⟩

/-- Instantiation of `exists_piecewiseLinear_stationaryPulse` at the Section 4 / Figure 1 benchmark
parameters `L = 10`, `α = 1 / 5`, `γ = 1 / 3`. -/
theorem exists_benchmark_stationaryPulse :
    ∃ (c₀ xMinusStar : ℝ) (wStar : C(AddCircle (10 : ℝ), ℝ)),
      0 < c₀ ∧ xMinusStar ∈ Ioo 0 10 ∧
      wStar 0 = interfaceValPlus (1 / 5) c₀ ∧ keenerSpeed (1 / 5) (wStar 0) = c₀ ∧
      wStar (xMinusStar : AddCircle (10 : ℝ)) = interfaceValMinus (1 / 5) c₀ ∧
      -keenerSpeed (1 / 5) (wStar (xMinusStar : AddCircle (10 : ℝ))) = c₀ ∧
      (∀ r ∈ Ioo 0 xMinusStar, HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle (10 : ℝ)))
          (-reactionR (1 / 3) (wStar (r : AddCircle (10 : ℝ))) / c₀) r ∧
        0 < -reactionR (1 / 3) (wStar (r : AddCircle (10 : ℝ))) / c₀) ∧
      (∀ r ∈ Ioo xMinusStar 10, HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle (10 : ℝ)))
          (-reactionE (1 / 3) (wStar (r : AddCircle (10 : ℝ))) / c₀) r ∧
        -reactionE (1 / 3) (wStar (r : AddCircle (10 : ℝ))) / c₀ < 0) :=
  exists_piecewiseLinear_stationaryPulse (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end StationaryPulse

end Papers.arxiv_2508_09455
