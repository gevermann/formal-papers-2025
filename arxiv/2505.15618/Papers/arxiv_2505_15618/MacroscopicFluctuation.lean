module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fluctuating Hydrodynamics and Macroscopic Fluctuation Theory (`arXiv:2505.15618v1`)

Formalization of Sections 9, 11.1–11.2, 19, and Appendix B of Bernard Derrida, *Lecture notes on
large deviations in non-equilibrium diffusive systems* (`arXiv:2505.15618v1`,
SciPost Phys. Lect. Notes 106 (2025), DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under
standard Lean axioms.

## Main declarations

- Section 9: `macroPos`, `macroTime`, `sq_mul_macroTime`, `boxEmpiricalDensity`,
  `boxEmpiricalDensity_bounds`, `SatisfiesContinuity1D`, `fickCurrent1D`,
  `integratedCurrentVariance_scaling`.
- Sections 11.1 & 19: `mftLagrangian`, `mftAction`, `wasepLagrangian`, `wasepAction`,
  `mftOptimalCurrent`, `mftHJIntegrand`, `neg_mul_add_mftLagrangian_eq`,
  `mftHJIntegrand_le_and_eq_iff`, `integral_mftHJIntegrand_le`,
  `integral_mftHJIntegrand_eq_of_eq_optimalCurrent`, `mftOptimalCurrentVec`, `mftHJIntegrandVec`,
  `neg_inner_add_norm_sq_div_eq_mftHJIntegrandVec`, `mftHJIntegrandVec_le_and_eq_iff`.
- Section 11.2 & Appendix B: `SatisfiesMFTHamilton1D`, `mftReducedAction`,
  `mftSliceAction_eq_reduced_add`, `mftSliceAction_eq_reduced_iff`,
  `hasDerivAt_mftReducedIntegrand_perturbation`, `mftFirstVariation_eq_residual_integral`,
  `eq_zero_on_Ioo_of_double_integral_mul_eq_zero`, `mftHamilton_adjoint_eq_of_stationary_residual`,
  `satisfiesMFTHamilton1D_steady_linear`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`): Section 9 (lines 1193–1250),
  Section 11 (lines 1362–1459), Section 19 (lines 1966–1976), and Appendix B (lines 2021–2075).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open MeasureTheory Set

private lemma hd_cont {f f' : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x) :
    ContinuousOn f (Icc 0 1) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt

private lemma int_unit (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 := ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf

private lemma ibp_unit {u u' v v' : ℝ → ℝ} (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, u x * v' x = u 1 * v 1 - u 0 * v 0 - ∫ x in (0 : ℝ)..1, u' x * v x := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu hv
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv (int_unit _ hu') (int_unit _ hv')

private lemma ibp_unit_zero {u u' v v' : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, u x * v' x = -∫ x in (0 : ℝ)..1, u' x * v x := by
  simpa [hu0, hu1] using ibp_unit hu hv hu' hv'

/-! ### Section 9: Fluctuating Hydrodynamics and Diffusive Scaling -/

/-- Macroscopic spatial coordinate `x = i / L` associated to site `i` in a lattice of size `L`. -/
def macroPos (L i : ℕ) : ℝ := (i : ℝ) / (L : ℝ)

theorem macroPos_def (L i : ℕ) : macroPos L i = (i : ℝ) / (L : ℝ) := rfl

/-- Diffusive macroscopic time `τ = t / L ^ 2` associated to microscopic time `t`. -/
def macroTime (L : ℕ) (t : ℝ) : ℝ := t / (L : ℝ) ^ 2

theorem macroTime_def (L : ℕ) (t : ℝ) : macroTime L t = t / (L : ℝ) ^ 2 := rfl

/-- Diffusive time-rescaling identity `L ^ 2 * macroTime L t = t` for `L ≠ 0`. -/
theorem sq_mul_macroTime {L : ℕ} (hL : L ≠ 0) (t : ℝ) : (L : ℝ) ^ 2 * macroTime L t = t := by
  rw [macroTime_def, mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hL))]

/-- Empirical particle density `(1 / l) * ∑_{k = i₀}^{i₀ + l - 1} n_k` in a mesoscopic box of length
`l` starting at site `i₀` inside a lattice of size `L`. -/
def boxEmpiricalDensity {L : ℕ} (n : Fin L → ℝ) (i₀ l : ℕ) : ℝ :=
  (l : ℝ)⁻¹ * ∑ k ∈ Finset.Ico i₀ (i₀ + l), if hk : k < L then n ⟨k, hk⟩ else 0

theorem boxEmpiricalDensity_def {L : ℕ} (n : Fin L → ℝ) (i₀ l : ℕ) : boxEmpiricalDensity n i₀ l =
    (l : ℝ)⁻¹ * ∑ k ∈ Finset.Ico i₀ (i₀ + l), if hk : k < L then n ⟨k, hk⟩ else 0 := rfl

/-- For bounded occupations `0 ≤ n i ≤ 1` and a nonempty box `0 < l` with `i₀ + l ≤ L`, the
empirical box density satisfies `0 ≤ boxEmpiricalDensity n i₀ l ≤ 1`. -/
theorem boxEmpiricalDensity_bounds {L : ℕ} {n : Fin L → ℝ} (hn : ∀ i, 0 ≤ n i ∧ n i ≤ 1)
    {i₀ l : ℕ} (hl : 0 < l) (hL : i₀ + l ≤ L) :
    0 ≤ boxEmpiricalDensity n i₀ l ∧ boxEmpiricalDensity n i₀ l ≤ 1 := by
  rw [boxEmpiricalDensity_def]; have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  refine ⟨mul_nonneg (inv_nonneg.mpr hl_pos.le) (Finset.sum_nonneg fun k _ ↦ by
    split_ifs with hk; exacts [(hn ⟨k, hk⟩).1, le_rfl]), ?_⟩
  have hsum : (∑ k ∈ Finset.Ico i₀ (i₀ + l), if hk : k < L then n ⟨k, hk⟩ else 0) ≤ (l : ℝ) :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k hk_m ↦ by
      have hk : k < L := (Finset.mem_Ico.mp hk_m).2.trans_le hL; simp [hk, (hn ⟨k, hk⟩).2]).trans_eq
      (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hl_pos.le)).trans_eq
    (inv_mul_cancel₀ hl_pos.ne')

/-- One-dimensional macroscopic particle-conservation law `∂_t ρ(x, t) = -∂_x j(x, t)` on
`(0, 1) × (τ₀, τ₁)`. -/
def SatisfiesContinuity1D (ρ j : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ₁, deriv (fun s ↦ ρ x s) t = -deriv (fun y ↦ j y t) x

theorem satisfiesContinuity1D_def (ρ j : ℝ → ℝ → ℝ) (τ₀ τ₁ : ℝ) : SatisfiesContinuity1D ρ j τ₀ τ₁ ↔
    ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ₁, deriv (fun s ↦ ρ x s) t = -deriv (fun y ↦ j y t) x :=
  Iff.rfl

@[simp] theorem satisfiesContinuity1D_iff {ρ j : ℝ → ℝ → ℝ} {τ₀ τ₁ : ℝ} :
    SatisfiesContinuity1D ρ j τ₀ τ₁ ↔
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ₁, deriv (fun s ↦ ρ x s) t = -deriv (fun y ↦ j y t) x :=
  Iff.rfl

/-- Deterministic Fick mean current `-D(ρ(x)) ρ'(x)` obtained by noise-averaging the fluctuating
hydrodynamic current. -/
def fickCurrent1D (D : ℝ → ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ := -D (ρ x) * deriv ρ x

theorem fickCurrent1D_def (D : ℝ → ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    fickCurrent1D D ρ x = -D (ρ x) * deriv ρ x := rfl

/-- Equilibrium integrated-current variance scaling: for `L ≠ 0` and `t = L ^ 2 * τ`,
`L ^ 2 * ((σ / L) * τ) = (σ / L) * t`. -/
theorem integratedCurrentVariance_scaling {L : ℕ} {σ τ t : ℝ} (hL : (L : ℝ) ≠ 0)
    (ht : t = (L : ℝ) ^ 2 * τ) : (L : ℝ) ^ 2 * (σ / (L : ℝ) * τ) = (σ / (L : ℝ)) * t := by
  rw [ht]; field_simp [hL]

/-! ### Section 11.1 & Section 19: MFT Action, WASEP Action, and Hamilton–Jacobi Equation -/

/-- Space-time MFT Lagrangian `(j + D(ρ) ρ_x) ^ 2 / (2 σ(ρ))` governing joint fluctuations. -/
def mftLagrangian (D σ : ℝ → ℝ) (ρ ρx j : ℝ) : ℝ := (j + D ρ * ρx) ^ 2 / (2 * σ ρ)

theorem mftLagrangian_def (D σ : ℝ → ℝ) (ρ ρx j : ℝ) :
    mftLagrangian D σ ρ ρx j = (j + D ρ * ρx) ^ 2 / (2 * σ ρ) := rfl

/-- For nonnegative mobility `0 ≤ σ(ρ)`, the MFT Lagrangian is nonnegative. -/
theorem mftLagrangian_nonneg (D σ : ℝ → ℝ) {ρ : ℝ} (hσ : 0 ≤ σ ρ) (ρx j : ℝ) :
    0 ≤ mftLagrangian D σ ρ ρx j := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hσ)

/-- Macroscopic fluctuation theory action functional
`∫_{τ₀..τ} dt ∫_{0..1} dx (j + D(ρ) ∂_x ρ) ^ 2 / (2 σ(ρ))`. -/
def mftAction (D σ : ℝ → ℝ) (τ₀ τ : ℝ) (ρ j : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t)

theorem mftAction_def (D σ : ℝ → ℝ) (τ₀ τ : ℝ) : mftAction D σ τ₀ τ = fun ρ j ↦
    ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t) :=
  rfl

theorem mftAction_apply (D σ : ℝ → ℝ) (τ₀ τ : ℝ) (ρ j : ℝ → ℝ → ℝ) : mftAction D σ τ₀ τ ρ j =
    ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t) :=
  rfl

/-- When `τ₀ ≤ τ` and `0 < σ(ρ(x, t))` on `[0, 1] × [τ₀, τ]`, the MFT action is nonnegative. -/
theorem mftAction_nonneg {D σ : ℝ → ℝ} {τ₀ τ : ℝ} {ρ j : ℝ → ℝ → ℝ} (hτ : τ₀ ≤ τ)
    (hσ : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x t)) : 0 ≤ mftAction D σ τ₀ τ ρ j :=
  intervalIntegral.integral_nonneg hτ fun t ht ↦ intervalIntegral.integral_nonneg zero_le_one
    fun x hx ↦ mftLagrangian_nonneg D σ (hσ t ht x hx).le _ _

/-- External-field WASEP Lagrangian `(j + D(ρ) ρ_x + E σ(ρ)) ^ 2 / (2 σ(ρ))`. -/
def wasepLagrangian (D σ : ℝ → ℝ) (E ρ ρx j : ℝ) : ℝ := (j + D ρ * ρx + E * σ ρ) ^ 2 / (2 * σ ρ)

theorem wasepLagrangian_def (D σ : ℝ → ℝ) (E ρ ρx j : ℝ) :
    wasepLagrangian D σ E ρ ρx j = (j + D ρ * ρx + E * σ ρ) ^ 2 / (2 * σ ρ) := rfl

/-- At zero external field `E = 0`, the WASEP Lagrangian reduces to `mftLagrangian`. -/
@[simp] theorem wasepLagrangian_zero (D σ : ℝ → ℝ) (ρ ρx j : ℝ) :
    wasepLagrangian D σ 0 ρ ρx j = mftLagrangian D σ ρ ρx j := by
  simp [wasepLagrangian_def, mftLagrangian_def]

/-- For nonnegative mobility `0 ≤ σ(ρ)`, the WASEP Lagrangian is nonnegative. -/
theorem wasepLagrangian_nonneg (D σ : ℝ → ℝ) (E : ℝ) {ρ : ℝ} (hσ : 0 ≤ σ ρ) (ρx j : ℝ) :
    0 ≤ wasepLagrangian D σ E ρ ρx j := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hσ)

/-- WASEP macroscopic fluctuation action functional in an external field `E`. -/
def wasepAction (D σ : ℝ → ℝ) (E τ₀ τ : ℝ) (ρ j : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, wasepLagrangian D σ E (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t)

theorem wasepAction_def (D σ : ℝ → ℝ) (E τ₀ τ : ℝ) (ρ j : ℝ → ℝ → ℝ) : wasepAction D σ E τ₀ τ ρ j =
    ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1,
      wasepLagrangian D σ E (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t) := rfl

/-- At zero external field `E = 0`, the WASEP action reduces to `mftAction`. -/
@[simp] theorem wasepAction_zero (D σ : ℝ → ℝ) (τ₀ τ : ℝ) (ρ j : ℝ → ℝ → ℝ) :
    wasepAction D σ 0 τ₀ τ ρ j = mftAction D σ τ₀ τ ρ j := by
  simp [wasepAction_def, mftAction_apply]

/-- When `τ₀ ≤ τ` and `0 < σ(ρ(x, t))` on `[0, 1] × [τ₀, τ]`, the WASEP action is nonnegative. -/
theorem wasepAction_nonneg {D σ : ℝ → ℝ} (E : ℝ) {τ₀ τ : ℝ} {ρ j : ℝ → ℝ → ℝ}
    (hτ : τ₀ ≤ τ) (hσ : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x t)) :
    0 ≤ wasepAction D σ E τ₀ τ ρ j :=
  intervalIntegral.integral_nonneg hτ fun t ht ↦ intervalIntegral.integral_nonneg zero_le_one
    fun x hx ↦ wasepLagrangian_nonneg D σ E (hσ t ht x hx).le _ _

/-- Optimal current `-D(ρ) ρ_x + σ(ρ) p` in the MFT Hamilton–Jacobi equation (`p = ∂_x(δF/δρ)`). -/
def mftOptimalCurrent (D σ : ℝ → ℝ) (ρ ρx p : ℝ) : ℝ := -D ρ * ρx + σ ρ * p

theorem mftOptimalCurrent_def (D σ : ℝ → ℝ) (ρ ρx p : ℝ) :
    mftOptimalCurrent D σ ρ ρx p = -D ρ * ρx + σ ρ * p := rfl

/-- Pointwise integrand `p * (D(ρ) ρ_x - (σ(ρ) / 2) * p)` of the 1D MFT Hamilton–Jacobi equation. -/
def mftHJIntegrand (D σ : ℝ → ℝ) (ρ ρx p : ℝ) : ℝ := p * (D ρ * ρx - σ ρ / 2 * p)

theorem mftHJIntegrand_def (D σ : ℝ → ℝ) (ρ ρx p : ℝ) :
    mftHJIntegrand D σ ρ ρx p = p * (D ρ * ρx - σ ρ / 2 * p) := rfl

/-- Algebraic completion of the square in the 1D MFT Hamilton–Jacobi optimization for `σ(ρ) ≠ 0`. -/
theorem neg_mul_add_mftLagrangian_eq (D σ : ℝ → ℝ) {ρ : ℝ} (hσ : σ ρ ≠ 0) (ρx p q : ℝ) :
    -q * p + mftLagrangian D σ ρ ρx q =
      mftHJIntegrand D σ ρ ρx p + (q - mftOptimalCurrent D σ ρ ρx p) ^ 2 / (2 * σ ρ) := by
  rw [mftLagrangian_def, mftHJIntegrand_def, mftOptimalCurrent_def]; field_simp [hσ]; ring

/-- For `0 < σ(ρ)`, `mftHJIntegrand` lower-bounds `-q * p + mftLagrangian D σ ρ ρx q`, with
equality if and only if `q = mftOptimalCurrent D σ ρ ρx p`. -/
theorem mftHJIntegrand_le_and_eq_iff (D σ : ℝ → ℝ) {ρ : ℝ} (hσ : 0 < σ ρ) (ρx p q : ℝ) :
    mftHJIntegrand D σ ρ ρx p ≤ -q * p + mftLagrangian D σ ρ ρx q ∧
      (-q * p + mftLagrangian D σ ρ ρx q = mftHJIntegrand D σ ρ ρx p ↔
        q = mftOptimalCurrent D σ ρ ρx p) := by
  rw [neg_mul_add_mftLagrangian_eq D σ hσ.ne' ρx p q]
  have h2σ : 2 * σ ρ ≠ 0 := by positivity
  refine ⟨by linarith [div_nonneg (sq_nonneg (q - mftOptimalCurrent D σ ρ ρx p)) (by positivity :
    0 ≤ 2 * σ ρ)], fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hdiv : (q - mftOptimalCurrent D σ ρ ρx p) ^ 2 / (2 * σ ρ) = 0 := by linarith
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv).resolve_right h2σ)))

section SpatialHJ

variable {D σ ρ δF q : ℝ → ℝ} (hδF0 : δF 0 = 0) (hδF1 : δF 1 = 0)
  (hδF : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt δF (deriv δF x) x)
  (hq : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt q (deriv q x) x)
  (hδF' : ContinuousOn (deriv δF) (Icc 0 1)) (hq' : ContinuousOn (deriv q) (Icc 0 1))
  (hDρ' : ContinuousOn (fun x ↦ D (ρ x) * deriv ρ x) (Icc 0 1))
  (hσ_cont : ContinuousOn (fun x ↦ σ (ρ x)) (Icc 0 1)) (hσ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x))

include hδF0 hδF1 hδF hq hδF' hq' hDρ' hσ_cont hσ_pos in
private lemma integral_mftHJ_ibp_eq :
    ∫ x in (0 : ℝ)..1, (-δF x * (-deriv q x) + mftLagrangian D σ (ρ x) (deriv ρ x) (q x)) =
      (∫ x in (0 : ℝ)..1, mftHJIntegrand D σ (ρ x) (deriv ρ x) (deriv δF x)) + ∫ x in (0 : ℝ)..1,
        (q x - mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x)) ^ 2 / (2 * σ (ρ x)) := by
  have h2σ : ∀ x ∈ Icc (0 : ℝ) 1, 2 * σ (ρ x) ≠ 0 := fun x hx ↦
    mul_ne_zero two_ne_zero (hσ_pos x hx).ne'
  have hOpt_c : ContinuousOn (fun x ↦ mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x))
      (Icc 0 1) := (hDρ'.neg.add (hσ_cont.mul hδF')).congr fun x _ ↦ by
    simp [mftOptimalCurrent_def, neg_mul]
  have i1 := int_unit (fun x ↦ δF x * deriv q x) ((hd_cont hδF).mul hq')
  have i2 := int_unit (fun x ↦ deriv δF x * q x) (hδF'.mul (hd_cont hq))
  have iHJ := int_unit (fun x ↦ mftHJIntegrand D σ (ρ x) (deriv ρ x) (deriv δF x))
    (hδF'.mul (hDρ'.sub ((hσ_cont.div_const 2).mul hδF')))
  have iRem := int_unit
    (fun x ↦ (q x - mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x)) ^ 2 / (2 * σ (ρ x)))
    ((((hd_cont hq).sub hOpt_c).pow 2).div (continuousOn_const.mul hσ_cont) h2σ)
  have hcongr : ∫ x in (0 : ℝ)..1,
      (-δF x * (-deriv q x) + mftLagrangian D σ (ρ x) (deriv ρ x) (q x)) =
      ∫ x in (0 : ℝ)..1, (((δF x * deriv q x + deriv δF x * q x) +
        mftHJIntegrand D σ (ρ x) (deriv ρ x) (deriv δF x)) +
        (q x - mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x)) ^ 2 / (2 * σ (ρ x))) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; intro x hx; dsimp only
    linear_combination neg_mul_add_mftLagrangian_eq D σ (hσ_pos x hx).ne' (deriv ρ x)
      (deriv δF x) (q x)
  rw [hcongr, intervalIntegral.integral_add ((i1.add i2).add iHJ) iRem,
    intervalIntegral.integral_add (i1.add i2) iHJ, intervalIntegral.integral_add i1 i2,
    ibp_unit_zero hδF0 hδF1 hδF hq hδF' hq']; ring

include hδF0 hδF1 hδF hq hδF' hq' hDρ' hσ_cont hσ_pos in
/-- Integrated 1D MFT Hamilton–Jacobi lower bound on `[0, 1]` under `δF 0 = 0`, `δF 1 = 0`. -/
theorem integral_mftHJIntegrand_le :
    ∫ x in (0 : ℝ)..1, mftHJIntegrand D σ (ρ x) (deriv ρ x) (deriv δF x) ≤
      ∫ x in (0 : ℝ)..1, (-δF x * (-deriv q x) + mftLagrangian D σ (ρ x) (deriv ρ x) (q x)) := by
  rw [integral_mftHJ_ibp_eq hδF0 hδF1 hδF hq hδF' hq' hDρ' hσ_cont hσ_pos]
  linarith [intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun x hx ↦ div_nonneg
    (sq_nonneg (q x - mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x)))
    (mul_nonneg zero_le_two (hσ_pos x hx).le)]

include hδF0 hδF1 hδF hq hδF' hq' hDρ' hσ_cont hσ_pos in
/-- Attainment in the integrated 1D MFT Hamilton–Jacobi variational problem when
`q x = mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x)` on `[0, 1]`. -/
theorem integral_mftHJIntegrand_eq_of_eq_optimalCurrent
    (hq_opt : ∀ x ∈ Icc (0 : ℝ) 1, q x = mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x)) :
    ∫ x in (0 : ℝ)..1, (-δF x * (-deriv q x) + mftLagrangian D σ (ρ x) (deriv ρ x) (q x)) =
      ∫ x in (0 : ℝ)..1, mftHJIntegrand D σ (ρ x) (deriv ρ x) (deriv δF x) := by
  rw [integral_mftHJ_ibp_eq hδF0 hδF1 hδF hq hδF' hq' hDρ' hσ_cont hσ_pos]
  have hzero : ∫ x in (0 : ℝ)..1,
      (q x - mftOptimalCurrent D σ (ρ x) (deriv ρ x) (deriv δF x)) ^ 2 / (2 * σ (ρ x)) = 0 := by
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc hx
    simp [hq_opt x hx']
  linarith

end SpatialHJ

/-- Isotropic `d`-dimensional optimal current `-D(ρ) ∇ρ + σ(ρ) ∇H` in `EuclideanSpace ℝ (Fin d)`. -/
def mftOptimalCurrentVec {d : ℕ} (D σ : ℝ → ℝ) (ρ : ℝ)
    (gradRho gradH : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(D ρ • gradRho) + σ ρ • gradH

theorem mftOptimalCurrentVec_def {d : ℕ} (D σ : ℝ → ℝ) (ρ : ℝ)
    (gradRho gradH : EuclideanSpace ℝ (Fin d)) :
    mftOptimalCurrentVec D σ ρ gradRho gradH = -(D ρ • gradRho) + σ ρ • gradH := rfl

/-- Isotropic `d`-dimensional Hamilton–Jacobi integrand `⟪∇H, D(ρ) ∇ρ - (σ(ρ) / 2) ∇H⟫` in
`EuclideanSpace ℝ (Fin d)`. -/
def mftHJIntegrandVec {d : ℕ} (D σ : ℝ → ℝ) (ρ : ℝ)
    (gradRho gradH : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ gradH (D ρ • gradRho - (σ ρ / 2) • gradH)

theorem mftHJIntegrandVec_def {d : ℕ} (D σ : ℝ → ℝ) (ρ : ℝ)
    (gradRho gradH : EuclideanSpace ℝ (Fin d)) :
    mftHJIntegrandVec D σ ρ gradRho gradH = inner ℝ gradH (D ρ • gradRho - (σ ρ / 2) • gradH) := rfl

/-- Norm-square completion of the square for the `d`-dimensional isotropic MFT Hamilton–Jacobi
optimization on `EuclideanSpace ℝ (Fin d)` when `0 < σ(ρ)`. -/
theorem neg_inner_add_norm_sq_div_eq_mftHJIntegrandVec {d : ℕ} (D σ : ℝ → ℝ) {ρ : ℝ}
    (hσ : 0 < σ ρ) (gradRho gradH qVec : EuclideanSpace ℝ (Fin d)) :
    -inner ℝ qVec gradH + ‖qVec + D ρ • gradRho‖ ^ 2 / (2 * σ ρ) =
      mftHJIntegrandVec D σ ρ gradRho gradH +
        ‖qVec - mftOptimalCurrentVec D σ ρ gradRho gradH‖ ^ 2 / (2 * σ ρ) := by
  have hdiff : qVec - mftOptimalCurrentVec D σ ρ gradRho gradH =
      (qVec + D ρ • gradRho) - σ ρ • gradH := by rw [mftOptimalCurrentVec_def]; abel
  have hnorm_smul : ‖σ ρ • gradH‖ ^ 2 = (σ ρ) ^ 2 * ‖gradH‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner_exp : inner ℝ (qVec + D ρ • gradRho) (σ ρ • gradH) =
      σ ρ * inner ℝ qVec gradH + σ ρ * D ρ * inner ℝ gradRho gradH := by
    rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]; ring
  have hhj_exp : mftHJIntegrandVec D σ ρ gradRho gradH =
      D ρ * inner ℝ gradRho gradH - (σ ρ / 2) * ‖gradH‖ ^ 2 := by
    rw [mftHJIntegrandVec_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm gradRho gradH, real_inner_self_eq_norm_sq]
  rw [hdiff, norm_sub_sq_real, hnorm_smul, hinner_exp, hhj_exp]; field_simp [hσ.ne']; ring

/-- Pointwise `d`-dimensional isotropic Hamilton–Jacobi inequality on `EuclideanSpace ℝ (Fin d)`
for `0 < σ(ρ)`, with equality iff `qVec = mftOptimalCurrentVec D σ ρ gradRho gradH`. -/
theorem mftHJIntegrandVec_le_and_eq_iff {d : ℕ} (D σ : ℝ → ℝ) {ρ : ℝ} (hσ : 0 < σ ρ)
    (gradRho gradH qVec : EuclideanSpace ℝ (Fin d)) :
    mftHJIntegrandVec D σ ρ gradRho gradH ≤
        -inner ℝ qVec gradH + ‖qVec + D ρ • gradRho‖ ^ 2 / (2 * σ ρ) ∧
      (-inner ℝ qVec gradH + ‖qVec + D ρ • gradRho‖ ^ 2 / (2 * σ ρ) =
        mftHJIntegrandVec D σ ρ gradRho gradH ↔
          qVec = mftOptimalCurrentVec D σ ρ gradRho gradH) := by
  rw [neg_inner_add_norm_sq_div_eq_mftHJIntegrandVec D σ hσ gradRho gradH qVec]
  have h2σ : 2 * σ ρ ≠ 0 := by positivity
  refine ⟨by linarith [(div_nonneg (sq_nonneg ‖qVec - mftOptimalCurrentVec D σ ρ gradRho gradH‖)
    (mul_nonneg zero_le_two hσ.le))], fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hdiv : ‖qVec - mftOptimalCurrentVec D σ ρ gradRho gradH‖ ^ 2 / (2 * σ ρ) = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv).resolve_right
    h2σ)))

/-! ### Section 11.2 & Appendix B: Coupled Optimal-Trajectory PDEs and Variational Derivation -/

/-- Coupled 1D MFT Hamilton PDEs governing optimal trajectories `(ρ, H)` on `(0, 1) × (τ₀, τ)`:
`∂_t ρ = ∂_x(D(ρ) ∂_x ρ) - ∂_x(σ(ρ) ∂_x H)` and
`∂_t H = -D(ρ) ∂_{xx} H - (σ'(ρ) / 2) (∂_x H) ^ 2`. -/
def SatisfiesMFTHamilton1D (D σ : ℝ → ℝ) (ρ H : ℝ → ℝ → ℝ) (τ₀ τ : ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
    deriv (fun s ↦ ρ x s) t = deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x -
      deriv (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) x ∧
    deriv (fun s ↦ H x s) t = -D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
      (deriv σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2

theorem satisfiesMFTHamilton1D_def (D σ : ℝ → ℝ) (ρ H : ℝ → ℝ → ℝ) (τ₀ τ : ℝ) :
    SatisfiesMFTHamilton1D D σ ρ H τ₀ τ ↔ ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      deriv (fun s ↦ ρ x s) t = deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x -
        deriv (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) x ∧
      deriv (fun s ↦ H x s) t = -D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
        (deriv σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2 := Iff.rfl

@[simp] theorem satisfiesMFTHamilton1D_iff {D σ : ℝ → ℝ} {ρ H : ℝ → ℝ → ℝ} {τ₀ τ : ℝ} :
    SatisfiesMFTHamilton1D D σ ρ H τ₀ τ ↔ ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      deriv (fun s ↦ ρ x s) t = deriv (fun y ↦ D (ρ y t) * deriv (fun z ↦ ρ z t) y) x -
        deriv (fun y ↦ σ (ρ y t) * deriv (fun z ↦ H z t) y) x ∧
      deriv (fun s ↦ H x s) t = -D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
        (deriv σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2 := Iff.rfl

/-- Reduced MFT action functional `∫_{τ₀..τ} dt ∫_{0..1} dx (σ(ρ) / 2) (∂_x H) ^ 2` obtained after
eliminating the current with integration constant `C(t) = 0`. -/
def mftReducedAction (σ : ℝ → ℝ) (τ₀ τ : ℝ) (ρ H : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, (σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2

theorem mftReducedAction_def (σ : ℝ → ℝ) (τ₀ τ : ℝ) (ρ H : ℝ → ℝ → ℝ) :
    mftReducedAction σ τ₀ τ ρ H =
      ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, (σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2 := rfl

section SliceReduced

variable {D σ ρ ρ' j H H' : ℝ → ℝ} {C : ℝ}
  (hj : ∀ x ∈ Icc (0 : ℝ) 1, j x + D (ρ x) * ρ' x = σ (ρ x) * H' x + C)
  (hH : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (H' x) x) (hH0 : H 0 = 0) (hH1 : H 1 = 0)
  (hH'_cont : ContinuousOn H' (Icc 0 1))
  (hσ_inv_cont : ContinuousOn (fun x ↦ (σ (ρ x))⁻¹) (Icc 0 1))
  (hσ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x))

include hσ_inv_cont hσ_pos in
private lemma int_inv_two_sigma : IntervalIntegrable (fun x ↦ (2 * σ (ρ x))⁻¹) volume 0 1 := by
  have hσ_c : ContinuousOn (fun x ↦ σ (ρ x)) (Icc 0 1) :=
    (hσ_inv_cont.inv₀ fun x hx ↦ inv_ne_zero (hσ_pos x hx).ne').congr fun x _ ↦ by dsimp; simp
  exact int_unit _ ((continuousOn_const.mul hσ_c).inv₀ fun x hx ↦
    mul_ne_zero two_ne_zero (hσ_pos x hx).ne')

include hj hH hH0 hH1 hH'_cont hσ_inv_cont hσ_pos in
/-- Time-slice action decomposition: if `j + D(ρ) ρ' = σ(ρ) H' + C` on `[0, 1]` with `H 0 = 0` and
`H 1 = 0`, the slice action equals the reduced quadratic integral plus `C ^ 2 * ∫ (2 σ(ρ))⁻¹`. -/
theorem mftSliceAction_eq_reduced_add :
    ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x) (ρ' x) (j x) =
      (∫ x in (0 : ℝ)..1, (σ (ρ x) / 2) * (H' x) ^ 2) +
        C ^ 2 * ∫ x in (0 : ℝ)..1, (2 * σ (ρ x))⁻¹ := by
  have hσ_cont : ContinuousOn (fun x ↦ σ (ρ x)) (Icc 0 1) :=
    (hσ_inv_cont.inv₀ fun x hx ↦ inv_ne_zero (hσ_pos x hx).ne').congr fun x _ ↦ by dsimp; simp
  have hInt1 := int_unit (fun x ↦ (σ (ρ x) / 2) * (H' x) ^ 2)
    ((hσ_cont.div_const 2).mul (hH'_cont.pow 2))
  have hInt2 := int_unit (fun x ↦ C * H' x) (continuousOn_const.mul hH'_cont)
  have hcongr : ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x) (ρ' x) (j x) =
      ∫ x in (0 : ℝ)..1,
        (((σ (ρ x) / 2) * (H' x) ^ 2 + C * H' x) + C ^ 2 * (2 * σ (ρ x))⁻¹) := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; have hσ_ne := (hσ_pos x hx).ne'; dsimp only; rw [mftLagrangian_def, hj x hx]
    field_simp [hσ_ne]; ring
  have hcross : ∫ x in (0 : ℝ)..1, C * H' x = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hH x (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)) (int_unit _ hH'_cont)]
    simp [hH0, hH1]
  rw [hcongr, intervalIntegral.integral_add (hInt1.add hInt2)
      ((int_inv_two_sigma hσ_inv_cont hσ_pos).const_mul (C ^ 2)),
    intervalIntegral.integral_add hInt1 hInt2, hcross, add_zero,
    intervalIntegral.integral_const_mul]

include hj hH hH0 hH1 hH'_cont hσ_inv_cont hσ_pos in
/-- Time-slice optimality of `C = 0`: the slice action is bounded below by the reduced quadratic
integral, with equality if and only if `C = 0`. -/
theorem mftSliceAction_eq_reduced_iff :
    (∫ x in (0 : ℝ)..1, (σ (ρ x) / 2) * (H' x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x) (ρ' x) (j x)) ∧
      (∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x) (ρ' x) (j x) =
        ∫ x in (0 : ℝ)..1, (σ (ρ x) / 2) * (H' x) ^ 2 ↔ C = 0) := by
  rw [mftSliceAction_eq_reduced_add hj hH hH0 hH1 hH'_cont hσ_inv_cont hσ_pos]
  have hI_pos : 0 < ∫ x in (0 : ℝ)..1, (2 * σ (ρ x))⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (int_inv_two_sigma hσ_inv_cont hσ_pos)
      (fun x hx ↦ inv_pos.mpr (mul_pos two_pos (hσ_pos x (Ioo_subset_Icc_self hx)))) zero_lt_one
  refine ⟨by linarith [mul_nonneg (sq_nonneg C) hI_pos.le], fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hmul : C ^ 2 * ∫ x in (0 : ℝ)..1, (2 * σ (ρ x))⁻¹ = 0 := by linarith
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_right hI_pos.ne')

end SliceReduced

/-- Pointwise directional derivative at `ε = 0` of the perturbed reduced-action integrand
`(σ(ρ + ε * r) / 2) * (Hx + ε * hx) ^ 2`. -/
theorem hasDerivAt_mftReducedIntegrand_perturbation {σ : ℝ → ℝ} {ρ r Hx hx : ℝ}
    (hσ : DifferentiableAt ℝ σ ρ) :
    HasDerivAt (fun ε : ℝ ↦ (σ (ρ + ε * r) / 2) * (Hx + ε * hx) ^ 2)
      ((deriv σ ρ / 2) * r * Hx ^ 2 + σ ρ * Hx * hx) 0 := by
  have hlin1 : HasDerivAt (fun ε : ℝ ↦ ρ + ε * r) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const r |>.const_add ρ
  have hσ0 : HasDerivAt σ (deriv σ ρ) (ρ + (0 : ℝ) * r) := by simpa using hσ.hasDerivAt
  have hlin2 : HasDerivAt (fun ε : ℝ ↦ Hx + ε * hx) hx 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const hx |>.const_add Hx
  have hmul := ((hσ0.comp (0 : ℝ) hlin1).div_const 2).mul (hlin2.pow 2)
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp; ring

private lemma integrableOn_uIoc_swap_of_continuousOn (F : ℝ → ℝ → ℝ) {τ₀ τ : ℝ} (hτ : τ₀ ≤ τ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ)) :
    IntegrableOn (Function.uncurry fun t x ↦ F x t) (uIoc τ₀ τ ×ˢ uIoc (0 : ℝ) 1) := by
  refine ((hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_).swap
  rw [uIoc_of_le zero_le_one, uIoc_of_le hτ]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private lemma intervalIntegrable_spatial_of_continuousOn (F : ℝ → ℝ → ℝ) {τ₀ τ : ℝ} (hτ : τ₀ ≤ τ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ)) :
    IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1, F x t) volume τ₀ τ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
  have hint := integrableOn_uIoc_swap_of_continuousOn F hτ hF
  rw [uIoc_of_le zero_le_one, uIoc_of_le hτ, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hint
  simp_rw [intervalIntegral.integral_of_le zero_le_one]; exact hint.integral_prod_left

/-- Space-time integration-by-parts first-variation identity: for any perturbation `(r, h)`
satisfying the linearized continuity equation with `H(0, t) = H(1, t) = 0`, `r(0, t) = r(1, t) = 0`,
and `r(x, τ₀) = r(x, τ) = 0`, the first variation of `mftReducedAction` equals the space-time
pairing of `r` with `-∂_t H - D(ρ) ∂_{xx} H - (σ'(ρ) / 2) (∂_x H) ^ 2`. -/
theorem mftFirstVariation_eq_residual_integral {D σ : ℝ → ℝ} {ρ H r h : ℝ → ℝ → ℝ} {τ₀ τ : ℝ}
    (hτ : τ₀ ≤ τ) (hlin : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ, deriv (fun s ↦ r x s) t =
      deriv (fun y ↦ deriv (fun z ↦ D (ρ z t) * r z t) y) x -
        deriv (fun y ↦ deriv σ (ρ y t) * r y t * deriv (fun z ↦ H z t) y) x -
          deriv (fun y ↦ σ (ρ y t) * deriv (fun z ↦ h z t) y) x)
    (hH_bc : ∀ t ∈ Icc τ₀ τ, H 0 t = 0 ∧ H 1 t = 0) (hr_xbc : ∀ t ∈ Icc τ₀ τ, r 0 t = 0 ∧ r 1 t = 0)
    (hr_tbc : ∀ x ∈ Icc (0 : ℝ) 1, r x τ₀ = 0 ∧ r x τ = 0)
    (hH_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ H y t) (deriv (H · t) x) x)
    (hHx_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ deriv (H · t) y) (deriv (fun y ↦ deriv (H · t) y) x) x)
    (hH_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ, HasDerivAt (H x) (deriv (H x) t) t)
    (hr_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc τ₀ τ, HasDerivAt (r x) (deriv (r x) t) t)
    (hqD_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun z ↦ D (ρ z t) * r z t) (deriv (fun z ↦ D (ρ z t) * r z t) x) x)
    (hqDx_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun y ↦ deriv (fun z ↦ D (ρ z t) * r z t) y)
      (deriv (fun y ↦ deriv (fun z ↦ D (ρ z t) * r z t) y) x) x)
    (hqσ'_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun y ↦ deriv σ (ρ y t) * r y t * deriv (H · t) y)
      (deriv (fun y ↦ deriv σ (ρ y t) * r y t * deriv (H · t) y) x) x)
    (hqσh_x : ∀ t ∈ Icc τ₀ τ, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun y ↦ σ (ρ y t) * deriv (h · t) y) (deriv (fun y ↦ σ (ρ y t) * deriv (h · t) y) x) x)
    (hDρ_c : ContinuousOn (Function.uncurry fun x t ↦ D (ρ x t)) (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hσ'ρ_c : ContinuousOn (Function.uncurry fun x t ↦ deriv σ (ρ x t)) (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hH_c : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hr_c : ContinuousOn (Function.uncurry r) (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hHx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (H · t) x) (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hHxx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ deriv (H · t) y) x)
      (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hHt_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (H x) t) (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hrt_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (r x) t) (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hqDxx_c : ContinuousOn
      (Function.uncurry fun x t ↦ deriv (fun y ↦ deriv (fun z ↦ D (ρ z t) * r z t) y) x)
      (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hqσ'x_c : ContinuousOn
      (Function.uncurry fun x t ↦ deriv (fun y ↦ deriv σ (ρ y t) * r y t * deriv (H · t) y) x)
      (Icc 0 1 ×ˢ Icc τ₀ τ))
    (hqσhx_c : ContinuousOn
      (Function.uncurry fun x t ↦ deriv (fun y ↦ σ (ρ y t) * deriv (h · t) y) x)
      (Icc 0 1 ×ˢ Icc τ₀ τ)) :
    ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1,
        ((deriv σ (ρ x t) / 2) * r x t * (deriv (fun y ↦ H y t) x) ^ 2 +
          σ (ρ x t) * deriv (fun y ↦ H y t) x * deriv (fun y ↦ h y t) x) =
      ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, r x t * (-deriv (fun s ↦ H x s) t -
        D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
        (deriv σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) := by
  have slice_c {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
      {t : ℝ} (ht : t ∈ Icc τ₀ τ) : ContinuousOn (fun x ↦ F x t) (Icc 0 1) :=
    (hF.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl
  have tslice_c {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
      {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun t ↦ F x t) (Icc τ₀ τ) :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl
  have hRest_c : ContinuousOn (Function.uncurry fun x t ↦ r x t *
      (-D (ρ x t) * deriv (fun y ↦ deriv (H · t) y) x -
        (deriv σ (ρ x t) / 2) * (deriv (H · t) x) ^ 2)) (Icc 0 1 ×ˢ Icc τ₀ τ) :=
    (hr_c.mul ((hDρ_c.neg.mul hHxx_c).sub ((hσ'ρ_c.div_const 2).mul (hHx_c.pow 2)))).congr
      fun ⟨_, _⟩ _ ↦ rfl
  have hspatial : ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1,
        ((deriv σ (ρ x t) / 2) * r x t * (deriv (H · t) x) ^ 2 +
          σ (ρ x t) * deriv (H · t) x * deriv (h · t) x) =
      ∫ t in τ₀..τ, ((∫ x in (0 : ℝ)..1, H x t * deriv (r x) t) +
        ∫ x in (0 : ℝ)..1, r x t * (-D (ρ x t) * deriv (fun y ↦ deriv (H · t) y) x -
          (deriv σ (ρ x t) / 2) * (deriv (H · t) x) ^ 2)) := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hτ]; intro t ht; dsimp only
    obtain ⟨hH0, hH1⟩ := hH_bc t ht; obtain ⟨hr0, hr1⟩ := hr_xbc t ht
    have hHx_ct := slice_c hHx_c ht; have hHxx_ct := slice_c hHxx_c ht
    have ibp1 := ibp_unit_zero hH0 hH1 (hH_x t ht) (hqσh_x t ht) hHx_ct (slice_c hqσhx_c ht)
    have ibp2 := ibp_unit_zero hH0 hH1 (hH_x t ht) (hqσ'_x t ht) hHx_ct (slice_c hqσ'x_c ht)
    have ibp3 : ∫ x in (0 : ℝ)..1,
        H x t * deriv (fun y ↦ deriv (fun z ↦ D (ρ z t) * r z t) y) x =
        ∫ x in (0 : ℝ)..1, deriv (fun y ↦ deriv (H · t) y) x * (D (ρ x t) * r x t) := by
      have h2 := ibp_unit (hHx_x t ht) (hqD_x t ht) hHxx_ct (hd_cont (hqDx_x t ht))
      simp only [hr0, hr1, mul_zero, sub_self, zero_sub] at h2
      rw [ibp_unit_zero hH0 hH1 (hH_x t ht) (hqDx_x t ht) hHx_ct (slice_c hqDxx_c ht), h2, neg_neg]
    have iHD := int_unit (fun x ↦ H x t * deriv (fun y ↦ deriv (fun z ↦ D (ρ z t) * r z t) y) x)
      ((slice_c hH_c ht).mul (slice_c hqDxx_c ht))
    have iHσ' := int_unit
      (fun x ↦ H x t * deriv (fun y ↦ deriv σ (ρ y t) * r y t * deriv (H · t) y) x)
      ((slice_c hH_c ht).mul (slice_c hqσ'x_c ht))
    have iHh := int_unit (fun x ↦ H x t * deriv (fun y ↦ σ (ρ y t) * deriv (h · t) y) x)
      ((slice_c hH_c ht).mul (slice_c hqσhx_c ht))
    have jD := int_unit (fun x ↦ deriv (fun y ↦ deriv (H · t) y) x * (D (ρ x t) * r x t))
      (hHxx_ct.mul (hd_cont (hqD_x t ht)))
    have jσ' := int_unit (fun x ↦ deriv (H · t) x * (deriv σ (ρ x t) * r x t * deriv (H · t) x))
      (hHx_ct.mul (hd_cont (hqσ'_x t ht)))
    have jh := int_unit (fun x ↦ deriv (H · t) x * (σ (ρ x t) * deriv (h · t) x))
      (hHx_ct.mul (hd_cont (hqσh_x t ht)))
    have jRest := int_unit (fun x ↦ r x t * (-D (ρ x t) * deriv (fun y ↦ deriv (H · t) y) x -
      (deriv σ (ρ x t) / 2) * (deriv (H · t) x) ^ 2)) (slice_c hRest_c ht)
    have hrt_split : ∫ x in (0 : ℝ)..1, H x t * deriv (r x) t =
        (∫ x in (0 : ℝ)..1, H x t * deriv (fun y ↦ deriv (fun z ↦ D (ρ z t) * r z t) y) x) -
          (∫ x in (0 : ℝ)..1,
            H x t * deriv (fun y ↦ deriv σ (ρ y t) * r y t * deriv (H · t) y) x) -
          ∫ x in (0 : ℝ)..1, H x t * deriv (fun y ↦ σ (ρ y t) * deriv (h · t) y) x := by
      rw [← intervalIntegral.integral_sub iHD iHσ',
        ← intervalIntegral.integral_sub (iHD.sub iHσ') iHh]
      refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      intro x hx; dsimp only; linear_combination H x t * hlin x hx t ht
    rw [hrt_split, ibp1, ibp2, ibp3, sub_neg_eq_add, sub_neg_eq_add,
      ← intervalIntegral.integral_add jD jσ', ← intervalIntegral.integral_add (jD.add jσ') jh,
      ← intervalIntegral.integral_add ((jD.add jσ').add jh) jRest]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hHrt_c : ContinuousOn (Function.uncurry fun x t ↦ H x t * deriv (r x) t)
      (Icc 0 1 ×ˢ Icc τ₀ τ) := (hH_c.mul hrt_c).congr fun ⟨_, _⟩ _ ↦ rfl
  have hneg_rHt_c : ContinuousOn (Function.uncurry fun x t ↦ -r x t * deriv (H x) t)
      (Icc 0 1 ×ˢ Icc τ₀ τ) := (hr_c.neg.mul hHt_c).congr fun ⟨_, _⟩ _ ↦ rfl
  have htime_ibp : ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, H x t * deriv (r x) t =
      ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, (-r x t * deriv (H x) t) := by
    rw [intervalIntegral_intervalIntegral_swap
        (integrableOn_uIoc_swap_of_continuousOn _ hτ hHrt_c),
      intervalIntegral_intervalIntegral_swap
        (integrableOn_uIoc_swap_of_continuousOn _ hτ hneg_rHt_c)]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx
    have hH_tu := fun t (ht : t ∈ uIcc τ₀ τ) ↦ hH_t x hx t (uIcc_of_le hτ ▸ ht)
    have hr_tu := fun t (ht : t ∈ uIcc τ₀ τ) ↦ hr_t x hx t (uIcc_of_le hτ ▸ ht)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hH_tu hr_tu
      (ContinuousOn.intervalIntegrable_of_Icc hτ (tslice_c hHt_c hx))
      (ContinuousOn.intervalIntegrable_of_Icc hτ (tslice_c hrt_c hx))
    dsimp only; rw [hibp, (hr_tbc x hx).1, (hr_tbc x hx).2]
    simp only [mul_zero, sub_self, zero_sub, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hspatial, intervalIntegral.integral_add
      (intervalIntegrable_spatial_of_continuousOn _ hτ hHrt_c)
      (intervalIntegrable_spatial_of_continuousOn _ hτ hRest_c), htime_ibp,
    ← intervalIntegral.integral_add (intervalIntegrable_spatial_of_continuousOn _ hτ hneg_rHt_c)
      (intervalIntegrable_spatial_of_continuousOn _ hτ hRest_c)]
  refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hτ]; intro t ht; dsimp only
  rw [← intervalIntegral.integral_add
    (int_unit (fun x ↦ -r x t * deriv (H x) t) (slice_c hneg_rHt_c ht))
    (int_unit (fun x ↦ r x t * (-D (ρ x t) * deriv (fun y ↦ deriv (H · t) y) x -
      (deriv σ (ρ x t) / 2) * (deriv (H · t) x) ^ 2)) (slice_c hRest_c ht))]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Two-dimensional fundamental lemma of the calculus of variations on `[0, 1] × [τ₀, τ]`
(`τ₀ < τ`): if a jointly continuous residual `R` integrates to zero against every jointly
continuous perturbation `r` vanishing on the boundary of `[0, 1] × [τ₀, τ]`, then `R = 0` on
`(0, 1) × (τ₀, τ)`. -/
theorem eq_zero_on_Ioo_of_double_integral_mul_eq_zero {R : ℝ → ℝ → ℝ} {τ₀ τ : ℝ} (hτ : τ₀ < τ)
    (hR : ContinuousOn (Function.uncurry R) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
    (hvar : ∀ r : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry r) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ) →
      (∀ t ∈ Icc τ₀ τ, r 0 t = 0 ∧ r 1 t = 0) → (∀ x ∈ Icc (0 : ℝ) 1, r x τ₀ = 0 ∧ r x τ = 0) →
      ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, r x t * R x t = 0)
    {x₀ t₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Ioo τ₀ τ) : R x₀ t₀ = 0 := by
  let r : ℝ → ℝ → ℝ := fun x t ↦ x * (1 - x) * (t - τ₀) * (τ - t) * R x t
  have hr_cont : ContinuousOn (Function.uncurry r) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ) :=
    (((((continuousOn_fst.mul (continuousOn_const.sub continuousOn_fst)).mul
      (continuousOn_snd.sub continuousOn_const)).mul
      (continuousOn_const.sub continuousOn_snd))).mul hR).congr fun ⟨_, _⟩ _ ↦ rfl
  have hzero := hvar r hr_cont (fun t _ ↦ by simp [r]) (fun x _ ↦ by simp [r])
  let Φ : ℝ × ℝ → ℝ := fun p ↦ r p.2 p.1 * R p.2 p.1
  have hΦ_eq (p : ℝ × ℝ) : Φ p = p.2 * (1 - p.2) * (p.1 - τ₀) * (τ - p.1) * (R p.2 p.1) ^ 2 := by
    dsimp [Φ, r]; ring
  have hΦ_cont : ContinuousOn Φ (Icc τ₀ τ ×ˢ Icc (0 : ℝ) 1) :=
    ((hr_cont.mul hR).comp continuous_swap.continuousOn
      (fun _ (hp : _ ∈ Icc τ₀ τ ×ˢ Icc (0 : ℝ) 1) ↦ ⟨hp.2, hp.1⟩)).congr fun ⟨_, _⟩ _ ↦ rfl
  have hΦ_int : IntegrableOn Φ (Ioc τ₀ τ ×ˢ Ioc (0 : ℝ) 1) :=
    (hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hset_zero : ∫ p in Ioc τ₀ τ ×ˢ Ioc (0 : ℝ) 1, Φ p = 0 := by
    have hprod := setIntegral_prod Φ (by rwa [Measure.volume_eq_prod] at hΦ_int)
    rw [← Measure.volume_eq_prod] at hprod; rw [hprod]
    simpa [Φ, intervalIntegral.integral_of_le hτ.le,
      intervalIntegral.integral_of_le zero_le_one] using hzero
  have hΦ_nonneg : 0 ≤ᵐ[volume.restrict (Ioc τ₀ τ ×ˢ Ioc (0 : ℝ) 1)] Φ := by
    rw [Filter.EventuallyLE, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp ↦ (hΦ_eq p).symm ▸ mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hp.2.1.le (sub_nonneg.mpr hp.2.2)) (sub_nonneg.mpr hp.1.1.le))
      (sub_nonneg.mpr hp.1.2)) (sq_nonneg _)
  by_contra hR_ne
  have hp₀_pos : 0 < Φ (t₀, x₀) := (hΦ_eq (t₀, x₀)).symm ▸ mul_pos (mul_pos (mul_pos
    (mul_pos hx₀.1 (sub_pos.mpr hx₀.2)) (sub_pos.mpr ht₀.1)) (sub_pos.mpr ht₀.2))
    (sq_pos_of_ne_zero hR_ne)
  have hV_open : IsOpen ((Ioo τ₀ τ ×ˢ Ioo (0 : ℝ) 1) ∩ Φ ⁻¹' {y : ℝ | y ≠ 0}) :=
    (hΦ_cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).isOpen_inter_preimage
      (isOpen_Ioo.prod isOpen_Ioo) isOpen_compl_singleton
  have hsupp_pos : 0 < volume (Function.support Φ ∩ (Ioc τ₀ τ ×ˢ Ioc (0 : ℝ) 1)) :=
    (hV_open.measure_pos volume ⟨(t₀, x₀), ⟨ht₀, hx₀⟩, hp₀_pos.ne'⟩).trans_le
      (measure_mono fun _ hp ↦ ⟨hp.2, Ioo_subset_Ioc_self hp.1.1, Ioo_subset_Ioc_self hp.1.2⟩)
  linarith [(setIntegral_pos_iff_support_of_nonneg_ae hΦ_nonneg hΦ_int).mpr hsupp_pos]

/-- Variational stationarity of the MFT adjoint residual against continuous boundary-vanishing
density perturbations `r` yields the second MFT Hamilton equation on `(0, 1) × (τ₀, τ)`. -/
theorem mftHamilton_adjoint_eq_of_stationary_residual {D σ : ℝ → ℝ} {ρ H : ℝ → ℝ → ℝ}
    {τ₀ τ : ℝ} (hτ : τ₀ < τ)
    (hR : ContinuousOn (Function.uncurry fun x t ↦
      -deriv (fun s ↦ H x s) t - D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
        (deriv σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ))
    (hvar : ∀ r : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry r) (Icc (0 : ℝ) 1 ×ˢ Icc τ₀ τ) →
      (∀ t ∈ Icc τ₀ τ, r 0 t = 0 ∧ r 1 t = 0) → (∀ x ∈ Icc (0 : ℝ) 1, r x τ₀ = 0 ∧ r x τ = 0) →
      ∫ t in τ₀..τ, ∫ x in (0 : ℝ)..1, r x t *
        (-deriv (fun s ↦ H x s) t - D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
          (deriv σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2) = 0)
    {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo τ₀ τ) :
    deriv (fun s ↦ H x s) t = -D (ρ x t) * deriv (fun y ↦ deriv (fun z ↦ H z t) y) x -
      (deriv σ (ρ x t) / 2) * (deriv (fun y ↦ H y t) x) ^ 2 := by
  linarith [eq_zero_on_Ioo_of_double_integral_mul_eq_zero hτ hR hvar hx ht]

/-- Non-degenerate boundary-driven steady-state solution of `SatisfiesMFTHamilton1D`: for constant
diffusivity `D₀`, arbitrary mobility `σ`, and reservoir densities `ρ₁`, `ρ₂`, the linear profile
`ρ(x, t) = ρ₁ + (ρ₂ - ρ₁) * x` paired with `H = 0` solves the coupled MFT Hamilton system. -/
theorem satisfiesMFTHamilton1D_steady_linear (D₀ : ℝ) (σ : ℝ → ℝ) (ρ₁ ρ₂ τ₀ τ : ℝ) :
    SatisfiesMFTHamilton1D (fun _ ↦ D₀) σ
      (fun x _ ↦ ρ₁ + (ρ₂ - ρ₁) * x) (fun _ _ ↦ 0) τ₀ τ := fun _ _ _ _ ↦ ⟨by simp, by simp⟩

end

end Papers.arxiv_2505_15618
