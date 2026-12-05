module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.Defs
public import Papers.arxiv_2508_19330.TBAEquations

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Counterexamples and Sharp Repairs for Source Equation Discrepancies

This module establishes standard-Lean-axioms counterexamples showing that fourteen literal printed
equations in `main.tex` fail as written, paired with their
repaired exact identities.

## Main results

- `erratum_eq172_tba_bc_factor_two`: the TBA asymptotic boundary condition (`main.tex:172`) with
  `x = μ * h / T` in `main.tex:186, 191` yields limit `-2 * (μ * h / T) ≠ -(μ * h / T)` when
  `μ * h / T ≠ 0`, whereas `x = μ * h / (2 * T)` satisfies `SatisfiesTBABoundaryCond μ h T`.
- `erratum_eq230_partition_sign` and `eq230_partition_sign_repair`: the missing minus signs in
  `main.tex:230` fail at `T = 1, F₁ = F₂ = 0` (`1/2 ≠ 2`), whereas
  `exp (-(1/T) * multiTowerFreeEnergy T Fs) = ∑ i, exp (-(1/T) * Fs i)`.
- `erratum_eq11_variable_entropy`, `eq11_variable_entropy_repair`, and
  `eq11_constant_entropy_case`: omitting `T * d/dT (-(F_i - Δ_i)/T)` in Eq. (11)
  (`main.tex:234--240`, `942--955`, `1109--1122`) fails when tower entropies vary with
  temperature (`F₁(T) = 1 - T * (1 + T)`, `F₂(T) = -T` at `T = 1`), and holds once the `d/dT`
  contribution is included (collapsing to the printed formula for affine free energies).
- `erratum_eq243_ysrII_energy_eq_mass`: the chain `E_δ = m > -m * sin (π * δ) > 0`
  (`main.tex:243`) is inconsistent in YSR II (`1 < δ < 3/2`) since `ysrEnergy m δ < m`.
- `erratum_eq322_ysrII_energy_sign`: the dropped minus sign `m * sin (π * δ) > 0` in YSR II
  (`main.tex:322`) is strictly negative, whereas `ysrEnergy m δ = -m * sin (π * δ) ∈ (0, m)`.
- `erratum_eqS8_factor_two` and `eqS8_factor_two_repair`: omitting the factor of `2` on the
  convolution term in `main.tex:450` gives `(2*N+2)/3 ≠ (N+1)/2 = fourierRhoKondo N b d 0`.
- `erratum_eqS16_cosh_vs_cos` and `erratum_eqS17_sech_half`: `cosh (b*ω)` vs `cos (b*ω)`
  (`main.tex:523, 569`) and `sech (ω/4)` vs `sech (ω/2)` (`main.tex:568`).
- `erratum_eq683_constant_shift`: the `-4π` constant shift in `main.tex:653, 683` gives
  `-π + (-4π)/2 = -3π ≠ 0` under `(1 - G)` reduction, whereas `+2π` cancels `-π` to `0`.
- `erratum_eq716_dual_tba_index`: freezing `η_n⁻¹` instead of `η_m⁻¹` in `main.tex:716` fails
  both on finite sums (`2 * ln 2 ≠ ln 2 + ln (4/3)`) and on the physical `h = 0` summability test.
- `erratum_eqS47_sign`: dropping the overall minus sign in `main.tex:867` flips `S^(T₂)(∞)`
  from `-ln 2` to `+ln 2`.
- `erratum_eq962_half_integer_cutoff` and `eq962_non_half_integer_repair`: using `⌈2δ⌉` and
  `⌊2δ⌋` in `main.tex:962--972` collapses at half-integer `δ = 2` (`2*δ ∈ ℤ`), whereas
  `2*δ ∉ ℤ` ensures `⌈2δ⌉ = ⌊2δ⌋ + 1` matching `splitTower1FreeEnergy`, `splitTower2FreeEnergy`,
  and `splitTower3FreeEnergy`.
- `erratum_eq1027_truncated_cauchy_kernel`, `erratum_eq1031_truncated_closure`, and
  `eq1031_truncated_closure_repair`: in Section S.3 (`main.tex:1027, 1031`), the rescaled width
  `n * π / 2` gives `cauchyKernel (n * π) ≠ cauchyKernel n`, and the truncated closure shifts the
  operator and string indices so it fails on `η_n = (n + 1)² - 1` for every `n_max ≥ 1`.
- `erratum_eq1047_fixedN_gap`: `m + m * cos (π * δ) > 1` (`main.tex:1047`) fails at
  `m = 1, δ = 3/4`, whereas `m + |ysrEnergy m δ| = m + m * sin (π * δ) > m`.

## Source correspondence

- `main.tex`, lines 172, 186, 191, 230, 234--240, 243, 322, 450,
  523, 568--569, 653, 683, 716, 867, 942--955, 962--972, 1027, 1031, 1047, and 1109--1122.
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### Partition-Function Sign and Variable-Entropy Mixing/Activation Formula -/

/-- Counterexample showing the sign-inverted partition relation fails at `T = 1`,
`F₁ = F₂ = 0`. -/
theorem erratum_eq230_partition_sign :
    Real.exp ((1 : ℝ)⁻¹ * multiTowerFreeEnergy 1 ![0, 0]) = 1 / 2 ∧
      Real.exp ((1 : ℝ)⁻¹ * 0) + Real.exp ((1 : ℝ)⁻¹ * 0) = 2 ∧
      Real.exp ((1 : ℝ)⁻¹ * multiTowerFreeEnergy 1 ![0, 0]) ≠
        Real.exp ((1 : ℝ)⁻¹ * 0) + Real.exp ((1 : ℝ)⁻¹ * 0) := by
  rw [multiTowerFreeEnergy_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_div,
    Real.exp_zero, inv_one, one_mul, neg_one_mul]
  norm_num [Real.exp_neg, Real.exp_log zero_lt_two]

/-- Sharp repaired partition identity for `multiTowerFreeEnergy` at any nonzero temperature. -/
theorem eq230_partition_sign_repair {k : ℕ} [NeZero k] {T : ℝ} (hT : T ≠ 0)
    (Fs : Fin k → ℝ) :
    Real.exp (-(1 / T) * multiTowerFreeEnergy T Fs) =
      ∑ i : Fin k, Real.exp (-(1 / T) * Fs i) := by
  rw [multiTowerFreeEnergy_def]
  have hsum_pos : 0 < ∑ i : Fin k, Real.exp (-Fs i / T) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have harg : -(1 / T) * (-T * Real.log (∑ i : Fin k, Real.exp (-Fs i / T))) =
      Real.log (∑ i : Fin k, Real.exp (-Fs i / T)) := by
    field_simp [hT]
  rw [harg, Real.exp_log hsum_pos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ring

/-- Exact multi-tower impurity entropy identity including the `T * d/dT (-(F_i - Δ_i)/T)` terms
that vanish only when the effective tower entropies are temperature-independent. -/
theorem eq11_variable_entropy_repair {k : ℕ} [NeZero k] {T : ℝ} (hT : T ≠ 0)
    (Fs : Fin k → ℝ → ℝ) (Δ : Fin k → ℝ)
    (hdiff : ∀ i : Fin k, DifferentiableAt ℝ (Fs i) T) :
    let Z := ∑ i : Fin k, Real.exp (-(Fs i T - Δ i) / T - Δ i / T)
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t (fun i ↦ Fs i t)) T =
      Real.log Z +
        (∑ i : Fin k, Real.exp (-(Fs i T - Δ i) / T - Δ i / T) *
          (Δ i / T + T * deriv (fun t ↦ -(Fs i t - Δ i) / t) T)) / Z := by
  have hexp_eq : ∀ (i : Fin k) (t : ℝ),
      Real.exp (-Fs i t / t) = Real.exp (-(Fs i t - Δ i) / t - Δ i / t) := fun i t ↦ by
    congr 1; ring
  have hterm : ∀ i : Fin k, HasDerivAt (fun t ↦ Real.exp (-Fs i t / t))
      (Real.exp (-Fs i T / T) * deriv (fun t ↦ -Fs i t / t) T) T := fun i ↦
    (((hdiff i).neg.div differentiableAt_id hT).hasDerivAt).exp
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin k, Real.exp (-Fs i t / t))
      (∑ i : Fin k, Real.exp (-Fs i T / T) * deriv (fun t ↦ -Fs i t / t) T) T :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hsum_pos : 0 < ∑ i : Fin k, Real.exp (-Fs i T / T) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog : HasDerivAt (fun t ↦ Real.log (∑ i : Fin k, Real.exp (-Fs i t / t)))
      ((∑ i : Fin k, Real.exp (-Fs i T / T) * deriv (fun t ↦ -Fs i t / t) T) /
        (∑ i : Fin k, Real.exp (-Fs i T / T))) T :=
    hsum.log hsum_pos.ne'
  have hF : HasDerivAt (fun t ↦ multiTowerFreeEnergy t (fun i ↦ Fs i t))
      ((-1) * Real.log (∑ i : Fin k, Real.exp (-Fs i T / T)) +
        (-T) * ((∑ i : Fin k, Real.exp (-Fs i T / T) * deriv (fun t ↦ -Fs i t / t) T) /
          (∑ i : Fin k, Real.exp (-Fs i T / T)))) T := by
    simpa only [multiTowerFreeEnergy_def] using (hasDerivAt_neg T).fun_mul hlog
  rw [impurityEntropy_def, hF.deriv]
  have hsplit : ∀ i : Fin k,
      T * deriv (fun t ↦ -Fs i t / t) T =
        Δ i / T + T * deriv (fun t ↦ -(Fs i t - Δ i) / t) T := by
    intro i
    have h1 : DifferentiableAt ℝ (fun t ↦ -(Fs i t - Δ i) / t) T :=
      ((hdiff i).sub_const (Δ i)).neg.div differentiableAt_id hT
    have hd2 : HasDerivAt (fun t ↦ Δ i / t) (-Δ i / T ^ 2) T := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hT).const_mul (Δ i)
    have hd := h1.hasDerivAt.fun_sub hd2
    have hrel : (fun t ↦ -Fs i t / t) = fun t ↦ -(Fs i t - Δ i) / t - Δ i / t := by
      ext t; ring
    rw [hrel, hd.deriv]
    field_simp [hT]
    ring
  dsimp only
  simp_rw [← hexp_eq]
  have hnum : T * (∑ i : Fin k, Real.exp (-Fs i T / T) * deriv (fun t ↦ -Fs i t / t) T) =
      ∑ i : Fin k, Real.exp (-Fs i T / T) *
        (Δ i / T + T * deriv (fun t ↦ -(Fs i t - Δ i) / t) T) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hsplit i]; ring
  calc
    -((-1) * Real.log (∑ i : Fin k, Real.exp (-Fs i T / T)) +
        (-T) * ((∑ i : Fin k, Real.exp (-Fs i T / T) * deriv (fun t ↦ -Fs i t / t) T) /
          (∑ i : Fin k, Real.exp (-Fs i T / T))))
      = Real.log (∑ i : Fin k, Real.exp (-Fs i T / T)) +
          (T * ∑ i : Fin k, Real.exp (-Fs i T / T) * deriv (fun t ↦ -Fs i t / t) T) /
            (∑ i : Fin k, Real.exp (-Fs i T / T)) := by ring
    _ = Real.log (∑ i : Fin k, Real.exp (-Fs i T / T)) +
          (∑ i : Fin k, Real.exp (-Fs i T / T) *
            (Δ i / T + T * deriv (fun t ↦ -(Fs i t - Δ i) / t) T)) /
            (∑ i : Fin k, Real.exp (-Fs i T / T)) := by rw [hnum]

/-- When every tower free energy has affine form `Δ_i - T * S₀_i` (constant entropy `S₀_i`), the
general formula reduces to the printed mixing-plus-activation identity. -/
theorem eq11_constant_entropy_case {k : ℕ} [NeZero k] {T : ℝ} (hT : T ≠ 0)
    (Δ S₀ : Fin k → ℝ) :
    let Z := ∑ i : Fin k, Real.exp (S₀ i - Δ i / T)
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t (fun i ↦ Δ i - t * S₀ i)) T =
      Real.log Z + (∑ i : Fin k, (Δ i / T) * Real.exp (S₀ i - Δ i / T)) / Z := by
  have hdiff : ∀ i : Fin k, DifferentiableAt ℝ (fun t ↦ Δ i - t * S₀ i) T := fun i ↦
    (differentiableAt_const _).sub (differentiableAt_id.mul_const _)
  have hrep := eq11_variable_entropy_repair hT (fun i t ↦ Δ i - t * S₀ i) Δ hdiff
  have hconst : ∀ i : Fin k, deriv (fun t ↦ -((Δ i - t * S₀ i) - Δ i) / t) T = 0 := by
    intro i
    have hev : (fun t ↦ -((Δ i - t * S₀ i) - Δ i) / t) =ᶠ[𝓝 T] fun _ ↦ S₀ i := by
      filter_upwards [isOpen_ne.mem_nhds hT] with t ht
      rw [show -(Δ i - t * S₀ i - Δ i) = t * S₀ i by ring]
      field_simp [ht]
    rw [hev.deriv_eq, deriv_const]
  have hsimp : ∀ i : Fin k, -((Δ i - T * S₀ i) - Δ i) / T = S₀ i := fun i ↦ by
    rw [show -(Δ i - T * S₀ i - Δ i) = T * S₀ i by ring]
    field_simp [hT]
  dsimp only at hrep ⊢
  simp_rw [hconst, hsimp, mul_zero, add_zero] at hrep
  rw [hrep]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Counterexample showing the constant-entropy mixing-activation identity fails when tower
entropies vary with temperature: for `F₁(T) = 1 - T(1 + T)` and `F₂(T) = -T` at `T = 1` with
`Δ = 1`, the true entropy is `ln 2 + 2`, while evaluating the naive formula with
`S_i = -deriv F_i 1` gives `1 + ln(e + 1) + e/(e + 1)`. -/
theorem erratum_eq11_variable_entropy :
    let F₁ : ℝ → ℝ := fun t ↦ 1 - t * (1 + t)
    let F₂ : ℝ → ℝ := fun t ↦ -t
    let S₁ := -deriv F₁ 1
    let S₂ := -deriv F₂ 1
    let Z_lit := Real.exp (S₁ - (1 : ℝ)⁻¹ * 1) + Real.exp S₂
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t ![F₁ t, F₂ t]) 1 = Real.log 2 + 2 ∧
      Real.log Z_lit + (1 / 1) * Real.exp (S₁ - (1 : ℝ)⁻¹ * 1) / Z_lit =
        1 + Real.log (Real.exp 1 + 1) + Real.exp 1 / (Real.exp 1 + 1) ∧
      impurityEntropy (fun t ↦ multiTowerFreeEnergy t ![F₁ t, F₂ t]) 1 ≠
        Real.log Z_lit + (1 / 1) * Real.exp (S₁ - (1 : ℝ)⁻¹ * 1) / Z_lit := by
  let F₁ : ℝ → ℝ := fun t ↦ 1 - t * (1 + t)
  let F₂ : ℝ → ℝ := fun t ↦ -t
  let Fs : Fin 2 → ℝ → ℝ := ![F₁, F₂]
  let Δ : Fin 2 → ℝ := ![1, 0]
  have hF1 : HasDerivAt F₁ (-3) 1 := by
    have h : HasDerivAt (fun t : ℝ ↦ 1 - t * (1 + t)) (0 - (1 * (1 + 1) + 1 * (0 + 1))) 1 :=
      (hasDerivAt_const 1 1).fun_sub
        ((hasDerivAt_id 1).fun_mul ((hasDerivAt_const 1 1).fun_add (hasDerivAt_id 1)))
    convert h using 1; norm_num
  have hF2 : HasDerivAt F₂ (-1) 1 := by
    simpa [F₂] using (hasDerivAt_id (1 : ℝ)).fun_neg
  have hdiff : ∀ i : Fin 2, DifferentiableAt ℝ (Fs i) 1 := fun i ↦ by
    fin_cases i
    · exact hF1.differentiableAt
    · exact hF2.differentiableAt
  have hrep := eq11_variable_entropy_repair one_ne_zero Fs Δ hdiff
  have hd0 : deriv (fun t : ℝ ↦ -(Fs 0 t - Δ 0) / t) 1 = 1 := by
    have hev : (fun t : ℝ ↦ -(Fs 0 t - Δ 0) / t) =ᶠ[𝓝 1] fun t ↦ 1 + t := by
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
      dsimp [Fs, F₁, Δ]; field_simp [ht]; ring
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) 1 :=
      (hasDerivAt_const 1 (1 : ℝ)).fun_add (hasDerivAt_id 1)
    rw [h1.deriv]; norm_num
  have hd1 : deriv (fun t : ℝ ↦ -(Fs 1 t - Δ 1) / t) 1 = 0 := by
    have hev : (fun t : ℝ ↦ -(Fs 1 t - Δ 1) / t) =ᶠ[𝓝 1] fun _ ↦ 1 := by
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
      dsimp [Fs, F₂, Δ]
      rw [show -(-t - 0) = t by ring]
      field_simp [ht]
    rw [hev.deriv_eq, deriv_const]
  have hfun : (fun t ↦ multiTowerFreeEnergy t ![F₁ t, F₂ t]) =
      fun t ↦ multiTowerFreeEnergy t (fun i ↦ Fs i t) := by
    ext t; congr 1; ext i; fin_cases i <;> rfl
  have hexact : impurityEntropy (fun t ↦ multiTowerFreeEnergy t ![F₁ t, F₂ t]) 1 =
      Real.log 2 + 2 := by
    rw [hfun, hrep]
    simp only [Fin.sum_univ_two]
    dsimp [Fs, F₁, F₂, Δ] at hd0 hd1 ⊢
    rw [hd0, hd1]
    have hlog : Real.log (Real.exp 1 + Real.exp 1) = Real.log 2 + 1 := by
      rw [show Real.exp 1 + Real.exp 1 = 2 * Real.exp 1 by ring,
        Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
    norm_num
    rw [hlog]
    have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hene]
    ring
  have hlit_val :
      let S₁ := -deriv F₁ 1
      let S₂ := -deriv F₂ 1
      let Z_lit := Real.exp (S₁ - (1 : ℝ)⁻¹ * 1) + Real.exp S₂
      Real.log Z_lit + (1 / 1) * Real.exp (S₁ - (1 : ℝ)⁻¹ * 1) / Z_lit =
        1 + Real.log (Real.exp 1 + 1) + Real.exp 1 / (Real.exp 1 + 1) := by
    dsimp only
    rw [hF1.deriv, hF2.deriv]
    norm_num
    have hfac : Real.exp 2 + Real.exp 1 = Real.exp 1 * (Real.exp 1 + 1) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
    have he1p : 0 < Real.exp 1 + 1 := add_pos (Real.exp_pos 1) zero_lt_one
    rw [hfac, Real.log_mul (Real.exp_pos 1).ne' he1p.ne', Real.log_exp]
    have hnum : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hnum]
    have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hene, he1p.ne']
  have hlt : Real.log 2 + 2 < 1 + Real.log (Real.exp 1 + 1) + Real.exp 1 / (Real.exp 1 + 1) := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have he1p : 0 < Real.exp 1 + 1 := by linarith
    have hx_gt : 1 < (2 * Real.exp 1) / (Real.exp 1 + 1) := by
      rw [one_lt_div he1p]; linarith
    have hlog_ineq : Real.log ((2 * Real.exp 1) / (Real.exp 1 + 1)) <
        (2 * Real.exp 1) / (Real.exp 1 + 1) - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) hx_gt.ne'
    rw [Real.log_div (by positivity) he1p.ne',
      Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp] at hlog_ineq
    have hfrac : (2 * Real.exp 1) / (Real.exp 1 + 1) - 1 < Real.exp 1 / (Real.exp 1 + 1) := by
      have : (2 * Real.exp 1) / (Real.exp 1 + 1) - 1 = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
        field_simp [he1p.ne']; ring
      rw [this]
      exact div_lt_div_of_pos_right (by linarith) he1p
    linarith
  refine ⟨hexact, hlit_val, ?_⟩
  rw [hexact, hlit_val]
  exact hlt.ne

/-! ### Bound-State Sign, Fourier Densities, and Asymptotic Tower-2 Entropy -/

/-- The YSR II bound-state sign discrepancy: `m * sin (π * δ)` is strictly negative, whereas
`ysrEnergy m δ = -m * sin (π * δ)` lies in `(0, m)`. -/
theorem erratum_eq322_ysrII_energy_sign {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    m * Real.sin (Real.pi * δ) < 0 ∧
      ¬ (0 < m * Real.sin (Real.pi * δ)) ∧
      0 < ysrEnergy m δ ∧ ysrEnergy m δ < m := by
  rw [isYSRIIPhase_iff] at hδ
  have hsin : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (δ - 1)) := by
    rw [show Real.pi * δ = Real.pi * (δ - 1) + Real.pi by ring, Real.sin_add_pi]
  have hpos : 0 < Real.sin (Real.pi * (δ - 1)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hlt1 : Real.sin (Real.pi * (δ - 1)) < Real.sin (Real.pi / 2) :=
    Real.strictMonoOn_sin ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], le_rfl⟩ (by nlinarith [Real.pi_pos])
  rw [Real.sin_pi_div_two] at hlt1
  have hm_neg : m * Real.sin (Real.pi * δ) < 0 := by rw [hsin]; nlinarith
  rw [ysrEnergy_def]
  exact ⟨hm_neg, hm_neg.not_gt, by linarith, by rw [hsin]; nlinarith⟩

/-- Witness showing `IsYSRIIPhase` is nonempty and `sin (π * 5/4) < 0`. -/
theorem erratum_eq322_ysrII_energy_sign_witness :
    IsYSRIIPhase (5 / 4) ∧
      (1 : ℝ) * Real.sin (Real.pi * (5 / 4)) < 0 ∧
      0 < ysrEnergy 1 (5 / 4) := by
  have hδ : IsYSRIIPhase (5 / 4) := by rw [isYSRIIPhase_iff]; norm_num
  have h := erratum_eq322_ysrII_energy_sign zero_lt_one hδ
  exact ⟨hδ, h.1, h.2.2.1⟩

/-- Zero-mode discrepancy from the missing factor of `2` on the integral term in the Kondo root
density equation: `(2 * N + 2) / 3 ≠ (N + 1) / 2 = fourierRhoKondo N b d 0`. -/
theorem erratum_eqS8_factor_two (N : ℕ) (b d : ℝ) :
    (2 * (N : ℝ) + 2) / 3 ≠ fourierRhoKondo N b d 0 ∧
      (2 * (1 : ℝ) + 2) / 3 = 4 / 3 ∧ fourierRhoKondo 1 b d 0 = 1 := by
  rw [fourierRhoKondo_def, fourierRhoKondo_def]
  simp only [mul_zero, Real.cos_zero, abs_zero, zero_div, Real.exp_zero, Real.cosh_zero,
    Nat.cast_one]
  refine ⟨?_, by norm_num, by norm_num⟩
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Repaired Kondo Fourier integral identity with the missing factor of `2` restored. -/
theorem eqS8_factor_two_repair (N : ℕ) (b d ω : ℝ) :
    2 * (1 + Real.exp (-|ω|)) * fourierRhoKondo N b d ω =
      2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) +
        2 * Real.cos (d * ω) * Real.exp (-|ω| / 2) + Real.exp (-|ω| / 2) - 1 := by
  rw [fourierRhoKondo_def]
  have hcosh : 4 * Real.cosh (ω / 2) = 2 * (Real.exp (|ω| / 2) + Real.exp (-|ω| / 2)) := by
    rw [← Real.cosh_abs (ω / 2), Real.cosh_eq, abs_div, abs_two]; ring
  have hexp1 : Real.exp (-|ω| / 2) * Real.exp (|ω| / 2) = 1 := by
    rw [← Real.exp_add, show -|ω| / 2 + |ω| / 2 = 0 by ring, Real.exp_zero]
  have hexp2 : Real.exp (-|ω| / 2) * Real.exp (-|ω| / 2) = Real.exp (-|ω|) := by
    rw [← Real.exp_add, show -|ω| / 2 + -|ω| / 2 = -|ω| by ring]
  have hpref :
      2 * (1 + Real.exp (-|ω|)) * (1 / (4 * Real.cosh (ω / 2))) = Real.exp (-|ω| / 2) := by
    rw [mul_one_div, div_eq_iff (by positivity), hcosh]
    calc
      2 * (1 + Real.exp (-|ω|)) =
          2 * (Real.exp (-|ω| / 2) * Real.exp (|ω| / 2) +
            Real.exp (-|ω| / 2) * Real.exp (-|ω| / 2)) := by rw [hexp1, hexp2]
      _ = Real.exp (-|ω| / 2) * (2 * (Real.exp (|ω| / 2) + Real.exp (-|ω| / 2))) := by ring
  calc
    2 * (1 + Real.exp (-|ω|)) * ((1 / (4 * Real.cosh (ω / 2))) *
        (2 * (N : ℝ) * Real.cos (b * ω) + 2 * Real.cos (d * ω) + 1 - Real.exp (|ω| / 2)))
      = (2 * (1 + Real.exp (-|ω|)) * (1 / (4 * Real.cosh (ω / 2)))) *
          (2 * (N : ℝ) * Real.cos (b * ω) + 2 * Real.cos (d * ω) + 1 - Real.exp (|ω| / 2)) := by
        ring
    _ = Real.exp (-|ω| / 2) *
          (2 * (N : ℝ) * Real.cos (b * ω) + 2 * Real.cos (d * ω) + 1 - Real.exp (|ω| / 2)) := by
        rw [hpref]
    _ = 2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) +
          2 * Real.cos (d * ω) * Real.exp (-|ω| / 2) + Real.exp (-|ω| / 2) - 1 := by
        linear_combination -hexp1

/-- Counterexample showing `cosh (b * ω)` in place of `cos (b * ω)` in `tilde ρ_{|B⟩}` fails
strictly at `N = 1, b = 1, ω = 1`. -/
theorem erratum_eqS16_cosh_vs_cos (δ : ℝ) :
    Real.cos ((1 : ℝ) * 1) < Real.cosh ((1 : ℝ) * 1) ∧
      fourierRhoB 1 1 δ 1 <
        (1 / (4 * Real.cosh ((1 : ℝ) / 2))) *
          (2 * (1 : ℝ) * Real.cosh (1 * 1) - 2 * Real.cosh ((δ - 1) * 1) + 1 -
            Real.exp (|(1 : ℝ)| / 2)) := by
  have hcos_lt : Real.cos ((1 : ℝ) * 1) < Real.cosh ((1 : ℝ) * 1) :=
    (Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr (by norm_num))
  refine ⟨hcos_lt, ?_⟩
  rw [fourierRhoB_def]
  have hpref : 0 < 1 / (4 * Real.cosh ((1 : ℝ) / 2)) := by positivity
  simp only [Nat.cast_one, mul_one] at hcos_lt ⊢
  exact mul_lt_mul_of_pos_left (by linarith) hpref

/-- Counterexample showing both the `sech (ω / 4)` vs `sech (ω / 2)` prefactor error (isolated at
`b = 0, ω = 4`) and the `cosh (b * ω)` vs `cos (b * ω)` error (at `b = 1, ω = 4`) in
`tilde ρ_{|Ũ⟩}`. -/
theorem erratum_eqS17_sech_half :
    1 / Real.cosh ((4 : ℝ) / 2) < 1 / Real.cosh ((4 : ℝ) / 4) ∧
      (1 / (4 * Real.cosh ((4 : ℝ) / 4))) *
          (2 * (1 : ℝ) * Real.cosh (0 * 4) - Real.exp ((5 / 4 - 5 / 2) * |(4 : ℝ)|) -
            Real.exp ((5 / 4 - 3 / 2) * |(4 : ℝ)|) -
            2 * Real.exp (-((5 / 4 - 1 / 2) * |(4 : ℝ)|)) - Real.exp (|(4 : ℝ)| / 2) + 1) ≠
        fourierRhoUTilde 1 0 (5 / 4) 4 ∧
      (1 / (4 * Real.cosh ((4 : ℝ) / 4))) *
          (2 * (1 : ℝ) * Real.cosh (1 * 4) - Real.exp ((5 / 4 - 5 / 2) * |(4 : ℝ)|) -
            Real.exp ((5 / 4 - 3 / 2) * |(4 : ℝ)|) -
            2 * Real.exp (-((5 / 4 - 1 / 2) * |(4 : ℝ)|)) - Real.exp (|(4 : ℝ)| / 2) + 1) ≠
        fourierRhoUTilde 1 1 (5 / 4) 4 := by
  have hcosh_lt : Real.cosh ((4 : ℝ) / 4) < Real.cosh ((4 : ℝ) / 2) :=
    Real.cosh_lt_cosh.mpr (by norm_num)
  have hsech : 1 / Real.cosh ((4 : ℝ) / 2) < 1 / Real.cosh ((4 : ℝ) / 4) :=
    one_div_lt_one_div_of_lt (Real.cosh_pos _) hcosh_lt
  have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he2 : 4 < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hbr0_neg :
      2 * (1 : ℝ) * Real.cosh (0 * 4) - Real.exp ((5 / 4 - 5 / 2) * |(4 : ℝ)|) -
        Real.exp ((5 / 4 - 3 / 2) * |(4 : ℝ)|) -
        2 * Real.exp (-((5 / 4 - 1 / 2) * |(4 : ℝ)|)) - Real.exp (|(4 : ℝ)| / 2) + 1 < 0 := by
    norm_num [abs_of_pos]
    have h1 := Real.exp_pos (-5 : ℝ)
    have h2 := Real.exp_pos (-1 : ℝ)
    have h3 := Real.exp_pos (-3 : ℝ)
    linarith
  refine ⟨hsech, ?_, ?_⟩
  · rw [fourierRhoUTilde_def]
    intro heq
    have hbr_eq :
        2 * ((1 : ℕ) : ℝ) * Real.cos (0 * 4) - Real.exp ((5 / 4 - 5 / 2) * |(4 : ℝ)|) -
            Real.exp ((5 / 4 - 3 / 2) * |(4 : ℝ)|) -
            2 * Real.exp (-((5 / 4 - 1 / 2) * |(4 : ℝ)|)) - Real.exp (|(4 : ℝ)| / 2) + 1 =
          2 * (1 : ℝ) * Real.cosh (0 * 4) - Real.exp ((5 / 4 - 5 / 2) * |(4 : ℝ)|) -
            Real.exp ((5 / 4 - 3 / 2) * |(4 : ℝ)|) -
            2 * Real.exp (-((5 / 4 - 1 / 2) * |(4 : ℝ)|)) - Real.exp (|(4 : ℝ)| / 2) + 1 := by
      simp
    rw [hbr_eq] at heq
    have hne : 1 / (4 * Real.cosh ((4 : ℝ) / 4)) ≠ 1 / (4 * Real.cosh ((4 : ℝ) / 2)) := by
      have hdiv : 1 / (4 * Real.cosh ((4 : ℝ) / 2)) < 1 / (4 * Real.cosh ((4 : ℝ) / 4)) := by
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact hdiv.ne'
    exact hne (mul_right_cancel₀ hbr0_neg.ne heq)
  · rw [fourierRhoUTilde_def]
    have hrhs_neg :
        (1 / (4 * Real.cosh ((4 : ℝ) / 2))) *
          (2 * ((1 : ℕ) : ℝ) * Real.cos (1 * 4) - Real.exp ((5 / 4 - 5 / 2) * |(4 : ℝ)|) -
            Real.exp ((5 / 4 - 3 / 2) * |(4 : ℝ)|) -
            2 * Real.exp (-((5 / 4 - 1 / 2) * |(4 : ℝ)|)) -
            Real.exp (|(4 : ℝ)| / 2) + 1) < 0 := by
      refine mul_neg_of_pos_of_neg (by positivity) ?_
      have hcos : Real.cos (1 * 4) ≤ 1 := Real.cos_le_one _
      norm_num [abs_of_pos] at hcos ⊢
      have h1 := Real.exp_pos (-5 : ℝ)
      have h2 := Real.exp_pos (-1 : ℝ)
      have h3 := Real.exp_pos (-3 : ℝ)
      linarith
    have hlhs_pos :
        0 < (1 / (4 * Real.cosh ((4 : ℝ) / 4))) *
          (2 * (1 : ℝ) * Real.cosh (1 * 4) - Real.exp ((5 / 4 - 5 / 2) * |(4 : ℝ)|) -
            Real.exp ((5 / 4 - 3 / 2) * |(4 : ℝ)|) -
            2 * Real.exp (-((5 / 4 - 1 / 2) * |(4 : ℝ)|)) - Real.exp (|(4 : ℝ)| / 2) + 1) := by
      refine mul_pos (by positivity) ?_
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      have hm4 := Real.exp_pos (-4 : ℝ)
      have he2_lt : Real.exp 2 < 2 * Real.cosh 4 - 4 := by
        rw [Real.cosh_eq]
        have hpos_mul : 0 < (Real.exp 2 - 4) * Real.exp 2 :=
          mul_pos (by linarith) (by linarith)
        nlinarith
      have h5 : Real.exp (-5 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h3 : Real.exp (-3 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      norm_num [abs_of_pos]
      linarith
    exact (hrhs_neg.trans hlhs_pos).ne'

private lemma shiftedSechKernel_eq_local (ζ lam : ℝ) :
    shiftedSechKernel ζ lam =
      2 * Real.cosh (Real.pi * lam) * Real.cos (Real.pi * ζ) /
        (Real.cos (Real.pi * ζ) ^ 2 + Real.sinh (Real.pi * lam) ^ 2) := by
  rw [shiftedSechKernel_def, takahashiKernelComplex_def, takahashiKernelComplex_def]
  let z : ℂ := (Real.pi : ℂ) * ((lam : ℂ) + Complex.I * (ζ : ℂ))
  have hz_split : z = ((Real.pi * lam : ℝ) : ℂ) + ((Real.pi * ζ : ℝ) : ℂ) * Complex.I := by
    simp only [z]; push_cast; ring
  have hcosh_z : Complex.cosh z =
      ((Real.cosh (Real.pi * lam) * Real.cos (Real.pi * ζ) : ℝ) : ℂ) +
        ((Real.sinh (Real.pi * lam) * Real.sin (Real.pi * ζ) : ℝ) : ℂ) * Complex.I := by
    rw [hz_split, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hz_re : (Complex.cosh z).re = Real.cosh (Real.pi * lam) * Real.cos (Real.pi * ζ) := by
    rw [hcosh_z]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, sub_zero, zero_mul, add_zero]
  have hz_im : (Complex.cosh z).im = Real.sinh (Real.pi * lam) * Real.sin (Real.pi * ζ) := by
    rw [hcosh_z]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, zero_mul, add_zero, zero_add]
  have hw2 : Complex.cosh ((Real.pi : ℂ) * ((lam : ℂ) - Complex.I * (ζ : ℂ))) =
      starRingEnd ℂ (Complex.cosh z) := by
    have hc : starRingEnd ℂ z = (Real.pi : ℂ) * ((lam : ℂ) - Complex.I * (ζ : ℂ)) := by
      simp [z, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    rw [← hc, Complex.cosh_conj]
  change (1 / (2 * Complex.cosh z) + 1 / (2 * _)).re * 2 = _
  rw [hw2]
  have hsum : (1 / (2 * Complex.cosh z) + 1 / (2 * starRingEnd ℂ (Complex.cosh z))).re * 2 =
      2 * (Complex.cosh z).re / Complex.normSq (Complex.cosh z) := by
    rw [show 1 / (2 * Complex.cosh z) + 1 / (2 * starRingEnd ℂ (Complex.cosh z)) =
        ((Complex.cosh z)⁻¹ + starRingEnd ℂ ((Complex.cosh z)⁻¹)) / 2 by
      rw [map_inv₀]; ring, Complex.add_conj ((Complex.cosh z)⁻¹)]
    simp [Complex.inv_re]; ring
  have hnsq : Complex.normSq (Complex.cosh z) =
      Real.cos (Real.pi * ζ) ^ 2 + Real.sinh (Real.pi * lam) ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    have hch : Real.cosh (Real.pi * lam) ^ 2 = 1 + Real.sinh (Real.pi * lam) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * lam)]
    have hsn : Real.sin (Real.pi * ζ) ^ 2 = 1 - Real.cos (Real.pi * ζ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * ζ)]
    nlinarith
  rw [hsum, hz_re, hnsq]; ring

private lemma tendsto_sinh_atTop_local : Tendsto Real.sinh atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Filter.tendsto_atTop.mp Real.tendsto_exp_atTop (2 * max b 0 + 1),
    eventually_ge_atTop (0 : ℝ)] with x h1 hx0
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]; linarith [le_max_left b 0]

private lemma tendsto_sinh_atBot_local : Tendsto Real.sinh atBot atBot := by
  rw [show Real.sinh = fun x : ℝ ↦ -Real.sinh (-x) from funext fun x ↦ by simp [Real.sinh_neg]]
  exact Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_sinh_atTop_local.comp Filter.tendsto_neg_atBot_atTop)

private lemma integral_shiftedSechKernel_of_cos_ne {ζ : ℝ} (hζ : Real.cos (Real.pi * ζ) ≠ 0) :
    ∫ lam : ℝ, shiftedSechKernel ζ lam = if 0 < Real.cos (Real.pi * ζ) then 2 else -2 := by
  let c : ℝ := Real.cos (Real.pi * ζ)
  let F : ℝ → ℝ := fun lam ↦ (2 / Real.pi) * Real.arctan (Real.sinh (Real.pi * lam) / c)
  have hc_ne : c ≠ 0 := hζ
  have hderiv : ∀ lam : ℝ, HasDerivAt F (shiftedSechKernel ζ lam) lam := fun lam ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi lam := by
      simpa using (hasDerivAt_id lam).const_mul Real.pi
    have hsh : HasDerivAt (fun t : ℝ ↦ Real.sinh (Real.pi * t) / c)
        (Real.cosh (Real.pi * lam) * Real.pi / c) lam :=
      ((Real.hasDerivAt_sinh (Real.pi * lam)).comp lam hlin).div_const c
    convert (hsh.arctan).const_mul (2 / Real.pi) using 1
    rw [shiftedSechKernel_eq_local]
    change 2 * Real.cosh (Real.pi * lam) * c / (c ^ 2 + Real.sinh (Real.pi * lam) ^ 2) =
      2 / Real.pi * (1 / (1 + (Real.sinh (Real.pi * lam) / c) ^ 2) *
        (Real.cosh (Real.pi * lam) * Real.pi / c))
    field_simp [Real.pi_ne_zero, hc_ne]
  have hcont : Continuous (shiftedSechKernel ζ) := by
    rw [show shiftedSechKernel ζ = fun lam ↦ 2 * Real.cosh (Real.pi * lam) * c /
        (c ^ 2 + Real.sinh (Real.pi * lam) ^ 2) from funext (shiftedSechKernel_eq_local ζ)]
    exact Continuous.div (by fun_prop) (by fun_prop) fun lam ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc_ne) (sq_nonneg _)).ne'
  have hF_bd : ∀ lam : ℝ, |F lam| ≤ 1 := fun lam ↦ by
    have ha : |Real.arctan (Real.sinh (Real.pi * lam) / c)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    rw [show F lam = (2 / Real.pi) * Real.arctan (Real.sinh (Real.pi * lam) / c) by rfl,
      abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    calc
      (2 / Real.pi) * |Real.arctan (Real.sinh (Real.pi * lam) / c)|
        ≤ (2 / Real.pi) * (Real.pi / 2) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have hint : Integrable (shiftedSechKernel ζ) := by
    refine MeasureTheory.integrable_of_intervalIntegral_norm_bounded (ι := ℝ) (l := atTop)
      (a := fun R ↦ -R) (b := fun R ↦ R) 2
      (fun R ↦ hcont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rcases lt_or_gt_of_ne hζ with hc_neg | hc_pos
    · have hnp : ∀ lam : ℝ, ‖shiftedSechKernel ζ lam‖ = -shiftedSechKernel ζ lam := fun lam ↦ by
        rw [Real.norm_eq_abs, abs_of_nonpos]
        rw [shiftedSechKernel_eq_local]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc_neg.le) (by positivity)
      simp_rw [hnp, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        (hcont.intervalIntegrable (-R) R)]
      linarith [(abs_le.mp (hF_bd R)).1, (abs_le.mp (hF_bd (-R))).2]
    · have hnn : ∀ lam : ℝ, ‖shiftedSechKernel ζ lam‖ = shiftedSechKernel ζ lam := fun lam ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        rw [shiftedSechKernel_eq_local]
        exact div_nonneg (mul_nonneg (by positivity) hc_pos.le) (by positivity)
      simp_rw [hnn]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        (hcont.intervalIntegrable (-R) R)]
      linarith [(abs_le.mp (hF_bd R)).2, (abs_le.mp (hF_bd (-R))).1]
  rcases lt_or_gt_of_ne hζ with hc_neg | hc_pos
  · have htop : Tendsto F atTop (𝓝 (-1)) := by
      have harg : Tendsto (fun lam : ℝ ↦ Real.sinh (Real.pi * lam) / c) atTop atBot := by
        simpa [div_eq_mul_inv] using (tendsto_sinh_atTop_local.comp
          (tendsto_id.const_mul_atTop Real.pi_pos)).atTop_mul_const_of_neg (inv_neg''.mpr hc_neg)
      rw [show (-1 : ℝ) = (2 / Real.pi) * -(Real.pi / 2) by field_simp [Real.pi_ne_zero]]
      exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp harg).const_mul _
    have hbot : Tendsto F atBot (𝓝 1) := by
      have harg : Tendsto (fun lam : ℝ ↦ Real.sinh (Real.pi * lam) / c) atBot atTop := by
        simpa [div_eq_mul_inv] using (tendsto_sinh_atBot_local.comp
          (tendsto_id.const_mul_atBot Real.pi_pos)).atBot_mul_const_of_neg (inv_neg''.mpr hc_neg)
      rw [show (1 : ℝ) = (2 / Real.pi) * (Real.pi / 2) by field_simp [Real.pi_ne_zero]]
      exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg).const_mul _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd hc_neg h.not_gt),
      MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
    ring
  · have htop : Tendsto F atTop (𝓝 1) := by
      have harg : Tendsto (fun lam : ℝ ↦ Real.sinh (Real.pi * lam) / c) atTop atTop := by
        simpa [div_eq_mul_inv] using (tendsto_sinh_atTop_local.comp
          (tendsto_id.const_mul_atTop Real.pi_pos)).atTop_mul_const (inv_pos.mpr hc_pos)
      rw [show (1 : ℝ) = (2 / Real.pi) * (Real.pi / 2) by field_simp [Real.pi_ne_zero]]
      exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg).const_mul _
    have hbot : Tendsto F atBot (𝓝 (-1)) := by
      have harg : Tendsto (fun lam : ℝ ↦ Real.sinh (Real.pi * lam) / c) atBot atBot := by
        simpa [div_eq_mul_inv] using (tendsto_sinh_atBot_local.comp
          (tendsto_id.const_mul_atBot Real.pi_pos)).atBot_mul_const (inv_pos.mpr hc_pos)
      rw [show (-1 : ℝ) = (2 / Real.pi) * -(Real.pi / 2) by field_simp [Real.pi_ne_zero]]
      exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp harg).const_mul _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc_pos h),
      MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
    ring

/-- Dropping the overall minus sign in the shifted tower-2 free-energy formula flips `F^(T₂)`
and sends the asymptotic entropy `S^(T₂)(∞)` from `-ln 2` to `+ln 2`. -/
theorem erratum_eqS47_sign {δ : ℝ} (hδ : IsYSRIPhase δ) (T : ℝ) :
    ysrITower2FreeEnergy T δ (fun _ ↦ 3) = T * Real.log 2 ∧
      impurityEntropy (fun t ↦ ysrITower2FreeEnergy t δ (fun _ ↦ 3)) T = -Real.log 2 ∧
      ((T / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + (3 : ℝ))) =
        -(T * Real.log 2) ∧
      impurityEntropy
        (fun t ↦ (t / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + (3 : ℝ))) T =
          Real.log 2 ∧
      Real.log 2 ≠ -Real.log 2 := by
  rw [isYSRIPhase_iff] at hδ
  have hc_neg : Real.cos (Real.pi * δ) < 0 := by
    rw [show Real.pi * δ = Real.pi * (δ - 1 / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  have hint := integral_shiftedSechKernel_of_cos_ne hc_neg.ne
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hc_neg h.not_gt)] at hint
  have hlog4 : Real.log (1 + (3 : ℝ)) = 2 * Real.log 2 := by
    rw [show (1 + (3 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hI : (∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + (3 : ℝ))) = -4 * Real.log 2 := by
    rw [MeasureTheory.integral_mul_const, hint, hlog4]; ring
  have hF_rep : ∀ t : ℝ, ysrITower2FreeEnergy t δ (fun _ ↦ 3) = t * Real.log 2 := fun t ↦ by
    rw [ysrITower2FreeEnergy_def, hI]; ring
  have hF_lit : ∀ t : ℝ,
      ((t / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + (3 : ℝ))) =
        -(t * Real.log 2) := fun t ↦ by
    rw [hI]; ring
  have hd_id : deriv (fun t : ℝ ↦ t * Real.log 2) T = Real.log 2 := by
    simp
  have hd_neg : deriv (fun t : ℝ ↦ -(t * Real.log 2)) T = -Real.log 2 := by
    simp
  have hS_rep :
      impurityEntropy (fun t ↦ ysrITower2FreeEnergy t δ (fun _ ↦ 3)) T = -Real.log 2 := by
    rw [impurityEntropy_def, show (fun t ↦ ysrITower2FreeEnergy t δ (fun _ ↦ 3)) =
      fun t ↦ t * Real.log 2 from funext hF_rep, hd_id]
  have hS_lit : impurityEntropy
      (fun t ↦ (t / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + (3 : ℝ))) T =
        Real.log 2 := by
    rw [impurityEntropy_def, show (fun t ↦ (t / 4) * ∫ lam : ℝ,
      shiftedSechKernel δ lam * Real.log (1 + (3 : ℝ))) =
        fun t ↦ -(t * Real.log 2) from funext hF_lit, hd_neg, neg_neg]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨hF_rep T, hS_rep, hF_lit T, hS_lit, by linarith⟩

/-! ### Half-Integer `⌈2δ⌉` Collapse and Fixed-`N` Gap Discrepancy -/

/-- At half-integer `δ = 2` (`2 * δ ∈ ℤ`), `Int.ceil (2 * δ) = Int.floor (2 * δ) = 4`, collapsing
the `⌈2δ⌉`/`⌊2δ⌋` formula for `F^(T₁)` identically to `0`, while
`splitTower1FreeEnergy 1 2 (fun _ _ ↦ 1) = -Real.log 2 / 2 ≠ 0`. -/
theorem erratum_eq962_half_integer_cutoff (T : ℝ) (η : ℕ → ℝ → ℝ) :
    Int.ceil (2 * (2 : ℝ)) = Int.floor (2 * (2 : ℝ)) ∧
      ((-(T / 4)) * ∫ lam : ℝ,
        (shiftedSechKernel ((2 * (2 : ℝ) - (Int.floor (2 * (2 : ℝ)) : ℝ)) / 2) lam *
            Real.log (1 + η (Int.toNat (Int.ceil (2 * (2 : ℝ)))) lam) -
          shiftedSechKernel (((Int.ceil (2 * (2 : ℝ)) : ℝ) - 2 * (2 : ℝ)) / 2) lam *
            Real.log (1 + η (Int.toNat (Int.floor (2 * (2 : ℝ)))) lam))) = 0 ∧
      splitTower1FreeEnergy 1 2 (fun _ _ ↦ 1) = -Real.log 2 / 2 ∧
      splitTower1FreeEnergy 1 2 (fun _ _ ↦ 1) ≠ 0 := by
  have hcf : Int.ceil (2 * (2 : ℝ)) = Int.floor (2 * (2 : ℝ)) := by norm_num
  have hzero : (-(T / 4)) * ∫ lam : ℝ,
      (shiftedSechKernel ((2 * (2 : ℝ) - (Int.floor (2 * (2 : ℝ)) : ℝ)) / 2) lam *
          Real.log (1 + η (Int.toNat (Int.ceil (2 * (2 : ℝ)))) lam) -
        shiftedSechKernel (((Int.ceil (2 * (2 : ℝ)) : ℝ) - 2 * (2 : ℝ)) / 2) lam *
          Real.log (1 + η (Int.toNat (Int.floor (2 * (2 : ℝ)))) lam)) = 0 := by
    norm_num [sub_self, MeasureTheory.integral_zero]
  have hsplit : splitTower1FreeEnergy 1 2 (fun _ _ ↦ 1) = -Real.log 2 / 2 := by
    rw [splitTower1FreeEnergy_def]
    have hfl : Int.toNat (Int.floor (2 * (2 : ℝ))) = 4 := by norm_num
    rw [hfl]
    norm_num [shiftedSechKernel_half]
    have hint0 : ∫ lam : ℝ, shiftedSechKernel 0 lam = 2 := by
      have hc0 : Real.cos (Real.pi * 0) ≠ 0 := by simp
      have h := integral_shiftedSechKernel_of_cos_ne hc0
      have hpos : 0 < Real.cos (Real.pi * 0) := by simp
      simpa [hpos] using h
    rw [MeasureTheory.integral_mul_const, hint0]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨hcf, hzero, hsplit, by linarith⟩

/-- Away from half-integers (`2 * δ ∉ ℤ`), `Int.ceil (2 * δ) = Int.floor (2 * δ) + 1`, so the
`⌈2δ⌉`/`⌊2δ⌋` cutoff formulas agree with `splitTower1FreeEnergy`, `splitTower2FreeEnergy` (for
`3/2 < δ`), and `splitTower3FreeEnergy`. -/
theorem eq962_non_half_integer_repair {δ : ℝ} (hδ : 1 < δ)
    (hnot_int : ¬ ∃ m : ℤ, 2 * δ = (m : ℝ)) :
    Int.ceil (2 * δ) = Int.floor (2 * δ) + 1 ∧
      ∀ (T : ℝ) (η : ℕ → ℝ → ℝ),
        let k := Int.toNat (Int.floor (2 * δ))
        Int.toNat (Int.ceil (2 * δ)) = k + 1 ∧
        splitTower1FreeEnergy T δ η =
          (-(T / 4)) * ∫ lam : ℝ,
            (shiftedSechKernel ((2 * δ - (Int.floor (2 * δ) : ℝ)) / 2) lam *
                Real.log (1 + η (Int.toNat (Int.ceil (2 * δ))) lam) -
              shiftedSechKernel (((Int.ceil (2 * δ) : ℝ) - 2 * δ) / 2) lam *
                Real.log (1 + η (Int.toNat (Int.floor (2 * δ))) lam)) ∧
        (3 / 2 < δ → ∀ m : ℝ, splitTower2FreeEnergy m T δ η =
          (T / 4) * ∫ lam : ℝ,
            (shiftedSechKernel ((2 * δ - (Int.floor (2 * δ) : ℝ)) / 2) lam *
                Real.log (1 + η (Int.toNat (Int.ceil (2 * δ) - 2)) lam) -
              shiftedSechKernel (((Int.ceil (2 * δ) : ℝ) - 2 * δ) / 2) lam *
                Real.log (1 + η (Int.toNat (Int.floor (2 * δ) - 2)) lam))) ∧
        splitTower3FreeEnergy T δ η =
          (T / 4) * ∫ lam : ℝ,
            (shiftedSechKernel (((Int.ceil (2 * δ) : ℝ) - 2 * δ) / 2) lam *
                Real.log (1 + η (Int.toNat (Int.floor (2 * δ))) lam) +
              shiftedSechKernel ((2 * δ - (Int.floor (2 * δ) : ℝ)) / 2) lam *
                Real.log (1 + η (Int.toNat (Int.ceil (2 * δ) - 2)) lam)) := by
  have hlt : (Int.floor (2 * δ) : ℝ) < 2 * δ := by
    refine lt_of_le_of_ne (Int.floor_le (2 * δ)) ?_
    intro heq
    exact hnot_int ⟨Int.floor (2 * δ), heq.symm⟩
  have hceil : Int.ceil (2 * δ) = Int.floor (2 * δ) + 1 := by
    rw [Int.ceil_eq_iff]
    exact ⟨by push_cast; linarith, by push_cast; exact (Int.lt_floor_add_one (2 * δ)).le⟩
  refine ⟨hceil, fun T η ↦ ?_⟩
  have hfl_nonneg : 0 ≤ Int.floor (2 * δ) := Int.floor_nonneg.mpr (by linarith)
  have hnat_ceil : Int.toNat (Int.ceil (2 * δ)) = Int.toNat (Int.floor (2 * δ)) + 1 := by
    rw [hceil]; exact Int.toNat_add hfl_nonneg zero_le_one
  have hfl_cast : (Int.toNat (Int.floor (2 * δ)) : ℝ) = (Int.floor (2 * δ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
  have hfl_ge2 : (2 : ℤ) ≤ Int.floor (2 * δ) := by
    rw [Int.le_floor]; push_cast; linarith
  have hnat_sub2 : Int.toNat (Int.floor (2 * δ) - 2) = Int.toNat (Int.floor (2 * δ)) - 2 := by
    omega
  have hnat_ceil_sub2 :
      Int.toNat (Int.ceil (2 * δ) - 2) = Int.toNat (Int.floor (2 * δ)) - 1 := by
    rw [hceil]; omega
  refine ⟨hnat_ceil, ?_, ?_, ?_⟩
  · rw [splitTower1FreeEnergy_def, hnat_ceil, hceil]
    push_cast; rw [hfl_cast]
  · intro hgt m
    rw [splitTower2FreeEnergy_def, ite_eq_right_iff.mpr (fun h ↦ by linarith), zero_add,
      hnat_ceil_sub2, hnat_sub2, hceil]
    push_cast; rw [hfl_cast]
  · rw [splitTower3FreeEnergy_def, hnat_ceil_sub2, hceil]
    push_cast; rw [hfl_cast]

/-- Counterexample and sharp repair for the fixed odd-`N` YSR I energy gap:
`m + m * cos (π * δ) > 1` fails at `m = 1, δ = 3/4`, whereas
`m + |ysrEnergy m δ| = m + m * sin (π * δ) > m`. -/
theorem erratum_eq1047_fixedN_gap :
    IsYSRIPhase (3 / 4) ∧
      (1 : ℝ) + 1 * Real.cos (Real.pi * (3 / 4)) < 1 ∧
      ¬ ((1 : ℝ) + 1 * Real.cos (Real.pi * (3 / 4)) > 1) ∧
      ∀ {m δ : ℝ}, 0 < m → IsYSRIPhase δ →
        m + |ysrEnergy m δ| = m + m * Real.sin (Real.pi * δ) ∧ m < m + |ysrEnergy m δ| := by
  have h34 : IsYSRIPhase (3 / 4) := by rw [isYSRIPhase_iff]; norm_num
  have hcos : Real.cos (Real.pi * (3 / 4 : ℝ)) = -Real.sin (Real.pi / 4) := by
    rw [show Real.pi * (3 / 4 : ℝ) = Real.pi / 4 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hlt1 : (1 : ℝ) + 1 * Real.cos (Real.pi * (3 / 4)) < 1 := by
    rw [hcos, Real.sin_pi_div_four]
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  refine ⟨h34, hlt1, hlt1.not_gt, ?_⟩
  intro m δ hm hδ
  rw [isYSRIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have habs : |-m * Real.sin (Real.pi * δ)| = m * Real.sin (Real.pi * δ) := by
    rw [neg_mul, abs_neg, abs_of_pos (mul_pos hm hsin)]
  rw [habs]
  exact ⟨rfl, by nlinarith⟩

/-! ### YSR II Energy Equality, TBA Driving Shift, Asymptotic BC Factor, and Dual TBA Index -/

/-- In YSR phase II (`1 < δ < 3/2`) with `0 < m`, the literal printed chain
`E_δ = m > -m sin(π δ) > 0` (`main.tex:243`) is inconsistent because `ysrEnergy m δ < m`. -/
theorem erratum_eq243_ysrII_energy_eq_mass {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    ¬ (ysrEnergy m δ = m ∧ m > -m * Real.sin (Real.pi * δ)) ∧
      0 < ysrEnergy m δ ∧ ysrEnergy m δ < m := by
  have h := erratum_eq322_ysrII_energy_sign hm hδ
  exact ⟨fun ⟨heq, _⟩ ↦ by linarith [h.2.2.2], h.2.2.1, h.2.2.2⟩

/-- Concrete witness at `m = 1, δ = 5/4` refuting `E_δ = m > -m sin(π δ) > 0`. -/
theorem erratum_eq243_ysrII_energy_eq_mass_witness :
    IsYSRIIPhase (5 / 4) ∧
      ¬ (ysrEnergy 1 (5 / 4) = 1 ∧ (1 : ℝ) > -(1 : ℝ) * Real.sin (Real.pi * (5 / 4))) := by
  have hδ : IsYSRIIPhase (5 / 4) := by rw [isYSRIIPhase_iff]; norm_num
  exact ⟨hδ, (erratum_eq243_ysrII_energy_eq_mass zero_lt_one hδ).1⟩

private lemma phaseShift_abs_le_pi {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    |phaseShift α x| ≤ Real.pi := by
  rw [phaseShift_apply_ne hα, abs_mul, abs_neg, abs_two]
  have ha : |Real.arctan (2 * x / α)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  linarith

private lemma tendsto_phaseShift_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (phaseShift α) atTop (𝓝 (-Real.pi)) := by
  rw [show phaseShift α = fun x ↦ -2 * Real.arctan (2 * x / α) from
    funext (phaseShift_apply_ne hα.ne')]
  have hat := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    ((tendsto_id.const_mul_atTop two_pos).atTop_div_const hα)
  simpa only [Function.comp_def, id_eq, mul_neg, mul_div_cancel₀ Real.pi two_ne_zero,
    neg_mul] using hat.const_mul (-2 : ℝ)

private lemma tendsto_drivingTerm_atTop (n : ℕ) (hn : 0 < n) (D c lam : ℝ) :
    Tendsto (fun b : ℝ ↦ drivingTerm n D b c lam) atTop (𝓝 (D * (-2 * Real.pi + c))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : Tendsto (fun b : ℝ ↦ phaseShift (n : ℝ) (b - lam)) atTop (𝓝 (-Real.pi)) :=
    (tendsto_phaseShift_atTop hnR).comp (map_sub_atTop_eq lam).le
  have h2 : Tendsto (fun b : ℝ ↦ phaseShift (n : ℝ) (lam + b)) atTop (𝓝 (-Real.pi)) :=
    (tendsto_phaseShift_atTop hnR).comp (tendsto_const_nhds.add_atTop tendsto_id)
  simpa only [drivingTerm_def, show -Real.pi + -Real.pi + c = -2 * Real.pi + c by ring] using
    ((h1.add h2).add_const c).const_mul D

/-- As `b → ∞`, `(1 - G)` applied to `drivingTerm` converges to `D * (-π + c / 2)`. -/
theorem tendsto_drivingTerm_sub_takahashiOp (D c lam : ℝ) :
    Tendsto (fun b : ℝ ↦ drivingTerm 1 D b c lam - takahashiOp (drivingTerm 2 D b c) lam)
      atTop (𝓝 (D * (-Real.pi + c / 2))) := by
  have hlim1 := tendsto_drivingTerm_atTop 1 Nat.one_pos D c lam
  have hlim2 : Tendsto (fun b : ℝ ↦ takahashiOp (drivingTerm 2 D b c) lam) atTop
      (𝓝 ((D * (-2 * Real.pi + c)) / 2)) := by
    let F : ℝ → ℝ → ℝ := fun b x ↦ takahashiKernel (lam - x) * drivingTerm 2 D b c x
    let bound : ℝ → ℝ := fun x ↦ takahashiKernel (lam - x) * (|D| * (2 * Real.pi + |c|))
    have hmeas : ∀ᶠ b in atTop, AEStronglyMeasurable (F b) volume := .of_forall fun b ↦ by
      have hps : Continuous (phaseShift ((2 : ℕ) : ℝ)) := by
        rw [show phaseShift ((2 : ℕ) : ℝ) = fun x ↦ -2 * Real.arctan (2 * x / 2) from
          funext (phaseShift_apply_ne (by norm_num))]
        fun_prop
      have hdt : Continuous (drivingTerm 2 D b c) := by
        rw [show drivingTerm 2 D b c = fun x ↦ D * (phaseShift ((2 : ℕ) : ℝ) (b - x) +
            phaseShift ((2 : ℕ) : ℝ) (x + b) + c) from funext (drivingTerm_def 2 D b c)]
        exact continuous_const.mul (((hps.comp (continuous_const.sub continuous_id)).add
          (hps.comp (continuous_id.add continuous_const))).add continuous_const)
      exact ((continuous_takahashiKernel.comp (continuous_const.sub continuous_id)).mul
        hdt).aestronglyMeasurable
    have hbd : ∀ᶠ b in atTop, ∀ᵐ x ∂volume, ‖F b x‖ ≤ bound x :=
      .of_forall fun b ↦ .of_forall fun x ↦ by
        dsimp only [F, bound]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (takahashiKernel_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (takahashiKernel_pos _).le
        rw [drivingTerm_def, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg D)
        have h1 := phaseShift_abs_le_pi (show ((2 : ℕ) : ℝ) ≠ 0 by norm_num) (b - x)
        have h2 := phaseShift_abs_le_pi (show ((2 : ℕ) : ℝ) ≠ 0 by norm_num) (x + b)
        linarith [abs_add_le (phaseShift ((2 : ℕ) : ℝ) (b - x) +
          phaseShift ((2 : ℕ) : ℝ) (x + b)) c,
          abs_add_le (phaseShift ((2 : ℕ) : ℝ) (b - x)) (phaseShift ((2 : ℕ) : ℝ) (x + b))]
    have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hmeas hbd
      ((integrable_takahashiKernel.comp_sub_left lam).mul_const _)
      (.of_forall fun x ↦ (tendsto_drivingTerm_atTop 2 two_pos D c x).const_mul _)
    rw [show (∫ x : ℝ, takahashiKernel (lam - x) * (D * (-2 * Real.pi + c))) =
        (D * (-2 * Real.pi + c)) / 2 from by
      simpa only [takahashiOp_def] using takahashiOp_const (D * (-2 * Real.pi + c)) lam] at hdct
    simpa only [takahashiOp_def] using hdct
  convert hlim1.sub hlim2 using 2; ring

/-- The literal `-4π` additive shift in `main.tex:653, 683` yields `c - c / 2 = -2π`, leaving a
residual `-3π ≠ 0` against the `-π` limit from `Θ₁ - G Θ₂`, whereas `c = 2π` gives `c - c / 2 = π`
and cancels `-π` to `0`. -/
theorem erratum_eq683_constant_shift (D lam : ℝ) :
    (∀ c : ℝ, c - (1 / 2) * c = c / 2) ∧
      ((-4 * Real.pi) - (-4 * Real.pi) / 2 = -2 * Real.pi ∧
        -Real.pi + (-4 * Real.pi) / 2 = -3 * Real.pi ∧ -3 * Real.pi ≠ 0) ∧
      ((2 * Real.pi) - (2 * Real.pi) / 2 = Real.pi ∧ -Real.pi + (2 * Real.pi) / 2 = 0) ∧
      Tendsto (fun b : ℝ ↦ drivingTerm 1 D b (-4 * Real.pi) lam -
        takahashiOp (drivingTerm 2 D b (-4 * Real.pi)) lam) atTop (𝓝 (-3 * Real.pi * D)) ∧
      (D ≠ 0 → -3 * Real.pi * D ≠ 0) ∧
      Tendsto (fun b : ℝ ↦ drivingTerm 1 D b (2 * Real.pi) lam -
        takahashiOp (drivingTerm 2 D b (2 * Real.pi)) lam) atTop (𝓝 0) := by
  refine ⟨fun c ↦ by ring, ⟨by ring, by ring, mul_ne_zero (by norm_num) Real.pi_ne_zero⟩,
    ⟨by ring, by ring⟩, ?_, fun hD ↦ mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hD,
    ?_⟩
  · convert tendsto_drivingTerm_sub_takahashiOp D (-4 * Real.pi) lam using 2; ring
  · convert tendsto_drivingTerm_sub_takahashiOp D (2 * Real.pi) lam using 2; ring

/-- Evaluating `[α]` on a constant function `c` for `0 < α` returns `c`. -/
theorem bracketOp_const {α : ℝ} (hα : 0 < α) (c lam : ℝ) :
    bracketOp α (fun _ ↦ c) lam = c := by
  rw [bracketOp_def, MeasureTheory.integral_mul_const,
    integral_sub_left_eq_self (cauchyKernel α) volume lam, integral_cauchyKernel hα, one_mul]

/-- Asymptotic difference of logarithms of squared hyperbolic sines:
`ln(sinh((n+1)x)²/sinh(x)²) - ln(sinh((n+2)x)²/sinh(x)²) → -2x` for `0 < x`. -/
theorem tendsto_log_sinh_sq_ratio {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
      Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) -
        Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2)) atTop (𝓝 (-2 * x)) := by
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have heq :
      (fun n : ℕ ↦ Real.log (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) -
        Real.log (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2)) =
      fun n : ℕ ↦ 2 * Real.log (Real.exp (-x) * ((1 - Real.exp (-2 * ((n + 1 : ℝ) * x))) /
        (1 - Real.exp (-2 * ((n + 2 : ℝ) * x))))) := by
    ext n
    have h1p := Real.sinh_pos_iff.mpr (by positivity : 0 < (n + 1 : ℝ) * x)
    have h2p := Real.sinh_pos_iff.mpr (by positivity : 0 < (n + 2 : ℝ) * x)
    have hfac (k : ℝ) :
        Real.sinh (k * x) = Real.exp (k * x) * (1 - Real.exp (-2 * (k * x))) / 2 := by
      rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add,
        show k * x + -2 * (k * x) = -(k * x) by ring]
    rw [← Real.log_div (by positivity) (by positivity),
      show (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) /
          (Real.sinh ((n + 2 : ℝ) * x) ^ 2 / Real.sinh x ^ 2) =
        (Real.sinh ((n + 1 : ℝ) * x) / Real.sinh ((n + 2 : ℝ) * x)) ^ 2 by field_simp [hsx.ne'],
      hfac (n + 1 : ℝ), hfac (n + 2 : ℝ), div_div_div_cancel_right₀ two_ne_zero,
      mul_div_mul_comm, ← Real.exp_sub, show (n + 1 : ℝ) * x - (n + 2 : ℝ) * x = -x by ring,
      Real.log_pow, Nat.cast_ofNat]
  rw [heq]
  have hzero (c : ℝ) : Tendsto (fun n : ℕ ↦ Real.exp (-2 * ((n + c : ℝ) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp <|
      ((tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop).atTop_mul_const
        hx).const_mul_atTop two_pos).congr fun n ↦ by dsimp; ring
  have harg : Tendsto (fun n : ℕ ↦ Real.exp (-x) * ((1 - Real.exp (-2 * ((n + 1 : ℝ) * x))) /
      (1 - Real.exp (-2 * ((n + 2 : ℝ) * x))))) atTop (𝓝 (Real.exp (-x))) := by
    simpa only [Pi.div_apply, sub_zero, div_one, mul_one] using
      (tendsto_const_nhds (x := Real.exp (-x))).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hzero 1)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub (hzero 2)) (by norm_num))
  simpa only [Function.comp_def, Real.log_exp, mul_neg, neg_mul] using
    ((Real.continuousAt_log (Real.exp_pos (-x)).ne').tendsto.comp harg).const_mul (2 : ℝ)

private lemma tendsto_bracketOp_etaInfty {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦
      bracketOp (n + 1 : ℝ) (fun _ ↦
        Real.log (1 + (Real.sinh ((n + 1 : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1))) lam -
      bracketOp (n : ℝ) (fun _ ↦ Real.log (1 + (Real.sinh (((n + 1 : ℕ) + 1 : ℝ) * x) ^ 2 /
        Real.sinh x ^ 2 - 1))) lam) atTop (𝓝 (-2 * x)) := by
  refine (tendsto_log_sinh_sq_ratio hx).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [bracketOp_const (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    bracketOp_const (Nat.cast_pos.mpr hn), add_sub_cancel, add_sub_cancel,
    show ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) by push_cast; ring]

private lemma tendsto_bracketOp_etaZero {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦
      bracketOp (n + 1 : ℝ) (fun _ ↦ Real.log (1 + if n = 0 then 0 else
        Real.sinh ((n : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1)) lam -
      bracketOp (n : ℝ) (fun _ ↦ Real.log (1 + if n + 1 = 0 then 0 else
        Real.sinh (((n + 1 : ℕ) : ℝ) * x) ^ 2 / Real.sinh x ^ 2 - 1)) lam)
      atTop (𝓝 (-2 * x)) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ((tendsto_log_sinh_sq_ratio hx).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
  have h1 := bracketOp_const (by positivity : (0 : ℝ) < (n + 1 : ℕ) + 1)
  have h2 := bracketOp_const (by positivity : (0 : ℝ) < (n + 1 : ℕ))
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
  rw [h1, h2, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero (n + 1)),
    add_sub_cancel, add_sub_cancel, show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring]

/-- Factor-of-`2` discrepancy between the TBA boundary condition `main.tex:172` and the
asymptotic solutions `main.tex:186, 191`: setting `x = μ * h / T` (`0 < μ * h / T`) gives
limit `-2 * (μ * h / T) ≠ -(μ * h / T)` (failing `SatisfiesTBABoundaryCond`), whereas
`x = μ * h / (2 * T)` satisfies `SatisfiesTBABoundaryCond μ h T`. -/
theorem erratum_eq172_tba_bc_factor_two {μ h T : ℝ} (hpos : 0 < μ * h / T) :
    let ηInftyLit : ℕ → ℝ → ℝ :=
      fun n _ ↦ Real.sinh ((n + 1 : ℝ) * (μ * h / T)) ^ 2 / Real.sinh (μ * h / T) ^ 2 - 1
    let ηZeroLit : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else
      Real.sinh ((n : ℝ) * (μ * h / T)) ^ 2 / Real.sinh (μ * h / T) ^ 2 - 1
    let ηInftyRep : ℕ → ℝ → ℝ := fun n _ ↦
      Real.sinh ((n + 1 : ℝ) * (μ * h / (2 * T))) ^ 2 / Real.sinh (μ * h / (2 * T)) ^ 2 - 1
    let ηZeroRep : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else
      Real.sinh ((n : ℝ) * (μ * h / (2 * T))) ^ 2 / Real.sinh (μ * h / (2 * T)) ^ 2 - 1
    (∀ lam : ℝ, Tendsto
      (fun n : ℕ ↦ bracketOp (n + 1 : ℝ) (fun y ↦ Real.log (1 + ηInftyLit n y)) lam -
        bracketOp (n : ℝ) (fun y ↦ Real.log (1 + ηInftyLit (n + 1) y)) lam)
      atTop (𝓝 (-2 * (μ * h / T)))) ∧
      ¬ SatisfiesTBABoundaryCond μ h T ηInftyLit ∧ ¬ SatisfiesTBABoundaryCond μ h T ηZeroLit ∧
      SatisfiesTBABoundaryCond μ h T ηInftyRep ∧ SatisfiesTBABoundaryCond μ h T ηZeroRep := by
  dsimp only; simp only [satisfiesTBABoundaryCond_iff]
  have hx2 : 0 < μ * h / (2 * T) := by
    rw [show μ * h / (2 * T) = (μ * h / T) / 2 by ring]; exact half_pos hpos
  have hne : (-2 * (μ * h / T) : ℝ) ≠ -(μ * h / T) := by linarith
  have hx2_eq : -2 * (μ * h / (2 * T)) = -(μ * h / T) := by ring
  refine ⟨fun lam ↦ tendsto_bracketOp_etaInfty hpos lam,
    fun hsat ↦ hne (tendsto_nhds_unique (tendsto_bracketOp_etaInfty hpos 0) (hsat 0)),
    fun hsat ↦ hne (tendsto_nhds_unique (tendsto_bracketOp_etaZero hpos 0) (hsat 0)),
    fun lam ↦ hx2_eq ▸ tendsto_bracketOp_etaInfty hx2 lam,
    fun lam ↦ hx2_eq ▸ tendsto_bracketOp_etaZero hx2 lam⟩

/-- For `1 ≤ m`, `Y_{1,m}(μ) = K_m(μ)` (Eq. (S.40), `main.tex:724`). -/
theorem yangYangKernel_one_left {m : ℕ} (hm : 1 ≤ m) (μ : ℝ) :
    yangYangKernel 1 m μ = cauchyKernel (m : ℝ) μ := by
  rw [yangYangKernel_def, min_eq_left hm, Finset.Icc_self, Finset.sum_singleton,
    show 1 + m + 1 - 2 * 1 = m by omega]

/-- For `1 ≤ m`, `∫ μ, Y_{1,m}(λ - μ) dμ = 1`. -/
theorem integral_yangYangKernel_one_left_sub {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) :
    ∫ μ : ℝ, yangYangKernel 1 m (lam - μ) = 1 := by
  simp_rw [yangYangKernel_one_left hm]
  rw [integral_sub_left_eq_self (cauchyKernel (m : ℝ)) volume lam]
  exact integral_cauchyKernel (Nat.cast_pos.mpr hm)

/-- Freezing `η_n⁻¹` instead of `η_m⁻¹` in the dual TBA Eq. (S.39) (`main.tex:716`) fails both
on finite partial sums (`2 ln 2 ≠ ln 2 + ln (4/3)`) and on the `h = 0` physical solution
`η_phys m _ = (m + 1)² - 1`, where the `m`-indexed series is `Summable` while the `n`-frozen
series diverges. -/
theorem erratum_eq716_dual_tba_index :
    let η : ℕ → ℝ → ℝ := fun m _ ↦ if m = 1 then 1 else 3
    let ηPhys : ℕ → ℝ → ℝ := fun m _ ↦ ((m : ℝ) + 1) ^ 2 - 1
    (∑ m ∈ Finset.Icc 1 2,
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (η 1 μ)⁻¹)) = 2 * Real.log 2 ∧
      (∑ m ∈ Finset.Icc 1 2,
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (η m μ)⁻¹)) =
        Real.log 2 + Real.log (4 / 3) ∧
      (∑ m ∈ Finset.Icc 1 2,
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (η 1 μ)⁻¹)) ≠
      (∑ m ∈ Finset.Icc 1 2,
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (η m μ)⁻¹)) ∧
      ¬ Summable (fun m : ℕ ↦ if m = 0 then 0 else
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (ηPhys 1 μ)⁻¹)) ∧
      Summable (fun m : ℕ ↦ if m = 0 then 0 else
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (ηPhys m μ)⁻¹)) := by
  let η : ℕ → ℝ → ℝ := fun m _ ↦ if m = 1 then 1 else 3
  let ηPhys : ℕ → ℝ → ℝ := fun m _ ↦ ((m : ℝ) + 1) ^ 2 - 1
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hint : ∀ {m : ℕ} (hm : 1 ≤ m) (c : ℝ),
      (∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * c) = c := fun hm c ↦ by
    rw [MeasureTheory.integral_mul_const, integral_yangYangKernel_one_left_sub hm, one_mul]
  have hc1 : ∀ μ : ℝ, Real.log (1 + (η 1 μ)⁻¹) = Real.log 2 := fun _ ↦ by dsimp [η]; norm_num
  have hL : (∑ m ∈ Finset.Icc 1 2,
      ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (η 1 μ)⁻¹)) = 2 * Real.log 2 := by
    rw [hIcc, Finset.sum_pair (by decide)]; simp_rw [hc1, hint (by omega : 1 ≤ 1),
      hint (by omega : 1 ≤ 2)]; ring
  have hR : (∑ m ∈ Finset.Icc 1 2,
      ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (η m μ)⁻¹)) =
      Real.log 2 + Real.log (4 / 3) := by
    rw [hIcc, Finset.sum_pair (by decide)]
    have hc2 : ∀ μ : ℝ, Real.log (1 + (η 2 μ)⁻¹) = Real.log (4 / 3) := fun _ ↦ by
      dsimp [η]; norm_num
    simp_rw [hc1, hc2, hint (by omega : 1 ≤ 1), hint (by omega : 1 ≤ 2)]
  refine ⟨hL, hR, ?_, ?_, ?_⟩
  · rw [hL, hR]
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (4 / 3 : ℝ) < 2)]
  · intro hsum
    have hev : ∀ᶠ m : ℕ in atTop, (if m = 0 then 0 else
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (ηPhys 1 μ)⁻¹)) =
        Real.log (4 / 3) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hc : ∀ μ : ℝ, Real.log (1 + (ηPhys 1 μ)⁻¹) = Real.log (4 / 3) := fun _ ↦ by
        dsimp [ηPhys]; norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; simp_rw [hc, hint hm]
    linarith [tendsto_nhds_unique tendsto_const_nhds (hsum.tendsto_atTop_zero.congr' hev),
      Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]
  · have hbnd : ∀ m : ℕ, 0 ≤ (if m = 0 then 0 else
        ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (ηPhys m μ)⁻¹)) ∧
        (if m = 0 then 0 else
          ∫ μ : ℝ, yangYangKernel 1 m (0 - μ) * Real.log (1 + (ηPhys m μ)⁻¹)) ≤
          ((m : ℝ) ^ 2)⁻¹ := fun m ↦ by
      by_cases hm : m = 0
      · simp [hm]
      · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        have hden : 0 < ((m : ℝ) + 1) ^ 2 - 1 := by nlinarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        dsimp only [ηPhys]; rw [hint (Nat.one_le_iff_ne_zero.mpr hm)]
        refine ⟨Real.log_nonneg (by linarith [inv_pos.mpr hden]), ?_⟩
        refine (by linarith [Real.log_le_sub_one_of_pos (by positivity :
          0 < 1 + (((m : ℝ) + 1) ^ 2 - 1)⁻¹)] :
          Real.log (1 + (((m : ℝ) + 1) ^ 2 - 1)⁻¹) ≤ (((m : ℝ) + 1) ^ 2 - 1)⁻¹).trans ?_
        rw [inv_le_inv₀ hden (by positivity)]; nlinarith
    exact ((@Real.summable_nat_pow_inv 2).mpr one_lt_two).of_nonneg_of_le
      (fun m ↦ (hbnd m).1) (fun m ↦ (hbnd m).2)

/-! ### Section S.3 Truncated Cauchy Width and Asymptotic Closure -/

/-- In `main.tex:1027`, printing `(n π / 2) / (π ((n π / 2)² + x²))` in place of
`(n / 2) / (π ((n / 2)² + x²))` rescales the Cauchy kernel width by `π`, giving
`cauchyKernel 1 1 < cauchyKernel (1 * π) 1`. -/
theorem erratum_eq1027_truncated_cauchy_kernel :
    cauchyKernel 1 1 = 2 / (5 * Real.pi) ∧
      ((1 * Real.pi / 2) / (Real.pi * ((1 * Real.pi / 2) ^ 2 + 1 ^ 2))) =
        2 / (Real.pi ^ 2 + 4) ∧
      cauchyKernel 1 1 ≠ (1 * Real.pi / 2) / (Real.pi * ((1 * Real.pi / 2) ^ 2 + 1 ^ 2)) := by
  have hL : cauchyKernel 1 1 = 2 / (5 * Real.pi) := by
    rw [cauchyKernel_def]; field_simp [Real.pi_ne_zero]; ring
  have hR : ((1 * Real.pi / 2) / (Real.pi * ((1 * Real.pi / 2) ^ 2 + 1 ^ 2))) =
      2 / (Real.pi ^ 2 + 4) := by
    field_simp [Real.pi_ne_zero]; ring
  have hlt : 2 / (5 * Real.pi) < 2 / (Real.pi ^ 2 + 4) := by
    refine div_lt_div_of_pos_left two_pos (by positivity) ?_
    have h1 : 3 < Real.pi := Real.pi_gt_three
    have h2 : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  exact ⟨hL, hR, by rw [hL, hR]; exact hlt.ne⟩

/-- Literal `main.tex:1031`,
`[n_max + 1] ln(1 + η_{n_max}) - [n_max] ln(1 + η_{n_max - 1}) =
-H/T + [n_max + 1] ln(1 + η_{n_max + 1})`,
fails on the zero-field `T → ∞` asymptotic solution `ηInf n _ = (n + 1)² - 1` (`main.tex:1035`)
for every truncation `1 ≤ n_max` (`LHS < RHS`). -/
theorem erratum_eq1031_truncated_closure {nMax : ℕ} (hn : 1 ≤ nMax) (T lam : ℝ) :
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ ((n : ℝ) + 1) ^ 2 - 1
    bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + ηInf nMax x)) lam -
        bracketOp (nMax : ℝ) (fun x ↦ Real.log (1 + ηInf (nMax - 1) x)) lam <
      -((0 : ℝ) / T) +
        bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + ηInf (nMax + 1) x)) lam ∧
    bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + ηInf nMax x)) lam -
        bracketOp (nMax : ℝ) (fun x ↦ Real.log (1 + ηInf (nMax - 1) x)) lam ≠
      -((0 : ℝ) / T) +
        bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + ηInf (nMax + 1) x)) lam := by
  intro ηInf
  have h0 : (0 : ℝ) < (nMax : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ (nMax : ℝ) := Nat.one_le_cast.mpr hn
  have hb1 : bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + ηInf nMax x)) lam =
      2 * Real.log ((nMax : ℝ) + 1) := by
    rw [show (fun x ↦ Real.log (1 + ηInf nMax x)) = fun _ ↦ 2 * Real.log ((nMax : ℝ) + 1) by
        ext x; dsimp only [ηInf]; rw [add_sub_cancel, Real.log_pow]; norm_num,
      bracketOp_const (by positivity : (0 : ℝ) < (nMax : ℝ) + 1)]
  have hb2 : bracketOp (nMax : ℝ) (fun x ↦ Real.log (1 + ηInf (nMax - 1) x)) lam =
      2 * Real.log (nMax : ℝ) := by
    rw [show (fun x ↦ Real.log (1 + ηInf (nMax - 1) x)) = fun _ ↦ 2 * Real.log (nMax : ℝ) by
        ext x; dsimp only [ηInf]; rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, add_sub_cancel,
          Real.log_pow]; norm_num,
      bracketOp_const h0]
  have hb3 : bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + ηInf (nMax + 1) x)) lam =
      2 * Real.log ((nMax : ℝ) + 2) := by
    rw [show (fun x ↦ Real.log (1 + ηInf (nMax + 1) x)) = fun _ ↦ 2 * Real.log ((nMax : ℝ) + 2) by
        ext x; dsimp only [ηInf]; push_cast; rw [show (nMax : ℝ) + 1 + 1 = (nMax : ℝ) + 2 by ring,
          add_sub_cancel, Real.log_pow]; norm_num,
      bracketOp_const (by positivity : (0 : ℝ) < (nMax : ℝ) + 1)]
  rw [hb1, hb2, hb3, zero_div, neg_zero, zero_add]
  have hlog : Real.log ((nMax : ℝ) + 1) < Real.log (nMax : ℝ) + Real.log ((nMax : ℝ) + 2) := by
    rw [← Real.log_mul h0.ne' (by positivity : ((nMax : ℝ) + 2) ≠ 0)]
    exact Real.log_lt_log (by positivity) (by nlinarith)
  have hlt : 2 * Real.log ((nMax : ℝ) + 1) - 2 * Real.log (nMax : ℝ) <
      2 * Real.log ((nMax : ℝ) + 2) := by linarith
  exact ⟨hlt, hlt.ne⟩

/-- Repaired truncated closure matching Eq. (6) (`main.tex:172`): solving
`[n_max + 1] ln(1 + η_{n_max}) - [n_max] ln(1 + η_{n_max + 1}) = -H / T` for the closure term
`[n_max] ln(1 + η_{n_max + 1})`, whose exact zero-field residual on `ηInf` vanishes as
`n_max → ∞`. -/
theorem eq1031_truncated_closure_repair (nMax : ℕ) (H T lam : ℝ) (η : ℕ → ℝ → ℝ) :
    (bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + η nMax x)) lam -
        bracketOp (nMax : ℝ) (fun x ↦ Real.log (1 + η (nMax + 1) x)) lam = -(H / T) ↔
      bracketOp (nMax : ℝ) (fun x ↦ Real.log (1 + η (nMax + 1) x)) lam =
        H / T + bracketOp (nMax + 1 : ℝ) (fun x ↦ Real.log (1 + η nMax x)) lam) ∧
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ ((n : ℝ) + 1) ^ 2 - 1
    Tendsto (fun n : ℕ ↦
      bracketOp (n + 1 : ℝ) (fun x ↦ Real.log (1 + ηInf n x)) lam -
        bracketOp (n : ℝ) (fun x ↦ Real.log (1 + ηInf (n + 1) x)) lam) atTop (𝓝 0) := by
  refine ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ?_⟩
  dsimp only
  have hev : ∀ᶠ n : ℕ in atTop,
      bracketOp (n + 1 : ℝ) (fun x ↦ Real.log (1 + (((n : ℝ) + 1) ^ 2 - 1))) lam -
        bracketOp (n : ℝ) (fun x ↦ Real.log (1 + (((((n + 1 : ℕ) : ℝ) + 1) ^ 2 - 1)))) lam =
      2 * Real.log (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [bracketOp_const (by positivity : (0 : ℝ) < (n : ℝ) + 1), bracketOp_const hn0]
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
      add_sub_cancel, add_sub_cancel, Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) (by positivity)]
    norm_num; ring
  refine Tendsto.congr' (hev.mono fun n hn ↦ hn.symm) ?_
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have hev2 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / ((n : ℝ) + 2) =
        (1 + 1 / (n : ℝ)) / (1 + 2 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    refine Tendsto.congr' (hev2.mono fun n hn ↦ hn.symm) ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have hden : Tendsto (fun n : ℕ ↦ 1 + 2 / (n : ℝ)) atTop (𝓝 (1 + 2 * 0)) :=
      tendsto_const_nhds.add (by simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ))
    have hq : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) / (1 + 2 / (n : ℝ))) atTop
        (𝓝 ((1 + 0) / (1 + 2 * 0))) := hnum.div hden (by norm_num)
    simpa using hq
  simpa [Real.log_one] using
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (2 : ℝ)

end Papers.arxiv_2508_19330

end

end
