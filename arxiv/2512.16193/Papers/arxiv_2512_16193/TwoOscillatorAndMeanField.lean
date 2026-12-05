module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Keisuke Taga, Riccardo Muolo,
   Bob Rink, Hiroya Nakao, "Emergence of higher-order interactions in systems of coupled
   Kuramoto oscillators with time delay", arXiv:2512.16193 (v1),
   https://arxiv.org/abs/2512.16193, DOI: https://doi.org/10.1103/s2n5-4ps2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_16193.Models

import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.LaplaceAsymptotics
import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincAbel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Two-Oscillator Reduction and Finite-$N$ Mean-Field Order Parameter Rewrite

Formalizes the two-oscillator phase-difference reduction and bistability analysis (`main.tex`
Eq. 7 and Fig. 1) together with the finite-$N$ complex order-parameter rewrite and explicit
approximation error bounds (`main.tex` Eqs. 8--9 and Appendix A.2).

## Main declarations

- `twoOscillator_phaseDiff_eq`: exact reduction of `identicalHigherOrderRHS` for `N = 2` to
  `twoOscillatorPhaseDiffRHS` for `φ = θ₀ - θ₁`.
- `hasDerivAt_twoOscillatorPhaseDiffRHS`, `deriv_twoOscillatorPhaseDiffRHS`: exact derivative of
  the phase-difference vector field.
- `twoOscillator_equilibrium_iff`, `twoOscillator_exists_interior_equilibrium`: characterization
  of boundary equilibria `φ ∈ {0, ±π}` and unstable interior branches
  `φ = ±arccos(-2 cos(ω₀ τ) / (ε τ))`.
- `twoOscillator_zero_linearlyStable_iff`, `twoOscillator_pi_linearlyStable_iff`,
  `twoOscillator_bistable_iff`: linear stability thresholds and bistability equivalence
  `|(2 / (ε τ)) cos(ω₀ τ)| < 1`.
- `twoOscillator_cos_periodic_in_tau`, `twoOscillator_periodic_bistability_windows`: periodicity
  of `cos(ω₀ τ)` and infinitely many open bistability windows in `τ`.
- `appendixA2_exact_identity`, `meanFieldApproxRHS_eq_double_sum`: complex exponential and
  double-sum expansions of `secondOrderKuramotoRHS` and `meanFieldApproxRHS`.
- `abs_freqKernelSin_sub_tau_le`, `abs_freqKernelCos_le`,
  `norm_exp_I_mul_freqDiff_sub_one_le`, `norm_exp_neg_I_mul_freqDiff_sub_one_le`: kernel and
  phase-lag approximation bounds.
- `meanFieldApprox_self_term_bound`, `meanFieldApprox_error_bound`,
  `meanFieldApprox_const_freq_error`: diagonal `O(1/N)` self-coupling bound, heterogeneous
  finite-`N` approximation bound, and identical-oscillator corollary.

## Source correspondence

- `twoOscillator_phaseDiff_eq` and stability theorems: `main.tex` Eq. `(7)`
  (`\label{eq:2_oscillators}`, lines 183--199) and Fig. 1.
- `appendixA2_exact_identity`, `meanFieldApproxRHS_eq_double_sum`, and error bounds: `main.tex`
  Eqs. `(8)`--`(9)` (`\label{eq:dynamics_second_order}`,
  lines 231--247) and Appendix A.2 (lines 711--799).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for appendix typographical notes.
-/

namespace Papers.arxiv_2512_16193

open scoped BigOperators
open Complex Real

public section

/-! ### Two-oscillator reduction and bistability (`main.tex` Eq. 7, lines 183--199) -/

/-- For `N = 2` identical oscillators, the phase difference `φ = θ₀ - θ₁` satisfies the exact
reduced equation `φ̇ = twoOscillatorPhaseDiffRHS ω₀ ε τ (θ₀ - θ₁)` (`main.tex` Eq. 7). -/
theorem twoOscillator_phaseDiff_eq (ω₀ ε : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (θ : Fin 2 → ℝ) :
    identicalHigherOrderRHS 2 ω₀ ε τ θ 0 - identicalHigherOrderRHS 2 ω₀ ε τ θ 1 =
      twoOscillatorPhaseDiffRHS ω₀ ε τ (θ 0 - θ 1) := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [identicalHigherOrderRHS_def, identicalHigherOrderRHS_def, twoOscillatorPhaseDiffRHS_def]
  simp only [he0, he1, Finset.sum_singleton, Nat.cast_ofNat]
  have h0 : θ 0 - θ 0 - 2 * ω₀ * τ = -(2 * ω₀ * τ) := by ring
  have h0' : θ 1 - θ 1 - 2 * ω₀ * τ = -(2 * ω₀ * τ) := by ring
  have h1 : θ 1 - θ 0 - ω₀ * τ = -(θ 0 - θ 1) - ω₀ * τ := by ring
  have h2 : 2 * θ 1 - θ 0 - θ 0 = -(2 * (θ 0 - θ 1)) := by ring
  have h3 : 2 * θ 0 - θ 1 - θ 1 = 2 * (θ 0 - θ 1) := by ring
  rw [h0, h0', h1, h2, h3]
  generalize θ 0 - θ 1 = φ
  have hsin1 : Real.sin (-φ - ω₀ * τ) = -Real.sin (φ + ω₀ * τ) := by
    have : -φ - ω₀ * τ = -(φ + ω₀ * τ) := by ring
    rw [this, Real.sin_neg]
  have hsin2 : Real.sin (-(2 * φ)) = -(2 * Real.sin φ * Real.cos φ) := by
    rw [Real.sin_neg, Real.sin_two_mul]
  simp only [hsin1, hsin2, Real.sin_two_mul, Real.sin_add, Real.sin_sub]
  by_cases hε : ε = 0
  · simp [hε]
  field_simp [hε, hτ]
  ring

/-- Odd symmetry of the two-oscillator phase-difference vector field: `f(-φ) = -f(φ)`. -/
theorem twoOscillatorPhaseDiffRHS_neg (ω₀ ε τ φ : ℝ) :
    twoOscillatorPhaseDiffRHS ω₀ ε τ (-φ) = -twoOscillatorPhaseDiffRHS ω₀ ε τ φ := by
  rw [twoOscillatorPhaseDiffRHS_def, twoOscillatorPhaseDiffRHS_def, Real.sin_neg, Real.cos_neg]
  ring

/-- Synchronous state `φ = 0` is always an equilibrium of Eq. (7). -/
@[simp]
theorem twoOscillatorPhaseDiffRHS_zero (ω₀ ε τ : ℝ) :
    twoOscillatorPhaseDiffRHS ω₀ ε τ 0 = 0 := by
  rw [twoOscillatorPhaseDiffRHS_def]; simp

/-- Anti-phase state `φ = π` is always an equilibrium of Eq. (7). -/
@[simp]
theorem twoOscillatorPhaseDiffRHS_pi (ω₀ ε τ : ℝ) :
    twoOscillatorPhaseDiffRHS ω₀ ε τ Real.pi = 0 := by
  rw [twoOscillatorPhaseDiffRHS_def]; simp

/-- Anti-phase state `φ = -π` is always an equilibrium of Eq. (7). -/
@[simp]
theorem twoOscillatorPhaseDiffRHS_neg_pi (ω₀ ε τ : ℝ) :
    twoOscillatorPhaseDiffRHS ω₀ ε τ (-Real.pi) = 0 := by
  rw [twoOscillatorPhaseDiffRHS_neg, twoOscillatorPhaseDiffRHS_pi, neg_zero]

/-- Exact derivative of `twoOscillatorPhaseDiffRHS ω₀ ε τ` at `φ`. -/
theorem hasDerivAt_twoOscillatorPhaseDiffRHS (ω₀ ε τ φ : ℝ) :
    HasDerivAt (twoOscillatorPhaseDiffRHS ω₀ ε τ)
      (-(ε ^ 2 * τ / 2) *
        (Real.cos φ * ((2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos φ) - Real.sin φ ^ 2)) φ := by
  have hfn : twoOscillatorPhaseDiffRHS ω₀ ε τ = fun x ↦
      -(ε ^ 2 * τ / 2) * (Real.sin x * ((2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos x)) := by
    ext x; rw [twoOscillatorPhaseDiffRHS_def]; ring
  rw [hfn]
  have h1 : HasDerivAt (fun x ↦ (2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos x)
      (-Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_add ((2 / (ε * τ)) * Real.cos (ω₀ * τ))
  convert ((Real.hasDerivAt_sin φ).mul h1).const_mul (-(ε ^ 2 * τ / 2)) using 1
  ring

/-- `deriv` evaluation for `twoOscillatorPhaseDiffRHS ω₀ ε τ`. -/
theorem deriv_twoOscillatorPhaseDiffRHS (ω₀ ε τ φ : ℝ) :
    deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) φ =
      -(ε ^ 2 * τ / 2) *
        (Real.cos φ * ((2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos φ) - Real.sin φ ^ 2) :=
  (hasDerivAt_twoOscillatorPhaseDiffRHS ω₀ ε τ φ).deriv

/-- Equilibrium characterization of Eq. (7) for nonzero coupling `ε ≠ 0` and delay `τ ≠ 0`. -/
theorem twoOscillator_equilibrium_iff {ω₀ ε τ : ℝ} (hε : ε ≠ 0) (hτ : τ ≠ 0) (φ : ℝ) :
    twoOscillatorPhaseDiffRHS ω₀ ε τ φ = 0 ↔
      Real.sin φ = 0 ∨ Real.cos φ = -(2 / (ε * τ)) * Real.cos (ω₀ * τ) := by
  rw [twoOscillatorPhaseDiffRHS_def, mul_eq_zero, mul_eq_zero]
  have hA : -(ε ^ 2 * τ / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) hτ) two_ne_zero)
  simp only [hA, false_or, add_eq_zero_iff_eq_neg]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- When `|(2 / (ε τ)) cos(ω₀ τ)| < 1` with `ε > 0, τ > 0`, there exist symmetric unstable
interior equilibria `±φ_*` in `(0, π)` and `(-π, 0)` (`main.tex` Fig. 1, dotted branches). -/
theorem twoOscillator_exists_interior_equilibrium {ω₀ ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hc : |(2 / (ε * τ)) * Real.cos (ω₀ * τ)| < 1) :
    ∃ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      twoOscillatorPhaseDiffRHS ω₀ ε τ φ = 0 ∧
      0 < deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) φ ∧
      twoOscillatorPhaseDiffRHS ω₀ ε τ (-φ) = 0 ∧
      0 < deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) (-φ) := by
  set c := (2 / (ε * τ)) * Real.cos (ω₀ * τ)
  have hc_bounds : -1 < c ∧ c < 1 := abs_lt.mp hc
  have hnc_bounds : -1 < -c ∧ -c < 1 := ⟨by linarith, by linarith⟩
  refine ⟨Real.arccos (-c), ⟨Real.arccos_pos.mpr hnc_bounds.2, Real.arccos_lt_pi.mpr hnc_bounds.1⟩,
    ?_⟩
  have hcos : Real.cos (Real.arccos (-c)) = -c :=
    Real.cos_arccos (le_of_lt hnc_bounds.1) (le_of_lt hnc_bounds.2)
  have hsin_pos : 0 < Real.sin (Real.arccos (-c)) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hnc_bounds.2)
      (Real.arccos_lt_pi.mpr hnc_bounds.1)
  have heq : twoOscillatorPhaseDiffRHS ω₀ ε τ (Real.arccos (-c)) = 0 := by
    rw [twoOscillator_equilibrium_iff (ne_of_gt hε) (ne_of_gt hτ)]; exact Or.inr (by linarith)
  have hzero : c + Real.cos (Real.arccos (-c)) = 0 := by linarith
  have hderiv_pos : 0 < deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) (Real.arccos (-c)) := by
    rw [deriv_twoOscillatorPhaseDiffRHS, hzero]
    have hsimp :
        -(ε ^ 2 * τ / 2) * (Real.cos (Real.arccos (-c)) * 0 - Real.sin (Real.arccos (-c)) ^ 2) =
          (ε ^ 2 * τ / 2) * Real.sin (Real.arccos (-c)) ^ 2 := by ring
    rw [hsimp]; positivity
  refine ⟨heq, hderiv_pos, ?_, ?_⟩
  · rw [twoOscillatorPhaseDiffRHS_neg, heq, neg_zero]
  · rw [deriv_twoOscillatorPhaseDiffRHS, Real.cos_neg, Real.sin_neg, hzero]
    have hsimp :
        -(ε ^ 2 * τ / 2) *
          (Real.cos (Real.arccos (-c)) * 0 - (-Real.sin (Real.arccos (-c))) ^ 2) =
          (ε ^ 2 * τ / 2) * Real.sin (Real.arccos (-c)) ^ 2 := by ring
    rw [hsimp]; positivity

/-- Linear stability of the synchronous state `φ = 0` holds iff `-1 < (2 / (ε τ)) cos(ω₀ τ)`. -/
theorem twoOscillator_zero_linearlyStable_iff {ω₀ ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) 0 < 0 ↔
      -1 < (2 / (ε * τ)) * Real.cos (ω₀ * τ) := by
  rw [deriv_twoOscillatorPhaseDiffRHS]
  simp only [Real.cos_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, one_mul]
  have hA : 0 < ε ^ 2 * τ / 2 := by positivity
  constructor <;> intro h <;> nlinarith

/-- Linear stability of the anti-phase state `φ = π` holds iff `(2 / (ε τ)) cos(ω₀ τ) < 1`. -/
theorem twoOscillator_pi_linearlyStable_iff {ω₀ ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) Real.pi < 0 ↔
      (2 / (ε * τ)) * Real.cos (ω₀ * τ) < 1 := by
  rw [deriv_twoOscillatorPhaseDiffRHS]
  simp only [Real.cos_pi, Real.sin_pi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero]
  have hA : 0 < ε ^ 2 * τ / 2 := by positivity
  constructor <;> intro h <;> nlinarith

/-- Bistability equivalence (`main.tex` Eq. 7 and Fig. 1): for `ε > 0, τ > 0`, both `φ = 0` and
`φ = π` are linearly stable iff `|(2 / (ε τ)) cos(ω₀ τ)| < 1`. -/
theorem twoOscillator_bistable_iff {ω₀ ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    (deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) 0 < 0 ∧
        deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) Real.pi < 0) ↔
      |(2 / (ε * τ)) * Real.cos (ω₀ * τ)| < 1 := by
  rw [twoOscillator_zero_linearlyStable_iff hε hτ, twoOscillator_pi_linearlyStable_iff hε hτ,
    abs_lt]

/-- Periodicity of `cos(ω₀ τ)` under shifting `τ` by `2π / ω₀` (`main.tex` line 192). -/
theorem twoOscillator_cos_periodic_in_tau {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (τ : ℝ) :
    Real.cos (ω₀ * (τ + 2 * Real.pi / ω₀)) = Real.cos (ω₀ * τ) := by
  have harg : ω₀ * (τ + 2 * Real.pi / ω₀) = ω₀ * τ + 2 * Real.pi := by field_simp [hω₀]
  rw [harg, Real.cos_add_two_pi]

/-- Infinitely many periodic bistability windows in `τ` (`main.tex` line 192): for `ω₀ > 0` and
`ε > 0`, every odd quarter-period `τₙ = (2n + 1)π / (2ω₀)` has an explicit open neighborhood
`(τₙ - δₙ, τₙ + δₙ)` on which both `φ = 0` and `φ = π` are linearly stable. -/
theorem twoOscillator_periodic_bistability_windows {ω₀ ε : ℝ} (hω₀ : 0 < ω₀) (hε : 0 < ε)
    (n : ℕ) :
    let τₙ := ((2 * (n : ℝ) + 1) * Real.pi) / (2 * ω₀)
    let δₙ := min (τₙ / 2) (ε * τₙ / (4 * ω₀))
    0 < τₙ ∧ 0 < δₙ ∧
      ∀ τ : ℝ, |τ - τₙ| < δₙ →
        0 < τ ∧
        deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) 0 < 0 ∧
        deriv (twoOscillatorPhaseDiffRHS ω₀ ε τ) Real.pi < 0 := by
  dsimp only
  set τₙ := ((2 * (n : ℝ) + 1) * Real.pi) / (2 * ω₀)
  set δₙ := min (τₙ / 2) (ε * τₙ / (4 * ω₀))
  have hτₙ_pos : 0 < τₙ := by dsimp [τₙ]; positivity
  have hδₙ_pos : 0 < δₙ := lt_min (by positivity) (by positivity)
  refine ⟨hτₙ_pos, hδₙ_pos, fun τ hτ ↦ ?_⟩
  have hτ_gt_half : τₙ / 2 < τ := by
    have h1 := (abs_lt.mp (lt_of_lt_of_le hτ (min_le_left _ _))).1; linarith
  have hτ_pos : 0 < τ := by linarith
  have hcos_zero : Real.cos (ω₀ * τₙ) = 0 := by
    have harg : ω₀ * τₙ = (n : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [τₙ]; field_simp [ne_of_gt hω₀]
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hcos_lt : |Real.cos (ω₀ * τ)| < ε * τₙ / 4 := by
    have hdist : |τ - τₙ| < ε * τₙ / (4 * ω₀) := lt_of_lt_of_le hτ (min_le_right _ _)
    calc
      |Real.cos (ω₀ * τ)| = |Real.cos (ω₀ * τ) - Real.cos (ω₀ * τₙ)| := by rw [hcos_zero, sub_zero]
      _ ≤ |ω₀ * τ - ω₀ * τₙ| := Real.abs_cos_sub_cos_le _ _
      _ = ω₀ * |τ - τₙ| := by
        have : ω₀ * τ - ω₀ * τₙ = ω₀ * (τ - τₙ) := by ring
        rw [this, abs_mul, abs_of_pos hω₀]
      _ < ω₀ * (ε * τₙ / (4 * ω₀)) := mul_lt_mul_of_pos_left hdist hω₀
      _ = ε * τₙ / 4 := by field_simp [ne_of_gt hω₀]
  have hratio_pos : 0 < 2 / (ε * τ) := by positivity
  have hratio_lt : 2 / (ε * τ) < 4 / (ε * τₙ) := by
    have h1 : 2 / (ε * τ) < 2 / (ε * (τₙ / 2)) :=
      div_lt_div_of_pos_left two_pos (by positivity) (mul_lt_mul_of_pos_left hτ_gt_half hε)
    have h2 : 2 / (ε * (τₙ / 2)) = 4 / (ε * τₙ) := by
      field_simp [ne_of_gt hε, ne_of_gt hτₙ_pos]; ring
    linarith
  have hcrit : |(2 / (ε * τ)) * Real.cos (ω₀ * τ)| < 1 := by
    rw [abs_mul, abs_of_pos hratio_pos]
    calc
      (2 / (ε * τ)) * |Real.cos (ω₀ * τ)| < (4 / (ε * τₙ)) * (ε * τₙ / 4) :=
        mul_lt_mul'' hratio_lt hcos_lt (le_of_lt hratio_pos) (abs_nonneg _)
      _ = 1 := by field_simp [ne_of_gt hε, ne_of_gt hτₙ_pos]
  exact ⟨hτ_pos, (twoOscillator_bistable_iff hε hτ_pos).mpr hcrit⟩

/-! ### Finite-$N$ complex order parameter rewrite (`main.tex` Eqs. 8--9 & Appendix A.2) -/

private lemma exp_I_ofReal_eq (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_I_ofReal_eq (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  have h1 : Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) =
      (Real.cos (-x) : ℂ) + (Real.sin (-x) : ℂ) * Complex.I := exp_I_ofReal_eq (-x)
  have harg : -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [harg, h1, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Exact complex-exponential rewrite of the three-body interaction kernel (`main.tex`
Appendix A.2, lines 733--740). -/
theorem appendixA2_exact_identity (τ ωl ωk ψ : ℝ) :
    -Real.sin ψ * freqKernelSin τ ωl ωk + Real.cos ψ * freqKernelCos τ ωl ωk =
      (((Complex.exp (Complex.I * (ψ : ℂ)) / 2) *
          (if ωl = ωk then (Complex.I * (τ : ℂ))
           else (1 - Complex.exp (-Complex.I * (((ωl - ωk) * τ : ℝ) : ℂ))) /
             ((ωl - ωk : ℝ) : ℂ)) +
        (Complex.exp (-Complex.I * (ψ : ℂ)) / 2) *
          (if ωl = ωk then (-Complex.I * (τ : ℂ))
           else (1 - Complex.exp (Complex.I * (((ωl - ωk) * τ : ℝ) : ℂ))) /
             ((ωl - ωk : ℝ) : ℂ)))).re := by
  by_cases hω : ωl = ωk
  · subst hω
    simp only [freqKernelSin_self, freqKernelCos_self, mul_zero, ↓reduceIte]
    have hdiag :
        (Complex.exp (Complex.I * (ψ : ℂ)) / 2) * (Complex.I * (τ : ℂ)) +
          (Complex.exp (-Complex.I * (ψ : ℂ)) / 2) * (-Complex.I * (τ : ℂ)) =
        ((-(Real.sin ψ * τ) : ℝ) : ℂ) := by
      rw [exp_I_ofReal_eq, exp_neg_I_ofReal_eq]
      have h1 :
          (((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I) / 2) * (Complex.I * (τ : ℂ)) +
              (((Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * Complex.I) / 2) * (-Complex.I * (τ : ℂ)) =
            (Real.sin ψ : ℂ) * (τ : ℂ) * (Complex.I ^ 2) := by ring
      rw [h1, Complex.I_sq]; push_cast; ring
    rw [hdiag, Complex.ofReal_re]; ring
  · rw [freqKernelSin_of_ne τ hω, freqKernelCos_of_ne τ hω]
    simp only [hω, ↓reduceIte]
    have hmul_div (a b c : ℂ) : a * (b / c) = (a * b) / c := (mul_div_assoc a b c).symm
    have hdiv_re (z : ℂ) (r : ℝ) : (z / (r : ℂ)).re = z.re / r := Complex.div_ofReal_re z r
    rw [exp_I_ofReal_eq ψ, exp_neg_I_ofReal_eq ψ,
      exp_I_ofReal_eq ((ωl - ωk) * τ), exp_neg_I_ofReal_eq ((ωl - ωk) * τ),
      Complex.add_re, hmul_div, hmul_div, hdiv_re, hdiv_re]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im]
    field_simp [sub_ne_zero.mpr hω]; ring

private lemma im_exp_neg_mul_eq_re_div_two_I (θ : ℝ) (H : ℂ) :
    ((Complex.exp (-Complex.I * (θ : ℂ)) * H -
        Complex.exp (Complex.I * (θ : ℂ)) * star H) / (2 * Complex.I)).re =
      (Complex.exp (-Complex.I * (θ : ℂ)) * H).im := by
  have hconj : star (Complex.exp (-Complex.I * (θ : ℂ)) * H) =
      Complex.exp (Complex.I * (θ : ℂ)) * star H := by
    rw [star_mul, Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
  rw [← hconj, Complex.star_def, Complex.sub_conj]
  set y := (Complex.exp (-Complex.I * (θ : ℂ)) * H).im
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdiv : ((2 : ℂ) * (y : ℂ) * Complex.I) / ((2 : ℂ) * Complex.I) = (y : ℂ) := by
    field_simp [h2I]
  have hcast : ((2 * y : ℝ) : ℂ) * Complex.I = (2 : ℂ) * (y : ℂ) * Complex.I := by push_cast; ring
  rw [hcast, hdiv, Complex.ofReal_re]

private lemma exp_I_im_eq_sin (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [exp_I_ofReal_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Expansion of `meanFieldApproxRHS` (`main.tex` Eqs. 8--9) as an unconstrained double sum over
all oscillator indices `k, l ∈ Fin N` (`main.tex` Appendix A.2, lines 777--798). -/
theorem meanFieldApproxRHS_eq_double_sum {N : ℕ} (hN : 0 < N) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    meanFieldApproxRHS N ω ε τ θ j =
      ω j + (ε / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ) +
        (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
          (-Real.sin (θ l - θ j - (ω j + ω l) * τ) +
            Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ)) := by
  rw [meanFieldApproxRHS_def]
  dsimp only
  rw [im_exp_neg_mul_eq_re_div_two_I, meanFieldCouplingField_def]
  have hN_c : ((N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  set u : Fin N → ℂ := fun l ↦ Complex.exp (Complex.I * ((θ l - ω l * τ : ℝ) : ℂ))
  set eⱼ := Complex.exp (-Complex.I * (θ j : ℂ))
  have hz₁ : laggedOrderParam N ω τ θ 1 = ((N : ℝ)⁻¹ : ℂ) * ∑ l : Fin N, u l := by
    rw [laggedOrderParam_def]; simp [u]
  have hsz₁ : star (laggedOrderParam N ω τ θ 1) =
      ((N : ℝ)⁻¹ : ℂ) * ∑ l : Fin N, Complex.exp (-Complex.I * ((θ l - ω l * τ : ℝ) : ℂ)) := by
    rw [hz₁, star_mul, mul_comm, star_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [u, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
  have hz₂ : laggedOrderParam N ω τ θ 2 =
      ((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, Complex.exp (Complex.I * ((2 * (θ k - ω k * τ) : ℝ) : ℂ)) := by
    rw [laggedOrderParam_def]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; ring
  have hterm1 :
      (eⱼ * ((ε : ℂ) * laggedOrderParam N ω τ θ 1)).im =
        (ε / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ) := by
    rw [hz₁]
    have hmul :
        eⱼ * ((ε : ℂ) * (((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, u k)) =
          (((ε / (N : ℝ) : ℝ) : ℂ)) *
            ∑ k : Fin N, Complex.exp (Complex.I * ((θ k - θ j - ω k * τ : ℝ) : ℂ)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : eⱼ * u k = Complex.exp (Complex.I * ((θ k - θ j - ω k * τ : ℝ) : ℂ)) := by
        dsimp [eⱼ, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        eⱼ * ((ε : ℂ) * (((N : ℝ)⁻¹ : ℂ) * u k)) =
            ((ε : ℂ) * ((N : ℝ)⁻¹ : ℂ)) * (eⱼ * u k) := by ring
        _ = (((ε / (N : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((θ k - θ j - ω k * τ : ℝ) : ℂ)) := by
          rw [hexp]; push_cast; ring
    rw [hmul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.im_sum, exp_I_im_eq_sin]
  have hpartA :
      eⱼ * (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * laggedOrderParam N ω τ θ 1) =
        (((N : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, ∑ l : Fin N,
          Complex.exp (Complex.I * ((θ l - θ j - (ω j + ω l) * τ : ℝ) : ℂ)) := by
    rw [hz₁]
    have hsum_const :
        (∑ _k : Fin N, ∑ l : Fin N,
          Complex.exp (Complex.I * ((θ l - θ j - (ω j + ω l) * τ : ℝ) : ℂ))) =
        ((N : ℝ) : ℂ) * ∑ l : Fin N,
          Complex.exp (Complex.I * ((θ l - θ j - (ω j + ω l) * τ : ℝ) : ℂ)) := by
      simp [Finset.sum_const]
    rw [hsum_const]
    have hinv : (((N : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) * ((N : ℝ) : ℂ) = ((N : ℝ)⁻¹ : ℂ) := by
      push_cast; field_simp [hN_c]
    conv_rhs => rw [← mul_assoc, hinv]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp :
        eⱼ * (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * u l) =
          Complex.exp (Complex.I * ((θ l - θ j - (ω j + ω l) * τ : ℝ) : ℂ)) := by
      dsimp [eⱼ, u]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      eⱼ * (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * (((N : ℝ)⁻¹ : ℂ) * u l)) =
          ((N : ℝ)⁻¹ : ℂ) * (eⱼ * (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * u l)) := by ring
      _ = ((N : ℝ)⁻¹ : ℂ) *
            Complex.exp (Complex.I * ((θ l - θ j - (ω j + ω l) * τ : ℝ) : ℂ)) := by rw [hexp]
  have hpartB :
      eⱼ * (Complex.exp (Complex.I * (ω j * τ : ℝ)) *
          star (laggedOrderParam N ω τ θ 1) * laggedOrderParam N ω τ θ 2) =
      (((N : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, ∑ l : Fin N,
        Complex.exp (Complex.I * ((2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ : ℝ) : ℂ)) := by
    rw [hsz₁, hz₂]
    have hpull :
        eⱼ * (Complex.exp (Complex.I * (ω j * τ : ℝ)) *
          (((N : ℝ)⁻¹ : ℂ) * ∑ l : Fin N, Complex.exp (-Complex.I * ((θ l - ω l * τ : ℝ) : ℂ))) *
          (((N : ℝ)⁻¹ : ℂ) *
            ∑ k : Fin N, Complex.exp (Complex.I * ((2 * (θ k - ω k * τ) : ℝ) : ℂ)))) =
        (((N : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) *
          (eⱼ * Complex.exp (Complex.I * (ω j * τ : ℝ)) *
            ((∑ l : Fin N, Complex.exp (-Complex.I * ((θ l - ω l * τ : ℝ) : ℂ))) *
              (∑ k : Fin N, Complex.exp (Complex.I * ((2 * (θ k - ω k * τ) : ℝ) : ℂ))))) := by
      push_cast; ring
    rw [hpull]; congr 1
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [eⱼ]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hterm2 :
      (eⱼ * (((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * laggedOrderParam N ω τ θ 1 -
          Complex.exp (Complex.I * (ω j * τ : ℝ)) *
            star (laggedOrderParam N ω τ θ 1) * laggedOrderParam N ω τ θ 2))).im =
        (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
          (Real.sin (θ l - θ j - (ω j + ω l) * τ) -
            Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ)) := by
    have hcomb :
        eⱼ * (((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * laggedOrderParam N ω τ θ 1 -
            Complex.exp (Complex.I * (ω j * τ : ℝ)) *
              star (laggedOrderParam N ω τ θ 1) * laggedOrderParam N ω τ θ 2)) =
        (((ε ^ 2 * τ / (2 * (N : ℝ) ^ 2) : ℝ) : ℂ)) *
          (∑ k : Fin N, ∑ l : Fin N,
            Complex.exp (Complex.I * ((θ l - θ j - (ω j + ω l) * τ : ℝ) : ℂ)) -
          ∑ k : Fin N, ∑ l : Fin N,
            Complex.exp
              (Complex.I * ((2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ : ℝ) : ℂ))) := by
      have hdist :
          eⱼ * (((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * laggedOrderParam N ω τ θ 1 -
              Complex.exp (Complex.I * (ω j * τ : ℝ)) *
                star (laggedOrderParam N ω τ θ 1) * laggedOrderParam N ω τ θ 2)) =
          ((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
            (eⱼ * (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * laggedOrderParam N ω τ θ 1) -
            eⱼ * (Complex.exp (Complex.I * (ω j * τ : ℝ)) *
              star (laggedOrderParam N ω τ θ 1) * laggedOrderParam N ω τ θ 2)) := by ring
      rw [hdist, hpartA, hpartB, ← mul_sub, ← mul_assoc]
      congr 1; push_cast; field_simp [hN_c]
    rw [hcomb]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.sub_im, Complex.im_sum, exp_I_im_eq_sin]
    rw [← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_sub_distrib]
  have hsplit :
      eⱼ * ((ε : ℂ) * laggedOrderParam N ω τ θ 1 -
        ((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * laggedOrderParam N ω τ θ 1 -
            Complex.exp (Complex.I * (ω j * τ : ℝ)) *
              star (laggedOrderParam N ω τ θ 1) * laggedOrderParam N ω τ θ 2)) =
      eⱼ * ((ε : ℂ) * laggedOrderParam N ω τ θ 1) -
        eⱼ * (((ε ^ 2 * τ / 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (ω j * τ : ℝ)) * laggedOrderParam N ω τ θ 1 -
            Complex.exp (Complex.I * (ω j * τ : ℝ)) *
              star (laggedOrderParam N ω τ θ 1) * laggedOrderParam N ω τ θ 2)) := by ring
  rw [hsplit, Complex.sub_im, hterm1, hterm2, add_assoc]
  congr 1
  have hneg :
      -((ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
        (Real.sin (θ l - θ j - (ω j + ω l) * τ) -
          Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ))) =
      (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
        (-Real.sin (θ l - θ j - (ω j + ω l) * τ) +
          Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ)) := by
    rw [← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  linarith

/-- Second-order sine kernel approximation bound: `|f₁(ωₗ, ωₖ) - τ| ≤ (1/6) |ωₗ - ωₖ|² |τ|³`. -/
theorem abs_freqKernelSin_sub_tau_le (τ ωl ωk : ℝ) :
    |freqKernelSin τ ωl ωk - τ| ≤ (1 / 6) * |ωl - ωk| ^ 2 * |τ| ^ 3 := by
  by_cases hω : ωl = ωk
  · subst hω; simp
  · rw [freqKernelSin_of_ne τ hω]
    have hdiff : ωl - ωk ≠ 0 := sub_ne_zero.mpr hω
    have heq : Real.sin ((ωl - ωk) * τ) / (ωl - ωk) - τ =
        (Real.sin ((ωl - ωk) * τ) - (ωl - ωk) * τ) / (ωl - ωk) := by field_simp [hdiff]
    rw [heq, abs_div]
    calc
      |Real.sin ((ωl - ωk) * τ) - (ωl - ωk) * τ| / |ωl - ωk| ≤
          (|(ωl - ωk) * τ| ^ 3 / 6) / |ωl - ωk| :=
        div_le_div_of_nonneg_right (PaperLib.Lattice.abs_sin_sub_le_cube_div_six _) (abs_nonneg _)
      _ = (1 / 6) * |ωl - ωk| ^ 2 * |τ| ^ 3 := by
        rw [abs_mul]; field_simp [abs_ne_zero.mpr hdiff]

/-- Second-order cosine kernel approximation bound: `|f₂(ωₗ, ωₖ)| ≤ (1/2) |ωₗ - ωₖ| τ²`. -/
theorem abs_freqKernelCos_le (τ ωl ωk : ℝ) :
    |freqKernelCos τ ωl ωk| ≤ (1 / 2) * |ωl - ωk| * τ ^ 2 := by
  by_cases hω : ωl = ωk
  · subst hω; simp
  · rw [freqKernelCos_of_ne τ hω, abs_div]
    have hdiff : ωl - ωk ≠ 0 := sub_ne_zero.mpr hω
    calc
      |1 - Real.cos ((ωl - ωk) * τ)| / |ωl - ωk| ≤
          (((ωl - ωk) * τ) ^ 2 / 2) / |ωl - ωk| :=
        div_le_div_of_nonneg_right (RiemannZeta.abs_one_sub_cos_le _) (abs_nonneg _)
      _ = (1 / 2) * |ωl - ωk| * τ ^ 2 := by
        have hsq : |ωl - ωk| ^ 2 = (ωl - ωk) ^ 2 := sq_abs (ωl - ωk)
        field_simp [abs_ne_zero.mpr hdiff]; nlinarith [hsq]

/-- Phase-lag exponential approximation bound `‖e^{i(ωⱼ - ωₖ)τ} - 1‖ ≤ |ωⱼ - ωₖ| |τ|`. -/
theorem norm_exp_I_mul_freqDiff_sub_one_le (τ ωj ωk : ℝ) :
    ‖Complex.exp (Complex.I * (((ωj - ωk) * τ : ℝ) : ℂ)) - 1‖ ≤ |ωj - ωk| * |τ| := by
  simpa [Real.norm_eq_abs, abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (ωj - ωk) * τ))

/-- Conjugate phase-lag approximation bound `‖e^{-i(ωⱼ - ωₖ)τ} - 1‖ ≤ |ωⱼ - ωₖ| |τ|`. -/
theorem norm_exp_neg_I_mul_freqDiff_sub_one_le (τ ωj ωk : ℝ) :
    ‖Complex.exp (-Complex.I * (((ωj - ωk) * τ : ℝ) : ℂ)) - 1‖ ≤ |ωj - ωk| * |τ| := by
  have harg : -Complex.I * (((ωj - ωk) * τ : ℝ) : ℂ) =
      Complex.I * (((-((ωj - ωk) * τ) : ℝ) : ℂ)) := by push_cast; ring
  rw [harg]
  simpa [Real.norm_eq_abs, abs_neg, abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -((ωj - ωk) * τ)))

/-- Diagonal self-coupling bound (`k = j` and `l = k`) between restricted sums and unconstrained
double sums over `Fin N`, bounded by `2|ε|/N + 3ε²|τ|/N` (`main.tex` lines 751--792). -/
theorem meanFieldApprox_self_term_bound {N : ℕ} (hN : 0 < N) (ω : Fin N → ℝ) (ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    |((ε / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ) +
        (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
          (-Real.sin (θ l - θ j - (ω k + ω l) * τ) +
            Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ))) -
      ((ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ) +
        (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
          (-Real.sin (θ l - θ j - (ω k + ω l) * τ) +
            Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ)))| ≤
      (2 * |ε|) / (N : ℝ) + (3 * ε ^ 2 * |τ|) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hpair_diff :
      ∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ) -
        ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ) =
      Real.sin (θ j - θ j - ω j * τ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; ring
  have hpair_bound :
      |(ε / (N : ℝ)) *
          (∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ) -
            ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ))| ≤
        (2 * |ε|) / (N : ℝ) := by
    rw [hpair_diff, abs_mul, abs_div, abs_of_pos hN_pos]
    calc
      (|ε| / (N : ℝ)) * |Real.sin (θ j - θ j - ω j * τ)| ≤ (|ε| / (N : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ (2 * |ε|) / (N : ℝ) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right (by linarith [abs_nonneg ε]) (le_of_lt hN_pos)
  set g : Fin N × Fin N → ℝ := fun p ↦
    -Real.sin (θ p.2 - θ j - (ω p.1 + ω p.2) * τ) +
      Real.sin (2 * θ p.1 - θ p.2 - θ j + (ω p.2 - ω p.1) * τ)
  set S_all : Finset (Fin N × Fin N) := Finset.univ
  set S_off : Finset (Fin N × Fin N) :=
    (Finset.univ.erase j).biUnion fun k ↦ (Finset.univ.erase k).image fun l ↦ (k, l)
  have hS_off_sub : S_off ⊆ S_all := fun _ _ ↦ Finset.mem_univ _
  have hsum_all : (∑ k : Fin N, ∑ l : Fin N, g (k, l)) = ∑ p ∈ S_all, g p :=
    (Fintype.sum_prod_type _).symm
  have hsum_off :
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, g (k, l)) = ∑ p ∈ S_off, g p := by
    dsimp [S_off]; rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_image]
      intro _ _ _ _ h
      exact (Prod.mk.inj h).2
    · intro k₁ _ k₂ _ hk; rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
      exact hk (Prod.mk.inj h).1.symm
  have hdiff_set_sub :
      S_all \ S_off ⊆
        (Finset.univ.image fun l : Fin N ↦ (j, l)) ∪
          (Finset.univ.image fun k : Fin N ↦ (k, k)) := by
    intro p hp; rcases Finset.mem_sdiff.mp hp with ⟨_, hp_not⟩
    by_cases h1 : p.1 = j
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, by ext <;> simp [h1]⟩)
    · by_cases h2 : p.2 = p.1
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, by ext <;> simp [h2]⟩)
      · exfalso; apply hp_not; dsimp [S_off]
        exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩,
          Finset.mem_image.mpr ⟨p.2, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, rfl⟩⟩
  have hcard_le : (S_all \ S_off).card ≤ 2 * N := by
    calc
      (S_all \ S_off).card ≤
          ((Finset.univ.image fun l : Fin N ↦ (j, l)) ∪
            (Finset.univ.image fun k : Fin N ↦ (k, k))).card := Finset.card_le_card hdiff_set_sub
      _ ≤ (Finset.univ.image fun l : Fin N ↦ (j, l)).card +
            (Finset.univ.image fun k : Fin N ↦ (k, k)).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin N)).card + (Finset.univ : Finset (Fin N)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * N := by simp [two_mul]
  have hg_bound : ∀ p : Fin N × Fin N, |g p| ≤ 2 := fun p ↦ by
    dsimp [g]
    calc
      |-Real.sin (θ p.2 - θ j - (ω p.1 + ω p.2) * τ) +
          Real.sin (2 * θ p.1 - θ p.2 - θ j + (ω p.2 - ω p.1) * τ)| ≤
        |-Real.sin (θ p.2 - θ j - (ω p.1 + ω p.2) * τ)| +
          |Real.sin (2 * θ p.1 - θ p.2 - θ j + (ω p.2 - ω p.1) * τ)| := abs_add_le _ _
      _ ≤ 1 + 1 := by rw [abs_neg]; exact add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have htriple_bound :
      |(ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) *
          ((∑ k : Fin N, ∑ l : Fin N, g (k, l)) -
            ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, g (k, l))| ≤
        (3 * ε ^ 2 * |τ|) / (N : ℝ) := by
    rw [hsum_all, hsum_off, ← Finset.sum_sdiff_eq_sub hS_off_sub, abs_mul]
    have hcoeff_abs : |ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)| = ε ^ 2 * |τ| / (2 * (N : ℝ) ^ 2) := by
      rw [abs_div, abs_mul, abs_sq, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) ^ 2)]
    rw [hcoeff_abs]
    have hsum_le : |∑ p ∈ S_all \ S_off, g p| ≤ (2 * (N : ℝ)) * 2 := by
      calc
        |∑ p ∈ S_all \ S_off, g p| ≤ ∑ _p ∈ S_all \ S_off, (2 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ hg_bound p)
        _ = ((S_all \ S_off).card : ℝ) * 2 := by simp
        _ ≤ ((2 * N : ℕ) : ℝ) * 2 := by exact_mod_cast Nat.mul_le_mul_right 2 hcard_le
        _ = (2 * (N : ℝ)) * 2 := by push_cast; ring
    calc
      (ε ^ 2 * |τ| / (2 * (N : ℝ) ^ 2)) * |∑ p ∈ S_all \ S_off, g p| ≤
          (ε ^ 2 * |τ| / (2 * (N : ℝ) ^ 2)) * ((2 * (N : ℝ)) * 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * ε ^ 2 * |τ|) / (N : ℝ) := by field_simp [hN_ne]
      _ ≤ (3 * ε ^ 2 * |τ|) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε, abs_nonneg τ]) (le_of_lt hN_pos)
  have hdecomp :
      ((ε / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ) +
          (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, g (k, l)) -
        ((ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ) +
          (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) *
            ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, g (k, l)) =
      (ε / (N : ℝ)) *
        (∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ) -
          ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ)) +
      (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) *
        ((∑ k : Fin N, ∑ l : Fin N, g (k, l)) -
          ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, g (k, l)) := by ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hpair_bound htriple_bound)

private lemma threeBody_kernel_approx_le (τ ωk ωl θj θk θl : ℝ) :
    |Real.cos (θk - θj - ωk * τ) *
        (-Real.sin (θl - θk - ωl * τ) * freqKernelSin τ ωl ωk +
          Real.cos (θl - θk - ωl * τ) * freqKernelCos τ ωl ωk) -
      (τ / 2) *
        (-Real.sin (θl - θj - (ωk + ωl) * τ) +
          Real.sin (2 * θk - θl - θj + (ωl - ωk) * τ))| ≤
      (1 / 2) * |ωl - ωk| * τ ^ 2 + (1 / 6) * |ωl - ωk| ^ 2 * |τ| ^ 3 := by
  have htrig :
      (τ / 2) *
          (-Real.sin (θl - θj - (ωk + ωl) * τ) +
            Real.sin (2 * θk - θl - θj + (ωl - ωk) * τ)) =
        Real.cos (θk - θj - ωk * τ) * (-Real.sin (θl - θk - ωl * τ) * τ) := by
    have hA : θl - θj - (ωk + ωl) * τ = (θk - θj - ωk * τ) + (θl - θk - ωl * τ) := by ring
    have hB : 2 * θk - θl - θj + (ωl - ωk) * τ = (θk - θj - ωk * τ) - (θl - θk - ωl * τ) := by ring
    rw [hA, hB]; generalize θk - θj - ωk * τ = u; generalize θl - θk - ωl * τ = v
    rw [Real.sin_add, Real.sin_sub]; ring
  rw [htrig, ← mul_sub]
  have hfactor :
      (-Real.sin (θl - θk - ωl * τ) * freqKernelSin τ ωl ωk +
          Real.cos (θl - θk - ωl * τ) * freqKernelCos τ ωl ωk) -
        (-Real.sin (θl - θk - ωl * τ) * τ) =
      (-Real.sin (θl - θk - ωl * τ)) * (freqKernelSin τ ωl ωk - τ) +
        Real.cos (θl - θk - ωl * τ) * freqKernelCos τ ωl ωk := by ring
  rw [hfactor, abs_mul]
  calc
    |Real.cos (θk - θj - ωk * τ)| *
        |(-Real.sin (θl - θk - ωl * τ)) * (freqKernelSin τ ωl ωk - τ) +
          Real.cos (θl - θk - ωl * τ) * freqKernelCos τ ωl ωk| ≤
      1 *
        (|(-Real.sin (θl - θk - ωl * τ)) * (freqKernelSin τ ωl ωk - τ)| +
          |Real.cos (θl - θk - ωl * τ) * freqKernelCos τ ωl ωk|) :=
      mul_le_mul (Real.abs_cos_le_one _) (abs_add_le _ _) (abs_nonneg _) zero_le_one
    _ = |Real.sin (θl - θk - ωl * τ)| * |freqKernelSin τ ωl ωk - τ| +
          |Real.cos (θl - θk - ωl * τ)| * |freqKernelCos τ ωl ωk| := by
      rw [one_mul, abs_mul, abs_neg, abs_mul]
    _ ≤ 1 * ((1 / 6) * |ωl - ωk| ^ 2 * |τ| ^ 3) + 1 * ((1 / 2) * |ωl - ωk| * τ ^ 2) :=
      add_le_add
        (mul_le_mul (Real.abs_sin_le_one _) (abs_freqKernelSin_sub_tau_le τ ωl ωk)
          (abs_nonneg _) zero_le_one)
        (mul_le_mul (Real.abs_cos_le_one _) (abs_freqKernelCos_le τ ωl ωk)
          (abs_nonneg _) zero_le_one)
    _ = (1 / 2) * |ωl - ωk| * τ ^ 2 + (1 / 6) * |ωl - ωk| ^ 2 * |τ| ^ 3 := by ring

private lemma abs_double_sum_erase_le {N : ℕ} (j : Fin N) (f : Fin N → Fin N → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ k l : Fin N, |f k l| ≤ B) :
    |∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, f k l| ≤ (N : ℝ) ^ 2 * B := by
  calc
    |∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, f k l| ≤
        ∑ k ∈ Finset.univ.erase j, |∑ l ∈ Finset.univ.erase k, f k l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, |f k l| :=
      Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.univ.erase j, ∑ _l ∈ Finset.univ.erase _k, B :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hf k l
    _ ≤ ∑ _k : Fin N, ∑ _l : Fin N, B :=
      (Finset.sum_le_sum fun k _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ hB).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB)
    _ = (N : ℝ) ^ 2 * B := by simp [sq]; ring

/-- Quantitative finite-`N` approximation bound (`main.tex` Eqs. 8--9 & Appendix A.2): the
difference between `secondOrderKuramotoRHS` and `meanFieldApproxRHS` is bounded by the explicit
`O(1/N)` self-coupling error plus the `O(ε² Δω τ² + ε² Δω² |τ|³)` frequency-spread error. -/
theorem meanFieldApprox_error_bound {N : ℕ} (hN : 0 < N) (ω : Fin N → ℝ) (ε τ Δω : ℝ)
    (hΔω : ∀ a b : Fin N, |ω a - ω b| ≤ Δω) (θ : Fin N → ℝ) (j : Fin N) :
    |secondOrderKuramotoRHS N ω ε τ θ j - meanFieldApproxRHS N ω ε τ θ j| ≤
      (2 * |ε|) / (N : ℝ) + (3 * ε ^ 2 * |τ|) / (N : ℝ) +
        ε ^ 2 * ((3 / 2) * Δω * τ ^ 2 + (1 / 6) * Δω ^ 2 * |τ| ^ 3) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hΔω_nonneg : 0 ≤ Δω := le_trans (abs_nonneg _) (hΔω j j)
  let K_exact : Fin N → Fin N → ℝ := fun k l ↦
    Real.cos (θ k - θ j - ω k * τ) *
      (-Real.sin (θ l - θ k - ω l * τ) * freqKernelSin τ (ω l) (ω k) +
        Real.cos (θ l - θ k - ω l * τ) * freqKernelCos τ (ω l) (ω k))
  let K_mid : Fin N → Fin N → ℝ := fun k l ↦
    (τ / 2) * (-Real.sin (θ l - θ j - (ω k + ω l) * τ) +
      Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ))
  let K_mf : Fin N → Fin N → ℝ := fun k l ↦
    (τ / 2) * (-Real.sin (θ l - θ j - (ω j + ω l) * τ) +
      Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ))
  let P_full := (ε / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j - ω k * τ)
  let P_off := (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ k - θ j - ω k * τ)
  let R_exact := (ε ^ 2 / (N : ℝ) ^ 2) *
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, K_exact k l
  let R_mid_off := (ε ^ 2 / (N : ℝ) ^ 2) *
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, K_mid k l
  let R_mid_full := (ε ^ 2 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ l : Fin N, K_mid k l
  let R_mf_full := (ε ^ 2 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ l : Fin N, K_mf k l
  have hE1 :
      |R_exact - R_mid_off| ≤ ε ^ 2 * ((1 / 2) * Δω * τ ^ 2 + (1 / 6) * Δω ^ 2 * |τ| ^ 3) := by
    have hfactor : R_exact - R_mid_off = (ε ^ 2 / (N : ℝ) ^ 2) *
        ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, (K_exact k l - K_mid k l) := by
      dsimp [R_exact, R_mid_off]; rw [← mul_sub]; congr 1
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_sub_distrib]
    rw [hfactor, abs_mul, abs_div, abs_sq, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
    set B := (1 / 2) * Δω * τ ^ 2 + (1 / 6) * Δω ^ 2 * |τ| ^ 3
    have hitem : ∀ k l : Fin N, |K_exact k l - K_mid k l| ≤ B := fun k l ↦ by
      refine (threeBody_kernel_approx_le τ (ω k) (ω l) (θ j) (θ k) (θ l)).trans ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hΔω l k) (by positivity)) (sq_nonneg τ))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hΔω l k) 2)
            (by positivity)) (by positivity))
    calc
      (ε ^ 2 / (N : ℝ) ^ 2) *
          |∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k, (K_exact k l - K_mid k l)| ≤
        (ε ^ 2 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * B) :=
        mul_le_mul_of_nonneg_left
          (abs_double_sum_erase_le j _ B (by positivity) hitem) (by positivity)
      _ = ε ^ 2 * B := by field_simp [hN_ne]
  have hE3 : |R_mid_full - R_mf_full| ≤ ε ^ 2 * Δω * τ ^ 2 := by
    have hfactor : R_mid_full - R_mf_full =
        (ε ^ 2 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ l : Fin N, (K_mid k l - K_mf k l) := by
      dsimp [R_mid_full, R_mf_full]; rw [← mul_sub]; congr 1
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_sub_distrib]
    rw [hfactor, abs_mul, abs_div, abs_sq, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
    have hitem : ∀ k l : Fin N, |K_mid k l - K_mf k l| ≤ Δω * τ ^ 2 := fun k l ↦ by
      dsimp [K_mid, K_mf]; rw [← mul_sub, abs_mul]
      have hdiff1 :
          |(θ l - θ j - (ω k + ω l) * τ) - (θ l - θ j - (ω j + ω l) * τ)| = |ω j - ω k| * |τ| := by
        have : (θ l - θ j - (ω k + ω l) * τ) - (θ l - θ j - (ω j + ω l) * τ) = (ω j - ω k) * τ := by
          ring
        rw [this, abs_mul]
      have hdiff2 :
          |(2 * θ k - θ l - θ j + (ω l - ω k) * τ) -
              (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ)| = |ω j - ω k| * |τ| := by
        have : (2 * θ k - θ l - θ j + (ω l - ω k) * τ) -
            (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ) = -((ω j - ω k) * τ) := by ring
        rw [this, abs_neg, abs_mul]
      have hsin_diff :
          |(-Real.sin (θ l - θ j - (ω k + ω l) * τ) +
              Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ)) -
            (-Real.sin (θ l - θ j - (ω j + ω l) * τ) +
              Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ))| ≤ 2 * (Δω * |τ|) := by
        set a₁ := Real.sin (θ l - θ j - (ω k + ω l) * τ) - Real.sin (θ l - θ j - (ω j + ω l) * τ)
        set a₂ := Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ) -
          Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ)
        have hrearr :
            (-Real.sin (θ l - θ j - (ω k + ω l) * τ) +
                Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ)) -
              (-Real.sin (θ l - θ j - (ω j + ω l) * τ) +
                Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ)) = -a₁ + a₂ := by
          dsimp [a₁, a₂]; ring
        rw [hrearr]
        calc
          |-a₁ + a₂| ≤ |-a₁| + |a₂| := abs_add_le (-a₁) a₂
          _ = |a₁| + |a₂| := by rw [abs_neg]
          _ ≤ |ω j - ω k| * |τ| + |ω j - ω k| * |τ| :=
            add_le_add ((Real.abs_sin_sub_sin_le _ _).trans_eq hdiff1)
              ((Real.abs_sin_sub_sin_le _ _).trans_eq hdiff2)
          _ ≤ Δω * |τ| + Δω * |τ| :=
            add_le_add (mul_le_mul_of_nonneg_right (hΔω j k) (abs_nonneg τ))
              (mul_le_mul_of_nonneg_right (hΔω j k) (abs_nonneg τ))
          _ = 2 * (Δω * |τ|) := by ring
      calc
        |τ / 2| * _ ≤ (|τ| / 2) * (2 * (Δω * |τ|)) := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left hsin_diff (by positivity)
        _ = Δω * τ ^ 2 := by have hsq : |τ| ^ 2 = τ ^ 2 := sq_abs τ; nlinarith [hsq]
    have hsum :
        |∑ k : Fin N, ∑ l : Fin N, (K_mid k l - K_mf k l)| ≤ (N : ℝ) ^ 2 * (Δω * τ ^ 2) := by
      calc
        |∑ k : Fin N, ∑ l : Fin N, (K_mid k l - K_mf k l)| ≤
            ∑ k : Fin N, |∑ l : Fin N, (K_mid k l - K_mf k l)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin N, ∑ l : Fin N, |K_mid k l - K_mf k l| :=
          Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, ∑ _l : Fin N, (Δω * τ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hitem k l
        _ = (N : ℝ) ^ 2 * (Δω * τ ^ 2) := by simp [sq]; ring
    calc
      (ε ^ 2 / (N : ℝ) ^ 2) * |∑ k : Fin N, ∑ l : Fin N, (K_mid k l - K_mf k l)| ≤
          (ε ^ 2 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * (Δω * τ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε ^ 2 * Δω * τ ^ 2 := by field_simp [hN_ne]
  have hmid_eq :
      (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) *
          ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
            (-Real.sin (θ l - θ j - (ω k + ω l) * τ) +
              Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ)) = R_mid_off := by
    dsimp [R_mid_off, K_mid]; simp_rw [← Finset.mul_sum]; ring
  have hmid_full_eq :
      (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) *
          ∑ k : Fin N, ∑ l : Fin N,
            (-Real.sin (θ l - θ j - (ω k + ω l) * τ) +
              Real.sin (2 * θ k - θ l - θ j + (ω l - ω k) * τ)) = R_mid_full := by
    dsimp [R_mid_full, K_mid]; simp_rw [← Finset.mul_sum]; ring
  have hmf_full_eq :
      (ε ^ 2 * τ / (2 * (N : ℝ) ^ 2)) *
          ∑ k : Fin N, ∑ l : Fin N,
            (-Real.sin (θ l - θ j - (ω j + ω l) * τ) +
              Real.sin (2 * θ k - θ l - θ j + (ω j - 2 * ω k + ω l) * τ)) = R_mf_full := by
    dsimp [R_mf_full, K_mf]; simp_rw [← Finset.mul_sum]; ring
  have hE2 : |(P_full + R_mid_full) - (P_off + R_mid_off)| ≤
      (2 * |ε|) / (N : ℝ) + (3 * ε ^ 2 * |τ|) / (N : ℝ) := by
    have h := meanFieldApprox_self_term_bound hN ω ε τ θ j
    rwa [hmid_full_eq, hmid_eq] at h
  have hdecomp :
      secondOrderKuramotoRHS N ω ε τ θ j - meanFieldApproxRHS N ω ε τ θ j =
        (R_exact - R_mid_off) - ((P_full + R_mid_full) - (P_off + R_mid_off)) +
          (R_mid_full - R_mf_full) := by
    rw [secondOrderKuramotoRHS_def, meanFieldApproxRHS_eq_double_sum hN, hmf_full_eq]
    dsimp [P_full, P_off, R_exact, K_exact]; ring
  rw [hdecomp]
  have htri1 := abs_add_le
    ((R_exact - R_mid_off) - ((P_full + R_mid_full) - (P_off + R_mid_off))) (R_mid_full - R_mf_full)
  have htri2 := abs_sub_le (R_exact - R_mid_off) 0 ((P_full + R_mid_full) - (P_off + R_mid_off))
  simp only [sub_zero, zero_sub, abs_neg] at htri2
  linarith

/-- Identical-oscillator corollary: when `ω = fun _ ↦ ω₀`, the frequency-spread error vanishes
identically, leaving only the `O(1/N)` diagonal self-coupling bound `2|ε|/N + 3ε²|τ|/N`. -/
theorem meanFieldApprox_const_freq_error {N : ℕ} (hN : 0 < N) (ω₀ ε τ : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    |secondOrderKuramotoRHS N (fun _ ↦ ω₀) ε τ θ j -
        meanFieldApproxRHS N (fun _ ↦ ω₀) ε τ θ j| ≤
      (2 * |ε|) / (N : ℝ) + (3 * ε ^ 2 * |τ|) / (N : ℝ) := by
  have h := meanFieldApprox_error_bound hN (fun _ ↦ ω₀) ε τ 0 (fun _ _ ↦ by simp) θ j
  simpa using h

end

end Papers.arxiv_2512_16193
