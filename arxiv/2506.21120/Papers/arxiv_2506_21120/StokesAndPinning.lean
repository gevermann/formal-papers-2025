module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.SingulantRegimes
public import Papers.arxiv_2506_21120.PrefactorAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stokes Switching, Exponential Tails, and Soliton Site Selection

This module formalizes the Stokes-line geometry (Fig. 2), Stokes-switching local trigonometric
expansion, exponentially small oscillatory remainder, far-field prefactor ratio, and
site-selection / regime-existence criteria of Sections 3.2–3.4 and Appendix A of Lustri,
Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `singulantChi`, `OnStokesLine`, `stokesLine_chi1_iff`, `stokesLine_chi1_false_iff`,
  `stokesLine_chi2_regime1_iff`, `stokesLine_chi2_regime2_iff`,
  `not_onStokesLine_chi2_regime2_ofReal`, `printed_stokesLine_condition_singleton`:
  Stokes-line characterization `Im χ = 0 ∧ Re χ ≥ 0` across `χ₁` (all `μ > -1/4`) and `χ₂`
  (Regimes 1 and 2, Fig. 2), and refutation of the printed condition `Im χ = 0 ∧ Re χ = 0`.
- `stokesTrigF1`, `stokesTrigF2`, `stokesTrigCombo`: local Stokes-layer trigonometric functions
  `f₁(θ) = cos(2π e^{-iθ}) - 1` and `f₂(θ) = cos(4π e^{-iθ}) - 1` (Appendix A, line 779).
- `tendsto_stokesTrigCombo_div_one_sub_exp_mul`, `stokesTrig_unweighted_ne_at_mu_ne_one`:
  local limit `(f₁(θ) + μ f₂(θ)) / ((1 - e^{-2iθ}) θ) → -i π² (1 + 4 μ)` and refutation of the
  unweighted `f₁(θ) + f₂(θ)` expression for `μ ≠ 1` (Appendix A, lines 777–781).
- `qExp`, `qExpFarField`, `tendsto_qExp_amplitude_ratio`,
  `qExp_eq_amplitude_ratio_mul_qExpFarField`, `qExpFarField_discrete_of_neg_imag`:
  exponentially small remainder switching across the Stokes line, far-field amplitude ratio
  `→ 1` as `z̃ → +∞`, and discrete lattice form (`\eqref{e:remainder}`–`\eqref{e:remainder1}`).
- `site_selection_iff`: proof that for `μ > -1 / 4`, the exponentially growing tail cancels
  on all lattice sites `n ∈ ℤ` for `n₀ ∈ [0, 1)` if and only if `n₀ = 0` (on-site) or
  `n₀ = 1 / 2` (inter-site) (line 406).
- `regime1_no_standing_wave_pinning`, `regime1_chi2_oscillations_uneliminated`: proof that in
  Regime 1 (`μ < -1 / 4`), where `0 < |Im(χ'_{2,±})| < π`, neither on-site nor inter-site pinning
  eliminates the `χ₂` oscillatory tail (lines 409–410).

## Source correspondence

- `Main_ArXiv.tex`, Sections 3.2–3.4 (`\eqref{e:remainder}`–
  `\eqref{e:remainder1}`, lines 347–411, Fig. 2) and Appendix A (`\eqref{e:remainder4}`,
  lines 764–787).

## Formalization notes

- In `Main_ArXiv.tex` line 363, the Stokes-line condition is printed as
  `Im(χ) = 0` and `Re(χ) = 0` rather than `Im(χ) = 0` and `Re(χ) ≥ 0`;
  `printed_stokesLine_condition_singleton` proves that `Im(χ) = 0 ∧ Re(χ) = 0` holds only at
  the single singularity point `z = z_s`.
- In `Main_ArXiv.tex` line 387 (Fig. 2 caption), panels (b)–(c) are described as Regimes 2 and 3
  whereas line 365 and the subfloat labels specify Regimes 1 and 2; moreover Fig. 2b draws
  singularities on the imaginary axis despite `z_{s,1} = β_ℂ π i / 2 ∈ ℝ_{<0}` for `μ < -1/4`
  (`stokesLine_chi2_regime1_iff`).
- In `Main_ArXiv.tex` lines 777 and 781, the Stokes-layer trigonometric combination is written
  as `f₁(θ) + f₂(θ)` without the weight `μ` on `f₂(θ)`; `stokesTrig_unweighted_ne_at_mu_ne_one`
  proves this gives `-5 i π²` rather than `-i π² (1 + 4 μ)` for `μ ≠ 1`.
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- First local Stokes-layer trigonometric factor `f₁(θ) = cos(2π e^{-iθ}) - 1` (line 779). -/
noncomputable def stokesTrigF1 (θ : ℂ) : ℂ :=
  Complex.cos (2 * (Real.pi : ℂ) * Complex.exp (-Complex.I * θ)) - 1

/-- Second local Stokes-layer trigonometric factor `f₂(θ) = cos(4π e^{-iθ}) - 1` (line 779). -/
noncomputable def stokesTrigF2 (θ : ℂ) : ℂ :=
  Complex.cos (4 * (Real.pi : ℂ) * Complex.exp (-Complex.I * θ)) - 1

/-- Weighted combination `f₁(θ) + μ f₂(θ)` entering the Stokes-switching remainder ODE
(lines 777–781). -/
noncomputable def stokesTrigCombo (μ : ℝ) (θ : ℂ) : ℂ :=
  stokesTrigF1 θ + (μ : ℂ) * stokesTrigF2 θ

/-- Exponentially small remainder `q_exp` switching on across the Stokes line `z̃ = 0`
(`\eqref{e:remainder}`, line 353). -/
noncomputable def qExp (μ ε : ℝ) (U : ℝ → ℂ) (zt : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) / (ε : ℂ) ^ 4) * U zt *
    Complex.exp (-((beta μ : ℂ) * (Real.pi : ℂ) ^ 2 / (ε : ℂ))) *
    Complex.sin (2 * (Real.pi : ℂ) * (zt : ℂ) / (ε : ℂ))

/-- Far-field asymptotic form of `q_exp` as `z̃ → +∞` (`\eqref{e:remainder0}`, line 400). -/
noncomputable def qExpFarField (μ ε : ℝ) (Λ : ℂ) (zt : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) / (ε : ℂ) ^ 4) *
    ((5 * (beta μ : ℂ) ^ 3 * Λ) / (4 * Complex.I)) *
    Complex.exp ((zt : ℂ) / (beta μ : ℂ)) *
    Complex.exp (-((beta μ : ℂ) * (Real.pi : ℂ) ^ 2 / (ε : ℂ))) *
    Complex.sin (2 * (Real.pi : ℂ) * (zt : ℂ) / (ε : ℂ))

/-- Linearized singulant `χ(z) = χ' (z - z_s)` emerging from a singularity `z_s`. -/
noncomputable def singulantChi (cPrime zs z : ℂ) : ℂ :=
  cPrime * (z - zs)

/-- Dingle Stokes-line condition `Im(χ) = 0 ∧ Re(χ) ≥ 0` (corrected from line 363). -/
def OnStokesLine (χ : ℂ) : Prop :=
  χ.im = 0 ∧ 0 ≤ χ.re

theorem stokesTrigF1_def (θ : ℂ) :
    stokesTrigF1 θ = Complex.cos (2 * (Real.pi : ℂ) * Complex.exp (-Complex.I * θ)) - 1 := by
  rfl

theorem stokesTrigF2_def (θ : ℂ) :
    stokesTrigF2 θ = Complex.cos (4 * (Real.pi : ℂ) * Complex.exp (-Complex.I * θ)) - 1 := by
  rfl

theorem stokesTrigCombo_def (μ : ℝ) (θ : ℂ) :
    stokesTrigCombo μ θ = stokesTrigF1 θ + (μ : ℂ) * stokesTrigF2 θ := by
  rfl

theorem qExp_def (μ ε : ℝ) (U : ℝ → ℂ) (zt : ℝ) :
    qExp μ ε U zt = (2 * (Real.pi : ℂ) / (ε : ℂ) ^ 4) * U zt *
      Complex.exp (-((beta μ : ℂ) * (Real.pi : ℂ) ^ 2 / (ε : ℂ))) *
      Complex.sin (2 * (Real.pi : ℂ) * (zt : ℂ) / (ε : ℂ)) := by
  rfl

theorem qExpFarField_def (μ ε : ℝ) (Λ : ℂ) (zt : ℝ) :
    qExpFarField μ ε Λ zt = (2 * (Real.pi : ℂ) / (ε : ℂ) ^ 4) *
      ((5 * (beta μ : ℂ) ^ 3 * Λ) / (4 * Complex.I)) *
      Complex.exp ((zt : ℂ) / (beta μ : ℂ)) *
      Complex.exp (-((beta μ : ℂ) * (Real.pi : ℂ) ^ 2 / (ε : ℂ))) *
      Complex.sin (2 * (Real.pi : ℂ) * (zt : ℂ) / (ε : ℂ)) := by
  rfl

theorem singulantChi_def (cPrime zs z : ℂ) :
    singulantChi cPrime zs z = cPrime * (z - zs) := by
  rfl

theorem onStokesLine_def (χ : ℂ) :
    OnStokesLine χ = (χ.im = 0 ∧ 0 ≤ χ.re) := by
  rfl

@[simp]
theorem stokesTrigF1_zero : stokesTrigF1 0 = 0 := by
  simp [stokesTrigF1_def, Complex.cos_two_pi]

@[simp]
theorem stokesTrigF2_zero : stokesTrigF2 0 = 0 := by
  rw [stokesTrigF2_def]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  have h4 : (4 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) + 2 * (Real.pi : ℂ) := by ring
  rw [h4, Complex.cos_add_two_pi, Complex.cos_two_pi, sub_self]

@[simp]
theorem stokesTrigCombo_zero (μ : ℝ) : stokesTrigCombo μ 0 = 0 := by
  simp [stokesTrigCombo_def]

private lemma complex_cos_sub_one_isBigO :
    (fun u : ℂ ↦ Complex.cos u - (1 - u ^ 2 / 2)) =O[nhds 0] fun u : ℂ ↦ u ^ 4 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with u hu
  rw [mem_closedBall_zero_iff] at hu
  have hb1 := Complex.exp_bound (x := Complex.I * u) (by simpa using hu) (n := 4) (by norm_num)
  have hb2 := Complex.exp_bound (x := -(Complex.I * u)) (by simpa using hu) (n := 4) (by norm_num)
  have hsplit : Complex.cos u - (1 - u ^ 2 / 2) =
      (1 / 2 : ℂ) *
        ((Complex.exp (Complex.I * u) -
            ∑ m ∈ Finset.range 4, (Complex.I * u) ^ m / (m.factorial : ℂ)) +
          (Complex.exp (-(Complex.I * u)) -
            ∑ m ∈ Finset.range 4, (-(Complex.I * u)) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.cos]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
    rw [neg_sq, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, mul_pow, mul_pow, hI2, hI3]
    norm_num [Nat.factorial]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, norm_pow, one_mul]
  have hadd := norm_add_le
    (Complex.exp (Complex.I * u) - ∑ m ∈ Finset.range 4, (Complex.I * u) ^ m / (m.factorial : ℂ))
    (Complex.exp (-(Complex.I * u)) -
      ∑ m ∈ Finset.range 4, (-(Complex.I * u)) ^ m / (m.factorial : ℂ))
  have hb1' : ‖Complex.exp (Complex.I * u) -
      ∑ m ∈ Finset.range 4, (Complex.I * u) ^ m / (m.factorial : ℂ)‖ ≤
      ‖u‖ ^ 4 * (5 / 96 : ℝ) := by
    norm_num [Nat.factorial] at hb1; simpa [norm_mul, Complex.norm_I] using hb1
  have hb2' : ‖Complex.exp (-(Complex.I * u)) -
      ∑ m ∈ Finset.range 4, (-(Complex.I * u)) ^ m / (m.factorial : ℂ)‖ ≤
      ‖u‖ ^ 4 * (5 / 96 : ℝ) := by
    norm_num [Nat.factorial] at hb2; simpa [norm_mul, Complex.norm_I] using hb2
  have hnonneg : 0 ≤ ‖u‖ ^ 4 := pow_nonneg (norm_nonneg u) 4
  linarith

private lemma complex_exp_neg_I_sub_one_isBigO :
    (fun θ : ℂ ↦ Complex.exp (-Complex.I * θ) - 1 - (-Complex.I * θ)) =O[nhds 0]
      fun θ : ℂ ↦ θ ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with θ hθ
  rw [mem_closedBall_zero_iff] at hθ
  have hb := Complex.exp_bound (x := -Complex.I * θ) (by simpa using hθ) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
  norm_num [Nat.factorial] at hb
  have hb' : ‖Complex.exp (-Complex.I * θ) - 1 - (-Complex.I * θ)‖ ≤ ‖θ‖ ^ 2 * (3 / 4 : ℝ) := by
    rw [show Complex.exp (-Complex.I * θ) - 1 - (-Complex.I * θ) =
        Complex.exp (-Complex.I * θ) - (1 + -Complex.I * θ) by ring]
    simpa [norm_mul, Complex.norm_I] using hb
  rw [norm_pow]
  linarith [sq_nonneg ‖θ‖]

private lemma cos_two_pi_k_mul_exp_div_sq (k : ℤ) :
    Tendsto (fun θ : ℂ ↦ (Complex.cos (2 * (k : ℂ) * (Real.pi : ℂ) *
        Complex.exp (-Complex.I * θ)) - 1) / θ ^ 2)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (2 * (k : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2)) := by
  let c : ℂ := 2 * (k : ℂ) * (Real.pi : ℂ)
  let u : ℂ → ℂ := fun θ ↦ c * (Complex.exp (-Complex.I * θ) - 1)
  have hcos_eq : ∀ θ : ℂ,
      Complex.cos (2 * (k : ℂ) * (Real.pi : ℂ) * Complex.exp (-Complex.I * θ)) =
        Complex.cos (u θ) := fun θ ↦ by
    have hex : 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.exp (-Complex.I * θ) =
        u θ + (k : ℂ) * (2 * (Real.pi : ℂ)) := by dsimp [u, c]; ring
    rw [hex, Complex.cos_add_int_mul_two_pi]
  have hu_tendsto : Tendsto u (nhds 0) (nhds 0) := by
    have hc : ContinuousAt u 0 :=
      continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).cexp.sub continuousAt_const)
    simpa [u] using hc.tendsto
  have hu_div : Tendsto (fun θ : ℂ ↦ u θ / θ) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (-c * Complex.I)) := by
    have hderiv : HasDerivAt u (-c * Complex.I) 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ -Complex.I * z) (-Complex.I) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-Complex.I)
      convert ((h1.cexp.sub_const 1).const_mul c) using 1
      simp
    convert hasDerivAt_iff_tendsto_slope.mp hderiv using 1
    ext θ; simp [slope_def_field, u]
  have hu_sq_div : Tendsto (fun θ : ℂ ↦ (-(u θ ^ 2) / 2) / θ ^ 2)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (-((-c * Complex.I) ^ 2) / 2)) := by
    convert ((hu_div.pow 2).neg.div_const (2 : ℂ)) using 1
    ext θ; ring
  have hu_bigO : u =O[nhds 0] fun θ : ℂ ↦ θ := by
    have hsq : (fun θ : ℂ ↦ θ ^ 2) =O[nhds 0] fun θ : ℂ ↦ θ := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with θ hθ
      rw [mem_closedBall_zero_iff] at hθ
      rw [norm_pow, sq, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg θ) hθ
    have hlin : (fun θ : ℂ ↦ -Complex.I * θ) =O[nhds 0] fun θ : ℂ ↦ θ :=
      (Asymptotics.isBigO_refl _ _).const_mul_left (-Complex.I)
    have h1 : (fun θ : ℂ ↦ Complex.exp (-Complex.I * θ) - 1) =O[nhds 0] fun θ : ℂ ↦ θ := by
      simpa using (complex_exp_neg_I_sub_one_isBigO.trans hsq).add hlin
    exact h1.const_mul_left c
  have hrem_pow4 : (fun θ : ℂ ↦ Complex.cos (u θ) - (1 - u θ ^ 2 / 2)) =O[nhds 0]
      fun θ : ℂ ↦ θ ^ 4 :=
    (complex_cos_sub_one_isBigO.comp_tendsto hu_tendsto).trans (hu_bigO.pow 4)
  have h42 : (fun θ : ℂ ↦ θ ^ 4) =o[nhds 0] fun θ : ℂ ↦ θ ^ 2 := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.sqrt_pos.mpr hε)] with θ hθ
    rw [mem_ball_zero_iff] at hθ
    rw [norm_pow, norm_pow, show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    have hsq : ‖θ‖ ^ 2 < ε := by
      have := mul_self_lt_mul_self (norm_nonneg θ) hθ
      rwa [← sq, Real.mul_self_sqrt hε.le] at this
    exact mul_le_mul_of_nonneg_right hsq.le (sq_nonneg _)
  have hrem_div_zero : Tendsto
      (fun θ : ℂ ↦ (Complex.cos (u θ) - (1 - u θ ^ 2 / 2)) / θ ^ 2)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) :=
    ((hrem_pow4.trans_isLittleO h42).mono
      (inf_le_left (b := Filter.principal {(0 : ℂ)}ᶜ))).tendsto_div_nhds_zero
  have hsum := hu_sq_div.add hrem_div_zero
  have hlim_val : -((-c * Complex.I) ^ 2) / 2 + 0 = 2 * (k : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 := by
    dsimp [c]; rw [mul_pow, neg_sq, Complex.I_sq]; ring
  rw [hlim_val] at hsum
  convert hsum using 1
  ext θ; rw [hcos_eq θ]; ring

/-- Second-order Taylor limit of `stokesTrigCombo μ θ / θ ^ 2` as `θ → 0`:
`(f₁(θ) + μ f₂(θ)) / θ² → 2 π² (1 + 4 μ)`. -/
theorem tendsto_stokesTrigCombo_div_sq (μ : ℝ) :
    Tendsto (fun θ : ℂ ↦ stokesTrigCombo μ θ / θ ^ 2) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (2 * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)))) := by
  have hcomb := (cos_two_pi_k_mul_exp_div_sq 1).add
    ((cos_two_pi_k_mul_exp_div_sq 2).const_mul (μ : ℂ))
  have htarget : 2 * ((1 : ℤ) : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 +
      (μ : ℂ) * (2 * ((2 : ℤ) : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) =
      2 * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)) := by norm_num; ring
  rw [htarget] at hcomb
  convert hcomb using 1
  ext θ
  simp only [stokesTrigCombo_def, stokesTrigF1_def, stokesTrigF2_def]
  push_cast; ring

/-- Appendix A Stokes-switching remainder coefficient limit (line 781):
`(f₁(θ) + μ f₂(θ)) / ((1 - e^{-2iθ}) θ) → -i π² (1 + 4 μ)` as `θ → 0`. -/
theorem tendsto_stokesTrigCombo_div_one_sub_exp_mul (μ : ℝ) :
    Tendsto
      (fun θ : ℂ ↦ stokesTrigCombo μ θ / ((1 - Complex.exp (-2 * Complex.I * θ)) * θ))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (-Complex.I * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)))) := by
  have hden_deriv :
      HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-2 * Complex.I * z)) (2 * Complex.I) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ -2 * Complex.I * z) (-2 * Complex.I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-2 * Complex.I)
    convert (h1.cexp).const_sub 1 using 1
    simp
  have hden_lim : Tendsto (fun θ : ℂ ↦ (1 - Complex.exp (-2 * Complex.I * θ)) / θ)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (2 * Complex.I)) := by
    convert hasDerivAt_iff_tendsto_slope.mp hden_deriv using 1
    ext θ; simp [slope_def_field]
  have hdiv := (tendsto_stokesTrigCombo_div_sq μ).div hden_lim
    (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have htarget : 2 * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)) / (2 * Complex.I) =
      -Complex.I * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)) := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    calc 2 * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ))
        = -2 * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)) * Complex.I ^ 2 := by
          rw [Complex.I_sq]; ring
      _ = -Complex.I * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)) * (2 * Complex.I) := by ring
  rw [← htarget]
  refine Tendsto.congr' ?_ hdiv
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hθ
  change (stokesTrigCombo μ θ / θ ^ 2) / ((1 - Complex.exp (-2 * Complex.I * θ)) / θ) =
    stokesTrigCombo μ θ / ((1 - Complex.exp (-2 * Complex.I * θ)) * θ)
  field_simp

/-- Discrete lattice evaluation of the far-field remainder `\eqref{e:remainder1}` when
`Λ = -i |Λ|` and `z̃ = ε (n - n₀)` with `ε ≠ 0` (line 404). -/
theorem qExpFarField_discrete_of_neg_imag {μ ε absΛ n0 : ℝ} (hε : ε ≠ 0) (n : ℤ) :
    qExpFarField μ ε (-Complex.I * (absΛ : ℂ)) (ε * ((n : ℝ) - n0)) =
      -((5 * (beta μ : ℂ) ^ 3 * (Real.pi : ℂ) * (absΛ : ℂ)) / (2 * (ε : ℂ) ^ 4)) *
        Complex.exp ((ε : ℂ) * ((n : ℂ) - (n0 : ℂ)) / (beta μ : ℂ)) *
        Complex.exp (-((beta μ : ℂ) * (Real.pi : ℂ) ^ 2 / (ε : ℂ))) *
        Complex.sin (2 * (Real.pi : ℂ) * ((n : ℂ) - (n0 : ℂ))) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  simp only [qExpFarField_def, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_intCast]
  rw [show 2 * (Real.pi : ℂ) * ((ε : ℂ) * ((n : ℂ) - (n0 : ℂ))) / (ε : ℂ) =
      2 * (Real.pi : ℂ) * ((n : ℂ) - (n0 : ℂ)) by field_simp]
  have hpref : (2 * (Real.pi : ℂ) / (ε : ℂ) ^ 4) *
      ((5 * (beta μ : ℂ) ^ 3 * (-Complex.I * (absΛ : ℂ))) / (4 * Complex.I)) =
      -((5 * (beta μ : ℂ) ^ 3 * (Real.pi : ℂ) * (absΛ : ℂ)) / (2 * (ε : ℂ) ^ 4)) := by
    field_simp; ring
  rw [hpref]

/-- Site selection theorem for `μ > -1 / 4` (Section 3.4, line 406): among shifts `n₀ ∈ [0, 1)`,
the oscillatory factor `sin(2π(n - n₀))` vanishes for all lattice sites `n ∈ ℤ` if and only if
`n₀ = 0` (on-site pinning) or `n₀ = 1 / 2` (inter-site pinning). -/
theorem site_selection_iff {n0 : ℝ} (hn0 : n0 ∈ Set.Ico (0 : ℝ) 1) :
    (∀ n : ℤ, Real.sin (2 * Real.pi * ((n : ℝ) - n0)) = 0) ↔
      n0 = 0 ∨ n0 = 1 / 2 := by
  constructor
  · intro hall
    have h0 := hall 0
    simp only [Int.cast_zero, zero_sub, mul_neg, Real.sin_neg, neg_eq_zero] at h0
    rcases Real.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
    have h2n0 : 2 * n0 = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_ge : (0 : ℤ) ≤ k := by exact_mod_cast (by linarith [hn0.1] : (0 : ℝ) ≤ (k : ℝ))
    have hk_lt : k < 2 := by exact_mod_cast (by linarith [hn0.2] : (k : ℝ) < 2)
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left; simp only [Int.cast_zero] at h2n0; linarith
    · right; simp only [Int.cast_one] at h2n0; linarith
  · rintro (rfl | rfl) n
    · rw [sub_zero, Real.sin_eq_zero_iff]
      exact ⟨2 * n, by push_cast; ring⟩
    · rw [Real.sin_eq_zero_iff]
      exact ⟨2 * n - 1, by push_cast; ring⟩

/-- Non-existence of localized standing waves in Regime 1 (`μ < -1 / 4`, lines 409–410):
when `0 < ω < π`, neither on-site (`n₀ = 0`) nor inter-site (`n₀ = 1 / 2`) pinning eliminates
the oscillatory tail `sin(ω (n - n₀))` across all lattice sites `n ∈ ℤ`. -/
theorem regime1_no_standing_wave_pinning {ω n0 : ℝ} (hω0 : 0 < ω) (hωπ : ω < Real.pi)
    (hn0 : n0 = 0 ∨ n0 = 1 / 2) :
    ¬ ∀ n : ℤ, Real.sin (ω * ((n : ℝ) - n0)) = 0 := by
  intro hall
  have h1 := hall 1
  simp only [Int.cast_one] at h1
  rcases hn0 with rfl | rfl
  · simp only [sub_zero, mul_one] at h1
    exact (Real.sin_pos_of_pos_of_lt_pi hω0 hωπ).ne' h1
  · rw [show ω * (1 - (1 / 2 : ℝ)) = ω / 2 by ring] at h1
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' h1

private lemma stokesLine_pureImag_iff {ω : ℝ} (hω : ω ≠ 0) (zs z : ℂ) :
    OnStokesLine (singulantChi ((ω : ℂ) * Complex.I) zs z) ↔
      z.re = zs.re ∧ 0 ≤ -(ω * (z.im - zs.im)) := by
  rw [onStokesLine_def, singulantChi_def]
  have hre : ((ω : ℂ) * Complex.I * (z - zs)).re = -(ω * (z.im - zs.im)) := by simp
  have him : ((ω : ℂ) * Complex.I * (z - zs)).im = ω * (z.re - zs.re) := by simp
  rw [hre, him]
  constructor
  · rintro ⟨him0, hre0⟩
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp him0).resolve_left hω), hre0⟩
  · rintro ⟨hzre, hre0⟩
    exact ⟨by rw [hzre, sub_self, mul_zero], hre0⟩

/-- Stokes line associated with `χ₁,+` (`χ'_{1,+} = 2π i`) from `z_{s,+} = i β π / 2` when
`-1 / 4 < μ`: vertical downward ray along `Re z̃ = 0` (`Im z̃ ≤ β π / 2`, Fig. 2a). -/
theorem stokesLine_chi1_iff {μ : ℝ} (hμ : -1 / 4 < μ) (z : ℂ) :
    OnStokesLine (singulantChi (chi1Prime true) (singularityPoint μ 0 true 0) z) ↔
      z.re = 0 ∧ z.im ≤ beta μ * Real.pi / 2 := by
  have : 0 < beta μ := beta_pos hμ
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  rw [show chi1Prime true = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
      rw [chi1Prime_true]; push_cast; ring,
    stokesLine_pureImag_iff h2pi_pos.ne']
  have hre0 : (singularityPoint μ 0 true 0).re = 0 := by simp [singularityPoint_def]
  have him0 : (singularityPoint μ 0 true 0).im = beta μ * Real.pi / 2 := by
    simp only [singularityPoint_def, Complex.ofReal_zero, ↓reduceIte, one_mul, Int.cast_zero,
      zero_mul, add_zero, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.div_ofNat_im,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, Complex.div_ofNat_re,
      Complex.mul_re, sub_self, zero_div]
    ring
  rw [hre0, him0]
  constructor
  · rintro ⟨hzre, hnn⟩
    have hmul : 0 ≤ (beta μ * Real.pi / 2 - z.im) * (2 * Real.pi) := by linarith
    exact ⟨hzre, by linarith [nonneg_of_mul_nonneg_left hmul h2pi_pos]⟩
  · rintro ⟨hzre, hzim⟩
    exact ⟨hzre, by nlinarith⟩

/-- Stokes line associated with `χ₁,-` (`χ'_{1,-} = -2π i`) from `z_{s,-} = -i β π / 2` when
`-1 / 4 < μ`: vertical upward ray along `Re z̃ = 0` (`-β π / 2 ≤ Im z̃`, Fig. 2a). -/
theorem stokesLine_chi1_false_iff {μ : ℝ} (hμ : -1 / 4 < μ) (z : ℂ) :
    OnStokesLine (singulantChi (chi1Prime false) (singularityPoint μ 0 false 0) z) ↔
      z.re = 0 ∧ -(beta μ * Real.pi / 2) ≤ z.im := by
  have : 0 < beta μ := beta_pos hμ
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  rw [show chi1Prime false = ((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I by
      rw [chi1Prime_false]; push_cast; ring,
    stokesLine_pureImag_iff (neg_ne_zero.mpr h2pi_pos.ne')]
  have hre0 : (singularityPoint μ 0 false 0).re = 0 := by simp [singularityPoint_def]
  have him0 : (singularityPoint μ 0 false 0).im = -(beta μ * Real.pi / 2) := by
    simp only [singularityPoint_def, Complex.ofReal_zero, Bool.false_eq_true, ↓reduceIte, neg_mul,
      one_mul, Int.cast_zero, zero_mul, add_zero, zero_add, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.div_ofNat_im, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.div_ofNat_re, Complex.mul_re, sub_self, zero_div, neg_inj]
    ring
  rw [hre0, him0]
  constructor
  · rintro ⟨hzre, hnn⟩
    have hmul : 0 ≤ (z.im + beta μ * Real.pi / 2) * (2 * Real.pi) := by linarith
    exact ⟨hzre, by linarith [nonneg_of_mul_nonneg_left hmul h2pi_pos]⟩
  · rintro ⟨hzre, hzim⟩
    exact ⟨hzre, by nlinarith⟩

private lemma betaC_of_lt {μ : ℝ} (hμ : μ < -1 / 4) :
    betaC μ = Complex.I * (Real.sqrt (-(1 + 4 * μ)) : ℂ) := by
  have hneg : 0 < -(1 + 4 * μ) := by linarith
  have hne : 1 + 4 * (μ : ℂ) ≠ 0 := by
    have : ((1 + 4 * μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast at this ⊢; exact this
  have harg : (1 + 4 * (μ : ℂ)).arg = Real.pi := by
    rw [Complex.arg_eq_pi_iff]; exact ⟨by simp; linarith, by simp⟩
  have hnorm : ‖1 + 4 * (μ : ℂ)‖ = -(1 + 4 * μ) := by
    rw [show 1 + 4 * (μ : ℂ) = ((1 + 4 * μ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]
  rw [betaC_def, Complex.sqrt, Complex.cpow_def_of_ne_zero hne, Complex.log, hnorm, harg,
    add_mul, Complex.exp_add]
  have hexp_re : Complex.exp ((Real.log (-(1 + 4 * μ)) : ℂ) * (2⁻¹ : ℂ)) =
      (Real.sqrt (-(1 + 4 * μ)) : ℂ) := by
    rw [show (Real.log (-(1 + 4 * μ)) : ℂ) * (2⁻¹ : ℂ) =
        ((Real.log (-(1 + 4 * μ)) * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hneg, ← Real.sqrt_eq_rpow]
  have hexp_im : Complex.exp ((Real.pi : ℂ) * Complex.I * (2⁻¹ : ℂ)) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I * (2⁻¹ : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two,
      ← Complex.ofReal_sin, Real.sin_pi_div_two]
    simp
  rw [hexp_re, hexp_im, mul_comm]

/-- In Regime 1 (`μ < -1 / 4`), `z_{s,1} = β_ℂ π i / 2` is real and negative, and the `χ₂`
Stokes line is a vertical ray crossing `ℝ` at `z_{s,1}` (Fig. 2b). -/
theorem stokesLine_chi2_regime1_iff {μ : ℝ} (hμ : μ < -1 / 4) (sgn : Bool) (z : ℂ) :
    let zs1 : ℂ := betaC μ * ((Real.pi : ℂ) * Complex.I / 2)
    zs1.im = 0 ∧
      zs1.re = -(Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2) ∧
      zs1.re < 0 ∧
      (OnStokesLine (singulantChi (chi2Prime μ sgn) zs1 z) ↔
        z.re = zs1.re ∧ 0 ≤ -((chi2Prime μ sgn).im * z.im)) := by
  intro zs1
  have hs_pos : 0 < Real.sqrt (-(1 + 4 * μ)) := Real.sqrt_pos.mpr (by linarith)
  have hzs1 : zs1 = ((-(Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2) : ℝ) : ℂ) := by
    dsimp [zs1]; rw [betaC_of_lt hμ]
    calc Complex.I * (Real.sqrt (-(1 + 4 * μ)) : ℂ) * ((Real.pi : ℂ) * Complex.I / 2)
        = Complex.I ^ 2 * ((Real.sqrt (-(1 + 4 * μ)) : ℂ) * (Real.pi : ℂ) / 2) := by ring
      _ = ((-(Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2) : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
  have hzs1_im : zs1.im = 0 := by rw [hzs1, Complex.ofReal_im]
  have hzs1_re : zs1.re = -(Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2) := by
    rw [hzs1, Complex.ofReal_re]
  refine ⟨hzs1_im, hzs1_re, by rw [hzs1_re]; linarith [mul_pos hs_pos Real.pi_pos], ?_⟩
  have hreg := chi2Prime_regime1 hμ sgn
  have hchi2 : chi2Prime μ sgn = ((chi2Prime μ sgn).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hreg.1]
  conv_lhs => rw [hchi2, stokesLine_pureImag_iff (abs_pos.mp hreg.2.1), hzs1_im, sub_zero]

/-- Explicit refutation of drawing the Regime-1 (`μ < -1 / 4`) leading singularities on the
imaginary axis `Re(z̃) = 0` in `Fig2b.pdf`: `z_{s,±} = ± β_ℂ π i / 2` satisfy `Im(z_{s,±}) = 0`
and `Re(z_{s,±}) ≠ 0` (lying symmetrically on the real axis, witnessed at `μ = -1 / 2`). -/
theorem fig2b_regime1_singularity_not_on_imag_axis {μ : ℝ} (hμ : μ < -1 / 4) (sgn : Bool) :
    let zs : ℂ := (if sgn then 1 else -1) * betaC μ * ((Real.pi : ℂ) * Complex.I / 2)
    zs.im = 0 ∧ zs.re ≠ 0 := by
  intro zs
  have hs_pos : 0 < Real.sqrt (-(1 + 4 * μ)) := Real.sqrt_pos.mpr (by linarith)
  have hbeta := betaC_of_lt hμ
  cases sgn
  · have hzs : zs = ((Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2 : ℝ) : ℂ) := by
      dsimp [zs]
      rw [hbeta]
      calc (-1 : ℂ) * (Complex.I * (Real.sqrt (-(1 + 4 * μ)) : ℂ)) *
            ((Real.pi : ℂ) * Complex.I / 2)
          = -(Complex.I ^ 2) * ((Real.sqrt (-(1 + 4 * μ)) : ℂ) * (Real.pi : ℂ) / 2) := by ring
        _ = ((Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
    rw [hzs, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, (by positivity [hs_pos, Real.pi_pos] : Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2 ≠ 0)⟩
  · have hzs : zs = ((-(Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2) : ℝ) : ℂ) := by
      dsimp [zs]
      rw [hbeta]
      calc (1 : ℂ) * (Complex.I * (Real.sqrt (-(1 + 4 * μ)) : ℂ)) *
            ((Real.pi : ℂ) * Complex.I / 2)
          = Complex.I ^ 2 * ((Real.sqrt (-(1 + 4 * μ)) : ℂ) * (Real.pi : ℂ) / 2) := by ring
        _ = ((-(Real.sqrt (-(1 + 4 * μ)) * Real.pi / 2) : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
    rw [hzs, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, neg_ne_zero.mpr (by positivity [hs_pos, Real.pi_pos])⟩

/-- In Regime 2 (`-1 / 4 < μ < 0`), the `χ₂` Stokes line emerging from `z_{s,+} = i β π / 2` is
horizontal at `Im z̃ = β π / 2 ≠ 0` (Fig. 2c). -/
theorem stokesLine_chi2_regime2_iff {μ : ℝ} (hμ_low : -1 / 4 < μ) (hμ_high : μ < 0)
    (sgn : Bool) (z : ℂ) :
    OnStokesLine (singulantChi (chi2Prime μ sgn) (singularityPoint μ 0 true 0) z) ↔
      z.im = beta μ * Real.pi / 2 ∧ 0 ≤ (chi2Prime μ sgn).re * z.re := by
  have hreg := chi2Prime_regime2 hμ_low hμ_high sgn
  have hzs_re : (singularityPoint μ 0 true 0).re = 0 := by simp [singularityPoint_def]
  have hzs_im : (singularityPoint μ 0 true 0).im = beta μ * Real.pi / 2 := by
    simp only [singularityPoint_def, Complex.ofReal_zero, ↓reduceIte, one_mul, Int.cast_zero,
      zero_mul, add_zero, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.div_ofNat_im,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, Complex.div_ofNat_re,
      Complex.mul_re, sub_self, zero_div]
    ring
  rw [onStokesLine_def, singulantChi_def,
    show (chi2Prime μ sgn * (z - singularityPoint μ 0 true 0)).re =
      (chi2Prime μ sgn).re * z.re by rw [Complex.mul_re, hreg.1, Complex.sub_re, hzs_re]; ring,
    show (chi2Prime μ sgn * (z - singularityPoint μ 0 true 0)).im =
      (chi2Prime μ sgn).re * (z.im - beta μ * Real.pi / 2) by
      rw [Complex.mul_im, hreg.1, Complex.sub_im, hzs_im]; ring]
  constructor
  · rintro ⟨him, hre⟩
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_left hreg.2), hre⟩
  · rintro ⟨hzim, hre⟩
    exact ⟨by rw [hzim, sub_self, mul_zero], hre⟩

/-- In Regime 2 (`-1 / 4 < μ < 0`), no point on the real axis lies on the `χ₂` Stokes line
emerging from `z_{s,+} = i β π / 2` (Fig. 2c). -/
theorem not_onStokesLine_chi2_regime2_ofReal {μ : ℝ} (hμ_low : -1 / 4 < μ) (hμ_high : μ < 0)
    (sgn : Bool) (x : ℝ) :
    ¬ OnStokesLine (singulantChi (chi2Prime μ sgn) (singularityPoint μ 0 true 0) (x : ℂ)) := by
  rw [stokesLine_chi2_regime2_iff hμ_low hμ_high sgn]
  rintro ⟨him, _⟩
  simp only [Complex.ofReal_im] at him
  have hpos : 0 < beta μ * Real.pi / 2 := by
    have hb := beta_pos hμ_low
    positivity [Real.pi_pos]
  linarith

/-- Refutation of the printed Stokes-line condition `Im(χ) = 0 ∧ Re(χ) = 0` (`Main_ArXiv.tex`
line 363): for `χ' ≠ 0`, `Im(χ) = 0 ∧ Re(χ) = 0` holds if and only if `z = z_s`. -/
theorem printed_stokesLine_condition_singleton {cPrime zs z : ℂ} (hc : cPrime ≠ 0) :
    (singulantChi cPrime zs z).im = 0 ∧ (singulantChi cPrime zs z).re = 0 ↔ z = zs := by
  rw [singulantChi_def]
  constructor
  · rintro ⟨him, hre⟩
    have h0 : cPrime * (z - zs) = 0 := Complex.ext hre him
    have hdiff : z - zs = 0 := (mul_eq_zero.mp h0).resolve_left hc
    exact sub_eq_zero.mp hdiff
  · rintro rfl
    simp

/-- Far-field prefactor ratio `(K₁ U₁(z̃) + K₂ U₂(z̃)) / (K₂ e^{z̃ / β}) → 1` as `z̃ → +∞`
for `K₂ = 5 β³ Λ / (4 i)` (`Λ ≠ 0`, `-1 / 4 < μ`), linking `qExp` to `qExpFarField`. -/
theorem tendsto_qExp_amplitude_ratio {μ : ℝ} (hμ : -1 / 4 < μ) {Λ : ℂ} (hΛ : Λ ≠ 0)
    (K₁ : ℂ) :
    Tendsto
      (fun zt : ℝ ↦
        (K₁ * (prefactorU1 μ zt : ℂ) +
            (5 * (beta μ : ℂ) ^ 3 * Λ / (4 * Complex.I)) * (prefactorU2 μ zt : ℂ)) /
          ((5 * (beta μ : ℂ) ^ 3 * Λ / (4 * Complex.I)) *
            Complex.exp ((zt : ℂ) / (beta μ : ℂ))))
      atTop (nhds 1) := by
  have hb_pos : 0 < beta μ := beta_pos hμ
  have hbC : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  set K₂ : ℂ := 5 * (beta μ : ℂ) ^ 3 * Λ / (4 * Complex.I)
  have hK2 : K₂ ≠ 0 := by
    dsimp [K₂]
    refine div_ne_zero ?_ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hbC)) hΛ
  have hexp_decay : Tendsto (fun zt : ℝ ↦ Real.exp (-2 * (zt / beta μ))) atTop (nhds 0) := by
    have hlin : Tendsto (fun zt : ℝ ↦ -2 * (zt / beta μ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
        (tendsto_id.atTop_div_const hb_pos)
    exact Real.tendsto_exp_atBot.comp hlin
  have hU1_real :
      Tendsto (fun zt : ℝ ↦ prefactorU1 μ zt / Real.exp (zt / beta μ)) atTop (nhds 0) := by
    have hmul := (prefactorU1_tendsto_asymptotic_atTop hμ).mul hexp_decay
    rw [one_mul] at hmul
    refine hmul.congr fun zt ↦ ?_
    have hexp_neg : Real.exp (-(zt / beta μ)) = (Real.exp (zt / beta μ))⁻¹ := Real.exp_neg _
    have hexp_m2 : Real.exp (-2 * (zt / beta μ)) = (Real.exp (zt / beta μ))⁻¹ ^ 2 := by
      rw [show -2 * (zt / beta μ) = -(zt / beta μ) + -(zt / beta μ) by ring,
        Real.exp_add, hexp_neg, sq]
    rw [hexp_neg, hexp_m2]
    have hpos : Real.exp (zt / beta μ) ≠ 0 := Real.exp_ne_zero _
    field_simp
  have hU1_C :
      Tendsto (fun zt : ℝ ↦ (prefactorU1 μ zt : ℂ) / Complex.exp ((zt : ℂ) / (beta μ : ℂ)))
        atTop (nhds 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hU1_real
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_zero]
      using hc
  have hU2_C :
      Tendsto (fun zt : ℝ ↦ (prefactorU2 μ zt : ℂ) / Complex.exp ((zt : ℂ) / (beta μ : ℂ)))
        atTop (nhds 1) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (prefactorU2_tendsto_asymptotic_atTop hμ)
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_one]
      using hc
  have hcomb := (hU1_C.const_mul (K₁ / K₂)).add hU2_C
  rw [mul_zero, zero_add] at hcomb
  refine hcomb.congr fun zt ↦ ?_
  have hexp_ne : Complex.exp ((zt : ℂ) / (beta μ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Exact factorization linking `qExp` with `U = K₁ U₁ + K₂ U₂` (`K₂ = 5 β³ Λ / (4 i)`) to
`qExpFarField` without dividing by `sin`. -/
theorem qExp_eq_amplitude_ratio_mul_qExpFarField {μ : ℝ} (hμ : -1 / 4 < μ) (ε : ℝ)
    {Λ : ℂ} (hΛ : Λ ≠ 0) (K₁ : ℂ) (zt : ℝ) :
    let K₂ : ℂ := 5 * (beta μ : ℂ) ^ 3 * Λ / (4 * Complex.I)
    qExp μ ε (fun s ↦ K₁ * (prefactorU1 μ s : ℂ) + K₂ * (prefactorU2 μ s : ℂ)) zt =
      ((K₁ * (prefactorU1 μ zt : ℂ) + K₂ * (prefactorU2 μ zt : ℂ)) /
          (K₂ * Complex.exp ((zt : ℂ) / (beta μ : ℂ)))) *
        qExpFarField μ ε Λ zt := by
  intro K₂
  have hbC : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hK2 : K₂ ≠ 0 := by
    dsimp [K₂]
    refine div_ne_zero ?_ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hbC)) hΛ
  have hexp_ne : Complex.exp ((zt : ℂ) / (beta μ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [qExp_def, qExpFarField_def]
  change (2 * (Real.pi : ℂ) / (ε : ℂ) ^ 4) *
      (K₁ * (prefactorU1 μ zt : ℂ) + K₂ * (prefactorU2 μ zt : ℂ)) * _ * _ =
    ((K₁ * (prefactorU1 μ zt : ℂ) + K₂ * (prefactorU2 μ zt : ℂ)) /
        (K₂ * Complex.exp ((zt : ℂ) / (beta μ : ℂ)))) *
      ((2 * (Real.pi : ℂ) / (ε : ℂ) ^ 4) * K₂ *
        Complex.exp ((zt : ℂ) / (beta μ : ℂ)) * _ * _)
  field_simp

/-- In Regime 1 (`μ < -1 / 4`), neither on-site (`n₀ = 0`) nor inter-site (`n₀ = 1 / 2`) pinning
eliminates the `χ₂` oscillatory tail `sin(Im(χ'_{2,±}) (n - n₀))` across `ℤ` (lines 409–410). -/
theorem regime1_chi2_oscillations_uneliminated {μ n0 : ℝ} (hμ : μ < -1 / 4) (sgn : Bool)
    (hn0 : n0 = 0 ∨ n0 = 1 / 2) :
    ¬ ∀ n : ℤ, Real.sin ((chi2Prime μ sgn).im * ((n : ℝ) - n0)) = 0 := by
  have hreg := chi2Prime_regime1 hμ sgn
  have hno := regime1_no_standing_wave_pinning hreg.2.1 hreg.2.2 hn0
  intro hall
  apply hno
  intro n
  rcases le_total 0 (chi2Prime μ sgn).im with him_nonneg | him_nonpos
  · rw [abs_of_nonneg him_nonneg]
    exact hall n
  · rw [abs_of_nonpos him_nonpos, neg_mul, Real.sin_neg, hall n, neg_zero]

/-- Refutation of the unweighted Appendix A combination `f₁(θ) + f₂(θ)` (`Main_ArXiv.tex` lines
777 and 781): dividing by `(1 - e^{-2iθ}) θ` tends to `-5 i π²`, which differs from the true
limit `-i π² (1 + 4 μ)` whenever `μ ≠ 1`. -/
theorem stokesTrig_unweighted_ne_at_mu_ne_one {μ : ℝ} (hμ : μ ≠ 1) :
    Tendsto
        (fun θ : ℂ ↦
          (stokesTrigF1 θ + stokesTrigF2 θ) / ((1 - Complex.exp (-2 * Complex.I * θ)) * θ))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhds (-5 * Complex.I * (Real.pi : ℂ) ^ 2)) ∧
      (-5 * Complex.I * (Real.pi : ℂ) ^ 2 : ℂ) ≠
        -Complex.I * (Real.pi : ℂ) ^ 2 * (1 + 4 * (μ : ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h1 := tendsto_stokesTrigCombo_div_one_sub_exp_mul 1
    have hval : -Complex.I * (Real.pi : ℂ) ^ 2 * (1 + 4 * ((1 : ℝ) : ℂ)) =
        -5 * Complex.I * (Real.pi : ℂ) ^ 2 := by
      push_cast; ring
    rw [hval] at h1
    refine h1.congr fun θ ↦ ?_
    simp [stokesTrigCombo_def]
  · intro heq
    have hdiff : Complex.I * (Real.pi : ℂ) ^ 2 * (4 * ((μ : ℂ) - 1)) = 0 := by
      linear_combination heq
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hμ1 : (μ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hμ)
    have hne : Complex.I * (Real.pi : ℂ) ^ 2 * (4 * ((μ : ℂ) - 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hpi))
        (mul_ne_zero (by norm_num) hμ1)
    exact hne hdiff

end

end Papers.arxiv_2506_21120
