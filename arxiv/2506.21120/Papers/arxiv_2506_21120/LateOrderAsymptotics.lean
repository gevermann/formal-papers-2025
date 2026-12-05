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

public import Papers.arxiv_2506_21120.SolitonExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Late-Order Singulants and Infinite-Sum Dispersion Balances

This module formalizes the late-order singulant dispersion function, primary roots, and
infinite-sum series balances of Section 3.1 of Lustri, Aniceto, and Kevrekidis
(`arXiv:2506.21120v1`), including `\eqref{e:singulanteqnnn}`, `\eqref{eq:vaporiseQ}`, and
`\eqref{e:UV.1}`.

## Main declarations

- `charFn`, `charFn_eq_factor`: singulant dispersion function
  `2 μ (cosh(2ξ) - 1) + 2 (cosh ξ - 1) = 2 (cosh ξ - 1) (1 + 2 μ (cosh ξ + 1))`
  (`\eqref{e:singulanteqnnn}`, line 255).
- `chi1Prime`, `chi2Prime`, `charFn_chi1Prime`, `charFn_chi2Prime`, `cosh_chi2Prime`: primary
  singulant roots `χ'_{1,±} = ±2π i` and `χ'_{2,±} = log(-(1 + 2μ ± β_ℂ)/(2μ))` (line 263).
- `deriv_charFn_chi1Prime`, `deriv_charFn_chi2Prime_ne_zero`: vanishing of the prefactor
  transport coefficient at `χ'_{1,±}` and nonvanishing at `χ'_{2,±}` (lines 293–296).
- `hasSum_charFn`, `hasSum_deriv_charFn`, `hasSum_half_iteratedDeriv_two_charFn`,
  `half_iteratedDeriv_two_charFn_chi1Prime`: exact infinite-sum extensions of
  `\eqref{e:singulanteqnnn}`, `\eqref{eq:vaporiseQ}`, and `\eqref{e:UV.1}` yielding `β²` at
  `ξ = ±2π i` (lines 251–304).

## Source correspondence

- `Main_ArXiv.tex`, Section 3.1 (`\eqref{e:singulanteqnnn}`–
  `\eqref{e:Uode}`, lines 246–305).

## Formalization notes

- In `Main_ArXiv.tex` line 289, the `O(q_{j+1/2})` sum includes a stray factor of `μ` outside the
  summation; `hasSum_deriv_charFn` establishes the exact series sum `2 (2μ sinh(2ξ) + sinh ξ)`
  for `\eqref{eq:vaporiseQ}` without that extra `μ`.
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- Singulant characteristic function `2 μ (cosh(2ξ) - 1) + 2 (cosh ξ - 1)`
(`\eqref{e:singulanteqnnn}`, line 255). -/
noncomputable def charFn (μ : ℝ) (ξ : ℂ) : ℂ :=
  2 * (μ : ℂ) * (Complex.cosh (2 * ξ) - 1) + 2 * (Complex.cosh ξ - 1)

/-- Nearest-neighbour singulant derivatives `χ'_{1,±} = ±2π i` (line 263). -/
noncomputable def chi1Prime (sgn : Bool) : ℂ :=
  (if sgn then 1 else -1) * (2 * (Real.pi : ℂ) * Complex.I)

/-- Next-to-nearest-neighbour singulant derivatives `χ'_{2,±} = log(-(1 + 2μ ± β_ℂ)/(2μ))`
(`\eqref{e:chifam}`, line 263). -/
noncomputable def chi2Prime (μ : ℝ) (sgn : Bool) : ℂ :=
  Complex.log (-(1 + 2 * (μ : ℂ) + (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ)))

theorem charFn_def (μ : ℝ) (ξ : ℂ) :
    charFn μ ξ = 2 * (μ : ℂ) * (Complex.cosh (2 * ξ) - 1) + 2 * (Complex.cosh ξ - 1) := by
  rfl

theorem chi1Prime_def (sgn : Bool) :
    chi1Prime sgn = (if sgn then 1 else -1) * (2 * (Real.pi : ℂ) * Complex.I) := by
  rfl

theorem chi2Prime_def (μ : ℝ) (sgn : Bool) :
    chi2Prime μ sgn =
      Complex.log (-(1 + 2 * (μ : ℂ) + (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ))) := by
  rfl

theorem chi1Prime_true : chi1Prime true = 2 * (Real.pi : ℂ) * Complex.I := by
  simp [chi1Prime_def]

theorem chi1Prime_false : chi1Prime false = -(2 * (Real.pi : ℂ) * Complex.I) := by
  simp [chi1Prime_def]

theorem chi1Prime_neg (sgn : Bool) : chi1Prime (!sgn) = -chi1Prime sgn := by
  cases sgn <;> simp [chi1Prime_def]

theorem norm_chi1Prime (sgn : Bool) : ‖chi1Prime sgn‖ = 2 * Real.pi := by
  cases sgn
  · rw [chi1Prime_false, norm_neg, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  · rw [chi1Prime_true, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- Algebraic factorization `charFn μ ξ = 2 (cosh ξ - 1) (1 + 2 μ (cosh ξ + 1))`
(line 456). -/
theorem charFn_eq_factor (μ : ℝ) (ξ : ℂ) :
    charFn μ ξ = 2 * (Complex.cosh ξ - 1) * (1 + 2 * (μ : ℂ) * (Complex.cosh ξ + 1)) := by
  have hsq := Complex.cosh_sq_sub_sinh_sq ξ
  rw [charFn_def, Complex.cosh_two_mul]
  linear_combination 2 * (μ : ℂ) * (-hsq)

/-- `χ'_{1,±} = ±2π i` are roots of the singulant characteristic equation (line 257). -/
theorem charFn_chi1Prime (μ : ℝ) (sgn : Bool) :
    charFn μ (chi1Prime sgn) = 0 := by
  rw [charFn_eq_factor]
  have hcosh : Complex.cosh (chi1Prime sgn) = 1 := by
    cases sgn
    · rw [chi1Prime_false, Complex.cosh_neg]
      rw [show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
    · rw [chi1Prime_true]
      rw [show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
  rw [hcosh]
  ring

private lemma chi2Root_ne_zero {μ : ℝ} (hμ : μ ≠ 0) (sgn : Bool) :
    -(1 + 2 * (μ : ℂ) + (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ)) ≠ 0 := by
  have h2μ : (2 * (μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
  rw [div_ne_zero_iff]
  refine ⟨?_, h2μ⟩
  intro hnum
  have h1 : 1 + 2 * (μ : ℂ) = -((if sgn then 1 else -1) * betaC μ) := by
    linear_combination -hnum
  have hsq : (1 + 2 * (μ : ℂ)) ^ 2 = ((if sgn then 1 else -1) * betaC μ) ^ 2 := by
    rw [h1]
    ring
  have hsgn2 : ((if sgn then (1 : ℂ) else -1)) ^ 2 = 1 := by cases sgn <;> norm_num
  rw [mul_pow, hsgn2, one_mul, betaC_sq] at hsq
  have hμ2 : 4 * (μ : ℂ) ^ 2 = 0 := by linear_combination hsq
  have hμC : (μ : ℂ) = 0 := by
    have : (μ : ℂ) ^ 2 = 0 := by linear_combination hμ2 / 4
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  exact hμ (Complex.ofReal_eq_zero.mp hμC)

private lemma chi2Root_mul_conjugate (μ : ℝ) (hμ : μ ≠ 0) :
    (-(1 + 2 * (μ : ℂ) + betaC μ) / (2 * (μ : ℂ))) *
      (-(1 + 2 * (μ : ℂ) - betaC μ) / (2 * (μ : ℂ))) = 1 := by
  have h2μ : (2 * (μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
  have hb2 := betaC_sq μ
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2μ h2μ)]
  linear_combination -hb2

/-- Hyperbolic cosine at `χ'_{2,±}` equals `-(1 + 2 μ) / (2 μ)` for all `μ ≠ 0`. -/
theorem cosh_chi2Prime {μ : ℝ} (hμ : μ ≠ 0) (sgn : Bool) :
    Complex.cosh (chi2Prime μ sgn) = -(1 + 2 * (μ : ℂ)) / (2 * (μ : ℂ)) := by
  let r := -(1 + 2 * (μ : ℂ) + (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ))
  have hr : r ≠ 0 := chi2Root_ne_zero hμ sgn
  have hexp : Complex.exp (chi2Prime μ sgn) = r := by
    rw [chi2Prime_def]
    exact Complex.exp_log hr
  have hexp_neg : Complex.exp (-chi2Prime μ sgn) = r⁻¹ := by
    rw [Complex.exp_neg, hexp]
  rw [Complex.cosh, hexp, hexp_neg]
  have h2μ : (2 * (μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
  have hinv : r⁻¹ = -(1 + 2 * (μ : ℂ) - (if sgn then 1 else -1) * betaC μ) / (2 * (μ : ℂ)) := by
    apply inv_eq_of_mul_eq_one_right
    cases sgn
    · simp only [r, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
      rw [mul_comm]
      exact chi2Root_mul_conjugate μ hμ
    · simp only [r, ↓reduceIte, one_mul]
      exact chi2Root_mul_conjugate μ hμ
  rw [hinv]
  dsimp [r]
  rw [← add_div, div_div, div_eq_div_iff (mul_ne_zero h2μ two_ne_zero) h2μ]
  ring

/-- `χ'_{2,±}` are roots of the singulant characteristic equation for all `μ ≠ 0`
(`\eqref{e:chifam}`, line 259). -/
theorem charFn_chi2Prime {μ : ℝ} (hμ : μ ≠ 0) (sgn : Bool) :
    charFn μ (chi2Prime μ sgn) = 0 := by
  rw [charFn_eq_factor, cosh_chi2Prime hμ sgn]
  have h2μ : (2 * (μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
  have hzero : 1 + 2 * (μ : ℂ) * (-(1 + 2 * (μ : ℂ)) / (2 * (μ : ℂ)) + 1) = 0 := by
    rw [mul_add, mul_div_cancel₀ _ h2μ]
    ring
  rw [hzero, mul_zero]

private lemma hasDerivAt_charFn (μ : ℝ) (ξ : ℂ) :
    HasDerivAt (charFn μ) (4 * (μ : ℂ) * Complex.sinh (2 * ξ) + 2 * Complex.sinh ξ) ξ := by
  have h1 : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (2 : ℂ)
  have hd1 : HasDerivAt (fun z : ℂ ↦ Complex.cosh (2 * z) - 1) (Complex.sinh (2 * ξ) * 2) ξ :=
    ((Complex.hasDerivAt_cosh (2 * ξ)).comp ξ h1).sub_const 1
  have hd2 : HasDerivAt (fun z : ℂ ↦ Complex.cosh z - 1) (Complex.sinh ξ) ξ :=
    (Complex.hasDerivAt_cosh ξ).sub_const 1
  have hsum := (hd1.const_mul (2 * (μ : ℂ))).add (hd2.const_mul (2 : ℂ))
  convert hsum using 1
  · ext z
    exact charFn_def μ z
  · ring

/-- Prefactor transport coefficient vanishes at `χ'_{1,±}` (`\eqref{eq:vaporiseQ}`, line 295). -/
theorem deriv_charFn_chi1Prime (μ : ℝ) (sgn : Bool) :
    deriv (charFn μ) (chi1Prime sgn) = 0 := by
  rw [(hasDerivAt_charFn μ (chi1Prime sgn)).deriv]
  have hsin2 : Complex.sinh (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_two_pi, Complex.ofReal_zero, zero_mul]
  have hsin4 : Complex.sinh (4 * (Real.pi : ℂ) * Complex.I) = 0 := by
    rw [show 4 * (Real.pi : ℂ) * Complex.I = ((4 * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin,
      show 4 * Real.pi = 2 * (2 * Real.pi) by ring,
      Real.sin_two_mul, Real.sin_two_pi, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul]
  cases sgn
  · rw [chi1Prime_false, show 2 * -(2 * (Real.pi : ℂ) * Complex.I) =
        -(4 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.sinh_neg, Complex.sinh_neg, hsin4, hsin2]
    ring
  · rw [chi1Prime_true, show 2 * (2 * (Real.pi : ℂ) * Complex.I) =
        4 * (Real.pi : ℂ) * Complex.I by ring,
      hsin4, hsin2]
    ring

/-- Prefactor transport coefficient is nonzero at `χ'_{2,±}` whenever `μ ≠ 0` and `μ ≠ -1 / 4`,
forcing `U' = 0` for `χ_{2,±}` (line 295). -/
theorem deriv_charFn_chi2Prime_ne_zero {μ : ℝ} (hμ0 : μ ≠ 0) (hμ4 : μ ≠ -1 / 4) (sgn : Bool) :
    deriv (charFn μ) (chi2Prime μ sgn) ≠ 0 := by
  rw [(hasDerivAt_charFn μ (chi2Prime μ sgn)).deriv]
  have hfac :
      4 * (μ : ℂ) * Complex.sinh (2 * chi2Prime μ sgn) + 2 * Complex.sinh (chi2Prime μ sgn) =
      2 * Complex.sinh (chi2Prime μ sgn) * (4 * (μ : ℂ) * Complex.cosh (chi2Prime μ sgn) + 1) := by
    rw [Complex.sinh_two_mul]
    ring
  rw [hfac, cosh_chi2Prime hμ0 sgn]
  have h2μ : (2 * (μ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hμ0)
  have hlin : 4 * (μ : ℂ) * (-(1 + 2 * (μ : ℂ)) / (2 * (μ : ℂ))) + 1 = -(1 + 4 * (μ : ℂ)) := by
    rw [show 4 * (μ : ℂ) * (-(1 + 2 * (μ : ℂ)) / (2 * (μ : ℂ))) =
        2 * (2 * (μ : ℂ) * (-(1 + 2 * (μ : ℂ)) / (2 * (μ : ℂ)))) by ring,
      mul_div_cancel₀ _ h2μ]
    ring
  rw [hlin]
  have h14 : (1 + 4 * (μ : ℂ)) ≠ 0 := by
    intro h0
    have hreal : 1 + 4 * μ = 0 := by
      have : ((1 + 4 * μ : ℝ) : ℂ) = 0 := by push_cast; exact h0
      exact Complex.ofReal_eq_zero.mp this
    exact hμ4 (by linarith)
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (neg_ne_zero.mpr h14)
  intro hsinh
  have hid := Complex.cosh_sq_sub_sinh_sq (chi2Prime μ sgn)
  rw [hsinh, cosh_chi2Prime hμ0 sgn] at hid
  have hsq : (-(1 + 2 * (μ : ℂ)) / (2 * (μ : ℂ))) ^ 2 = 1 := by linear_combination hid
  have hcross : (1 + 2 * (μ : ℂ)) ^ 2 = (2 * (μ : ℂ)) ^ 2 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 h2μ)] at hsq
    linear_combination hsq
  have h14' : 1 + 4 * (μ : ℂ) = 0 := by linear_combination hcross
  exact h14 h14'

private lemma cm_succ_cast (μ : ℝ) (m : ℕ) :
    (cm μ (m + 1) : ℂ) = 1 + (2 : ℂ) ^ (2 * (m + 1)) * (μ : ℂ) := by
  have := cm_def μ (m + 1)
  have hc : (cm μ (m + 1) : ℂ) = ((1 + (2 : ℝ) ^ (2 * (m + 1)) * μ : ℝ) : ℂ) :=
    congrArg ((↑) : ℝ → ℂ) this
  push_cast at hc
  exact hc

/-- Infinite-sum series identity for the singulant dispersion function (`\eqref{e:singulanteqnnn}`,
line 251): `2 ∑_{m=1}^∞ (c_m ξ^{2m} / (2m)!) = charFn μ ξ`. -/
theorem hasSum_charFn (μ : ℝ) (ξ : ℂ) :
    HasSum
      (fun m : ℕ ↦ 2 * ((cm μ (m + 1) : ℂ) * ξ ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℂ)))
      (charFn μ ξ) := by
  have hcosh_tail : ∀ z : ℂ,
      HasSum (fun m : ℕ ↦ z ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℂ))
        (Complex.cosh z - 1) := by
    intro z
    let f : ℕ → ℂ := fun n ↦ z ^ (2 * n) / ((2 * n).factorial : ℂ)
    have hs : HasSum f (Complex.cosh z) := Complex.hasSum_cosh z
    have hs' : HasSum (fun n : ℕ ↦ f (n + 1)) (Complex.cosh z - ∑ i ∈ Finset.range 1, f i) :=
      (hasSum_nat_add_iff' 1).mpr hs
    simpa [f] using hs'
  have h2 := (hcosh_tail (2 * ξ)).mul_left (2 * (μ : ℂ))
  have h1 := (hcosh_tail ξ).mul_left (2 : ℂ)
  convert h2.add h1 using 1
  · ext m
    rw [cm_succ_cast, mul_pow]
    ring
  · rw [charFn_def]

/-- Infinite-sum identity for the prefactor transport coefficient (`\eqref{eq:vaporiseQ}`, line
293, without the stray `μ` factor printed in line 289):
`2 ∑_{m=1}^∞ (c_m ξ^{2m - 1} / (2m - 1)!) = deriv (charFn μ) ξ`. -/
theorem hasSum_deriv_charFn (μ : ℝ) (ξ : ℂ) :
    HasSum
      (fun m : ℕ ↦
        2 * ((cm μ (m + 1) : ℂ) * ξ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)))
      (deriv (charFn μ) ξ) := by
  have h2 := (Complex.hasSum_sinh (2 * ξ)).mul_left (4 * (μ : ℂ))
  have h1 := (Complex.hasSum_sinh ξ).mul_left (2 : ℂ)
  rw [(hasDerivAt_charFn μ ξ).deriv]
  convert h2.add h1 using 1
  ext m
  rw [cm_succ_cast, mul_pow, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
  ring

/-- Counterexample refuting the stray `μ` prefactor in line 289 of `Main_ArXiv.tex`:
`2 μ ∑_{m=1}^∞ (c_m ξ^{2m-1} / (2m-1)!)` equals `μ * deriv (charFn μ) ξ`, which differs from
`deriv (charFn μ) ξ` whenever `μ ≠ 1` and `deriv (charFn μ) ξ ≠ 0` (witnessed concretely at
`μ = -1 / 8`, `ξ = 1`). -/
theorem line289_printed_mu_factor_ne :
    (∀ {μ : ℝ} {ξ : ℂ}, μ ≠ 1 → deriv (charFn μ) ξ ≠ 0 →
      2 * (μ : ℂ) * ∑' m : ℕ,
          ((cm μ (m + 1) : ℂ) * ξ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) ≠
        deriv (charFn μ) ξ) ∧
      (2 * ((-1 / 8 : ℝ) : ℂ) * ∑' m : ℕ,
          ((cm (-1 / 8) (m + 1) : ℂ) * (1 : ℂ) ^ (2 * m + 1) /
            ((2 * m + 1).factorial : ℂ)) ≠
        deriv (charFn (-1 / 8)) 1) := by
  have hgen : ∀ {μ : ℝ} {ξ : ℂ}, μ ≠ 1 → deriv (charFn μ) ξ ≠ 0 →
      2 * (μ : ℂ) * ∑' m : ℕ,
          ((cm μ (m + 1) : ℂ) * ξ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) ≠
        deriv (charFn μ) ξ := by
    intro μ ξ hμ1 hd_ne heq
    have hsum : ∑' m : ℕ,
        (2 * ((cm μ (m + 1) : ℂ) * ξ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ))) =
        deriv (charFn μ) ξ := (hasSum_deriv_charFn μ ξ).tsum_eq
    rw [tsum_mul_left] at hsum
    have hprinted :
        2 * (μ : ℂ) * ∑' m : ℕ,
            ((cm μ (m + 1) : ℂ) * ξ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) =
          (μ : ℂ) * deriv (charFn μ) ξ := by
      rw [← hsum]
      ring
    rw [hprinted] at heq
    have hdiff : ((μ : ℂ) - 1) * deriv (charFn μ) ξ = 0 := by linear_combination heq
    have hμ1C : (μ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hμ1)
    exact (mul_ne_zero hμ1C hd_ne) hdiff
  refine ⟨hgen, hgen (by norm_num) ?_⟩
  rw [(hasDerivAt_charFn (-1 / 8) 1).deriv]
  intro h0
  have him : (4 * ((-1 / 8 : ℝ) : ℂ) * Complex.sinh (2 * (1 : ℂ)) +
      2 * Complex.sinh (1 : ℂ)).re = 0 := by rw [h0]; rfl
  have h2 : (4 * ((-1 / 8 : ℝ) : ℂ) * Complex.sinh (2 * (1 : ℂ)) +
      2 * Complex.sinh (1 : ℂ)) =
      ((-(1 / 2 : ℝ) * Real.sinh 2 + 2 * Real.sinh 1 : ℝ) : ℂ) := by
    have hs1 : Complex.sinh (1 : ℂ) = (Real.sinh 1 : ℂ) := by
      rw [← Complex.ofReal_one, Complex.ofReal_sinh]
    have hs2 : Complex.sinh (2 * (1 : ℂ)) = (Real.sinh 2 : ℂ) := by
      rw [show (2 * (1 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_sinh]
    rw [hs1, hs2]
    push_cast
    ring
  rw [h2, Complex.ofReal_re] at him
  have hs2 : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
    simpa [mul_one] using Real.sinh_two_mul 1
  rw [hs2] at him
  have hs1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hexp1_ge : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp1_ge
  have hexp_q : Real.exp (1 / 4) ≤ 4 / 3 := by
    have hq : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    rw [Real.exp_neg] at hq
    have hpos : 0 < Real.exp (1 / 4) := Real.exp_pos _
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hq hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have hexp1_le : Real.exp 1 ≤ 256 / 81 := by
    have h4 : Real.exp 1 = (Real.exp (1 / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_q 4).trans_eq (by norm_num)
  have hc1_lt : Real.cosh 1 < 2 := by
    rw [Real.cosh_eq]
    linarith
  have hfactor : Real.sinh 1 * (2 - Real.cosh 1) = 0 := by linarith
  nlinarith [mul_pos hs1_pos (by linarith : 0 < 2 - Real.cosh 1)]

/-- Infinite-sum identity for the `O(q_j)` prefactor ODE coefficient (`\eqref{e:UV.1}`, line 299):
`∑_{m=1}^∞ (c_m ξ^{2m - 2} / (2m - 2)!) = (1 / 2) * iteratedDeriv 2 (charFn μ) ξ`. -/
theorem hasSum_half_iteratedDeriv_two_charFn (μ : ℝ) (ξ : ℂ) :
    HasSum
      (fun m : ℕ ↦ (cm μ (m + 1) : ℂ) * ξ ^ (2 * m) / ((2 * m).factorial : ℂ))
      ((1 / 2 : ℂ) * iteratedDeriv 2 (charFn μ) ξ) := by
  have hd1 : deriv (charFn μ) =
      fun z : ℂ ↦ 4 * (μ : ℂ) * Complex.sinh (2 * z) + 2 * Complex.sinh z :=
    funext fun z ↦ (hasDerivAt_charFn μ z).deriv
  have hd2 : iteratedDeriv 2 (charFn μ) ξ =
      8 * (μ : ℂ) * Complex.cosh (2 * ξ) + 2 * Complex.cosh ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 : ℂ)
    have hd := (((Complex.hasDerivAt_sinh (2 * ξ)).comp ξ h1).const_mul
      (4 * (μ : ℂ))).add ((Complex.hasDerivAt_sinh ξ).const_mul (2 : ℂ))
    have hderiv : deriv (fun z : ℂ ↦ 4 * (μ : ℂ) * Complex.sinh (2 * z) + 2 * Complex.sinh z) ξ =
        4 * (μ : ℂ) * (Complex.cosh (2 * ξ) * 2) + 2 * Complex.cosh ξ := by
      convert hd.deriv using 2
      ext z
      simp [Function.comp_apply]
    rw [hderiv]
    ring
  rw [hd2]
  have h2 := (Complex.hasSum_cosh (2 * ξ)).mul_left (4 * (μ : ℂ))
  have h1 := Complex.hasSum_cosh ξ
  convert h2.add h1 using 1
  · ext m
    rw [cm_succ_cast, mul_pow, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    norm_num
    ring
  · ring

/-- At `ξ = ±2π i`, the `O(q_j)` prefactor diffusion coefficient `(1/2) F''(±2π i)` reduces to
`1 + 4 μ = β²` (`\eqref{e:Uode}`, line 303). -/
theorem half_iteratedDeriv_two_charFn_chi1Prime (μ : ℝ) (sgn : Bool) :
    (1 / 2 : ℂ) * iteratedDeriv 2 (charFn μ) (chi1Prime sgn) = 1 + 4 * (μ : ℂ) := by
  have hd1 : deriv (charFn μ) =
      fun z : ℂ ↦ 4 * (μ : ℂ) * Complex.sinh (2 * z) + 2 * Complex.sinh z :=
    funext fun z ↦ (hasDerivAt_charFn μ z).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have h1 : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 (chi1Prime sgn) := by
    simpa using (hasDerivAt_id (chi1Prime sgn)).const_mul (2 : ℂ)
  have hd2 := (((Complex.hasDerivAt_sinh (2 * chi1Prime sgn)).comp (chi1Prime sgn) h1).const_mul
    (4 * (μ : ℂ))).add ((Complex.hasDerivAt_sinh (chi1Prime sgn)).const_mul (2 : ℂ))
  have hderiv : deriv
      (fun z : ℂ ↦ 4 * (μ : ℂ) * Complex.sinh (2 * z) + 2 * Complex.sinh z) (chi1Prime sgn) =
      4 * (μ : ℂ) * (Complex.cosh (2 * chi1Prime sgn) * 2) + 2 * Complex.cosh (chi1Prime sgn) := by
    convert hd2.deriv using 2
    ext z
    simp [Function.comp_apply]
  rw [hderiv]
  have hcosh1 : Complex.cosh (chi1Prime sgn) = 1 := by
    cases sgn
    · rw [chi1Prime_false, Complex.cosh_neg,
        show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
    · rw [chi1Prime_true,
        show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
  have hsinh1 : Complex.sinh (chi1Prime sgn) = 0 := by
    cases sgn
    · rw [chi1Prime_false, Complex.sinh_neg,
        show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_two_pi, Complex.ofReal_zero,
        zero_mul, neg_zero]
    · rw [chi1Prime_true,
        show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_two_pi, Complex.ofReal_zero, zero_mul]
  have hcosh2 : Complex.cosh (2 * chi1Prime sgn) = 1 := by
    rw [Complex.cosh_two_mul, hcosh1, hsinh1]
    norm_num
  rw [hcosh1, hcosh2]
  ring

end

end Papers.arxiv_2506_21120
