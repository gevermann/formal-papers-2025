module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruqaya Hussein, Sergey Kryzhevich, Khosro
   Tajbakhsh, "Residual fertility and delay in sterile insect population dynamics",
   arXiv:2509.17519v1, https://arxiv.org/abs/2509.17519. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayDifferential.HopfBifurcation
public import Papers.arxiv_2509_17519.BoundaryStability
public import Papers.arxiv_2509_17519.PositiveStability

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Transversality, Nonlinear Hopf Bifurcation, Section 5 Errata, and Intended-Domain Witness

Formalization of Section 5 (lines 460–538) of the delayed sterile insect population model:
implicit characteristic-root differentiation, the repaired transversality criterion `(H4)` / `(H5)`
and Theorem 2 (`thm:bigthm`), nonlinear DDE exponential stability below `τ₀` and nonlinear periodic
Hopf bifurcation at `τ_k^{(j)}` in Theorem 3 (`thm:mvt`), compiling counterexamples for all four
Section 5 discrepancies, and unconditional instantiation of both parts of Theorem 3 on the concrete
rational positive equilibrium `(hopfWitnessParameters, hopfWitnessEq)`.

## Main declarations

* **Characteristic derivatives & exact vs. printed `ρ₁`–`ρ₄` / `(H4)`**:
  `Papers.arxiv_2509_17519.posCharDerivZ`, `Papers.arxiv_2509_17519.posCharDerivTau`,
  `Papers.arxiv_2509_17519.hasDerivAt_posCharPoly_z`,
  `Papers.arxiv_2509_17519.hasDerivAt_posCharPoly_tau`,
  `Papers.arxiv_2509_17519.contDiffAt_posCharPoly_uncurry`,
  `Papers.arxiv_2509_17519.exactRho1`–`exactRho4`, `Papers.arxiv_2509_17519.CondH4`,
  `Papers.arxiv_2509_17519.paperRho1`–`paperRho3`, `Papers.arxiv_2509_17519.PaperCondH4`.
* **Repaired Theorem 2 (`thm:bigthm`)**:
  `Papers.arxiv_2509_17519.inv_deriv_root_re_eq`,
  `Papers.arxiv_2509_17519.transversality_of_condH4` — exact algebraic formula
  `Re((-∂_z Δ / ∂_τ Δ)|_{z = i ω}) = (ρ₁ ρ₃ + ρ₂ ρ₄) / (ρ₁² + ρ₂²)`, positive crossing speed
  `0 < Re(-∂_τ Δ / ∂_z Δ)`, smooth implicit root branch `λ(τ)` with `(d Re λ / dτ)(τ₀) > 0`, and
  existence of unstable right-half-plane roots for `τ ∈ (τ₀, τ₀ + η)`.
* **Repaired Theorem 3 (`thm:mvt`)**:
  `Papers.arxiv_2509_17519.analyticAt_sitRem`,
  `Papers.arxiv_2509_17519.fderiv_sitRem_zero`,
  `Papers.arxiv_2509_17519.positiveEq_dde_localExpDecay_below_tau0` (Part (i) on `[0, τ₀)`),
  `Papers.arxiv_2509_17519.positiveEq_hopf_periodic_branch_of_nonres` (single-mode non-resonant
  Hopf bifurcation),
  `Papers.arxiv_2509_17519.positiveEq_hopf_periodic_branch` (Part (ii) nonlinear periodic DDE
  branch bifurcating from `e` under `CondH2` and `CondH4`, without assuming non-resonance).
* **Intended-domain witness (`hopfWitnessParameters`, `hopfWitnessEq`)**:
  `Papers.arxiv_2509_17519.hopfWitness_exists_unique_pos_freq`,
  `Papers.arxiv_2509_17519.hopfWitness_dde_localExpDecay_below_tau0`,
  `Papers.arxiv_2509_17519.hopfWitness_hopf_periodic_branch`.
* **Section 5 errata counterexamples**:
  `Papers.arxiv_2509_17519.counterexample_bigthm_unconditional_transversality`,
  `Papers.arxiv_2509_17519.counterexample_paperCondH4_sign_reversal`,
  `Papers.arxiv_2509_17519.counterexample_delta146_neg_under_condH2`,
  `Papers.arxiv_2509_17519.counterexample_mvt_at_critical_delay`.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1), Section 5 (lines 460–538):
- Theorem `\label{thm:bigthm}`, eq. `\label{h4}`–`\label{h5}`: `exactRho1`–`exactRho4`, `CondH4`,
  `inv_deriv_root_re_eq`, `transversality_of_condH4`, `paperRho1`–`paperRho3`, `PaperCondH4`.
- Theorem `\label{thm:mvt}` (i)–(ii) and lines 537–538:
  `positiveEq_dde_localExpDecay_below_tau0`, `positiveEq_hopf_periodic_branch`,
  `hopfWitness_dde_localExpDecay_below_tau0`, `hopfWitness_hopf_periodic_branch`.

## Formalization Notes

Four discrepancies in Section 5 (lines 464–535) of `arXiv:2509.17519v1`:
1. Theorem `\label{thm:bigthm}` omits `(H4)` from its statement (stating `(H4)` inside the proof at
   lines 512–515); without `(H4)`, `Re((dλ/dτ)⁻¹)` can be strictly negative at a critical delay
   under `IsPositive`, `(H1)`, `IsPositiveEq`, and `(H2)`
   (`counterexample_bigthm_unconditional_transversality`).
2. Lines 502–505 print `ρ₁, ρ₂, ρ₃` with four coefficient/exponent typos (`-δ₄ ω_k` for `-δ₄ ω_k²`,
   `2 δ₆ ω_k sin` and `+ δ₇ ω_k` for `2 δ₆ ω_k² sin` and `+ δ₅ ω_k`, and `δ₂ + 3 δ₆` for
   `δ₂ + δ₆`), which can reverse the sign of `ρ₁ ρ₃ + ρ₂ ρ₄`
   (`counterexample_paperCondH4_sign_reversal`).
3. Line 510 writes `δ₁ + δ₄ + δ₆ > 0` instead of `δ₁ + δ₅ + δ₇ > 0` when excluding `λ = 0`
   (`counterexample_delta146_neg_under_condH2`).
4. Theorem `\label{thm:mvt}`(i) writes closed `[0, τ₀]` instead of half-open `[0, τ₀)` (as stated in
   Section 7 line 635); at `τ = τ₀`, `posCharPoly` has purely imaginary roots `± i ω₀` and the
   linearized DDE admits non-decaying sinusoidal solutions (`counterexample_mvt_at_critical_delay`).
-/

public section

open Filter Set Topology
open scoped Matrix Real

namespace Papers.arxiv_2509_17519

noncomputable section

section Transversality

/-- Complex `z`-derivative `∂_z Δ(τ, z)` of `posCharPoly p e τ z`. -/
def posCharDerivZ (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  3 * z ^ 2 + (delta2 p e : ℂ) + 2 * (delta3 p e : ℂ) * z +
    ((delta4 p e : ℂ) - (τ : ℂ) * ((delta4 p e : ℂ) * z + (delta5 p e : ℂ))) *
      Complex.exp (-z * (τ : ℂ)) +
    ((delta6 p e : ℂ) - 2 * (τ : ℂ) * ((delta6 p e : ℂ) * z + (delta7 p e : ℂ))) *
      Complex.exp (-2 * z * (τ : ℂ))

/-- Delay `τ`-derivative `∂_τ Δ(τ, z)` of `posCharPoly p e τ z`. -/
def posCharDerivTau (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  -z * (((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) +
    (2 * (delta6 p e : ℂ) * z + 2 * (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ)))

lemma posCharDerivZ_def (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharDerivZ p e τ z =
      3 * z ^ 2 + (delta2 p e : ℂ) + 2 * (delta3 p e : ℂ) * z +
        ((delta4 p e : ℂ) - (τ : ℂ) * ((delta4 p e : ℂ) * z + (delta5 p e : ℂ))) *
          Complex.exp (-z * (τ : ℂ)) +
        ((delta6 p e : ℂ) - 2 * (τ : ℂ) * ((delta6 p e : ℂ) * z + (delta7 p e : ℂ))) *
          Complex.exp (-2 * z * (τ : ℂ)) := by
  rfl

lemma posCharDerivTau_def (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharDerivTau p e τ z =
      -z * (((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) +
        (2 * (delta6 p e : ℂ) * z + 2 * (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ))) := by
  rfl

/-- Exact complex `z`-derivative of `posCharPoly p e τ`. -/
theorem hasDerivAt_posCharPoly_z (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    HasDerivAt (posCharPoly p e τ) (posCharDerivZ p e τ z) z := by
  rw [posCharPoly_def, posCharDerivZ_def]
  have hd_cube : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * z ^ 2) z := by
    simpa using hasDerivAt_pow 3 z
  have hd_sq : HasDerivAt (fun w : ℂ ↦ (delta3 p e : ℂ) * w ^ 2)
      ((delta3 p e : ℂ) * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul (delta3 p e : ℂ)
  have hd_lin : HasDerivAt (fun w : ℂ ↦ (delta2 p e : ℂ) * w) (delta2 p e : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (delta2 p e : ℂ)
  have hd_poly := ((hd_cube.add_const (delta1 p e : ℂ)).add hd_lin).add hd_sq
  have hd_arg1 : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
    simpa using (hasDerivAt_id z).neg.mul_const (τ : ℂ)
  have hd_arg2 : HasDerivAt (fun w : ℂ ↦ -2 * w * (τ : ℂ)) (-2 * (τ : ℂ)) z := by
    have h := ((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (τ : ℂ)
    simpa [mul_assoc] using h
  have hd_l1 : HasDerivAt (fun w : ℂ ↦ (delta4 p e : ℂ) * w + (delta5 p e : ℂ))
      (delta4 p e : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (delta4 p e : ℂ)).add_const (delta5 p e : ℂ)
  have hd_l2 : HasDerivAt (fun w : ℂ ↦ (delta6 p e : ℂ) * w + (delta7 p e : ℂ))
      (delta6 p e : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (delta6 p e : ℂ)).add_const (delta7 p e : ℂ)
  exact ((hd_poly.add (hd_l1.mul hd_arg1.cexp)).add (hd_l2.mul hd_arg2.cexp)).congr_deriv (by ring)

/-- Exact real `τ`-derivative of `τ ↦ posCharPoly p e τ z`. -/
theorem hasDerivAt_posCharPoly_tau (p : Parameters) (e : Fin 3 → ℝ) (z : ℂ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ posCharPoly p e s z) (posCharDerivTau p e τ z) τ := by
  have hd_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
  have hd_arg1 : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) τ := by
    simpa using hd_ofReal.const_mul (-z)
  have hd_arg2 : HasDerivAt (fun s : ℝ ↦ -2 * z * (s : ℂ)) (-2 * z) τ := by
    simpa using hd_ofReal.const_mul (-2 * z)
  have hd1 := (hd_arg1.cexp).const_mul ((delta4 p e : ℂ) * z + (delta5 p e : ℂ))
  have hd2 := (hd_arg2.cexp).const_mul ((delta6 p e : ℂ) * z + (delta7 p e : ℂ))
  have hfun : (fun s : ℝ ↦ posCharPoly p e s z) = fun s : ℝ ↦
      (z ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2) +
        ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (s : ℂ)) +
        ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-2 * z * (s : ℂ)) := by
    ext s; simp [posCharPoly_apply]
  rw [hfun, posCharDerivTau_def]
  exact ((hd1.const_add _).add hd2).congr_deriv (by ring)

/-- Joint `C¹` regularity of `(τ, z) ↦ posCharPoly p e τ z` over `ℝ`. -/
theorem contDiffAt_posCharPoly_uncurry (p : Parameters) (e : Fin 3 → ℝ) (τ₀ : ℝ) (z₀ : ℂ) :
    ContDiffAt ℝ 1 (Function.uncurry (posCharPoly p e)) (τ₀, z₀) := by
  have hfun : Function.uncurry (posCharPoly p e) = fun q : ℝ × ℂ ↦
      q.2 ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * q.2 + (delta3 p e : ℂ) * q.2 ^ 2 +
        ((delta4 p e : ℂ) * q.2 + (delta5 p e : ℂ)) * Complex.exp (-q.2 * (q.1 : ℂ)) +
        ((delta6 p e : ℂ) * q.2 + (delta7 p e : ℂ)) * Complex.exp (-2 * q.2 * (q.1 : ℂ)) := by
    ext ⟨τ, z⟩; exact posCharPoly_apply p e τ z
  rw [hfun]
  have hfst : ContDiff ℝ 1 (fun q : ℝ × ℂ ↦ (q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hexp1 : ContDiff ℝ 1 (fun q : ℝ × ℂ ↦ Complex.exp (-q.2 * (q.1 : ℂ))) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (contDiff_snd.neg.mul hfst)
  have hexp2 : ContDiff ℝ 1 (fun q : ℝ × ℂ ↦ Complex.exp (-2 * q.2 * (q.1 : ℂ))) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      ((contDiff_const.mul contDiff_snd).mul hfst)
  have hpoly : ContDiff ℝ 1 (fun q : ℝ × ℂ ↦
      q.2 ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * q.2 + (delta3 p e : ℂ) * q.2 ^ 2) :=
    (((contDiff_snd.pow 3).add contDiff_const).add (contDiff_const.mul contDiff_snd)).add
      (contDiff_const.mul (contDiff_snd.pow 2))
  have ht1 : ContDiff ℝ 1 (fun q : ℝ × ℂ ↦
      ((delta4 p e : ℂ) * q.2 + (delta5 p e : ℂ)) * Complex.exp (-q.2 * (q.1 : ℂ))) :=
    ((contDiff_const.mul contDiff_snd).add contDiff_const).mul hexp1
  have ht2 : ContDiff ℝ 1 (fun q : ℝ × ℂ ↦
      ((delta6 p e : ℂ) * q.2 + (delta7 p e : ℂ)) * Complex.exp (-2 * q.2 * (q.1 : ℂ))) :=
    ((contDiff_const.mul contDiff_snd).add contDiff_const).mul hexp2
  exact ((hpoly.add ht1).add ht2).contDiffAt

/-- Repaired real denominator part `ρ₁` in the Section 5 transversality formula. -/
def exactRho1 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : ℝ :=
  2 * delta7 p e * ω * Real.sin (τ * ω) - 2 * delta6 p e * ω ^ 2 * Real.cos (τ * ω) -
    delta4 p e * ω ^ 2

/-- Repaired imaginary denominator part `ρ₂` in the Section 5 transversality formula. -/
def exactRho2 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : ℝ :=
  2 * delta6 p e * ω ^ 2 * Real.sin (τ * ω) + 2 * delta7 p e * ω * Real.cos (τ * ω) +
    delta5 p e * ω

/-- Repaired real numerator part `ρ₃` in the Section 5 transversality formula. -/
def exactRho3 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : ℝ :=
  (delta2 p e + delta6 p e - 3 * ω ^ 2) * Real.cos (τ * ω) -
    2 * delta3 p e * ω * Real.sin (τ * ω) + delta4 p e

/-- Exact imaginary numerator part `ρ₄` in the Section 5 transversality formula (matches printed
line 506). -/
def exactRho4 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : ℝ :=
  (delta2 p e - delta6 p e - 3 * ω ^ 2) * Real.sin (τ * ω) +
    2 * delta3 p e * ω * Real.cos (τ * ω)

/-- Repaired transversality condition `(H4)`: `0 < ρ₁ ρ₃ + ρ₂ ρ₄` with exact `ρ₁`–`ρ₄`. -/
def CondH4 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : Prop :=
  0 < exactRho1 p e τ ω * exactRho3 p e τ ω + exactRho2 p e τ ω * exactRho4 p e τ ω

/-- Verbatim printed `ρ₁` from line 502 of `arXiv:2509.17519v1` (with `-δ₄ ω` instead of
`-δ₄ ω²`). -/
def paperRho1 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : ℝ :=
  2 * delta7 p e * ω * Real.sin (τ * ω) - 2 * delta6 p e * ω ^ 2 * Real.cos (τ * ω) -
    delta4 p e * ω

/-- Verbatim printed `ρ₂` from line 504 of `arXiv:2509.17519v1` (with `2 δ₆ ω sin` and `+ δ₇ ω`). -/
def paperRho2 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : ℝ :=
  2 * delta6 p e * ω * Real.sin (τ * ω) + 2 * delta7 p e * ω * Real.cos (τ * ω) +
    delta7 p e * ω

/-- Verbatim printed `ρ₃` from line 505 of `arXiv:2509.17519v1` (with `δ₂ + 3 δ₆` instead of
`δ₂ + δ₆`). -/
def paperRho3 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : ℝ :=
  (delta2 p e + 3 * delta6 p e - 3 * ω ^ 2) * Real.cos (τ * ω) -
    2 * delta3 p e * ω * Real.sin (τ * ω) + delta4 p e

/-- Verbatim printed condition `(H4)` using `paperRho1`, `paperRho2`, `paperRho3`, and `exactRho4`
(since line 506 matches `exactRho4`). -/
def PaperCondH4 (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) : Prop :=
  0 < paperRho1 p e τ ω * paperRho3 p e τ ω + paperRho2 p e τ ω * exactRho4 p e τ ω

lemma exactRho1_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    exactRho1 p e τ ω = 2 * delta7 p e * ω * Real.sin (τ * ω) -
      2 * delta6 p e * ω ^ 2 * Real.cos (τ * ω) - delta4 p e * ω ^ 2 := by rfl

lemma exactRho2_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    exactRho2 p e τ ω = 2 * delta6 p e * ω ^ 2 * Real.sin (τ * ω) +
      2 * delta7 p e * ω * Real.cos (τ * ω) + delta5 p e * ω := by rfl

lemma exactRho3_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    exactRho3 p e τ ω = (delta2 p e + delta6 p e - 3 * ω ^ 2) * Real.cos (τ * ω) -
      2 * delta3 p e * ω * Real.sin (τ * ω) + delta4 p e := by rfl

lemma exactRho4_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    exactRho4 p e τ ω = (delta2 p e - delta6 p e - 3 * ω ^ 2) * Real.sin (τ * ω) +
      2 * delta3 p e * ω * Real.cos (τ * ω) := by rfl

lemma condH4_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    CondH4 p e τ ω =
      (0 < exactRho1 p e τ ω * exactRho3 p e τ ω + exactRho2 p e τ ω * exactRho4 p e τ ω) := by
  rfl

@[simp, grind =]
lemma condH4_iff (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    CondH4 p e τ ω ↔
      0 < exactRho1 p e τ ω * exactRho3 p e τ ω + exactRho2 p e τ ω * exactRho4 p e τ ω := by
  rfl

lemma paperRho1_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    paperRho1 p e τ ω = 2 * delta7 p e * ω * Real.sin (τ * ω) -
      2 * delta6 p e * ω ^ 2 * Real.cos (τ * ω) - delta4 p e * ω := by rfl

lemma paperRho2_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    paperRho2 p e τ ω = 2 * delta6 p e * ω * Real.sin (τ * ω) +
      2 * delta7 p e * ω * Real.cos (τ * ω) + delta7 p e * ω := by rfl

lemma paperRho3_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    paperRho3 p e τ ω = (delta2 p e + 3 * delta6 p e - 3 * ω ^ 2) * Real.cos (τ * ω) -
      2 * delta3 p e * ω * Real.sin (τ * ω) + delta4 p e := by rfl

lemma paperCondH4_def (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    PaperCondH4 p e τ ω =
      (0 < paperRho1 p e τ ω * paperRho3 p e τ ω + paperRho2 p e τ ω * exactRho4 p e τ ω) := by
  rfl

@[simp, grind =]
lemma paperCondH4_iff (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    PaperCondH4 p e τ ω ↔
      0 < paperRho1 p e τ ω * paperRho3 p e τ ω + paperRho2 p e τ ω * exactRho4 p e τ ω := by
  rfl

private lemma exp_imag_pair (τ ω : ℝ) :
    let z : ℂ := Complex.I * (ω : ℂ)
    Complex.exp (z * (τ : ℂ)) = (Real.cos (τ * ω) : ℂ) + (Real.sin (τ * ω) : ℂ) * Complex.I ∧
      Complex.exp (-z * (τ : ℂ)) = (Real.cos (τ * ω) : ℂ) - (Real.sin (τ * ω) : ℂ) * Complex.I ∧
      Complex.exp (-2 * z * (τ : ℂ)) =
        Complex.exp (-z * (τ : ℂ)) * Complex.exp (-z * (τ : ℂ)) := by
  intro z
  refine ⟨?_, ?_, by rw [← Complex.exp_add]; congr 1; ring⟩
  · have harg : z * (τ : ℂ) = ((τ * ω : ℝ) : ℂ) * Complex.I := by dsimp [z]; push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
  · have harg : -z * (τ : ℂ) = (-(τ * ω) : ℝ) * Complex.I := by dsimp [z]; push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]

private lemma posCharDeriv_shifted_imag (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    let z : ℂ := Complex.I * (ω : ℂ);
    -posCharDerivTau p e τ z * Complex.exp (z * (τ : ℂ)) =
        (exactRho1 p e τ ω : ℂ) + Complex.I * (exactRho2 p e τ ω : ℂ) ∧
      ((3 * z ^ 2 + (delta2 p e : ℂ) + 2 * (delta3 p e : ℂ) * z) * Complex.exp (z * (τ : ℂ)) +
          (delta4 p e : ℂ) + (delta6 p e : ℂ) * Complex.exp (-z * (τ : ℂ))) =
        (exactRho3 p e τ ω : ℂ) + Complex.I * (exactRho4 p e τ ω : ℂ) := by
  intro z
  obtain ⟨hexp_p, hexp_m, hexp_2m⟩ := exp_imag_pair τ ω
  have hexp_p' : Complex.exp (z * (τ : ℂ)) =
      (Real.cos (τ * ω) : ℂ) + (Real.sin (τ * ω) : ℂ) * Complex.I := hexp_p
  have hexp_m' : Complex.exp (-z * (τ : ℂ)) =
      (Real.cos (τ * ω) : ℂ) - (Real.sin (τ * ω) : ℂ) * Complex.I := hexp_m
  have he1 : Complex.exp (-z * (τ : ℂ)) * Complex.exp (z * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hz_sq : z ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
    dsimp [z]; rw [mul_pow, Complex.I_sq]; push_cast; ring
  constructor
  · have hmul : -posCharDerivTau p e τ z * Complex.exp (z * (τ : ℂ)) =
        z * ((delta4 p e : ℂ) * z + (delta5 p e : ℂ) +
          (2 * (delta6 p e : ℂ) * z + 2 * (delta7 p e : ℂ)) * Complex.exp (-z * (τ : ℂ))) := by
      rw [posCharDerivTau_def, hexp_2m]
      linear_combination (z * ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) +
        z * (2 * (delta6 p e : ℂ) * z + 2 * (delta7 p e : ℂ)) *
          Complex.exp (-z * (τ : ℂ))) * he1
    rw [hmul, hexp_m', exactRho1_def, exactRho2_def]
    apply Complex.ext <;> simp [z, sq] <;> ring
  · rw [hz_sq, hexp_p', hexp_m', exactRho3_def, exactRho4_def]
    apply Complex.ext <;> simp [z, sq] <;> ring

/-- **Exact algebraic formula for `Re((-∂_z Δ / ∂_τ Δ)|_{z = i ω})`** (lines 483–498):
at any nonzero purely imaginary frequency `z = i ω` where `exactRho1² + exactRho2² ≠ 0`,
`∂_τ Δ ≠ 0` and
`(-posCharDerivZ / posCharDerivTau).re = (exactRho1 * exactRho3 + exactRho2 * exactRho4) /
(exactRho1² + exactRho2²)`. -/
theorem inv_deriv_root_re_eq (p : Parameters) (e : Fin 3 → ℝ) {τ ω : ℝ}
    (hω : ω ≠ 0) (hrho : exactRho1 p e τ ω ^ 2 + exactRho2 p e τ ω ^ 2 ≠ 0) :
    posCharDerivTau p e τ (Complex.I * (ω : ℂ)) ≠ 0 ∧
      (-posCharDerivZ p e τ (Complex.I * (ω : ℂ)) /
          posCharDerivTau p e τ (Complex.I * (ω : ℂ))).re =
        (exactRho1 p e τ ω * exactRho3 p e τ ω + exactRho2 p e τ ω * exactRho4 p e τ ω) /
          (exactRho1 p e τ ω ^ 2 + exactRho2 p e τ ω ^ 2) := by
  set z : ℂ := Complex.I * (ω : ℂ)
  obtain ⟨hden_eq, hnum_eq⟩ := posCharDeriv_shifted_imag p e τ ω
  set w_den : ℂ := (exactRho1 p e τ ω : ℂ) + Complex.I * (exactRho2 p e τ ω : ℂ)
  set w_num : ℂ := (exactRho3 p e τ ω : ℂ) + Complex.I * (exactRho4 p e τ ω : ℂ)
  have hw_den_norm : Complex.normSq w_den = exactRho1 p e τ ω ^ 2 + exactRho2 p e τ ω ^ 2 := by
    dsimp [w_den]
    rw [Complex.normSq_apply]
    simp; ring
  have hw_den_ne : w_den ≠ 0 := fun h0 ↦ hrho (by rw [← hw_den_norm, h0, map_zero])
  have hdτ_ne : posCharDerivTau p e τ z ≠ 0 := fun h0 ↦ by
    apply hw_den_ne
    rw [← hden_eq, h0, neg_zero, zero_mul]
  refine ⟨hdτ_ne, ?_⟩
  obtain ⟨_, _, hexp_2m⟩ := exp_imag_pair τ ω
  have hexp_2m' : Complex.exp (-2 * z * (τ : ℂ)) =
      Complex.exp (-(z * (τ : ℂ))) * Complex.exp (-(z * (τ : ℂ))) := by
    simpa [neg_mul] using hexp_2m
  have hnum_eq' : (3 * z ^ 2 + (delta2 p e : ℂ) + 2 * (delta3 p e : ℂ) * z) *
      Complex.exp (z * (τ : ℂ)) + (delta4 p e : ℂ) +
      (delta6 p e : ℂ) * Complex.exp (-(z * (τ : ℂ))) = w_num := by
    simpa [neg_mul] using hnum_eq
  have he1 : Complex.exp (z * (τ : ℂ)) * Complex.exp (-(z * (τ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hz_ne : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hdz_decomp : -posCharDerivZ p e τ z * Complex.exp (z * (τ : ℂ)) =
      -(w_num - (τ : ℂ) / z * (-posCharDerivTau p e τ z * Complex.exp (z * (τ : ℂ)))) := by
    rw [← hnum_eq', posCharDerivZ_def, posCharDerivTau_def, hexp_2m', neg_mul]
    field_simp [hz_ne]
    linear_combination
      -((delta4 p e : ℂ) + (delta6 p e : ℂ) * Complex.exp (-(z * (τ : ℂ)))) * he1
  have hquot : -posCharDerivZ p e τ z / posCharDerivTau p e τ z =
      w_num / w_den - (τ : ℂ) / z := by
    have hexp_ne : Complex.exp (z * (τ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have h1 : -posCharDerivZ p e τ z / posCharDerivTau p e τ z =
        -(-posCharDerivZ p e τ z * Complex.exp (z * (τ : ℂ))) /
          (-posCharDerivTau p e τ z * Complex.exp (z * (τ : ℂ))) := by
      field_simp [hdτ_ne, hexp_ne]
    rw [h1, hdz_decomp, hden_eq]
    field_simp [hw_den_ne, hz_ne]
  have htau_re : ((τ : ℂ) / z).re = 0 := by
    have hdiv : (τ : ℂ) / z = -((τ / ω : ℝ) : ℂ) * Complex.I := by
      dsimp [z]
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      push_cast
      field_simp [hωc, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hdiv]; simp
  rw [hquot, Complex.sub_re, htau_re, sub_zero, Complex.div_re, hw_den_norm]
  dsimp [w_num, w_den]
  simp [add_div]
  ring

/-- **Repaired Theorem 2 (`thm:bigthm`)**: if `i ω₀` (`ω₀ ≠ 0`) is a purely imaginary root of
`posCharPoly p e τ₀` and the repaired transversality condition `CondH4 p e τ₀ ω₀` holds, then:
1. Both `posCharDerivTau p e τ₀ (i ω₀)` and `posCharDerivZ p e τ₀ (i ω₀)` are nonzero;
2. `0 < (-posCharDerivZ / posCharDerivTau).re` and `0 < (-posCharDerivTau / posCharDerivZ).re`;
3. There exist `δ > 0` and a smooth characteristic root branch `lam : ℝ → ℂ` through `lam τ₀ = i ω₀`
   with `(d Re lam / dτ)(τ₀) > 0`;
4. There exists `η > 0` such that for all `τ ∈ (τ₀, τ₀ + η)`, `posCharPoly p e τ` admits an
   unstable characteristic root with `0 < z.re`. -/
theorem transversality_of_condH4 {p : Parameters} {e : Fin 3 → ℝ} {τ₀ ω₀ : ℝ}
    (hω₀ : ω₀ ≠ 0) (hroot : posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0)
    (hH4 : CondH4 p e τ₀ ω₀) :
    let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
    posCharDerivTau p e τ₀ z₀ ≠ 0 ∧
      posCharDerivZ p e τ₀ z₀ ≠ 0 ∧
      0 < (-posCharDerivZ p e τ₀ z₀ / posCharDerivTau p e τ₀ z₀).re ∧
      0 < (-posCharDerivTau p e τ₀ z₀ / posCharDerivZ p e τ₀ z₀).re ∧
      (∃ δ > 0, ∃ lam : ℝ → ℂ,
        lam τ₀ = z₀ ∧
        (∀ τ ∈ Ioo (τ₀ - δ) (τ₀ + δ), posCharPoly p e τ (lam τ) = 0) ∧
        HasDerivAt lam (-posCharDerivTau p e τ₀ z₀ / posCharDerivZ p e τ₀ z₀) τ₀) ∧
      (∃ η > 0, ∀ τ ∈ Ioo τ₀ (τ₀ + η), ∃ z : ℂ, posCharPoly p e τ z = 0 ∧ 0 < z.re) := by
  intro z₀
  rw [condH4_iff] at hH4
  have hrho_pos : 0 < exactRho1 p e τ₀ ω₀ ^ 2 + exactRho2 p e τ₀ ω₀ ^ 2 := by
    by_contra hle; push Not at hle
    have hsq1 : 0 ≤ exactRho1 p e τ₀ ω₀ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ exactRho2 p e τ₀ ω₀ ^ 2 := sq_nonneg _
    have h1 : exactRho1 p e τ₀ ω₀ = 0 := sq_eq_zero_iff.mp (by linarith)
    have h2 : exactRho2 p e τ₀ ω₀ = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [h1, h2] at hH4; norm_num at hH4
  obtain ⟨hdτ_ne, hre_eq⟩ := inv_deriv_root_re_eq p e hω₀ hrho_pos.ne'
  have hinv_pos : 0 < (-posCharDerivZ p e τ₀ z₀ / posCharDerivTau p e τ₀ z₀).re := by
    dsimp [z₀]; rw [hre_eq]; exact div_pos hH4 hrho_pos
  have hdz_ne : posCharDerivZ p e τ₀ z₀ ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, zero_div, Complex.zero_re] at hinv_pos
    exact lt_irrefl 0 hinv_pos
  have hC1 := contDiffAt_posCharPoly_uncurry p e τ₀ z₀
  have hdz := hasDerivAt_posCharPoly_z p e τ₀ z₀
  have hdτ := hasDerivAt_posCharPoly_tau p e z₀ τ₀
  have hz₀_re : z₀.re = 0 := by simp [z₀]
  obtain ⟨hspeed, hexists_unstable⟩ :=
    ODE.exists_re_pos_root_of_inv_re_pos hC1 hroot hz₀_re hdz hdz_ne hdτ hdτ_ne hinv_pos
  exact ⟨hdτ_ne, hdz_ne, hinv_pos, hspeed,
    ODE.exists_hasDerivAt_rootBranch_of_holomorphic hC1 hroot hdz hdz_ne hdτ,
    hexists_unstable⟩

end Transversality

section MainTheoremMVT

/-- Real-analyticity of the nonlinear remainder `(du, dv) ↦ sitRem p e du dv` at `(0, 0)` whenever
`1 + e 0 ≠ 0` and `1 + e 0 + e 1 + e 2 ≠ 0`. -/
theorem analyticAt_sitRem (p : Parameters) {e : Fin 3 → ℝ}
    (hD1 : 1 + e 0 ≠ 0) (hD : 1 + e 0 + e 1 + e 2 ≠ 0) :
    AnalyticAt ℝ (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitRem p e uv.1 uv.2) (0, 0) := by
  let P₁ := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)
  let P₂ := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)
  let pi : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hu : ∀ i : Fin 3, AnalyticAt ℝ (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ e i + uv.1 i) (0, 0) :=
    fun i ↦ analyticAt_const.add ((pi i).comp P₁ |>.analyticAt (0, 0))
  have hv : ∀ i : Fin 3, AnalyticAt ℝ (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ e i + uv.2 i) (0, 0) :=
    fun i ↦ analyticAt_const.add ((pi i).comp P₂ |>.analyticAt (0, 0))
  have hden1 : AnalyticAt ℝ (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ 1 + (e 0 + uv.1 0)) (0, 0) :=
    analyticAt_const.add (hu 0)
  have hden_0 : AnalyticAt ℝ (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      1 + (e 0 + uv.1 0) + (e 1 + uv.1 1) + (e 2 + uv.2 2)) (0, 0) :=
    ((analyticAt_const.add (hu 0)).add (hu 1)).add (hv 2)
  have hden_2 : AnalyticAt ℝ (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      1 + (e 0 + uv.2 0) + (e 1 + uv.1 1) + (e 2 + uv.1 2)) (0, 0) :=
    ((analyticAt_const.add (hv 0)).add (hu 1)).add (hu 2)
  have hf0 : AnalyticAt ℝ
      (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2) 0) (0, 0) := by
    have hfn : (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2) 0) =
        fun uv ↦ ((p.a * (e 0 + uv.1 0) + p.r * (e 2 + uv.2 2)) /
          (1 + (e 0 + uv.1 0) + (e 1 + uv.1 1) + (e 2 + uv.2 2)) -
          p.ξ₁ * ((e 0 + uv.1 0) + (e 1 + uv.1 1) + (e 2 + uv.2 2))) * (e 0 + uv.1 0) := by
      ext uv; simp [sitField_zero]
    rw [hfn]
    exact ((((analyticAt_const.mul (hu 0)).add (analyticAt_const.mul (hv 2))).div hden_0
      (by simpa using hD)).sub
        (analyticAt_const.mul (((hu 0).add (hu 1)).add (hv 2)))).mul (hu 0)
  have hf1 : AnalyticAt ℝ
      (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2) 1) (0, 0) := by
    have hfn : (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2) 1) =
        fun uv ↦ p.b * (e 0 + uv.1 0) / (1 + (e 0 + uv.1 0)) -
          p.ξ₂ * ((e 0 + uv.1 0) + (e 1 + uv.1 1) + (e 2 + uv.1 2)) * (e 1 + uv.1 1) := by
      ext uv; simp [sitField_one]
    rw [hfn]
    exact ((analyticAt_const.mul (hu 0)).div hden1 (by simpa using hD1)).sub
      ((analyticAt_const.mul (((hu 0).add (hu 1)).add (hu 2))).mul (hu 1))
  have hf2 : AnalyticAt ℝ
      (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2) 2) (0, 0) := by
    have hfn : (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2) 2) =
        fun uv ↦ p.c * (e 0 + uv.1 0) / (1 + (e 0 + uv.1 0)) +
          ((p.r * (e 2 + uv.1 2) + p.a * (e 0 + uv.2 0)) /
            (1 + (e 0 + uv.2 0) + (e 1 + uv.1 1) + (e 2 + uv.1 2)) -
            p.ξ₃ * ((e 0 + uv.2 0) + (e 1 + uv.1 1) + (e 2 + uv.1 2))) * (e 2 + uv.1 2) := by
      ext uv; simp [sitField_two]
    rw [hfn]
    exact ((analyticAt_const.mul (hu 0)).div hden1 (by simpa using hD1)).add
      (((((analyticAt_const.mul (hu 2)).add (analyticAt_const.mul (hv 0))).div hden_2
        (by simpa using hD)).sub
          (analyticAt_const.mul (((hv 0).add (hu 1)).add (hu 2)))).mul (hu 2))
  have hf_an : AnalyticAt ℝ
      (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2)) (0, 0) := by
    have hdecomp : (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2)) =
        fun uv ↦ sitField p (e + uv.1) (e + uv.2) 0 • Pi.single 0 1 +
          sitField p (e + uv.1) (e + uv.2) 1 • Pi.single 1 1 +
          sitField p (e + uv.1) (e + uv.2) 2 • Pi.single 2 1 := by
      ext uv i; fin_cases i <;> simp
    rw [hdecomp]
    exact ((hf0.smul analyticAt_const).add (hf1.smul analyticAt_const)).add
      (hf2.smul analyticAt_const)
  have hj0_an : AnalyticAt ℝ
      (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitJac0 p e *ᵥ uv.1) (0, 0) :=
    ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp P₁).analyticAt (0, 0)
  have hj1_an : AnalyticAt ℝ
      (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitJac1 p e *ᵥ uv.2) (0, 0) :=
    ((sitJac1 p e).mulVecLin.toContinuousLinearMap.comp P₂).analyticAt (0, 0)
  have hrem_eq : (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitRem p e uv.1 uv.2) =
      fun uv ↦ sitField p (e + uv.1) (e + uv.2) - sitOdeField p e -
        sitJac0 p e *ᵥ uv.1 - sitJac1 p e *ᵥ uv.2 := by
    ext uv i; simp [sitRem_def]
  rw [hrem_eq]
  exact ((hf_an.sub analyticAt_const).sub hj0_an).sub hj1_an

/-- Vanishing Fréchet derivative of `(du, dv) ↦ sitRem p e du dv` at `(0, 0)`. -/
theorem fderiv_sitRem_zero (p : Parameters) {e : Fin 3 → ℝ}
    (hD1 : 1 + e 0 ≠ 0) (hD : 1 + e 0 + e 1 + e 2 ≠ 0) :
    fderiv ℝ (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitRem p e uv.1 uv.2) (0, 0) = 0 := by
  let L : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
      (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
  have hshift : HasFDerivAt (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (e + uv.1, e + uv.2))
      (ContinuousLinearMap.id ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (0, 0) := by
    have h1 : HasFDerivAt (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ e + uv.1)
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) (0, 0) := by
      simpa using (hasFDerivAt_const e (0, 0)).add
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt
    have h2 : HasFDerivAt (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ e + uv.2)
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) (0, 0) := by
      simpa using (hasFDerivAt_const e (0, 0)).add
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt
    exact (h1.prodMk h2).congr_fderiv (by ext <;> rfl)
  have hf : HasFDerivAt
      (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p (e + uv.1) (e + uv.2)) L (0, 0) := by
    have hbase : HasFDerivAt (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2)
        L (e + (0, 0).1, e + (0, 0).2) := by
      simpa [L] using hasFDerivAt_sitField p hD1 hD
    exact hbase.comp (0, 0) hshift
  have hrem_eq : (fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitRem p e uv.1 uv.2) =
      fun uv ↦ (sitField p (e + uv.1) (e + uv.2) - sitOdeField p e) - L uv := by
    ext uv i
    simp [sitRem_def, L, sub_sub, add_assoc]
  rw [hrem_eq]
  exact (((hf.sub_const (sitOdeField p e)).sub L.hasFDerivAt).congr_fderiv (sub_self L)).fderiv

/-- **Repaired Theorem 3(i) (`thm:mvt`(i)): Nonlinear DDE local exponential stability on
`[0, τ₀)`**: if `e` is a positive equilibrium satisfying `CondH2 p e` and no purely imaginary root
`i ω` (`ω > 0`) crosses the imaginary axis on `[0, τ]` (i.e., `τ ∈ [0, τ₀)` below the minimum
positive critical delay `τ₀`), then `e` is locally exponentially asymptotically stable for the
nonlinear DDE `IsSitDdeSol p τ`. -/
theorem positiveEq_dde_localExpDecay_below_tau0 {p : Parameters} {e : Fin 3 → ℝ}
    (he : IsPositiveEq p e) (hH2 : CondH2 p e) {τ : ℝ} (hτ : 0 ≤ τ)
    (hno_cross : ∀ s ∈ Icc 0 τ, ∀ ω : ℝ, 0 < ω → posCharPoly p e s (Complex.I * (ω : ℂ)) ≠ 0)
    {rad : ℝ} (hrad : 0 < rad) :
    ∃ δ ∈ Ioo (0 : ℝ) rad, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ {x : ℝ → Fin 3 → ℝ} {M₀ : ℝ},
        IsSitDdeSol p τ x → 0 ≤ M₀ → M₀ < δ → (∀ s ∈ Icc (-τ) 0, ‖x s - e‖ ≤ M₀) →
        ∀ t ≥ (0 : ℝ), ‖x t - e‖ < rad ∧ ‖x t - e‖ ≤ K * M₀ * Real.exp (-α * t) := by
  have he_pos := (isPositiveEq_iff p e).mp he
  have hnn : e ∈ nonnegOctant := by
    rw [mem_nonnegOctant]
    exact ⟨he_pos.2.1.le, he_pos.2.2.1.le, he_pos.2.2.2.le⟩
  have himag : ∀ s ∈ Icc 0 τ, ∀ ω : ℝ, posCharPoly p e s (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro s hs ω hzero
    rcases lt_trichotomy ω 0 with hω | rfl | hω
    · apply hno_cross s hs (-ω) (neg_pos.mpr hω)
      have hstar : Complex.I * ((-ω : ℝ) : ℂ) = star (Complex.I * (ω : ℂ)) := by
        apply Complex.ext <;> simp
      rw [hstar, posCharPoly_conj, hzero, star_zero]
    · rw [Complex.ofReal_zero, mul_zero] at hzero
      exact posCharPoly_zero_ne_zero_of_condH2 p e hH2 s hzero
    · exact hno_cross s hs ω hω hzero
  have hstab : ∀ z : ℂ,
      ODE.discreteDelayCharFun (sitJac0 p e) (sitJac1 p e) τ z = 0 → z.re < 0 := by
    intro z hz
    rw [discreteDelayCharFun_sitJac_eq] at hz
    exact posCharPoly_ruanWei_forall_re_neg p e le_rfl
      ((forall_re_neg_posCharPoly_zero_iff_condH2 p e).mpr hH2) himag ⟨hτ, le_rfl⟩ hz
  exact sitField_localExpDecay_of_spectrallyStable he_pos.1 hnn hτ hstab hrad

/-- **Single-mode non-resonant Hopf bifurcation at critical delay `τ₀`**:
if `e` is a positive equilibrium, `i ω₀` (`0 < ω₀`) is a purely imaginary root of
`posCharPoly p e τ₀` satisfying `CondH4 p e τ₀ ω₀`, and the non-resonance condition
`posCharPoly p e τ₀ (i n ω₀) ≠ 0` holds for all `n ≠ 1`, then a smooth small-amplitude family of
non-constant periodic solutions `x(t)` of the nonlinear delayed system
`x'(t) = sitField p (x t) (x (t - τ))` bifurcates from `e` near `(τ₀, ω₀)` (staying strictly inside
the positive octant for sufficiently small amplitude). -/
theorem positiveEq_hopf_periodic_branch_of_nonres {p : Parameters} {e : Fin 3 → ℝ}
    (he : IsPositiveEq p e) {τ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hroot : posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0)
    (hH4 : CondH4 p e τ₀ ω₀)
    (hnonres : ∀ n : ℕ, n ≠ 1 → posCharPoly p e τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ)) ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (x : ℝ → Fin 3 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic x (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧
          (∀ t : ℝ, ‖x t - e‖ ≤ C * ε) ∧
          (∀ t : ℝ, 0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2) ∧
          IsSitDdeSol p τ x ∧
          (∀ t : ℝ, HasDerivAt x (sitField p (x t) (x (t - τ))) t) := by
  have he_pos := (isPositiveEq_iff p e).mp he
  have hD1 : 1 + e 0 ≠ 0 := by linarith [he_pos.2.1]
  have hD : 1 + e 0 + e 1 + e 2 ≠ 0 := by linarith [he_pos.2.1, he_pos.2.2.1, he_pos.2.2.2]
  have hdet_eq : ∀ τ : ℝ, ∀ z : ℂ,
      (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ z).det = posCharPoly p e τ z := by
    intro τ z
    rw [← discreteDelayCharFun_sitJac_eq, congrFun (ODE.discreteDelayCharFun_def _ _ _) z]
    rfl
  obtain ⟨_, hdz_ne, _, hspeed, _, _⟩ := transversality_of_condH4 hω₀.ne' hroot hH4
  let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  have hdet_z : (fun z ↦ (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ₀ z).det) =
      posCharPoly p e τ₀ := funext (hdet_eq τ₀)
  have hdet_tau : (fun τ ↦ (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ z₀).det) =
      fun τ ↦ posCharPoly p e τ z₀ := funext fun τ ↦ hdet_eq τ z₀
  have hsimple :
      deriv (fun z ↦ (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ₀ z).det) z₀ ≠ 0 := by
    rw [hdet_z, (hasDerivAt_posCharPoly_z p e τ₀ z₀).deriv]
    exact hdz_ne
  have htrans :
      (-(deriv (fun τ ↦ (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ z₀).det) τ₀) /
        deriv (fun z ↦ (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ₀ z).det) z₀).re ≠
        0 := by
    rw [hdet_tau, hdet_z, (hasDerivAt_posCharPoly_tau p e z₀ τ₀).deriv,
      (hasDerivAt_posCharPoly_z p e τ₀ z₀).deriv]
    exact hspeed.ne'
  let N : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun uv ↦ sitRem p e uv.1 uv.2
  obtain ⟨ε₁, hε₁, C, hC, hbranch⟩ :=
    ODE.exists_hopf_periodic_branch_discreteDelay (sitJac0 p e) (sitJac1 p e) hω₀ N
      (analyticAt_sitRem p hD1 hD) (sitRem_zero_zero p e) (fderiv_sitRem_zero p hD1 hD)
      (by rw [hdet_eq]; exact hroot) hsimple htrans
      (fun n hn ↦ by rw [hdet_eq]; exact hnonres n hn)
  let m_min : ℝ := min (e 0) (min (e 1) (e 2))
  have hm_pos : 0 < m_min := lt_min he_pos.2.1 (lt_min he_pos.2.2.1 he_pos.2.2.2)
  let ε₀ : ℝ := min ε₁ (m_min / (2 * C))
  refine ⟨ε₀, lt_min hε₁ (by positivity), C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨τ, ω, u, hω, hτ_bd, hω_bd, hper_u, hnc_u, hnorm_u, hderiv_u⟩ :=
    hbranch ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  let x : ℝ → Fin 3 → ℝ := fun t ↦ e + u t
  have hCε_lt : C * ε < m_min / 2 := by
    have hlt := mul_lt_mul_of_pos_left (hε.2.trans_le (min_le_right _ _)) hC
    have heq : C * (m_min / (2 * C)) = m_min / 2 := by field_simp [hC.ne']
    linarith
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (sitField p (x t) (x (t - τ))) t := fun t ↦ by
    have hd := (hderiv_u t).const_add e
    have hrhs : sitJac0 p e *ᵥ u t + sitJac1 p e *ᵥ u (t - τ) + N (u t, u (t - τ)) =
        sitField p (x t) (x (t - τ)) := by
      dsimp [x, N]
      rw [sitField_shift_rem, (isEquilibrium_iff p e).mp he_pos.1, zero_add]
    rwa [hrhs] at hd
  have hx_cont : Continuous x :=
    continuous_const.add (continuous_iff_continuousAt.mpr fun t ↦ (hderiv_u t).continuousAt)
  refine ⟨τ, ω, x, hω, hτ_bd, hω_bd,
    fun t ↦ by simp [x, hper_u t],
    let ⟨t₁, t₂, hne⟩ := hnc_u; ⟨t₁, t₂, fun h ↦ hne (add_left_cancel h)⟩,
    fun t ↦ by simpa [x] using hnorm_u t,
    fun t ↦ ?_,
    (isSitDdeSol_iff p τ x).mpr ⟨hx_cont.continuousOn, fun t _ ↦ hx_deriv t⟩,
    hx_deriv⟩
  have hc (i : Fin 3) : -C * ε ≤ u t i := by
    have h1 := (abs_le.mp ((norm_le_pi_norm (u t) i).trans (hnorm_u t))).1
    linarith
  have he0_ge : m_min ≤ e 0 := min_le_left _ _
  have he1_ge : m_min ≤ e 1 := (min_le_right _ _).trans (min_le_left _ _)
  have he2_ge : m_min ≤ e 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨by dsimp [x]; linarith [hc 0], by dsimp [x]; linarith [hc 1],
    by dsimp [x]; linarith [hc 2]⟩

private lemma posCharPoly_imag_ne_zero_of_gt (p : Parameters) (e : Fin 3 → ℝ) (τ y : ℝ)
    (hy : |delta1 p e| + |delta2 p e| + |delta3 p e| + |delta4 p e| + |delta5 p e| +
        |delta6 p e| + |delta7 p e| + 1 < y) :
    posCharPoly p e τ (Complex.I * (y : ℂ)) ≠ 0 := by
  let z : ℂ := Complex.I * (y : ℂ)
  have hy_gt_one : 1 < y := by
    linarith [abs_nonneg (delta1 p e), abs_nonneg (delta2 p e), abs_nonneg (delta3 p e),
      abs_nonneg (delta4 p e), abs_nonneg (delta5 p e), abs_nonneg (delta6 p e),
      abs_nonneg (delta7 p e)]
  have hy_pos : 0 < y := by linarith
  have hz_norm : ‖z‖ = y := by simp [z, abs_of_pos hy_pos]
  have hexp1 : ‖Complex.exp (-z * (τ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, (by simp [z] : (-z * (τ : ℂ)).re = 0), Real.exp_zero]
  have hexp2 : ‖Complex.exp (-2 * z * (τ : ℂ))‖ = 1 := by
    have heq : -2 * z * (τ : ℂ) = (-(2 * y * τ) : ℝ) * Complex.I := by dsimp [z]; push_cast; ring
    rw [Complex.norm_exp, heq]; simp
  let rem : ℂ := (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2 +
    ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) +
    ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ))
  have hy_le_sq : y ≤ y ^ 2 := by nlinarith
  have hone_le_sq : 1 ≤ y ^ 2 := by nlinarith
  have h1 : ‖(delta1 p e : ℂ)‖ ≤ |delta1 p e| * y ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (delta1 p e)]
  have h2 : ‖(delta2 p e : ℂ) * z‖ ≤ |delta2 p e| * y ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz_norm]; nlinarith [abs_nonneg (delta2 p e)]
  have h3 : ‖(delta3 p e : ℂ) * z ^ 2‖ = |delta3 p e| * y ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm]
  have h45 : ‖((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ))‖ ≤
      (|delta4 p e| + |delta5 p e|) * y ^ 2 := by
    rw [norm_mul, hexp1, mul_one]
    have ha : ‖(delta4 p e : ℂ) * z‖ ≤ |delta4 p e| * y ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz_norm]
      nlinarith [abs_nonneg (delta4 p e)]
    have hb : ‖(delta5 p e : ℂ)‖ ≤ |delta5 p e| * y ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (delta5 p e)]
    exact (norm_add_le _ _).trans (by linarith)
  have h67 : ‖((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ))‖ ≤
      (|delta6 p e| + |delta7 p e|) * y ^ 2 := by
    rw [norm_mul, hexp2, mul_one]
    have ha : ‖(delta6 p e : ℂ) * z‖ ≤ |delta6 p e| * y ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz_norm]
      nlinarith [abs_nonneg (delta6 p e)]
    have hb : ‖(delta7 p e : ℂ)‖ ≤ |delta7 p e| * y ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (delta7 p e)]
    exact (norm_add_le _ _).trans (by linarith)
  have hrem_le : ‖rem‖ ≤ (|delta1 p e| + |delta2 p e| + |delta3 p e| + |delta4 p e| +
      |delta5 p e| + |delta6 p e| + |delta7 p e|) * y ^ 2 := by
    have htri1 := norm_add_le
      ((delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2 +
        ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)))
      (((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ)))
    have htri2 := norm_add_le
      ((delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2)
      (((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)))
    have htri3 := norm_add_le ((delta1 p e : ℂ) + (delta2 p e : ℂ) * z) ((delta3 p e : ℂ) * z ^ 2)
    have htri4 := norm_add_le (delta1 p e : ℂ) ((delta2 p e : ℂ) * z)
    dsimp [rem]; linarith
  intro hzero
  have hsum : z ^ 3 + rem = 0 := by
    rwa [show posCharPoly p e τ z = z ^ 3 + rem by rw [posCharPoly_apply]; dsimp [rem]; ring]
      at hzero
  have hnorm_eq : y ^ 3 = ‖rem‖ := by
    have h := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hsum)
    rwa [norm_pow, hz_norm, norm_neg] at h
  linarith [mul_lt_mul_of_pos_right hy (sq_pos_of_pos hy_pos), pow_succ' y 2]

/-- **Theorem 3(ii) (`thm:mvt`(ii)): Nonlinear Hopf bifurcation at critical delay `τ₀`**:
under `(H1)`–`(H5)` — i.e., if `e` is a positive equilibrium satisfying `CondH2 p e`, `i ω₀`
(`0 < ω₀`) is a purely imaginary root of `posCharPoly p e τ₀`, and every resonant positive harmonic
`m * ω₀` (`1 ≤ m`) that is also a purely imaginary root at `τ₀` satisfies `CondH4 p e τ₀ (m * ω₀)` —
a small-amplitude family of non-constant positive periodic solutions `x(t)` of the nonlinear delayed
system `x'(t) = sitField p (x t) (x (t - τ))` bifurcates from `e` near `(τ₀, ω₀)` (with zero
external non-resonance hypothesis required). -/
theorem positiveEq_hopf_periodic_branch {p : Parameters} {e : Fin 3 → ℝ}
    (he : IsPositiveEq p e) (hH2 : CondH2 p e) {τ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hroot : posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0)
    (hH4 : ∀ m : ℕ, 1 ≤ m →
      posCharPoly p e τ₀ (Complex.I * (((m : ℝ) * ω₀ : ℝ) : ℂ)) = 0 →
      CondH4 p e τ₀ ((m : ℝ) * ω₀)) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (x : ℝ → Fin 3 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic x (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧
          (∀ t : ℝ, ‖x t - e‖ ≤ C * ε) ∧
          (∀ t : ℝ, 0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2) ∧
          IsSitDdeSol p τ x ∧
          (∀ t : ℝ, HasDerivAt x (sitField p (x t) (x (t - τ))) t) := by
  classical
  let B : ℝ := |delta1 p e| + |delta2 p e| + |delta3 p e| + |delta4 p e| + |delta5 p e| +
    |delta6 p e| + |delta7 p e| + 1
  let N_max : ℕ := Nat.ceil (B / ω₀) + 1
  have hm_le_N : ∀ m : ℕ,
      posCharPoly p e τ₀ (Complex.I * (((m : ℝ) * ω₀ : ℝ) : ℂ)) = 0 → m ≤ N_max := by
    intro m hm_zero
    by_contra hgt
    have hm_ge : N_max + 1 ≤ m := Nat.lt_of_not_ge hgt
    have hm_cast : ((Nat.ceil (B / ω₀) + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    push_cast at hm_cast
    have hB_lt : B < (m : ℝ) * ω₀ := (div_lt_iff₀ hω₀).mp (by linarith [Nat.le_ceil (B / ω₀)])
    exact posCharPoly_imag_ne_zero_of_gt p e τ₀ ((m : ℝ) * ω₀) hB_lt hm_zero
  let S : Finset ℕ := (Finset.Icc 1 N_max).filter fun m ↦
    posCharPoly p e τ₀ (Complex.I * (((m : ℝ) * ω₀ : ℝ) : ℂ)) = 0
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 _⟩, by simpa using hroot⟩
  let mStar : ℕ := S.max' ⟨1, h1_mem⟩
  have hmStar_mem : mStar ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  have hmStar_ge : 1 ≤ mStar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmStar_mem).1).1
  have hmStar_pos_R : (0 : ℝ) < (mStar : ℝ) := by exact_mod_cast hmStar_ge
  have hmStar_ge_R : (1 : ℝ) ≤ (mStar : ℝ) := by exact_mod_cast hmStar_ge
  have hmStar_root : posCharPoly p e τ₀ (Complex.I * (((mStar : ℝ) * ω₀ : ℝ) : ℂ)) = 0 :=
    (Finset.mem_filter.mp hmStar_mem).2
  let ωStar : ℝ := (mStar : ℝ) * ω₀
  have hωStar_pos : 0 < ωStar := mul_pos hmStar_pos_R hω₀
  have hnonres_star : ∀ n : ℕ, n ≠ 1 →
      posCharPoly p e τ₀ (Complex.I * ((n : ℝ) * (ωStar : ℂ))) ≠ 0 := by
    intro n hn1 hzero
    rcases eq_or_ne n 0 with rfl | hn0
    · exact posCharPoly_zero_ne_zero_of_condH2 p e hH2 τ₀ (by simpa using hzero)
    · have hn_ge_two : 2 ≤ n := by omega
      have hnm_gt : mStar < n * mStar := by nlinarith
      have hzero_cast :
          posCharPoly p e τ₀ (Complex.I * ((((n * mStar : ℕ) : ℝ) * ω₀ : ℝ) : ℂ)) = 0 := by
        simpa [ωStar, Nat.cast_mul, mul_assoc] using hzero
      have hnm_mem : n * mStar ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le_N (n * mStar) hzero_cast⟩, hzero_cast⟩
      exact absurd (Finset.le_max' S (n * mStar) hnm_mem) (not_le_of_gt hnm_gt)
  obtain ⟨ε₀, hε₀, C, hC, hbranch⟩ := positiveEq_hopf_periodic_branch_of_nonres he hωStar_pos
    hmStar_root (hH4 mStar hmStar_ge hmStar_root) hnonres_star
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨τ, ω', x, hω', hτ_bd, hω'_bd, hper', hnc, hnorm, hoct, hdde, hderiv⟩ := hbranch ε hε
  let ω : ℝ := ω' / (mStar : ℝ)
  have hω_pos : 0 < ω := div_pos hω' hmStar_pos_R
  have hCε_pos : 0 ≤ C * ε := mul_nonneg hC.le hε.1.le
  have hω_bd : |ω - ω₀| ≤ C * ε := by
    have hdiff : ω - ω₀ = (ω' - ωStar) / (mStar : ℝ) := by
      dsimp [ω, ωStar]; field_simp [hmStar_pos_R.ne']
    rw [hdiff, abs_div, abs_of_pos hmStar_pos_R]
    calc |ω' - ωStar| / (mStar : ℝ)
      _ ≤ (C * ε) / (mStar : ℝ) := div_le_div_of_nonneg_right hω'_bd hmStar_pos_R.le
      _ ≤ (C * ε) / 1 := div_le_div_of_nonneg_left hCε_pos zero_lt_one hmStar_ge_R
      _ = C * ε := div_one _
  have hper : Function.Periodic x (2 * Real.pi / ω) := by
    have hmul : 2 * Real.pi / ω = (mStar : ℝ) * (2 * Real.pi / ω') := by
      dsimp [ω]; field_simp [hmStar_pos_R.ne', hω'.ne']
    rw [hmul]; simpa using hper'.nat_mul mStar
  exact ⟨τ, ω, x, hω_pos, hτ_bd, hω_bd, hper, hnc, hnorm, hoct, hdde, hderiv⟩

end MainTheoremMVT

section PolynomialCondH4

/-- Polynomial numerator `P(m)` such that at any critical delay where `cos(τ ω) = Nc / D` and
`sin(τ ω) = ω Ns₀ / D` (`m = ω²`), `exactRho1 * exactRho3 + exactRho2 * exactRho4 =
(m / D²) * exactTransversalityPoly p e m`. -/
def exactTransversalityPoly (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  let D := imagDenom p e m
  let Nc := imagCosNum p e m
  let Ns0 := imagSinFactor p e m
  (2 * delta7 p e * Ns0 - 2 * delta6 p e * Nc - delta4 p e * D) *
      ((delta2 p e + delta6 p e - 3 * m) * Nc - 2 * delta3 p e * m * Ns0 + delta4 p e * D) +
    (2 * delta6 p e * m * Ns0 + 2 * delta7 p e * Nc + delta5 p e * D) *
      ((delta2 p e - delta6 p e - 3 * m) * Ns0 + 2 * delta3 p e * Nc)

lemma exactTransversalityPoly_def (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    exactTransversalityPoly p e m =
      (2 * delta7 p e * imagSinFactor p e m - 2 * delta6 p e * imagCosNum p e m -
          delta4 p e * imagDenom p e m) *
        ((delta2 p e + delta6 p e - 3 * m) * imagCosNum p e m -
          2 * delta3 p e * m * imagSinFactor p e m + delta4 p e * imagDenom p e m) +
      (2 * delta6 p e * m * imagSinFactor p e m + 2 * delta7 p e * imagCosNum p e m +
          delta5 p e * imagDenom p e m) *
        ((delta2 p e - delta6 p e - 3 * m) * imagSinFactor p e m +
          2 * delta3 p e * imagCosNum p e m) := by
  rfl

/-- Exact polynomial reduction of `exactRho1 * exactRho3 + exactRho2 * exactRho4` at any purely
imaginary root `i ω` with `imagDenom p e (ω ^ 2) ≠ 0`. -/
theorem exactRho_sum_eq_poly (p : Parameters) (e : Fin 3 → ℝ) {τ ω : ℝ}
    (hD : imagDenom p e (ω ^ 2) ≠ 0)
    (hz : posCharPoly p e τ (Complex.I * (ω : ℂ)) = 0) :
    exactRho1 p e τ ω * exactRho3 p e τ ω + exactRho2 p e τ ω * exactRho4 p e τ ω =
      ω ^ 2 / imagDenom p e (ω ^ 2) ^ 2 * exactTransversalityPoly p e (ω ^ 2) := by
  obtain ⟨hc, hs⟩ := cos_sin_eq_of_posCharPoly_imag_eq_zero p e hD hz
  rw [exactRho1_def, exactRho2_def, exactRho3_def, exactRho4_def, hc, hs, imagSinNum_def,
    exactTransversalityPoly_def]
  field_simp [hD]

end PolynomialCondH4

section HopfWitness

private lemma hopfWitness_deltas :
    let p := hopfWitnessParameters; let e := hopfWitnessEq
    delta1 p e = 19 / 16 ∧ delta2 p e = 83 / 16 ∧ delta3 p e = 11 / 2 ∧
      delta4 p e = 3 / 32 ∧ delta5 p e = 1 ∧ delta6 p e = -1 / 8 ∧ delta7 p e = -1 / 2 := by
  simp only [delta1_def, delta2_def, delta3_def, delta4_def, delta5_def, delta6_def, delta7_def,
    coeffA2_def, coeffA3_def, coeffA4_def, coeffB4_def, coeffB6_def, coeffB7_def, coeffC2_def,
    coeffC3_def, coeffC4_def, coeffC8_def, hopfWitnessParameters_def, hopfWitnessEq_def]
  norm_num

/-- `hopfWitnessParameters` and `hopfWitnessEq` satisfy `CondH2` and have strictly positive
`repairedGamma1`–`repairedGamma5` and strictly negative `repairedGamma6 = -98415 / 65536`. -/
theorem hopfWitness_condH2_and_gammas :
    let p := hopfWitnessParameters; let e := hopfWitnessEq
    CondH2 p e ∧ 0 ≤ repairedGamma1 p e ∧ 0 ≤ repairedGamma2 p e ∧ 0 ≤ repairedGamma3 p e ∧
      0 ≤ repairedGamma4 p e ∧ 0 ≤ repairedGamma5 p e ∧ repairedGamma6 p e < 0 := by
  intro p e
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := hopfWitness_deltas
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condH2_iff]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  · rw [repairedGamma1_def]; dsimp [p, e]; rw [hd2, hd3]; norm_num
  · rw [repairedGamma2_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd6]; norm_num
  · rw [repairedGamma3_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  · rw [repairedGamma4_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  · rw [repairedGamma5_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  · rw [repairedGamma6_def]; dsimp [p, e]; rw [hd1, hd5, hd7]; norm_num

private lemma hopfWitness_imagDenom_pos {m : ℝ} (hm : 0 ≤ m) :
    0 < imagDenom hopfWitnessParameters hopfWitnessEq m := by
  obtain ⟨hd1, hd2, hd3, _, _, hd6, hd7⟩ := hopfWitness_deltas
  have heq : imagDenom hopfWitnessParameters hopfWitnessEq m =
      m ^ 3 + (159 / 8) * m ^ 2 + (3541 / 256) * m + 297 / 256 := by
    rw [imagDenom_def, hd1, hd2, hd3, hd6, hd7]; ring
  rw [heq]; positivity

private lemma hopfWitness_transversalityPoly_pos {m : ℝ} (hm : 0 ≤ m) :
    0 < exactTransversalityPoly hopfWitnessParameters hopfWitnessEq m := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := hopfWitness_deltas
  have heq : exactTransversalityPoly hopfWitnessParameters hopfWitnessEq m =
      (9 / 512) * m ^ 6 + (28815 / 8192) * m ^ 5 + (13435547 / 131072) * m ^ 4 +
        (1706497213 / 2097152) * m ^ 3 + (519989787 / 1048576) * m ^ 2 +
        (19617819363 / 67108864) * m + 4656131991 / 67108864 := by
    rw [exactTransversalityPoly_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
      hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    ring
  rw [heq]; positivity

/-- Existence and uniqueness of the positive imaginary-root frequency `ω₀` for
`(hopfWitnessParameters, hopfWitnessEq)` (`ω₀ ^ 2 ∈ (43 / 1000, 11 / 250)`). -/
theorem hopfWitness_exists_unique_pos_freq :
    let p := hopfWitnessParameters; let e := hopfWitnessEq
    ∃! ω₀ : ℝ, 0 < ω₀ ∧ repairedSextic p e (ω₀ ^ 2) = 0 := by
  intro p e
  obtain ⟨_, hg1, hg2, hg3, hg4, hg5, _⟩ := hopfWitness_condH2_and_gammas
  have hmono := strictMonoOn_repairedSextic_of_nonneg p e hg1 hg2 hg3 hg4 hg5
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := hopfWitness_deltas
  have hlo : repairedSextic p e (43 / 1000) < 0 := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def]
    dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  have hhi : 0 < repairedSextic p e (11 / 250) := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def]
    dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  obtain ⟨m₀, hm₀_mem, hm₀_zero⟩ :=
    intermediate_value_Ioo (by norm_num : (43 / 1000 : ℝ) ≤ 11 / 250)
      (continuous_repairedSextic p e).continuousOn ⟨hlo, hhi⟩
  have hm₀_pos : 0 < m₀ := lt_trans (by norm_num) hm₀_mem.1
  refine ⟨Real.sqrt m₀, ⟨Real.sqrt_pos.mpr hm₀_pos, by rwa [Real.sq_sqrt hm₀_pos.le]⟩, ?_⟩
  rintro ω ⟨hω_pos, hω_zero⟩
  have hsq_eq : ω ^ 2 = m₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hmono (sq_nonneg ω) hm₀_pos.le hlt)
        (by rw [hω_zero, hm₀_zero]; exact lt_irrefl 0)
    · exact absurd (hmono hm₀_pos.le (sq_nonneg ω) hgt)
        (by rw [hω_zero, hm₀_zero]; exact lt_irrefl 0)
  rw [← Real.sqrt_sq hω_pos.le, hsq_eq]

/-- **Intended-domain instantiation of Theorem 3(i)**: for `(hopfWitnessParameters, hopfWitnessEq)`
and the unique positive root `ω₀` of `repairedSextic` (`τ₀ = criticalDelay ... ω₀ 0 > 0`),
`hopfWitnessEq` is locally exponentially asymptotically stable for the nonlinear DDE on `[0, τ₀)`.
-/
theorem hopfWitness_dde_localExpDecay_below_tau0 :
    let p := hopfWitnessParameters; let e := hopfWitnessEq
    ∃ ω₀ > 0, repairedSextic p e (ω₀ ^ 2) = 0 ∧
      0 < criticalDelay p e ω₀ 0 ∧
      ∀ τ ∈ Ico 0 (criticalDelay p e ω₀ 0), ∀ {rad : ℝ}, 0 < rad →
        ∃ δ ∈ Ioo (0 : ℝ) rad, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
          ∀ {x : ℝ → Fin 3 → ℝ} {M₀ : ℝ},
            IsSitDdeSol p τ x → 0 ≤ M₀ → M₀ < δ → (∀ s ∈ Icc (-τ) 0, ‖x s - e‖ ≤ M₀) →
            ∀ t ≥ (0 : ℝ), ‖x t - e‖ < rad ∧ ‖x t - e‖ ≤ K * M₀ * Real.exp (-α * t) := by
  intro p e
  obtain ⟨ω₀, ⟨hω₀, hF₀⟩, huniq⟩ := hopfWitness_exists_unique_pos_freq
  have hH2 := hopfWitness_condH2_and_gammas.1
  have hD₀ : imagDenom p e (ω₀ ^ 2) ≠ 0 := (hopfWitness_imagDenom_pos (sq_nonneg ω₀)).ne'
  have hτ₀_pos := criticalDelay_pos_of_condH2 hH2 hω₀ hD₀ hF₀ 0
  refine ⟨ω₀, hω₀, hF₀, hτ₀_pos, fun τ hτ {rad} hrad ↦ ?_⟩
  refine positiveEq_dde_localExpDecay_below_tau0 hopfWitnessEq_isPositiveEq hH2 hτ.1
    (fun s hs ω hω hzero ↦ ?_) hrad
  have hD : imagDenom p e (ω ^ 2) ≠ 0 := (hopfWitness_imagDenom_pos (sq_nonneg ω)).ne'
  have hF : repairedSextic p e (ω ^ 2) = 0 :=
    (exists_tau_posCharPoly_imag_eq_zero_iff p e hω.ne' hD).mp ⟨s, hzero⟩
  have hω_eq : ω = ω₀ := huniq ω ⟨hω, hF⟩
  subst hω_eq
  exact not_posCharPoly_imag_eq_zero_of_lt_criticalDelay hs.1 hω₀ hD₀ hF₀
    (lt_of_le_of_lt hs.2 hτ.2) hzero

/-- **Intended-domain instantiation of Theorem 3(ii)**: `(hopfWitnessParameters, hopfWitnessEq)`
satisfies all standing hypotheses (`IsPositive`, `H1`, `IsPositiveEq`, `CondH2`, and `CondH4`) and
undergoes a genuine nonlinear periodic Hopf bifurcation at every critical delay
`τ_j = criticalDelay hopfWitnessParameters hopfWitnessEq ω₀ j` (`j : ℕ`). -/
theorem hopfWitness_hopf_periodic_branch :
    let p := hopfWitnessParameters; let e := hopfWitnessEq
    p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ IsPositiveEq p e ∧ CondH2 p e ∧
      ∃ ω₀ > 0, repairedSextic p e (ω₀ ^ 2) = 0 ∧
        ∀ j : ℕ,
          let τ₀ := criticalDelay p e ω₀ j
          0 < τ₀ ∧ CondH4 p e τ₀ ω₀ ∧
            ∃ ε₀ > 0, ∃ C > 0,
              ∀ ε ∈ Ioo (0 : ℝ) ε₀,
                ∃ (τ ω : ℝ) (x : ℝ → Fin 3 → ℝ),
                  0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
                  Function.Periodic x (2 * Real.pi / ω) ∧
                  (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧
                  (∀ t : ℝ, ‖x t - e‖ ≤ C * ε) ∧
                  (∀ t : ℝ, 0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2) ∧
                  IsSitDdeSol p τ x ∧
                  (∀ t : ℝ, HasDerivAt x (sitField p (x t) (x (t - τ))) t) := by
  intro p e
  obtain ⟨hp, hH1⟩ := hopfWitnessParameters_isPositive_and_H1
  have hH2 := hopfWitness_condH2_and_gammas.1
  obtain ⟨ω₀, ⟨hω₀, hF₀⟩, _⟩ := hopfWitness_exists_unique_pos_freq
  have hD₀_pos := hopfWitness_imagDenom_pos (sq_nonneg ω₀)
  refine ⟨hp, hH1, hopfWitnessEq_isPositiveEq, hH2, ω₀, hω₀, hF₀, fun j ↦ ?_⟩
  intro τ₀
  have hτ₀_pos : 0 < τ₀ := criticalDelay_pos_of_condH2 hH2 hω₀ hD₀_pos.ne' hF₀ j
  have hroot : posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0 :=
    posCharPoly_imag_criticalDelay_eq_zero hω₀.ne' hD₀_pos.ne' hF₀ j
  have hH4_all : ∀ m : ℕ, 1 ≤ m →
      posCharPoly p e τ₀ (Complex.I * (((m : ℝ) * ω₀ : ℝ) : ℂ)) = 0 →
      CondH4 p e τ₀ ((m : ℝ) * ω₀) := by
    intro m hm hm_zero
    have hm_pos : 0 < (m : ℝ) * ω₀ := mul_pos (by exact_mod_cast hm) hω₀
    have hDm_pos := hopfWitness_imagDenom_pos (sq_nonneg ((m : ℝ) * ω₀))
    rw [condH4_iff, exactRho_sum_eq_poly p e hDm_pos.ne' hm_zero]
    exact mul_pos (div_pos (sq_pos_of_pos hm_pos) (sq_pos_of_pos hDm_pos))
      (hopfWitness_transversalityPoly_pos (sq_nonneg ((m : ℝ) * ω₀)))
  have hH4_one : CondH4 p e τ₀ ω₀ := by simpa using hH4_all 1 le_rfl (by simpa using hroot)
  exact ⟨hτ₀_pos, hH4_one,
    positiveEq_hopf_periodic_branch hopfWitnessEq_isPositiveEq hH2 hω₀ hroot hH4_all⟩

end HopfWitness

section Section5Counterexamples

private lemma standing_ones_of_coords (p : Parameters)
    (hp : 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.r ∧ 0 < p.ξ₁ ∧ 0 < p.ξ₂ ∧ 0 < p.ξ₃)
    (hH1 : p.ξ₁ < p.ξ₃)
    (h0 : sitOdeField p ![1, 1, 1] 0 = 0)
    (h1 : sitOdeField p ![1, 1, 1] 1 = 0)
    (h2 : sitOdeField p ![1, 1, 1] 2 = 0) :
    p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ IsPositiveEq p ![1, 1, 1] := by
  refine ⟨(Parameters.isPositive_iff p).mpr hp, hH1, ?_⟩
  rw [isPositiveEq_iff, isEquilibrium_iff_coords]
  exact ⟨⟨h0, h1, h2⟩, by norm_num, by norm_num, by norm_num⟩

/-- **Section 5 Erratum 1 Counterexample (Unconditional `Re((dλ/dτ)⁻¹) > 0` in `thm:bigthm`)**:
`p = ⟨1, 3/4, 3/2, 23, 2, 1/8, 9/4⟩` and `e = ![1, 1, 1]` satisfy `p.IsPositive`, `p.ξ₁ < p.ξ₃`,
`IsPositiveEq p e`, and `CondH2 p e`, yet admit a positive frequency `ω₀ > 0` and critical delay
`τ₀ > 0` where `posCharPoly p e τ₀ (i ω₀) = 0`, `¬ CondH4 p e τ₀ ω₀`, and
`(-posCharDerivZ p e τ₀ (i ω₀) / posCharDerivTau p e τ₀ (i ω₀)).re < 0`. -/
theorem counterexample_bigthm_unconditional_transversality :
    let p : Parameters := ⟨1, 3 / 4, 3 / 2, 23, 2, 1 / 8, 9 / 4⟩
    let e : Fin 3 → ℝ := ![1, 1, 1]
    p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ IsPositiveEq p e ∧ CondH2 p e ∧
      ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧
        posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
        ¬ CondH4 p e τ₀ ω₀ ∧
        (-posCharDerivZ p e τ₀ (Complex.I * (ω₀ : ℂ)) /
            posCharDerivTau p e τ₀ (Complex.I * (ω₀ : ℂ))).re < 0 := by
  intro p e
  obtain ⟨hp, hH1, he⟩ := standing_ones_of_coords p (by norm_num [p]) (by norm_num [p])
    (by simp [sitOdeField_zero, p]; norm_num) (by simp [sitOdeField_one, p]; norm_num)
    (by simp [sitOdeField_two, p]; norm_num)
  have hd : delta1 p e = -511 / 128 ∧ delta2 p e = -53 / 16 ∧ delta3 p e = 5 / 2 ∧
      delta4 p e = -27 / 32 ∧ delta5 p e = 419 / 256 ∧ delta6 p e = 63 / 8 ∧
      delta7 p e = 63 / 16 := by
    simp only [delta1_def, delta2_def, delta3_def, delta4_def, delta5_def, delta6_def, delta7_def,
      coeffA2_def, coeffA3_def, coeffA4_def, coeffB4_def, coeffB6_def, coeffB7_def, coeffC2_def,
      coeffC3_def, coeffC4_def, coeffC8_def]; norm_num [p, e]
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := hd
  have hH2 : CondH2 p e := by
    rw [condH2_iff, hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  have hlo : repairedSextic p e (9 / 20) < 0 := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
      hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    norm_num
  have hhi : 0 < repairedSextic p e (47 / 100) := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
      hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    norm_num
  obtain ⟨m₀, hm₀_mem, hm₀_zero⟩ := intermediate_value_Ioo (by norm_num : (9 / 20 : ℝ) ≤ 47 / 100)
    (continuous_repairedSextic p e).continuousOn ⟨hlo, hhi⟩
  have hm₀_pos : 0 < m₀ := lt_trans (by norm_num) hm₀_mem.1
  let ω₀ : ℝ := Real.sqrt m₀
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr hm₀_pos
  have hω₀_sq : ω₀ ^ 2 = m₀ := Real.sq_sqrt hm₀_pos.le
  have hD_neg : imagDenom p e m₀ < 0 := by
    have heq : imagDenom p e m₀ =
        m₀ ^ 3 + (103 / 8) * m₀ ^ 2 - (7957 / 256) * m₀ + 7105 / 16384 := by
      rw [imagDenom_def, hd1, hd2, hd3, hd6, hd7]; ring
    rw [heq]
    have hm2 : m₀ ^ 2 < (47 / 100) ^ 2 := pow_lt_pow_left₀ hm₀_mem.2 hm₀_pos.le (by decide)
    have hm3 : m₀ ^ 3 < (47 / 100) ^ 3 := pow_lt_pow_left₀ hm₀_mem.2 hm₀_pos.le (by decide)
    linarith [hm₀_mem.1]
  have hD_ne : imagDenom p e (ω₀ ^ 2) ≠ 0 := by rw [hω₀_sq]; exact hD_neg.ne
  have hF₀ : repairedSextic p e (ω₀ ^ 2) = 0 := by rwa [hω₀_sq]
  let τ₀ : ℝ := criticalDelay p e ω₀ 0
  have hτ₀_pos : 0 < τ₀ := criticalDelay_pos_of_condH2 hH2 hω₀_pos hD_ne hF₀ 0
  have hroot : posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0 :=
    posCharPoly_imag_criticalDelay_eq_zero hω₀_pos.ne' hD_ne hF₀ 0
  have hP_neg : exactTransversalityPoly p e m₀ < 0 := by
    have heq : exactTransversalityPoly p e m₀ =
        (729 / 512) * m₀ ^ 6 + (4533267 / 65536) * m₀ ^ 5 + (76280423 / 524288) * m₀ ^ 4 -
          (16149351623 / 16777216) * m₀ ^ 3 - (2419725491517 / 1073741824) * m₀ ^ 2 +
          (48619020860687 / 4294967296) * m₀ - 1434170723492885 / 137438953472 := by
      rw [exactTransversalityPoly_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
        hd1, hd2, hd3, hd4, hd5, hd6, hd7]
      ring
    rw [heq]
    have hm4 : m₀ ^ 4 < 1 := pow_lt_one₀ hm₀_pos.le (by linarith [hm₀_mem.2]) (by decide)
    have hm5 : m₀ ^ 5 < 1 := pow_lt_one₀ hm₀_pos.le (by linarith [hm₀_mem.2]) (by decide)
    have hm6 : m₀ ^ 6 < 1 := pow_lt_one₀ hm₀_pos.le (by linarith [hm₀_mem.2]) (by decide)
    have hm2_nn : 0 ≤ m₀ ^ 2 := sq_nonneg m₀
    have hm3_nn : 0 ≤ m₀ ^ 3 := pow_nonneg hm₀_pos.le 3
    linarith [hm₀_mem.2]
  have hsum_neg : exactRho1 p e τ₀ ω₀ * exactRho3 p e τ₀ ω₀ +
      exactRho2 p e τ₀ ω₀ * exactRho4 p e τ₀ ω₀ < 0 := by
    rw [exactRho_sum_eq_poly p e hD_ne hroot, hω₀_sq]
    exact mul_neg_of_pos_of_neg (div_pos hm₀_pos (sq_pos_of_neg hD_neg)) hP_neg
  have hrho_pos : 0 < exactRho1 p e τ₀ ω₀ ^ 2 + exactRho2 p e τ₀ ω₀ ^ 2 := by
    by_contra hle; push Not at hle
    have hsq1 : 0 ≤ exactRho1 p e τ₀ ω₀ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ exactRho2 p e τ₀ ω₀ ^ 2 := sq_nonneg _
    have h1 : exactRho1 p e τ₀ ω₀ = 0 := sq_eq_zero_iff.mp (by linarith)
    have h2 : exactRho2 p e τ₀ ω₀ = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [h1, h2] at hsum_neg; norm_num at hsum_neg
  obtain ⟨_, hre_eq⟩ := inv_deriv_root_re_eq p e hω₀_pos.ne' hrho_pos.ne'
  refine ⟨hp, hH1, he, hH2, ω₀, hω₀_pos, τ₀, hτ₀_pos, hroot,
    fun hH4 ↦ not_lt_of_ge hsum_neg.le (condH4_iff p e τ₀ ω₀ |>.mp hH4), ?_⟩
  rw [hre_eq]
  exact div_neg_of_neg_of_pos hsum_neg hrho_pos

/-- **Section 5 Erratum 2 Counterexample (Sign reversal between `PaperCondH4` and `CondH4`)**:
`p = ⟨1, 3/2, 3/2, 23, 2, 1/4, 9/4⟩` and `e = ![1, 1, 1]` satisfy `p.IsPositive`, `p.ξ₁ < p.ξ₃`,
`IsPositiveEq p e`, and `CondH2 p e`, and admit a critical pair `(τ₀, ω₀)` where exact
`CondH4 p e τ₀ ω₀` holds (`> 0`) while printed `PaperCondH4 p e τ₀ ω₀` is strictly violated
(`paperRho1 * paperRho3 + paperRho2 * exactRho4 < 0`). -/
theorem counterexample_paperCondH4_sign_reversal :
    let p : Parameters := ⟨1, 3 / 2, 3 / 2, 23, 2, 1 / 4, 9 / 4⟩
    let e : Fin 3 → ℝ := ![1, 1, 1]
    p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ IsPositiveEq p e ∧ CondH2 p e ∧
      ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧
        posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
        CondH4 p e τ₀ ω₀ ∧
        paperRho1 p e τ₀ ω₀ * paperRho3 p e τ₀ ω₀ +
          paperRho2 p e τ₀ ω₀ * exactRho4 p e τ₀ ω₀ < 0 ∧
        ¬ PaperCondH4 p e τ₀ ω₀ := by
  intro p e
  obtain ⟨hp, hH1, he⟩ := standing_ones_of_coords p (by norm_num [p]) (by norm_num [p])
    (by simp [sitOdeField_zero, p]; norm_num) (by simp [sitOdeField_one, p]; norm_num)
    (by simp [sitOdeField_two, p]; norm_num)
  have hd : delta1 p e = -511 / 64 ∧ delta2 p e = -41 / 16 ∧ delta3 p e = 3 ∧
      delta4 p e = -27 / 32 ∧ delta5 p e = 419 / 128 ∧ delta6 p e = 63 / 8 ∧
      delta7 p e = 63 / 8 := by
    simp only [delta1_def, delta2_def, delta3_def, delta4_def, delta5_def, delta6_def, delta7_def,
      coeffA2_def, coeffA3_def, coeffA4_def, coeffB4_def, coeffB6_def, coeffB7_def, coeffC2_def,
      coeffC3_def, coeffC4_def, coeffC8_def]; norm_num [p, e]
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := hd
  have hH2 : CondH2 p e := by
    rw [condH2_iff, hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  have hlo : repairedSextic p e 2 < 0 := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
      hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    norm_num
  have hhi : 0 < repairedSextic p e (201 / 100) := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
      hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    norm_num
  obtain ⟨m₀, hm₀_mem, hm₀_zero⟩ := intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 201 / 100)
    (continuous_repairedSextic p e).continuousOn ⟨hlo, hhi⟩
  have hm₀_pos : 0 < m₀ := lt_trans (by norm_num) hm₀_mem.1
  obtain ⟨ω₀, hω₀_pos, hω₀_sq⟩ : ∃ ω₀ > 0, ω₀ ^ 2 = m₀ :=
    ⟨Real.sqrt m₀, Real.sqrt_pos.mpr hm₀_pos, Real.sq_sqrt hm₀_pos.le⟩
  have hω₀_lo : (7 / 5 : ℝ) < ω₀ := by
    nlinarith [hm₀_mem.1]
  have hω₀_hi : ω₀ < 3 / 2 := by
    nlinarith [hm₀_mem.2]
  have hm2_lo : (4 : ℝ) < m₀ ^ 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ < m₀ ^ 2 := pow_lt_pow_left₀ hm₀_mem.1 (by norm_num) (by decide)
  have hm2_hi : m₀ ^ 2 < (201 / 100) ^ 2 := pow_lt_pow_left₀ hm₀_mem.2 hm₀_pos.le (by decide)
  have hm3_lo : (8 : ℝ) < m₀ ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ < m₀ ^ 3 := pow_lt_pow_left₀ hm₀_mem.1 (by norm_num) (by decide)
  have hm3_hi : m₀ ^ 3 < (201 / 100) ^ 3 := pow_lt_pow_left₀ hm₀_mem.2 hm₀_pos.le (by decide)
  have hm4_hi : m₀ ^ 4 < (201 / 100) ^ 4 := pow_lt_pow_left₀ hm₀_mem.2 hm₀_pos.le (by decide)
  have hm5_lo : (32 : ℝ) < m₀ ^ 5 := by
    calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      _ < m₀ ^ 5 := pow_lt_pow_left₀ hm₀_mem.1 (by norm_num) (by decide)
  have hm6_lo : (64 : ℝ) < m₀ ^ 6 := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ < m₀ ^ 6 := pow_lt_pow_left₀ hm₀_mem.1 (by norm_num) (by decide)
  have hDm : imagDenom p e m₀ ∈ Ioo (50 : ℝ) 53 := by
    have heq : imagDenom p e m₀ =
        m₀ ^ 3 + (113 / 8) * m₀ ^ 2 - (1931 / 256) * m₀ + 7105 / 4096 := by
      rw [imagDenom_def, hd1, hd2, hd3, hd6, hd7]; ring
    rw [heq]; constructor <;> linarith [hm₀_mem.1, hm₀_mem.2]
  have hD_pos' : 0 < imagDenom p e m₀ := by linarith [hDm.1]
  have hD_pos : 0 < imagDenom p e (ω₀ ^ 2) := by rwa [hω₀_sq]
  have hF₀ : repairedSextic p e (ω₀ ^ 2) = 0 := by rwa [hω₀_sq]
  let τ₀ : ℝ := criticalDelay p e ω₀ 0
  have hτ₀_pos : 0 < τ₀ := criticalDelay_pos_of_condH2 hH2 hω₀_pos hD_pos.ne' hF₀ 0
  have hroot : posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0 :=
    posCharPoly_imag_criticalDelay_eq_zero hω₀_pos.ne' hD_pos.ne' hF₀ 0
  have hP_pos : 0 < exactTransversalityPoly p e m₀ := by
    have heq : exactTransversalityPoly p e m₀ =
        (729 / 512) * m₀ ^ 6 + (1572069 / 16384) * m₀ ^ 5 - (11256979 / 16384) * m₀ ^ 4 -
          (24579850617 / 4194304) * m₀ ^ 3 + (2224225710573 / 67108864) * m₀ ^ 2 +
          (40324698948291 / 268435456) * m₀ - 44410180706255 / 1073741824 := by
      rw [exactTransversalityPoly_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
        hd1, hd2, hd3, hd4, hd5, hd6, hd7]
      ring
    rw [heq]; linarith [hm₀_mem.1]
  have hH4 : CondH4 p e τ₀ ω₀ := by
    rw [condH4_iff, exactRho_sum_eq_poly p e hD_pos.ne' hroot, hω₀_sq]
    exact mul_pos (div_pos hm₀_pos (sq_pos_of_pos hD_pos')) hP_pos
  obtain ⟨hc, hs⟩ := cos_sin_eq_of_posCharPoly_imag_eq_zero p e hD_pos.ne' hroot
  have hNc : imagCosNum p e m₀ ∈ Ioo (101 / 2 : ℝ) 51 := by
    have heq : imagCosNum p e m₀ =
        (-27 / 32) * m₀ ^ 2 + (519 / 512) * m₀ + 425285 / 8192 := by
      rw [imagCosNum_def, hd1, hd2, hd3, hd4, hd5, hd6, hd7]; ring
    rw [heq]; constructor <;> linarith [hm₀_mem.1, hm₀_mem.2]
  have hNs0 : imagSinFactor p e m₀ ∈ Ioo (28 / 5 : ℝ) (57 / 10) := by
    have heq : imagSinFactor p e m₀ = (-743 / 128) * m₀ + 17713 / 1024 := by
      rw [imagSinFactor_def, hd1, hd2, hd3, hd4, hd5, hd6, hd7]; ring
    rw [heq]; constructor <;> linarith [hm₀_mem.1, hm₀_mem.2]
  have hpaper_neg : paperRho1 p e τ₀ ω₀ * paperRho3 p e τ₀ ω₀ +
      paperRho2 p e τ₀ ω₀ * exactRho4 p e τ₀ ω₀ < 0 := by
    set D := imagDenom p e m₀
    set Nc := imagCosNum p e m₀
    set Ns0 := imagSinFactor p e m₀
    have hcos_eq : Real.cos (τ₀ * ω₀) = Nc / D := by simpa [D, Nc, hω₀_sq] using hc
    have hsin_eq : Real.sin (τ₀ * ω₀) = ω₀ * Ns0 / D := by
      rw [hs, imagSinNum_def, hω₀_sq]
    have hid : D ^ 2 * (paperRho1 p e τ₀ ω₀ * paperRho3 p e τ₀ ω₀ +
        paperRho2 p e τ₀ ω₀ * exactRho4 p e τ₀ ω₀) =
        (2 * (63 / 8) * m₀ * Ns0 - 2 * (63 / 8) * m₀ * Nc - (-27 / 32) * ω₀ * D) *
          ((-41 / 16 + 3 * (63 / 8) - 3 * m₀) * Nc - 2 * 3 * m₀ * Ns0 + (-27 / 32) * D) +
        m₀ * (2 * (63 / 8) * ω₀ * Ns0 + 2 * (63 / 8) * Nc + (63 / 8) * D) *
          ((-41 / 16 - 63 / 8 - 3 * m₀) * Ns0 + 2 * 3 * Nc) := by
      rw [paperRho1_def, paperRho2_def, paperRho3_def, exactRho4_def, hcos_eq, hsin_eq,
        hd2, hd3, hd4, hd6, hd7]
      field_simp [hD_pos'.ne']
      rw [← hω₀_sq]
      ring
    set F1 := 2 * (63 / 8 : ℝ) * m₀ * Ns0 - 2 * (63 / 8) * m₀ * Nc - (-27 / 32) * ω₀ * D
    set F3 := (-41 / 16 + 3 * (63 / 8) - 3 * m₀) * Nc - 2 * 3 * m₀ * Ns0 + (-27 / 32) * D
    set F2 := m₀ * (2 * (63 / 8) * ω₀ * Ns0 + 2 * (63 / 8) * Nc + (63 / 8) * D)
    set F4 := (-41 / 16 - 63 / 8 - 3 * m₀) * Ns0 + 2 * 3 * Nc
    have hF1 : F1 < -1340 := by
      have h1 : 2 * (63 / 8 : ℝ) * m₀ * Ns0 < 181 := by
        have hmul : 2 * (63 / 8 : ℝ) * m₀ * Ns0 < 2 * (63 / 8) * (201 / 100) * (57 / 10) :=
          mul_lt_mul'' (mul_lt_mul_of_pos_left hm₀_mem.2 (by positivity)) hNs0.2
            (by positivity) (by linarith [hNs0.1])
        linarith
      have h2 : (1590 : ℝ) < 2 * (63 / 8) * m₀ * Nc := by
        have hmul : (2 : ℝ) * (101 / 2) < m₀ * Nc :=
          mul_lt_mul'' hm₀_mem.1 hNc.1 (by norm_num) (by norm_num)
        linarith
      have h3 : ω₀ * D < (3 / 2) * 53 :=
        mul_lt_mul'' hω₀_hi hDm.2 hω₀_pos.le hD_pos'.le
      dsimp [F1]; linarith
    have hF3 : 640 < F3 := by
      have hc1 : (15 : ℝ) < -41 / 16 + 3 * (63 / 8) - 3 * m₀ := by linarith [hm₀_mem.2]
      have h1 : (15 : ℝ) * (101 / 2) < (-41 / 16 + 3 * (63 / 8) - 3 * m₀) * Nc :=
        mul_lt_mul'' hc1 hNc.1 (by norm_num) (by norm_num)
      have h2 : m₀ * Ns0 < (201 / 100) * (57 / 10) :=
        mul_lt_mul'' hm₀_mem.2 hNs0.2 hm₀_pos.le (by linarith [hNs0.1])
      dsimp [F3]; linarith [hDm.2]
    have hF2_nn : 0 ≤ F2 := by
      have hpos1 : 0 < 2 * (63 / 8 : ℝ) * ω₀ * Ns0 := by
        have := hNs0.1; positivity
      have hpos2 : 0 < 2 * (63 / 8 : ℝ) * ω₀ * Ns0 + 2 * (63 / 8) * Nc + (63 / 8) * D := by
        linarith [hNc.1, hDm.1]
      exact (mul_pos hm₀_pos hpos2).le
    have hF2_hi : F2 < 2730 := by
      have hpos1 : 0 < 2 * (63 / 8 : ℝ) * ω₀ * Ns0 := by
        have := hNs0.1; positivity
      have hp : ω₀ * Ns0 < (3 / 2) * (57 / 10) :=
        mul_lt_mul'' hω₀_hi hNs0.2 hω₀_pos.le (by linarith [hNs0.1])
      have h2 : 2 * (63 / 8 : ℝ) * ω₀ * Ns0 + 2 * (63 / 8) * Nc + (63 / 8) * D < 1356 := by
        linarith [hNc.2, hDm.2]
      have h3 : m₀ * (2 * (63 / 8 : ℝ) * ω₀ * Ns0 + 2 * (63 / 8) * Nc + (63 / 8) * D) <
          (201 / 100) * 1356 :=
        mul_lt_mul'' hm₀_mem.2 h2 hm₀_pos.le (by linarith [hpos1, hNc.1, hDm.1])
      dsimp [F2]; linarith
    have hF4_nn : 0 ≤ F4 := by
      have hc1 : -(-41 / 16 - (63 / 8 : ℝ) - 3 * m₀) < 17 := by linarith [hm₀_mem.2]
      have hprod : (-(-41 / 16 - (63 / 8 : ℝ) - 3 * m₀)) * Ns0 < 17 * (57 / 10) :=
        mul_lt_mul'' hc1 hNs0.2 (by linarith [hm₀_mem.1]) (by linarith [hNs0.1])
      dsimp [F4]; linarith [hNc.1]
    have hF4_hi : F4 < 310 := by
      have hc1 : 0 < -(-41 / 16 - (63 / 8 : ℝ) - 3 * m₀) := by linarith [hm₀_mem.1]
      have hprod : 0 < (-(-41 / 16 - (63 / 8 : ℝ) - 3 * m₀)) * Ns0 :=
        mul_pos hc1 (by linarith [hNs0.1])
      dsimp [F4]; linarith [hNc.2]
    have hprod13 : F1 * F3 < -1340 * 640 := by
      have h1 : (-F1) * F3 > 1340 * 640 :=
        mul_lt_mul'' (by linarith) hF3 (by norm_num) (by norm_num)
      linarith
    have hprod24 : F2 * F4 < 2730 * 310 :=
      mul_lt_mul'' hF2_hi hF4_hi hF2_nn hF4_nn
    have hprod_neg : D ^ 2 * (paperRho1 p e τ₀ ω₀ * paperRho3 p e τ₀ ω₀ +
        paperRho2 p e τ₀ ω₀ * exactRho4 p e τ₀ ω₀) < 0 := by
      rw [hid]
      linarith
    exact neg_of_mul_neg_right hprod_neg (sq_nonneg D)
  exact ⟨hp, hH1, he, hH2, ω₀, hω₀_pos, τ₀, hτ₀_pos, hroot, hH4, hpaper_neg,
    fun hpH4 ↦ not_lt_of_ge hpaper_neg.le (paperCondH4_iff p e τ₀ ω₀ |>.mp hpH4)⟩

/-- **Section 5 Erratum 3 Counterexample (Line 510 `δ₁ + δ₄ + δ₆ > 0` index typo)**:
`p = ⟨1, 6, 1, 6, 7/12, 1, 3/4⟩` and `e = ![1, 1, 1]` satisfy `p.IsPositive`, `p.ξ₁ < p.ξ₃`,
`IsPositiveEq p e`, and `CondH2 p e` (so `δ₁ + δ₅ + δ₇ = 33 / 16 > 0` and `posCharPoly p e τ 0 ≠ 0`
for all `τ`), yet `delta1 p e + delta4 p e + delta6 p e = -257 / 1536 < 0`. -/
theorem counterexample_delta146_neg_under_condH2 :
    let p : Parameters := ⟨1, 6, 1, 6, 7 / 12, 1, 3 / 4⟩
    let e : Fin 3 → ℝ := ![1, 1, 1]
    p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ IsPositiveEq p e ∧ CondH2 p e ∧
      delta1 p e + delta5 p e + delta7 p e = 33 / 16 ∧
      delta1 p e + delta4 p e + delta6 p e = -257 / 1536 ∧
      delta1 p e + delta4 p e + delta6 p e < 0 := by
  intro p e
  obtain ⟨hp, hH1, he⟩ := standing_ones_of_coords p (by norm_num [p]) (by norm_num [p])
    (by simp [sitOdeField_zero, p]; norm_num) (by simp [sitOdeField_one, p]; norm_num)
    (by simp [sitOdeField_two, p]; norm_num)
  have hd : delta1 p e = -763 / 1536 ∧ delta2 p e = 845 / 256 ∧ delta3 p e = 119 / 24 ∧
      delta4 p e = -23 / 192 ∧ delta5 p e = 1171 / 1536 ∧ delta6 p e = 115 / 256 ∧
      delta7 p e = 115 / 64 := by
    simp only [delta1_def, delta2_def, delta3_def, delta4_def, delta5_def, delta6_def, delta7_def,
      coeffA2_def, coeffA3_def, coeffA4_def, coeffB4_def, coeffB6_def, coeffB7_def, coeffC2_def,
      coeffC3_def, coeffC4_def, coeffC8_def]; norm_num [p, e]
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := hd
  refine ⟨hp, hH1, he,
    by rw [condH2_iff, hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num,
    by rw [hd1, hd5, hd7]; norm_num,
    by rw [hd1, hd4, hd6]; norm_num,
    by rw [hd1, hd4, hd6]; norm_num⟩

/-- **Section 5 Erratum 4 Counterexample (Closed `[0, τ₀]` endpoint `τ = τ₀` in `thm:mvt`(i))**:
at `(hopfWitnessParameters, hopfWitnessEq)`, all standing hypotheses hold, yet at the critical
delay `τ₀ = criticalDelay ... ω₀ 0`, `posCharPoly` has purely imaginary roots `± i ω₀` with zero
real part (violating spectral stability) and the linearized DDE admits non-decaying periodic
solutions `y(t) = Re(v₀ exp(i ω₀ t))` that do not tend to `0` as `t → ∞`. -/
theorem counterexample_mvt_at_critical_delay :
    let p := hopfWitnessParameters; let e := hopfWitnessEq
    p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ IsPositiveEq p e ∧ CondH2 p e ∧
      ∃ ω₀ > 0,
        let τ₀ := criticalDelay p e ω₀ 0
        0 < τ₀ ∧ CondH4 p e τ₀ ω₀ ∧
          posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
          (Complex.I * (ω₀ : ℂ)).re = 0 ∧
          ∃ y : ℝ → Fin 3 → ℝ,
            Function.Periodic y (2 * Real.pi / ω₀) ∧
            y 0 ≠ 0 ∧
            (∀ t : ℝ, HasDerivAt y
              (sitJac0 p e *ᵥ y t + sitJac1 p e *ᵥ y (t - τ₀)) t) ∧
            ¬ Tendsto y atTop (𝓝 0) := by
  intro p e
  obtain ⟨hp, hH1, he, hH2, ω₀, hω₀, hF₀, hbranches⟩ := hopfWitness_hopf_periodic_branch
  obtain ⟨hτ₀_pos, hH4, _⟩ := hbranches 0
  set τ₀ := criticalDelay p e ω₀ 0
  have hD₀_pos := hopfWitness_imagDenom_pos (sq_nonneg ω₀)
  have hroot : posCharPoly p e τ₀ (Complex.I * (ω₀ : ℂ)) = 0 :=
    posCharPoly_imag_criticalDelay_eq_zero hω₀.ne' hD₀_pos.ne' hF₀ 0
  refine ⟨hp, hH1, he, hH2, ω₀, hω₀, hτ₀_pos, hH4, hroot, by simp, ?_⟩
  let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  have hdet0 : (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ₀ z₀).det = 0 := by
    rw [show (ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ₀ z₀).det =
        ODE.discreteDelayCharFun (sitJac0 p e) (sitJac1 p e) τ₀ z₀ from rfl,
      discreteDelayCharFun_sitJac_eq]
    exact hroot
  obtain ⟨v₀, hv₀_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀_ne
  let w₀ : Fin 3 → ℂ := if (v₀ i₀).re ≠ 0 then v₀ else (-Complex.I) • v₀
  have hw₀_re : (w₀ i₀).re ≠ 0 := by
    by_cases hre : (v₀ i₀).re ≠ 0
    · simp [w₀, hre]
    · push Not at hre
      intro him_w
      have him_v : (v₀ i₀).im = 0 := by
        simpa [w₀, hre, Complex.mul_re] using him_w
      exact hi₀ (Complex.ext hre him_v)
  have hmul_w : ODE.discreteDelayCharMat (sitJac0 p e) (sitJac1 p e) τ₀ z₀ *ᵥ w₀ = 0 := by
    by_cases hre : (v₀ i₀).re ≠ 0
    · simp only [w₀, hre, ne_eq, not_false_eq_true, ↓reduceIte]
      exact hmul0
    · simp only [w₀, hre, ↓reduceIte, Matrix.mulVec_smul, hmul0, smul_zero]
  let yw : ℝ → Fin 3 → ℝ := fun t i ↦ (Complex.exp (z₀ * (t : ℂ)) * w₀ i).re
  have hyw_per : Function.Periodic yw (2 * Real.pi / ω₀) := fun t ↦ by
    ext i; dsimp [yw]
    have hexp : Complex.exp (z₀ * ((t + 2 * Real.pi / ω₀ : ℝ) : ℂ)) =
        Complex.exp (z₀ * (t : ℂ)) := by
      have harg : z₀ * ((t + 2 * Real.pi / ω₀ : ℝ) : ℂ) =
          z₀ * (t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
        dsimp [z₀]
        have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
        push_cast
        have hcancel : (ω₀ : ℂ) * (2 * (Real.pi : ℂ) / (ω₀ : ℂ)) = 2 * (Real.pi : ℂ) :=
          mul_div_cancel₀ _ hωc
        linear_combination Complex.I * hcancel
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hyw0_ne : yw 0 ≠ 0 := fun h0 ↦ hw₀_re (by simpa [yw] using congrFun h0 i₀)
  have hyw_deriv : ∀ t : ℝ, HasDerivAt yw
      (sitJac0 p e *ᵥ yw t + sitJac1 p e *ᵥ yw (t - τ₀)) t := by
    intro t
    have hcoord (i : Fin 3) : HasDerivAt (fun s : ℝ ↦ yw s i)
        ((sitJac0 p e *ᵥ yw t + sitJac1 p e *ᵥ yw (t - τ₀)) i) t := by
      have hzc : HasDerivAt (fun s : ℝ ↦ Complex.exp (z₀ * (s : ℂ)) * w₀ i)
          (z₀ * Complex.exp (z₀ * (t : ℂ)) * w₀ i) t := by
        have harg : HasDerivAt (fun s : ℝ ↦ z₀ * (s : ℂ)) z₀ t := by
          simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul z₀
        exact ((HasDerivAt.cexp harg).mul_const (w₀ i)).congr_deriv (by ring)
      have hre_deriv : HasDerivAt (fun s : ℝ ↦ yw s i)
          (z₀ * Complex.exp (z₀ * (t : ℂ)) * w₀ i).re t := by
        simpa [yw, Function.comp_def] using
          (Complex.reCLM.hasFDerivAt.comp t hzc.hasFDerivAt).hasDerivAt
      have heig : z₀ * w₀ i =
          ((sitJac0 p e).map Complex.ofReal *ᵥ w₀) i +
            Complex.exp (-z₀ * (τ₀ : ℂ)) * ((sitJac1 p e).map Complex.ofReal *ᵥ w₀) i := by
        have hrow := congrFun hmul_w i
        simp only [ODE.discreteDelayCharMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
        linear_combination hrow
      have hrhs_eq : (z₀ * Complex.exp (z₀ * (t : ℂ)) * w₀ i).re =
          (sitJac0 p e *ᵥ yw t + sitJac1 p e *ᵥ yw (t - τ₀)) i := by
        have hmul_eq : z₀ * Complex.exp (z₀ * (t : ℂ)) * w₀ i =
            Complex.exp (z₀ * (t : ℂ)) * (z₀ * w₀ i) := by ring
        have hexp_sub : Complex.exp (z₀ * (t : ℂ)) * Complex.exp (-z₀ * (τ₀ : ℂ)) =
            Complex.exp (z₀ * ((t - τ₀ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hmul_eq, heig, mul_add, ← mul_assoc, hexp_sub]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, Pi.add_apply,
          yw, mul_add, Complex.add_re]
        simp only [mul_left_comm (Complex.exp _) (Complex.ofReal _), Complex.re_ofReal_mul]
      rwa [hrhs_eq] at hre_deriv
    exact ((hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt).congr_deriv
      (by ext i; simp)
  have hyw_not_tendsto : ¬ Tendsto yw atTop (𝓝 0) := by
    intro htend
    have hper_nat (k : ℕ) : yw ((k : ℝ) * (2 * Real.pi / ω₀)) = yw 0 := by
      have haux (k : ℕ) : yw (0 + (k : ℝ) * (2 * Real.pi / ω₀)) = yw 0 := by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hyw_per, ih]
      simpa using haux k
    have hT_pos : 0 < 2 * Real.pi / ω₀ := div_pos (mul_pos two_pos Real.pi_pos) hω₀
    have hseq_top : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi / ω₀)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hT_pos
    have hconst_tend := htend.comp hseq_top
    have hfun_eq : (yw ∘ fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi / ω₀)) = fun _ : ℕ ↦ yw 0 := by
      funext k; exact hper_nat k
    rw [hfun_eq] at hconst_tend
    exact hyw0_ne (tendsto_nhds_unique tendsto_const_nhds hconst_tend)
  exact ⟨yw, hyw_per, hyw0_ne, hyw_deriv, hyw_not_tendsto⟩

end Section5Counterexamples

end

end Papers.arxiv_2509_17519
