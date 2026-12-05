module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13631.Convergence
public import Papers.arxiv_2512_13631.Defs
public import Papers.arxiv_2512_13631.SpectralDiff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_13631.StabilityWitness

/-!
# Errata Counterexamples: Spectral Decay Exponent and Nonlinear Uniqueness

This module formalizes three counterexamples to literal statement discrepancies under standard Lean
axioms for He, Li, and Ekici, *Torus Time-Spectral Method for Quasi-Periodic Problems*
(`arXiv:2512.13631v1`):

* `erratum_spectral_rate_literal_false`: failure of the literal `e^{-ρ min(n₁, n₂)}` decay rate
  in Lemma 5.1 (`eq:spectral-rate`).
* `erratum_convergence_spectral_literal_false`: failure of the literal `e^{-ρ min(n₁, n₂)}`
  convergence rate in Theorem 5.2 (`eq:convergence-spectral`).
* `erratum_global_uniqueness_false`: failure of global uniqueness in Theorem 5.2 for nonlinear `f`.
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix

noncomputable section

public section

/-! ### Erratum 3: Poisson-sine counterexample to spectral rate and convergence -/

private def poissonSin (r θ : ℝ) : ℝ :=
  r * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2)

private def poissonSinC (r : ℝ) (z : ℂ) : ℂ :=
  (r : ℂ) * Complex.sin z / (1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2)

private lemma poissonDenomC_factor (r : ℝ) (z : ℂ) :
    1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2 =
      (1 - (r : ℂ) * Complex.exp (Complex.I * z)) *
        (1 - (r : ℂ) * Complex.exp (-Complex.I * z)) := by
  have hcos : 2 * Complex.cos z = Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) := by
    rw [Complex.cos]
    have h1 : z * Complex.I = Complex.I * z := mul_comm _ _
    have h2 : -z * Complex.I = -Complex.I * z := by ring
    rw [h1, h2]; ring
  have hprod : Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; simp
  calc 1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2
      = 1 - (r : ℂ) * (2 * Complex.cos z) + (r : ℂ) ^ 2 := by ring
    _ = 1 - (r : ℂ) * (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) +
          (r : ℂ) ^ 2 * (Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z)) := by
        rw [hcos, hprod, mul_one]
    _ = (1 - (r : ℂ) * Complex.exp (Complex.I * z)) *
          (1 - (r : ℂ) * Complex.exp (-Complex.I * z)) := by ring

private lemma norm_exp_I_mul_le {z : ℂ} {B : ℝ} (hz : |z.im| ≤ B) :
    ‖Complex.exp (Complex.I * z)‖ ≤ Real.exp B ∧ ‖Complex.exp (-Complex.I * z)‖ ≤ Real.exp B := by
  rw [abs_le] at hz
  constructor
  · rw [Complex.norm_exp]
    have hre : (Complex.I * z).re = -z.im := by simp [Complex.mul_re]
    rw [hre]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [Complex.norm_exp]
    have hre : (-Complex.I * z).re = z.im := by simp [Complex.mul_re]
    rw [hre]; exact Real.exp_le_exp.mpr (by linarith)

private lemma poissonSinC_differentiableAt {ρ : ℝ} {z : ℂ}
    (hz : |z.im| < (3 / 2 : ℝ) * ρ) :
    DifferentiableAt ℂ (poissonSinC (Real.exp (-(3 / 2 : ℝ) * ρ))) z := by
  set r : ℝ := Real.exp (-(3 / 2 : ℝ) * ρ)
  have hrpos : 0 < r := Real.exp_pos _
  have hden_ne : 1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2 ≠ 0 := by
    rw [poissonDenomC_factor]
    have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * z)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, Complex.norm_exp]
      have hre : (Complex.I * z).re = -z.im := by simp [Complex.mul_re]
      rw [hre, ← Real.exp_add]
      exact Real.exp_lt_one_iff.mpr (by rw [abs_lt] at hz; linarith)
    have h2 : ‖(r : ℂ) * Complex.exp (-Complex.I * z)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, Complex.norm_exp]
      have hre : (-Complex.I * z).re = z.im := by simp [Complex.mul_re]
      rw [hre, ← Real.exp_add]
      exact Real.exp_lt_one_iff.mpr (by rw [abs_lt] at hz; linarith)
    refine mul_ne_zero ?_ ?_
    · intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at h1; linarith
    · intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at h2; linarith
  change DifferentiableAt ℂ
    (fun w ↦ (r : ℂ) * Complex.sin w / (1 - 2 * (r : ℂ) * Complex.cos w + (r : ℂ) ^ 2)) z
  exact ((Complex.differentiable_sin z).const_mul _).div
    (((differentiableAt_const _).sub ((Complex.differentiable_cos z).const_mul _)).add
      (differentiableAt_const _)) hden_ne

private lemma norm_poissonSinC_le {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : |z.im| ≤ ρ) :
    ‖poissonSinC (Real.exp (-(3 / 2 : ℝ) * ρ)) z‖ ≤ (1 - Real.exp (-ρ / 2))⁻¹ ^ 2 := by
  set r : ℝ := Real.exp (-(3 / 2 : ℝ) * ρ)
  have hrpos : 0 < r := Real.exp_pos _
  have hrexp : r * Real.exp ρ = Real.exp (-ρ / 2) := by
    dsimp only [r]; rw [← Real.exp_add]; congr 1; ring
  have h1e : 0 < 1 - Real.exp (-ρ / 2) := by
    have : Real.exp (-ρ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  obtain ⟨he1, he2⟩ := norm_exp_I_mul_le hz
  have hnum : ‖(r : ℂ) * Complex.sin z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    have hsin : ‖Complex.sin z‖ ≤ Real.exp ρ := by
      rw [Complex.sin]
      have h1 : z * Complex.I = Complex.I * z := mul_comm _ _
      have h2 : -z * Complex.I = -Complex.I * z := by ring
      rw [h1, h2, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have htri := (norm_sub_le _ _).trans (add_le_add he2 he1)
      linarith
    have hprod : r * Real.exp ρ ≤ 1 := by rw [hrexp]; linarith
    exact (mul_le_mul_of_nonneg_left hsin (le_of_lt hrpos)).trans hprod
  have hden : (1 - Real.exp (-ρ / 2)) ^ 2 ≤
      ‖1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2‖ := by
    rw [poissonDenomC_factor, norm_mul]
    have hf1 : 1 - Real.exp (-ρ / 2) ≤ ‖1 - (r : ℂ) * Complex.exp (Complex.I * z)‖ := by
      have hle : ‖(r : ℂ) * Complex.exp (Complex.I * z)‖ ≤ Real.exp (-ρ / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, ← hrexp]
        exact mul_le_mul_of_nonneg_left he1 (le_of_lt hrpos)
      have hrev := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * z))
      rw [norm_one] at hrev; linarith
    have hf2 : 1 - Real.exp (-ρ / 2) ≤ ‖1 - (r : ℂ) * Complex.exp (-Complex.I * z)‖ := by
      have hle : ‖(r : ℂ) * Complex.exp (-Complex.I * z)‖ ≤ Real.exp (-ρ / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, ← hrexp]
        exact mul_le_mul_of_nonneg_left he2 (le_of_lt hrpos)
      have hrev := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (-Complex.I * z))
      rw [norm_one] at hrev; linarith
    rw [sq]
    exact mul_le_mul hf1 hf2 (le_of_lt h1e) (norm_nonneg _)
  dsimp only [poissonSinC]
  rw [norm_div, inv_pow, ← one_div]
  calc ‖(r : ℂ) * Complex.sin z‖ / ‖1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2‖
      ≤ 1 / ‖1 - 2 * (r : ℂ) * Complex.cos z + (r : ℂ) ^ 2‖ :=
        div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 1 / (1 - Real.exp (-ρ / 2)) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos h1e) hden

private lemma poissonSin_eq_tsum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    poissonSin r θ = ∑' m : ℕ, r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
  set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hwnorm : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    rw [hexp, mul_one]; exact hr1
  have hgeom := (hasSum_geometric_of_norm_lt_one hwnorm).mul_left w
  have hterm : (fun m : ℕ ↦ w * w ^ m) = fun m : ℕ ↦
      ((r ^ (m + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
    ext m
    rw [← pow_succ', mul_pow, ← Complex.exp_nat_mul]
    simp only [Complex.ofReal_pow]
    congr 2; ring
  rw [hterm] at hgeom
  have him := Complex.imCLM.hasSum hgeom
  simp only [Complex.imCLM_apply] at him
  have him_term : ∀ m : ℕ,
      (((r ^ (m + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * (θ : ℂ))).im =
      r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
    intro m
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1
    have harg : Complex.I * ((m + 1 : ℕ) : ℂ) * (θ : ℂ) =
        ((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    nlinarith [sq_nonneg (1 - r)]
  have h1w : (1 : ℂ) - w ≠ 0 := by
    intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at hwnorm; linarith
  have h1wbar : (1 : ℂ) - (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖(r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hexp : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
        have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]; exact hr1
    have := sub_eq_zero.mp h0; rw [← this, norm_one] at hnorm; linarith
  have hquot : w * (1 - w)⁻¹ =
      (w - ((r ^ 2 : ℝ) : ℂ)) / ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by
    have hfac := poissonDenomC_factor r (θ : ℂ)
    have hden_c : ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) =
        (1 - w) * (1 - (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) := by
      rw [← hfac]; push_cast; rfl
    have hprod : w * (1 - (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) =
        w - ((r ^ 2 : ℝ) : ℂ) := by
      dsimp only [w]
      have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
              (1 - (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
          = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
              (r : ℂ) ^ 2 *
                (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) := by
            ring
        _ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - ((r ^ 2 : ℝ) : ℂ) := by
            rw [hexp, mul_one]; push_cast; ring
    rw [hden_c, ← hprod, mul_div_mul_right _ _ h1wbar, div_eq_mul_inv]
  have him_rhs : (w * (1 - w)⁻¹).im = poissonSin r θ := by
    rw [hquot, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    dsimp only [w, poissonSin]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have harg : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  rw [← him_rhs, ← him.tsum_eq]
  exact tsum_congr him_term

private lemma poissonSin_deriv_diff_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    ((2 * K + 1 : ℕ) : ℝ) * r ^ (K + 1) ≤
      deriv (poissonSin r) 0 -
        ∑ p : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
            poissonSin r (collocNode (2 * K + 1) p) := by
  have hr_abs : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hsum_geom : Summable fun m : ℕ ↦ r ^ (m + 1) :=
    (summable_geometric_of_lt_one (le_of_lt hr0) hr1).comp_injective Nat.succ_injective
  have hsum_m : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hr_abs).comp_injective Nat.succ_injective
    simpa [Function.comp_def, pow_one] using h
  have hderiv : HasDerivAt (poissonSin r) (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) 0 := by
    have hfun : poissonSin r = fun θ ↦ ∑' m : ℕ, r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) :=
      funext (poissonSin_eq_tsum hr0 hr1)
    rw [hfun]
    have hd := hasDerivAt_tsum
      (g := fun (m : ℕ) (θ : ℝ) ↦ r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))
      (g' := fun (m : ℕ) (θ : ℝ) ↦
        r ^ (m + 1) * ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ))
      (y₀ := (0 : ℝ)) hsum_m
      (fun m (θ : ℝ) ↦ by
        have h := ((Real.hasDerivAt_sin (((m + 1 : ℕ) : ℝ) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul ((m + 1 : ℕ) : ℝ))).const_mul (r ^ (m + 1))
        exact h.congr_deriv (by ring))
      (fun m (θ : ℝ) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _),
          abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m))]
        calc r ^ (m + 1) * ((m + 1 : ℕ) : ℝ) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)|
            ≤ r ^ (m + 1) * ((m + 1 : ℕ) : ℝ) * 1 := by
              gcongr; exact Real.abs_cos_le_one _
          _ = ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) := by ring)
      (by simp) (0 : ℝ)
    simpa [mul_comm] using hd
  rw [hderiv.deriv]
  have hspec : ∑ p : Fin (2 * K + 1),
      spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
        poissonSin r (collocNode (2 * K + 1) p) =
      ∑' m : ℕ, (centeredMod K ((m + 1 : ℕ) : ℤ) : ℝ) * r ^ (m + 1) := by
    simp_rw [poissonSin_eq_tsum hr0 hr1, ← tsum_mul_left]
    have hsum_p : ∀ p : Fin (2 * K + 1), Summable fun m : ℕ ↦
        spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
          (r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * collocNode (2 * K + 1) p)) := by
      intro p
      refine Summable.of_norm_bounded
        (hsum_geom.mul_left |spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p|) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _)]
      calc |spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p| *
            (r ^ (m + 1) * |Real.sin (((m + 1 : ℕ) : ℝ) * collocNode (2 * K + 1) p)|)
          ≤ |spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p| * (r ^ (m + 1) * 1) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = |spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p| * r ^ (m + 1) := by ring
    rw [← Summable.tsum_finsetSum fun p _ ↦ hsum_p p]
    refine tsum_congr fun m ↦ ?_
    have hpull : ∑ p : Fin (2 * K + 1),
        spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
          (r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * collocNode (2 * K + 1) p)) =
        (∑ p : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
            Real.sin (((m + 1 : ℕ) : ℝ) * collocNode (2 * K + 1) p)) * r ^ (m + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hpull, spectralDiffMatrix_mulVec_sin_alias_zero]
  have hsum_cm : Summable fun m : ℕ ↦ (centeredMod K ((m + 1 : ℕ) : ℤ) : ℝ) * r ^ (m + 1) := by
    refine Summable.of_norm_bounded (hsum_geom.mul_left (K : ℝ)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _)]
    have hle : |(centeredMod K ((m + 1 : ℕ) : ℤ) : ℝ)| ≤ (K : ℝ) := by
      exact_mod_cast abs_centeredMod_le K ((m + 1 : ℕ) : ℤ)
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (le_of_lt hr0) _)
  rw [hspec, ← hsum_m.tsum_sub hsum_cm]
  have hnonneg : ∀ m : ℕ, 0 ≤ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) -
      (centeredMod K ((m + 1 : ℕ) : ℤ) : ℝ) * r ^ (m + 1) := by
    intro m
    have hle : centeredMod K ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by
      rcases le_or_gt (m + 1) K with h1 | h2
      · rw [centeredMod_eq_self K _ (by rw [abs_of_nonneg (by omega)]; omega)]
      · have h3 := (abs_le.mp (abs_centeredMod_le K ((m + 1 : ℕ) : ℤ))).2
        omega
    have hleR : (centeredMod K ((m + 1 : ℕ) : ℤ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    nlinarith [pow_pos hr0 (m + 1)]
  have hK_term : ((2 * K + 1 : ℕ) : ℝ) * r ^ (K + 1) =
      ((K + 1 : ℕ) : ℝ) * r ^ (K + 1) -
        (centeredMod K ((K + 1 : ℕ) : ℤ) : ℝ) * r ^ (K + 1) := by
    have hcm : centeredMod K ((K + 1 : ℕ) : ℤ) = -(K : ℤ) := by
      rw [centeredMod_def]
      have hrew : ((K + 1 : ℕ) : ℤ) + (K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by omega
      rw [hrew, Int.emod_self]; omega
    rw [hcm]; push_cast; ring
  rw [hK_term]
  exact (hsum_m.sub hsum_cm).le_tsum K (fun m _ ↦ hnonneg m)

private lemma poissonSin_solves_invariance {ρ : ℝ} (hρ : 0 < ρ) (ω₁ ω₂ : ℝ) :
    let r : ℝ := Real.exp (-(3 / 2 : ℝ) * ρ)
    let g : ℝ → ℝ := poissonSin r
    let qStar : ℝ → ℝ → Fin 1 → ℝ := fun θ₁ _ _ ↦ g θ₁
    let f : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ := fun y θ₁ _ _ ↦ -(y 0) + ω₁ * deriv g θ₁ + g θ₁
    SolvesTorusInvariance ω₁ ω₂ f qStar := by
  intro r g qStar f
  have hrpos : 0 < r := Real.exp_pos _
  have hrlt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg_diff : Differentiable ℝ g := by
    intro θ
    have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
      have := Real.cos_le_one θ
      nlinarith [sq_nonneg (1 - r)]
    dsimp only [g, poissonSin]
    exact (Real.differentiableAt_sin.const_mul r).div
      (((differentiableAt_const _).sub ((Real.differentiableAt_cos.const_mul (2 * r)))).add
        (differentiableAt_const _)) (ne_of_gt hden_pos)
  rw [solvesTorusInvariance_iff, isDoublyPeriodic_iff]
  refine ⟨⟨fun _ θ₁ ↦ by ext _; simp [qStar, g, poissonSin, Real.sin_add_two_pi,
      Real.cos_add_two_pi], fun _ _ ↦ rfl⟩, fun θ₁ θ₂ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · refine differentiableAt_pi.mpr fun _ ↦ ?_
    simpa [Function.uncurry, qStar, Function.comp_def] using
      (hg_diff θ₁).comp (θ₁, θ₂) differentiableAt_fst
  · ext i; fin_cases i
    have hd1 : HasDerivAt (fun s : ℝ ↦ qStar s θ₂) (fun _ ↦ deriv g θ₁) θ₁ :=
      hasDerivAt_pi.mpr fun _ ↦ (hg_diff θ₁).hasDerivAt
    simp [f, qStar, hd1.deriv]

/-- Erratum 3 (Lemma 5.1): the literal `eq:spectral-rate` decay `O(e^{-ρ min(n₁, n₂)})` fails in
Lemma 5.1. For every `ρ > 0`, `ω₁ ≠ 0`, and `ω₂ : ℝ`, there exists a `2π`-periodic analytic
function `g` extending holomorphically and boundedly to `{z : ℂ | |z.im| ≤ ρ}` (in fact to
`|z.im| < 3ρ/2`) whose odd-grid nodal truncation error at `(0, 0)` is bounded below by
`|ω₁| (2K + 1) e^{-(3/2) ρ (K + 1)}`, beating `C e^{-ρ min(n₁, n₂)}` for arbitrarily large odd
grids. -/
theorem erratum_spectral_rate_literal_false {ρ : ℝ} (hρ : 0 < ρ) {ω₁ : ℝ} (hω₁ : ω₁ ≠ 0)
    (ω₂ : ℝ) :
    ∃ (g : ℝ → ℝ) (F : ℂ → ℂ) (M : ℝ),
      Function.Periodic g (2 * Real.pi) ∧
      Function.Periodic F (2 * Real.pi) ∧
      (∀ z : ℂ, |z.im| < (3 / 2 : ℝ) * ρ → DifferentiableAt ℂ F z) ∧
      (∀ z : ℂ, |z.im| ≤ ρ → ‖F z‖ ≤ M) ∧
      (∀ θ : ℝ, F (θ : ℂ) = (g θ : ℂ)) ∧
      let qStar : ℝ → ℝ → Fin 1 → ℝ := fun θ₁ _ _ ↦ g θ₁
      let f : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ :=
        fun y θ₁ _ _ ↦ -(y 0) + ω₁ * deriv g θ₁ + g θ₁
      SolvesTorusInvariance ω₁ ω₂ f qStar ∧
      (∀ K : ℕ,
        |ω₁| * ((2 * K + 1 : ℕ) : ℝ) * Real.exp (-(3 / 2 : ℝ) * ρ * ((K + 1 : ℕ) : ℝ)) ≤
          |nodalTruncationError (2 * K + 1) (2 * K + 1) ω₁ ω₂ f qStar
            ((⟨0, by omega⟩, ⟨0, by omega⟩), 0)|) ∧
      (∀ C : ℝ, ∀ N₀ : ℕ, ∃ n₁ n₂ : ℕ, Odd n₁ ∧ Odd n₂ ∧ N₀ ≤ n₁ ∧ N₀ ≤ n₂ ∧
        C * Real.exp (-ρ * (min n₁ n₂ : ℝ)) <
          ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖) := by
  let r : ℝ := Real.exp (-(3 / 2 : ℝ) * ρ)
  have hrpos : 0 < r := Real.exp_pos _
  have hrlt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨poissonSin r, poissonSinC r, (1 - Real.exp (-ρ / 2))⁻¹ ^ 2, ?_, ?_,
    fun _ hz ↦ poissonSinC_differentiableAt hz,
    fun _ hz ↦ norm_poissonSinC_le hρ hz, ?_, poissonSin_solves_invariance hρ ω₁ ω₂, ?_, ?_⟩
  · intro θ; simp [poissonSin, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro z; simp [poissonSinC, Complex.sin_add_two_pi, Complex.cos_add_two_pi]
  · intro θ; simp [poissonSinC, poissonSin, Complex.ofReal_sin, Complex.ofReal_cos]
  · intro K
    have hsol := poissonSin_solves_invariance hρ ω₁ ω₂
    rw [nodalTruncationError_eq_diff_errors hsol ⟨0, by omega⟩ ⟨0, by omega⟩ 0]
    have hconst_diff : (∑ r_1 : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ r_1 *
            poissonSin r (collocNode (2 * K + 1) ⟨0, by omega⟩)) -
        deriv (fun _ : ℝ ↦ (fun _ : Fin 1 ↦ poissonSin r (collocNode (2 * K + 1) ⟨0, by omega⟩)))
          (collocNode (2 * K + 1) ⟨0, by omega⟩) 0 = 0 := by
      rw [← Finset.sum_mul, spectralDiffMatrix_row_sum_zero_odd ⟨K, rfl⟩, zero_mul,
        deriv_const, Pi.zero_apply, sub_zero]
    rw [hconst_diff, mul_zero, add_zero]
    have hcol0 : collocNode (2 * K + 1) ⟨0, by omega⟩ = 0 := by simp [collocNode_def]
    rw [hcol0]
    have hg_diff : DifferentiableAt ℝ (poissonSin r) 0 := by
      have hden_pos : 0 < 1 - 2 * r * Real.cos 0 + r ^ 2 := by
        rw [Real.cos_zero]; nlinarith [sq_nonneg (1 - r)]
      change DifferentiableAt ℝ (fun θ ↦ r * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2)) 0
      exact (Real.differentiableAt_sin.const_mul r).div
        (((differentiableAt_const _).sub (Real.differentiableAt_cos.const_mul (2 * r))).add
          (differentiableAt_const _)) (ne_of_gt hden_pos)
    have hd_pi : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 1 ↦ poissonSin r s))
        (fun _ ↦ deriv (poissonSin r) 0) 0 :=
      hasDerivAt_pi.mpr fun _ ↦ hg_diff.hasDerivAt
    rw [hd_pi.deriv, abs_mul]
    have hge := poissonSin_deriv_diff_ge hrpos hrlt1 K
    have hexp_eq : Real.exp (-(3 / 2 : ℝ) * ρ * ((K + 1 : ℕ) : ℝ)) = r ^ (K + 1) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_eq, mul_assoc]
    gcongr
    have habs : deriv (poissonSin r) 0 -
        ∑ p : Fin (2 * K + 1), spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
          poissonSin r (collocNode (2 * K + 1) p) ≤
        |(∑ p : Fin (2 * K + 1), spectralDiffMatrix (2 * K + 1) ⟨0, by omega⟩ p *
          poissonSin r (collocNode (2 * K + 1) p)) - deriv (poissonSin r) 0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact hge.trans habs
  · intro C N₀
    have hω_pos : 0 < |ω₁| := abs_pos.mpr hω₁
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C / |ω₁|)
    let K : ℕ := max (max K₀ N₀) 1
    let N : ℕ := 2 * K + 1
    refine ⟨N, N, ⟨K, rfl⟩, ⟨K, rfl⟩, by omega, by omega, ?_⟩
    have hlow : |ω₁| * (N : ℝ) * r ^ (K + 1) ≤
        ‖nodalTruncationError N N ω₁ ω₂
          (fun (y : Fin 1 → ℝ) θ₁ _ _ ↦ -(y 0) + ω₁ * deriv (poissonSin r) θ₁ + poissonSin r θ₁)
          (fun θ₁ _ _ ↦ poissonSin r θ₁)‖ := by
      have hsol := poissonSin_solves_invariance hρ ω₁ ω₂
      have hge := poissonSin_deriv_diff_ge hrpos hrlt1 K
      have hcoord := norm_le_pi_norm
        (nodalTruncationError N N ω₁ ω₂
          (fun (y : Fin 1 → ℝ) θ₁ _ _ ↦ -(y 0) + ω₁ * deriv (poissonSin r) θ₁ + poissonSin r θ₁)
          (fun θ₁ _ _ ↦ poissonSin r θ₁))
        ((⟨0, by omega⟩, ⟨0, by omega⟩), 0)
      rw [Real.norm_eq_abs, nodalTruncationError_eq_diff_errors hsol ⟨0, by omega⟩
        ⟨0, by omega⟩ 0] at hcoord
      have hconst_diff : (∑ r_1 : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ r_1 *
            poissonSin r (collocNode N ⟨0, by omega⟩)) -
          deriv (fun _ : ℝ ↦ (fun _ : Fin 1 ↦ poissonSin r (collocNode N ⟨0, by omega⟩)))
            (collocNode N ⟨0, by omega⟩) 0 = 0 := by
        rw [← Finset.sum_mul, spectralDiffMatrix_row_sum_zero_odd ⟨K, rfl⟩, zero_mul,
          deriv_const, Pi.zero_apply, sub_zero]
      rw [hconst_diff, mul_zero, add_zero] at hcoord
      have hcol0 : collocNode N ⟨0, by omega⟩ = 0 := by simp [collocNode_def]
      rw [hcol0] at hcoord
      have hg_diff : DifferentiableAt ℝ (poissonSin r) 0 := by
        have hden_pos : 0 < 1 - 2 * r * Real.cos 0 + r ^ 2 := by
          rw [Real.cos_zero]; nlinarith [sq_nonneg (1 - r)]
        change DifferentiableAt ℝ (fun θ ↦ r * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2)) 0
        exact (Real.differentiableAt_sin.const_mul r).div
          (((differentiableAt_const _).sub (Real.differentiableAt_cos.const_mul (2 * r))).add
            (differentiableAt_const _)) (ne_of_gt hden_pos)
      have hd_pi : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 1 ↦ poissonSin r s))
          (fun _ ↦ deriv (poissonSin r) 0) 0 :=
        hasDerivAt_pi.mpr fun _ ↦ hg_diff.hasDerivAt
      rw [hd_pi.deriv, abs_mul] at hcoord
      have habs : (N : ℝ) * r ^ (K + 1) ≤
          |(∑ p : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ p * poissonSin r (collocNode N p)) -
            deriv (poissonSin r) 0| := by
        rw [abs_sub_comm]; exact hge.trans (le_abs_self _)
      have hmul : |ω₁| * (N : ℝ) * r ^ (K + 1) ≤
          |ω₁| * |(∑ p : Fin N, spectralDiffMatrix N ⟨0, by omega⟩ p *
            poissonSin r (collocNode N p)) - deriv (poissonSin r) 0| := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      exact hmul.trans hcoord
    have hexp_le : Real.exp (-ρ * (N : ℝ)) ≤ r ^ (K + 1) := by
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_right (max K₀ N₀) 1)
      have hNcast : (N : ℝ) = 2 * (K : ℝ) + 1 := by push_cast [N]; ring
      rw [hNcast]; push_cast; nlinarith
    have hC_lt : C < |ω₁| * (N : ℝ) := by
      have h1 : C / |ω₁| < (N : ℝ) := by
        have hle : (K₀ : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (show K₀ ≤ 2 * K + 1 by omega)
        linarith
      exact (div_lt_iff₀ hω_pos).mp h1 |>.trans_eq (mul_comm _ _)
    rw [min_self]
    calc C * Real.exp (-ρ * (N : ℝ))
        < (|ω₁| * (N : ℝ)) * Real.exp (-ρ * (N : ℝ)) :=
          mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)
      _ ≤ (|ω₁| * (N : ℝ)) * r ^ (K + 1) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ _ := hlow

/-- Erratum 3 (Theorem 5.2): the literal `eq:convergence-spectral` bound `O(e^{-ρ min(n₁, n₂)})`
fails in Theorem 5.2 even under all Theorem 5.2 hypotheses (`SolvesTorusInvariance`,
`UniformInfSupStable`, `UniformC1NearTorus`, and bounded holomorphic extension on `|Im z| ≤ ρ`). -/
theorem erratum_convergence_spectral_literal_false {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (g : ℝ → ℝ) (F : ℂ → ℂ) (M : ℝ),
      Function.Periodic g (2 * Real.pi) ∧
      Function.Periodic F (2 * Real.pi) ∧
      (∀ z : ℂ, |z.im| < (3 / 2 : ℝ) * ρ → DifferentiableAt ℂ F z) ∧
      (∀ z : ℂ, |z.im| ≤ ρ → ‖F z‖ ≤ M) ∧
      (∀ θ : ℝ, F (θ : ℂ) = (g θ : ℂ)) ∧
      let qStar : ℝ → ℝ → Fin 1 → ℝ := fun θ₁ _ _ ↦ g θ₁
      let f : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ := fun y θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁
      let df : (Fin 1 → ℝ) → ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ -1
      SolvesTorusInvariance 1 0 f qStar ∧
      UniformInfSupStable 1 0 df qStar ∧
      UniformC1NearTorus f df qStar ∧
      ∀ C : ℝ, ∀ N₀ : ℕ, ∃ n₁ n₂ : ℕ, Odd n₁ ∧ Odd n₂ ∧ N₀ ≤ n₁ ∧ N₀ ≤ n₂ ∧
        (∃! qHat : StackedVec n₁ n₂ 1, ttsmResidual 1 0 f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ 1, ttsmResidual 1 0 f qHat = 0 →
          C * Real.exp (-ρ * (min n₁ n₂ : ℝ)) < ‖qHat - sampleTorus n₁ n₂ qStar‖ := by
  obtain ⟨g, F, M, hg_per, hF_per, hF_diff, hF_bdd, hF_eq, hsol, hlow_t, -⟩ :=
    erratum_spectral_rate_literal_false hρ one_ne_zero 0
  let qStar : ℝ → ℝ → Fin 1 → ℝ := fun θ₁ _ _ ↦ g θ₁
  let f : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ := fun y θ₁ _ _ ↦ -(y 0) + deriv g θ₁ + g θ₁
  let df : (Fin 1 → ℝ) → ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ -1
  have hfeq : (fun y θ₁ _ _ ↦ -(y 0) + (1 : ℝ) * deriv g θ₁ + g θ₁ :
      (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ) = f := by
    ext y θ₁ θ₂ a; simp [f]
  rw [hfeq] at hsol hlow_t
  have hstab : UniformInfSupStable 1 0 df qStar := inf_sup_D1_add_one qStar
  have hc1 : UniformC1NearTorus f df qStar := by
    rw [uniformC1NearTorus_iff]
    refine ⟨⟨1, zero_lt_one, fun θ₁ θ₂ y _ ↦ ?_⟩, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ w ↦ ?_⟩⟩
    · have hfun : (fun u : Fin 1 → ℝ ↦ f u θ₁ θ₂) =
          fun u ↦ (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap u +
            (fun _ ↦ deriv g θ₁ + g θ₁) := by
        ext u i; fin_cases i
        simp [f, df]; ring
      rw [hfun]
      exact (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap.hasFDerivAt.add_const _
    · simp only [df, sub_self, Matrix.zero_mulVec, norm_zero]; positivity
  refine ⟨g, F, M, hg_per, hF_per, hF_diff, hF_bdd, hF_eq, hsol, hstab, hc1, ?_⟩
  intro C N₀
  obtain ⟨c₀, hc₀, N_st, hinf⟩ := (uniformInfSupStable_iff).mp hstab
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (24 * max C 0 / ρ ^ 2 + 4)
  let K : ℕ := max (max K₁ (max N₀ N_st)) 4
  let N : ℕ := 2 * K + 1
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨N, N, ⟨K, rfl⟩, ⟨K, rfl⟩, by omega, by omega, ?_, ?_⟩
  · have haff : ∀ y θ₁ θ₂, f y θ₁ θ₂ = (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec y +
        (fun _ ↦ deriv g θ₁ + g θ₁) := by
      intro y θ₁ θ₂; ext i; fin_cases i
      simp [f, Matrix.neg_mulVec, Matrix.one_mulVec]; ring
    exact (theorem_5_2_linear haff qStar hc₀
      (hinf N N ⟨K, rfl⟩ ⟨K, rfl⟩ (by omega) (by omega))).1
  · intro qHat hqHat
    set e : StackedVec N N 1 := qHat - sampleTorus N N qStar
    set t : StackedVec N N 1 := nodalTruncationError N N 1 0 f qStar
    have ht_eq : ∀ (m l : Fin N),
        -t ((m, l), 0) =
          (∑ p : Fin N, spectralDiffMatrix N l p * e ((m, p), 0)) + e ((m, l), 0) := by
      intro m l
      have hres0 := congr_fun hqHat ((m, l), 0)
      simp only [t, nodalTruncationError_def, ttsmResidual_def, Matrix.add_mulVec,
        Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        one_mul, zero_mul, add_zero, stackedDiff₁_mulVec, stackedForcing_apply,
        Pi.zero_apply, f, sampleTorus_apply] at hres0 ⊢
      have hsub : ∑ p : Fin N, spectralDiffMatrix N l p * e ((m, p), 0) =
          (∑ p : Fin N, spectralDiffMatrix N l p * qHat ((m, p), 0)) -
          (∑ p : Fin N, spectralDiffMatrix N l p * sampleTorus N N qStar ((m, p), 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by simp [e, mul_sub]
      rw [hsub]
      simp only [e, Pi.sub_apply, sampleTorus_apply] at hres0 ⊢
      linarith
    have ht_le : ‖t‖ ≤ (N : ℝ) ^ 2 * ‖e‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ ?_
      rcases idx with ⟨⟨m, l⟩, a⟩
      obtain rfl : a = 0 := Subsingleton.elim a 0
      have hD_row : ∑ p : Fin N, |spectralDiffMatrix N l p| + 1 ≤ (N : ℝ) ^ 2 := by
        have hle := spectralDiffMatrix_row_abs_sum_le ⟨K, rfl⟩ hN3 l
        have hlog : Real.log (N : ℝ) ≤ (N : ℝ) :=
          (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
        have hN3R : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
        calc ∑ p : Fin N, |spectralDiffMatrix N l p| + 1
            ≤ ((N : ℝ) / 2) * (1 + Real.log (N : ℝ)) + 1 := by linarith
          _ ≤ ((N : ℝ) / 2) * (1 + (N : ℝ)) + 1 := by gcongr
          _ ≤ (N : ℝ) ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, ← abs_neg, ht_eq m l]
      calc |(∑ p : Fin N, spectralDiffMatrix N l p * e ((m, p), 0)) + e ((m, l), 0)|
          ≤ |∑ p : Fin N, spectralDiffMatrix N l p * e ((m, p), 0)| + |e ((m, l), 0)| :=
            abs_add_le _ _
        _ ≤ (∑ p : Fin N, |spectralDiffMatrix N l p| * ‖e‖) + 1 * ‖e‖ := by
            refine add_le_add ?_ (by simpa [Real.norm_eq_abs] using norm_le_pi_norm e ((m, l), 0))
            calc |∑ p : Fin N, spectralDiffMatrix N l p * e ((m, p), 0)|
                ≤ ∑ p : Fin N, |spectralDiffMatrix N l p * e ((m, p), 0)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ p : Fin N, |spectralDiffMatrix N l p| * ‖e‖ := by
                  refine Finset.sum_le_sum fun p _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm e ((m, p), 0))
                    (abs_nonneg _)
        _ = (∑ p : Fin N, |spectralDiffMatrix N l p| + 1) * ‖e‖ := by
            rw [← Finset.sum_mul]; ring
        _ ≤ (N : ℝ) ^ 2 * ‖e‖ := mul_le_mul_of_nonneg_right hD_row (norm_nonneg _)
    have ht_ge : (N : ℝ) * Real.exp (-(3 / 2 : ℝ) * ρ * ((K + 1 : ℕ) : ℝ)) ≤ ‖t‖ := by
      have h1 := hlow_t K
      rw [abs_one, one_mul] at h1
      have h2 := norm_le_pi_norm t ((⟨0, by omega⟩, ⟨0, by omega⟩), 0)
      rw [Real.norm_eq_abs] at h2
      exact h1.trans h2
    have hK_ge4 : (4 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hK_gt : 24 * max C 0 / ρ ^ 2 + 4 < (K : ℝ) :=
      lt_of_lt_of_le hK₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _)))
    set x : ℝ := (ρ / 2) * ((K : ℝ) - 1)
    have hx_nonneg : 0 ≤ x := mul_nonneg (by positivity) (by linarith)
    have hexp_quad : x ^ 2 / 2 ≤ Real.exp x := by
      have h := Real.sum_le_exp_of_nonneg hx_nonneg 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hratio : C * (N : ℝ) < Real.exp x := by
      have hN_cast : (N : ℝ) = 2 * (K : ℝ) + 1 := by push_cast [N]; ring
      have hC_le : C ≤ max C 0 := le_max_left C 0
      have hmax_nn : 0 ≤ max C 0 := le_max_right C 0
      have h1 : 24 * max C 0 < ρ ^ 2 * ((K : ℝ) - 4) := by
        have hlt : 24 * max C 0 / ρ ^ 2 < (K : ℝ) - 4 := by linarith
        have := (div_lt_iff₀ (sq_pos_of_pos hρ)).mp hlt
        linarith
      have h2 : (2 * (K : ℝ) + 1) * max C 0 < (ρ ^ 2 / 8) * ((K : ℝ) - 1) ^ 2 := by
        have h3K : 2 * (K : ℝ) + 1 ≤ 3 * (K : ℝ) := by linarith
        have hquad : (K : ℝ) * ((K : ℝ) - 4) ≤ ((K : ℝ) - 1) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hquad (sq_nonneg ρ)]
      have h3 : (ρ ^ 2 / 8) * ((K : ℝ) - 1) ^ 2 = x ^ 2 / 2 := by dsimp only [x]; ring
      rw [hN_cast]
      have h4 : C * (2 * (K : ℝ) + 1) ≤ (2 * (K : ℝ) + 1) * max C 0 := by nlinarith
      linarith
    have hexp_split : Real.exp (-(3 / 2 : ℝ) * ρ * ((K + 1 : ℕ) : ℝ)) =
        Real.exp (-ρ * (N : ℝ)) * Real.exp x := by
      rw [← Real.exp_add]
      congr 1
      have hN_cast : (N : ℝ) = 2 * (K : ℝ) + 1 := by push_cast [N]; ring
      rw [hN_cast]; dsimp only [x]; push_cast; ring
    rw [min_self]
    have hmul : C * Real.exp (-ρ * (N : ℝ)) * (N : ℝ) ^ 2 < (N : ℝ) ^ 2 * ‖e‖ := by
      have hstep : C * Real.exp (-ρ * (N : ℝ)) * (N : ℝ) ^ 2 <
          (N : ℝ) * (Real.exp (-ρ * (N : ℝ)) * Real.exp x) := by
        have hpos_f : 0 < (N : ℝ) * Real.exp (-ρ * (N : ℝ)) := mul_pos hNpos (Real.exp_pos _)
        have hlt := mul_lt_mul_of_pos_left hratio hpos_f
        linarith
      rw [← hexp_split] at hstep
      exact lt_of_lt_of_le hstep (ht_ge.trans ht_le)
    nlinarith [sq_pos_of_pos hNpos]

/-- Erratum 4: global uniqueness fails in Theorem 5.2 for nonlinear forcing `f`. For the
polynomial system `f(y) = y(y - 1)` with exact solution `q⋆ = 0` (`ω₁ = 1`, `ω₂ = 0`), all
hypotheses of Theorem 5.2 hold globally (`UniformInfSupStable`, `UniformC1NearTorus`), yet on
every odd grid `n₁, n₂ ≥ 1` both constant vectors `0` and `1` solve `ttsmResidual 1 0 f q̂ = 0`. -/
theorem erratum_global_uniqueness_false :
    let f : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ := fun y _ _ _ ↦ y 0 * (y 0 - 1)
    let df : (Fin 1 → ℝ) → ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun y _ _ ↦ Matrix.of fun _ _ ↦ 2 * y 0 - 1
    let qStar : ℝ → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    SolvesTorusInvariance 1 0 f qStar ∧
    UniformInfSupStable 1 0 df qStar ∧
    UniformC1NearTorus f df qStar ∧
    ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      ∃ q₁ q₂ : StackedVec n₁ n₂ 1,
        ttsmResidual 1 0 f q₁ = 0 ∧ ttsmResidual 1 0 f q₂ = 0 ∧ q₁ ≠ q₂ := by
  intro f df qStar
  have hlin_eq : ∀ n₁ n₂ : ℕ,
      linearizedOp n₁ n₂ 1 0 df qStar =
        linearizedOp n₁ n₂ 1 0 (fun _ _ _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) qStar := by
    intro n₁ n₂
    rw [linearizedOp_def, linearizedOp_def]
    congr 1
    ext idx jdx
    rw [blockDiagJacobian_apply, blockDiagJacobian_apply]
    split_ifs
    · rcases idx with ⟨idx1, a⟩; rcases jdx with ⟨jdx1, b⟩
      fin_cases a; fin_cases b
      simp [df, qStar]
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [solvesTorusInvariance_iff, isDoublyPeriodic_iff]
    refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun _ _ ↦ differentiableAt_const _,
      fun _ _ ↦ by ext i; fin_cases i; simp [f, qStar, deriv_const]⟩
  · rw [uniformInfSupStable_iff]
    obtain ⟨c₀, hc₀, N₀, hinf⟩ := (uniformInfSupStable_iff).mp (inf_sup_D1_add_one qStar)
    refine ⟨c₀, hc₀, N₀, fun n₁ n₂ hn₁ hn₂ h1 h2 z ↦ ?_⟩
    rw [hlin_eq]
    exact hinf n₁ n₂ hn₁ hn₂ h1 h2 z
  · rw [uniformC1NearTorus_iff]
    refine ⟨⟨1, zero_lt_one, fun θ₁ θ₂ y _ ↦ ?_⟩, fun ε hε ↦ ?_⟩
    · have hproj : HasFDerivAt (fun u : Fin 1 → ℝ ↦ u 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      have hcoord : HasFDerivAt (fun u : Fin 1 → ℝ ↦ u 0 * (u 0 - 1))
          ((2 * y 0 - 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y := by
        refine (hproj.mul (hproj.sub_const 1)).congr_fderiv ?_
        ext w
        simp [ContinuousLinearMap.proj_apply]
        ring
      have hlin : (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap =
          ContinuousLinearMap.pi fun _ : Fin 1 ↦
            (2 * y 0 - 1) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) := by
        ext w i
        fin_cases i
        simp [df, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [hlin]
      exact hasFDerivAt_pi.mpr fun _ ↦ hcoord
    · refine ⟨ε / 2, half_pos hε, fun θ₁ θ₂ y hy w ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i
      have hy0 : |y 0| ≤ ε / 2 := by
        have h := norm_le_pi_norm (y - qStar θ₁ θ₂) 0
        simpa [qStar, Real.norm_eq_abs] using h.trans hy
      have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 0
      simp only [df, qStar, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.sub_apply, Matrix.of_apply, Real.norm_eq_abs]
      have hrew : (2 * y 0 - 1 - (2 * 0 - 1)) * w 0 = 2 * y 0 * w 0 := by ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (y 0), abs_nonneg (w 0)]
  · intro n₁ n₂ hn₁ hn₂
    obtain ⟨k₁, rfl⟩ := hn₁
    obtain ⟨k₂, rfl⟩ := hn₂
    refine ⟨0, fun _ ↦ 1, ?_, ?_, ?_⟩
    · ext ⟨⟨m, l⟩, a⟩; fin_cases a
      simp [ttsmResidual_def, Matrix.mulVec_zero, f]
    · ext ⟨⟨m, l⟩, a⟩; fin_cases a
      simp only [ttsmResidual_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero,
        stackedDiff₁_mulVec, stackedForcing_apply, Pi.zero_apply, f, mul_one, sub_self,
        sub_zero]
      exact spectralDiffMatrix_row_sum_zero_odd ⟨k₁, rfl⟩ l
    · intro heq
      have h0 := congr_fun heq ((⟨0, by omega⟩, ⟨0, by omega⟩), 0)
      norm_num at h0


end

end

end Papers.arxiv_2512_13631
