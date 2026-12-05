module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiSchlafli

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Outer-Region Phase, Global Steepest-Descent Variable, and Saddle Inverse

Develops the complex-analytic phase geometry on `ℂ \ (-∞, cosh γ]` (`0 < γ`) for the Schläfli
integral of `Polynomial.jacobiPoly ℝ α β n (Real.cosh γ)` under standard Lean axioms:
`outerSlitDomain`, `outerPhase`, `outerAmplitude`, saddle properties at `Real.exp γ`, global
holomorphic square root `outerW`, threshold `outerDelta`, and saddle inverse `outerSteepestZ`.

## Source correspondence
* `Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520`):
  `\label{Eq:fz1}`, `\label{Eq:gz1}`, `\label{Eq:wz1}`, `\label{Eq:delta}`, lines 307–444.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Outer Slit Domain, Phase, and Amplitude -/

private theorem exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem hasDerivAt_congr {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : 𝕜 → F} {d d' : F} {x : 𝕜}
    (h : HasDerivAt f d x) (hf : ∀ y, g y = f y) (hd : d = d') : HasDerivAt g d' x :=
  hd ▸ h.congr_of_eventuallyEq (Eventually.of_forall hf)

private theorem cosh_lt_exp_of_pos {γ : ℝ} (hγ : 0 < γ) : Real.cosh γ < Real.exp γ := by
  rw [Real.cosh_eq]; linarith [Real.exp_lt_exp.mpr (show -γ < γ by linarith)]

/-- The outer slit plane `ℂ \ (-∞, cosh γ]`, where `z - cosh γ`, `z - 1`, and `z + 1` all lie in
`Complex.slitPlane`. -/
def outerSlitDomain (γ : ℝ) : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ Real.cosh γ < z.re}

theorem outerSlitDomain_def (γ : ℝ) :
    outerSlitDomain γ = {z : ℂ | z.im ≠ 0 ∨ Real.cosh γ < z.re} := by rfl

@[simp] theorem mem_outerSlitDomain_iff {γ : ℝ} {z : ℂ} :
    z ∈ outerSlitDomain γ ↔ z.im ≠ 0 ∨ Real.cosh γ < z.re := by rfl

/-- Inclusion of `outerSlitDomain γ` into `Polynomial.jacobiRightSlitDomain`. -/
theorem outerSlitDomain_subset_jacobiRightSlitDomain (γ : ℝ) :
    outerSlitDomain γ ⊆ Polynomial.jacobiRightSlitDomain := fun _ hz ↦
  hz.elim Or.inl fun hre ↦ Or.inr ((Real.one_le_cosh γ).trans_lt hre)

/-- Openness of `outerSlitDomain γ`. -/
theorem isOpen_outerSlitDomain (γ : ℝ) : IsOpen (outerSlitDomain γ) := by
  rw [show outerSlitDomain γ = {z : ℂ | z.im ≠ 0} ∪ {z : ℂ | Real.cosh γ < z.re} by
    ext z; simp [outerSlitDomain] ]
  exact (isOpen_ne.preimage Complex.continuous_im).union (isOpen_Ioi.preimage Complex.continuous_re)

/-- Membership of the saddle point `Real.exp γ` in `outerSlitDomain γ` for `0 < γ`. -/
theorem exp_mem_outerSlitDomain {γ : ℝ} (hγ : 0 < γ) : (Real.exp γ : ℂ) ∈ outerSlitDomain γ :=
  Or.inr (by rw [Complex.ofReal_re]; exact cosh_lt_exp_of_pos hγ)

/-- Stability of `outerSlitDomain γ` under complex conjugation. -/
theorem conj_mem_outerSlitDomain {γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    starRingEnd ℂ z ∈ outerSlitDomain γ :=
  hz.elim (fun h ↦ Or.inl (by simpa using h)) (fun h ↦ Or.inr (by simpa using h))

/-- Star-convexity of `outerSlitDomain γ` about the saddle point `Real.exp γ` for `0 < γ`. -/
theorem starConvex_outerSlitDomain {γ : ℝ} (hγ : 0 < γ) :
    StarConvex ℝ (Real.exp γ : ℂ) (outerSlitDomain γ) := by
  have hexp := cosh_lt_exp_of_pos hγ
  intro z hz a b ha hb hab
  rw [mem_outerSlitDomain_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
  by_cases hb0 : b = 0
  · subst hb0; replace hab : a = 1 := by linarith
    subst hab; exact Or.inr (by linarith)
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    refine hz.elim (fun him ↦ Or.inl (mul_ne_zero hbpos.ne' him)) (fun hre ↦ Or.inr ?_)
    linarith [mul_le_mul_of_nonneg_left hexp.le ha, mul_lt_mul_of_pos_left hre hbpos,
      show a * Real.cosh γ + b * Real.cosh γ = Real.cosh γ by linear_combination Real.cosh γ * hab]

/-- Every `z ∈ outerSlitDomain γ` satisfies `z - Real.cosh γ ∈ Complex.slitPlane`. -/
theorem sub_cosh_mem_slitPlane {γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    z - (Real.cosh γ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact hz.elim (fun h ↦ Or.inr (by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h))
    (fun h ↦ Or.inl (by rw [Complex.sub_re, Complex.ofReal_re]; linarith))

/-- Every `z ∈ outerSlitDomain γ` satisfies `z - 1 ∈ Complex.slitPlane`. -/
theorem sub_one_mem_slitPlane {γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    z - (1 : ℂ) ∈ Complex.slitPlane :=
  Polynomial.sub_one_mem_slitPlane_of_mem_jacobiRightSlitDomain
    (outerSlitDomain_subset_jacobiRightSlitDomain γ hz)

/-- Every `z ∈ outerSlitDomain γ` satisfies `z + 1 ∈ Complex.slitPlane`. -/
theorem add_one_mem_slitPlane {γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    z + (1 : ℂ) ∈ Complex.slitPlane :=
  Polynomial.add_one_mem_slitPlane_of_mem_jacobiRightSlitDomain
    (outerSlitDomain_subset_jacobiRightSlitDomain γ hz)

/-- The outer-region phase function `f(z) = log(z - cosh γ) - log(z - 1) - log(z + 1)`. -/
noncomputable def outerPhase (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.log (z - Real.cosh γ) - Complex.log (z - 1) - Complex.log (z + 1)

theorem outerPhase_def (γ : ℝ) (z : ℂ) :
    outerPhase γ z = Complex.log (z - Real.cosh γ) - Complex.log (z - 1) - Complex.log (z + 1) := by
  rfl

/-- The outer-region amplitude function `g(z) = (z - 1) ^ α * (z + 1) ^ β / (z - cosh γ)`. -/
noncomputable def outerAmplitude (α β γ : ℝ) (z : ℂ) : ℂ :=
  (z - 1) ^ (α : ℂ) * (z + 1) ^ (β : ℂ) / (z - Real.cosh γ)

theorem outerAmplitude_def (α β γ : ℝ) (z : ℂ) :
    outerAmplitude α β γ z = (z - 1) ^ (α : ℂ) * (z + 1) ^ (β : ℂ) / (z - Real.cosh γ) := by rfl

/-- Conjugate equivariance of `outerPhase γ` on `outerSlitDomain γ`. -/
theorem outerPhase_conj {γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    outerPhase γ (starRingEnd ℂ z) = starRingEnd ℂ (outerPhase γ z) := by
  rw [outerPhase, outerPhase,
    show starRingEnd ℂ z - (Real.cosh γ : ℂ) = starRingEnd ℂ (z - Real.cosh γ) by
      rw [map_sub, Complex.conj_ofReal],
    show starRingEnd ℂ z - 1 = starRingEnd ℂ (z - 1) by rw [map_sub, map_one],
    show starRingEnd ℂ z + 1 = starRingEnd ℂ (z + 1) by rw [map_add, map_one],
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (sub_cosh_mem_slitPlane hz)),
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (sub_one_mem_slitPlane hz)),
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (add_one_mem_slitPlane hz)), map_sub, map_sub]

/-- Pointwise derivative of `outerPhase γ` on `outerSlitDomain γ`. -/
theorem hasDerivAt_outerPhase {γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    HasDerivAt (outerPhase γ) ((z - Real.cosh γ)⁻¹ - (z - 1)⁻¹ - (z + 1)⁻¹) z := by
  have h := ((((hasDerivAt_id' z).sub_const (Real.cosh γ : ℂ)).clog (sub_cosh_mem_slitPlane hz)).sub
    (((hasDerivAt_id' z).sub_const (1 : ℂ)).clog (sub_one_mem_slitPlane hz))).sub
    (((hasDerivAt_id' z).add_const (1 : ℂ)).clog (add_one_mem_slitPlane hz))
  simp only [one_div] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Pointwise complex differentiability of `outerPhase γ` on `outerSlitDomain γ`. -/
theorem differentiableAt_outerPhase {γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    DifferentiableAt ℂ (outerPhase γ) z := (hasDerivAt_outerPhase hz).differentiableAt

/-- Complex differentiability of `outerPhase γ` on `outerSlitDomain γ`. -/
theorem differentiableOn_outerPhase (γ : ℝ) :
    DifferentiableOn ℂ (outerPhase γ) (outerSlitDomain γ) :=
  fun _ hz ↦ (differentiableAt_outerPhase hz).differentiableWithinAt

/-- Pointwise complex differentiability of `outerAmplitude α β γ` on `outerSlitDomain γ`. -/
theorem differentiableAt_outerAmplitude {α β γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    DifferentiableAt ℂ (outerAmplitude α β γ) z :=
  (((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).cpow_const
      (sub_one_mem_slitPlane hz)).mul
    ((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).cpow_const
      (add_one_mem_slitPlane hz))).div
    (differentiableAt_id.sub (differentiableAt_const (Real.cosh γ : ℂ)))
    (Complex.slitPlane_ne_zero (sub_cosh_mem_slitPlane hz))

/-- Complex differentiability of `outerAmplitude α β γ` on `outerSlitDomain γ`. -/
theorem differentiableOn_outerAmplitude (α β γ : ℝ) :
    DifferentiableOn ℂ (outerAmplitude α β γ) (outerSlitDomain γ) :=
  fun _ hz ↦ (differentiableAt_outerAmplitude hz).differentiableWithinAt

/-- Algebraic equivalence between `exp (-n * outerPhase γ z) * outerAmplitude α β γ z` and the
Schläfli integrand on `outerSlitDomain γ`. -/
theorem exp_neg_mul_outerPhase_mul_outerAmplitude (α β γ : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) :
    Complex.exp (-(n : ℂ) * outerPhase γ z) * outerAmplitude α β γ z =
      ((z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) / (z - Real.cosh γ) ^ (n + 1) := by
  have hcne := Complex.slitPlane_ne_zero (sub_cosh_mem_slitPlane hz)
  have h1ne := Complex.slitPlane_ne_zero (sub_one_mem_slitPlane hz)
  have h2ne := Complex.slitPlane_ne_zero (add_one_mem_slitPlane hz)
  have hexp_split : Complex.exp (-(n : ℂ) * outerPhase γ z) =
      Complex.exp ((n : ℂ) * Complex.log (z - 1)) * Complex.exp ((n : ℂ) * Complex.log (z + 1)) /
        Complex.exp ((n : ℂ) * Complex.log (z - Real.cosh γ)) := by
    rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; simp only [outerPhase]; ring
  rw [hexp_split, outerAmplitude,
    show Complex.exp ((n : ℂ) * Complex.log (z - 1)) = (z - 1) ^ (n : ℂ) by
      rw [Complex.cpow_def_of_ne_zero h1ne, mul_comm],
    show Complex.exp ((n : ℂ) * Complex.log (z + 1)) = (z + 1) ^ (n : ℂ) by
      rw [Complex.cpow_def_of_ne_zero h2ne, mul_comm],
    show Complex.exp ((n : ℂ) * Complex.log (z - Real.cosh γ)) = (z - Real.cosh γ) ^ n by
      rw [← Complex.cpow_natCast, Complex.cpow_def_of_ne_zero hcne, mul_comm],
    Complex.cpow_add _ _ h1ne, Complex.cpow_add _ _ h2ne, pow_succ]
  field_simp [hcne]

/-! ### Section 2: Saddle Point Properties and Zero-Uniqueness -/

private theorem exp_sub_cosh_eq_div (γ : ℝ) :
    (Real.exp γ : ℂ) - (Real.cosh γ : ℂ) = ((Real.exp γ : ℂ) ^ 2 - 1) / (2 * (Real.exp γ : ℂ)) := by
  exact_mod_cast (show Real.exp γ - Real.cosh γ = (Real.exp γ ^ 2 - 1) / (2 * Real.exp γ) by
    rw [Real.cosh_eq]; field_simp [(Real.exp_pos γ).ne']; linear_combination -exp_mul_exp_neg γ)

private theorem saddle_rational_identities {e : ℂ} (_he0 : e ≠ 0) (he1 : e - 1 ≠ 0)
    (he2 : e + 1 ≠ 0) (he21 : e ^ 2 - 1 ≠ 0) (h1e2 : 1 - e ^ 2 ≠ 0) :
    ((e ^ 2 - 1) / (2 * e))⁻¹ - (e - 1)⁻¹ - (e + 1)⁻¹ = 0 ∧
      -1 / ((e ^ 2 - 1) / (2 * e)) ^ 2 - -1 / (e - 1) ^ 2 - -1 / (e + 1) ^ 2 =
        2 / (1 - e ^ 2) :=
  ⟨by field_simp; ring, by field_simp; ring⟩

/-- Value of `outerPhase γ` at the saddle point `Real.exp γ` (`0 < γ`). -/
theorem outerPhase_exp {γ : ℝ} (hγ : 0 < γ) :
    outerPhase γ (Real.exp γ) = -(γ : ℂ) - Real.log 2 := by
  have hs := Real.sinh_pos_iff.mpr hγ
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  rw [outerPhase, show ((Real.exp γ : ℂ) - Real.cosh γ) = (Real.sinh γ : ℂ) by
      exact_mod_cast (show Real.exp γ - Real.cosh γ = Real.sinh γ by
        rw [Real.cosh_eq, Real.sinh_eq]; ring),
    show ((Real.exp γ : ℂ) - 1) = ((Real.exp γ - 1 : ℝ) : ℂ) by push_cast; rfl,
    show ((Real.exp γ : ℂ) + 1) = ((Real.exp γ + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hs.le, ← Complex.ofReal_log he1.le, ← Complex.ofReal_log he2.le]
  have hprod : (Real.exp γ - 1) * (Real.exp γ + 1) = 2 * Real.exp γ * Real.sinh γ := by
    rw [Real.sinh_eq]; linear_combination exp_mul_exp_neg γ
  have hmul := Real.log_mul he1.ne' he2.ne'
  rw [hprod, Real.log_mul (by positivity) hs.ne',
    Real.log_mul two_ne_zero (Real.exp_pos γ).ne', Real.log_exp] at hmul
  exact_mod_cast (show Real.log (Real.sinh γ) - Real.log (Real.exp γ - 1) -
    Real.log (Real.exp γ + 1) = -γ - Real.log 2 by linarith)

/-- Vanishing of `deriv (outerPhase γ)` at the saddle point `Real.exp γ` (`0 < γ`). -/
theorem deriv_outerPhase_exp {γ : ℝ} (hγ : 0 < γ) : deriv (outerPhase γ) (Real.exp γ) = 0 := by
  have hz0 := exp_mem_outerSlitDomain hγ
  have he0 : (Real.exp γ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos γ).ne'
  have he1 := Complex.slitPlane_ne_zero (sub_one_mem_slitPlane hz0)
  have he2 := Complex.slitPlane_ne_zero (add_one_mem_slitPlane hz0)
  have he21 : (Real.exp γ : ℂ) ^ 2 - 1 ≠ 0 :=
    (show (Real.exp γ : ℂ) ^ 2 - 1 = ((Real.exp γ : ℂ) - 1) * ((Real.exp γ : ℂ) + 1) by ring) ▸
      mul_ne_zero he1 he2
  rw [(hasDerivAt_outerPhase hz0).deriv, exp_sub_cosh_eq_div]
  exact (saddle_rational_identities he0 he1 he2 he21 (fun h ↦ he21 (by linear_combination -h))).1

/-- Second derivative of `outerPhase γ` at the saddle point `Real.exp γ` (`0 < γ`). -/
theorem iteratedDeriv_two_outerPhase_exp {γ : ℝ} (hγ : 0 < γ) :
    iteratedDeriv 2 (outerPhase γ) (Real.exp γ) = 2 / (1 - Complex.exp (2 * γ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  let a : ℂ := (Real.exp γ : ℂ)
  let d1 : ℂ → ℂ := fun z ↦ (z - Real.cosh γ)⁻¹ - (z - 1)⁻¹ - (z + 1)⁻¹
  have hz0 : a ∈ outerSlitDomain γ := exp_mem_outerSlitDomain hγ
  have hev : deriv (outerPhase γ) =ᶠ[𝓝 a] d1 := by
    filter_upwards [(isOpen_outerSlitDomain γ).mem_nhds hz0] with z hz
    exact (hasDerivAt_outerPhase hz).deriv
  have he0 : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos γ).ne'
  have hec := Complex.slitPlane_ne_zero (sub_cosh_mem_slitPlane hz0)
  have he1 := Complex.slitPlane_ne_zero (sub_one_mem_slitPlane hz0)
  have he2 := Complex.slitPlane_ne_zero (add_one_mem_slitPlane hz0)
  have hd2 : HasDerivAt d1
      (-1 / (a - Real.cosh γ) ^ 2 - -1 / (a - 1) ^ 2 - -1 / (a + 1) ^ 2) a :=
    hasDerivAt_congr
      (((((hasDerivAt_id' a).sub_const (Real.cosh γ : ℂ)).inv hec).sub
        (((hasDerivAt_id' a).sub_const (1 : ℂ)).inv he1)).sub
        (((hasDerivAt_id' a).add_const (1 : ℂ)).inv he2))
      (fun _ ↦ by dsimp only [d1, Pi.sub_apply, Pi.inv_apply]) rfl
  have hexp2 : Complex.exp (2 * (γ : ℂ)) = a ^ 2 := by
    rw [show (2 : ℂ) * (γ : ℂ) = ((γ + γ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Real.exp_add, Complex.ofReal_mul, sq]
  have he21 : a ^ 2 - 1 ≠ 0 :=
    (show a ^ 2 - 1 = (a - 1) * (a + 1) by ring) ▸ mul_ne_zero he1 he2
  rw [show (Real.exp γ : ℂ) = a from rfl, hev.deriv_eq, hd2.deriv, hexp2,
    show a - (Real.cosh γ : ℂ) = (a ^ 2 - 1) / (2 * a) from exp_sub_cosh_eq_div γ]
  exact (saddle_rational_identities he0 he1 he2 he21 (fun h ↦ he21 (by linear_combination -h))).2

/-- Exponential identity for `outerPhase γ z - outerPhase γ (Real.exp γ)` on `outerSlitDomain γ`. -/
theorem exp_outerPhase_sub_exp {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    Complex.exp (outerPhase γ z - outerPhase γ (Real.exp γ)) =
      2 * (Real.exp γ : ℂ) * (z - Real.cosh γ) / (z ^ 2 - 1) := by
  have hcne := Complex.slitPlane_ne_zero (sub_cosh_mem_slitPlane hz)
  have h1ne := Complex.slitPlane_ne_zero (sub_one_mem_slitPlane hz)
  have h2ne := Complex.slitPlane_ne_zero (add_one_mem_slitPlane hz)
  have hz2ne : z ^ 2 - 1 ≠ 0 :=
    (show z ^ 2 - 1 = (z - 1) * (z + 1) by ring) ▸ mul_ne_zero h1ne h2ne
  rw [outerPhase_exp hγ, show ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 by simp, outerPhase,
    show Complex.log (z - Real.cosh γ) - Complex.log (z - 1) - Complex.log (z + 1) -
        (-(γ : ℂ) - Complex.log 2) = Complex.log (z - Real.cosh γ) + (γ : ℂ) + Complex.log 2 -
          (Complex.log (z - 1) + Complex.log (z + 1)) by ring,
    Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_log hcne, Complex.exp_log h1ne, Complex.exp_log h2ne,
    ← Complex.ofReal_exp, Complex.exp_log two_ne_zero]
  field_simp [h1ne, h2ne, hz2ne]; ring

/-- Global zero-uniqueness of `outerPhase γ z - outerPhase γ (Real.exp γ)` on
`outerSlitDomain γ`. -/
theorem outerPhase_eq_exp_iff {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    outerPhase γ z = outerPhase γ (Real.exp γ) ↔ z = Real.exp γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hexp := exp_outerPhase_sub_exp hγ hz
  rw [h, sub_self, Complex.exp_zero] at hexp
  have hz2ne : z ^ 2 - 1 ≠ 0 := (show z ^ 2 - 1 = (z - 1) * (z + 1) by ring) ▸
    mul_ne_zero (Complex.slitPlane_ne_zero (sub_one_mem_slitPlane hz))
      (Complex.slitPlane_ne_zero (add_one_mem_slitPlane hz))
  have hclear : 2 * (Real.exp γ : ℂ) * (z - Real.cosh γ) = z ^ 2 - 1 := by
    linear_combination (div_eq_iff hz2ne).mp hexp.symm
  have hcosh : 2 * (Real.exp γ : ℂ) * (Real.cosh γ : ℂ) = (Real.exp γ : ℂ) ^ 2 + 1 := by
    exact_mod_cast (show 2 * Real.exp γ * Real.cosh γ = Real.exp γ ^ 2 + 1 by
      rw [Real.cosh_eq]; linear_combination exp_mul_exp_neg γ)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination -hclear - hcosh))

/-! ### Section 3: Global Holomorphic Square Root `outerW` -/

private noncomputable def outerPhaseQuot (γ : ℝ) : ℂ → ℂ :=
  dslope (dslope (fun w ↦ outerPhase γ w - outerPhase γ (Real.exp γ)) (Real.exp γ)) (Real.exp γ)

private theorem sub_sq_mul_outerPhaseQuot {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    (z - Real.exp γ) ^ 2 * outerPhaseQuot γ z = outerPhase γ z - outerPhase γ (Real.exp γ) := by
  let F : ℂ → ℂ := fun w ↦ outerPhase γ w - outerPhase γ (Real.exp γ)
  have hdF : dslope F (Real.exp γ) (Real.exp γ) = 0 := by
    rw [dslope_same, deriv_sub_const, deriv_outerPhase_exp hγ]
  have h1 := sub_smul_dslope (dslope F (Real.exp γ)) (Real.exp γ) z
  rw [smul_eq_mul, hdF, sub_zero] at h1
  have h2 := sub_smul_dslope F (Real.exp γ) z
  rw [smul_eq_mul, show F (Real.exp γ) = 0 from sub_self _, sub_zero] at h2
  calc (z - Real.exp γ) ^ 2 * outerPhaseQuot γ z
      = (z - Real.exp γ) * ((z - Real.exp γ) * outerPhaseQuot γ z) := by ring
    _ = outerPhase γ z - outerPhase γ (Real.exp γ) := by rw [outerPhaseQuot, h1, h2]

private theorem differentiableOn_outerPhaseQuot {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableOn ℂ (outerPhaseQuot γ) (outerSlitDomain γ) := by
  have hnhds := (isOpen_outerSlitDomain γ).mem_nhds (exp_mem_outerSlitDomain hγ)
  rw [outerPhaseQuot, Complex.differentiableOn_dslope hnhds, Complex.differentiableOn_dslope hnhds]
  exact (differentiableOn_outerPhase γ).sub (differentiableOn_const _)

private theorem outerPhaseQuot_exp {γ : ℝ} (hγ : 0 < γ) :
    outerPhaseQuot γ (Real.exp γ) = 1 / (1 - Complex.exp (2 * γ)) := by
  let a : ℂ := (Real.exp γ : ℂ)
  have hnhds := (isOpen_outerSlitDomain γ).mem_nhds (exp_mem_outerSlitDomain hγ)
  have hQ_an := (differentiableOn_outerPhaseQuot hγ).analyticOnNhd (isOpen_outerSlitDomain γ)
  have hF_eq : (fun z ↦ outerPhase γ z - outerPhase γ a) =ᶠ[𝓝 a]
      fun z ↦ (z - a) ^ 2 * outerPhaseQuot γ z :=
    Eventually.of_forall fun z ↦ (sub_sq_mul_outerPhaseQuot hγ z).symm
  have hd1 : ∀ᶠ z in 𝓝 a, deriv (fun w ↦ (w - a) ^ 2 * outerPhaseQuot γ w) z =
      2 * (z - a) * outerPhaseQuot γ z + (z - a) ^ 2 * deriv (outerPhaseQuot γ) z := by
    filter_upwards [hnhds] with z hz
    have h : HasDerivAt (fun w ↦ (w - a) ^ 2 * outerPhaseQuot γ w)
        (2 * (z - a) * outerPhaseQuot γ z + (z - a) ^ 2 * deriv (outerPhaseQuot γ) z) z :=
      hasDerivAt_congr ((((hasDerivAt_id' z).sub_const a).pow 2).mul
        (hQ_an z hz).differentiableAt.hasDerivAt) (fun _ ↦ rfl)
        (by dsimp only [Pi.pow_apply, Pi.mul_apply]; ring)
    exact h.deriv
  have hQa := (hQ_an a (exp_mem_outerSlitDomain hγ)).differentiableAt.hasDerivAt
  have hdQa := (hQ_an.deriv a (exp_mem_outerSlitDomain hγ)).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt
      (fun z ↦ 2 * (z - a) * outerPhaseQuot γ z + (z - a) ^ 2 * deriv (outerPhaseQuot γ) z)
      (2 * outerPhaseQuot γ a) a :=
    hasDerivAt_congr
      ((((hasDerivAt_id' a).sub_const a).const_mul (2 : ℂ)).mul hQa |>.add
        ((((hasDerivAt_id' a).sub_const a).pow 2).mul hdQa))
      (fun _ ↦ rfl) (by dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; ring)
  have hit : iteratedDeriv 2 (outerPhase γ) a = 2 * outerPhaseQuot γ a := by
    have hconst : deriv (fun z ↦ outerPhase γ z - outerPhase γ a) = deriv (outerPhase γ) :=
      funext fun _ ↦ deriv_sub_const (outerPhase γ a)
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hconst,
      ((hF_eq.deriv).trans hd1).deriv_eq, hd2.deriv]
  rw [show a = (Real.exp γ : ℂ) from rfl, iteratedDeriv_two_outerPhase_exp hγ] at hit
  linear_combination -hit / 2

private theorem outerPhaseQuot_ne_zero {γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) : outerPhaseQuot γ z ≠ 0 := by
  by_cases hze : z = Real.exp γ
  · rw [hze, outerPhaseQuot_exp hγ]
    refine div_ne_zero one_ne_zero ?_
    rw [show (2 : ℂ) * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    exact_mod_cast (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne
  · intro h0
    have hsq := sub_sq_mul_outerPhaseQuot hγ z
    rw [h0, mul_zero] at hsq
    exact hze ((outerPhase_eq_exp_iff hγ hz).mp (sub_eq_zero.mp hsq.symm))

private noncomputable def outerLogIntegral (γ : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (z - Real.exp γ) *
    deriv (outerPhaseQuot γ) ((Real.exp γ : ℂ) + (t : ℂ) * (z - Real.exp γ)) /
    outerPhaseQuot γ ((Real.exp γ : ℂ) + (t : ℂ) * (z - Real.exp γ))

private theorem seg_mem_outerSlitDomain {γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.exp γ : ℂ) + (t : ℂ) * (z - Real.exp γ) ∈ outerSlitDomain γ := by
  have hsc := starConvex_outerSlitDomain hγ hz (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
  rwa [show (1 - t) • (Real.exp γ : ℂ) + t • z =
    (Real.exp γ : ℂ) + (t : ℂ) * (z - Real.exp γ) by
      simp only [Complex.real_smul]; push_cast; ring] at hsc

private theorem exp_outerLogIntegral {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    Complex.exp (outerLogIntegral γ z) = outerPhaseQuot γ z / outerPhaseQuot γ (Real.exp γ) := by
  let a : ℂ := (Real.exp γ : ℂ)
  let Q := outerPhaseQuot γ
  have hQ_diff := differentiableOn_outerPhaseQuot hγ
  have hdQ_cont := (hQ_diff.analyticOnNhd (isOpen_outerSlitDomain γ)).deriv.continuousOn
  let seg : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (z - a)
  have hseg_cont : Continuous seg :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let U : Set ℝ := {t : ℝ | seg t ∈ outerSlitDomain γ}
  have hU_open : IsOpen U := (isOpen_outerSlitDomain γ).preimage hseg_cont
  have hIcc_U : Set.Icc (0 : ℝ) 1 ⊆ U := fun _ ht ↦ seg_mem_outerSlitDomain hγ hz ht.1 ht.2
  let integrand : ℝ → ℂ := fun t ↦ (z - a) * deriv Q (seg t) / Q (seg t)
  have hint_cont : ContinuousOn integrand U :=
    ((continuousOn_const.mul (hdQ_cont.comp hseg_cont.continuousOn fun _ ht ↦ ht)).div
      (hQ_diff.continuousOn.comp hseg_cont.continuousOn fun _ ht ↦ ht))
      fun _ ht ↦ outerPhaseQuot_ne_zero hγ ht
  let g : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, integrand s
  let psi : ℝ → ℂ := fun t ↦ Complex.exp (-g t) * (Q (seg t) / Q a)
  have hQa : Q a ≠ 0 := outerPhaseQuot_ne_zero hγ (exp_mem_outerSlitDomain hγ)
  have hpsi_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt psi 0 t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htU : t ∈ U := hIcc_U ht
    have hsub : Set.uIcc 0 t ⊆ U := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; exact hIcc_U ⟨hs.1, hs.2.trans ht.2⟩
    have hg_d := intervalIntegral.integral_hasDerivAt_right
      ((hint_cont.mono hsub).intervalIntegrable)
      (hint_cont.stronglyMeasurableAtFilter hU_open t htU)
      (hint_cont.continuousAt (hU_open.mem_nhds htU))
    have hseg_d : HasDerivAt seg (z - a) t :=
      hasDerivAt_congr (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - a)).const_add a)
        (fun _ ↦ rfl) (by simp)
    have hQ_d := ((hQ_diff.differentiableAt
      ((isOpen_outerSlitDomain γ).mem_nhds htU)).hasDerivAt.comp t hseg_d).div_const (Q a)
    have hQt : Q (seg t) ≠ 0 := outerPhaseQuot_ne_zero hγ htU
    exact hasDerivAt_congr (hg_d.neg.cexp.mul hQ_d) (fun _ ↦ rfl)
      (by dsimp only [integrand, Q, Function.comp_apply, Pi.neg_apply] at hQt hQa ⊢
          field_simp [hQt, hQa]; ring)
  have hconst : psi 1 - psi 0 = 0 := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hpsi_deriv
      intervalIntegrable_const).symm
  have hpsi0 : psi 0 = 1 := by
    dsimp only [psi, g, seg]
    rw [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero, div_self hQa]
  have hpsi1 : Complex.exp (-outerLogIntegral γ z) * (Q z / Q a) = 1 := by
    simpa [psi, g, seg, outerLogIntegral, integrand, a, Q] using (sub_eq_zero.mp hconst).trans hpsi0
  rw [Complex.exp_neg] at hpsi1
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).mp hpsi1

private theorem continuousOn_outerLogIntegral {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (outerLogIntegral γ) (outerSlitDomain γ) := by
  let a : ℂ := (Real.exp γ : ℂ)
  let Q := outerPhaseQuot γ
  have hQ_diff := differentiableOn_outerPhaseQuot hγ
  have hdQ_cont := (hQ_diff.analyticOnNhd (isOpen_outerSlitDomain γ)).deriv.continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  let seg : outerSlitDomain γ × ℝ → ℂ := fun p ↦ a + ((proj p.2 : ℝ) : ℂ) * ((p.1 : ℂ) - a)
  have hseg_mem : ∀ p, seg p ∈ outerSlitDomain γ := fun p ↦
    seg_mem_outerSlitDomain hγ p.1.2 (proj p.2).2.1 (proj p.2).2.2
  have hseg_cont : Continuous seg :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_snd))).mul
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
  let F : outerSlitDomain γ → ℝ → ℂ := fun z t ↦
    ((z : ℂ) - a) * deriv Q (seg (z, t)) / Q (seg (z, t))
  have hF_cont : Continuous F.uncurry :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).mul
      (hdQ_cont.comp_continuous hseg_cont hseg_mem)).div
      (hQ_diff.continuousOn.comp_continuous hseg_cont hseg_mem)
      fun p ↦ outerPhaseQuot_ne_zero hγ (hseg_mem p)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF_cont 0 1).congr fun z ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp [F, seg, proj, a, Q, Set.projIcc_of_mem zero_le_one ht]

private theorem differentiableOn_outerLogIntegral {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableOn ℂ (outerLogIntegral γ) (outerSlitDomain γ) := by
  have hL_cont := continuousOn_outerLogIntegral hγ
  have hQ_diff := differentiableOn_outerPhaseQuot hγ
  intro z₀ hz₀
  let L := outerLogIntegral γ
  let Q := outerPhaseQuot γ
  have hstrip : ∀ᶠ z in 𝓝 z₀, |(L z - L z₀).im| < Real.pi :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.comp
      ((hL_cont.continuousAt ((isOpen_outerSlitDomain γ).mem_nhds hz₀)).sub continuousAt_const))
      (Iio_mem_nhds (by simpa [L] using Real.pi_pos))
  have hev_eq : L =ᶠ[𝓝 z₀] fun z ↦ L z₀ + Complex.log (Q z / Q z₀) := by
    filter_upwards [hstrip, (isOpen_outerSlitDomain γ).mem_nhds hz₀] with z hz_im hzΩ
    have h_abs := abs_lt.mp hz_im
    have hQa : Q (Real.exp γ) ≠ 0 := outerPhaseQuot_ne_zero hγ (exp_mem_outerSlitDomain hγ)
    have hexp_sub : Complex.exp (L z - L z₀) = Q z / Q z₀ := by
      dsimp only [L]
      rw [Complex.exp_sub, exp_outerLogIntegral hγ hzΩ, exp_outerLogIntegral hγ hz₀]
      exact div_div_div_cancel_right₀ hQa (Q z) (Q z₀)
    rw [← hexp_sub, Complex.log_exp h_abs.1 h_abs.2.le]; ring
  have hdiv_slit : Q z₀ / Q z₀ ∈ Complex.slitPlane := by
    rw [div_self (outerPhaseQuot_ne_zero hγ hz₀)]; exact Complex.one_mem_slitPlane
  exact (((((hQ_diff.differentiableAt ((isOpen_outerSlitDomain γ).mem_nhds hz₀)).div_const
    (Q z₀)).clog hdiv_slit).const_add (L z₀)).congr_of_eventuallyEq hev_eq).differentiableWithinAt

/-- Global holomorphic steepest-descent square-root variable `w(z)` on `outerSlitDomain γ`
satisfying `w(z)^2 = outerPhase γ z - outerPhase γ (Real.exp γ)` and
`w'(Real.exp γ) = -Complex.I / Real.sqrt (Real.exp (2 * γ) - 1)`. -/
noncomputable def outerW (γ : ℝ) (z : ℂ) : ℂ :=
  (-Complex.I / (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ)) * (z - Real.exp γ) *
    Complex.exp (outerLogIntegral γ z / 2)

theorem outerW_def (γ : ℝ) (z : ℂ) :
    outerW γ z = (-Complex.I / (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ)) * (z - Real.exp γ) *
      Complex.exp ((∫ t in (0 : ℝ)..1, (z - Real.exp γ) *
        deriv (dslope (dslope (fun w ↦ outerPhase γ w - outerPhase γ (Real.exp γ)) (Real.exp γ))
          (Real.exp γ)) ((Real.exp γ : ℂ) + (t : ℂ) * (z - Real.exp γ)) /
        dslope (dslope (fun w ↦ outerPhase γ w - outerPhase γ (Real.exp γ)) (Real.exp γ))
          (Real.exp γ) ((Real.exp γ : ℂ) + (t : ℂ) * (z - Real.exp γ))) / 2) := by rfl

/-- Pointwise complex differentiability of `outerW γ` on `outerSlitDomain γ` (`0 < γ`). -/
theorem differentiableAt_outerW {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    DifferentiableAt ℂ (outerW γ) z :=
  ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))).mul
    ((((differentiableOn_outerLogIntegral hγ).differentiableAt
      ((isOpen_outerSlitDomain γ).mem_nhds hz)).div_const 2).cexp)

/-- Complex differentiability of `outerW γ` on `outerSlitDomain γ` (`0 < γ`). -/
theorem differentiableOn_outerW {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableOn ℂ (outerW γ) (outerSlitDomain γ) :=
  fun _ hz ↦ (differentiableAt_outerW hγ hz).differentiableWithinAt

private theorem c_sq_eq_outerPhaseQuot_exp {γ : ℝ} (hγ : 0 < γ) :
    (-Complex.I / (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ)) ^ 2 = outerPhaseQuot γ (Real.exp γ) := by
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hsqrt_sq : ((Real.sqrt (Real.exp (2 * γ) - 1) : ℂ)) ^ 2 = Complex.exp (2 * γ) - 1 := by
    rw [show (2 : ℂ) * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    exact_mod_cast Real.sq_sqrt h2g.le
  rw [div_pow, neg_sq, Complex.I_sq, hsqrt_sq, outerPhaseQuot_exp hγ]
  have hne : 1 - Complex.exp (2 * (γ : ℂ)) ≠ 0 := by
    rw [show (2 : ℂ) * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    exact_mod_cast (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne
  have hne' : Complex.exp (2 * (γ : ℂ)) - 1 ≠ 0 := fun h ↦ hne (by linear_combination -h)
  field_simp [hne, hne']; ring

/-- Square identity `(outerW γ z)^2 = outerPhase γ z - outerPhase γ (Real.exp γ)` on
`outerSlitDomain γ` (`0 < γ`). -/
theorem outerW_sq {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    (outerW γ z) ^ 2 = outerPhase γ z - outerPhase γ (Real.exp γ) := by
  have hQa := outerPhaseQuot_ne_zero hγ (exp_mem_outerSlitDomain hγ)
  calc (outerW γ z) ^ 2
      = (-Complex.I / (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ)) ^ 2 *
          (z - Real.exp γ) ^ 2 * Complex.exp (outerLogIntegral γ z) := by
        rw [outerW, mul_pow, mul_pow, sq (Complex.exp _), ← Complex.exp_add, add_halves]
    _ = outerPhaseQuot γ (Real.exp γ) * (z - Real.exp γ) ^ 2 *
          (outerPhaseQuot γ z / outerPhaseQuot γ (Real.exp γ)) := by
        rw [c_sq_eq_outerPhaseQuot_exp hγ, exp_outerLogIntegral hγ hz]
    _ = (z - Real.exp γ) ^ 2 * outerPhaseQuot γ z := by field_simp [hQa]
    _ = outerPhase γ z - outerPhase γ (Real.exp γ) := sub_sq_mul_outerPhaseQuot hγ z

@[simp] theorem outerW_cexp (γ : ℝ) : outerW γ (Complex.exp (γ : ℂ)) = 0 := by
  rw [← Complex.ofReal_exp]
  simp [outerW]

theorem outerW_exp (γ : ℝ) : outerW γ (Real.exp γ) = 0 := by simp [outerW]

/-- Zero-uniqueness of `outerW γ` on `outerSlitDomain γ` (`0 < γ`). -/
theorem outerW_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    outerW γ z = 0 ↔ z = Real.exp γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, outerW_exp]⟩
  have hsq := outerW_sq hγ hz
  rw [h, zero_pow two_ne_zero] at hsq
  exact (outerPhase_eq_exp_iff hγ hz).mp (sub_eq_zero.mp hsq.symm)

/-- Normalization `deriv (outerW γ) (Real.exp γ) = -Complex.I / Real.sqrt (Real.exp (2 * γ) - 1)`
for `0 < γ`. -/
theorem deriv_outerW_exp {γ : ℝ} (hγ : 0 < γ) :
    deriv (outerW γ) (Real.exp γ) = -Complex.I / (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ) := by
  let a : ℂ := (Real.exp γ : ℂ)
  let c : ℂ := -Complex.I / (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ)
  have hL_diff : DifferentiableAt ℂ (fun z ↦ Complex.exp (outerLogIntegral γ z / 2)) a :=
    (((differentiableOn_outerLogIntegral hγ).differentiableAt
      ((isOpen_outerSlitDomain γ).mem_nhds (exp_mem_outerSlitDomain hγ))).div_const 2).cexp
  have hLa : outerLogIntegral γ a = 0 := by simp [outerLogIntegral, a]
  exact (hasDerivAt_congr ((((hasDerivAt_id' a).sub_const a).const_mul c).mul hL_diff.hasDerivAt)
    (fun _ ↦ rfl) (by simp [hLa, c])).deriv

private theorem eq_one_of_sq_eq_one_uIcc {q : ℝ → ℂ} {a b : ℝ}
    (hq_cont : ContinuousOn q (Set.uIcc a b))
    (hq_sq : ∀ t ∈ Set.uIcc a b, q t ^ 2 = 1) (hqa : q a = 1) : q b = 1 := by
  by_contra hqb
  have hdichot : ∀ t ∈ Set.uIcc a b, ‖q t - 1‖ = 0 ∨ ‖q t - 1‖ = 2 := fun t ht ↦ by
    rcases mul_eq_zero.mp (show (q t - 1) * (q t + 1) = 0 by linear_combination hq_sq t ht) with
      h1 | h2
    · exact Or.inl (by rw [h1, norm_zero])
    · exact Or.inr (by rw [show q t = -1 by linear_combination h2, show (-1 : ℂ) - 1 = -2 by ring,
        norm_neg, Complex.norm_ofNat])
  have hnb := (hdichot b right_mem_uIcc).resolve_left (sub_ne_zero.mpr hqb ∘ norm_eq_zero.mp)
  have hivt := intermediate_value_uIcc (f := fun t ↦ ‖q t - 1‖)
    ((hq_cont.sub continuousOn_const).norm)
  rw [show ‖q a - 1‖ = 0 by rw [hqa, sub_self, norm_zero], hnb, Set.uIcc_of_le zero_le_two] at hivt
  obtain ⟨t, ht, ht1⟩ := hivt ⟨zero_le_one, one_le_two⟩
  rcases hdichot t ht with h0 | h2 <;> linarith

/-- Conjugate anti-symmetry `outerW γ (conj z) = -conj (outerW γ z)` on `outerSlitDomain γ`. -/
theorem outerW_conj {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    outerW γ (starRingEnd ℂ z) = -starRingEnd ℂ (outerW γ z) := by
  let a : ℂ := (Real.exp γ : ℂ)
  let c : ℂ := -Complex.I / (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ)
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (by exact_mod_cast (Real.sqrt_pos.mpr h2g).ne')
  have ha_conj : starRingEnd ℂ a = a := Complex.conj_ofReal _
  have hc_conj : -starRingEnd ℂ c = c := by
    simp only [c, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  let H : ℂ → ℂ := fun w ↦ c * Complex.exp (outerLogIntegral γ w / 2)
  have hH_ne : ∀ w, H w ≠ 0 := fun _ ↦ mul_ne_zero hc_ne (Complex.exp_ne_zero _)
  have hH_cont : ContinuousOn H (outerSlitDomain γ) :=
    continuousOn_const.mul (((continuousOn_outerLogIntegral hγ).div_const 2).cexp)
  have hH_sq : ∀ w ∈ outerSlitDomain γ, (H w) ^ 2 = outerPhaseQuot γ w := fun w hw ↦ by
    have hQa : outerPhaseQuot γ a ≠ 0 := outerPhaseQuot_ne_zero hγ (exp_mem_outerSlitDomain hγ)
    calc (H w) ^ 2 = c ^ 2 * Complex.exp (outerLogIntegral γ w) := by
          simp only [H, mul_pow, sq (Complex.exp _), ← Complex.exp_add, add_halves]
      _ = outerPhaseQuot γ a * (outerPhaseQuot γ w / outerPhaseQuot γ a) := by
          rw [c_sq_eq_outerPhaseQuot_exp hγ, exp_outerLogIntegral hγ hw]
      _ = outerPhaseQuot γ w := by field_simp [hQa]
  have hQ_conj : ∀ w ∈ outerSlitDomain γ,
      outerPhaseQuot γ (starRingEnd ℂ w) = starRingEnd ℂ (outerPhaseQuot γ w) := fun w hw ↦ by
    by_cases hwe : w = a
    · rw [hwe, ha_conj, show a = (Real.exp γ : ℂ) from rfl, outerPhaseQuot_exp hγ,
        show (2 : ℂ) * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
      simp only [map_div₀, map_one, map_sub, Complex.conj_ofReal]
    · have hsub_ne : starRingEnd ℂ w - a ≠ 0 := by
        rw [← ha_conj, ← map_sub]; exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hwe)
      have h1 := sub_sq_mul_outerPhaseQuot hγ (starRingEnd ℂ w)
      have h2 := congrArg (starRingEnd ℂ) (sub_sq_mul_outerPhaseQuot hγ w)
      have hfa : starRingEnd ℂ (outerPhase γ (Real.exp γ)) = outerPhase γ (Real.exp γ) := by
        rw [outerPhase_exp hγ, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]
      rw [map_mul, map_pow, map_sub, Complex.conj_ofReal, map_sub, ← outerPhase_conj hw, hfa] at h2
      exact mul_left_cancel₀ (pow_ne_zero 2 hsub_ne) (h1.trans h2.symm)
  let seg : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (z - a)
  have hseg_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, seg t ∈ outerSlitDomain γ := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact seg_mem_outerSlitDomain hγ hz ht.1 ht.2
  have hseg_cont : Continuous seg :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let q : ℝ → ℂ := fun t ↦ H (starRingEnd ℂ (seg t)) / (-starRingEnd ℂ (H (seg t)))
  have hq_cont : ContinuousOn q (Set.uIcc 0 1) :=
    (hH_cont.comp (Complex.continuous_conj.comp hseg_cont).continuousOn
      fun t ht ↦ conj_mem_outerSlitDomain (hseg_mem t ht)).div
      ((Complex.continuous_conj.continuousOn.comp
        (hH_cont.comp hseg_cont.continuousOn hseg_mem) (Set.mapsTo_univ _ _)).neg)
      fun _ _ ↦ neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr (hH_ne _))
  have hq_sq : ∀ t ∈ Set.uIcc 0 1, q t ^ 2 = 1 := fun t ht ↦ by
    have hw := hseg_mem t ht
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (neg_ne_zero.mpr
      ((map_ne_zero (starRingEnd ℂ)).mpr (hH_ne _)))), neg_sq, ← map_pow,
      hH_sq _ (conj_mem_outerSlitDomain hw), hH_sq _ hw, hQ_conj _ hw]
  have hq0 : q 0 = 1 := by
    have hHa : H a = c := by simp [H, outerLogIntegral, a]
    dsimp only [q, seg]; rw [Complex.ofReal_zero, zero_mul, add_zero, ha_conj, hHa, hc_conj,
      div_self hc_ne]
  have hq1 := eq_one_of_sq_eq_one_uIcc hq_cont hq_sq hq0
  rw [div_eq_one_iff_eq (neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr (hH_ne _)))] at hq1
  have hHz : H (starRingEnd ℂ z) = -starRingEnd ℂ (H z) := by
    simpa only [seg, Complex.ofReal_one, one_mul, add_sub_cancel] using hq1
  have hw_eq : ∀ w, outerW γ w = (w - a) * H w := fun w ↦ by dsimp only [outerW, H, a, c]; ring
  rw [hw_eq (starRingEnd ℂ z), hw_eq z, hHz]; dsimp only [H]
  simp only [map_mul, map_sub, ha_conj]; ring

/-! ### Section 4: Threshold `outerDelta` and Steepest-Descent Inverse `outerSteepestZ` -/

/-- The outer-region truncation threshold `δ(γ)`. -/
noncomputable def outerDelta (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (min 1 (Real.sqrt (2 * γ)))
    (min (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
      (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1))))))

theorem outerDelta_def (γ : ℝ) :
    outerDelta γ = (1 / 2 : ℝ) * min (min 1 (Real.sqrt (2 * γ)))
      (min (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
        (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1)))))) := by
  rfl

private theorem log_four_mul_cosh_add_one_sub_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < Real.log (4 * (Real.cosh γ + 1)) - γ := by
  have hpos : 0 < 4 * (Real.cosh γ + 1) := by linarith [Real.one_lt_cosh.mpr hγ.ne']
  have hlt : Real.exp γ < 4 * (Real.cosh γ + 1) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos γ, Real.exp_pos (-γ)]
  linarith [Real.lt_log_iff_exp_lt hpos |>.mpr hlt]

private theorem log_cosh_add_two_sq_div_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1))) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  exact Real.log_pos ((one_lt_div (by nlinarith)).mpr (by nlinarith))

/-- Strict positivity `0 < outerDelta γ` for `0 < γ`. -/
theorem outerDelta_pos {γ : ℝ} (hγ : 0 < γ) : 0 < outerDelta γ := by
  rw [outerDelta]
  have := Real.sqrt_pos.mpr (by positivity : 0 < 2 * γ)
  have := Real.sqrt_pos.mpr (log_four_mul_cosh_add_one_sub_pos hγ)
  have := Real.sqrt_pos.mpr (log_cosh_add_two_sq_div_pos hγ)
  positivity

/-- Upper bound `outerDelta γ ≤ 1 / 2`. -/
theorem outerDelta_le_half (γ : ℝ) : outerDelta γ ≤ 1 / 2 := by
  rw [outerDelta]
  linarith [min_le_left (min 1 (Real.sqrt (2 * γ)))
    (min (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
      (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1)))))),
    min_le_left (1 : ℝ) (Real.sqrt (2 * γ))]

private theorem four_mul_outerDelta_sq_le_of_le_sqrt {γ x : ℝ} (hγ : 0 < γ)
    (h : 2 * outerDelta γ ≤ Real.sqrt x) (hx : 0 ≤ x) : 4 * outerDelta γ ^ 2 ≤ x :=
  (show 4 * outerDelta γ ^ 2 ≤ Real.sqrt x ^ 2 by nlinarith [outerDelta_pos hγ]).trans_eq
    (Real.sq_sqrt hx)

/-- Bound `4 * outerDelta γ ^ 2 ≤ 1` for `0 < γ`. -/
theorem four_mul_outerDelta_sq_le_one {γ : ℝ} (hγ : 0 < γ) : 4 * outerDelta γ ^ 2 ≤ 1 := by
  nlinarith [(outerDelta_pos hγ).le, outerDelta_le_half γ]

/-- Bound `4 * outerDelta γ ^ 2 ≤ 2 * γ` for `0 < γ`. -/
theorem four_mul_outerDelta_sq_le_two_mul {γ : ℝ} (hγ : 0 < γ) : 4 * outerDelta γ ^ 2 ≤ 2 * γ :=
  four_mul_outerDelta_sq_le_of_le_sqrt hγ (by
    rw [outerDelta]; linarith [min_le_left (min 1 (Real.sqrt (2 * γ)))
      (min (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
        (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1)))))),
      min_le_right (1 : ℝ) (Real.sqrt (2 * γ))]) (by positivity)

/-- Bound `4 * outerDelta γ ^ 2 ≤ Real.log (4 * (Real.cosh γ + 1)) - γ` for `0 < γ`. -/
theorem four_mul_outerDelta_sq_le_log_outer {γ : ℝ} (hγ : 0 < γ) :
    4 * outerDelta γ ^ 2 ≤ Real.log (4 * (Real.cosh γ + 1)) - γ :=
  four_mul_outerDelta_sq_le_of_le_sqrt hγ (by
    rw [outerDelta]; linarith [min_le_right (min 1 (Real.sqrt (2 * γ)))
      (min (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
        (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1)))))),
      min_le_left (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
        (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1)))))])
    (log_four_mul_cosh_add_one_sub_pos hγ).le

/-- Bound `4 * outerDelta γ ^ 2 ≤ Real.log ((cosh γ + 2)^2 / (cosh γ * (cosh γ - 1)))` (`0 < γ`). -/
theorem four_mul_outerDelta_sq_le_log_inner {γ : ℝ} (hγ : 0 < γ) :
    4 * outerDelta γ ^ 2 ≤
      Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1))) :=
  four_mul_outerDelta_sq_le_of_le_sqrt hγ (by
    rw [outerDelta]; linarith [min_le_right (min 1 (Real.sqrt (2 * γ)))
      (min (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
        (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1)))))),
      min_le_right (Real.sqrt (Real.log (4 * (Real.cosh γ + 1)) - γ))
        (Real.sqrt (Real.log ((Real.cosh γ + 2) ^ 2 / (Real.cosh γ * (Real.cosh γ - 1)))))])
    (log_cosh_add_two_sq_div_pos hγ).le

/-- For `u ∈ [-outerDelta γ, outerDelta γ]` (`0 < γ`), `u ^ 2 < 2 * γ`. -/
theorem sq_lt_two_mul_of_mem_Icc_outerDelta {γ u : ℝ} (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) : u ^ 2 < 2 * γ := by
  nlinarith [hu.1, hu.2, outerDelta_pos hγ, four_mul_outerDelta_sq_le_two_mul hγ]

private theorem eq_zero_of_exp_eq_one_uIcc {D : ℝ → ℂ} {b : ℝ}
    (hD_cont : ContinuousOn D (Set.uIcc 0 b))
    (hD_exp : ∀ t ∈ Set.uIcc 0 b, Complex.exp (D t) = 1) (hD0 : D 0 = 0) : D b = 0 := by
  by_contra hDb
  have hgap : ∀ t ∈ Set.uIcc 0 b, ‖D t‖ = 0 ∨ 2 * Real.pi ≤ ‖D t‖ := fun t ht ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hD_exp t ht)
    by_cases hn0 : n = 0
    · exact Or.inl (by simp [hn, hn0])
    · right
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_pos]
  have hnb := (hgap b right_mem_uIcc).resolve_left (norm_ne_zero_iff.mpr hDb)
  have hivt := intermediate_value_uIcc (f := fun t ↦ ‖D t‖) hD_cont.norm
  rw [show ‖D 0‖ = 0 by simp [hD0], Set.uIcc_of_le (norm_nonneg _)] at hivt
  obtain ⟨t, ht, ht1⟩ := hivt ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
  rcases hgap t ht with h0 | h2pi <;> linarith [Real.two_le_pi]

private theorem exp_outerPhase_sub_exp_of_norm_sub_cosh {γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) (hnorm : ‖z - Real.cosh γ‖ = Real.sinh γ) :
    Complex.exp (outerPhase γ z - outerPhase γ (Real.exp γ)) = (Real.exp γ : ℂ) / (z.re : ℂ) := by
  let w := z - (Real.cosh γ : ℂ)
  have hw_conj : w * starRingEnd ℂ w = (Real.sinh γ : ℂ) ^ 2 := by
    rw [Complex.mul_conj]; exact_mod_cast (Complex.normSq_eq_norm_sq w).trans (by rw [hnorm])
  have hc2 : (Real.cosh γ : ℂ) ^ 2 - 1 = (Real.sinh γ : ℂ) ^ 2 := by
    exact_mod_cast (show Real.cosh γ ^ 2 - 1 = Real.sinh γ ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq γ])
  have hw_sum : w + starRingEnd ℂ w + 2 * (Real.cosh γ : ℂ) = 2 * (z.re : ℂ) := by
    have : w + starRingEnd ℂ w = 2 * (w.re : ℂ) := by simpa [two_mul] using Complex.add_conj w
    rw [this, show (w.re : ℂ) = (z.re : ℂ) - Real.cosh γ by simp [w] ]; ring
  have hz2 : z ^ 2 - 1 = 2 * (z.re : ℂ) * w := by
    calc z ^ 2 - 1 = w ^ 2 + 2 * (Real.cosh γ : ℂ) * w + ((Real.cosh γ : ℂ) ^ 2 - 1) := by
          dsimp only [w]; ring
      _ = w * (w + starRingEnd ℂ w + 2 * (Real.cosh γ : ℂ)) := by rw [hc2, ← hw_conj]; ring
      _ = 2 * (z.re : ℂ) * w := by rw [hw_sum]; ring
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero (sub_cosh_mem_slitPlane hz)
  have hre_pos : 0 < z.re := by
    have h1 : |z.re - Real.cosh γ| ≤ Real.sinh γ :=
      hnorm ▸ (Complex.abs_re_le_norm (z - Real.cosh γ)).trans_eq'
        (by rw [Complex.sub_re, Complex.ofReal_re])
    have h2 : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [(abs_le.mp h1).1, Real.exp_pos (-γ)]
  have hre_ne : (z.re : ℂ) ≠ 0 := by exact_mod_cast hre_pos.ne'
  rw [exp_outerPhase_sub_exp hγ hz, hz2, show z - (Real.cosh γ : ℂ) = w from rfl]
  field_simp [hw_ne, hre_ne]

/-- Steepest-descent circle parameterization `z(θ) = cosh γ + sinh γ * exp (I * θ)`. -/
noncomputable def outerCircleZ (γ θ : ℝ) : ℂ :=
  (Real.cosh γ : ℂ) + (Real.sinh γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

theorem outerCircleZ_def (γ θ : ℝ) :
    outerCircleZ γ θ = (Real.cosh γ : ℂ) + (Real.sinh γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
  by rfl

/-- For `0 < γ` and `θ ∈ (-π, π)`, `outerCircleZ γ θ ∈ outerSlitDomain γ`. -/
theorem outerCircleZ_mem_outerSlitDomain {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) : outerCircleZ γ θ ∈ outerSlitDomain γ := by
  rw [mem_outerSlitDomain_iff]
  by_cases hθ0 : θ = 0
  · subst hθ0; right
    rw [show (outerCircleZ γ 0).re = Real.exp γ by
      simp only [outerCircleZ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        Complex.add_re, Complex.ofReal_re, Real.cosh_eq, Real.sinh_eq]; ring]
    exact cosh_lt_exp_of_pos hγ
  · left
    have him : (outerCircleZ γ θ).im = Real.sinh γ * Real.sin θ := by
      rw [outerCircleZ, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    rw [him]
    exact mul_ne_zero (Real.sinh_pos_iff.mpr hγ).ne' ((lt_or_gt_of_ne hθ0).elim
      (fun h ↦ (Real.sin_neg_of_neg_of_neg_pi_lt h hθ.1).ne)
      (fun h ↦ (Real.sin_pos_of_pos_of_lt_pi h hθ.2).ne'))

/-- Nonnegativity `0 ≤ γ - Real.log (Real.cosh γ + Real.sinh γ * Real.cos θ)` for `0 < γ`. -/
theorem nonneg_sub_log_cosh_add_sinh_mul_cos {γ θ : ℝ} (hγ : 0 < γ) :
    0 ≤ γ - Real.log (Real.cosh γ + Real.sinh γ * Real.cos θ) := by
  have hs := Real.sinh_pos_iff.mpr hγ
  have hpos : 0 < Real.cosh γ + Real.sinh γ * Real.cos θ := by
    have : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    nlinarith [Real.neg_one_le_cos θ, Real.exp_pos (-γ)]
  have hle : Real.cosh γ + Real.sinh γ * Real.cos θ ≤ Real.exp γ := by
    have : Real.cosh γ + Real.sinh γ = Real.exp γ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    nlinarith [Real.cos_le_one θ]
  linarith [Real.log_le_iff_le_exp hpos |>.mpr hle]

/-- Exact real phase difference along `outerCircleZ γ θ` for `θ ∈ (-π, π)` (`0 < γ`). -/
theorem outerPhase_outerCircleZ_sub_exp {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    outerPhase γ (outerCircleZ γ θ) - outerPhase γ (Real.exp γ) =
      ((γ - Real.log (Real.cosh γ + Real.sinh γ * Real.cos θ) : ℝ) : ℂ) := by
  have hsub : Set.uIcc 0 θ ⊆ Set.Ioo (-Real.pi) Real.pi := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hpos : ∀ t : ℝ, 0 < Real.cosh γ + Real.sinh γ * Real.cos t := fun t ↦ by
    have : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    nlinarith [Real.sinh_pos_iff.mpr hγ, Real.neg_one_le_cos t, Real.exp_pos (-γ)]
  let D : ℝ → ℂ := fun t ↦ outerPhase γ (outerCircleZ γ t) - outerPhase γ (Real.exp γ) -
    ((γ - Real.log (Real.cosh γ + Real.sinh γ * Real.cos t) : ℝ) : ℂ)
  have hc_cont : Continuous (outerCircleZ γ) := continuous_const.add
    (continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp))
  have hD_cont : ContinuousOn D (Set.uIcc 0 θ) :=
    (((differentiableOn_outerPhase γ).continuousOn.sub continuousOn_const).comp hc_cont.continuousOn
      fun _ ht ↦ outerCircleZ_mem_outerSlitDomain hγ (hsub ht)).sub
      (Complex.continuous_ofReal.comp (continuous_const.sub
        ((continuous_const.add (continuous_const.mul Real.continuous_cos)).log
          fun t ↦ (hpos t).ne'))).continuousOn
  have hD_exp : ∀ t ∈ Set.uIcc 0 θ, Complex.exp (D t) = 1 := fun t ht ↦ by
    have hnorm : ‖outerCircleZ γ t - Real.cosh γ‖ = Real.sinh γ := by
      rw [show outerCircleZ γ t - Real.cosh γ =
        (Real.sinh γ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) by simp [outerCircleZ, mul_comm],
        norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sinh_pos_iff.mpr hγ).le]
    have hre : (outerCircleZ γ t).re = Real.cosh γ + Real.sinh γ * Real.cos t := by
      rw [outerCircleZ, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    dsimp only [D]
    rw [Complex.exp_sub, exp_outerPhase_sub_exp_of_norm_sub_cosh hγ
        (outerCircleZ_mem_outerSlitDomain hγ (hsub ht)) hnorm,
      hre, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log (hpos t), Complex.ofReal_div,
      div_self (div_ne_zero (by exact_mod_cast (Real.exp_pos γ).ne')
        (by exact_mod_cast (hpos t).ne'))]
  have hD0 : D 0 = 0 := by
    have hcs : Real.cosh γ + Real.sinh γ = Real.exp γ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hc0 : outerCircleZ γ 0 = Real.exp γ := by
      rw [outerCircleZ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact_mod_cast hcs
    simp only [D, hc0, sub_self, Real.cos_zero, mul_one, hcs, Real.log_exp, Complex.ofReal_zero]
  exact sub_eq_zero.mp (eq_zero_of_exp_eq_one_uIcc hD_cont hD_exp hD0)

/-- Smooth steepest-descent inverse `z₁(u)` parameterizing `outerW γ (z₁(u)) = u`
for `u ^ 2 < 2 * γ`. -/
noncomputable def outerSteepestZ (γ u : ℝ) : ℂ :=
  (Real.exp (γ - u ^ 2) : ℂ) + Complex.I * (u : ℂ) *
    (Real.sqrt (dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (u ^ 2) *
      (Real.exp (2 * γ - u ^ 2) - 1)) : ℂ)

theorem outerSteepestZ_def (γ u : ℝ) :
    outerSteepestZ γ u = (Real.exp (γ - u ^ 2) : ℂ) + Complex.I * (u : ℂ) *
      (Real.sqrt (dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (u ^ 2) *
        (Real.exp (2 * γ - u ^ 2) - 1)) : ℂ) := by rfl

@[simp] theorem outerSteepestZ_zero (γ : ℝ) : outerSteepestZ γ 0 = (Real.exp γ : ℂ) := by
  simp [outerSteepestZ]

/-- Explicit quotient formula for `outerSteepestZ γ u` away from `u = 0`. -/
theorem outerSteepestZ_of_ne_zero (γ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    outerSteepestZ γ u = (Real.exp (γ - u ^ 2) : ℂ) + Complex.I * (u : ℂ) *
      (Real.sqrt ((1 - Real.exp (-u ^ 2)) / u ^ 2 * (Real.exp (2 * γ - u ^ 2) - 1)) : ℂ) := by
  rw [outerSteepestZ, dslope_of_ne _ (pow_ne_zero 2 hu), slope_def_field]; simp

/-- Conjugate reflection `outerSteepestZ γ (-u) = conj (outerSteepestZ γ u)`. -/
theorem outerSteepestZ_neg (γ u : ℝ) :
    outerSteepestZ γ (-u) = starRingEnd ℂ (outerSteepestZ γ u) := by
  simp only [outerSteepestZ, neg_sq, Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]; ring

private theorem dslope_one_sub_exp_neg_zero :
    dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 0 = 1 := by
  rw [dslope_same]
  exact (hasDerivAt_congr (((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub 1)
    (fun _ ↦ rfl) (by norm_num)).deriv

private theorem dslope_one_sub_exp_neg_pos (s : ℝ) (hs : 0 ≤ s) :
    0 < dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [dslope_one_sub_exp_neg_zero]; exact zero_lt_one
  · rw [dslope_of_ne _ hpos.ne', slope_def_field]
    simp only [neg_zero, Real.exp_zero, sub_self, sub_zero]
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hpos

private theorem steepestRadicand_pos {γ u : ℝ} (hu : u ^ 2 < 2 * γ) :
    0 < dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (u ^ 2) * (Real.exp (2 * γ - u ^ 2) - 1) :=
  mul_pos (dslope_one_sub_exp_neg_pos (u ^ 2) (sq_nonneg u))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

/-- Real part of `outerSteepestZ γ u`. -/
@[simp] theorem re_outerSteepestZ (γ u : ℝ) :
    (outerSteepestZ γ u).re = Real.exp (γ - u ^ 2) := by
  simp only [outerSteepestZ, mul_assoc, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.mul_im, Complex.ofReal_im]; ring

/-- Imaginary part of `outerSteepestZ γ u`. -/
@[simp] theorem im_outerSteepestZ (γ u : ℝ) :
    (outerSteepestZ γ u).im = u * Real.sqrt (dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (u ^ 2) *
      (Real.exp (2 * γ - u ^ 2) - 1)) := by
  simp only [outerSteepestZ, mul_assoc, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_re]; ring

/-- Positivity of `(outerSteepestZ γ u).im` for `0 < u` and `u ^ 2 < 2 * γ`. -/
theorem im_outerSteepestZ_pos {γ u : ℝ} (hu_pos : 0 < u) (hu : u ^ 2 < 2 * γ) :
    0 < (outerSteepestZ γ u).im := by
  rw [im_outerSteepestZ]; exact mul_pos hu_pos (Real.sqrt_pos.mpr (steepestRadicand_pos hu))

private theorem im_outerSteepestZ_sq {γ u : ℝ} (hu : u ^ 2 < 2 * γ) :
    (outerSteepestZ γ u).im ^ 2 = (1 - Real.exp (-u ^ 2)) * (Real.exp (2 * γ - u ^ 2) - 1) := by
  have hd : u ^ 2 * dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (u ^ 2) = 1 - Real.exp (-u ^ 2) := by
    simpa using sub_smul_dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (u ^ 2)
  rw [im_outerSteepestZ, mul_pow, Real.sq_sqrt (steepestRadicand_pos hu).le, ← mul_assoc, hd]

private theorem steepest_circle_identity (γ u : ℝ) :
    (Real.exp (γ - u ^ 2) - Real.cosh γ) ^ 2 +
      (1 - Real.exp (-u ^ 2)) * (Real.exp (2 * γ - u ^ 2) - 1) = Real.sinh γ ^ 2 := by
  have h1 : Real.exp (γ - u ^ 2) = Real.exp γ * Real.exp (-u ^ 2) := by
    rw [show γ - u ^ 2 = γ + -u ^ 2 by ring, Real.exp_add]
  have h2 : Real.exp (2 * γ - u ^ 2) = Real.exp γ ^ 2 * Real.exp (-u ^ 2) := by
    rw [show 2 * γ - u ^ 2 = (γ + γ) + -u ^ 2 by ring, Real.exp_add, Real.exp_add]; ring
  rw [Real.cosh_eq, Real.sinh_eq, h1, h2]
  linear_combination (1 - Real.exp (-u ^ 2)) * exp_mul_exp_neg γ

/-- For `0 < γ` and `u ^ 2 < 2 * γ`, `outerSteepestZ γ u` lies on the circle
`‖z - Real.cosh γ‖ = Real.sinh γ`. -/
theorem norm_outerSteepestZ_sub_cosh {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    ‖outerSteepestZ γ u - Real.cosh γ‖ = Real.sinh γ := by
  have hsq : ‖outerSteepestZ γ u - Real.cosh γ‖ ^ 2 = Real.sinh γ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, Complex.sub_re,
      Complex.ofReal_re, re_outerSteepestZ, Complex.sub_im, Complex.ofReal_im, sub_zero,
      im_outerSteepestZ_sq hu]
    exact steepest_circle_identity γ u
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sinh_pos_iff.mpr hγ).le).mp hsq

/-- Membership `outerSteepestZ γ u ∈ outerSlitDomain γ` for `0 < γ` and `u ^ 2 < 2 * γ`. -/
theorem outerSteepestZ_mem_outerSlitDomain {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    outerSteepestZ γ u ∈ outerSlitDomain γ := by
  by_cases hu0 : u = 0
  · subst hu0; simpa using exp_mem_outerSlitDomain hγ
  · exact Or.inl (by rw [im_outerSteepestZ]
                     exact mul_ne_zero hu0 (Real.sqrt_pos.mpr (steepestRadicand_pos hu)).ne')

private theorem contDiffAt_steepestSqrt (γ : ℝ) {u : ℝ} (hu : u ^ 2 < 2 * γ) :
    ContDiffAt ℝ ∞ (fun v : ℝ ↦ Real.sqrt (dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (v ^ 2) *
      (Real.exp (2 * γ - v ^ 2) - 1))) u := by
  have han : ContDiff ℝ ∞ (dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦
      ((analyticAt_const.sub (analyticAt_rexp.comp analyticAt_id.neg)).dslope 0).contDiffAt
  exact (((han.comp (contDiff_id.pow 2)).contDiffAt.mul
    ((Real.contDiff_exp.comp (contDiff_const.sub (contDiff_id.pow 2))).sub
      contDiff_const).contDiffAt)).sqrt (steepestRadicand_pos hu).ne'

/-- Smoothness (`ContDiffAt ℝ ∞`) of `outerSteepestZ γ` for `u ^ 2 < 2 * γ`. -/
theorem contDiffAt_outerSteepestZ (γ : ℝ) {u : ℝ} (hu : u ^ 2 < 2 * γ) :
    ContDiffAt ℝ ∞ (outerSteepestZ γ) u :=
  (Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.sub (contDiff_id.pow 2)))).contDiffAt.add
    ((contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp u (contDiffAt_steepestSqrt γ hu)))

/-- Real differentiability of `outerSteepestZ γ` for `u ^ 2 < 2 * γ`. -/
theorem differentiableAt_outerSteepestZ (γ : ℝ) {u : ℝ} (hu : u ^ 2 < 2 * γ) :
    DifferentiableAt ℝ (outerSteepestZ γ) u :=
  (contDiffAt_outerSteepestZ γ hu).differentiableAt (by simp)

/-- Phase evaluation `outerPhase γ (outerSteepestZ γ u) - outerPhase γ (Real.exp γ) = u ^ 2`
for `0 < γ` and `u ^ 2 < 2 * γ`. -/
theorem outerPhase_outerSteepestZ_sub_exp {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    outerPhase γ (outerSteepestZ γ u) - outerPhase γ (Real.exp γ) = (u : ℂ) ^ 2 := by
  have hsub : ∀ t ∈ Set.uIcc 0 u, t ^ 2 < 2 * γ := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  let D : ℝ → ℂ := fun t ↦
    outerPhase γ (outerSteepestZ γ t) - outerPhase γ (Real.exp γ) - (t : ℂ) ^ 2
  have hD_cont : ContinuousOn D (Set.uIcc 0 u) :=
    (((differentiableOn_outerPhase γ).continuousOn.sub continuousOn_const).comp
      (fun t ht ↦ (differentiableAt_outerSteepestZ γ (hsub t ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ outerSteepestZ_mem_outerSlitDomain hγ (hsub t ht)).sub
      (Complex.continuous_ofReal.pow 2).continuousOn
  have hD_exp : ∀ t ∈ Set.uIcc 0 u, Complex.exp (D t) = 1 := fun t ht ↦ by
    have ht2 := hsub t ht
    have hdiv : (Real.exp γ : ℂ) / (Real.exp (γ - t ^ 2) : ℂ) = Complex.exp ((t : ℂ) ^ 2) := by
      rw [show Complex.exp ((t : ℂ) ^ 2) = (Real.exp (t ^ 2) : ℂ) by
        rw [Complex.ofReal_exp]; push_cast; rfl, ← Complex.ofReal_div]
      exact_mod_cast (show Real.exp γ / Real.exp (γ - t ^ 2) = Real.exp (t ^ 2) by
        rw [← Real.exp_sub]; ring_nf)
    dsimp only [D]
    rw [Complex.exp_sub, exp_outerPhase_sub_exp_of_norm_sub_cosh hγ
      (outerSteepestZ_mem_outerSlitDomain hγ ht2) (norm_outerSteepestZ_sub_cosh hγ ht2),
      re_outerSteepestZ, hdiv, div_self (Complex.exp_ne_zero _)]
  exact sub_eq_zero.mp (eq_zero_of_exp_eq_one_uIcc hD_cont hD_exp (by simp [D]))

private theorem deriv_outerSteepestZ_zero {γ : ℝ} (hγ : 0 < γ) :
    deriv (outerSteepestZ γ) 0 = Complex.I * (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ) := by
  let S : ℝ → ℂ := fun u ↦ (Real.sqrt (dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (u ^ 2) *
    (Real.exp (2 * γ - u ^ 2) - 1)) : ℂ)
  have hu0 : (0 : ℝ) ^ 2 < 2 * γ := by simp [hγ]
  have hS_diff : DifferentiableAt ℝ S 0 :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      (contDiffAt_steepestSqrt γ hu0)).differentiableAt (by simp)
  have hS0 : S 0 = (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ) := by
    dsimp only [S]; rw [sq, mul_zero, dslope_one_sub_exp_neg_zero, sub_zero, one_mul]
  have hinner : HasDerivAt (fun u : ℝ ↦ Real.exp (γ - u ^ 2)) 0 0 :=
    hasDerivAt_congr (((hasDerivAt_id' (0 : ℝ)).pow 2).const_sub γ).exp (fun _ ↦ rfl) (by simp)
  have h1 : HasDerivAt (fun u : ℝ ↦ (Real.exp (γ - u ^ 2) : ℂ)) 0 0 :=
    hasDerivAt_congr (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinner)
      (fun _ ↦ rfl) Complex.ofRealCLM.map_zero
  have hu_d : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I 0 :=
    hasDerivAt_congr ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul Complex.I)
      (fun _ ↦ rfl) (by simp)
  have h2 := hasDerivAt_congr (hu_d.mul hS_diff.hasDerivAt) (fun _ ↦ rfl)
    (show _ = Complex.I * (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ) by simp [hS0])
  exact (hasDerivAt_congr (h1.add h2) (fun _ ↦ rfl) (zero_add _)).deriv

/-- Steepest-descent inversion identity `outerW γ (outerSteepestZ γ u) = u` for `0 < γ` and
`u ^ 2 < 2 * γ`. -/
theorem outerW_outerSteepestZ {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    outerW γ (outerSteepestZ γ u) = (u : ℂ) := by
  have hu0 : (0 : ℝ) ^ 2 < 2 * γ := by simp [hγ]
  have hsub : ∀ t ∈ Set.uIcc 0 u, t ^ 2 < 2 * γ := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  let g : ℝ → ℂ := fun t ↦ outerW γ (outerSteepestZ γ t)
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [outerSteepestZ_zero, outerW_exp]
  have hg_diff : ∀ t : ℝ, t ^ 2 < 2 * γ → DifferentiableAt ℝ g t := fun t ht ↦
    ((differentiableAt_outerW hγ (outerSteepestZ_mem_outerSlitDomain hγ ht)).hasDerivAt.comp t
      (differentiableAt_outerSteepestZ γ ht).hasDerivAt).differentiableAt
  let q : ℝ → ℂ := dslope g 0
  have hq0 : q 0 = 1 := by
    rw [show q 0 = deriv g 0 from dslope_same g 0]
    have hw0 := (differentiableAt_outerW hγ (outerSteepestZ_mem_outerSlitDomain hγ hu0)).hasDerivAt
    have hd : HasDerivAt g (deriv (outerW γ) (outerSteepestZ γ 0) * deriv (outerSteepestZ γ) 0) 0 :=
      (hw0.comp 0 (differentiableAt_outerSteepestZ γ hu0).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hd.deriv, outerSteepestZ_zero, deriv_outerW_exp hγ, deriv_outerSteepestZ_zero hγ]
    have hs_ne : (Real.sqrt (Real.exp (2 * γ) - 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))).ne'
    field_simp [hs_ne]; simp
  have hq_cont_nhd : ContinuousOn q {t : ℝ | t ^ 2 < 2 * γ} := by
    have hopen : IsOpen {t : ℝ | t ^ 2 < 2 * γ} := isOpen_lt (continuous_id'.pow 2) continuous_const
    rw [continuousOn_dslope (hopen.mem_nhds (show (0 : ℝ) ∈ {t : ℝ | t ^ 2 < 2 * γ} from hu0))]
    exact ⟨fun t ht ↦ (hg_diff t ht).continuousAt.continuousWithinAt, hg_diff 0 hu0⟩
  have hq_sq : ∀ t ∈ Set.uIcc 0 u, q t ^ 2 = 1 := fun t ht ↦ by
    by_cases ht0 : t = 0
    · rw [ht0, hq0, one_pow]
    · have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hmul : (t : ℂ) * q t = g t := by
        have h := sub_smul_dslope g 0 t; rwa [sub_zero, Complex.real_smul, hg0, sub_zero] at h
      have hg2 : (g t) ^ 2 = (t : ℂ) ^ 2 := by
        dsimp only [g]
        rw [outerW_sq hγ (outerSteepestZ_mem_outerSlitDomain hγ (hsub t ht)),
          outerPhase_outerSteepestZ_sub_exp hγ (hsub t ht)]
      apply mul_left_cancel₀ (pow_ne_zero 2 ht_ne)
      calc (t : ℂ) ^ 2 * q t ^ 2 = ((t : ℂ) * q t) ^ 2 := by ring
        _ = (t : ℂ) ^ 2 * 1 := by rw [hmul, hg2, mul_one]
  have hqu := eq_one_of_sq_eq_one_uIcc (hq_cont_nhd.mono hsub) hq_sq hq0
  have hmul := sub_smul_dslope g 0 u
  rwa [sub_zero, Complex.real_smul, show dslope g 0 u = 1 from hqu, mul_one, hg0, sub_zero,
    eq_comm] at hmul

/-- Chain-rule identity `deriv (outerW γ) (outerSteepestZ γ u) * deriv (outerSteepestZ γ) u = 1`
for `0 < γ` and `u ^ 2 < 2 * γ`. -/
theorem deriv_outerW_mul_deriv_outerSteepestZ {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    deriv (outerW γ) (outerSteepestZ γ u) * deriv (outerSteepestZ γ) u = 1 := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ outerW γ (outerSteepestZ γ s))
      (deriv (outerW γ) (outerSteepestZ γ u) * deriv (outerSteepestZ γ) u) u :=
    ((differentiableAt_outerW hγ (outerSteepestZ_mem_outerSlitDomain hγ hu)).hasDerivAt.comp u
      (differentiableAt_outerSteepestZ γ hu).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hev : (fun s : ℝ ↦ (s : ℂ)) =ᶠ[𝓝 u] fun s : ℝ ↦ outerW γ (outerSteepestZ γ s) := by
    filter_upwards [(isOpen_lt (continuous_id'.pow 2) continuous_const).mem_nhds
      (show u ∈ {s : ℝ | s ^ 2 < 2 * γ} from hu)] with s hs
    exact (outerW_outerSteepestZ hγ hs).symm
  have hid := (Complex.ofRealCLM.hasDerivAt (x := u)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  exact (hcomp.congr_of_eventuallyEq hev).unique hid

/-- Nonvanishing `deriv (outerW γ) (outerSteepestZ γ u) ≠ 0` for `0 < γ` and `u ^ 2 < 2 * γ`. -/
theorem deriv_outerW_outerSteepestZ_ne_zero {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    deriv (outerW γ) (outerSteepestZ γ u) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (deriv_outerW_mul_deriv_outerSteepestZ hγ hu)

/-- Global uniqueness of the steepest-descent inverse on `outerSlitDomain γ`: for `0 < γ`,
`u ^ 2 < 2 * γ`, and `z ∈ outerSlitDomain γ`, `outerW γ z = u ↔ z = outerSteepestZ γ u`. -/
theorem outerW_eq_ofReal_iff {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) : outerW γ z = (u : ℂ) ↔ z = outerSteepestZ γ u := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ outerW_outerSteepestZ hγ hu⟩
  have hsq : outerPhase γ z - outerPhase γ (Real.exp γ) = (u : ℂ) ^ 2 := by
    rw [← outerW_sq hγ hz, hw]
  have hexp := exp_outerPhase_sub_exp hγ hz
  rw [hsq, show Complex.exp ((u : ℂ) ^ 2) = (Real.exp (u ^ 2) : ℂ) by
    rw [Complex.ofReal_exp]; push_cast; rfl] at hexp
  have hz2ne : z ^ 2 - 1 ≠ 0 := (show z ^ 2 - 1 = (z - 1) * (z + 1) by ring) ▸
    mul_ne_zero (Complex.slitPlane_ne_zero (sub_one_mem_slitPlane hz))
      (Complex.slitPlane_ne_zero (add_one_mem_slitPlane hz))
  have hclear := (div_eq_iff hz2ne).mp hexp.symm
  have hquad : z ^ 2 - 1 = 2 * (Real.exp (γ - u ^ 2) : ℂ) * (z - Real.cosh γ) := by
    have he_ne : (Real.exp (u ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have hprod : (Real.exp (γ - u ^ 2) : ℂ) * (Real.exp (u ^ 2) : ℂ) = (Real.exp γ : ℂ) := by
      exact_mod_cast (show Real.exp (γ - u ^ 2) * Real.exp (u ^ 2) = Real.exp γ by
        rw [← Real.exp_add]; ring_nf)
    apply mul_left_cancel₀ he_ne
    linear_combination -hclear - 2 * (z - Real.cosh γ) * hprod
  let r : ℝ := (outerSteepestZ γ u).im
  have hc_id : 2 * (Real.exp (γ - u ^ 2) : ℂ) * (Real.cosh γ : ℂ) - 1 =
      (Real.exp (γ - u ^ 2) : ℂ) ^ 2 + (r : ℂ) ^ 2 := by
    exact_mod_cast (show 2 * Real.exp (γ - u ^ 2) * Real.cosh γ - 1 =
        Real.exp (γ - u ^ 2) ^ 2 + r ^ 2 by
      have hcs : Real.cosh γ ^ 2 - 1 = Real.sinh γ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq γ]
      dsimp only [r]; rw [im_outerSteepestZ_sq hu]
      linear_combination hcs - steepest_circle_identity γ u)
  have hz_plus : outerSteepestZ γ u = (Real.exp (γ - u ^ 2) : ℂ) + Complex.I * (r : ℂ) :=
    Complex.ext
      (by rw [re_outerSteepestZ]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring)
      (by simp only [r, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring)
  have hz_minus : outerSteepestZ γ (-u) = (Real.exp (γ - u ^ 2) : ℂ) - Complex.I * (r : ℂ) := by
    rw [outerSteepestZ_neg, hz_plus]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hfac : (z - outerSteepestZ γ u) * (z - outerSteepestZ γ (-u)) = 0 := by
    rw [hz_plus, hz_minus]; linear_combination hquad - hc_id - (r : ℂ) ^ 2 * Complex.I_sq
  rcases mul_eq_zero.mp hfac with hp | hm
  · exact sub_eq_zero.mp hp
  · have hzeq := sub_eq_zero.mp hm
    have hw_neg : (u : ℂ) = ((-u : ℝ) : ℂ) := by
      rw [← hw, hzeq]; exact outerW_outerSteepestZ hγ (by simpa using hu)
    have hu0 : u = 0 := by linarith [Complex.ofReal_inj.mp hw_neg]
    rw [hzeq, hu0, neg_zero]

end Papers.arxiv_2508_04520
