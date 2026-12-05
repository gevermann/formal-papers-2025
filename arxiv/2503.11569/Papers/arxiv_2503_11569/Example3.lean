module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2503_11569.Defs
public import Papers.arxiv_2503_11569.SECollocation
public import Papers.arxiv_2503_11569.ShamlooSpace
public import Papers.arxiv_2503_11569.SincProjectors

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Example 5.3: Derivative-Singular Volterra–Fredholm Equation on `[-1, 1]`

This module formalizes Example 5.3 (`ex:3`) from Section 5 of `VolterraFredholm.tex`
(`arXiv:2503.11569v3`, lines 1197–1215):
$$u(t) - \frac{1}{2\pi}\int_{-1}^t t e^{-s} u(s)(t - s)\sqrt{1 + s}\,\mathrm{d}s
  + \frac{1}{\pi}\int_{-1}^1 (s + t^2) u(s)\sqrt{1 - s^2}\,\mathrm{d}s = g(t),
  \quad t \in [-1, 1],$$
with exact unique continuous solution $u(t) = \sqrt{1 + t}$, SE regularity ($\alpha = 1/2$,
$d = 3.14$), non-membership of $u$ in $\mathbf{L}_{1/2}(\psi^{\mathrm{SE}}(\mathscr{D}_d))$, and
SE-Sinc collocation convergence (`ex3_se_convergence`).

## Main declarations

* Definitions: `ex3K₁`, `ex3K₂`, `ex3RHS`, `ex3Sol`, `ex3RHS_icc`.
* Exact solution and uniqueness: `ex3_is_solution`, `ex3_injective`, `ex3_solution_unique`.
* SE regularity and convergence: `ex3_k1_se_isUniformKernelHC`, `ex3_k2_se_isUniformKernelHC`,
  `ex3_k1_se_isUniformLeftMAlpha`, `ex3_k2_se_isUniformLeftMAlpha`, `ex3_rhs_se_isMemMAlpha`,
  `ex3_notMem_lAlpha`, `ex3_se_convergence`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 5, Example 5.3 (`\label{ex:3}`, lines 1197–1215).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction Matrix

namespace Papers.arxiv_2503_11569

/-! ### 1. Definitions for Example 5.3 (`ex:3`) on `[-1, 1]` -/

/-- Volterra kernel $k_1(z, w) = \frac{1}{2\pi} z e^{-w} (z - w) (1 + w)^{1/2}$ for Example 5.3. -/
noncomputable def ex3K₁ (z w : ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * z * Complex.exp (-w) * (z - w) * (1 + w) ^ ((1 / 2 : ℝ) : ℂ)

@[simp, grind =] theorem ex3K₁_apply (z w : ℂ) :
    ex3K₁ z w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * z * Complex.exp (-w) * (z - w) *
      (1 + w) ^ ((1 / 2 : ℝ) : ℂ) := by rfl

/-- Fredholm kernel $k_2(z, w) = -\frac{1}{\pi}(w + z^2)(1 - w^2)^{1/2}$ for Example 5.3. -/
noncomputable def ex3K₂ (z w : ℂ) : ℂ :=
  -((1 / Real.pi : ℝ) : ℂ) * (w + z ^ 2) * (1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ)

@[simp, grind =] theorem ex3K₂_apply (z w : ℂ) :
    ex3K₂ z w = -((1 / Real.pi : ℝ) : ℂ) * (w + z ^ 2) * (1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ) := by rfl

/-- Right-hand side $g(z)$ for Example 5.3. -/
noncomputable def ex3RHS (z : ℂ) : ℂ :=
  (1 + z) ^ ((1 / 2 : ℝ) : ℂ) -
    (z / (2 * (Real.pi : ℂ))) * ((z + 3) * Complex.exp (-z) + (Real.exp 1 : ℂ) * (z - 1)) +
    ((16 * Real.sqrt 2 / (105 * Real.pi) : ℝ) : ℂ) * (7 * z ^ 2 + 1)

@[simp, grind =] theorem ex3RHS_apply (z : ℂ) :
    ex3RHS z = (1 + z) ^ ((1 / 2 : ℝ) : ℂ) -
      (z / (2 * (Real.pi : ℂ))) * ((z + 3) * Complex.exp (-z) + (Real.exp 1 : ℂ) * (z - 1)) +
      ((16 * Real.sqrt 2 / (105 * Real.pi) : ℝ) : ℂ) * (7 * z ^ 2 + 1) := by rfl

/-- Exact solution $u(t) = \sqrt{1 + t}$ on `[-1, 1]` for Example 5.3. -/
noncomputable def ex3Sol : C(Set.Icc (-1 : ℝ) 1, ℂ) :=
  ⟨fun t ↦ (Real.sqrt (1 + (t : ℝ)) : ℂ), by fun_prop⟩

@[simp, grind =] theorem ex3Sol_apply (t : Set.Icc (-1 : ℝ) 1) :
    ex3Sol t = (Real.sqrt (1 + (t : ℝ)) : ℂ) := by rfl

private lemma ofReal_one_add_cpow_half {t : ℝ} (ht : -1 ≤ t) :
    (1 + (t : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt (1 + t) : ℂ) := by
  have h0 : 0 ≤ 1 + t := by linarith
  rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]

/-- Continuous restriction of `ex3RHS` to `Set.Icc (-1) 1`. -/
noncomputable def ex3RHS_icc : C(Set.Icc (-1 : ℝ) 1, ℂ) :=
  ⟨fun t ↦ ex3RHS (t : ℝ), by
    have hfun : (fun t : Set.Icc (-1 : ℝ) 1 ↦ ex3RHS (t : ℝ)) = fun t : Set.Icc (-1 : ℝ) 1 ↦
        (Real.sqrt (1 + (t : ℝ)) : ℂ) -
          ((t : ℂ) / (2 * (Real.pi : ℂ))) *
            (((t : ℂ) + 3) * Complex.exp (-(t : ℂ)) + (Real.exp 1 : ℂ) * ((t : ℂ) - 1)) +
          ((16 * Real.sqrt 2 / (105 * Real.pi) : ℝ) : ℂ) * (7 * (t : ℂ) ^ 2 + 1) := by
      ext t; simp only [ex3RHS_apply, ofReal_one_add_cpow_half t.2.1]
    rw [hfun]; fun_prop⟩

@[simp, grind =] theorem ex3RHS_icc_apply (t : Set.Icc (-1 : ℝ) 1) :
    ex3RHS_icc t = ex3RHS (t : ℝ) := by rfl

/-! ### 2. Kernel Continuity on `[-1, 1] × [-1, 1]`, Exact Solution, and Uniqueness -/

private lemma ofReal_one_sub_sq_cpow_half {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - (s : ℂ) ^ 2) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt (1 - s ^ 2) : ℂ) := by
  have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [show (1 : ℂ) - (s : ℂ) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]

/-- Joint continuity of `ex3K₁` on `([-1, 1]) × ([-1, 1])`. -/
theorem ex3K₁_continuousOn_Icc_prod :
    ContinuousOn (Function.uncurry ex3K₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1)) := by
  let kReal : ℂ × ℂ → ℂ := fun p ↦
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * p.1 * Complex.exp (-p.2) * (p.1 - p.2) *
      (Real.sqrt (1 + p.2.re) : ℂ)
  have hcont : ContinuousOn kReal
      ((((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1)) := by
    dsimp [kReal]; fun_prop
  refine hcont.congr ?_
  rintro ⟨_, _⟩ ⟨⟨t, _, rfl⟩, ⟨s, hs, rfl⟩⟩
  simp only [kReal, Function.uncurry, Complex.ofReal_re]
  rw [ex3K₁_apply, ofReal_one_add_cpow_half hs.1]

/-- Joint continuity of `ex3K₂` on `([-1, 1]) × ([-1, 1])`. -/
theorem ex3K₂_continuousOn_Icc_prod :
    ContinuousOn (Function.uncurry ex3K₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1)) := by
  let kReal : ℂ × ℂ → ℂ := fun p ↦
    -((1 / Real.pi : ℝ) : ℂ) * (p.2 + p.1 ^ 2) * (Real.sqrt (1 - p.2.re ^ 2) : ℂ)
  have hcont : ContinuousOn kReal
      ((((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1)) := by
    dsimp [kReal]; fun_prop
  refine hcont.congr ?_
  rintro ⟨_, _⟩ ⟨⟨t, _, rfl⟩, ⟨s, hs, rfl⟩⟩
  simp only [kReal, Function.uncurry, Complex.ofReal_re]
  rw [ex3K₂_apply, ofReal_one_sub_sq_cpow_half hs]

private lemma ex3_volterra_exact (t : Set.Icc (-1 : ℝ) 1) :
    (∫ s in (-1 : ℝ)..(t : ℝ), ex3K₁ (t : ℝ) s * ex3Sol (Set.projIcc (-1) 1 (by norm_num) s)) =
      ((t : ℂ) / (2 * (Real.pi : ℂ))) *
        (((t : ℂ) + 3) * Complex.exp (-(t : ℂ)) + (Real.exp 1 : ℂ) * ((t : ℂ) - 1)) := by
  have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) (t : ℝ),
      ex3K₁ (t : ℝ) s * ex3Sol (Set.projIcc (-1) 1 (by norm_num) s) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) *
          (Complex.exp (-(s : ℂ)) * (((t : ℂ) - (s : ℂ)) * (1 + (s : ℂ)))) := by
    intro s hs
    have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le t.2.1] at hs; exact ⟨hs.1, hs.2.trans t.2.2⟩
    have hsqrt : Real.sqrt (1 + s) * Real.sqrt (1 + s) = 1 + s :=
      Real.mul_self_sqrt (by linarith [hsIcc.1])
    rw [Set.projIcc_of_mem (by norm_num) hsIcc, ex3K₁_apply, ex3Sol_apply,
      ofReal_one_add_cpow_half hsIcc.1]
    change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) * Complex.exp (-(s : ℂ)) *
        ((t : ℂ) - (s : ℂ)) * (Real.sqrt (1 + s) : ℂ) * (Real.sqrt (1 + s) : ℂ) = _
    have hrt : (Real.sqrt (1 + s) : ℂ) * (Real.sqrt (1 + s) : ℂ) = ((1 + s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsqrt]
    rw [mul_assoc _ (Real.sqrt (1 + s) : ℂ) (Real.sqrt (1 + s) : ℂ), hrt]
    push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ)) *
    ((s : ℂ) ^ 2 + (3 - (t : ℂ)) * (s : ℂ) + (3 - 2 * (t : ℂ)))
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) (t : ℝ),
      HasDerivAt F (Complex.exp (-(s : ℂ)) * (((t : ℂ) - (s : ℂ)) * (1 + (s : ℂ)))) s :=
    fun s _ ↦ by
      have hs : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ)))
          (Complex.exp (-(s : ℂ)) * (-1)) s := (Complex.hasDerivAt_exp _).comp s hs.neg
      have hpoly : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2 + (3 - (t : ℂ)) * (x : ℂ) +
          (3 - 2 * (t : ℂ))) (2 * (s : ℂ) + (3 - (t : ℂ))) s := by
        simpa using
          (((hs.pow 2).add (hs.const_mul (3 - (t : ℂ)))).add_const (3 - 2 * (t : ℂ)))
      refine (hexp.mul hpoly).congr_deriv ?_; ring
  have hint_cont : Continuous (fun s : ℝ ↦
      Complex.exp (-(s : ℂ)) * (((t : ℂ) - (s : ℂ)) * (1 + (s : ℂ)))) := by fun_prop
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cont.intervalIntegrable _ _)
  rw [hint]
  have he1 : Complex.exp (-((-1 : ℝ) : ℂ)) = (Real.exp 1 : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, ← Complex.ofReal_one, ← Complex.ofReal_exp]
  dsimp [F]; rw [he1]; push_cast; ring

private lemma ex3_fredholm_exact (t : Set.Icc (-1 : ℝ) 1) :
    (∫ s in (-1 : ℝ)..1, ex3K₂ (t : ℝ) s * ex3Sol (Set.projIcc (-1) 1 (by norm_num) s)) =
      -((16 * Real.sqrt 2 / (105 * Real.pi) : ℝ) : ℂ) * (7 * (t : ℂ) ^ 2 + 1) := by
  have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      ex3K₂ (t : ℝ) s * ex3Sol (Set.projIcc (-1) 1 (by norm_num) s) =
        -((1 / Real.pi : ℝ) : ℂ) *
          (2 * (1 + (t : ℂ) ^ 2) * (((1 - s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
            (3 + (t : ℂ) ^ 2) * (((1 - s) ^ (3 / 2 : ℝ) : ℝ) : ℂ) +
            (((1 - s) ^ (5 / 2 : ℝ) : ℝ) : ℂ)) := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    have h1ps : 0 ≤ 1 + s := by linarith [hs.1]
    have hrt : Real.sqrt (1 - s ^ 2) * Real.sqrt (1 + s) = (1 + s) * Real.sqrt (1 - s) := by
      have hfac : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
      rw [hfac, Real.sqrt_mul h1ps, mul_assoc, mul_comm (Real.sqrt (1 - s)) (Real.sqrt (1 + s)),
        ← mul_assoc, Real.mul_self_sqrt h1ps]
    have hr12 : (Real.sqrt (1 - s) : ℝ) = (1 - s) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr32 : (1 - s) * (1 - s) ^ (1 / 2 : ℝ) = (1 - s) ^ (3 / 2 : ℝ) := by
      rcases eq_or_lt_of_le h1s with h0 | hpos
      · rw [← h0]; norm_num
      · calc (1 - s) * (1 - s) ^ (1 / 2 : ℝ) = (1 - s) ^ (1 : ℝ) * (1 - s) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_one]
          _ = (1 - s) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hpos _ _).symm
          _ = (1 - s) ^ (3 / 2 : ℝ) := by norm_num
    have hr52 : (1 - s) ^ 2 * (1 - s) ^ (1 / 2 : ℝ) = (1 - s) ^ (5 / 2 : ℝ) := by
      rcases eq_or_lt_of_le h1s with h0 | hpos
      · rw [← h0]; norm_num
      · rw [← Real.rpow_natCast (1 - s) 2, ← Real.rpow_add hpos]; norm_num
    have hreal_id : (s + t.1 ^ 2) * (1 + s) * Real.sqrt (1 - s) =
        2 * (1 + t.1 ^ 2) * (1 - s) ^ (1 / 2 : ℝ) -
          (3 + t.1 ^ 2) * (1 - s) ^ (3 / 2 : ℝ) + (1 - s) ^ (5 / 2 : ℝ) := by
      rw [hr12, ← hr32, ← hr52]; ring
    rw [Set.projIcc_of_mem (by norm_num) hs, ex3K₂_apply, ex3Sol_apply,
      ofReal_one_sub_sq_cpow_half hs, mul_assoc, ← Complex.ofReal_mul, hrt]
    have hcast : -((1 / Real.pi : ℝ) : ℂ) * ((s : ℂ) + (t : ℂ) ^ 2) *
        (((1 + s) * Real.sqrt (1 - s) : ℝ) : ℂ) =
        -((1 / Real.pi : ℝ) : ℂ) * (((s + t.1 ^ 2) * (1 + s) * Real.sqrt (1 - s) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, hreal_id]; push_cast; ring
  have irpow : ∀ q : ℝ, 0 < q →
      ∫ s in (-1 : ℝ)..1, (1 - s) ^ q = (2 : ℝ) ^ (q + 1) / (q + 1) := fun q hq ↦ by
    have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ q) (1 : ℝ)
      (a := (-1 : ℝ)) (b := 1)
    simp only [sub_self, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] at hc
    rw [hc, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have hq1 : (∫ s in (-1 : ℝ)..1, (((1 - s) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) := by
    have hR : ∫ s in (-1 : ℝ)..1, (1 - s) ^ (1 / 2 : ℝ) = 4 * Real.sqrt 2 / 3 := by
      rw [irpow (1 / 2) (by norm_num)]
      have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 2 * Real.sqrt 2 := by
        rw [show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h2]; ring
    have hc := intervalIntegral.integral_ofReal (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ (1 - s) ^ (1 / 2 : ℝ))
    rw [hR] at hc; exact hc
  have hq2 : (∫ s in (-1 : ℝ)..1, (((1 - s) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =
      ((8 * Real.sqrt 2 / 5 : ℝ) : ℂ) := by
    have hR : ∫ s in (-1 : ℝ)..1, (1 - s) ^ (3 / 2 : ℝ) = 8 * Real.sqrt 2 / 5 := by
      rw [irpow (3 / 2) (by norm_num)]
      have h2 : (2 : ℝ) ^ ((3 / 2 : ℝ) + 1) = 4 * Real.sqrt 2 := by
        rw [show (3 / 2 : ℝ) + 1 = 2 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
          ← Real.sqrt_eq_rpow]; norm_num
      rw [h2]; ring
    have hc := intervalIntegral.integral_ofReal (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ (1 - s) ^ (3 / 2 : ℝ))
    rw [hR] at hc; exact hc
  have hq3 : (∫ s in (-1 : ℝ)..1, (((1 - s) ^ (5 / 2 : ℝ) : ℝ) : ℂ)) =
      ((16 * Real.sqrt 2 / 7 : ℝ) : ℂ) := by
    have hR : ∫ s in (-1 : ℝ)..1, (1 - s) ^ (5 / 2 : ℝ) = 16 * Real.sqrt 2 / 7 := by
      rw [irpow (5 / 2) (by norm_num)]
      have h2 : (2 : ℝ) ^ ((5 / 2 : ℝ) + 1) = 8 * Real.sqrt 2 := by
        rw [show (5 / 2 : ℝ) + 1 = 3 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
          ← Real.sqrt_eq_rpow]; norm_num
      rw [h2]; ring
    have hc := intervalIntegral.integral_ofReal (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ (1 - s) ^ (5 / 2 : ℝ))
    rw [hR] at hc; exact hc
  have hi_r : ∀ q : ℝ, 0 ≤ q → IntervalIntegrable
      (fun s : ℝ ↦ (((1 - s) ^ q : ℝ) : ℂ)) volume (-1) 1 := fun q hq ↦ by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
    exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hq
  have hi1 := (hi_r (1 / 2) (by norm_num)).const_mul (2 * (1 + (t : ℂ) ^ 2))
  have hi2 := (hi_r (3 / 2) (by norm_num)).const_mul (3 + (t : ℂ) ^ 2)
  have hi3 := hi_r (5 / 2) (by norm_num)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hq1, hq2, hq3]
  push_cast; ring

/-- `ex3Sol` ($u(t) = \sqrt{1 + t}$) is a solution of Example 5.3 on `[-1, 1]`. -/
theorem ex3_is_solution :
    IsVFIESolutionIcc (-1) 1 (by norm_num) ex3K₁ ex3K₂
      ex3K₁_continuousOn_Icc_prod ex3K₂_continuousOn_Icc_prod ex3RHS_icc ex3Sol := by
  rw [isVFIESolutionIcc_iff_forall]
  intro t
  rw [ex3Sol_apply, ex3_volterra_exact t, ex3_fredholm_exact t, ex3RHS_icc_apply, ex3RHS_apply,
    ofReal_one_add_cpow_half t.2.1]
  ring

/-- Injectivity (uniqueness of homogeneous solution) of $I - \mathcal{V} - \mathcal{K}$ on
`C(Set.Icc (-1) 1, ℂ)` for Example 5.3, proved by showing the operator norm of
$\mathcal{V} + \mathcal{K}$ is strictly less than $1$. -/
theorem ex3_injective (f : C(Set.Icc (-1 : ℝ) 1, ℂ))
    (hf : f - (volterraOpIcc (-1) 1 (by norm_num) ex3K₁ ex3K₁_continuousOn_Icc_prod +
      fredholmOpIcc (-1) 1 (by norm_num) ex3K₂ ex3K₂_continuousOn_Icc_prod) f = 0) :
    f = 0 := by
  have hsqrt_1ps : ∀ s : ℝ, -1 ≤ s → Real.sqrt (1 + s) ≤ 1 + s / 2 := fun s hs ↦ by
    have h0 : 0 ≤ 1 + s / 2 := by linarith
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  have hsqrt_1ms2 : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → Real.sqrt (1 - s ^ 2) ≤ 1 - s ^ 2 / 2 :=
    fun s hs ↦ by
      have h0 : 0 ≤ 1 - s ^ 2 / 2 := by nlinarith [hs.1, hs.2]
      rw [← Real.sqrt_sq h0]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s ^ 2)])
  have hvolt_bd : ∀ t : Set.Icc (-1 : ℝ) 1,
      ‖volterraOpIcc (-1) 1 (by norm_num) ex3K₁ ex3K₁_continuousOn_Icc_prod f t‖ ≤
        ((5 / 2 * Real.exp (-1) + Real.exp 1 / 2) / (2 * Real.pi)) * ‖f‖ := fun t ↦ by
    rw [volterraOpIcc_apply]
    let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * (1 - s) * (1 + s / 2)
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg_int : ∫ s in (-1 : ℝ)..1, g s = 5 / 2 * Real.exp (-1) + Real.exp 1 / 2 := by
      let G : ℝ → ℝ := fun s ↦ Real.exp (-s) * (s ^ 2 / 2 + 3 / 2 * s + 1 / 2)
      have hG_deriv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt G (g s) s := fun s _ ↦ by
        have hs : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp _).comp s hs.neg
        have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + 3 / 2 * x + 1 / 2) (s + 3 / 2) s := by
          simpa using ((((hs.pow 2).div_const 2).add (hs.const_mul (3 / 2))).add_const (1 / 2))
        refine (hexp.mul hpoly).congr_deriv ?_; dsimp [g]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg_cont.intervalIntegrable _ _)]
      dsimp [G]; rw [show -((-1 : ℝ)) = 1 by norm_num]; ring
    have hpt_bd : ∀ s ∈ Set.Icc (-1 : ℝ) (t : ℝ),
        ‖ex3K₁ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)‖ ≤
          (1 / (2 * Real.pi) * ‖f‖) * g s := fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
      have hts : t.1 - s ≤ 1 - s := by linarith [t.2.2]
      have hts_nn : 0 ≤ t.1 - s := sub_nonneg.mpr hs.2
      have hnorm_k1 : ‖ex3K₁ (t : ℝ) s‖ =
          1 / (2 * Real.pi) * |t.1| * Real.exp (-s) * |t.1 - s| * Real.sqrt (1 + s) := by
        rw [ex3K₁_apply, ofReal_one_add_cpow_half hsIcc.1]
        have hexp_n : ‖Complex.exp (-(s : ℂ))‖ = Real.exp (-s) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)),
          hexp_n, ← Complex.ofReal_sub, abs_of_nonneg (Real.sqrt_nonneg _)]
      have ht_le1 : |t.1| ≤ 1 := abs_le.mpr ⟨t.2.1, t.2.2⟩
      have hts_eq : |t.1 - s| = t.1 - s := abs_of_nonneg hts_nn
      have hk1_le : ‖ex3K₁ (t : ℝ) s‖ ≤ (1 / (2 * Real.pi)) * g s := by
        rw [hnorm_k1, hts_eq]
        have hstep1 : 1 / (2 * Real.pi) * |t.1| * Real.exp (-s) * (t.1 - s) * Real.sqrt (1 + s) ≤
            1 / (2 * Real.pi) * 1 * Real.exp (-s) * (1 - s) * Real.sqrt (1 + s) := by
          gcongr
        have hstep2 : 1 / (2 * Real.pi) * 1 * Real.exp (-s) * (1 - s) * Real.sqrt (1 + s) ≤
            1 / (2 * Real.pi) * 1 * Real.exp (-s) * (1 - s) * (1 + s / 2) := by
          have h1s_nn : 0 ≤ 1 - s := by linarith [hsIcc.2]
          exact mul_le_mul_of_nonneg_left (hsqrt_1ps s hsIcc.1) (by positivity)
        exact (hstep1.trans hstep2).trans_eq (by dsimp [g]; ring)
      have hg_nn : 0 ≤ g s :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hsIcc.2])) (by linarith [hsIcc.1])
      rw [norm_mul]
      calc ‖ex3K₁ (t : ℝ) s‖ * ‖f (Set.projIcc (-1) 1 (by norm_num) s)‖
          ≤ ((1 / (2 * Real.pi)) * g s) * ‖f‖ :=
            mul_le_mul hk1_le (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)
              (mul_nonneg (by positivity) hg_nn)
        _ = (1 / (2 * Real.pi) * ‖f‖) * g s := by ring
    have hi_lhs : IntervalIntegrable
        (fun s : ℝ ↦ ‖ex3K₁ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)‖)
        volume (-1) (t : ℝ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc t.2.1 ?_
      refine continuous_norm.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ (f.continuous.comp continuous_projIcc).continuousOn
      refine ex3K₁_continuousOn_Icc_prod.comp
        (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) ?_
      intro s hs
      exact ⟨⟨t.1, t.2, rfl⟩, ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩, rfl⟩⟩
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s : ℝ ↦ ex3K₁ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)) t.2.1
    have h2 := intervalIntegral.integral_mono_on t.2.1 hi_lhs
      ((hg_cont.intervalIntegrable (-1) (t : ℝ)).const_mul (1 / (2 * Real.pi) * ‖f‖))
      fun s (hs : s ∈ Set.Icc (-1 : ℝ) (t : ℝ)) ↦ hpt_bd s hs
    have h3 : ∫ s in (-1 : ℝ)..(t : ℝ), g s ≤ ∫ s in (-1 : ℝ)..1, g s := by
      have hg_nn : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g s := fun s hs ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hs.2])) (by linarith [hs.1])
      have hi_a : IntervalIntegrable g volume (-1) (t : ℝ) := hg_cont.intervalIntegrable _ _
      have hi_b : IntervalIntegrable g volume (t : ℝ) 1 := hg_cont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg t.2.2 fun s hs ↦
        hg_nn s ⟨t.2.1.trans hs.1, hs.2⟩)
    rw [intervalIntegral.integral_const_mul] at h2
    have hvol_le : ‖∫ s in (-1 : ℝ)..(t : ℝ),
        ex3K₁ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)‖ ≤
        (1 / (2 * Real.pi) * ‖f‖) * ∫ s in (-1 : ℝ)..1, g s :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    rw [hg_int] at hvol_le
    exact hvol_le.trans_eq (by ring)
  have hfred_bd : ∀ t : Set.Icc (-1 : ℝ) 1,
      ‖fredholmOpIcc (-1) 1 (by norm_num) ex3K₂ ex3K₂_continuousOn_Icc_prod f t‖ ≤
        ((5 / 3) / Real.pi) * ‖f‖ := fun t ↦ by
    rw [fredholmOpIcc_apply]
    set a : ℝ := t.1 ^ 2
    have ha0 : 0 ≤ a := sq_nonneg t.1
    have ha1 : a ≤ 1 := by nlinarith [t.2.1, t.2.2]
    let g : ℝ → ℝ := fun s ↦ |s + a| * (1 - s ^ 2 / 2)
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg_int : ∫ s in (-1 : ℝ)..1, g s = 5 / 3 - (1 - a ^ 2) * (11 - a ^ 2) / 12 := by
      have hi_g1 : IntervalIntegrable g volume (-1) (-a) := hg_cont.intervalIntegrable _ _
      have hi_g2 : IntervalIntegrable g volume (-a) 1 := hg_cont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_g1 hi_g2]
      have hL : ∫ s in (-1 : ℝ)..(-a), g s =
          ∫ s in (-1 : ℝ)..(-a), (-s - a) * (1 - s ^ 2 / 2) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith : (-1 : ℝ) ≤ -a)] at hs
        dsimp [g]; rw [abs_of_nonpos (by linarith [hs.2])]; ring
      have hR : ∫ s in (-a)..1, g s =
          ∫ s in (-a)..1, (s + a) * (1 - s ^ 2 / 2) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith : -a ≤ 1)] at hs
        dsimp [g]; rw [abs_of_nonneg (by linarith [hs.1])]
      have hpolyL : ∫ s in (-1 : ℝ)..(-a), (-s - a) * (1 - s ^ 2 / 2) =
          ((-a) ^ 4 / 8 - (-a) ^ 2 / 2 + a * ((-a) ^ 3 / 6 - (-a))) -
            ((-1 : ℝ) ^ 4 / 8 - (-1 : ℝ) ^ 2 / 2 + a * ((-1 : ℝ) ^ 3 / 6 - (-1 : ℝ))) := by
        let P : ℝ → ℝ := fun s ↦ s ^ 4 / 8 - s ^ 2 / 2 + a * (s ^ 3 / 6 - s)
        have hP : ∀ s ∈ Set.uIcc (-1 : ℝ) (-a),
            HasDerivAt P ((-s - a) * (1 - s ^ 2 / 2)) s := fun s _ ↦ by
          have hs := hasDerivAt_id s
          have hd := ((((hs.pow 4).div_const 8).sub ((hs.pow 2).div_const 2)).add
            ((((hs.pow 3).div_const 6).sub hs).const_mul a))
          refine hd.congr_deriv ?_; dsimp; ring
        have hc : Continuous (fun s : ℝ ↦ (-s - a) * (1 - s ^ 2 / 2)) := by fun_prop
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hc.intervalIntegrable _ _)
      have hpolyR : ∫ s in (-a)..1, (s + a) * (1 - s ^ 2 / 2) =
          (-(1 : ℝ) ^ 4 / 8 + (1 : ℝ) ^ 2 / 2 + a * (-(1 : ℝ) ^ 3 / 6 + (1 : ℝ))) -
            (-(-a) ^ 4 / 8 + (-a) ^ 2 / 2 + a * (-(-a) ^ 3 / 6 + (-a))) := by
        let Q : ℝ → ℝ := fun s ↦ -s ^ 4 / 8 + s ^ 2 / 2 + a * (-s ^ 3 / 6 + s)
        have hQ : ∀ s ∈ Set.uIcc (-a) 1,
            HasDerivAt Q ((s + a) * (1 - s ^ 2 / 2)) s := fun s _ ↦ by
          have hs := hasDerivAt_id s
          have hd := (((((hs.pow 4).neg).div_const 8).add ((hs.pow 2).div_const 2)).add
            (((((hs.pow 3).neg).div_const 6).add hs).const_mul a))
          refine hd.congr_deriv ?_; dsimp; ring
        have hc : Continuous (fun s : ℝ ↦ (s + a) * (1 - s ^ 2 / 2)) := by fun_prop
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hQ (hc.intervalIntegrable _ _)
      rw [hL, hR, hpolyL, hpolyR]; ring
    have hg_le : ∫ s in (-1 : ℝ)..1, g s ≤ 5 / 3 := by
      rw [hg_int]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      have hnonneg : 0 ≤ (1 - a ^ 2) * (11 - a ^ 2) / 12 :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr ha2) (by linarith)) (by norm_num)
      linarith
    have hpt_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        ‖ex3K₂ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)‖ ≤
          (1 / Real.pi * ‖f‖) * g s := fun s hs ↦ by
      have hnorm_k2 : ‖ex3K₂ (t : ℝ) s‖ =
          1 / Real.pi * |s + a| * Real.sqrt (1 - s ^ 2) := by
        rw [ex3K₂_apply, ofReal_one_sub_sq_cpow_half hs, norm_mul, norm_mul,
          show -((1 / Real.pi : ℝ) : ℂ) = ((-1 / Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
          abs_of_pos Real.pi_pos,
          show ((s : ℂ) + (t : ℂ) ^ 2) = ((s + a : ℝ) : ℂ) by dsimp [a]; push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), one_div]
      have hk2_le : ‖ex3K₂ (t : ℝ) s‖ ≤ (1 / Real.pi) * g s := by
        rw [hnorm_k2]; dsimp [g]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsqrt_1ms2 s hs) (abs_nonneg _)) (by positivity)
      have hg_nn : 0 ≤ g s :=
        mul_nonneg (abs_nonneg _) (by nlinarith [hs.1, hs.2])
      calc ‖ex3K₂ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)‖
          = ‖ex3K₂ (t : ℝ) s‖ * ‖f (Set.projIcc (-1) 1 (by norm_num) s)‖ := norm_mul _ _
        _ ≤ ((1 / Real.pi) * g s) * ‖f‖ :=
            mul_le_mul hk2_le (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)
              (mul_nonneg (by positivity) hg_nn)
        _ = (1 / Real.pi * ‖f‖) * g s := by ring
    have hi_lhs : IntervalIntegrable
        (fun s : ℝ ↦ ‖ex3K₂ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)‖)
        volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      refine continuous_norm.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ (f.continuous.comp continuous_projIcc).continuousOn
      refine ex3K₂_continuousOn_Icc_prod.comp
        (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) ?_
      intro s hs
      exact ⟨⟨t.1, t.2, rfl⟩, ⟨s, hs, rfl⟩⟩
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s : ℝ ↦ ex3K₂ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s))
      (by norm_num : (-1 : ℝ) ≤ 1)
    have h2 := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hi_lhs
      ((hg_cont.intervalIntegrable (-1) 1).const_mul (1 / Real.pi * ‖f‖))
      fun s (hs : s ∈ Set.Icc (-1 : ℝ) 1) ↦ hpt_bd s hs
    rw [intervalIntegral.integral_const_mul] at h2
    have hfred_le : ‖∫ s in (-1 : ℝ)..1,
        ex3K₂ (t : ℝ) s * f (Set.projIcc (-1) 1 (by norm_num) s)‖ ≤
        (1 / Real.pi * ‖f‖) * (5 / 3) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left hg_le (by positivity)))
    exact hfred_le.trans_eq (by ring)
  set ρ : ℝ := (5 / 2 * Real.exp (-1) + Real.exp 1 / 2) / (2 * Real.pi) + (5 / 3) / Real.pi
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := by
    have he_ub : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
    have he_lb : (2.7 : ℝ) < Real.exp 1 := by
      have h1 : (2.7 : ℝ) < ∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact h1.trans_le (Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5)
    have he_neg : Real.exp (-1) < 1 / 2.7 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) he_lb
    have hpi_lb : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hnum : (5 / 2 * Real.exp (-1) + Real.exp 1 / 2) / 2 + 5 / 3 < Real.pi := by linarith
    have hρ_eq : ρ = ((5 / 2 * Real.exp (-1) + Real.exp 1 / 2) / 2 + 5 / 3) / Real.pi := by
      dsimp [ρ]; ring
    rw [hρ_eq, div_lt_one Real.pi_pos]
    exact hnum
  have hnorm_le : ‖f‖ ≤ ρ * ‖f‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hρ_nn (norm_nonneg f))).mpr fun t ↦ ?_
    have hfeq : f t =
        volterraOpIcc (-1) 1 (by norm_num) ex3K₁ ex3K₁_continuousOn_Icc_prod f t +
          fredholmOpIcc (-1) 1 (by norm_num) ex3K₂ ex3K₂_continuousOn_Icc_prod f t := by
      have h0 := congrArg (fun g : C(Set.Icc (-1 : ℝ) 1, ℂ) ↦ g t) hf
      simp only [ContinuousMap.sub_apply, add_apply,
        ContinuousMap.add_apply, ContinuousMap.zero_apply] at h0
      exact sub_eq_zero.mp h0
    rw [hfeq]
    exact (norm_add_le _ _).trans ((add_le_add (hvolt_bd t) (hfred_bd t)).trans_eq (by ring))
  have hfnorm0 : ‖f‖ = 0 := by nlinarith [norm_nonneg f]
  exact norm_eq_zero.mp hfnorm0

/-- Uniqueness of continuous solutions in `C(Set.Icc (-1) 1, ℂ)` for Example 5.3. -/
theorem ex3_solution_unique {u₁ u₂ : C(Set.Icc (-1 : ℝ) 1, ℂ)}
    (hu₁ : IsVFIESolutionIcc (-1) 1 (by norm_num) ex3K₁ ex3K₂
      ex3K₁_continuousOn_Icc_prod ex3K₂_continuousOn_Icc_prod ex3RHS_icc u₁)
    (hu₂ : IsVFIESolutionIcc (-1) 1 (by norm_num) ex3K₁ ex3K₂
      ex3K₁_continuousOn_Icc_prod ex3K₂_continuousOn_Icc_prod ex3RHS_icc u₂) :
    u₁ = u₂ := by
  rw [isVFIESolutionIcc_iff] at hu₁ hu₂
  rw [← sub_eq_zero]
  apply ex3_injective (u₁ - u₂)
  rw [map_sub]
  linear_combination hu₁ - hu₂

/-! ### 3. SE Regularity ($\alpha = 1/2$, $d = 3.14$) and `ex3_se_convergence` -/

private lemma seDomain_ratio_cos_mul_norm_le_re {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ closure (Sinc.seDomain (-1) 1 d)) (hz1 : z ≠ 1) :
    Real.cos d * ‖(z + 1) / (1 - z)‖ ≤ ((z + 1) / (1 - z)).re := by
  by_contra hlt
  push Not at hlt
  let φ : ℂ → ℝ := fun w ↦ ((w + 1) / (1 - w)).re - Real.cos d * ‖(w + 1) / (1 - w)‖
  have hcont : ContinuousAt φ z := by
    have hdiv : ContinuousAt (fun w : ℂ ↦ (w + 1) / (1 - w)) z :=
      (continuousAt_id.add continuousAt_const).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hz1.symm)
    exact (Complex.continuous_re.continuousAt.comp hdiv).sub
      (continuousAt_const.mul (continuous_norm.continuousAt.comp hdiv))
  have hmem : {w : ℂ | φ w < 0} ∈ 𝓝 z := hcont.preimage_mem_nhds (Iio_mem_nhds (sub_neg.mpr hlt))
  obtain ⟨w, hw_lt, hw_dom⟩ := mem_closure_iff_nhds.mp hz _ hmem
  have hwm := (Sinc.mem_seDomain_iff (by norm_num : (-1 : ℝ) < 1) hd0 hdπ).mp hw_dom
  have hwm1 : w ≠ -1 := by simpa using hwm.1
  have hwm2 : w ≠ 1 := by simpa using hwm.2.1
  let u : ℂ := (w + 1) / (1 - w)
  have hu0 : u ≠ 0 := div_ne_zero (by intro h; apply hwm1; linear_combination h)
    (sub_ne_zero.mpr hwm2.symm)
  have harg_abs : |u.arg| < d := by
    simpa [u, sub_eq_add_neg, neg_neg] using hwm.2.2.2
  have hcos_le : Real.cos d ≤ Real.cos u.arg := by
    rw [← Real.cos_abs u.arg]
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ harg_abs.le
    · exact ⟨abs_nonneg _, harg_abs.le.trans hdπ.le⟩
    · exact ⟨hd0.le, hdπ.le⟩
  rw [Complex.cos_arg hu0, le_div_iff₀ (norm_pos_iff.mpr hu0)] at hcos_le
  dsimp [φ] at hw_lt
  linarith

private lemma seDomain_closure_slitPlane {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi)
    {z : ℂ} (hz : z ∈ closure (Sinc.seDomain (-1) 1 d)) (hzm1 : z ≠ -1) (hz1 : z ≠ 1) :
    1 + z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane ∧ 1 - z ^ 2 ∈ Complex.slitPlane := by
  let u : ℂ := (z + 1) / (1 - z)
  have hu0 : u ≠ 0 := div_ne_zero (by intro h; apply hzm1; linear_combination h)
    (sub_ne_zero.mpr hz1.symm)
  have hu_slit : u ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    have hu_norm : ‖u‖ = -u.re := by
      have hu_eq : u = (u.re : ℂ) := Complex.ext rfl hnot.2
      rw [hu_eq, Complex.norm_real, Real.norm_of_nonpos hnot.1, Complex.ofReal_re]
    have hcos_gt : -1 < Real.cos d := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hd0.le, hdπ.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hdπ
    have hbound := seDomain_ratio_cos_mul_norm_le_re hd0 hdπ hz hz1
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    nlinarith
  have h1pz : 1 + z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    set r : ℝ := (1 + z).re
    have h1pz_eq : 1 + z = (r : ℂ) := Complex.ext rfl hnot.2
    have h1mz_eq : 1 - z = ((2 - r : ℝ) : ℂ) := by
      push_cast; linear_combination -h1pz_eq
    have h2mr : 0 < 2 - r := by linarith [hnot.1]
    have hu_eq : u = ((r / (2 - r) : ℝ) : ℂ) := by
      dsimp [u]
      rw [show z + 1 = 1 + z by ring, h1pz_eq, h1mz_eq, ← Complex.ofReal_div]
    have hu_re : u.re ≤ 0 := by
      rw [hu_eq, Complex.ofReal_re]; exact div_nonpos_of_nonpos_of_nonneg hnot.1 h2mr.le
    have hu_im : u.im = 0 := by rw [hu_eq, Complex.ofReal_im]
    exact absurd
      ((Complex.mem_slitPlane_iff.mp hu_slit).imp (fun h ↦ h.not_ge hu_re) (fun h ↦ h hu_im))
      (by simp)
  have h1mz : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    set r : ℝ := (1 - z).re
    have h1mz_eq : 1 - z = (r : ℂ) := Complex.ext rfl hnot.2
    have hr_neg : r < 0 := lt_of_le_of_ne hnot.1 fun hr0 ↦ by
      apply hz1; linear_combination -(h1mz_eq.trans (by rw [hr0, Complex.ofReal_zero]))
    have h1pz_eq : z + 1 = ((2 - r : ℝ) : ℂ) := by
      push_cast; linear_combination -h1mz_eq
    have hu_eq : u = (((2 - r) / r : ℝ) : ℂ) := by
      dsimp [u]; rw [h1pz_eq, h1mz_eq, ← Complex.ofReal_div]
    have hu_re : u.re ≤ 0 := by
      rw [hu_eq, Complex.ofReal_re]; exact div_nonpos_of_nonneg_of_nonpos (by linarith) hr_neg.le
    have hu_im : u.im = 0 := by rw [hu_eq, Complex.ofReal_im]
    exact absurd
      ((Complex.mem_slitPlane_iff.mp hu_slit).imp (fun h ↦ h.not_ge hu_re) (fun h ↦ h hu_im))
      (by simp)
  refine ⟨h1pz, h1mz, ?_⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  set r : ℝ := (1 - z ^ 2).re
  have h1mz2 : 1 - z ^ 2 = (r : ℂ) := Complex.ext rfl hnot.2
  have hz2 : z ^ 2 = ((1 - r : ℝ) : ℂ) := by push_cast; linear_combination -h1mz2
  have h1mr : 1 ≤ 1 - r := by linarith [hnot.1]
  set s : ℝ := Real.sqrt (1 - r)
  have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt h1mr
  have hsq : z ^ 2 - (s : ℂ) ^ 2 = 0 := by
    rw [hz2, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; ring
  have hfac : (z - (s : ℂ)) * (z + (s : ℂ)) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hzs | hzs
  · have hz_eq : z = (s : ℂ) := sub_eq_zero.mp hzs
    have hbad : 1 - z = ((1 - s : ℝ) : ℂ) := by rw [hz_eq]; push_cast; ring
    have hre : (1 - z).re ≤ 0 := by rw [hbad, Complex.ofReal_re]; linarith
    have him : (1 - z).im = 0 := by rw [hbad, Complex.ofReal_im]
    exact (Complex.mem_slitPlane_iff.mp h1mz).elim (fun h ↦ h.not_ge hre) (fun h ↦ h him)
  · have hz_eq : z = -(s : ℂ) := eq_neg_of_add_eq_zero_left hzs
    have hbad : 1 + z = ((1 - s : ℝ) : ℂ) := by rw [hz_eq]; push_cast; ring
    have hre : (1 + z).re ≤ 0 := by rw [hbad, Complex.ofReal_re]; linarith
    have him : (1 + z).im = 0 := by rw [hbad, Complex.ofReal_im]
    exact (Complex.mem_slitPlane_iff.mp h1pz).elim (fun h ↦ h.not_ge hre) (fun h ↦ h him)

private lemma ex3_isMemHC_one_add_sqrt {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    IsMemHC (Sinc.seDomain (-1) 1 d) (fun w ↦ (1 + w) ^ ((1 / 2 : ℝ) : ℂ)) := by
  rw [isMemHC_iff]
  constructor
  · intro w hw
    have hwm := (Sinc.mem_seDomain_iff (by norm_num : (-1 : ℝ) < 1) hd0 hdπ).mp hw
    have hslit := (seDomain_closure_slitPlane hd0 hdπ (subset_closure hw)
      (by simpa using hwm.1) (by simpa using hwm.2.1)).1
    exact (((differentiableAt_const (1 : ℂ)).add (differentiableAt_id (𝕜 := ℂ))).cpow_const
      hslit).differentiableWithinAt
  · intro w hw
    by_cases hwm1 : w = -1
    · subst hwm1
      have h0 : (1 + (-1 : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = 0 := by
        rw [add_neg_cancel, Complex.zero_cpow (by norm_num)]
      have hlim : Tendsto (fun z : ℂ ↦ (1 + z) ^ ((1 / 2 : ℝ) : ℂ)) (𝓝 (-1)) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hcont_r : Continuous (fun z : ℂ ↦ ‖1 + z‖ ^ (1 / 2 : ℝ)) :=
          (continuous_norm.comp (continuous_const.add continuous_id)).rpow_const
            fun _ ↦ Or.inr (by norm_num)
        have hval0 : ‖1 + (-1 : ℂ)‖ ^ (1 / 2 : ℝ) = 0 := by
          rw [add_neg_cancel, norm_zero, Real.zero_rpow (by norm_num)]
        have heq : (fun z : ℂ ↦ ‖(1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖) =
            fun z : ℂ ↦ ‖1 + z‖ ^ (1 / 2 : ℝ) := funext fun z ↦ Complex.norm_cpow_real _ _
        rw [heq, ← hval0]
        exact hcont_r.continuousAt.tendsto
      exact (show ContinuousAt (fun z : ℂ ↦ (1 + z) ^ ((1 / 2 : ℝ) : ℂ)) (-1) by
        change Tendsto _ (𝓝 (-1)) (𝓝 ((1 + (-1 : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)))
        rwa [h0]).continuousWithinAt
    · have hslit : 1 + w ∈ Complex.slitPlane := by
        by_cases hw1 : w = 1
        · subst hw1; rw [Complex.mem_slitPlane_iff]; left; norm_num
        · exact (seDomain_closure_slitPlane hd0 hdπ hw hwm1 hw1).1
      exact (((differentiableAt_const (1 : ℂ)).add (differentiableAt_id (𝕜 := ℂ))).cpow_const
        hslit).continuousAt.continuousWithinAt

private lemma ex3_isMemHC_one_sub_sq_sqrt {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    IsMemHC (Sinc.seDomain (-1) 1 d) (fun w ↦ (1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) := by
  rw [isMemHC_iff]
  constructor
  · intro w hw
    have hwm := (Sinc.mem_seDomain_iff (by norm_num : (-1 : ℝ) < 1) hd0 hdπ).mp hw
    have hslit := (seDomain_closure_slitPlane hd0 hdπ (subset_closure hw)
      (by simpa using hwm.1) (by simpa using hwm.2.1)).2.2
    exact (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_id (𝕜 := ℂ)).pow 2)).cpow_const hslit).differentiableWithinAt
  · intro w hw
    by_cases hsq : w = -1 ∨ w = 1
    · have hw2 : 1 - w ^ 2 = 0 := by
        rcases hsq with rfl | rfl <;> norm_num
      have h0 : (1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ) = 0 := by
        rw [hw2, Complex.zero_cpow (by norm_num)]
      have hlim : Tendsto (fun z : ℂ ↦ (1 - z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) (𝓝 w) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hcont_r : Continuous (fun z : ℂ ↦ ‖1 - z ^ 2‖ ^ (1 / 2 : ℝ)) :=
          (continuous_norm.comp (continuous_const.sub (continuous_id.pow 2))).rpow_const
            fun _ ↦ Or.inr (by norm_num)
        have hval0 : ‖1 - w ^ 2‖ ^ (1 / 2 : ℝ) = 0 := by
          rw [hw2, norm_zero, Real.zero_rpow (by norm_num)]
        have heq : (fun z : ℂ ↦ ‖(1 - z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)‖) =
            fun z : ℂ ↦ ‖1 - z ^ 2‖ ^ (1 / 2 : ℝ) := funext fun z ↦ Complex.norm_cpow_real _ _
        rw [heq, ← hval0]
        exact hcont_r.continuousAt.tendsto
      exact (show ContinuousAt (fun z : ℂ ↦ (1 - z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) w by
        change Tendsto _ (𝓝 w) (𝓝 ((1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ)))
        rwa [h0]).continuousWithinAt
    · push Not at hsq
      have hslit := (seDomain_closure_slitPlane hd0 hdπ hw hsq.1 hsq.2).2.2
      exact (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_id (𝕜 := ℂ)).pow 2)).cpow_const hslit).continuousAt.continuousWithinAt

/-- Uniform $\mathbf{HC}$ kernel regularity of `ex3K₁` on `Sinc.seDomain (-1) 1 3.14`. -/
theorem ex3_k1_se_isUniformKernelHC : IsUniformKernelHC (Sinc.seDomain (-1) 1 3.14) ex3K₁ := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsqrt := ex3_isMemHC_one_add_sqrt hd0 hdπ
  rw [isUniformKernelHC_iff]
  refine ⟨?_, fun z _ ↦ ?_, fun w _ ↦ ?_⟩
  · have hpoly : ContinuousOn (fun p : ℂ × ℂ ↦
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * p.1 * Complex.exp (-p.2) * (p.1 - p.2))
        (closure (Sinc.seDomain (-1) 1 3.14) ×ˢ closure (Sinc.seDomain (-1) 1 3.14)) := by
      fun_prop
    have hrad : ContinuousOn (fun p : ℂ × ℂ ↦ (1 + p.2) ^ ((1 / 2 : ℝ) : ℂ))
        (closure (Sinc.seDomain (-1) 1 3.14) ×ˢ closure (Sinc.seDomain (-1) 1 3.14)) :=
      hsqrt.continuousOn.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact (hpoly.mul hrad).congr fun ⟨_, _⟩ _ ↦ by simp [ex3K₁_apply]
  · have hpre : IsMemHC (Sinc.seDomain (-1) 1 3.14)
        (fun w ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) * z * Complex.exp (-w) * (z - w)) := by
      rw [isMemHC_iff]; exact ⟨by fun_prop, by fun_prop⟩
    exact hpre.mul hsqrt
  · rw [isMemHC_iff]
    exact ⟨by unfold ex3K₁; fun_prop, by unfold ex3K₁; fun_prop⟩

/-- Uniform $\mathbf{HC}$ kernel regularity of `ex3K₂` on `Sinc.seDomain (-1) 1 3.14`. -/
theorem ex3_k2_se_isUniformKernelHC : IsUniformKernelHC (Sinc.seDomain (-1) 1 3.14) ex3K₂ := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsqrt := ex3_isMemHC_one_sub_sq_sqrt hd0 hdπ
  rw [isUniformKernelHC_iff]
  refine ⟨?_, fun z _ ↦ ?_, fun w _ ↦ ?_⟩
  · have hpoly : ContinuousOn (fun p : ℂ × ℂ ↦ -((1 / Real.pi : ℝ) : ℂ) * (p.2 + p.1 ^ 2))
        (closure (Sinc.seDomain (-1) 1 3.14) ×ˢ closure (Sinc.seDomain (-1) 1 3.14)) := by
      fun_prop
    have hrad : ContinuousOn (fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) ^ ((1 / 2 : ℝ) : ℂ))
        (closure (Sinc.seDomain (-1) 1 3.14) ×ˢ closure (Sinc.seDomain (-1) 1 3.14)) :=
      hsqrt.continuousOn.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact (hpoly.mul hrad).congr fun ⟨_, _⟩ _ ↦ by simp [ex3K₂_apply]
  · have hpre : IsMemHC (Sinc.seDomain (-1) 1 3.14)
        (fun w ↦ -((1 / Real.pi : ℝ) : ℂ) * (w + z ^ 2)) := by
      rw [isMemHC_iff]; exact ⟨by fun_prop, by fun_prop⟩
    exact hpre.mul hsqrt
  · rw [isMemHC_iff]
    exact ⟨by unfold ex3K₂; fun_prop, by unfold ex3K₂; fun_prop⟩

private lemma rpow_half_of_le {r M : ℝ} (hr : 0 ≤ r) (hrM : r ≤ M) :
    r ≤ Real.sqrt M * r ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr).symm
    _ ≤ Real.sqrt M * Real.sqrt r :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrM) (Real.sqrt_nonneg _)

/-- Uniform left-variable $\mathbf{M}_{1/2}$ regularity of `ex3K₁` on
`Sinc.seDomain (-1) 1 3.14`. -/
theorem ex3_k1_se_isUniformLeftMAlpha :
    IsUniformLeftMAlpha (-1) 1 (1 / 2) (Sinc.seDomain (-1) 1 3.14) ex3K₁ := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hbnd := Sinc.isBounded_seDomain (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  rw [isUniformLeftMAlpha_iff]
  refine ⟨fun w hw ↦ ex3_k1_se_isUniformKernelHC.isMemHC_left hw, ?_⟩
  obtain ⟨R, hR⟩ := hbnd.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 1
  have hR' : 1 ≤ R' := le_max_right _ _
  have hsqrt := ex3_isMemHC_one_add_sqrt hd0 hdπ
  have hc_cont : ContinuousOn (fun w : ℂ ↦
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-w) * (1 + w) ^ ((1 / 2 : ℝ) : ℂ))
      (closure (Sinc.seDomain (-1) 1 3.14)) :=
    (by fun_prop : Continuous fun w : ℂ ↦
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-w)).continuousOn.mul hsqrt.continuousOn
  obtain ⟨M, hM⟩ := hbnd.isCompact_closure.exists_bound_of_continuousOn hc_cont
  set M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  refine ⟨M' * (3 * R' + 1) * Real.sqrt (R' + 1), fun w hw z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
  have hwR : ‖w‖ ≤ R' := by
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) R :=
      Metric.isClosed_closedBall.closure_subset_iff.mpr hR hw
    exact (mem_closedBall_zero_iff.mp hw_cl).trans (le_max_left _ _)
  have hcw : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-w) * (1 + w) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
    M' :=
    (hM w hw).trans (le_max_left _ _)
  have hzm1_bd : ‖z - ((-1 : ℝ) : ℂ)‖ ≤ R' + 1 := by
    calc ‖z - ((-1 : ℝ) : ℂ)‖ ≤ ‖z‖ + ‖((-1 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ R' + 1 := by norm_num; linarith
  have h1mz_bd : ‖((1 : ℝ) : ℂ) - z‖ ≤ R' + 1 := by
    calc ‖((1 : ℝ) : ℂ) - z‖ ≤ ‖((1 : ℝ) : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ R' + 1 := by norm_num; linarith
  have hdiff_id : ∀ u v : ℂ, ex3K₁ u w - ex3K₁ v w =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-w) * (1 + w) ^ ((1 / 2 : ℝ) : ℂ)) *
        (u - v) * (u + v - w) := fun u v ↦ by
    simp only [ex3K₁_apply]; ring
  refine ⟨?_, ?_⟩
  · rw [hdiff_id z ((-1 : ℝ) : ℂ), norm_mul, norm_mul]
    have hmid : ‖z + ((-1 : ℝ) : ℂ) - w‖ ≤ 3 * R' + 1 := by
      have h1 := norm_sub_le (z + ((-1 : ℝ) : ℂ)) w
      have h2 := norm_add_le z ((-1 : ℝ) : ℂ)
      have h3 : ‖((-1 : ℝ) : ℂ)‖ = 1 := by norm_num
      linarith
    have hlin : M' * ‖z - ((-1 : ℝ) : ℂ)‖ * (3 * R' + 1) ≤
        M' * (3 * R' + 1) * Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
      have hr := rpow_half_of_le (norm_nonneg (z - ((-1 : ℝ) : ℂ))) hzm1_bd
      calc M' * ‖z - ((-1 : ℝ) : ℂ)‖ * (3 * R' + 1)
          = M' * (3 * R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ := by ring
        _ ≤ M' * (3 * R' + 1) * (Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = M' * (3 * R' + 1) * Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
            ring
    exact (mul_le_mul (mul_le_mul hcw le_rfl (norm_nonneg _) hM') hmid (norm_nonneg _)
      (mul_nonneg hM' (norm_nonneg _))).trans hlin
  · rw [hdiff_id ((1 : ℝ) : ℂ) z, norm_mul, norm_mul]
    have hmid : ‖((1 : ℝ) : ℂ) + z - w‖ ≤ 3 * R' + 1 := by
      have h1 := norm_sub_le (((1 : ℝ) : ℂ) + z) w
      have h2 := norm_add_le ((1 : ℝ) : ℂ) z
      have h3 : ‖((1 : ℝ) : ℂ)‖ = 1 := by norm_num
      linarith
    have hlin : M' * ‖((1 : ℝ) : ℂ) - z‖ * (3 * R' + 1) ≤
        M' * (3 * R' + 1) * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by
      have hr := rpow_half_of_le (norm_nonneg (((1 : ℝ) : ℂ) - z)) h1mz_bd
      calc M' * ‖((1 : ℝ) : ℂ) - z‖ * (3 * R' + 1)
          = M' * (3 * R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ := by ring
        _ ≤ M' * (3 * R' + 1) * (Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = M' * (3 * R' + 1) * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by
            ring
    exact (mul_le_mul (mul_le_mul hcw le_rfl (norm_nonneg _) hM') hmid (norm_nonneg _)
      (mul_nonneg hM' (norm_nonneg _))).trans hlin

/-- Uniform left-variable $\mathbf{M}_{1/2}$ regularity of `ex3K₂` on
`Sinc.seDomain (-1) 1 3.14`. -/
theorem ex3_k2_se_isUniformLeftMAlpha :
    IsUniformLeftMAlpha (-1) 1 (1 / 2) (Sinc.seDomain (-1) 1 3.14) ex3K₂ := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hbnd := Sinc.isBounded_seDomain (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  rw [isUniformLeftMAlpha_iff]
  refine ⟨fun w hw ↦ ex3_k2_se_isUniformKernelHC.isMemHC_left hw, ?_⟩
  obtain ⟨R, hR⟩ := hbnd.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 1
  have hR' : 1 ≤ R' := le_max_right _ _
  have hsqrt := ex3_isMemHC_one_sub_sq_sqrt hd0 hdπ
  have hc_cont : ContinuousOn (fun w : ℂ ↦
      -((1 / Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ))
      (closure (Sinc.seDomain (-1) 1 3.14)) :=
    continuousOn_const.mul hsqrt.continuousOn
  obtain ⟨M, hM⟩ := hbnd.isCompact_closure.exists_bound_of_continuousOn hc_cont
  set M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  refine ⟨M' * (R' + 1) * Real.sqrt (R' + 1), fun w hw z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
  have hcw : ‖-((1 / Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ M' :=
    (hM w hw).trans (le_max_left _ _)
  have hzm1_bd : ‖z - ((-1 : ℝ) : ℂ)‖ ≤ R' + 1 := by
    calc ‖z - ((-1 : ℝ) : ℂ)‖ ≤ ‖z‖ + ‖((-1 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ R' + 1 := by norm_num; linarith
  have h1mz_bd : ‖((1 : ℝ) : ℂ) - z‖ ≤ R' + 1 := by
    calc ‖((1 : ℝ) : ℂ) - z‖ ≤ ‖((1 : ℝ) : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ R' + 1 := by norm_num; linarith
  have hdiff_id : ∀ u v : ℂ, ex3K₂ u w - ex3K₂ v w =
      (-((1 / Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) * (u - v) * (u + v) :=
    fun u v ↦ by simp only [ex3K₂_apply]; ring
  refine ⟨?_, ?_⟩
  · rw [hdiff_id z ((-1 : ℝ) : ℂ), norm_mul, norm_mul]
    have hmid : ‖z + ((-1 : ℝ) : ℂ)‖ ≤ R' + 1 := by
      calc ‖z + ((-1 : ℝ) : ℂ)‖ ≤ ‖z‖ + ‖((-1 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ R' + 1 := by norm_num; linarith
    have hlin : M' * ‖z - ((-1 : ℝ) : ℂ)‖ * (R' + 1) ≤
        M' * (R' + 1) * Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
      have hr := rpow_half_of_le (norm_nonneg (z - ((-1 : ℝ) : ℂ))) hzm1_bd
      calc M' * ‖z - ((-1 : ℝ) : ℂ)‖ * (R' + 1)
          = M' * (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ := by ring
        _ ≤ M' * (R' + 1) * (Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = M' * (R' + 1) * Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by ring
    exact (mul_le_mul (mul_le_mul hcw le_rfl (norm_nonneg _) hM') hmid (norm_nonneg _)
      (mul_nonneg hM' (norm_nonneg _))).trans hlin
  · rw [hdiff_id ((1 : ℝ) : ℂ) z, norm_mul, norm_mul]
    have hmid : ‖((1 : ℝ) : ℂ) + z‖ ≤ R' + 1 := by
      calc ‖((1 : ℝ) : ℂ) + z‖ ≤ ‖((1 : ℝ) : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + R' := by norm_num; linarith
        _ = R' + 1 := by ring
    have hlin : M' * ‖((1 : ℝ) : ℂ) - z‖ * (R' + 1) ≤
        M' * (R' + 1) * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by
      have hr := rpow_half_of_le (norm_nonneg (((1 : ℝ) : ℂ) - z)) h1mz_bd
      calc M' * ‖((1 : ℝ) : ℂ) - z‖ * (R' + 1)
          = M' * (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ := by ring
        _ ≤ M' * (R' + 1) * (Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = M' * (R' + 1) * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by ring
    exact (mul_le_mul (mul_le_mul hcw le_rfl (norm_nonneg _) hM') hmid (norm_nonneg _)
      (mul_nonneg hM' (norm_nonneg _))).trans hlin

/-- Membership `ex3RHS ∈ M_{1/2}(seDomain (-1) 1 3.14)`. -/
theorem ex3_rhs_se_isMemMAlpha :
    IsMemMAlpha (-1) 1 (1 / 2) (Sinc.seDomain (-1) 1 3.14) ex3RHS := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsqrt := ex3_isMemHC_one_add_sqrt hd0 hdπ
  let P : ℂ → ℂ := fun z ↦
    -((z / (2 * (Real.pi : ℂ))) * ((z + 3) * Complex.exp (-z) + (Real.exp 1 : ℂ) * (z - 1))) +
      ((16 * Real.sqrt 2 / (105 * Real.pi) : ℝ) : ℂ) * (7 * z ^ 2 + 1)
  have hP_diff : Differentiable ℂ P := by dsimp [P]; fun_prop
  have hRHS_eq : ex3RHS = fun z ↦ (1 + z) ^ ((1 / 2 : ℝ) : ℂ) + P z := by
    ext z; simp only [ex3RHS_apply, P]; ring
  rw [isMemMAlpha_iff]
  refine ⟨?_, ?_⟩
  · have hP_hc : IsMemHC (Sinc.seDomain (-1) 1 3.14) P := by
      rw [isMemHC_iff]; exact ⟨hP_diff.differentiableOn, hP_diff.continuous.continuousOn⟩
    rw [hRHS_eq]
    exact hsqrt.add hP_hc
  · have hbnd := Sinc.isBounded_seDomain (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
    obtain ⟨R, hR⟩ := hbnd.subset_closedBall (0 : ℂ)
    set R' : ℝ := max R 1
    have hR' : 1 ≤ R' := le_max_right _ _
    have hR'_nn : 0 ≤ R' := by linarith
    have hcball_sub : Sinc.seDomain (-1) 1 3.14 ⊆ Metric.closedBall (0 : ℂ) R' := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
    have hm1_mem : ((-1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R' := by
      rw [Metric.mem_closedBall, dist_zero_right]; norm_num; linarith
    have hp1_mem : ((1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R' := by
      rw [Metric.mem_closedBall, dist_zero_right]; norm_num; linarith
    have hP_c1 : ContDiff ℂ 1 P := by dsimp [P]; fun_prop
    have hderiv_cont : Continuous (deriv P) := hP_c1.continuous_deriv (by norm_num)
    obtain ⟨M_P, hMP⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
      hderiv_cont.continuousOn
    set M_P' : ℝ := max M_P 0
    have hMP' : 0 ≤ M_P' := le_max_right _ _
    have hP_lip : ∀ u ∈ Metric.closedBall (0 : ℂ) R', ∀ v ∈ Metric.closedBall (0 : ℂ) R',
        ‖P u - P v‖ ≤ M_P' * ‖u - v‖ := fun u hu v hv ↦
      Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hP_diff x)
        (fun x hx ↦ (hMP x hx).trans (le_max_left _ _)) (convex_closedBall (0 : ℂ) R') hv hu
    have hsqrt_re : ∀ w : ℂ, 0 ≤ (w ^ ((1 / 2 : ℝ) : ℂ)).re := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; simp
      · rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
        have him : (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im = w.arg / 2 := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
            Complex.log_im]; ring
        have hcos : 0 ≤ Real.cos (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im := by
          rw [him]
          exact Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩
        exact mul_nonneg (Real.exp_pos _).le hcos
    have hsqrt_sq : ∀ w : ℂ, (w ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = w := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; simp
      · rw [Complex.cpow_def_of_ne_zero hw, sq, ← Complex.exp_add]
        convert Complex.exp_log hw using 2; push_cast; ring
    have hs1_bd : ∀ z : ℂ,
        ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) - (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
          (1 / Real.sqrt 2) * ‖((1 : ℝ) : ℂ) - z‖ := fun z ↦ by
      have h1_val : (1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := by
        rw [Complex.ofReal_one, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by norm_num), ← Real.sqrt_eq_rpow]
      have hden_ge : Real.sqrt 2 ≤
          ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) + (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖ := by
        rw [h1_val]
        calc Real.sqrt 2 ≤ Real.sqrt 2 + ((1 + z) ^ ((1 / 2 : ℝ) : ℂ)).re :=
              le_add_of_nonneg_right (hsqrt_re _)
          _ = ((Real.sqrt 2 : ℂ) + (1 + z) ^ ((1 / 2 : ℝ) : ℂ)).re := by
              rw [Complex.add_re, Complex.ofReal_re]
          _ ≤ |((Real.sqrt 2 : ℂ) + (1 + z) ^ ((1 / 2 : ℝ) : ℂ)).re| := le_abs_self _
          _ ≤ ‖(Real.sqrt 2 : ℂ) + (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      have hprod : ((1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) - (1 + z) ^ ((1 / 2 : ℝ) : ℂ)) *
          ((1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) + (1 + z) ^ ((1 / 2 : ℝ) : ℂ)) =
          ((1 : ℝ) : ℂ) - z := by
        calc _ = ((1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 -
              ((1 + z) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 := by ring
          _ = (1 + ((1 : ℝ) : ℂ)) - (1 + z) := by rw [hsqrt_sq, hsqrt_sq]
          _ = ((1 : ℝ) : ℂ) - z := by ring
      have hnorm_prod := congrArg norm hprod
      rw [norm_mul] at hnorm_prod
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      calc ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) - (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖
          ≤ ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) - (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖ *
              ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) + (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖ /
              Real.sqrt 2 := by
            rw [le_div_iff₀ hsqrt2_pos]
            exact mul_le_mul_of_nonneg_left hden_ge (norm_nonneg _)
        _ = (1 / Real.sqrt 2) * ‖((1 : ℝ) : ℂ) - z‖ := by rw [hnorm_prod]; ring
    set C_tot : ℝ := 1 + (1 / Real.sqrt 2 + M_P') * Real.sqrt (R' + 1)
    refine ⟨C_tot, fun z hz ↦ ?_⟩
    have hz_ball := hcball_sub hz
    have hzm1_bd : ‖z - ((-1 : ℝ) : ℂ)‖ ≤ R' + 1 := by
      have hzR : ‖z‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
      calc ‖z - ((-1 : ℝ) : ℂ)‖ ≤ ‖z‖ + ‖((-1 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ R' + 1 := by norm_num; linarith
    have h1mz_bd : ‖((1 : ℝ) : ℂ) - z‖ ≤ R' + 1 := by
      have hzR : ‖z‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
      calc ‖((1 : ℝ) : ℂ) - z‖ ≤ ‖((1 : ℝ) : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ R' + 1 := by norm_num; linarith
    have hP_m1 : ‖P z - P ((-1 : ℝ) : ℂ)‖ ≤ M_P' * Real.sqrt (R' + 1) *
        ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
      calc ‖P z - P ((-1 : ℝ) : ℂ)‖ ≤ M_P' * ‖z - ((-1 : ℝ) : ℂ)‖ :=
            hP_lip z hz_ball ((-1 : ℝ) : ℂ) hm1_mem
        _ ≤ M_P' * (Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_half_of_le (norm_nonneg _) hzm1_bd) hMP'
        _ = M_P' * Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by ring
    have hs_m1 : ‖(1 + z) ^ ((1 / 2 : ℝ) : ℂ) - (1 + ((-1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)‖ =
        ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
      have hm1_0 : (1 + ((-1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_neg, Complex.ofReal_one, add_neg_cancel, Complex.zero_cpow (by norm_num)]
      rw [hm1_0, sub_zero, Complex.norm_cpow_real,
        show 1 + z = z - ((-1 : ℝ) : ℂ) by push_cast; ring]
    have hP_p1 : ‖P ((1 : ℝ) : ℂ) - P z‖ ≤ M_P' * Real.sqrt (R' + 1) *
        ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by
      calc ‖P ((1 : ℝ) : ℂ) - P z‖ ≤ M_P' * ‖((1 : ℝ) : ℂ) - z‖ :=
            hP_lip ((1 : ℝ) : ℂ) hp1_mem z hz_ball
        _ ≤ M_P' * (Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_half_of_le (norm_nonneg _) h1mz_bd) hMP'
        _ = M_P' * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by ring
    have hs_p1 : ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) - (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
        (1 / Real.sqrt 2) * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by
      calc _ ≤ (1 / Real.sqrt 2) * ‖((1 : ℝ) : ℂ) - z‖ := hs1_bd z
        _ ≤ (1 / Real.sqrt 2) * (Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_half_of_le (norm_nonneg _) h1mz_bd) (by positivity)
        _ = (1 / Real.sqrt 2) * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by ring
    refine ⟨?_, ?_⟩
    · rw [hRHS_eq]
      calc ‖(1 + z) ^ ((1 / 2 : ℝ) : ℂ) + P z -
              ((1 + ((-1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) + P ((-1 : ℝ) : ℂ))‖
          = ‖((1 + z) ^ ((1 / 2 : ℝ) : ℂ) - (1 + ((-1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) +
              (P z - P ((-1 : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖(1 + z) ^ ((1 / 2 : ℝ) : ℂ) - (1 + ((-1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)‖ +
              ‖P z - P ((-1 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) +
              M_P' * Real.sqrt (R' + 1) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
            linarith [hs_m1, hP_m1]
        _ = (1 + M_P' * Real.sqrt (R' + 1)) * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by ring
        _ ≤ C_tot * ‖z - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
            have hnn : 0 ≤ (1 / Real.sqrt 2) * Real.sqrt (R' + 1) := by positivity
            dsimp [C_tot]; linarith
    · rw [hRHS_eq]
      calc ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) + P ((1 : ℝ) : ℂ) -
              ((1 + z) ^ ((1 / 2 : ℝ) : ℂ) + P z)‖
          = ‖((1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) - (1 + z) ^ ((1 / 2 : ℝ) : ℂ)) +
              (P ((1 : ℝ) : ℂ) - P z)‖ := by ring_nf
        _ ≤ ‖(1 + ((1 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) - (1 + z) ^ ((1 / 2 : ℝ) : ℂ)‖ +
              ‖P ((1 : ℝ) : ℂ) - P z‖ := norm_add_le _ _
        _ ≤ (1 / Real.sqrt 2) * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) +
              M_P' * Real.sqrt (R' + 1) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) :=
            add_le_add hs_p1 hP_p1
        _ = ((1 / Real.sqrt 2 + M_P') * Real.sqrt (R' + 1)) * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) :=
            by ring
        _ ≤ C_tot * ‖((1 : ℝ) : ℂ) - z‖ ^ (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
            dsimp [C_tot]; linarith

/-- The exact solution $u(z) = (1 + z)^{1/2}$ of Example 5.3 does not vanish at $t = 1$ and
therefore does not belong to Shamloo et al.'s space
$\mathbf{L}_{1/2}(\psi^{\mathrm{SE}}(\mathscr{D}_d))$
for any $d \in \mathbb{R}$. -/
theorem ex3_notMem_lAlpha {d : ℝ} :
    ¬ IsMemLAlpha (-1) 1 (1 / 2) d (fun z : ℂ ↦ (1 + z) ^ ((1 / 2 : ℝ) : ℂ)) := by
  intro huL
  have hu_end := (huL.eq_zero_endpoints (by norm_num : (-1 : ℝ) < 1) (u := ex3Sol)
    (fun t ht ↦ by rw [ex3Sol_apply, ofReal_one_add_cpow_half ht.1.le])).2
  rw [ex3Sol_apply] at hu_end
  have hsqrt2 : Real.sqrt (1 + (1 : ℝ)) = 0 := by simp at hu_end
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 + 1)]

/-- Instantiation of `seSincCollocation_convergence` for Example 5.3 (`α = 1/2`, `d = 3.14`),
recovering `u_icc = ex3Sol` with convergence
$O(\sqrt{N} e^{-\sqrt{\pi \cdot 3.14 \cdot N / 2}})$. -/
theorem ex3_se_convergence :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ N ≥ N₀,
      let h := seStepSize 3.14 (1 / 2) N
      ∀ hh : 0 < h,
        let A := volterraSEMatrix (-1) 1 ex3K₁ N h + fredholmSEMatrix (-1) 1 ex3K₂ N h
        IsUnit (1 - A) ∧
          ∀ c : Finset.Icc (-(N : ℤ)) N → ℂ,
            (1 - A) *ᵥ c =
                (fun i ↦
                  ex3RHS_icc (Sinc.genSincNode (Sinc.seReal_mem_Ioo (by norm_num)) N h i)) →
              ‖ex3Sol - vSEApprox (by norm_num : (-1 : ℝ) < 1) N hh c‖ ≤
                C * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * 3.14 * (1 / 2) * N)) := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hD := isAdmissibleStripImageDomain_seDomain (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  obtain ⟨u_hc, u_icc, _, _, hu_sol, hu_uniq, N₀, hN₀, C, hC, hconv⟩ :=
    seSincCollocation_convergence (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hd0 hdπ
      ex3_k1_se_isUniformKernelHC ex3_k2_se_isUniformKernelHC
      ex3_k1_se_isUniformLeftMAlpha ex3_k2_se_isUniformLeftMAlpha
      ex3_rhs_se_isMemMAlpha ex3_injective
  have hg_eq : restrictClosedDomainToIcc hD ex3_rhs_se_isMemMAlpha.isMemHC = ex3RHS_icc := by
    ext t; simp
  have hsol_ex3 : IsVFIESolutionIcc (-1) 1 (by norm_num) ex3K₁ ex3K₂
      (ex3_k1_se_isUniformKernelHC.continuousOn_Icc_prod hD)
      (ex3_k2_se_isUniformKernelHC.continuousOn_Icc_prod hD)
      (restrictClosedDomainToIcc hD ex3_rhs_se_isMemMAlpha.isMemHC) ex3Sol := by
    rw [hg_eq]; exact ex3_is_solution
  have hu_eq : ex3Sol = u_icc := hu_uniq ex3Sol hsol_ex3
  refine ⟨N₀, hN₀, C, hC, fun N hN hh ↦ ?_⟩
  obtain ⟨hunit, hbd⟩ := hconv N hN hh
  refine ⟨hunit, fun c hc ↦ ?_⟩
  rw [hu_eq]
  refine hbd c ?_
  refine funext fun i ↦ ?_
  rw [congr_fun hc i]
  simp

end Papers.arxiv_2503_11569
