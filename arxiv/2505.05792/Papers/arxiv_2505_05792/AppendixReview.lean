module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "On the Stability Barrier of
   Hermite Type Discretizations of Advection Equations", arXiv:2505.05792 (v1),
   https://arxiv.org/abs/2505.05792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Papers.arxiv_2505_05792.Preliminaries
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Review of Order Stars and Integral Form of Error Functions

This module formalizes Appendix A of Xianyi Zeng, "On the Stability Barrier of
Hermite Type Discretizations of Advection Equations" (`arXiv:2505.05792`, `arXiv:2505.05792v1`),
building on `PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation` and
`PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable`.

## Main declarations

1. **Finite-difference and hybrid-variable order stars (Appendix A.1)**:
   `fdmSymbol`, `fdmOpenSpectrum`, `fdmOrderStar`, `fdmOrderStar_disjoint_imagAxis_of_stable`,
   `hvSymbolHComplex`, `hvSymbolGComplex`, `hvSymbolFComplex`, `hvRiemannSurface`,
   `riemannPi`, `riemannRho`, `hvOrderStar`, `mem_hvRiemannSurface_unique_iff`.
2. **Integral-form error functions (Appendix A.2)**:
   `iteratedDeriv_one_add_pow_mul_log`, `hv_error_algebraic_relation`, and
   `hv_error_algebraic_relation_sign_counterexample`.

## Formalization notes

* `app_rev.tex`, line 120 (Eq. (A.7)): under `exp (-I * θ) = 1 + z`, we have
  `I * θ = -log (1 + z)`, so
  `S(z)^2 = -S(z) ∑_{k=-l'}^{r'} β_k (1 + z)^{r - k} + ∑_{k=-l}^r Δα_k (1 + z)^{2r - k} +`
  `O(z^{p + 2})` rather than `+S(z) ∑_{k=-l'}^{r'} β_k (1 + z)^{r - k} + ...`; see
  `hv_error_algebraic_relation` and `hv_error_algebraic_relation_sign_counterexample`.
-/

@[expose] public section

open NumericalAnalysis Polynomial
open scoped Polynomial

namespace Papers.arxiv_2505_05792

/-! ### 1. Review of the Method of Order Stars (`app:rev_os`) -/

section OrderStars

/-- Characteristic symbol `∑_{k = -l}^r a_k exp (k * z)` of a finite-difference operator
(`eq:app_rev_os_fdm_semi`). -/
noncomputable def fdmSymbol (l r : ℕ) (a : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) r, (a k : ℂ) * Complex.exp ((k : ℂ) * z)

/-- Open Fourier eigenvalue locus `S'_{FDM}` (`eq:app_rev_os_fdm_stab`). -/
def fdmOpenSpectrum (l r : ℕ) (a : ℤ → ℝ) : Set ℂ :=
  {μ : ℂ | ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
    μ = fdmSymbol l r a (Complex.I * (θ : ℂ))}

/-- Order star `O_{FDM}` of a finite-difference method (`eq:app_rev_os_fdm`). -/
def fdmOrderStar (l r : ℕ) (a : ℤ → ℝ) : Set ℂ :=
  {z : ℂ | -Real.pi ≤ z.im ∧ z.im ≤ Real.pi ∧ (fdmSymbol l r a z - z).re < 0}

@[simp, grind =]
theorem mem_fdmOrderStar_iff (l r : ℕ) (a : ℤ → ℝ) (z : ℂ) :
    z ∈ fdmOrderStar l r a ↔
      -Real.pi ≤ z.im ∧ z.im ≤ Real.pi ∧ (fdmSymbol l r a z - z).re < 0 := Iff.rfl

/-- If an explicit finite-difference scheme is stable (`S'_{FDM} ⊆ C^+`), then its order star
`O_{FDM}` is disjoint from the imaginary axis `i ℝ`. -/
theorem fdmOrderStar_disjoint_imagAxis_of_stable {l r : ℕ} {a : ℤ → ℝ}
    (hstab : ∀ μ ∈ fdmOpenSpectrum l r a, 0 < μ.re) (y : ℝ) :
    Complex.I * (y : ℂ) ∉ fdmOrderStar l r a := by
  rw [mem_fdmOrderStar_iff]
  rintro ⟨hy1, hy2, hlt⟩
  have him : (Complex.I * (y : ℂ)).im = y := by simp
  have hre : (Complex.I * (y : ℂ)).re = 0 := by simp
  rw [him] at hy1 hy2; rw [Complex.sub_re, hre, sub_zero] at hlt
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · set θ : ℝ := y + 2 * Real.pi
    have hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsym_eq : fdmSymbol l r a (Complex.I * (y : ℂ)) =
        fdmSymbol l r a (Complex.I * (θ : ℂ)) := by
      rw [fdmSymbol, fdmSymbol]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : (k : ℂ) * (Complex.I * (θ : ℂ)) =
          (k : ℂ) * (Complex.I * (y : ℂ)) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [θ]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hpos := hstab _ ⟨θ, hθ, rfl⟩
    rw [hsym_eq] at hlt; linarith
  · have hcont : Continuous (fun θ : ℝ ↦ (fdmSymbol l r a (Complex.I * (θ : ℂ))).re) := by
      unfold fdmSymbol
      refine Complex.continuous_re.comp ?_
      induction (Finset.Icc (-(l : ℤ)) r) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert k S hk ih =>
        simp only [Finset.sum_insert hk]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))).add ih
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (hcont.continuousAt.eventually (gt_mem_nhds hlt))
    set θ : ℝ := min (ε / 2) Real.pi
    have hθ_pos : 0 < θ := lt_min (by positivity) Real.pi_pos
    have hθ_ball : θ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hneg : (fdmSymbol l r a (Complex.I * (θ : ℂ))).re < 0 := hball hθ_ball
    have hpos : 0 < (fdmSymbol l r a (Complex.I * (θ : ℂ))).re :=
      hstab _ ⟨θ, ⟨hθ_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])⟩, rfl⟩
    linarith
  · have hθ : y ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      ⟨hy_pos, lt_of_le_of_lt hy2 (by linarith [Real.pi_pos])⟩
    have hpos := hstab _ ⟨y, hθ, rfl⟩
    linarith

/-- Analytic continuation of `H(θ)` in the order-star variable `z = i θ`:
`H(z / i) = ∑_{k = -l'}^{r'} β_k exp (k * z)`. -/
noncomputable def hvSymbolHComplex (l r l' r' : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l' : ℤ)) r', (hvNodeWeight l r l' r' k : ℂ) * Complex.exp ((k : ℂ) * z)

/-- Analytic continuation of `G(θ)` in the order-star variable `z = i θ`:
`G(z / i) = ∑_{ν = -l}^{r - 1} α_ν exp (ν * z)`. -/
noncomputable def hvSymbolGComplex (l r l' r' : ℕ) (z : ℂ) : ℂ :=
  ∑ ν ∈ Finset.Ico (-(l : ℤ)) r, (hvCellWeight l r l' r' ν : ℂ) * Complex.exp ((ν : ℂ) * z)

/-- Analytic continuation of `F(θ)` in the order-star variable `z = i θ`:
`F(z / i) = (exp z - 1) * G(z / i)`. -/
noncomputable def hvSymbolFComplex (l r l' r' : ℕ) (z : ℂ) : ℂ :=
  (Complex.exp z - 1) * hvSymbolGComplex l r l' r' z

@[simp]
theorem hvSymbolHComplex_I_mul (l r l' r' : ℕ) (θ : ℝ) :
    hvSymbolHComplex l r l' r' (Complex.I * (θ : ℂ)) = hvSymbolH l r l' r' θ := by
  rw [hvSymbolHComplex, hvSymbolH_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring_nf

@[simp]
theorem hvSymbolFComplex_I_mul (l r l' r' : ℕ) (θ : ℝ) :
    hvSymbolFComplex l r l' r' (Complex.I * (θ : ℂ)) = hvSymbolF l r l' r' θ := by
  rw [hvSymbolFComplex, hvSymbolF_def, hvSymbolGComplex, hvSymbolG_def]
  congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_; ring_nf

/-- Two-sheeted Riemann surface `M` (`eq:app_rev_os_hv_riem`) on the strip `-π ≤ Im z ≤ π`. -/
def hvRiemannSurface (l r l' r' : ℕ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | -Real.pi ≤ p.2.im ∧ p.2.im ≤ Real.pi ∧
    p.1 ^ 2 - hvSymbolHComplex l r l' r' p.2 * p.1 - hvSymbolFComplex l r l' r' p.2 = 0}

/-- First sheet projection `π(μ, z) = μ` on the Riemann surface `M`. -/
def riemannPi (p : ℂ × ℂ) : ℂ := p.1

/-- Second sheet projection `ρ(μ, z) = z` on the Riemann surface `M`. -/
def riemannRho (p : ℂ × ℂ) : ℂ := p.2

/-- Hybrid-variable order star `O` on the Riemann surface `M` (`eq:app_rev_os_hv`). -/
def hvOrderStar (l r l' r' : ℕ) : Set (ℂ × ℂ) :=
  {p ∈ hvRiemannSurface l r l' r' | (riemannPi p - riemannRho p).re < 0}

@[simp, grind =]
theorem mem_hvRiemannSurface_iff (l r l' r' : ℕ) (p : ℂ × ℂ) :
    p ∈ hvRiemannSurface l r l' r' ↔
      -Real.pi ≤ p.2.im ∧ p.2.im ≤ Real.pi ∧
      p.1 ^ 2 - hvSymbolHComplex l r l' r' p.2 * p.1 -
        hvSymbolFComplex l r l' r' p.2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_hvOrderStar_iff (l r l' r' : ℕ) (p : ℂ × ℂ) :
    p ∈ hvOrderStar l r l' r' ↔
      p ∈ hvRiemannSurface l r l' r' ∧ (riemannPi p - riemannRho p).re < 0 := Iff.rfl

/-- **Branch-point characterization (`app:rev_os`)**: for any `z : ℂ` in the strip `-π ≤ Im z ≤ π`,
there exists a unique `μ : ℂ` with `(μ, z) ∈ hvRiemannSurface l r l' r'` if and only if
`H(z / i)^2 + 4 * F(z / i) = 0`. -/
theorem mem_hvRiemannSurface_unique_iff (l r l' r' : ℕ) {z : ℂ}
    (hz1 : -Real.pi ≤ z.im) (hz2 : z.im ≤ Real.pi) :
    (∃! μ : ℂ, (μ, z) ∈ hvRiemannSurface l r l' r') ↔
      hvSymbolHComplex l r l' r' z ^ 2 + 4 * hvSymbolFComplex l r l' r' z = 0 := by
  set H : ℂ := hvSymbolHComplex l r l' r' z
  set F : ℂ := hvSymbolFComplex l r l' r' z
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (H ^ 2 + 4 * F)
  have hfac : ∀ μ : ℂ,
      4 * (μ ^ 2 - H * μ - F) = (2 * μ - H - δ) * (2 * μ - H + δ) := fun μ ↦ by
    linear_combination -hδ
  have hroot : ∀ μ : ℂ,
      (μ, z) ∈ hvRiemannSurface l r l' r' ↔ μ = (H + δ) / 2 ∨ μ = (H - δ) / 2 := fun μ ↦ by
    rw [mem_hvRiemannSurface_iff]
    refine ⟨fun ⟨_, _, hq⟩ ↦ ?_, fun h ↦ ⟨hz1, hz2, ?_⟩⟩
    · have hprod : (2 * μ - H - δ) * (2 * μ - H + δ) = 0 := by rw [← hfac μ, hq, mul_zero]
      rcases mul_eq_zero.mp hprod with h1 | h2
      · left; linear_combination (1 / 2 : ℂ) * h1
      · right; linear_combination (1 / 2 : ℂ) * h2
    · have hprod : (2 * μ - H - δ) * (2 * μ - H + δ) = 0 := by
        rcases h with rfl | rfl <;> ring
      rw [← hfac μ] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left (by norm_num)
  constructor
  · rintro ⟨μ₀, h0, huniq⟩
    have h1 := huniq ((H + δ) / 2) ((hroot _).mpr (Or.inl rfl))
    have h2 := huniq ((H - δ) / 2) ((hroot _).mpr (Or.inr rfl))
    have hδ0 : δ = 0 := by linear_combination h1 - h2
    rw [hδ, hδ0, mul_zero]
  · intro hdisc
    have hδ0 : δ = 0 := mul_self_eq_zero.mp (by rw [← hδ, hdisc])
    refine ⟨H / 2, (hroot _).mpr (Or.inl (by rw [hδ0, add_zero])), fun μ hμ ↦ ?_⟩
    rcases (hroot μ).mp hμ with rfl | rfl <;> simp [hδ0]

end OrderStars

/-! ### 2. Review of the Method Using Integral Form of Error Functions (`app:rev_err`) -/

section IntegralErrorFunctions

private theorem iteratedDeriv_one_add_log {m : ℕ} {x : ℝ} (hx : -1 < x) :
    iteratedDeriv (m + 1) (fun t : ℝ ↦ Real.log (1 + t)) x =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) / (1 + x) ^ (m + 1) := by
  induction m generalizing x with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    simpa using hd.deriv
  | @succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (m + 1) (fun t : ℝ ↦ Real.log (1 + t)) =ᶠ[nhds x]
        fun t : ℝ ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * ((1 + t) ^ (m + 1))⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [ih ht, div_eq_mul_inv]
    rw [hev.deriv_eq]
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 + t) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℝ) * (1 + x) ^ m * 1) / ((1 + x) ^ (m + 1)) ^ 2) x :=
      (hd1.pow (m + 1)).inv (pow_ne_zero _ hx1)
    have hd3 := hd2.const_mul ((-1 : ℝ) ^ m * (m.factorial : ℝ))
    rw [hd3.deriv, Nat.factorial_succ, pow_succ]; push_cast; field_simp [hx1]; ring

private theorem iteratedDeriv_poly_eval (n : ℕ) (P : Polynomial ℝ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ P.eval t) x = (Polynomial.derivative^[n] P).eval x := by
  induction n generalizing P with
  | zero => simp
  | @succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun s : ℝ ↦ P.eval s) = fun s : ℝ ↦ P.derivative.eval s := by
      ext s; exact P.deriv
    rw [hderiv]; exact ih P.derivative

/-- **Higher derivatives of `(1 + x)^r * log (1 + x)` (`eq:app_rev_err_fdm`)**: for all
`l r : ℕ` and `x : ℝ` with `-1 < x`,
`iteratedDeriv (l + r + 1) (fun t ↦ (1 + t)^r * Real.log (1 + t)) x =
  (-1)^l * r! * l! / (1 + x)^(l + 1)`. -/
theorem iteratedDeriv_one_add_pow_mul_log (l r : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv (l + r + 1) (fun t : ℝ ↦ (1 + t) ^ r * Real.log (1 + t)) x =
      (-1 : ℝ) ^ l * (r.factorial : ℝ) * (l.factorial : ℝ) / (1 + x) ^ (l + 1) := by
  induction r generalizing l with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one, add_zero]
    exact iteratedDeriv_one_add_log hx
  | @succ r ih =>
    rw [show l + (r + 1) + 1 = (l + r + 1) + 1 by omega, iteratedDeriv_succ']
    have hev : deriv (fun t : ℝ ↦ (1 + t) ^ (r + 1) * Real.log (1 + t)) =ᶠ[nhds x]
        fun t : ℝ ↦ ((r + 1 : ℕ) : ℝ) * ((1 + t) ^ r * Real.log (1 + t)) + (1 + t) ^ r := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have ht_gt : -1 < t := ht; have ht1 : (1 : ℝ) + t ≠ 0 := by linarith
      have hd_base : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hd_pow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (r + 1))
          (((r + 1 : ℕ) : ℝ) * (1 + t) ^ r * 1) t := hd_base.pow (r + 1)
      have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using hd_base.log ht1
      have hd : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (r + 1) * Real.log (1 + s))
          (((r + 1 : ℕ) : ℝ) * ((1 + t) ^ r * Real.log (1 + t)) + (1 + t) ^ r) t := by
        convert hd_pow.mul hd_log using 1; field_simp [ht1]; ring
      exact hd.deriv
    rw [hev.iteratedDeriv_eq]
    have hpoly_deg : ((1 + X : Polynomial ℝ) ^ r).natDegree ≤ r :=
      (natDegree_pow_le).trans (by simp)
    have hpoly_eq : (fun t : ℝ ↦ (1 + t) ^ r) =
        fun t : ℝ ↦ ((1 + X : Polynomial ℝ) ^ r).eval t := by ext t; simp
    have hpoly_zero : iteratedDeriv (l + r + 1) (fun t : ℝ ↦ (1 + t) ^ r) x = 0 := by
      rw [hpoly_eq, iteratedDeriv_poly_eval]
      have hlt : ((1 + X : Polynomial ℝ) ^ r).natDegree < l + r + 1 := by omega
      rw [Polynomial.iterate_derivative_eq_zero hlt, Polynomial.eval_zero]
    have hf_inner : ContDiffAt ℝ (l + r + 1)
        (fun t : ℝ ↦ (1 + t) ^ r * Real.log (1 + t)) x := by
      have h1 : ContDiffAt ℝ (l + r + 1) (fun t : ℝ ↦ 1 + t) x :=
        contDiffAt_const.add contDiffAt_id
      exact (h1.pow r).mul (h1.log (by linarith))
    have hsmul : iteratedDeriv (l + r + 1)
        (fun t : ℝ ↦ ((r + 1 : ℕ) : ℝ) * ((1 + t) ^ r * Real.log (1 + t))) x =
        ((r + 1 : ℕ) : ℝ) * iteratedDeriv (l + r + 1)
          (fun t : ℝ ↦ (1 + t) ^ r * Real.log (1 + t)) x :=
      iteratedDeriv_const_mul ((r + 1 : ℕ) : ℝ) hf_inner
    have hf1 : ContDiffAt ℝ (l + r + 1)
        (fun t : ℝ ↦ ((r + 1 : ℕ) : ℝ) * ((1 + t) ^ r * Real.log (1 + t))) x :=
      contDiffAt_const.mul hf_inner
    have hf2 : ContDiffAt ℝ (l + r + 1) (fun t : ℝ ↦ (1 + t) ^ r) x :=
      (contDiffAt_const.add contDiffAt_id).pow r
    change iteratedDeriv (l + r + 1)
        ((fun t : ℝ ↦ ((r + 1 : ℕ) : ℝ) * ((1 + t) ^ r * Real.log (1 + t))) +
         (fun t : ℝ ↦ (1 + t) ^ r)) x =
      (-1 : ℝ) ^ l * ((r + 1).factorial : ℝ) * (l.factorial : ℝ) / (1 + x) ^ (l + 1)
    rw [iteratedDeriv_add hf1 hf2, hsmul, hpoly_zero, add_zero, ih l, Nat.factorial_succ]
    push_cast; ring

private theorem iteratedDeriv_real_exp (n : ℕ) (y : ℝ) :
    iteratedDeriv n Real.exp y = Real.exp y := by
  induction n generalizing y with
  | zero => simp
  | @succ n ih => rw [iteratedDeriv_succ']; simpa [Real.deriv_exp] using ih y

/-- **Repaired error-function algebraic relation for HV methods (`eq:app_rev_err_hv`)**:
for any continuous stencil `(l, r, l', r')` of order `p = l + r + l' + r' ≥ 1` and
`S(z) = (1 + z)^r * log (1 + z)`,
`S(z)^2 + S(z) * ∑_{k = -l'}^{r'} β_k (1 + z)^{r - k} - ∑_{k = -l}^r Δα_k (1 + z)^{2r - k} =
  O(z^{p + 2})` as `z → 0`.
(Under `exp (-I * θ) = 1 + z`, `I * θ = -log (1 + z)`, so `S(z)^2 = -S(z) ∑ β_k (1 + z)^{r - k} +
∑ Δα_k (1 + z)^{2r - k} + O(z^{p + 2})`; see
`hv_error_algebraic_relation_sign_counterexample`.) -/
theorem hv_error_algebraic_relation {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) (hr1 : r ≤ r' + 1)
    (hp : 1 ≤ l + r + l' + r') :
    (fun z : ℝ ↦
      ((1 + z) ^ r * Real.log (1 + z)) ^ 2 +
      ((1 + z) ^ r * Real.log (1 + z)) *
        ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
          hvNodeWeight l r l' r' k * (1 + z) ^ ((r : ℤ) - k) -
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        hvCellDiffWeight l r l' r' k * (1 + z) ^ ((2 * r : ℤ) - k))
      =O[nhds (0 : ℝ)]
    (fun z : ℝ ↦ z ^ (l + r + l' + r' + 2)) := by
  set p : ℕ := l + r + l' + r'
  set C0 : ℝ := hvTruncErrConst l r l' r' * Real.exp ((max l r : ℕ) : ℝ) *
    (3 / 2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (p + 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C0, ?_⟩
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
    with z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · have hsum0 : ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hvCellDiffWeight l r l' r' k = 0 :=
      sum_hvCellDiffWeight_eq_zero l r l' r'
    simp [hsum0, p]
  · have hz1_pos : 0 < 1 + z := by linarith [hz.1]
    have hz1_ne : 1 + z ≠ 0 := hz1_pos.ne'
    have hz1_le : 1 + z ≤ 3 / 2 := by linarith [hz.2]
    set h : ℝ := -Real.log (1 + z)
    have hh_ne : h ≠ 0 := by
      intro hh0
      have hexp := congrArg Real.exp (neg_eq_zero.mp hh0)
      rw [Real.exp_log hz1_pos, Real.exp_zero] at hexp; exact hz0 (by linarith)
    have hlog_le1 : Real.log (1 + z) ≤ z := by simpa using Real.log_le_sub_one_of_pos hz1_pos
    have hlog_le2 : -Real.log (1 + z) ≤ 2 * |z| := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hz1_pos)
      rw [Real.log_inv] at hinv
      have hhalf : (1 / 2 : ℝ) ≤ 1 + z := by linarith [hz.1]
      have hinv_eq : (1 + z)⁻¹ - 1 = -z / (1 + z) := by field_simp [hz1_ne]; ring
      have hbound : (1 + z)⁻¹ - 1 ≤ 2 * |z| := by
        rw [hinv_eq]
        calc -z / (1 + z) ≤ |z| / (1 + z) := div_le_div_of_nonneg_right (neg_le_abs z) hz1_pos.le
          _ ≤ |z| / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg z) (by norm_num) hhalf
          _ = 2 * |z| := by ring
      linarith
    have hh_abs : |h| ≤ 2 * |z| := by
      rw [abs_neg, abs_le]; refine ⟨by linarith [neg_le_abs z], by linarith [le_abs_self z]⟩
    have hh_le1 : |h| ≤ 1 := by
      have habs_z : |z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      linarith
    have hK_bound :
        ∀ y ∈ Set.Icc ((0 : ℝ) - (max l r : ℝ) * |h|) ((0 : ℝ) + (max l r : ℝ) * |h|),
          ‖iteratedDeriv (p + 1) Real.exp y‖ ≤ Real.exp ((max l r : ℕ) : ℝ) := by
      intro y hy
      rw [iteratedDeriv_real_exp, Real.norm_of_nonneg (Real.exp_pos y).le, Real.exp_le_exp]
      have hm_nn : (0 : ℝ) ≤ (max l r : ℝ) := by positivity
      have hy_le : y ≤ (max l r : ℝ) * 1 := by
        linarith [hy.2, mul_le_mul_of_nonneg_left hh_le1 hm_nn]
      simpa using hy_le
    have htaylor := hvDDO_taylor_error_bound hl hl1 hr hr1 hp Real.contDiff_exp hh_ne hK_bound
    have hddo_sum := @hvDDO_eq_antideriv_sum l r l' r' Real.exp Real.exp Real.continuous_exp
      (fun y ↦ Real.hasDerivAt_exp y) h 0
    have hexp_h : Real.exp h = (1 + z)⁻¹ := by
      dsimp only [h]; rw [Real.exp_neg, Real.exp_log hz1_pos]
    have hexp_int : ∀ m : ℤ, Real.exp ((0 : ℝ) + (m : ℝ) * h) = (1 + z) ^ (-m) := fun m ↦ by
      rw [zero_add, mul_comm, Real.exp_mul, hexp_h, Real.rpow_intCast, inv_zpow', zpow_neg]
    have hddo_rew : hvDDO l r l' r' Real.exp h 0 =
        (1 / h ^ 2) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          hvCellDiffWeight l r l' r' k * (1 + z) ^ (-k) +
        (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
          hvNodeWeight l r l' r' k * (1 + z) ^ (-k) := by
      rw [hddo_sum]; congr 1
      · congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [hexp_int k]
      · congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [hexp_int k]
    rw [hddo_rew, Real.deriv_exp, Real.exp_zero] at htaylor
    have hscale_nonneg : 0 ≤ h ^ 2 * (1 + z) ^ (2 * r) := by positivity
    have hmul_bound := mul_le_mul_of_nonneg_left htaylor hscale_nonneg
    have hscale_lhs :
        h ^ 2 * (1 + z) ^ (2 * r) *
          ‖(1 / h ^ 2) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
              hvCellDiffWeight l r l' r' k * (1 + z) ^ (-k) +
            (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
              hvNodeWeight l r l' r' k * (1 + z) ^ (-k) - 1‖ =
        ‖((1 + z) ^ r * Real.log (1 + z)) ^ 2 +
          ((1 + z) ^ r * Real.log (1 + z)) *
            ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
              hvNodeWeight l r l' r' k * (1 + z) ^ ((r : ℤ) - k) -
          ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
            hvCellDiffWeight l r l' r' k * (1 + z) ^ ((2 * r : ℤ) - k)‖ := by
      rw [← Real.norm_of_nonneg hscale_nonneg, ← norm_mul, ← norm_neg]; congr 1
      have hsum1 :
          (1 + z) ^ (2 * r) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
            hvCellDiffWeight l r l' r' k * (1 + z) ^ (-k) =
          ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
            hvCellDiffWeight l r l' r' k * (1 + z) ^ ((2 * r : ℤ) - k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_left_comm, ← zpow_natCast (1 + z) (2 * r), ← zpow_add₀ hz1_ne,
          Nat.cast_mul, Nat.cast_ofNat, ← sub_eq_add_neg]
      have hsum2 :
          (1 + z) ^ r * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
            hvNodeWeight l r l' r' k * (1 + z) ^ (-k) =
          ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
            hvNodeWeight l r l' r' k * (1 + z) ^ ((r : ℤ) - k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_left_comm, ← zpow_natCast (1 + z) r, ← zpow_add₀ hz1_ne, ← sub_eq_add_neg]
      have hlog_neg : Real.log (1 + z) = -h := by simp [h]
      have hmul_lhs :
          h ^ 2 * (1 + z) ^ (2 * r) *
            ((1 / h ^ 2) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
                hvCellDiffWeight l r l' r' k * (1 + z) ^ (-k) +
              (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
                hvNodeWeight l r l' r' k * (1 + z) ^ (-k) - 1) =
          (1 + z) ^ (2 * r) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
              hvCellDiffWeight l r l' r' k * (1 + z) ^ (-k) +
            h * (1 + z) ^ r * ((1 + z) ^ r * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
              hvNodeWeight l r l' r' k * (1 + z) ^ (-k)) -
            h ^ 2 * (1 + z) ^ (2 * r) := by
        field_simp [hh_ne]; ring
      rw [hmul_lhs, hsum1, hsum2, hlog_neg]; ring
    rw [hscale_lhs] at hmul_bound
    have hpow_z : |h| ^ 2 * |h| ^ p ≤ (2 : ℝ) ^ (p + 2) * |z| ^ (p + 2) := by
      calc |h| ^ 2 * |h| ^ p = |h| ^ (p + 2) := by ring
        _ ≤ (2 * |z|) ^ (p + 2) := pow_le_pow_left₀ (abs_nonneg h) hh_abs (p + 2)
        _ = (2 : ℝ) ^ (p + 2) * |z| ^ (p + 2) := by ring
    have hpow_1z : (1 + z) ^ (2 * r) ≤ (3 / 2 : ℝ) ^ (2 * r) :=
      pow_le_pow_left₀ hz1_pos.le hz1_le (2 * r)
    have htrunc_nn : 0 ≤ hvTruncErrConst l r l' r' * Real.exp ((max l r : ℕ) : ℝ) := by
      rw [hvTruncErrConst_def]; positivity
    calc
      ‖((1 + z) ^ r * Real.log (1 + z)) ^ 2 +
          ((1 + z) ^ r * Real.log (1 + z)) *
            ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
              hvNodeWeight l r l' r' k * (1 + z) ^ ((r : ℤ) - k) -
          ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
            hvCellDiffWeight l r l' r' k * (1 + z) ^ ((2 * r : ℤ) - k)‖
          ≤ h ^ 2 * (1 + z) ^ (2 * r) *
              (hvTruncErrConst l r l' r' * Real.exp ((max l r : ℕ) : ℝ) * |h| ^ p) := hmul_bound
      _ = hvTruncErrConst l r l' r' * Real.exp ((max l r : ℕ) : ℝ) *
            (1 + z) ^ (2 * r) * (|h| ^ 2 * |h| ^ p) := by rw [sq_abs]; ring
      _ ≤ hvTruncErrConst l r l' r' * Real.exp ((max l r : ℕ) : ℝ) *
            (3 / 2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (p + 2) * |z| ^ (p + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_1z htrunc_nn) hpow_z (by positivity)
            (by positivity)
      _ = C0 * ‖z ^ (p + 2)‖ := by rw [Real.norm_eq_abs, abs_pow]; dsimp [C0, p]; ring

/-- Counterexample to the sign printed in Eq. (A.7) (`app_rev.tex`, line 120):
for the continuous third-order stencil `(l, r, l', r') = (2, 0, 1, 0)` (`p = 3`),
`[S(z)]^2 - S(z) ∑_{k=-1}^0 β_k (1 + z)^{-k} - ∑_{k=-2}^0 Δα_k (1 + z)^{-k} = -18 z + O(z^2)`,
which is not `O(z^5)` as `z → 0`. -/
theorem hv_error_algebraic_relation_sign_counterexample :
    IsContinuousStencil 2 0 1 0 ∧ 1 ≤ 2 + 0 + 1 + 0 ∧
    ¬ ((fun z : ℝ ↦
        ((1 + z) ^ 0 * Real.log (1 + z)) ^ 2 -
        ((1 + z) ^ 0 * Real.log (1 + z)) *
          ∑ k ∈ Finset.Icc (-(1 : ℤ)) 0,
            hvNodeWeight 2 0 1 0 k * (1 + z) ^ ((0 : ℤ) - k) -
        ∑ k ∈ Finset.Icc (-(2 : ℤ)) 0,
          hvCellDiffWeight 2 0 1 0 k * (1 + z) ^ ((2 * 0 : ℤ) - k))
        =O[nhds (0 : ℝ)]
      (fun z : ℝ ↦ z ^ (2 + 0 + 1 + 0 + 2))) := by
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, ?_⟩
  have hnw1 : hvNodeWeight 2 0 1 0 (-1) = 4 := by
    norm_num [hvNodeWeight_def, stencilBinomRatio_def]
  have hnw0 : hvNodeWeight 2 0 1 0 0 = 5 := by
    rw [hvNodeWeight_zero]
    norm_num [stencilHarmonicDiff_def, harmonic_succ]
  have hd2 : hvCellDiffWeight 2 0 1 0 (-2) = 1 / 2 := by
    rw [hvCellDiffWeight_def, hvCellDiffNonzero_def]
    norm_num [stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  have hd1 : hvCellDiffWeight 2 0 1 0 (-1) = 8 := by
    rw [hvCellDiffWeight_def, hvCellDiffNonzero_def]
    norm_num [stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  have hd0 : hvCellDiffWeight 2 0 1 0 0 = -17 / 2 := by
    have hsum := sum_hvCellDiffWeight_eq_zero 2 0 1 0
    have hIcc : Finset.Icc (-((2 : ℕ) : ℤ)) (0 : ℕ) = {-2, -1, 0} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hd2, hd1] at hsum
    linarith
  rw [Asymptotics.isBigO_iff]
  rintro ⟨C, hC⟩
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hC
  have hC_nn : 0 ≤ C := by
    by_contra! hC_neg
    set x1 : ℝ := min (1 / 4 : ℝ) (ε / 2)
    have hx1_pos : 0 < x1 := lt_min (by norm_num) (half_pos hε_pos)
    have hx1_lt : dist x1 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx1_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
    have h1 := @hε x1 hx1_lt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hx1_pos] at h1
    have hneg_rhs : C * x1 ^ (2 + 0 + 1 + 0 + 2) < 0 :=
      mul_neg_of_neg_of_pos hC_neg (pow_pos hx1_pos 5)
    linarith [abs_nonneg (((1 + x1) ^ 0 * Real.log (1 + x1)) ^ 2 -
      ((1 + x1) ^ 0 * Real.log (1 + x1)) *
        ∑ k ∈ Finset.Icc (-(1 : ℤ)) 0, hvNodeWeight 2 0 1 0 k * (1 + x1) ^ ((0 : ℤ) - k) -
      ∑ k ∈ Finset.Icc (-(2 : ℤ)) 0, hvCellDiffWeight 2 0 1 0 k * (1 + x1) ^ ((2 * 0 : ℤ) - k))]
  set z : ℝ := min (1 / 4 : ℝ) (min (ε / 2) (1 / (C + 1)))
  have hz_pos : 0 < z := lt_min (by norm_num) (lt_min (half_pos hε_pos) (by positivity))
  have hz_lt_eps : dist z 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε_pos))
  have hz_le_quarter : z ≤ 1 / 4 := min_le_left _ _
  have hz_le_invC : z ≤ 1 / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hz1_pos : 0 < 1 + z := by linarith
  have hz1_ne : 1 + z ≠ 0 := hz1_pos.ne'
  have hbound := @hε z hz_lt_eps
  have hIcc1 : Finset.Icc (-1 : ℤ) 0 = {-1, 0} := by decide
  have hIcc2 : Finset.Icc (-2 : ℤ) 0 = {-2, -1, 0} := by decide
  have hsum_node :
      ∑ k ∈ Finset.Icc (-(1 : ℤ)) 0, hvNodeWeight 2 0 1 0 k * (1 + z) ^ ((0 : ℤ) - k) =
      4 * (1 + z) + 5 := by
    rw [show (-(1 : ℤ)) = -1 by rfl, hIcc1, Finset.sum_insert (by decide), Finset.sum_singleton,
      hnw1, hnw0]
    simp
  have hsum_cell :
      ∑ k ∈ Finset.Icc (-(2 : ℤ)) 0, hvCellDiffWeight 2 0 1 0 k * (1 + z) ^ ((2 * 0 : ℤ) - k) =
      9 * z + 1 / 2 * z ^ 2 := by
    rw [show (-(2 : ℤ)) = -2 by rfl, hIcc2, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hd2, hd1, hd0]
    simp; ring
  have hlog_le : Real.log (1 + z) ≤ z := by simpa using Real.log_le_sub_one_of_pos hz1_pos
  have hlog_ge : 2 / 3 * z ≤ Real.log (1 + z) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hz1_pos
    have h1z_le : 1 + z ≤ 3 / 2 := by linarith
    have hdiv : 2 / 3 * z ≤ 1 - (1 + z)⁻¹ := by
      rw [show 1 - (1 + z)⁻¹ = z / (1 + z) by field_simp [hz1_ne]; ring]
      calc 2 / 3 * z = z / (3 / 2 : ℝ) := by ring
        _ ≤ z / (1 + z) := div_le_div_of_nonneg_left hz_pos.le hz1_pos h1z_le
    linarith
  have hlog_pos : 0 < Real.log (1 + z) := by linarith
  have hlog_sq_le : Real.log (1 + z) ^ 2 ≤ z ^ 2 := by nlinarith
  have hexpr_le :
      ((1 + z) ^ 0 * Real.log (1 + z)) ^ 2 -
        ((1 + z) ^ 0 * Real.log (1 + z)) *
          ∑ k ∈ Finset.Icc (-(1 : ℤ)) 0, hvNodeWeight 2 0 1 0 k * (1 + z) ^ ((0 : ℤ) - k) -
        ∑ k ∈ Finset.Icc (-(2 : ℤ)) 0,
          hvCellDiffWeight 2 0 1 0 k * (1 + z) ^ ((2 * 0 : ℤ) - k) ≤ -(14 * z) := by
    rw [hsum_node, hsum_cell, pow_zero, one_mul]; nlinarith
  have hnorm_ge : 14 * z ≤ ‖((1 + z) ^ 0 * Real.log (1 + z)) ^ 2 -
      ((1 + z) ^ 0 * Real.log (1 + z)) *
        ∑ k ∈ Finset.Icc (-(1 : ℤ)) 0, hvNodeWeight 2 0 1 0 k * (1 + z) ^ ((0 : ℤ) - k) -
      ∑ k ∈ Finset.Icc (-(2 : ℤ)) 0,
        hvCellDiffWeight 2 0 1 0 k * (1 + z) ^ ((2 * 0 : ℤ) - k)‖ := by
    rw [Real.norm_eq_abs]; exact le_trans (by linarith) (neg_le_abs _)
  have hCz4_le : C * z ^ 4 ≤ 1 := by
    have hz_le1 : z ≤ 1 := by linarith
    have hz4_le : z ^ 4 ≤ z := by
      calc z ^ 4 = z * z ^ 3 := by ring
        _ ≤ z * 1 ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos.le hz_le1 3) hz_pos.le
        _ = z := by ring
    calc C * z ^ 4 ≤ C * z := mul_le_mul_of_nonneg_left hz4_le hC_nn
      _ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hz_le_invC hC_nn
      _ ≤ (C + 1) * (1 / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 := mul_one_div_cancel (by linarith)
  have hrhs_le : C * ‖z ^ (2 + 0 + 1 + 0 + 2)‖ ≤ z := by
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hz_pos]
    calc C * z ^ (2 + 0 + 1 + 0 + 2) = (C * z ^ 4) * z := by ring
      _ ≤ 1 * z := mul_le_mul_of_nonneg_right hCz4_le hz_pos.le
      _ = z := one_mul z
  linarith

end IntegralErrorFunctions

end Papers.arxiv_2505_05792
