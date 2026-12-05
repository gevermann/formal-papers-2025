module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjian Yuan, "On Gegenbauer polynomials and
   Wronskian determinants of trigonometric functions", arXiv:2501.11092,
   https://arxiv.org/abs/2501.11092 (DOI: 10.1080/10652469.2026.2620429). Original paper
   copyright (c) 2025 Minjian Yuan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2501_11092.Defs
public import Papers.arxiv_2501_11092.DarbouxTheory
public import Papers.arxiv_2501_11092.SpectralEigenbasis

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Darboux–Crum Proof of the Trigonometric Wronskian Formula

Formalization of the Darboux–Crum derivation in Section 3 (lines 451–515) of Minjian Yuan,
*On Gegenbauer polynomials and Wronskian determinants of trigonometric functions*
(`arXiv:2501.11092`), proving the closed-form Gegenbauer evaluation
$W_n^{(k)}(x) = \pm \widetilde{W}_n^{(k)}(x)$ up to sign via iterated Darboux transformations of
the Dirichlet free-particle operator on $(0, 1)$, Proposition 3's $L^2((0, 1))$ norm recursion,
and concrete counterexamples resolving the two missing/extraneous $\pi$-power factors in the
source displays.

## Main declarations

* `Papers.arxiv_2501_11092.crumSineSeed`, `Papers.arxiv_2501_11092.crumSineSeeds`,
  `Papers.arxiv_2501_11092.halfSchrodingerOp_zero_crumSineSeed`,
  `Papers.arxiv_2501_11092.analyticWronskian_crumSineSeeds`,
  `Papers.arxiv_2501_11092.analyticWronskian_crumSineSeeds_ne_zero`,
  `Papers.arxiv_2501_11092.crumHalfPotential_zero_crumSineSeeds`: the Dirichlet sine seed family
  $h_k(x) = \sin((k + 1)\pi x)$, nonvanishing of its prefix Wronskians on $(0, 1)$, and its
  Darboux–Crum potential $\mu_n \csc^2(\pi x)$ with $\mu_n = \frac{1}{2} n(n - 1)\pi^2$.
* `Papers.arxiv_2501_11092.crumSineEigenfun`,
  `Papers.arxiv_2501_11092.crumSineEigenfun_eq_pi_pow_mul_div`,
  `Papers.arxiv_2501_11092.eqn_g_unscaled_counterexample`: the Crum-transformed sine
  eigenfunctions $g_k^{(m)}(x)$, their corrected relation to
  $W_{n}^{(k)}(\pi x)/W_{n-1}^{(0)}(\pi x)$ with factor $\pi^{n-1}$, and a counterexample to the
  unscaled display.
* `Papers.arxiv_2501_11092.cscOperator_crumSineEigenfun`,
  `Papers.arxiv_2501_11092.exists_const_crumSineEigenfun_eq_mul_spectralEigenfun`: eigenvalue
  equation for $g_k^{(n-1)}$ under $\mathcal{L}_{\mu_n}$ and proportionality
  $g_k^{(n-1)}(x) = C f_k^{(\mu_n)}(x)$ on $(0, 1)$.
* `Papers.arxiv_2501_11092.darbouxOp_crumSineEigenfun`,
  `Papers.arxiv_2501_11092.integral_crumSineEigenfun_sq_succ`,
  `Papers.arxiv_2501_11092.integral_crumSineEigenfun_sq`,
  `Papers.arxiv_2501_11092.crumSineEigenfun_const_eq_pm_pi_pow`: stepwise Darboux shift,
  Proposition 3 $L^2((0, 1))$ norm recurrence, closed-form norm of $g_k^{(n-1)}$, and
  determination $C = \pm \pi^{n-1}$.
* `Papers.arxiv_2501_11092.trigWronskian_eq_pm_tilde`,
  `Papers.arxiv_2501_11092.darboux_final_pi_power_counterexample`: global identity
  $W_n^{(k)}(x) = \varepsilon \widetilde{W}_n^{(k)}(x)$ for a constant sign
  $\varepsilon \in \{1, -1\}$ across all $x \in \mathbb{R}$, together with a counterexample to the
  extraneous $\pi^{n(n-1)/2}$ factor in the final display.

## Source correspondence

* `Wronskian_Determinant.tex` (`arXiv:2501.11092`, Section 3):
  * Sine seed family and potential $\mu_n = \frac{1}{2} n(n - 1)\pi^2$ (`\eqref{eqn:mu}`):
    `crumSineSeed`, `crumSineSeeds`, `halfSchrodingerOp_zero_crumSineSeed`,
    `analyticWronskian_crumSineSeeds`, `analyticWronskian_crumSineSeeds_ne_zero`,
    `crumHalfPotential_zero_crumSineSeeds`.
  * Crum eigenfunctions $g_k^{(n-1)}$ (`\eqref{eqn:g}`): `crumSineEigenfun`,
    `crumSineEigenfun_eq_pi_pow_mul_div`, `eqn_g_unscaled_counterexample`.
  * Proportionality $g_k^{(n-1)} = C f_k^{(\mu_n)}$ (`\eqref{eqn:fg}`):
    `cscOperator_crumSineEigenfun`, `exists_const_crumSineEigenfun_eq_mul_spectralEigenfun`.
  * Proposition 3 norm recursion and $C = \pm \pi^{n-1}$: `darbouxOp_crumSineEigenfun`,
    `integral_crumSineEigenfun_sq_succ`, `integral_crumSineEigenfun_sq`,
    `crumSineEigenfun_const_eq_pm_pi_pow`.
  * Up-to-sign evaluation of $W_n^{(k)}(x)$: `trigWronskian_eq_pm_tilde`,
    `darboux_final_pi_power_counterexample`.

## Formalization Notes

1. In `\eqref{eqn:g}`, differentiating $\sin(j\pi x)$ with respect to $x$ produces a factor of
   $\pi^{n-1}$ omitted from $W_n^k(\pi x) / W_{n-1}^0(\pi x)$; this is witnessed by
   `Papers.arxiv_2501_11092.eqn_g_unscaled_counterexample` and repaired in
   `Papers.arxiv_2501_11092.crumSineEigenfun_eq_pi_pow_mul_div`.
2. In the final display of Section 3, combining $g_k^{(n-1)}(x) = \pm \pi^{n-1} f_k^{(\mu_n)}(x)$
   with $W_n^{(k)}(\pi x) = \pi^{-(n-1)} W_{n-1}^{(0)}(\pi x) g_k^{(n-1)}(x)$ cancels
   $\pi^{n-1}$ completely; the source instead inserts an extraneous factor $\pi^{n(n-1)/2}$,
   refuted by `Papers.arxiv_2501_11092.darboux_final_pi_power_counterexample` and proved in
   repaired form in `Papers.arxiv_2501_11092.trigWronskian_eq_pm_tilde`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Polynomial Topology

namespace Papers.arxiv_2501_11092

/-! ### 1. Sine Seed Family and Crum Potential -/

/-- The `m`-th Dirichlet sine eigenfunction `h_m(x) = sin((m + 1) π x)` on `ℝ` (`m ≥ 0`). -/
@[expose] noncomputable def crumSineSeed (m : ℕ) (x : ℝ) : ℝ :=
  Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x)

/-- Definitional formula for `Papers.arxiv_2501_11092.crumSineSeed`. -/
theorem crumSineSeed_def (m : ℕ) :
    crumSineSeed m = fun x ↦ Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x) := rfl

@[simp, grind =]
theorem crumSineSeed_apply (m : ℕ) (x : ℝ) :
    crumSineSeed m x = Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x) := rfl

/-- The `m`-tuple of Dirichlet sine seeds `(sin(π x), sin(2 π x), ..., sin(m π x))`. -/
@[expose] noncomputable def crumSineSeeds (m : ℕ) : Fin m → ℝ → ℝ :=
  fun i ↦ crumSineSeed i.val

/-- Definitional formula for `Papers.arxiv_2501_11092.crumSineSeeds`. -/
theorem crumSineSeeds_def (m : ℕ) :
    crumSineSeeds m = fun i ↦ crumSineSeed i.val := rfl

@[simp, grind =]
theorem crumSineSeeds_apply (m : ℕ) (i : Fin m) (x : ℝ) :
    crumSineSeeds m i x = crumSineSeed i.val x := rfl

private lemma contDiff_crumSineSeed (m : ℕ) : ContDiff ℝ ∞ (crumSineSeed m) := by
  rw [crumSineSeed_def]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_crumSineSeed (m : ℕ) (x : ℝ) :
    HasDerivAt (crumSineSeed m)
      (((m + 1 : ℕ) : ℝ) * Real.pi * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x)) x := by
  have hfn : crumSineSeed m = fun t ↦ Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi) * t) := rfl
  rw [hfn]
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin ((((m + 1 : ℕ) : ℝ) * Real.pi) * x)).comp x
      ((hasDerivAt_id x).const_mul (((m + 1 : ℕ) : ℝ) * Real.pi))

/-- Eigenvalue equation `(1 / 2) h_m''(x) = -(1 / 2) π^2 (m + 1)^2 h_m(x)` for `crumSineSeed m`. -/
theorem halfSchrodingerOp_zero_crumSineSeed (m : ℕ) (x : ℝ) :
    halfSchrodingerOp 0 (crumSineSeed m) x =
      -((1 / 2 : ℝ) * Real.pi ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2)) * crumSineSeed m x := by
  let w : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi
  have hd1 : deriv (crumSineSeed m) = fun t ↦ w * Real.cos (w * t) :=
    funext fun t ↦ (hasDerivAt_crumSineSeed m t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ w * Real.cos (w * t)) (-w ^ 2 * Real.sin (w * x)) x := by
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (w * t)) (-Real.sin (w * x) * w) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (w * x)).comp x ((hasDerivAt_id x).const_mul w)
    exact (hc.const_mul w).congr_deriv (by ring)
  rw [halfSchrodingerOp_apply, hd1, hd2.deriv, crumSineSeed_apply]
  change (1 / 2 : ℝ) * (-w ^ 2 * Real.sin (w * x)) - 0 * Real.sin (w * x) =
    -((1 / 2 : ℝ) * Real.pi ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2)) * Real.sin (w * x)
  dsimp only [w]
  ring

/-- Scaling relation `W(crumSineSeeds m)(x) = π^{m(m - 1)/2} W_m^{(0)}(π x)`. -/
theorem analyticWronskian_crumSineSeeds (m : ℕ) (x : ℝ) :
    ODE.analyticWronskian (crumSineSeeds m) x =
      Real.pi ^ (m * (m - 1) / 2) * trigWronskian m 0 (Real.pi * x) := by
  have heq : crumSineSeeds m = fun i t ↦ trigWronskianFamily m 0 i (Real.pi * t) := by
    ext i t
    rw [crumSineSeeds_apply, crumSineSeed_apply, trigWronskianFamily_zero_k]
    ring_nf
  have hcomp := ODE.analyticWronskian_comp (m := m) (η := fun t : ℝ ↦ Real.pi * t)
    (f := trigWronskianFamily m 0) (x := x)
    (contDiffAt_const.mul contDiffAt_id)
    (fun j ↦ ((contDiff_trigWronskianFamily m 0 j).contDiffAt).of_le (by simp))
  have hderiv : deriv (fun t : ℝ ↦ Real.pi * t) x = Real.pi := by simp
  rw [heq, hcomp, hderiv, trigWronskian_def]

private lemma sin_pi_mul_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
    (by nlinarith [Real.pi_pos, hx.2])

private lemma barnesG_nat_add_one_pos (m : ℕ) :
    0 < Real.barnesG ((m : ℝ) + 1) := by
  rw [barnesG_add_one_eq_prod_factorial]
  exact Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr j.factorial_pos

/-- Nonvanishing of `W(crumSineSeeds m)(x)` on `(0, 1)` for every `m : ℕ`. -/
theorem analyticWronskian_crumSineSeeds_ne_zero (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ODE.analyticWronskian (crumSineSeeds m) x ≠ 0 := by
  rcases m with _ | r
  · simp
  · rw [analyticWronskian_crumSineSeeds, trigWronskian_zero_k (by omega : 1 ≤ r + 1)]
    exact mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (sin_pi_mul_pos hx).ne')) (barnesG_nat_add_one_pos (r + 1)).ne')

private lemma deriv_deriv_log_sin_pi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (fun t : ℝ ↦ Real.log (Real.sin (Real.pi * t)))) x =
      -Real.pi ^ 2 * (Real.sin (Real.pi * x))⁻¹ ^ 2 := by
  have hev : deriv (fun t : ℝ ↦ Real.log (Real.sin (Real.pi * t))) =ᶠ[𝓝 x]
      fun t ↦ Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have hs : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u))
        (Real.pi * Real.cos (Real.pi * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
    exact (hs.log (sin_pi_mul_pos ht).ne').deriv
  have hd_num : HasDerivAt (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t))
      (Real.pi * (-Real.sin (Real.pi * x) * Real.pi)) x := by
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    exact hc.const_mul Real.pi
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.pi * Real.cos (Real.pi * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
  have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := (sin_pi_mul_pos hx).ne'
  rw [hev.deriv_eq, (hd_num.fun_div hd_den hsin_ne).deriv]
  have htrig : Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (Real.pi * x)
  calc
    (Real.pi * (-Real.sin (Real.pi * x) * Real.pi) * Real.sin (Real.pi * x) -
        Real.pi * Real.cos (Real.pi * x) * (Real.pi * Real.cos (Real.pi * x))) /
        Real.sin (Real.pi * x) ^ 2
      = -Real.pi ^ 2 * (Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2) /
          Real.sin (Real.pi * x) ^ 2 := by ring
    _ = -Real.pi ^ 2 * 1 / Real.sin (Real.pi * x) ^ 2 := by rw [htrig]
    _ = -Real.pi ^ 2 * (Real.sin (Real.pi * x))⁻¹ ^ 2 := by field_simp [hsin_ne]

/-- **Quantized Darboux–Crum potential (`\eqref{eqn:mu}`)**: for `1 ≤ n` and `x ∈ (0, 1)`,
`crumHalfPotential 0 (crumSineSeeds (n - 1)) x = cscPotential ((1 / 2) * n * (n - 1) * π^2) x`. -/
theorem crumHalfPotential_zero_crumSineSeeds {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    crumHalfPotential 0 (crumSineSeeds (n - 1)) x =
      cscPotential ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2) x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases r with _ | m
  · simp [cscPotential_apply]
  · let p : ℕ := m + 1
    let C : ℝ := Real.pi ^ (p * (p - 1) / 2) * (-2 : ℝ) ^ (p * (p - 1) / 2) *
      Real.barnesG ((p : ℝ) + 1)
    have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero)
      (pow_ne_zero _ (by norm_num))) (barnesG_nat_add_one_pos p).ne'
    have hev : (fun t : ℝ ↦ Real.log (ODE.analyticWronskian (crumSineSeeds p) t)) =ᶠ[𝓝 x]
        fun t ↦ Real.log |C| +
          ((p * (p + 1) / 2 : ℕ) : ℝ) * Real.log (Real.sin (Real.pi * t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have hs : 0 < Real.sin (Real.pi * t) := sin_pi_mul_pos ht
      have hW : ODE.analyticWronskian (crumSineSeeds p) t =
          C * (Real.sin (Real.pi * t)) ^ (p * (p + 1) / 2) := by
        rw [analyticWronskian_crumSineSeeds, trigWronskian_zero_k (by omega : 1 ≤ p)]
        dsimp only [C]; ring
      rw [hW, ← Real.log_abs, abs_mul, abs_pow, abs_of_pos hs,
        Real.log_mul (abs_ne_zero.mpr hC) (pow_ne_zero _ hs.ne'), Real.log_pow]
    have hd1 : deriv (fun t : ℝ ↦ Real.log (ODE.analyticWronskian (crumSineSeeds p) t)) =ᶠ[𝓝 x]
        fun t ↦ ((p * (p + 1) / 2 : ℕ) : ℝ) *
          deriv (fun u : ℝ ↦ Real.log (Real.sin (Real.pi * u))) t := by
      filter_upwards [hev.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq, deriv_const_add, deriv_const_mul_field]
    have hd2 : deriv (deriv (fun t : ℝ ↦ Real.log (ODE.analyticWronskian (crumSineSeeds p) t))) x =
        ((p * (p + 1) / 2 : ℕ) : ℝ) * (-Real.pi ^ 2 * (Real.sin (Real.pi * x))⁻¹ ^ 2) := by
      rw [hd1.deriv_eq, deriv_const_mul_field, deriv_deriv_log_sin_pi hx]
    have hdiv : ((p * (p + 1) / 2 : ℕ) : ℝ) = (1 / 2 : ℝ) * ((p + 1 : ℕ) : ℝ) * (p : ℝ) := by
      have hcast : ((p * (p + 1) / 2 : ℕ) : ℝ) * 2 = ((p * (p + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (Even.two_dvd (Nat.even_mul_succ_self p))
      push_cast at hcast ⊢; linarith
    rw [crumHalfPotential_def, Pi.zero_apply, zero_sub,
      show m + 1 + 1 - 1 = p from rfl, hd2, hdiv, cscPotential_apply]
    dsimp only [p]; push_cast; ring

/-! ### 2. Crum-Transformed Sine Eigenfunctions and Erratum #2 -/

/-- The `k`-th Crum-transformed sine eigenfunction
`g_k^{(m)}(x) = crumTransform (crumSineSeeds m) (crumSineSeed (m + k)) x`. -/
@[expose] noncomputable def crumSineEigenfun (m k : ℕ) (x : ℝ) : ℝ :=
  ODE.crumTransform (crumSineSeeds m) (crumSineSeed (m + k)) x

/-- Definitional formula for `Papers.arxiv_2501_11092.crumSineEigenfun`. -/
theorem crumSineEigenfun_def (m k : ℕ) :
    crumSineEigenfun m k =
      fun x ↦ ODE.crumTransform (crumSineSeeds m) (crumSineSeed (m + k)) x := rfl

@[simp, grind =]
theorem crumSineEigenfun_apply (m k : ℕ) (x : ℝ) :
    crumSineEigenfun m k x =
      ODE.crumTransform (crumSineSeeds m) (crumSineSeed (m + k)) x := rfl

private lemma analyticWronskian_snoc_crumSineSeeds (m k : ℕ) (x : ℝ) :
    ODE.analyticWronskian (Fin.snoc (crumSineSeeds m) (crumSineSeed (m + k))) x =
      Real.pi ^ ((m + 1) * m / 2) * trigWronskian (m + 1) k (Real.pi * x) := by
  have hsnoc : Fin.snoc (crumSineSeeds m) (crumSineSeed (m + k)) =
      fun j t ↦ trigWronskianFamily (m + 1) k j (Real.pi * t) := by
    rw [trigWronskianFamily_succ_eq_snoc]
    ext j t
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last, crumSineSeed_apply]; congr 1; push_cast; ring
    · intro i; simp only [Fin.snoc_castSucc, crumSineSeeds_apply, crumSineSeed_apply]; ring_nf
  have hcomp := ODE.analyticWronskian_comp (m := m + 1) (η := fun t : ℝ ↦ Real.pi * t)
    (f := trigWronskianFamily (m + 1) k) (x := x)
    (contDiffAt_const.mul contDiffAt_id)
    (fun j ↦ ((contDiff_trigWronskianFamily (m + 1) k j).contDiffAt).of_le (by simp))
  have hderiv : deriv (fun t : ℝ ↦ Real.pi * t) x = Real.pi := by simp
  rw [hsnoc, hcomp, hderiv, trigWronskian_def]
  simp only [Nat.add_sub_cancel]

/-- **Repaired `\eqref{eqn:g}`**: for `1 ≤ n`, `k : ℕ`, and `x ∈ (0, 1)`,
`g_k^{(n - 1)}(x) = π^{n - 1} * (W_n^{(k)}(π x) / W_{n - 1}^{(0)}(π x))`. -/
theorem crumSineEigenfun_eq_pi_pow_mul_div {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    crumSineEigenfun (n - 1) k x =
      Real.pi ^ (n - 1) *
        (trigWronskian n k (Real.pi * x) / trigWronskian (n - 1) 0 (Real.pi * x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hW_ne : trigWronskian m 0 (Real.pi * x) ≠ 0 := by
    have h0 := analyticWronskian_crumSineSeeds_ne_zero m hx
    rw [analyticWronskian_crumSineSeeds] at h0
    exact right_ne_zero_of_mul h0
  have hexp : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
    have h : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with | zero => simp | succ r => simp; ring
    rw [h, Nat.add_mul_div_left _ _ two_pos]
  rw [crumSineEigenfun_apply, ODE.crumTransform_def, analyticWronskian_snoc_crumSineSeeds,
    analyticWronskian_crumSineSeeds, hexp, pow_add]
  have hpi_ne : Real.pi ^ (m * (m - 1) / 2) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp [hpi_ne, hW_ne]

/-- Counterexample to the unscaled display `\eqref{eqn:g}` (`n = 2`, `k = 0`, `x = 1 / 4`), which
omits the factor `π^{n - 1}` on the right-hand side. -/
theorem eqn_g_unscaled_counterexample :
    crumSineEigenfun (2 - 1) 0 (1 / 4) ≠
      trigWronskian 2 0 (Real.pi * (1 / 4)) / trigWronskian (2 - 1) 0 (Real.pi * (1 / 4)) := by
  have hx : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := crumSineEigenfun_eq_pi_pow_mul_div (by norm_num : 1 ≤ 2) 0 hx
  simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h1 ⊢
  rw [h1]
  have hW2 : trigWronskian 2 0 (Real.pi * (1 / 4)) ≠ 0 := by
    rw [trigWronskian_zero_k (by norm_num : 1 ≤ 2)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (sin_pi_mul_pos hx).ne')) (barnesG_nat_add_one_pos 2).ne'
  have hW1 : trigWronskian 1 0 (Real.pi * (1 / 4)) ≠ 0 := by
    rw [trigWronskian_one_left]; simpa using (sin_pi_mul_pos hx).ne'
  have hdiv : trigWronskian 2 0 (Real.pi * (1 / 4)) / trigWronskian 1 0 (Real.pi * (1 / 4)) ≠ 0 :=
    div_ne_zero hW2 hW1
  intro heq
  have hpi1 : Real.pi = 1 := mul_right_cancel₀ hdiv (heq.trans (one_mul _).symm)
  linarith [Real.two_le_pi]

/-! ### 3. Stepwise Darboux Shift, Eigenvalue Equation, and Proportionality -/

/-- **Stepwise Darboux shift on `crumSineEigenfun`**: for `m : ℕ`, `1 ≤ k`, and `x ∈ (0, 1)`,
`D_{g_0^{(m)}} g_k^{(m)}(x) = g_{k - 1}^{(m + 1)}(x)`. -/
theorem darbouxOp_crumSineEigenfun (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    darbouxOp (crumSineEigenfun m 0) (crumSineEigenfun m k) x =
      crumSineEigenfun (m + 1) (k - 1) x := by
  have hsnoc : Fin.snoc (crumSineSeeds m) (crumSineSeed m) = crumSineSeeds (m + 1) := by
    ext i t
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  have hidx : m + k = (m + 1) + (k - 1) := by omega
  have hstep := darbouxOp_crumTransform_eq_crumTransform_snoc
    (h := crumSineSeeds m) (h_m := crumSineSeed m) (ψ := crumSineSeed (m + k))
    (fun i ↦ (contDiff_crumSineSeed i.val).contDiffAt.of_le (by simp))
    ((contDiff_crumSineSeed m).contDiffAt.of_le (by simp))
    ((contDiff_crumSineSeed (m + k)).contDiffAt.of_le (by simp))
    (analyticWronskian_crumSineSeeds_ne_zero m hx)
    (by rw [hsnoc]; exact analyticWronskian_crumSineSeeds_ne_zero (m + 1) hx)
  change darbouxOp (fun t ↦ ODE.crumTransform (crumSineSeeds m) (crumSineSeed (m + 0)) t)
      (fun t ↦ ODE.crumTransform (crumSineSeeds m) (crumSineSeed (m + k)) t) x =
    ODE.crumTransform (crumSineSeeds (m + 1)) (crumSineSeed (m + 1 + (k - 1))) x
  rw [add_zero, ← hidx, ← hsnoc]
  exact hstep

/-- **Eigenvalue equation for `g_k^{(n - 1)}`**: for `1 ≤ n`, `k : ℕ`, and `x ∈ (0, 1)`,
`L_{μ_n} g_k^{(n - 1)}(x) = -(1 / 2) π^2 (n + k)^2 g_k^{(n - 1)}(x)`. -/
theorem cscOperator_crumSineEigenfun {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    cscOperator ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2)
        (crumSineEigenfun (n - 1) k) x =
      -(1 / 2 : ℝ) * Real.pi ^ 2 * (((n + k : ℕ) : ℝ) ^ 2) *
        crumSineEigenfun (n - 1) k x := by
  have hpot_ev : cscPotential ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2) =ᶠ[𝓝 x]
      crumHalfPotential 0 (crumSineSeeds (n - 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (crumHalfPotential_zero_crumSineSeeds hn ht).symm
  have hcrum := halfSchrodingerOp_crumTransform (n := n - 1) (c := 0)
    (h := crumSineSeeds (n - 1))
    (lamh := fun i : Fin (n - 1) ↦ -((1 / 2 : ℝ) * Real.pi ^ 2 * (((i.val + 1 : ℕ) : ℝ) ^ 2)))
    (ψ := crumSineSeed (n - 1 + k))
    (κ := -((1 / 2 : ℝ) * Real.pi ^ 2 * (((n - 1 + k + 1 : ℕ) : ℝ) ^ 2)))
    (fun i ↦ (contDiff_crumSineSeed i.val).contDiffAt.of_le (by simp))
    ((contDiff_crumSineSeed (n - 1 + k)).contDiffAt.of_le (by simp))
    (fun i ↦ Filter.Eventually.of_forall fun t ↦ halfSchrodingerOp_zero_crumSineSeed i.val t)
    (Filter.Eventually.of_forall fun t ↦ halfSchrodingerOp_zero_crumSineSeed (n - 1 + k) t)
    (fun r hr ↦ analyticWronskian_crumSineSeeds_ne_zero r hx)
  have hidx : n - 1 + k + 1 = n + k := by omega
  change halfSchrodingerOp (cscPotential ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2))
      (fun t ↦ ODE.crumTransform (crumSineSeeds (n - 1)) (crumSineSeed (n - 1 + k)) t) x =
    -(1 / 2 : ℝ) * Real.pi ^ 2 * (((n + k : ℕ) : ℝ) ^ 2) *
      ODE.crumTransform (crumSineSeeds (n - 1)) (crumSineSeed (n - 1 + k)) x
  rw [halfSchrodingerOp_congr hpot_ev.eq_of_nhds EventuallyEq.rfl, hcrum, hidx]
  ring

private lemma contDiffOn_crumSineEigenfun (m k : ℕ) :
    ContDiffOn ℝ 2 (crumSineEigenfun m k) (Ioo 0 1) := by
  intro x hx
  have hfn : crumSineEigenfun m k =
      fun t ↦ ODE.analyticWronskian (Fin.snoc (crumSineSeeds m) (crumSineSeed (m + k))) t /
        ODE.analyticWronskian (crumSineSeeds m) t := by
    ext t; exact ODE.crumTransform_def _ _ t
  rw [hfn]
  have hnum : ContDiffAt ℝ 2
      (ODE.analyticWronskian (Fin.snoc (crumSineSeeds m) (crumSineSeed (m + k)))) x :=
    ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦ by
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last]
        exact ((contDiff_crumSineSeed (m + k)).of_le (by simp : ((2 + m : ℕ) : ℕ∞ω) ≤ ∞)).contDiffAt
      · intro i
        rw [Fin.snoc_castSucc]
        exact ((contDiff_crumSineSeed i.val).of_le (by simp : ((2 + m : ℕ) : ℕ∞ω) ≤ ∞)).contDiffAt
  have hden : ContDiffAt ℝ 2 (ODE.analyticWronskian (crumSineSeeds m)) x :=
    ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦
      ((contDiff_crumSineSeed _).of_le (by simp : ((2 + (m - 1) : ℕ) : ℕ∞ω) ≤ ∞)).contDiffAt
  exact (hnum.div hden (analyticWronskian_crumSineSeeds_ne_zero m hx)).contDiffWithinAt

private lemma crumSineEigenfun_zero_right_eq (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    crumSineEigenfun m 0 x =
      (-2 * Real.pi) ^ m * (m.factorial : ℝ) * (Real.sin (Real.pi * x)) ^ (m + 1) := by
  have h1 := crumSineEigenfun_eq_pi_pow_mul_div (by omega : 1 ≤ m + 1) 0 hx
  simp only [Nat.add_sub_cancel] at h1
  rw [h1]
  rcases m with _ | r
  · simp
  · rw [trigWronskian_zero_k (by omega : 1 ≤ r + 2), trigWronskian_zero_k (by omega : 1 ≤ r + 1)]
    have hexp1 : (r + 2) * (r + 2 - 1) / 2 = (r + 1) * (r + 1 - 1) / 2 + (r + 1) := by
      have h : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
      rw [show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega, h,
        Nat.add_mul_div_left _ _ two_pos]
    have hexp2 : (r + 2) * (r + 2 + 1) / 2 = (r + 1) * (r + 1 + 1) / 2 + (r + 2) := by
      have h : (r + 2) * (r + 3) = (r + 1) * (r + 2) + 2 * (r + 2) := by ring
      rw [show r + 2 + 1 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega, h,
        Nat.add_mul_div_left _ _ two_pos]
    have hG : Real.barnesG (((r + 2 : ℕ) : ℝ) + 1) =
        ((r + 1).factorial : ℝ) * Real.barnesG (((r + 1 : ℕ) : ℝ) + 1) := by
      have hne : ((r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      rw [show ((r + 2 : ℕ) : ℝ) + 1 = (((r + 1 : ℕ) : ℝ) + 1) + 1 by push_cast; ring,
        Real.barnesG_add_one hne, Real.Gamma_nat_eq_factorial (r + 1)]
    rw [hexp1, hexp2, pow_add (-2 : ℝ), pow_add (Real.sin (Real.pi * x)), hG]
    have hG_ne : Real.barnesG (((r + 1 : ℕ) : ℝ) + 1) ≠ 0 := (barnesG_nat_add_one_pos (r + 1)).ne'
    have h2_ne : (-2 : ℝ) ^ ((r + 1) * (r + 1 - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hs_pow : (Real.sin (Real.pi * x)) ^ ((r + 1) * (r + 1 + 1) / 2) ≠ 0 :=
      pow_ne_zero _ (sin_pi_mul_pos hx).ne'
    field_simp [hG_ne, h2_ne, hs_pow]
    have hmul_neg2 : Real.pi ^ (r + 1) * (-2 : ℝ) ^ (r + 1) = (-(2 * Real.pi)) ^ (r + 1) := by
      rw [← mul_pow]; congr 1; ring
    linear_combination Real.sin (Real.pi * x) ^ (r + 2) * hmul_neg2

private noncomputable def crumSinePoly : ℕ → ℕ → ℝ[X]
  | 0, k => Polynomial.Chebyshev.U ℝ (k : ℤ)
  | m + 1, k => Polynomial.C (-Real.pi) * (crumSinePoly m (k + 1)).derivative

private lemma crumSineEigenfun_eq_sin_pow_mul_poly :
    ∀ (m k : ℕ) {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 →
      crumSineEigenfun m k x =
        (Real.sin (Real.pi * x)) ^ (m + 1) * (crumSinePoly m k).eval (Real.cos (Real.pi * x))
  | 0, k, x, _ => by
    rw [crumSineEigenfun_apply, ODE.crumTransform_zero, crumSineSeed_apply, crumSinePoly,
      zero_add, pow_one,
      show ((k + 1 : ℕ) : ℝ) * Real.pi * x = ((k + 1 : ℕ) : ℝ) * (Real.pi * x) by ring,
      sin_succ_mul_eq_sin_mul_eval_chebyshevU]
  | m + 1, k, x, hx => by
    let c₀ : ℝ := (-2 * Real.pi) ^ m * (m.factorial : ℝ)
    have hc₀ : c₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by
      have := Real.pi_ne_zero; positivity)) (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    have hg0_cd : DifferentiableAt ℝ (crumSineEigenfun m 0) x :=
      ((contDiffOn_crumSineEigenfun m 0).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
        (by simp)
    have hgk_cd : DifferentiableAt ℝ (crumSineEigenfun m (k + 1)) x :=
      ((contDiffOn_crumSineEigenfun m (k + 1)).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
        (by simp)
    have hg0_ne : crumSineEigenfun m 0 x ≠ 0 := by
      rw [crumSineEigenfun_zero_right_eq m hx]
      exact mul_ne_zero hc₀ (pow_ne_zero _ (sin_pi_mul_pos hx).ne')
    have hquot_ev : (fun t ↦ crumSineEigenfun m (k + 1) t / crumSineEigenfun m 0 t) =ᶠ[𝓝 x]
        fun t ↦ c₀⁻¹ * (crumSinePoly m (k + 1)).eval (Real.cos (Real.pi * t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [crumSineEigenfun_eq_sin_pow_mul_poly m (k + 1) ht, crumSineEigenfun_zero_right_eq m ht]
      have hs_ne : (Real.sin (Real.pi * t)) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sin_pi_mul_pos ht).ne'
      dsimp only [c₀]; field_simp [hc₀, hs_ne]
    have hd_poly : HasDerivAt
        (fun t ↦ c₀⁻¹ * (crumSinePoly m (k + 1)).eval (Real.cos (Real.pi * t)))
        (c₀⁻¹ * ((crumSinePoly m (k + 1)).derivative.eval (Real.cos (Real.pi * x)) *
          (-Real.pi * Real.sin (Real.pi * x)))) x := by
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
          (-Real.pi * Real.sin (Real.pi * x)) x := by
        simpa [Function.comp_def, mul_comm, neg_mul] using
          (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
      exact ((crumSinePoly m (k + 1)).hasDerivAt (Real.cos (Real.pi * x)) |>.comp x hcos).const_mul
        c₀⁻¹
    have hstep := darbouxOp_crumSineEigenfun m (by omega : 1 ≤ k + 1) hx
    simp only [Nat.add_sub_cancel] at hstep
    rw [← hstep, darbouxOp_eq_mul_deriv_div hg0_cd hgk_cd hg0_ne, hquot_ev.deriv_eq,
      hd_poly.deriv, crumSineEigenfun_zero_right_eq m hx, crumSinePoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, pow_succ]
    dsimp only [c₀]; field_simp [hc₀]

private lemma tendsto_crumSineEigenfun_zero (m k : ℕ) :
    Tendsto (crumSineEigenfun m k) (𝓝[Ioi 0] 0) (𝓝 0) := by
  have hev : crumSineEigenfun m k =ᶠ[𝓝[Ioi 0] 0]
      fun x ↦ (Real.sin (Real.pi * x)) ^ (m + 1) *
        (crumSinePoly m k).eval (Real.cos (Real.pi * x)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact crumSineEigenfun_eq_sin_pow_mul_poly m k hx
  rw [tendsto_congr' hev]
  have hsin : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ (m + 1)) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ (m + 1)) (𝓝 0)
        (𝓝 ((Real.sin (Real.pi * 0)) ^ (m + 1))) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow (m + 1)).tendsto 0
    simp only [mul_zero, Real.sin_zero, zero_pow (Nat.succ_ne_zero m)] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hpoly : Tendsto (fun x : ℝ ↦ (crumSinePoly m k).eval (Real.cos (Real.pi * x)))
      (𝓝[Ioi 0] 0) (𝓝 ((crumSinePoly m k).eval (Real.cos (Real.pi * 0)))) :=
    (((Polynomial.continuous (crumSinePoly m k)).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simpa using hsin.mul hpoly

private lemma tendsto_crumSineEigenfun_one (m k : ℕ) :
    Tendsto (crumSineEigenfun m k) (𝓝[Iio 1] 1) (𝓝 0) := by
  have hev : crumSineEigenfun m k =ᶠ[𝓝[Iio 1] 1]
      fun x ↦ (Real.sin (Real.pi * x)) ^ (m + 1) *
        (crumSinePoly m k).eval (Real.cos (Real.pi * x)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact crumSineEigenfun_eq_sin_pow_mul_poly m k hx
  rw [tendsto_congr' hev]
  have hsin : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ (m + 1)) (𝓝[Iio 1] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ (m + 1)) (𝓝 1)
        (𝓝 ((Real.sin (Real.pi * 1)) ^ (m + 1))) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow (m + 1)).tendsto 1
    simp only [mul_one, Real.sin_pi, zero_pow (Nat.succ_ne_zero m)] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hpoly : Tendsto (fun x : ℝ ↦ (crumSinePoly m k).eval (Real.cos (Real.pi * x)))
      (𝓝[Iio 1] 1) (𝓝 ((crumSinePoly m k).eval (Real.cos (Real.pi * 1)))) :=
    (((Polynomial.continuous (crumSinePoly m k)).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).tendsto 1).mono_left
      nhdsWithin_le_nhds
  simpa using hsin.mul hpoly

private lemma tendsto_wronskian_crum_spectral_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let μ : ℝ := (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2
    Tendsto (fun x ↦ crumSineEigenfun (n - 1) k x * deriv (spectralEigenfun μ k) x -
      deriv (crumSineEigenfun (n - 1) k) x * spectralEigenfun μ k x) (𝓝[Ioi 0] 0) (𝓝 0) := by
  intro μ
  set P : ℝ[X] := crumSinePoly (n - 1) k
  set Q : ℝ[X] := Polynomial.gegenbauerPoly ℝ (n : ℝ) k
  set Cf : ℝ := (2 : ℝ) ^ ((n : ℝ) - 1) * Real.Gamma (n : ℝ)
  have hν : spectralParam μ = (n : ℝ) := spectralParam_half_mul_mul_pi_sq hn
  have hev : (fun x ↦ crumSineEigenfun (n - 1) k x * deriv (spectralEigenfun μ k) x -
      deriv (crumSineEigenfun (n - 1) k) x * spectralEigenfun μ k x) =ᶠ[𝓝[Ioi 0] 0]
      fun x ↦ (Real.sin (Real.pi * x)) ^ (2 * n - 1) *
        (Cf * Real.pi * (P.eval (Real.cos (Real.pi * x)) *
          (Q.derivative.eval (Real.cos (Real.pi * x)) * (-Real.sin (Real.pi * x) ^ 2)) -
          (P.derivative.eval (Real.cos (Real.pi * x)) * (-Real.sin (Real.pi * x) ^ 2)) *
            Q.eval (Real.cos (Real.pi * x)))) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hg_eq : crumSineEigenfun (n - 1) k =ᶠ[𝓝 x]
        fun t ↦ (Real.sin (Real.pi * t)) ^ n * P.eval (Real.cos (Real.pi * t)) := by
      filter_upwards [hnhds] with t ht
      rw [crumSineEigenfun_eq_sin_pow_mul_poly (n - 1) k ht, Nat.sub_add_cancel hn]
    have hf_eq : spectralEigenfun μ k =ᶠ[𝓝 x]
        fun t ↦ Cf * ((Real.sin (Real.pi * t)) ^ n * Q.eval (Real.cos (Real.pi * t))) := by
      filter_upwards [hnhds] with _ _
      rw [spectralEigenfun_apply, hν, Real.rpow_natCast]; dsimp only [Cf, Q]; ring
    have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
        (Real.pi * Real.cos (Real.pi * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
        (-Real.pi * Real.sin (Real.pi * x)) x := by
      simpa [Function.comp_def, mul_comm, neg_mul] using
        (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have hpow_d := hsin_d.fun_pow n
    have hP_d := (P.hasDerivAt (Real.cos (Real.pi * x))).comp x hcos_d
    have hQ_d := (Q.hasDerivAt (Real.cos (Real.pi * x))).comp x hcos_d
    have hdg := hg_eq.deriv_eq.trans (hpow_d.fun_mul hP_d).deriv
    have hdf := hf_eq.deriv_eq.trans ((hpow_d.fun_mul hQ_d).const_mul Cf).deriv
    have hs_split : (Real.sin (Real.pi * x)) ^ n =
        (Real.sin (Real.pi * x)) ^ (n - 1) * Real.sin (Real.pi * x) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hs_exp : (Real.sin (Real.pi * x)) ^ (2 * n - 1) =
        (Real.sin (Real.pi * x)) ^ (n - 1) * (Real.sin (Real.pi * x)) ^ n := by
      rw [← pow_add, show (n - 1) + n = 2 * n - 1 by omega]
    rw [hg_eq.eq_of_nhds, hf_eq.eq_of_nhds, hdg, hdf, hs_exp]
    dsimp only [Function.comp_apply]
    set s : ℝ := Real.sin (Real.pi * x)
    set s0 : ℝ := s ^ (n - 1)
    set p : ℝ := P.eval (Real.cos (Real.pi * x))
    set q : ℝ := Q.eval (Real.cos (Real.pi * x))
    set p' : ℝ := P.derivative.eval (Real.cos (Real.pi * x))
    set q' : ℝ := Q.derivative.eval (Real.cos (Real.pi * x))
    change s ^ n * p * (Cf * ((n : ℝ) * s0 * (Real.pi * Real.cos (Real.pi * x)) * q +
        s ^ n * (q' * (-Real.pi * Real.sin (Real.pi * x))))) -
      ((n : ℝ) * s0 * (Real.pi * Real.cos (Real.pi * x)) * p +
        s ^ n * (p' * (-Real.pi * Real.sin (Real.pi * x)))) * (Cf * (s ^ n * q)) =
      s0 * s ^ n * (Cf * Real.pi * (p * (q' * (-s ^ 2)) - (p' * (-s ^ 2)) * q))
    rw [show s ^ n = s0 * s from hs_split]
    ring
  rw [tendsto_congr' hev]
  have hpow_ne : 2 * n - 1 ≠ 0 := by omega
  have h1 : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ (2 * n - 1)) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ (2 * n - 1)) (𝓝 0)
        (𝓝 ((Real.sin (Real.pi * 0)) ^ (2 * n - 1))) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow (2 * n - 1)).tendsto 0
    simp only [mul_zero, Real.sin_zero, zero_pow hpow_ne] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hsin_c : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos_c : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun x : ℝ ↦
      Cf * Real.pi * (P.eval (Real.cos (Real.pi * x)) *
        (Q.derivative.eval (Real.cos (Real.pi * x)) * (-Real.sin (Real.pi * x) ^ 2)) -
        (P.derivative.eval (Real.cos (Real.pi * x)) * (-Real.sin (Real.pi * x) ^ 2)) *
          Q.eval (Real.cos (Real.pi * x)))) :=
    continuous_const.mul
      (((Polynomial.continuous P).comp hcos_c |>.mul
        ((Polynomial.continuous Q.derivative).comp hcos_c |>.mul (hsin_c.pow 2).neg)).sub
        (((Polynomial.continuous P.derivative).comp hcos_c |>.mul (hsin_c.pow 2).neg).mul
          ((Polynomial.continuous Q).comp hcos_c)))
  simpa using h1.mul ((h2.tendsto 0).mono_left nhdsWithin_le_nhds)

private lemma mem_ball_of_mem_Ioo {x₀ δ x : ℝ} (hx : x ∈ Ioo (x₀ - δ) (x₀ + δ)) :
    x ∈ Metric.ball x₀ δ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Proportionality `\eqref{eqn:fg}`**: for `1 ≤ n` and `k : ℕ`, there exists `C : ℝ` such that
`g_k^{(n - 1)}(x) = C * f_k^{(μ_n)}(x)` for all `x ∈ (0, 1)`. -/
theorem exists_const_crumSineEigenfun_eq_mul_spectralEigenfun {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      crumSineEigenfun (n - 1) k x =
        C * spectralEigenfun ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2) k x := by
  set μ : ℝ := (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2
  have hμ : 0 ≤ μ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  set g : ℝ → ℝ := crumSineEigenfun (n - 1) k
  set f : ℝ → ℝ := spectralEigenfun μ k
  let W : ℝ → ℝ := fun x ↦ g x * deriv f x - deriv g x * f x
  have hW_const : ∀ x ∈ Ioo (0 : ℝ) 1, W x = 0 := by
    have hd_zero : ∀ x ∈ Ioo (0 : ℝ) 1, deriv W x = 0 := by
      intro x hx
      have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
      have hg2 : ContDiffAt ℝ 2 g x := (contDiffOn_crumSineEigenfun (n - 1) k).contDiffAt hnhds
      have hf2 : ContDiffAt ℝ 2 f x :=
        ((contDiffOn_spectralEigenfun μ k).contDiffAt hnhds).of_le (by simp)
      have hg1 : HasDerivAt g (deriv g x) x := (hg2.differentiableAt (by norm_num)).hasDerivAt
      have hf1 : HasDerivAt f (deriv f x) x := (hf2.differentiableAt (by norm_num)).hasDerivAt
      have hdg1 : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
        ((hg2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
      have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
        ((hf2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
      have hW_d : HasDerivAt W (g x * deriv (deriv f) x - deriv (deriv g) x * f x) x :=
        ((hg1.fun_mul hdf1).fun_sub (hdg1.fun_mul hf1)).congr_deriv (by ring)
      have heig_g := cscOperator_crumSineEigenfun hn k hx
      have heig_f := cscOperator_spectralEigenfun hμ k hx
      rw [spectralParam_half_mul_mul_pi_sq hn] at heig_f
      rw [cscOperator_apply, halfSchrodingerOp_apply] at heig_g heig_f
      rw [hW_d.deriv]
      push_cast at heig_g
      linear_combination 2 * g x * heig_f - 2 * f x * heig_g
    obtain ⟨c₀, hc₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
      (convex_Ioo 0 1).isPreconnected
      (fun x hx ↦ by
        have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
        have hg2 : ContDiffAt ℝ 2 g x := (contDiffOn_crumSineEigenfun (n - 1) k).contDiffAt hnhds
        have hf2 : ContDiffAt ℝ 2 f x :=
          ((contDiffOn_spectralEigenfun μ k).contDiffAt hnhds).of_le (by simp)
        exact (((hg2.differentiableAt (by norm_num)).mul
          ((hf2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))).sub
          (((hg2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).mul
            (hf2.differentiableAt (by norm_num)))).differentiableWithinAt)
      hd_zero
    have hW_lim : Tendsto W (𝓝[Ioi 0] 0) (𝓝 c₀) := by
      have hev : W =ᶠ[𝓝[Ioi 0] 0] fun _ ↦ c₀ := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
        exact hc₀ x hx
      exact tendsto_const_nhds.congr' hev.symm
    have hc₀_zero : c₀ = 0 := tendsto_nhds_unique hW_lim (tendsto_wronskian_crum_spectral_zero hn k)
    intro x hx
    rw [hc₀ x hx, hc₀_zero]
  set P : ℝ[X] := crumSinePoly (n - 1) k
  set Q : ℝ[X] := Polynomial.gegenbauerPoly ℝ (n : ℝ) k
  set Cf : ℝ := (2 : ℝ) ^ ((n : ℝ) - 1) * Real.Gamma (n : ℝ)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcoeff : Q.coeff k = (2 : ℝ) ^ k * Ring.choose ((k : ℝ) + (n : ℝ) - 1) k :=
      Polynomial.coeff_gegenbauerPoly_self ℝ (n : ℝ) k
    rw [h0, Polynomial.coeff_zero] at hcoeff
    have h2 := Polynomial.eval_one_gegenbauerPoly_pos (by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith : 0 < (n : ℝ) / 2) k
    rw [Polynomial.eval_one_gegenbauerPoly, show 2 * ((n : ℝ) / 2) = (n : ℝ) by ring] at h2
    have hpos : 0 < (2 : ℝ) ^ k * Ring.choose ((k : ℝ) + (n : ℝ) - 1) k := by positivity
    linarith
  have hfin : ({t ∈ Ioo (-1 : ℝ) 1 | Q.eval t = 0}).Finite :=
    (Q.roots.toFinset.finite_toSet).subset fun t ht ↦ by simp [Polynomial.mem_roots hQ_ne, ht.2]
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ ∈ Ioo (-1 : ℝ) 1, Q.eval t₀ ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff hfin).nonempty
    exact ⟨t₀, ht₀.1, fun h0 ↦ ht₀.2 ⟨ht₀.1, h0⟩⟩
  let x₀ : ℝ := Real.arccos t₀ / Real.pi
  have hx₀_mem : x₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (Real.arccos_pos.mpr ht₀_mem.2) Real.pi_pos, ?_⟩
    rw [div_lt_one Real.pi_pos]; exact Real.arccos_lt_pi.mpr ht₀_mem.1
  have hx₀_cos : Real.cos (Real.pi * x₀) = t₀ := by
    rw [show Real.pi * x₀ = Real.arccos t₀ from mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.cos_arccos ht₀_mem.1.le ht₀_mem.2.le]
  have hf_cont : Continuous (fun x : ℝ ↦ Q.eval (Real.cos (Real.pi * x))) :=
    (Polynomial.continuous Q).comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Q.eval (Real.cos (Real.pi * x)) ≠ 0}) :=
    isOpen_Ioo.inter (isOpen_ne.preimage hf_cont)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen x₀
    ⟨hx₀_mem, show Q.eval (Real.cos (Real.pi * x₀)) ≠ 0 by rwa [hx₀_cos]⟩
  have hf_ne_of_ball : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), x ∈ Ioo (0 : ℝ) 1 ∧ f x ≠ 0 := by
    intro x hx
    obtain ⟨hx_oo, hQx⟩ := hball (mem_ball_of_mem_Ioo hx)
    refine ⟨hx_oo, ?_⟩
    dsimp only [f]
    rw [spectralEigenfun_apply, spectralParam_half_mul_mul_pi_sq hn]
    have hCf_pos : 0 < (2 : ℝ) ^ ((n : ℝ) - 1) * Real.Gamma (n : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _)
        (Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < n)))
    have hsin_pos : 0 < (Real.sin (Real.pi * x)) ^ (n : ℝ) :=
      Real.rpow_pos_of_pos (sin_pi_mul_pos hx_oo) _
    exact mul_ne_zero (mul_ne_zero hCf_pos.ne' hsin_pos.ne') hQx
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (x₀ - δ) (x₀ + δ)).isPreconnected
    (fun x hx ↦ by
      obtain ⟨hx_oo, hfx⟩ := hf_ne_of_ball x hx
      have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx_oo
      exact (((((contDiffOn_crumSineEigenfun (n - 1) k).contDiffAt hnhds).differentiableAt
        (by simp)).div (((contDiffOn_spectralEigenfun μ k).contDiffAt hnhds).differentiableAt
        (by simp)) hfx)).differentiableWithinAt)
    (fun x hx ↦ by
      obtain ⟨hx_oo, hfx⟩ := hf_ne_of_ball x hx
      have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx_oo
      have hg1 : HasDerivAt g (deriv g x) x :=
        (((contDiffOn_crumSineEigenfun (n - 1) k).contDiffAt hnhds).differentiableAt
          (by simp)).hasDerivAt
      have hf1 : HasDerivAt f (deriv f x) x :=
        (((contDiffOn_spectralEigenfun μ k).contDiffAt hnhds).differentiableAt
          (by simp)).hasDerivAt
      change deriv (fun y ↦ g y / f y) x = 0
      rw [(hg1.fun_div hf1 hfx).deriv, div_eq_zero_iff]
      left
      have hWx := hW_const x hx_oo
      dsimp only [W] at hWx
      linarith)
  have hpoly_eq : P = Polynomial.C (C * Cf) * Q := by
    by_contra hne
    have hsub_ne : P - Polynomial.C (C * Cf) * Q ≠ 0 := sub_ne_zero.mpr hne
    have hinf_t : ((fun x : ℝ ↦ Real.cos (Real.pi * x)) '' Ioo (x₀ - δ) (x₀ + δ)).Infinite := by
      refine (Set.Ioo_infinite (by linarith)).image fun x₁ hx₁ x₂ hx₂ hcos ↦ ?_
      have hx₁_oo := (hf_ne_of_ball x₁ hx₁).1
      have hx₂_oo := (hf_ne_of_ball x₂ hx₂).1
      exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
        ⟨by nlinarith [Real.pi_pos, hx₁_oo.1], by nlinarith [Real.pi_pos, hx₁_oo.2]⟩
        ⟨by nlinarith [Real.pi_pos, hx₂_oo.1], by nlinarith [Real.pi_pos, hx₂_oo.2]⟩ hcos)
    have hsub_roots : ((fun x : ℝ ↦ Real.cos (Real.pi * x)) '' Ioo (x₀ - δ) (x₀ + δ)) ⊆
        (P - Polynomial.C (C * Cf) * Q).roots.toFinset := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hx_oo, hfx⟩ := hf_ne_of_ball x hx
      have hgx : g x = C * f x := (div_eq_iff hfx).mp (hC x hx)
      have hsin_ne : (Real.sin (Real.pi * x)) ^ n ≠ 0 := pow_ne_zero _ (sin_pi_mul_pos hx_oo).ne'
      have hg_form : g x = (Real.sin (Real.pi * x)) ^ n * P.eval (Real.cos (Real.pi * x)) := by
        dsimp only [g, P]
        rw [crumSineEigenfun_eq_sin_pow_mul_poly (n - 1) k hx_oo, Nat.sub_add_cancel hn]
      have hf_form :
          f x = Cf * ((Real.sin (Real.pi * x)) ^ n * Q.eval (Real.cos (Real.pi * x))) := by
        dsimp only [f, Cf, Q]
        rw [spectralEigenfun_apply, spectralParam_half_mul_mul_pi_sq hn, Real.rpow_natCast]; ring
      have h1 : (Real.sin (Real.pi * x)) ^ n * P.eval (Real.cos (Real.pi * x)) =
          (Real.sin (Real.pi * x)) ^ n * ((C * Cf) * Q.eval (Real.cos (Real.pi * x))) := by
        rw [← hg_form, hgx, hf_form]; ring
      have hev_zero : (P - Polynomial.C (C * Cf) * Q).eval (Real.cos (Real.pi * x)) = 0 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        linarith [mul_left_cancel₀ hsin_ne h1]
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr hev_zero)
    exact hinf_t ((P - Polynomial.C (C * Cf) * Q).roots.toFinset.finite_toSet.subset hsub_roots)
  refine ⟨C, fun x hx ↦ ?_⟩
  have hg_form : g x = (Real.sin (Real.pi * x)) ^ n * P.eval (Real.cos (Real.pi * x)) := by
    dsimp only [g, P]
    rw [crumSineEigenfun_eq_sin_pow_mul_poly (n - 1) k hx, Nat.sub_add_cancel hn]
  have hf_form : f x = Cf * ((Real.sin (Real.pi * x)) ^ n * Q.eval (Real.cos (Real.pi * x))) := by
    dsimp only [f, Cf, Q]
    rw [spectralEigenfun_apply, spectralParam_half_mul_mul_pi_sq hn, Real.rpow_natCast]; ring
  rw [hg_form, hf_form, hpoly_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring

/-! ### 4. Proposition 3 Norm Recursion and Determination of `C = ± π^{n - 1}` -/

private lemma eq_ae_Ioc_zero_one {f g : ℝ → ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) :
    f =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] g := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
  have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne0, hne1] with x hx0 hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  exact h x ⟨lt_of_le_of_ne hx.1.le hx0.symm, lt_of_le_of_ne hx.2 hx1⟩

private lemma integral_congr_Ioo_zero_one {f g : ℝ → ℝ}
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have h01 := eq_ae_Ioc_zero_one h
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at h01
  exact h01

private lemma intervalIntegrable_crumSineEigenfun_sq (m k : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (crumSineEigenfun m k x) ^ 2) MeasureTheory.volume 0 1 := by
  let F : ℝ → ℝ := fun x ↦
    ((Real.sin (Real.pi * x)) ^ (m + 1) * (crumSinePoly m k).eval (Real.cos (Real.pi * x))) ^ 2
  have hF_cont : Continuous F := by
    have hsin_c : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hcos_c : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact ((hsin_c.pow (m + 1)).mul ((Polynomial.continuous _).comp hcos_c)).pow 2
  refine (hF_cont.intervalIntegrable 0 1).congr_ae ?_
  exact eq_ae_Ioc_zero_one fun x hx_oo ↦ by
    dsimp only [F]
    rw [crumSineEigenfun_eq_sin_pow_mul_poly m k hx_oo]

/-- **Proposition 3 norm recursion**: for `m : ℕ` and `1 ≤ k`,
`∫_0^1 (g_{k-1}^{(m+1)}(x))^2 dx = π^2 ((m + 1 + k)^2 - (m + 1)^2) ∫_0^1 (g_k^{(m)}(x))^2 dx`.
-/
theorem integral_crumSineEigenfun_sq_succ (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, (crumSineEigenfun (m + 1) (k - 1) x) ^ 2 =
      Real.pi ^ 2 * (((m + 1 + k : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) *
        ∫ x in (0 : ℝ)..1, (crumSineEigenfun m k x) ^ 2 := by
  let s : ℝ := (-1 : ℝ) ^ m
  have hs_ne : s ≠ 0 := pow_ne_zero m (by norm_num)
  let h : ℝ → ℝ := fun x ↦ s * crumSineEigenfun m 0 x
  let g : ℝ → ℝ := crumSineEigenfun m k
  set c : ℝ → ℝ :=
    cscPotential ((1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * Real.pi ^ 2)
  set lam : ℝ := -(1 / 2 : ℝ) * Real.pi ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2)
  set κ : ℝ := -(1 / 2 : ℝ) * Real.pi ^ 2 * (((m + 1 + k : ℕ) : ℝ) ^ 2)
  have hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < h y := by
    intro y hy
    dsimp only [h, s]
    rw [crumSineEigenfun_zero_right_eq m hy]
    have hsimp : (-1 : ℝ) ^ m * ((-2 * Real.pi) ^ m * (m.factorial : ℝ) *
        (Real.sin (Real.pi * y)) ^ (m + 1)) =
        (2 * Real.pi) ^ m * (m.factorial : ℝ) * (Real.sin (Real.pi * y)) ^ (m + 1) := by
      have hneg : (-1 : ℝ) ^ m * (-2 * Real.pi) ^ m = (2 * Real.pi) ^ m := by
        rw [← mul_pow]; ring_nf
      calc
        (-1 : ℝ) ^ m * ((-2 * Real.pi) ^ m * (m.factorial : ℝ) *
            (Real.sin (Real.pi * y)) ^ (m + 1))
          = ((-1 : ℝ) ^ m * (-2 * Real.pi) ^ m) * (m.factorial : ℝ) *
              (Real.sin (Real.pi * y)) ^ (m + 1) := by ring
        _ = (2 * Real.pi) ^ m * (m.factorial : ℝ) * (Real.sin (Real.pi * y)) ^ (m + 1) := by
            rw [hneg]
    rw [hsimp]
    exact mul_pos (mul_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr m.factorial_pos))
      (pow_pos (sin_pi_mul_pos hy) _)
  have hD_eq : ∀ y ∈ Ioo (0 : ℝ) 1, darbouxOp h g y = crumSineEigenfun (m + 1) (k - 1) y := by
    intro y hy
    dsimp only [h]
    rw [darbouxOp_const_mul_seed hs_ne, darbouxOp_crumSineEigenfun m hk hy]
  have hDg_int :
      IntervalIntegrable (fun y : ℝ ↦ (darbouxOp h g y) ^ 2) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_crumSineEigenfun_sq (m + 1) (k - 1)).congr_ae
      (eq_ae_Ioc_zero_one fun x hx ↦ by rw [hD_eq x hx])
  have h0 : Tendsto (fun y ↦ g y * darbouxOp h g y) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have hev : (fun y ↦ g y * darbouxOp h g y) =ᶠ[𝓝[Ioi 0] 0]
        fun y ↦ crumSineEigenfun m k y * crumSineEigenfun (m + 1) (k - 1) y := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
      rw [hD_eq y hy]
    rw [tendsto_congr' hev]
    simpa using
      (tendsto_crumSineEigenfun_zero m k).mul (tendsto_crumSineEigenfun_zero (m + 1) (k - 1))
  have h1 : Tendsto (fun y ↦ g y * darbouxOp h g y) (𝓝[Iio 1] 1) (𝓝 0) := by
    have hev : (fun y ↦ g y * darbouxOp h g y) =ᶠ[𝓝[Iio 1] 1]
        fun y ↦ crumSineEigenfun m k y * crumSineEigenfun (m + 1) (k - 1) y := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with y hy
      rw [hD_eq y hy]
    rw [tendsto_congr' hev]
    simpa using
      (tendsto_crumSineEigenfun_one m k).mul (tendsto_crumSineEigenfun_one (m + 1) (k - 1))
  have hrec := integral_darbouxOp_sq_Ioo_zero_one (c := c) (h := h) (g := g) (lam := lam) (κ := κ)
    ((contDiffOn_crumSineEigenfun m 0).const_smul s)
    (contDiffOn_crumSineEigenfun m k)
    hpos
    (fun y hy ↦ by
      dsimp only [h, c, lam]
      rw [halfSchrodingerOp_smul]
      have he := cscOperator_crumSineEigenfun (by omega : 1 ≤ m + 1) 0 hy
      simp only [Nat.add_sub_cancel, add_zero] at he
      rw [cscOperator_apply] at he
      rw [he]; ring)
    (fun y hy ↦ by
      have he := cscOperator_crumSineEigenfun (by omega : 1 ≤ m + 1) k hy
      simp only [Nat.add_sub_cancel] at he
      exact he)
    (intervalIntegrable_crumSineEigenfun_sq m k)
    hDg_int h0 h1
  have hLHS : ∫ x in (0 : ℝ)..1, (crumSineEigenfun (m + 1) (k - 1) x) ^ 2 =
      ∫ y in (0 : ℝ)..1, (darbouxOp h g y) ^ 2 :=
    integral_congr_Ioo_zero_one fun x hx ↦ by rw [hD_eq x hx]
  rw [hLHS, hrec]
  dsimp only [lam, κ, g]
  ring

private lemma integral_crumSineEigenfun_sq_aux :
    ∀ (m k : ℕ),
      ∫ x in (0 : ℝ)..1, (crumSineEigenfun m k x) ^ 2 =
        (1 / 2 : ℝ) * Real.pi ^ (2 * m) *
          (Real.Gamma ((2 * (m + 1) + k : ℕ) : ℝ) /
            (((m + 1 + k : ℕ) : ℝ) * (k.factorial : ℝ)))
  | 0, k => by
    have hcongr : ∫ x in (0 : ℝ)..1, (crumSineEigenfun 0 k x) ^ 2 =
        ∫ x in (0 : ℝ)..1, (spectralEigenfun 0 k x) ^ 2 :=
      integral_congr_Ioo_zero_one fun x hx_oo ↦ by
        rw [spectralEigenfun_zero k hx_oo, crumSineEigenfun_apply, ODE.crumTransform_zero,
          crumSineSeed_apply]
        ring_nf
    rw [hcongr, integral_spectralEigenfun_sq le_rfl k, spectralParam_zero]
    push_cast
    field_simp
  | m + 1, k => by
    rw [show (m + 1) + 1 = m + 2 by omega]
    have hstep := integral_crumSineEigenfun_sq_succ m (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at hstep
    rw [hstep, integral_crumSineEigenfun_sq_aux m (k + 1)]
    have hdiff : ((m + 1 + (k + 1) : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2 =
        ((k + 1 : ℕ) : ℝ) * ((2 * (m + 1) + (k + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have hΓ_ne : ((2 * (m + 1) + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hΓ : ((2 * (m + 1) + (k + 1) : ℕ) : ℝ) *
        Real.Gamma ((2 * (m + 1) + (k + 1) : ℕ) : ℝ) =
        Real.Gamma ((2 * (m + 2) + k : ℕ) : ℝ) := by
      rw [← Real.Gamma_add_one hΓ_ne]
      congr 1; push_cast; ring
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmk_ne : ((m + 2 + k : ℕ) : ℝ) ≠ 0 := by positivity
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hdiff, hfac, show (m + 1 + (k + 1) : ℕ) = m + 2 + k by omega]
    calc
      Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) * ((2 * (m + 1) + (k + 1) : ℕ) : ℝ)) *
          ((1 / 2 : ℝ) * Real.pi ^ (2 * m) *
            (Real.Gamma ((2 * (m + 1) + (k + 1) : ℕ) : ℝ) /
              (((m + 2 + k : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)))))
        = (1 / 2 : ℝ) * (Real.pi ^ 2 * Real.pi ^ (2 * m)) *
            (((2 * (m + 1) + (k + 1) : ℕ) : ℝ) * Real.Gamma ((2 * (m + 1) + (k + 1) : ℕ) : ℝ)) /
            (((m + 2 + k : ℕ) : ℝ) * (k.factorial : ℝ)) := by
          field_simp [hk1_ne, hmk_ne, hkf_ne]
      _ = (1 / 2 : ℝ) * Real.pi ^ (2 * (m + 1)) *
            (Real.Gamma ((2 * (m + 2) + k : ℕ) : ℝ) /
              (((m + 2 + k : ℕ) : ℝ) * (k.factorial : ℝ))) := by
          rw [← pow_add, show 2 + 2 * m = 2 * (m + 1) by omega, hΓ]; ring

/-- **Closed-form `L^2((0, 1))` squared norm of `g_k^{(n - 1)}`**: for `1 ≤ n` and `k : ℕ`,
`∫_0^1 (g_k^{(n - 1)}(x))^2 dx = (1 / 2) π^{2(n - 1)} Γ(2n + k) / ((n + k) k!)`. -/
theorem integral_crumSineEigenfun_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (crumSineEigenfun (n - 1) k x) ^ 2 =
      (1 / 2 : ℝ) * Real.pi ^ (2 * (n - 1)) *
        (Real.Gamma ((2 * n + k : ℕ) : ℝ) / (((n + k : ℕ) : ℝ) * (k.factorial : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  exact integral_crumSineEigenfun_sq_aux m k

/-- **Determination of the proportionality constant `C = ± π^{n - 1}`**: for `1 ≤ n` and `k : ℕ`,
`g_k^{(n - 1)}(x) = ± π^{n - 1} f_k^{(μ_n)}(x)` on `(0, 1)`. -/
theorem crumSineEigenfun_const_eq_pm_pi_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C : ℝ, (C = Real.pi ^ (n - 1) ∨ C = -(Real.pi ^ (n - 1))) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        crumSineEigenfun (n - 1) k x =
          C * spectralEigenfun ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2) k x := by
  set μ : ℝ := (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2
  have hμ : 0 ≤ μ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  obtain ⟨C, hC⟩ := exists_const_crumSineEigenfun_eq_mul_spectralEigenfun hn k
  have hint_eq : ∫ x in (0 : ℝ)..1, (crumSineEigenfun (n - 1) k x) ^ 2 =
      C ^ 2 * ∫ x in (0 : ℝ)..1, (spectralEigenfun μ k x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr_Ioo_zero_one fun x hx ↦ by rw [hC x hx]; ring
  have hf_norm : ∫ x in (0 : ℝ)..1, (spectralEigenfun μ k x) ^ 2 =
      Real.Gamma ((2 * n + k : ℕ) : ℝ) / (2 * ((n + k : ℕ) : ℝ) * (k.factorial : ℝ)) := by
    rw [integral_spectralEigenfun_sq hμ k, spectralParam_half_mul_mul_pi_sq hn]
    push_cast; ring
  have hsq : C ^ 2 = (Real.pi ^ (n - 1)) ^ 2 := by
    apply mul_right_cancel₀ (integral_spectralEigenfun_sq_pos hμ k).ne'
    rw [← hint_eq, integral_crumSineEigenfun_sq hn k, hf_norm, ← pow_mul, mul_comm (n - 1) 2]
    ring
  exact ⟨C, sq_eq_sq_iff_eq_or_eq_neg.mp hsq, hC⟩

/-! ### 5. Up-to-Sign Theorem 1 via Darboux–Crum and Erratum #3 -/

private lemma trigWronskian_eq_pm_tilde_Ioo {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      trigWronskian n k (Real.pi * t) = ε * trigWronskianTilde n k (Real.pi * t) := by
  obtain ⟨C, hC_pm, hC⟩ := crumSineEigenfun_const_eq_pm_pi_pow hn k
  have hpi_ne : Real.pi ^ (n - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at hpi_ne hC_pm hC
  rcases m with _ | r
  · simp only [pow_zero] at hC_pm
    refine ⟨C, hC_pm, ?_⟩
    intro t ht
    have hg_div := crumSineEigenfun_eq_pi_pow_mul_div (by norm_num : 1 ≤ 1) k ht
    have hg_eq := hC t ht
    simp only [Nat.sub_self, pow_zero, one_mul, trigWronskian_zero_left, div_one] at hg_div hg_eq
    rw [hg_div] at hg_eq
    rw [hg_eq, trigWronskianTilde_one_left, spectralEigenfun_apply,
      spectralParam_half_mul_mul_pi_sq (by norm_num : 1 ≤ 1)]
    simp only [Nat.cast_one, sub_self, Real.rpow_zero, Real.Gamma_one, Real.rpow_one, one_mul,
      Polynomial.gegenbauerPoly_one_eq_chebyshevU, sin_succ_mul_eq_sin_mul_eval_chebyshevU]
  · set p : ℕ := r + 2
    let ε₀ : ℝ := (C / Real.pi ^ (r + 1)) * (-1 : ℝ) ^ (r + 1)
    have hε₀ : ε₀ = 1 ∨ ε₀ = -1 := by
      dsimp only [ε₀]
      rcases hC_pm with rfl | rfl
      · rw [div_self hpi_ne, one_mul]
        rcases Nat.even_or_odd (r + 1) with he | ho
        · left; exact he.neg_one_pow
        · right; exact ho.neg_one_pow
      · rw [neg_div, div_self hpi_ne]
        rcases Nat.even_or_odd (r + 1) with he | ho
        · right; rw [he.neg_one_pow]; norm_num
        · left; rw [ho.neg_one_pow]; norm_num
    refine ⟨ε₀, hε₀, ?_⟩
    intro t ht
    have hg_div := crumSineEigenfun_eq_pi_pow_mul_div (by omega : 1 ≤ p) k ht
    have hg_eq := hC t ht
    have hW_ne : trigWronskian (r + 1) 0 (Real.pi * t) ≠ 0 := by
      have h0 := analyticWronskian_crumSineSeeds_ne_zero (r + 1) ht
      rw [analyticWronskian_crumSineSeeds] at h0
      exact right_ne_zero_of_mul h0
    rw [show p - 1 = r + 1 from rfl] at hg_div
    have hdiv_eq : trigWronskian p k (Real.pi * t) / trigWronskian (r + 1) 0 (Real.pi * t) =
        (C / Real.pi ^ (r + 1)) *
          spectralEigenfun ((1 / 2 : ℝ) * (p : ℝ) * ((p : ℝ) - 1) * Real.pi ^ 2) k t := by
      apply mul_left_cancel₀ hpi_ne
      rw [← hg_div, hg_eq, ← mul_assoc, mul_div_cancel₀ _ hpi_ne]
    have hW_eq : trigWronskian p k (Real.pi * t) =
        (C / Real.pi ^ (r + 1)) *
          (trigWronskian (r + 1) 0 (Real.pi * t) *
            spectralEigenfun ((1 / 2 : ℝ) * (p : ℝ) * ((p : ℝ) - 1) * Real.pi ^ 2) k t) := by
      rw [div_eq_iff hW_ne] at hdiv_eq
      rw [hdiv_eq]; ring
    have hprod : trigWronskian (r + 1) 0 (Real.pi * t) *
        spectralEigenfun ((1 / 2 : ℝ) * (p : ℝ) * ((p : ℝ) - 1) * Real.pi ^ 2) k t =
        (-1 : ℝ) ^ (r + 1) * trigWronskianTilde p k (Real.pi * t) := by
      rw [trigWronskian_zero_k (by omega : 1 ≤ r + 1), spectralEigenfun_apply,
        spectralParam_half_mul_mul_pi_sq (by omega : 1 ≤ p), trigWronskianTilde_def,
        Real.rpow_natCast]
      have hG : Real.barnesG (((r + 1 : ℕ) : ℝ) + 1) * Real.Gamma (p : ℝ) =
          Real.barnesG ((p : ℝ) + 1) := by
        have hne : (p : ℝ) ≠ 0 := by positivity
        rw [show ((r + 1 : ℕ) : ℝ) + 1 = (p : ℝ) by dsimp [p]; push_cast; ring,
          Real.barnesG_add_one hne, mul_comm]
      have hexp1 : p * (p - 1) / 2 = (r + 1) * r / 2 + (r + 1) := by
        have h' : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
        have hp_sub : p - 1 = r + 1 := rfl
        rw [show p = r + 2 from rfl, hp_sub, h']
        exact Nat.add_mul_div_left _ _ two_pos
      have hexp2 : p * (p + 1) / 2 = (r + 1) * (r + 2) / 2 + p := by
        have h' : (r + 2) * (r + 3) = (r + 1) * (r + 2) + 2 * (r + 2) := by ring
        rw [show p = r + 2 from rfl, h']
        exact Nat.add_mul_div_left _ _ two_pos
      have h2_eq : (-1 : ℝ) ^ (r + 1) * (-2 : ℝ) ^ (p * (p - 1) / 2) =
          (-2 : ℝ) ^ ((r + 1) * r / 2) * (2 : ℝ) ^ ((p : ℝ) - 1) := by
        have hp1 : (p : ℝ) - 1 = ((r + 1 : ℕ) : ℝ) := by dsimp [p]; push_cast; ring
        rw [hexp1, pow_add (-2 : ℝ), hp1, Real.rpow_natCast,
          show (-2 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) by
            rw [← mul_pow]; norm_num]
        have hsq1 : (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (r + 1) = 1 := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
        linear_combination (2 : ℝ) ^ (r + 1) * (-2 : ℝ) ^ ((r + 1) * r / 2) * hsq1
      have h0_exp : (r + 1) * (r + 1 - 1) / 2 = (r + 1) * r / 2 := by simp
      have h1_exp : (r + 1) * (r + 1 + 1) / 2 = (r + 1) * (r + 2) / 2 := by ring_nf
      rw [h0_exp, h1_exp, hexp2, pow_add (Real.sin (Real.pi * t))]
      have hsin_lhs : (Real.sin (Real.pi * t)) ^ p =
          (Real.sin (Real.pi * t)) ^ r * (Real.sin (Real.pi * t)) ^ 2 := by
        dsimp [p]; rw [← pow_add]
      rw [← hsin_lhs]
      linear_combination
        (Real.sin (Real.pi * t)) ^ ((r + 1) * (r + 2) / 2) * (Real.sin (Real.pi * t)) ^ p *
          (Real.barnesG (((r + 1 : ℕ) : ℝ) + 1) * Real.Gamma (p : ℝ)) *
          (Polynomial.gegenbauerPoly ℝ (p : ℝ) k).eval (Real.cos (Real.pi * t)) * h2_eq.symm +
        (-1 : ℝ) ^ (r + 1) * (-2 : ℝ) ^ (p * (p - 1) / 2) *
          ((Real.sin (Real.pi * t)) ^ ((r + 1) * (r + 2) / 2) * (Real.sin (Real.pi * t)) ^ p) *
          (Polynomial.gegenbauerPoly ℝ (p : ℝ) k).eval (Real.cos (Real.pi * t)) * hG
    rw [hW_eq, hprod]
    dsimp only [ε₀]
    ring

private lemma trigWronskian_eq_ε_tilde_Icc {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {ε : ℝ}
    (hIoo : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      trigWronskian n k (Real.pi * t) = ε * trigWronskianTilde n k (Real.pi * t))
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) Real.pi) :
    trigWronskian n k y = ε * trigWronskianTilde n k y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [trigWronskian_at_zero hn, trigWronskianTilde_at_zero hn, mul_zero]
  · rcases eq_or_lt_of_le hy.2 with rfl | hypi
    · have h1 : trigWronskian n k Real.pi = 0 := by
        simpa [trigWronskian_at_zero hn] using trigWronskian_add_pi (k := k) hn 0
      have h2 : trigWronskianTilde n k Real.pi = 0 := by
        simpa [trigWronskianTilde_at_zero hn] using trigWronskianTilde_add_pi n k 0
      rw [h1, h2, mul_zero]
    · have h := hIoo ⟨div_pos hy0 Real.pi_pos, (div_lt_one Real.pi_pos).mpr hypi⟩
      rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at h

private lemma trigWronskian_eq_ε_tilde_add_nat_pi {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (ε z : ℝ) :
    ∀ m : ℕ, trigWronskian n k z = ε * trigWronskianTilde n k z →
      trigWronskian n k (z + (m : ℝ) * Real.pi) =
        ε * trigWronskianTilde n k (z + (m : ℝ) * Real.pi)
  | 0, h => by simpa using h
  | m + 1, h => by
    have ih := trigWronskian_eq_ε_tilde_add_nat_pi hn k ε z m h
    rw [show z + ((m + 1 : ℕ) : ℝ) * Real.pi = (z + (m : ℝ) * Real.pi) + Real.pi by
      push_cast; ring, trigWronskian_add_pi hn, trigWronskianTilde_add_pi, ih]
    ring

private lemma trigWronskian_eq_ε_tilde_sub_nat_pi {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (ε z : ℝ) :
    ∀ m : ℕ, trigWronskian n k z = ε * trigWronskianTilde n k z →
      trigWronskian n k (z - (m : ℝ) * Real.pi) =
        ε * trigWronskianTilde n k (z - (m : ℝ) * Real.pi)
  | 0, h => by simpa using h
  | m + 1, h => by
    have ih := trigWronskian_eq_ε_tilde_sub_nat_pi hn k ε z m h
    set w : ℝ := z - ((m + 1 : ℕ) : ℝ) * Real.pi
    have hw : w + Real.pi = z - (m : ℝ) * Real.pi := by dsimp only [w]; push_cast; ring
    have h1 := trigWronskian_add_pi (k := k) hn w
    have h2 := trigWronskianTilde_add_pi n k w
    rw [hw] at h1 h2
    have hsign : (-1 : ℝ) ^ (n * (n + 1) / 2 + k) ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ hsign
    rw [← h1, ih, h2]
    ring

/-- **Up-to-sign Theorem 1 via Darboux–Crum**: for every `n ≥ 1` and `k : ℕ`, there is a global
sign `ε ∈ {1, -1}` independent of `x` such that `W_n^{(k)}(x) = ε * \widetilde{W}_n^{(k)}(x)`
for all `x : ℝ`. -/
theorem trigWronskian_eq_pm_tilde {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x : ℝ,
      trigWronskian n k x = ε * trigWronskianTilde n k x := by
  obtain ⟨ε, hε, hIoo⟩ := trigWronskian_eq_pm_tilde_Ioo hn k
  refine ⟨ε, hε, fun x ↦ ?_⟩
  let r : ℤ := ⌊x / Real.pi⌋
  let y : ℝ := x - (r : ℝ) * Real.pi
  have hy_mem : y ∈ Icc (0 : ℝ) Real.pi := by
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) * Real.pi ≤ x := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (x / Real.pi))
      dsimp only [y]; linarith
    · have : x < ((r : ℝ) + 1) * Real.pi :=
        (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (x / Real.pi))
      dsimp only [y]; linarith
  have hy := trigWronskian_eq_ε_tilde_Icc hn k hIoo hy_mem
  rcases le_or_gt 0 r with hr_nonneg | hr_neg
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = r := ⟨r.toNat, Int.toNat_of_nonneg hr_nonneg⟩
    have hx : x = y + (m : ℝ) * Real.pi := by dsimp only [y]; rw [← hm]; push_cast; ring
    rw [hx]
    exact trigWronskian_eq_ε_tilde_add_nat_pi hn k ε y m hy
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, r = -(m : ℤ) := ⟨r.natAbs, by omega⟩
    have hx : x = y - (m : ℝ) * Real.pi := by dsimp only [y]; rw [hm]; push_cast; ring
    rw [hx]
    exact trigWronskian_eq_ε_tilde_sub_nat_pi hn k ε y m hy

/-- Counterexample to the extraneous `\pi^{n(n - 1)/2}` factor in the final display of Section 3
(`n = 2`, `k = 0`, `x = 1 / 4`): `W_2^{(0)}(π / 4)` equals `+\widetilde{W}_2^{(0)}(π / 4) ≠ 0`,
so it differs from `\pm \pi \widetilde{W}_2^{(0)}(π / 4)`. -/
theorem darboux_final_pi_power_counterexample :
    trigWronskian 2 0 (Real.pi * (1 / 4)) ≠
        Real.pi ^ (2 * (2 - 1) / 2) * trigWronskianTilde 2 0 (Real.pi * (1 / 4)) ∧
      trigWronskian 2 0 (Real.pi * (1 / 4)) ≠
        -(Real.pi ^ (2 * (2 - 1) / 2) * trigWronskianTilde 2 0 (Real.pi * (1 / 4))) := by
  have hx : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [trigWronskian_zero_k_eq_tilde (by norm_num : 1 ≤ 2) (Real.pi * (1 / 4))]
  have hW_ne : trigWronskianTilde 2 0 (Real.pi * (1 / 4)) ≠ 0 := by
    rw [trigWronskianTilde_zero_right]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (sin_pi_mul_pos hx).ne')) (barnesG_nat_add_one_pos 2).ne'
  rw [show 2 * (2 - 1) / 2 = 1 by norm_num, pow_one]
  refine ⟨?_, ?_⟩
  · intro heq
    have hpi1 : Real.pi = 1 := mul_right_cancel₀ hW_ne (heq.symm.trans (one_mul _).symm)
    linarith [Real.two_le_pi]
  · intro heq
    have hpi1 : Real.pi = -1 := by apply mul_right_cancel₀ hW_ne; linarith
    linarith [Real.two_le_pi]

end Papers.arxiv_2501_11092
