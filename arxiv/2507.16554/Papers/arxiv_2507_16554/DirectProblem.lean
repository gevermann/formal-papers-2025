module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2507_16554.Defs
public import TauCeti.Analysis.Complex.Conformal.Rouche

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Direct Spherically Symmetric Transmission Eigenvalue Problem via NSBF

This module formalizes the Neumann series of Bessel functions (NSBF) direct method for computing
spherically symmetric transmission eigenvalues (Section 4.1 of `arXiv:2507.16554v1`), proven under
standard Lean axioms:

1. Explicit expansion of the truncated characteristic function `D_{0,N}(k)` for `k ≠ 0` and its
   limiting evaluation at `k = 0`.
2. The three truncation accuracy indicators `ε_{1,N}`, `ε_{2,N}`, `ε_{3,N}` and their convergence
   to `0` as `N → ∞` from summable series identities for `ω(ζ)` (note `## Source discrepancies`
   below).
3. Rouché's theorem on closed balls and null-homologous closed piecewise-`C¹` contours in convex
   domains.
4. The zero-counting approximation proposition comparing the zeros of `D₀(k)` and `D_{0,N}(k)`
   inside balls and contours contained in a horizontal strip `|Im k| < C`.

## Main declarations

* `Papers.arxiv_2507_16554.truncCharFuncD0_of_ne_zero`,
  `Papers.arxiv_2507_16554.truncCharFuncD0_zero`: explicit trigonometric and spherical-Bessel
  expansions of `D_{0,N}(k)` for `k ≠ 0` and at `k = 0`.
* `Papers.arxiv_2507_16554.nsbfIndicator1`, `Papers.arxiv_2507_16554.nsbfIndicator2`,
  `Papers.arxiv_2507_16554.nsbfIndicator3`,
  `Papers.arxiv_2507_16554.tendsto_nsbfIndicator1_zero`,
  `Papers.arxiv_2507_16554.tendsto_nsbfIndicator2_zero`,
  `Papers.arxiv_2507_16554.tendsto_nsbfIndicator3_zero`: NSBF truncation accuracy indicators and
  their convergence to `0` under signed-series convergence.
* `Papers.arxiv_2507_16554.rouche_ball`,
  `Papers.arxiv_2507_16554.rouche_ball_exists_eq_zero_iff`,
  `Papers.arxiv_2507_16554.rouche_contour`: Rouché's theorem on closed balls and closed
  piecewise-`C¹` contours in open convex sets.
* `Papers.arxiv_2507_16554.approxProp_ball`,
  `Papers.arxiv_2507_16554.approxProp_ball_exists_eq_zero_iff`,
  `Papers.arxiv_2507_16554.approxProp_contour`: equality of zero counts (and zero existence) for
  `D₀` and `D_{0,N}` inside balls and closed contours in open convex subsets of a strip
  `|Im k| < C`.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Remark `Eqsn` (lines 200–206) and Section 4.1 (`sec_comp_nsbf_dir`,
  lines 317–430, including Algorithm `algo_dir`, Equation `eq:NSBFDirectEqs-1`, Remark
  `RemarkEpsilon` / Equation `IndDirect`, Theorem `Rouche`, and Proposition `approxProp`).

## Formalization Notes

* Remark `RemarkEpsilon` / Equation `IndDirect` (TeX lines 347–356) applies the unsigned series
  identity `Eqsn` (line 203), which omits the alternating factor `(-1)^m`: for the NSBF
  coefficients `g_m, s_m` of `eq:PhiTrun` and `eq:STrn`, `ε_{1,N}, ε_{2,N}, ε_{3,N}` converge to `0`
  with alternating signs (`tendsto_signed_slNsbfIndicator{1,2,3}_zero` in `NsbfConvergence.lean`),
  whereas the unsigned indicators fail to vanish as `N → ∞` (disproved for `nsbfIndicator1` at
  `L = 1`, `q ≡ 1`, `x = 1 / 1024` in `ErrataCounterexamples.lean`).
-/

open Complex Filter Set

namespace Papers.arxiv_2507_16554

public section

/-! ### Expansion of the Truncated Characteristic Function `D_{0,N}(k)` -/

/-- Explicit expansion of the truncated NSBF characteristic function `D_{0,N}(k)` for `k ≠ 0`
(Algorithm `algo_dir`, Equation `eq:NSBFDirectEqs-1`). -/
theorem truncCharFuncD0_of_ne_zero (n : ℝ → ℝ) (N : ℕ) (g s : ℕ → ℂ) {k : ℂ} (hk : k ≠ 0) :
    let δ := liouvilleDelta n
    truncCharFuncD0 n N g s k =
      charCoeffA n k * Complex.cos (k * (δ : ℂ)) +
        charCoeffA n k *
          ∑ m ∈ Finset.range N, g m * Complex.sphericalBesselJ (2 * m) (k * (δ : ℂ)) +
        charCoeffB n k * (Complex.sin (k * (δ : ℂ)) / k) +
        (charCoeffB n k / k) *
          ∑ m ∈ Finset.range N, s m * Complex.sphericalBesselJ (2 * m + 1) (k * (δ : ℂ)) := by
  dsimp only
  rw [truncCharFuncD0_apply, nsbfPartialPhi_apply, nsbfPartialS_of_ne_zero N s hk]
  ring

private lemma sum_range_sphericalBesselJ_two_mul_zero (N : ℕ) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.range N, g m * Complex.sphericalBesselJ (2 * m) 0) =
      if N = 0 then 0 else g 0 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    have hrest :
        (∑ m ∈ Finset.range N, g (m + 1) * Complex.sphericalBesselJ (2 * (m + 1)) 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hidx, Complex.sphericalBesselJ_succ_zero_arg, mul_zero]
    rw [hrest, zero_add]
    simp [Complex.sphericalBesselJ_zero_arg]

private lemma sum_range_sphericalBesselOddKernel_zero (N : ℕ) (s : ℕ → ℂ) (z : ℂ) :
    (∑ m ∈ Finset.range N, s m * sphericalBesselOddKernel m z 0) =
      (if N = 0 then 0 else s 0) * (z / 3) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    have hrest :
        (∑ m ∈ Finset.range N, s (m + 1) * sphericalBesselOddKernel (m + 1) z 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp
    rw [hrest, zero_add]
    simp

/-- Explicit evaluation of the truncated NSBF characteristic function `D_{0,N}(k)` at `k = 0`. -/
theorem truncCharFuncD0_zero (n : ℝ → ℝ) (N : ℕ) (g s : ℕ → ℂ) :
    let δ := liouvilleDelta n
    let gTerm : ℂ := if N = 0 then 0 else g 0
    let sTerm : ℂ := if N = 0 then 0 else s 0
    truncCharFuncD0 n N g s 0 =
      ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) * (1 + gTerm) -
        (1 / ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) +
          ((derivWithin n (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ) /
            (4 * ((Real.rpow (n 1) (5 / 4 : ℝ) : ℝ) : ℂ))) *
          ((δ : ℂ) * (1 + sTerm / 3)) := by
  dsimp only
  rw [truncCharFuncD0_apply, charCoeffA_apply, charCoeffB_apply,
    nsbfPartialPhi_apply, nsbfPartialS_apply]
  simp only [complexSinc_zero, mul_one, Complex.cos_zero, zero_mul,
    sum_range_sphericalBesselJ_two_mul_zero, sum_range_sphericalBesselOddKernel_zero]
  ring

/-! ### Truncation Accuracy Indicators -/

/-- First NSBF truncation accuracy indicator
`ε_{1,N} = ‖∑_{m < N} g_m - ∑_{m < N} s_m‖` (Remark `RemarkEpsilon`, Equation `IndDirect`). -/
noncomputable def nsbfIndicator1 (N : ℕ) (g s : ℕ → ℂ) : ℝ :=
  ‖∑ m ∈ Finset.range N, g m - ∑ m ∈ Finset.range N, s m‖

@[simp]
theorem nsbfIndicator1_apply (N : ℕ) (g s : ℕ → ℂ) :
    nsbfIndicator1 N g s = ‖∑ m ∈ Finset.range N, g m - ∑ m ∈ Finset.range N, s m‖ := by
  simp [nsbfIndicator1]

/-- Second NSBF truncation accuracy indicator
`ε_{2,N}(ζ) = ‖∑_{m < N} g_m / ζ - ω(ζ)‖` (Remark `RemarkEpsilon`). -/
noncomputable def nsbfIndicator2 (N : ℕ) (g : ℕ → ℂ) (q : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ‖(∑ m ∈ Finset.range N, g m / (ζ : ℂ)) - nsbfOmega q ζ‖

@[simp]
theorem nsbfIndicator2_apply (N : ℕ) (g : ℕ → ℂ) (q : ℝ → ℝ) (ζ : ℝ) :
    nsbfIndicator2 N g q ζ = ‖(∑ m ∈ Finset.range N, g m / (ζ : ℂ)) - nsbfOmega q ζ‖ := by
  simp [nsbfIndicator2]

/-- Third NSBF truncation accuracy indicator
`ε_{3,N}(ζ) = ‖∑_{m < N} s_m / ζ - ω(ζ)‖` (Remark `RemarkEpsilon`). -/
noncomputable def nsbfIndicator3 (N : ℕ) (s : ℕ → ℂ) (q : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ‖(∑ m ∈ Finset.range N, s m / (ζ : ℂ)) - nsbfOmega q ζ‖

@[simp]
theorem nsbfIndicator3_apply (N : ℕ) (s : ℕ → ℂ) (q : ℝ → ℝ) (ζ : ℝ) :
    nsbfIndicator3 N s q ζ = ‖(∑ m ∈ Finset.range N, s m / (ζ : ℂ)) - nsbfOmega q ζ‖ := by
  simp [nsbfIndicator3]

/-- Convergence `ε_{2,N}(ζ) → 0` as `N → ∞` whenever `∑_{m < N} g_m / ζ → ω(ζ)`. -/
theorem tendsto_nsbfIndicator2_zero_of_tendsto {g : ℕ → ℂ} {q : ℝ → ℝ} {ζ : ℝ}
    (hg : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, g m / (ζ : ℂ)) atTop (nhds (nsbfOmega q ζ))) :
    Tendsto (fun N ↦ nsbfIndicator2 N g q ζ) atTop (nhds 0) := by
  simpa only [nsbfIndicator2_apply] using tendsto_iff_norm_sub_tendsto_zero.mp hg

/-- Convergence `ε_{3,N}(ζ) → 0` as `N → ∞` whenever `∑_{m < N} s_m / ζ → ω(ζ)`. -/
theorem tendsto_nsbfIndicator3_zero_of_tendsto {s : ℕ → ℂ} {q : ℝ → ℝ} {ζ : ℝ}
    (hs : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, s m / (ζ : ℂ)) atTop (nhds (nsbfOmega q ζ))) :
    Tendsto (fun N ↦ nsbfIndicator3 N s q ζ) atTop (nhds 0) := by
  simpa only [nsbfIndicator3_apply] using tendsto_iff_norm_sub_tendsto_zero.mp hs

/-- Convergence `ε_{1,N} → 0` as `N → ∞` when `ζ ≠ 0` and both partial sums `∑_{m < N} g_m / ζ`
and `∑_{m < N} s_m / ζ` converge to `ω(ζ)`. -/
theorem tendsto_nsbfIndicator1_zero_of_tendsto {g s : ℕ → ℂ} {q : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ≠ 0)
    (hg : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, g m / (ζ : ℂ)) atTop (nhds (nsbfOmega q ζ)))
    (hs : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, s m / (ζ : ℂ)) atTop (nhds (nsbfOmega q ζ))) :
    Tendsto (fun N ↦ nsbfIndicator1 N g s) atTop (nhds 0) := by
  have hζc : (ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hζ
  have hdiff :
      Tendsto
        (fun N ↦ (∑ m ∈ Finset.range N, g m / (ζ : ℂ)) - ∑ m ∈ Finset.range N, s m / (ζ : ℂ))
        atTop (nhds 0) := by
    simpa only [sub_self] using hg.sub hs
  have hmul :
      Tendsto (fun N ↦ ∑ m ∈ Finset.range N, g m - ∑ m ∈ Finset.range N, s m)
        atTop (nhds 0) := by
    have hmul0 := hdiff.mul_const (ζ : ℂ)
    rw [zero_mul] at hmul0
    refine hmul0.congr fun N ↦ ?_
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, div_mul_cancel₀ _ hζc]
  simpa only [nsbfIndicator1_apply, norm_zero] using hmul.norm

/-- Convergence `ε_{2,N}(ζ) → 0` as `N → ∞` whenever `∑_{m=0}^∞ g_m / ζ = ω(ζ)`. -/
theorem tendsto_nsbfIndicator2_zero {g : ℕ → ℂ} {q : ℝ → ℝ} {ζ : ℝ}
    (hg : HasSum (fun m ↦ g m / (ζ : ℂ)) (nsbfOmega q ζ)) :
    Tendsto (fun N ↦ nsbfIndicator2 N g q ζ) atTop (nhds 0) :=
  tendsto_nsbfIndicator2_zero_of_tendsto hg.tendsto_sum_nat

/-- Convergence `ε_{3,N}(ζ) → 0` as `N → ∞` whenever `∑_{m=0}^∞ s_m / ζ = ω(ζ)`. -/
theorem tendsto_nsbfIndicator3_zero {s : ℕ → ℂ} {q : ℝ → ℝ} {ζ : ℝ}
    (hs : HasSum (fun m ↦ s m / (ζ : ℂ)) (nsbfOmega q ζ)) :
    Tendsto (fun N ↦ nsbfIndicator3 N s q ζ) atTop (nhds 0) :=
  tendsto_nsbfIndicator3_zero_of_tendsto hs.tendsto_sum_nat

/-- Convergence `ε_{1,N} → 0` as `N → ∞` when `ζ ≠ 0` and both `∑ g_m / ζ` and `∑ s_m / ζ`
converge to `ω(ζ)`. -/
theorem tendsto_nsbfIndicator1_zero {g s : ℕ → ℂ} {q : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ≠ 0)
    (hg : HasSum (fun m ↦ g m / (ζ : ℂ)) (nsbfOmega q ζ))
    (hs : HasSum (fun m ↦ s m / (ζ : ℂ)) (nsbfOmega q ζ)) :
    Tendsto (fun N ↦ nsbfIndicator1 N g s) atTop (nhds 0) :=
  tendsto_nsbfIndicator1_zero_of_tendsto hζ hg.tendsto_sum_nat hs.tendsto_sum_nat

/-! ### Rouché's Theorem and Zero-Counting Approximation -/

/-- Rouché's theorem on closed balls (Theorem `Rouche`): if `f` and `g` are analytic on
`Metric.closedBall c R` and `‖g k‖ < ‖f k‖` on `Metric.sphere c R`, then `f` and `f + g` have the
same number of zeros (counted with multiplicity) in `Metric.ball c R`. -/
theorem rouche_ball {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hs : ∀ k ∈ Metric.sphere c R, ‖g k‖ < ‖f k‖) :
    (∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt f k) =
      ∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (fun w ↦ f w + g w) k :=
  TauCeti.rouche_add hf hg hs

/-- Zero-detection form of Rouché's theorem on closed balls: under `‖g k‖ < ‖f k‖` on
`Metric.sphere c R`, `f` has a zero in `Metric.ball c R` if and only if `f + g` does. -/
theorem rouche_ball_exists_eq_zero_iff {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hs : ∀ k ∈ Metric.sphere c R, ‖g k‖ < ‖f k‖) :
    (∃ k ∈ Metric.ball c R, f k = 0) ↔ ∃ k ∈ Metric.ball c R, f k + g k = 0 :=
  TauCeti.rouche_add_exists_eq_zero_iff hf hg hs

/-- Rouché's theorem on closed piecewise-`C¹` contours in open convex sets (Theorem `Rouche`):
if `f` and `g` are analytic on an open convex set `U` containing the closed piecewise-`C¹` contour
`γ` on `uIcc a b` and `‖g (γ t)‖ < ‖f (γ t)‖` for all `t ∈ uIcc a b`, then `f` and `f + g` have
the same winding-weighted zero count inside `γ`. -/
theorem rouche_contour {f g : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfS : ∀ k ∈ U, f k = 0 → k ∈ S) (hsumS : ∀ k ∈ U, f k + g k = 0 → k ∈ S)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hs : ∀ t ∈ uIcc a b, ‖g (γ t)‖ < ‖f (γ t)‖) :
    (∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k * (analyticOrderNatAt f k : ℂ)) =
      ∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
        (analyticOrderNatAt (fun w ↦ f w + g w) k : ℂ) := by
  have hnull : TauCeti.Contour.IsNullHomologous γ a b U :=
    TauCeti.Contour.isNullHomologous_of_starConvex
      (hconv.starConvex (hγU a left_mem_uIcc)) hγ hclosed hγU
  exact TauCeti.rouche_add_nullHomologous hU hf hg hfS hsumS hγ hγU hclosed hnull hs

/-- Openness of the horizontal strip `{k : ℂ | |k.im| < C}`. -/
theorem isOpen_horizontalStrip (C : ℝ) : IsOpen {k : ℂ | |k.im| < C} :=
  isOpen_Iio.preimage Complex.continuous_im.abs

/-- Convexity of the horizontal strip `{k : ℂ | |k.im| < C}`. -/
theorem convex_horizontalStrip (C : ℝ) : Convex ℝ {k : ℂ | |k.im| < C} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp [Complex.add_im, Complex.real_smul]
  rw [him]
  have htri : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  refine htri.trans_lt ?_
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy
  · have h1 : a * |x.im| < a * C := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * |y.im| ≤ b * C := mul_le_mul_of_nonneg_left hy.le hb
    calc
      a * |x.im| + b * |y.im| < a * C + b * C := add_lt_add_of_lt_of_le h1 h2
      _ = (a + b) * C := by ring
      _ = C := by rw [hab, one_mul]

/-- Zero-counting approximation on balls (Proposition `approxProp`): if `D₀` is analytic on
`Metric.closedBall c R ⊆ {k : ℂ | |k.im| < C}`, `‖D₀ k - D_{0,N}(k)‖ < ε` on the strip, and
`ε < ‖D_{0,N}(k)‖` on `Metric.sphere c R`, then `D₀` and `D_{0,N}` have the same number of zeros
(counted with multiplicity) inside `Metric.ball c R`. -/
theorem approxProp_ball {D0 : ℂ → ℂ} {n : ℝ → ℝ} {N : ℕ} {g s : ℕ → ℂ}
    {C ε : ℝ} {c : ℂ} {R : ℝ}
    (hD0 : AnalyticOnNhd ℂ D0 (Metric.closedBall c R))
    (hsub : Metric.closedBall c R ⊆ {k : ℂ | |k.im| < C})
    (happrox : ∀ k : ℂ, |k.im| < C → ‖D0 k - truncCharFuncD0 n N g s k‖ < ε)
    (hsphere : ∀ k ∈ Metric.sphere c R, ε < ‖truncCharFuncD0 n N g s k‖) :
    (∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt D0 k) =
      ∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (truncCharFuncD0 n N g s) k := by
  have hDN : AnalyticOnNhd ℂ (truncCharFuncD0 n N g s) (Metric.closedBall c R) :=
    fun k _ ↦ (differentiable_truncCharFuncD0 n N g s).analyticAt k
  have hdiff : AnalyticOnNhd ℂ (fun k ↦ D0 k - truncCharFuncD0 n N g s k) (Metric.closedBall c R) :=
    hD0.sub hDN
  have hs : ∀ k ∈ Metric.sphere c R,
      ‖D0 k - truncCharFuncD0 n N g s k‖ < ‖truncCharFuncD0 n N g s k‖ := by
    intro k hk
    have hkStrip : |k.im| < C := hsub (Metric.sphere_subset_closedBall hk)
    exact (happrox k hkStrip).trans (hsphere k hk)
  have hrouche := rouche_ball hDN hdiff hs
  have hsum : (fun w ↦ truncCharFuncD0 n N g s w + (D0 w - truncCharFuncD0 n N g s w)) = D0 := by
    ext w
    ring
  rw [hsum] at hrouche
  exact hrouche.symm

/-- Existence of a zero in `Metric.ball c R` for `D₀` vs `D_{0,N}` under the uniform strip
approximation bound (Proposition `approxProp`). -/
theorem approxProp_ball_exists_eq_zero_iff {D0 : ℂ → ℂ} {n : ℝ → ℝ} {N : ℕ} {g s : ℕ → ℂ}
    {C ε : ℝ} {c : ℂ} {R : ℝ}
    (hD0 : AnalyticOnNhd ℂ D0 (Metric.closedBall c R))
    (hsub : Metric.closedBall c R ⊆ {k : ℂ | |k.im| < C})
    (happrox : ∀ k : ℂ, |k.im| < C → ‖D0 k - truncCharFuncD0 n N g s k‖ < ε)
    (hsphere : ∀ k ∈ Metric.sphere c R, ε < ‖truncCharFuncD0 n N g s k‖) :
    (∃ k ∈ Metric.ball c R, D0 k = 0) ↔ ∃ k ∈ Metric.ball c R, truncCharFuncD0 n N g s k = 0 := by
  have hDN : AnalyticOnNhd ℂ (truncCharFuncD0 n N g s) (Metric.closedBall c R) :=
    fun k _ ↦ (differentiable_truncCharFuncD0 n N g s).analyticAt k
  have hdiff : AnalyticOnNhd ℂ (fun k ↦ D0 k - truncCharFuncD0 n N g s k) (Metric.closedBall c R) :=
    hD0.sub hDN
  have hs : ∀ k ∈ Metric.sphere c R,
      ‖D0 k - truncCharFuncD0 n N g s k‖ < ‖truncCharFuncD0 n N g s k‖ := by
    intro k hk
    have hkStrip : |k.im| < C := hsub (Metric.sphere_subset_closedBall hk)
    exact (happrox k hkStrip).trans (hsphere k hk)
  have hrouche := rouche_ball_exists_eq_zero_iff hDN hdiff hs
  simp only [add_sub_cancel] at hrouche
  exact hrouche.symm

/-- Zero-counting approximation along closed piecewise-`C¹` contours inside an open convex set
`U ⊆ {k : ℂ | |k.im| < C}` (Proposition `approxProp`, Remarks `RemarkPrincipleAlg` and
`RemarkSplines`): when `‖D₀(k) - D_{0,N}(k)‖ < ε` on the strip and `ε < ‖D_{0,N}(γ(t))‖` along
`γ`, `D₀` and `D_{0,N}` have the same winding-weighted number of zeros enclosed by `γ`. -/
theorem approxProp_contour {D0 : ℂ → ℂ} {n : ℝ → ℝ} {N : ℕ} {g s : ℕ → ℂ}
    {C ε : ℝ} {U : Set ℂ} {S : Finset ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hUC : U ⊆ {k : ℂ | |k.im| < C})
    (hD0 : AnalyticOnNhd ℂ D0 U)
    (happrox : ∀ k : ℂ, |k.im| < C → ‖D0 k - truncCharFuncD0 n N g s k‖ < ε)
    (hD0S : ∀ k ∈ U, D0 k = 0 → k ∈ S)
    (hDN_S : ∀ k ∈ U, truncCharFuncD0 n N g s k = 0 → k ∈ S)
    (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b)
    (hγBound : ∀ t ∈ uIcc a b, ε < ‖truncCharFuncD0 n N g s (γ t)‖) :
    (∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k * (analyticOrderNatAt D0 k : ℂ)) =
      ∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
        (analyticOrderNatAt (truncCharFuncD0 n N g s) k : ℂ) := by
  have hDN : AnalyticOnNhd ℂ (truncCharFuncD0 n N g s) U :=
    fun k _ ↦ (differentiable_truncCharFuncD0 n N g s).analyticAt k
  have hdiff : AnalyticOnNhd ℂ (fun k ↦ D0 k - truncCharFuncD0 n N g s k) U :=
    hD0.sub hDN
  have hsumS : ∀ k ∈ U,
      truncCharFuncD0 n N g s k + (D0 k - truncCharFuncD0 n N g s k) = 0 → k ∈ S := by
    intro k hk hzero
    have hD0k : D0 k = 0 := by
      calc
        D0 k = truncCharFuncD0 n N g s k + (D0 k - truncCharFuncD0 n N g s k) := by ring
        _ = 0 := hzero
    exact hD0S k hk hD0k
  have hs : ∀ t ∈ uIcc a b,
      ‖D0 (γ t) - truncCharFuncD0 n N g s (γ t)‖ < ‖truncCharFuncD0 n N g s (γ t)‖ :=
    fun t ht ↦ (happrox (γ t) (hUC (hγU t ht))).trans (hγBound t ht)
  have hrouche :=
    rouche_contour hU hconv hDN hdiff hDN_S hsumS hγ hγU hclosed hs
  have hsum : (fun w ↦ truncCharFuncD0 n N g s w + (D0 w - truncCharFuncD0 n N g s w)) = D0 := by
    ext w
    ring
  rw [hsum] at hrouche
  exact hrouche.symm

end

end Papers.arxiv_2507_16554
