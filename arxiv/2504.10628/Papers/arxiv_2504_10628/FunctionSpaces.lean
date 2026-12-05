module

public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2504_10628.FourierEstimates
public import Papers.arxiv_2504_10628.WeakDerivatives1D
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial $H^6(\mathbb{R})$ and Space-Time $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ Spaces

This module formalizes the spatial Sobolev space $H^6(\mathbb{R})$
and the anisotropic space-time Sobolev space $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ from
Section 1 of Efendiev–Vougalter (`arXiv:2504.10628`).

## Main declarations

* `SpaceH6`, `h6Value`, `h6Deriv6`, `h6Deriv1` — spatial Sobolev space $H^6(\mathbb{R})$ on
  `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 6` and its canonical trace/derivative operators.
* `h6PaperNormSq`, `h6PaperNorm`, `h6PaperNorm_le_sqrt_two_mul_norm`,
  `norm_sq_le_seven_mul_h6PaperNormSq` — the paper norm
  $\|\phi\|_{H^6(\mathbb{R})}^2 = \|\phi\|_{L^2(\mathbb{R})}^2 +
  \|\phi^{(6)}\|_{L^2(\mathbb{R})}^2$ and its equivalence with the standard
  $W^{6,2}(\mathbb{R})$ norm.
* `MemSpaceH6`, `memSpaceH6_h6Value` — function-level characterization `\label{ss}` on
  `SpaceH6`.
* `μStrip`, `μStrip_def`, `μStrip_eq_restrict`, `StripTriple`, `IsWeakSpaceTimeDeriv6AndTime`,
  `W162` — the space-time Sobolev space $W^{1,(6,2)}(\mathbb{R} \times [0, T])$
  realized as a complete real Hilbert space (`ClosedSubmodule ℝ (StripTriple T)`) with exact norm
  identity $\|u\|_{W^{1,(6,2)}(\mathbb{R} \times [0, T])}^2 =
    \|\partial_t u\|_{L^2}^2 + \|\partial_x^6 u\|_{L^2}^2 + \|u\|_{L^2}^2$.
* `norm_sq_lp_strip_eq_intervalIntegral`, `μHalfSpace`, `μHalfSpace_def`,
  `μHalfSpace_eq_restrict`, `IsGlobalW162Loc`, `IsGlobalW162` — slicewise Fubini $L^2$ identity
  and global space-time regularity predicates on $\mathbb{R} \times \mathbb{R}^+$.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Section 1:
  * `\label{ss}`: `SpaceH6`, `MemSpaceH6`, `memSpaceH6_h6Value`.
  * `\label{n}`: `h6PaperNormSq`, `h6PaperNorm`.
  * `\label{142}`: `W162`, `IsWeakSpaceTimeDeriv6AndTime`.
  * `\label{142n}`: `W162.norm_sq_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Spatial Sobolev Space $H^6(\mathbb{R})$ -/

/-- Canonical carrier for the spatial Sobolev space $H^6(\mathbb{R}) = W^{6,2}(\mathbb{R})$. -/
abbrev SpaceH6 := TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 6

/-- Canonical $L^2(\mathbb{R})$ value embedding $H^6(\mathbb{R}) \to L^2(\mathbb{R})$. -/
abbrev h6Value := TauCeti.wkpValue1D 6

/-- Sixth-order weak spatial derivative $\frac{d^6}{dx^6} : H^6(\mathbb{R}) \to L^2(\mathbb{R})$. -/
abbrev h6Deriv6 := TauCeti.wkpIterDeriv1D 6 6 le_rfl

/-- First-order weak spatial derivative $\frac{d}{dx} : H^6(\mathbb{R}) \to L^2(\mathbb{R})$. -/
abbrev h6Deriv1 := TauCeti.wkpIterDeriv1D 1 6 (by decide)

/-- Squared $H^6(\mathbb{R})$ norm:
$\|\phi\|_{H^6(\mathbb{R})}^2 := \|\phi\|_{L^2(\mathbb{R})}^2 +
\|\phi^{(6)}\|_{L^2(\mathbb{R})}^2$. -/
@[expose] def h6PaperNormSq (u : SpaceH6) : ℝ :=
  ‖h6Value u‖ ^ 2 + ‖h6Deriv6 u‖ ^ 2

/-- Paper norm $\|\phi\|_{H^6(\mathbb{R})}$. -/
@[expose] def h6PaperNorm (u : SpaceH6) : ℝ :=
  Real.sqrt (h6PaperNormSq u)

lemma h6PaperNormSq_nonneg (u : SpaceH6) : 0 ≤ h6PaperNormSq u := by
  dsimp only [h6PaperNormSq]
  positivity

@[simp]
lemma sq_h6PaperNorm (u : SpaceH6) : h6PaperNorm u ^ 2 = h6PaperNormSq u :=
  Real.sq_sqrt (h6PaperNormSq_nonneg u)

lemma h6PaperNorm_nonneg (u : SpaceH6) : 0 ≤ h6PaperNorm u :=
  Real.sqrt_nonneg _

/-- Upper comparison between `h6PaperNorm` and the canonical `TauCeti.Wkp` norm. -/
theorem h6PaperNorm_le_sqrt_two_mul_norm (u : SpaceH6) :
    h6PaperNorm u ≤ Real.sqrt 2 * ‖u‖ := by
  have hval : ‖h6Value u‖ ≤ ‖u‖ := by
    rw [TauCeti.norm_wkpValue1D]
    exact TauCeti.Wkp.norm_value_le 6 u
  have hd6 : ‖h6Deriv6 u‖ ≤ ‖u‖ := by
    rw [TauCeti.norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient 5 u]
    exact TauCeti.Wkp.norm_iteratedGradient_le 5 u
  have hsq : h6PaperNormSq u ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    dsimp only [h6PaperNormSq]
    nlinarith [norm_nonneg (h6Value u), norm_nonneg (h6Deriv6 u), norm_nonneg u]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma real_pow_two_mul_le_one_add_pow_twelve (y : ℝ) {j : ℕ} (hj : j ≤ 6) :
    y ^ (2 * j) ≤ 1 + y ^ (2 * 6) := by
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  rw [pow_mul, pow_mul]
  rcases le_total (y ^ 2) 1 with hle | hgt
  · have hpow : (y ^ 2) ^ j ≤ (1 : ℝ) ^ j := pow_le_pow_left₀ hy2 hle j
    rw [one_pow] at hpow
    linarith [pow_nonneg hy2 6]
  · have hpow : (y ^ 2) ^ j ≤ (y ^ 2) ^ 6 := pow_le_pow_right₀ hgt hj
    linarith

/-- Each intermediate spatial derivative `j ≤ 6` in $H^6(\mathbb{R})$ is bounded in $L^2$ by
`h6PaperNormSq`. -/
theorem norm_sq_wkpIterDeriv1D_le_h6PaperNormSq (u : SpaceH6) {j : ℕ} (hj : j ≤ 6) :
    ‖TauCeti.wkpIterDeriv1D j 6 hj u‖ ^ 2 ≤ h6PaperNormSq u := by
  have h0eq : ‖h6Value u‖ ^ 2 =
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * 0) * ‖TauCeti.wkpFourier1D 6 u ξ‖ ^ 2 := by
    dsimp only [h6Value]
    rw [← TauCeti.wkpIterDeriv1D_zero 6 (Nat.zero_le 6),
      TauCeti.norm_sq_wkpIterDeriv1D_eq_integral 0 6 (Nat.zero_le 6) u]
  have h6eq : ‖h6Deriv6 u‖ ^ 2 =
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * 6) * ‖TauCeti.wkpFourier1D 6 u ξ‖ ^ 2 := by
    dsimp only [h6Deriv6]
    exact TauCeti.norm_sq_wkpIterDeriv1D_eq_integral 6 6 _ u
  have hint0 : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi * ξ) ^ (2 * 0) * ‖TauCeti.wkpFourier1D 6 u ξ‖ ^ 2) volume := by
    have h0 := (Lp.memLp (TauCeti.wkpFourier1D 6 u)).norm.integrable_sq
    simpa [mul_zero, pow_zero, one_mul] using h0
  have hint6 : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi * ξ) ^ (2 * 6) * ‖TauCeti.wkpFourier1D 6 u ξ‖ ^ 2) volume := by
    have h6 := (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
      (Complex.ofRealCLM.compLp (TauCeti.wkpIterDeriv1D 6 6 le_rfl u)))).norm.integrable_sq
    refine h6.congr ?_
    filter_upwards [TauCeti.fourier_wkpIterDeriv1D_ae 6 6 le_rfl u] with ξ hξ
    have hnorm : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = |2 * Real.pi * ξ| := by
      rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hξ, norm_mul, norm_pow, hnorm, mul_pow, ← pow_mul, mul_comm 6 2, pow_mul, sq_abs,
      ← pow_mul]
  have hsum : h6PaperNormSq u = ∫ ξ : ℝ,
      ((2 * Real.pi * ξ) ^ (2 * 0) * ‖TauCeti.wkpFourier1D 6 u ξ‖ ^ 2 +
       (2 * Real.pi * ξ) ^ (2 * 6) * ‖TauCeti.wkpFourier1D 6 u ξ‖ ^ 2) := by
    rw [integral_add hint0 hint6, ← h0eq, ← h6eq]
    rfl
  rw [TauCeti.norm_sq_wkpIterDeriv1D_eq_integral j 6 hj u, hsum]
  refine integral_mono_of_nonneg
    (.of_forall fun ξ ↦
      mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (sq_nonneg _))
    (hint0.add hint6) (.of_forall fun ξ ↦ ?_)
  simp only [mul_zero, pow_zero, one_mul]
  have hle := real_pow_two_mul_le_one_add_pow_twelve (2 * Real.pi * ξ) hj
  nlinarith [sq_nonneg ‖TauCeti.wkpFourier1D 6 u ξ‖]

/-- Lower comparison showing equivalence between the paper norm `h6PaperNorm` and
the canonical `TauCeti.Wkp` norm on $H^6(\mathbb{R})$. -/
theorem norm_sq_le_seven_mul_h6PaperNormSq (u : SpaceH6) :
    ‖u‖ ^ 2 ≤ 7 * h6PaperNormSq u := by
  have h0 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 5 u
  have h1 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 4
    (TauCeti.Wkp.lowerOrder 5 u)
  have h2 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 3
    (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u))
  have h3 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 2
    (TauCeti.Wkp.lowerOrder 3 (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u)))
  have h4 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1
    (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3
      (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u))))
  have h5 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
    (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3
      (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u)))))
  have hg6 : ‖TauCeti.Wkp.iteratedGradient 5 u‖ ^ 2 ≤ h6PaperNormSq u := by
    rw [← TauCeti.norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient 5 u]
    exact norm_sq_wkpIterDeriv1D_le_h6PaperNormSq u le_rfl
  have hg5 : ‖TauCeti.Wkp.iteratedGradient 4 (TauCeti.Wkp.lowerOrder 5 u)‖ ^ 2 ≤
      h6PaperNormSq u := by
    rw [← TauCeti.norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient 4 _,
      TauCeti.wkpIterDeriv1D_lowerOrder 5 5 le_rfl u]
    exact norm_sq_wkpIterDeriv1D_le_h6PaperNormSq u (by decide)
  have hg4 : ‖TauCeti.Wkp.iteratedGradient 3
      (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u))‖ ^ 2 ≤ h6PaperNormSq u := by
    rw [← TauCeti.norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient 3 _,
      TauCeti.wkpIterDeriv1D_lowerOrder 4 4 le_rfl _,
      TauCeti.wkpIterDeriv1D_lowerOrder 4 5 (by decide) u]
    exact norm_sq_wkpIterDeriv1D_le_h6PaperNormSq u (by decide)
  have hg3 : ‖TauCeti.Wkp.iteratedGradient 2
      (TauCeti.Wkp.lowerOrder 3 (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u)))‖ ^ 2 ≤
      h6PaperNormSq u := by
    rw [← TauCeti.norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient 2 _,
      TauCeti.wkpIterDeriv1D_lowerOrder 3 3 le_rfl _,
      TauCeti.wkpIterDeriv1D_lowerOrder 3 4 (by decide) _,
      TauCeti.wkpIterDeriv1D_lowerOrder 3 5 (by decide) u]
    exact norm_sq_wkpIterDeriv1D_le_h6PaperNormSq u (by decide)
  have hg2 : ‖TauCeti.Wkp.iteratedGradient 1
      (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3
        (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u))))‖ ^ 2 ≤ h6PaperNormSq u := by
    rw [← TauCeti.norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient 1 _,
      TauCeti.wkpIterDeriv1D_lowerOrder 2 2 le_rfl _,
      TauCeti.wkpIterDeriv1D_lowerOrder 2 3 (by decide) _,
      TauCeti.wkpIterDeriv1D_lowerOrder 2 4 (by decide) _,
      TauCeti.wkpIterDeriv1D_lowerOrder 2 5 (by decide) u]
    exact norm_sq_wkpIterDeriv1D_le_h6PaperNormSq u (by decide)
  have hg1 : ‖TauCeti.Wkp.iteratedGradient 0
      (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3
        (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u)))))‖ ^ 2 ≤ h6PaperNormSq u := by
    rw [← TauCeti.norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient 0 _,
      TauCeti.wkpIterDeriv1D_lowerOrder 1 1 le_rfl _,
      TauCeti.wkpIterDeriv1D_lowerOrder 1 2 (by decide) _,
      TauCeti.wkpIterDeriv1D_lowerOrder 1 3 (by decide) _,
      TauCeti.wkpIterDeriv1D_lowerOrder 1 4 (by decide) _,
      TauCeti.wkpIterDeriv1D_lowerOrder 1 5 (by decide) u]
    exact norm_sq_wkpIterDeriv1D_le_h6PaperNormSq u (by decide)
  have hg0 : ‖TauCeti.Wkp.lowerOrder 0
      (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3
        (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u)))))‖ ^ 2 ≤ h6PaperNormSq u := by
    let u0 := TauCeti.Wkp.lowerOrder 0
      (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3
        (TauCeti.Wkp.lowerOrder 4 (TauCeti.Wkp.lowerOrder 5 u)))))
    have hval0 : ‖u0‖ = ‖TauCeti.wkpValue1D 6 u‖ := by
      rw [← TauCeti.Wkp.value_zero u0, ← TauCeti.norm_wkpValue1D 0 u0]
      dsimp only [u0]
      rw [TauCeti.wkpValue1D_lowerOrder, TauCeti.wkpValue1D_lowerOrder,
        TauCeti.wkpValue1D_lowerOrder, TauCeti.wkpValue1D_lowerOrder,
        TauCeti.wkpValue1D_lowerOrder, TauCeti.wkpValue1D_lowerOrder]
    change ‖u0‖ ^ 2 ≤ h6PaperNormSq u
    rw [hval0, ← TauCeti.wkpIterDeriv1D_zero 6 (Nat.zero_le 6)]
    exact norm_sq_wkpIterDeriv1D_le_h6PaperNormSq u (Nat.zero_le 6)
  linarith

/-- Explicit function-level characterization of $H^6(\mathbb{R})$:
$\phi \in L^2(\mathbb{R})$ with weak sixth derivative $\frac{d^6\phi}{dx^6} \in L^2(\mathbb{R})$. -/
def MemSpaceH6 (φ : ℝ → ℝ) : Prop :=
  MemLp φ 2 (volume : Measure ℝ) ∧
    ∃ d6 : ℝ → ℝ, HasWeakIterDeriv1D 6 φ d6 ∧ MemLp d6 2 (volume : Measure ℝ)

/-- Every `u : SpaceH6` satisfies `MemSpaceH6 (h6Value u)` with weak 6th derivative `h6Deriv6 u`. -/
theorem memSpaceH6_h6Value (u : SpaceH6) :
    MemSpaceH6 (h6Value u) := by
  let u1 := TauCeti.wkpDeriv1D 5 u
  let u2 := TauCeti.wkpDeriv1D 4 u1
  let u3 := TauCeti.wkpDeriv1D 3 u2
  let u4 := TauCeti.wkpDeriv1D 2 u3
  let u5 := TauCeti.wkpDeriv1D 1 u4
  let u6 := TauCeti.wkpDeriv1D 0 u5
  have h6eq : h6Deriv6 u = TauCeti.wkpValue1D 0 u6 := by
    change TauCeti.wkpIterDeriv1D 6 6 le_rfl u = _
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero]
  refine ⟨Lp.memLp (h6Value u), h6Deriv6 u, ?_, Lp.memLp (h6Deriv6 u)⟩
  rw [hasWeakIterDeriv1D_succ_iff]
  refine ⟨TauCeti.wkpValue1D 5 u1, TauCeti.hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 5 u, ?_⟩
  rw [hasWeakIterDeriv1D_succ_iff]
  refine ⟨TauCeti.wkpValue1D 4 u2, TauCeti.hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 4 u1, ?_⟩
  rw [hasWeakIterDeriv1D_succ_iff]
  refine ⟨TauCeti.wkpValue1D 3 u3, TauCeti.hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 3 u2, ?_⟩
  rw [hasWeakIterDeriv1D_succ_iff]
  refine ⟨TauCeti.wkpValue1D 2 u4, TauCeti.hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 2 u3, ?_⟩
  rw [hasWeakIterDeriv1D_succ_iff]
  refine ⟨TauCeti.wkpValue1D 1 u5, TauCeti.hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 1 u4, ?_⟩
  rw [hasWeakIterDeriv1D_succ_iff]
  refine ⟨TauCeti.wkpValue1D 0 u6, TauCeti.hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 0 u5, ?_⟩
  rw [hasWeakIterDeriv1D_zero_iff, h6eq]

/-! ### 2. Space-Time Sobolev Space $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ -/

/-- Product Lebesgue measure on the space-time strip $\mathbb{R} \times [0, T]$ (modeled via
$\mathbb{R} \times (0, T]$; endpoints have measure zero). -/
@[expose] def μStrip (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))

/-- Definitional unfolding of `μStrip`. -/
theorem μStrip_def (T : ℝ) :
    μStrip T = (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
  rfl

/-- Product restriction form of `μStrip`. -/
theorem μStrip_eq_restrict (T : ℝ) :
    μStrip T = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Set.Ioc 0 T) := by
  rw [μStrip_def, ← Measure.prod_restrict, Measure.restrict_univ]

instance instIsFiniteMeasureOnCompactsμStrip (T : ℝ) :
    IsFiniteMeasureOnCompacts (μStrip T) := by
  unfold μStrip
  infer_instance

/-- Ambient $\ell^2$ triple space $L^2(\mathbb{R}\times[0,T]) \times L^2(\mathbb{R}\times[0,T])
\times L^2(\mathbb{R}\times[0,T])$ representing $(u, \partial_x^6 u, \partial_t u)$. -/
abbrev StripTriple (T : ℝ) :=
  WithLp 2 (Lp ℝ 2 (μStrip T) × WithLp 2 (Lp ℝ 2 (μStrip T) × Lp ℝ 2 (μStrip T)))

/-- Weak space-time derivative compatibility for `(u, u6, ut)` on $\mathbb{R} \times (0, T)$:
$\partial_x^6 u = u_6$ and $\partial_t u = u_t$ in the sense of distributions against
$C_c^\infty(\mathbb{R} \times (0, T))$. -/
@[expose] def IsWeakSpaceTimeDeriv6AndTime (T : ℝ) (u u6 ut : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ,
    ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T →
    (∫ p : ℝ × ℝ, u p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T) =
      ∫ p : ℝ × ℝ, u6 p * φ p ∂(μStrip T)) ∧
    (∫ p : ℝ × ℝ, u p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T) =
      -∫ p : ℝ × ℝ, ut p * φ p ∂(μStrip T))

private lemma integrable_mul_of_memLp_of_continuous_hasCompactSupport
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasureOnCompacts μ] {v ψ : ℝ × ℝ → ℝ} (hv : MemLp v 2 μ)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun p : ℝ × ℝ ↦ v p * ψ p) μ := by
  have hψ_mem : MemLp ψ 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable]
    have hsupp2 : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖ψ p‖ ^ 2) :=
      hψ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
    exact (hψ_cont.norm.pow 2).integrable_of_hasCompactSupport hsupp2
  exact hv.integrable_mul hψ_mem

private lemma continuous_integral_mul_of_continuous_hasCompactSupport
    (T : ℝ) {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Continuous (fun f : Lp ℝ 2 (μStrip T) ↦ ∫ p : ℝ × ℝ, f p * ψ p ∂(μStrip T)) := by
  have hψ_mem : MemLp ψ 2 (μStrip T) := by
    rw [memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable]
    have hsupp2 : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖ψ p‖ ^ 2) :=
      hψ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
    exact (hψ_cont.norm.pow 2).integrable_of_hasCompactSupport hsupp2
  let g : Lp ℝ 2 (μStrip T) := hψ_mem.toLp ψ
  have heq : (fun f : Lp ℝ 2 (μStrip T) ↦ ∫ p : ℝ × ℝ, f p * ψ p ∂(μStrip T)) =
      fun f : Lp ℝ 2 (μStrip T) ↦ ⟪g, f⟫_ℝ := by
    ext f
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq]
  exact Continuous.inner continuous_const continuous_id

private lemma contDiff_deriv_fst_param {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ φ (x, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ φ (x, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0) := by
    ext ⟨x, t⟩
    have hf := ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt
    have hg : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact (hf.comp_hasDerivAt x hg).deriv
  rw [heq]
  exact (hφ.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).clm_apply contDiff_const

private lemma contDiff_iteratedDeriv_fst :
    ∀ (n : ℕ) {φ : ℝ × ℝ → ℝ}, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun x : ℝ ↦ φ (x, p.2)) p.1)
  | 0, _, hφ => by simpa [iteratedDeriv_zero] using hφ
  | n + 1, φ, hφ => by
      have ih := contDiff_iteratedDeriv_fst n (contDiff_deriv_fst_param hφ)
      simpa [iteratedDeriv_succ'] using ih

private lemma continuous_iteratedDeriv_fst {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun x : ℝ ↦ φ (x, p.2)) p.1) :=
  (contDiff_iteratedDeriv_fst n hφ).continuous

private lemma hasCompactSupport_iteratedDeriv_fst {φ : ℝ × ℝ → ℝ}
    (hφ_supp : HasCompactSupport φ) (n : ℕ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun x : ℝ ↦ φ (x, p.2)) p.1) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun ⟨x, t⟩ hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : (fun y : ℝ ↦ φ (y, t)) =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
    have hnhds : (fun y : ℝ ↦ (y, t)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hnot)
    filter_upwards [hnhds] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd0 : iteratedDeriv n (fun y : ℝ ↦ φ (y, t)) x = 0 := by
    rw [hzero.iteratedDeriv_eq]; simp
  exact hx hd0

private lemma continuous_deriv_snd {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1) := by
    ext ⟨x, t⟩
    have hf := ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hf.comp_hasDerivAt t hg).deriv
  rw [heq]
  exact ((hφ.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).clm_apply contDiff_const).continuous

private lemma hasCompactSupport_deriv_snd {φ : ℝ × ℝ → ℝ}
    (hφ_supp : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun ⟨x, t⟩ hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : (fun s : ℝ ↦ φ (x, s)) =ᶠ[𝓝 t] 0 := by
    have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
    have hnhds : (fun s : ℝ ↦ (x, s)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 t :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hnot)
    filter_upwards [hnhds] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  have hd0 : deriv (fun s : ℝ ↦ φ (x, s)) t = 0 := by
    rw [hzero.deriv_eq]; simp
  exact hx hd0

/-- Submodule of `StripTriple T` consisting of triples `(u, u6, ut)` satisfying weak derivative
compatibility. -/
@[expose] def w162Submodule (T : ℝ) : Submodule ℝ (StripTriple T) where
  carrier := { z : StripTriple T |
    IsWeakSpaceTimeDeriv6AndTime T z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2 }
  zero_mem' φ _ _ _ := by
    constructor
    · simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]
      have h1 : (fun p : ℝ × ℝ ↦ (0 : Lp ℝ 2 (μStrip T)) p *
          iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) =ᵐ[μStrip T] 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (μStrip T)] with p hp
        rw [hp, Pi.zero_apply, zero_mul]
      have h2 : (fun p : ℝ × ℝ ↦ (0 : Lp ℝ 2 (μStrip T)) p * φ p) =ᵐ[μStrip T] 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (μStrip T)] with p hp
        rw [hp, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae h1, integral_congr_ae h2]
    · simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]
      have h1 : (fun p : ℝ × ℝ ↦ (0 : Lp ℝ 2 (μStrip T)) p *
          deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) =ᵐ[μStrip T] 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (μStrip T)] with p hp
        rw [hp, Pi.zero_apply, zero_mul]
      have h2 : (fun p : ℝ × ℝ ↦ (0 : Lp ℝ 2 (μStrip T)) p * φ p) =ᵐ[μStrip T] 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (μStrip T)] with p hp
        rw [hp, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae h1, integral_congr_ae h2]
      simp
  add_mem' {z₁ z₂} hz₁ hz₂ φ hφ hsupp htsupp := by
    obtain ⟨h1_x, h1_t⟩ := hz₁ φ hφ hsupp htsupp
    obtain ⟨h2_x, h2_t⟩ := hz₂ φ hφ hsupp htsupp
    have hφ_cont := hφ.continuous
    have hd6_cont := continuous_iteratedDeriv_fst hφ 6
    have hd6_supp := hasCompactSupport_iteratedDeriv_fst hsupp 6
    have hdt_cont := continuous_deriv_snd hφ
    have hdt_supp := hasCompactSupport_deriv_snd hsupp
    constructor
    · have hL : (fun p : ℝ × ℝ ↦ (z₁ + z₂).ofLp.1 p *
          iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦ z₁.ofLp.1 p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 +
            z₂.ofLp.1 p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 := by
        filter_upwards [Lp.coeFn_add z₁.ofLp.1 z₂.ofLp.1] with p hp
        change (z₁.ofLp.1 + z₂.ofLp.1) p * _ = _
        rw [hp, Pi.add_apply, add_mul]
      have hR : (fun p : ℝ × ℝ ↦ (z₁ + z₂).ofLp.2.ofLp.1 p * φ p) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦ z₁.ofLp.2.ofLp.1 p * φ p + z₂.ofLp.2.ofLp.1 p * φ p := by
        filter_upwards [Lp.coeFn_add z₁.ofLp.2.ofLp.1 z₂.ofLp.2.ofLp.1] with p hp
        change (z₁.ofLp.2.ofLp.1 + z₂.ofLp.2.ofLp.1) p * _ = _
        rw [hp, Pi.add_apply, add_mul]
      rw [integral_congr_ae hL, integral_congr_ae hR,
        integral_add (integrable_mul_of_memLp_of_continuous_hasCompactSupport
          (Lp.memLp _) hd6_cont hd6_supp)
          (integrable_mul_of_memLp_of_continuous_hasCompactSupport
            (Lp.memLp _) hd6_cont hd6_supp),
        integral_add (integrable_mul_of_memLp_of_continuous_hasCompactSupport
          (Lp.memLp _) hφ_cont hsupp)
          (integrable_mul_of_memLp_of_continuous_hasCompactSupport
            (Lp.memLp _) hφ_cont hsupp),
        h1_x, h2_x]
    · have hL : (fun p : ℝ × ℝ ↦ (z₁ + z₂).ofLp.1 p *
          deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦ z₁.ofLp.1 p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 +
            z₂.ofLp.1 p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 := by
        filter_upwards [Lp.coeFn_add z₁.ofLp.1 z₂.ofLp.1] with p hp
        change (z₁.ofLp.1 + z₂.ofLp.1) p * _ = _
        rw [hp, Pi.add_apply, add_mul]
      have hR : (fun p : ℝ × ℝ ↦ (z₁ + z₂).ofLp.2.ofLp.2 p * φ p) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦ z₁.ofLp.2.ofLp.2 p * φ p + z₂.ofLp.2.ofLp.2 p * φ p := by
        filter_upwards [Lp.coeFn_add z₁.ofLp.2.ofLp.2 z₂.ofLp.2.ofLp.2] with p hp
        change (z₁.ofLp.2.ofLp.2 + z₂.ofLp.2.ofLp.2) p * _ = _
        rw [hp, Pi.add_apply, add_mul]
      rw [integral_congr_ae hL, integral_congr_ae hR,
        integral_add (integrable_mul_of_memLp_of_continuous_hasCompactSupport
          (Lp.memLp _) hdt_cont hdt_supp)
          (integrable_mul_of_memLp_of_continuous_hasCompactSupport
            (Lp.memLp _) hdt_cont hdt_supp),
        integral_add (integrable_mul_of_memLp_of_continuous_hasCompactSupport
          (Lp.memLp _) hφ_cont hsupp)
          (integrable_mul_of_memLp_of_continuous_hasCompactSupport
            (Lp.memLp _) hφ_cont hsupp),
        h1_t, h2_t]
      ring
  smul_mem' c {z} hz φ hφ hsupp htsupp := by
    obtain ⟨h_x, h_t⟩ := hz φ hφ hsupp htsupp
    constructor
    · have hL : (fun p : ℝ × ℝ ↦ (c • z).ofLp.1 p *
          iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦
            c * (z.ofLp.1 p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) := by
        filter_upwards [Lp.coeFn_smul c z.ofLp.1] with p hp
        change (c • z.ofLp.1) p * _ = _
        rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hR : (fun p : ℝ × ℝ ↦ (c • z).ofLp.2.ofLp.1 p * φ p) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦ c * (z.ofLp.2.ofLp.1 p * φ p) := by
        filter_upwards [Lp.coeFn_smul c z.ofLp.2.ofLp.1] with p hp
        change (c • z.ofLp.2.ofLp.1) p * _ = _
        rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_congr_ae hL, integral_congr_ae hR,
        integral_const_mul, integral_const_mul, h_x]
    · have hL : (fun p : ℝ × ℝ ↦ (c • z).ofLp.1 p *
          deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦ c * (z.ofLp.1 p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) := by
        filter_upwards [Lp.coeFn_smul c z.ofLp.1] with p hp
        change (c • z.ofLp.1) p * _ = _
        rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hR : (fun p : ℝ × ℝ ↦ (c • z).ofLp.2.ofLp.2 p * φ p) =ᵐ[μStrip T]
          fun p : ℝ × ℝ ↦ c * (z.ofLp.2.ofLp.2 p * φ p) := by
        filter_upwards [Lp.coeFn_smul c z.ofLp.2.ofLp.2] with p hp
        change (c • z.ofLp.2.ofLp.2) p * _ = _
        rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_congr_ae hL, integral_congr_ae hR,
        integral_const_mul, integral_const_mul, h_t]
      ring

/-- Closedness of `w162Submodule T` in `StripTriple T`, making $W^{1,(6,2)}(\mathbb{R} \times
[0, T])$ a complete real Hilbert space. -/
theorem isClosed_w162Submodule (T : ℝ) :
    IsClosed (w162Submodule T : Set (StripTriple T)) := by
  have heq : (w162Submodule T : Set (StripTriple T)) =
      ⋂ (φ : ℝ × ℝ → ℝ) (_ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
        (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T),
        ({ z : StripTriple T |
            ∫ p : ℝ × ℝ,
              z.ofLp.1 p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T) =
              ∫ p : ℝ × ℝ, z.ofLp.2.ofLp.1 p * φ p ∂(μStrip T) } ∩
         { z : StripTriple T |
            ∫ p : ℝ × ℝ, z.ofLp.1 p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T) =
              -∫ p : ℝ × ℝ, z.ofLp.2.ofLp.2 p * φ p ∂(μStrip T) }) := by
    ext z
    simp [w162Submodule, IsWeakSpaceTimeDeriv6AndTime]
  rw [heq]
  refine isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦ isClosed_iInter fun hsupp ↦
    isClosed_iInter fun _ ↦ IsClosed.inter ?_ ?_
  · have hL : Continuous (fun z : StripTriple T ↦
        ∫ p : ℝ × ℝ,
          z.ofLp.1 p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T)) :=
      (continuous_integral_mul_of_continuous_hasCompactSupport T
        (continuous_iteratedDeriv_fst hφ 6)
        (hasCompactSupport_iteratedDeriv_fst hsupp 6)).comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _))
    have hR : Continuous (fun z : StripTriple T ↦
        ∫ p : ℝ × ℝ, z.ofLp.2.ofLp.1 p * φ p ∂(μStrip T)) :=
      (continuous_integral_mul_of_continuous_hasCompactSupport T hφ.continuous hsupp).comp
        (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
          (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))))
    exact isClosed_eq hL hR
  · have hL : Continuous (fun z : StripTriple T ↦
        ∫ p : ℝ × ℝ, z.ofLp.1 p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T)) :=
      (continuous_integral_mul_of_continuous_hasCompactSupport T
        (continuous_deriv_snd hφ) (hasCompactSupport_deriv_snd hsupp)).comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _))
    have hR : Continuous (fun z : StripTriple T ↦
        -∫ p : ℝ × ℝ, z.ofLp.2.ofLp.2 p * φ p ∂(μStrip T)) :=
      ((continuous_integral_mul_of_continuous_hasCompactSupport T hφ.continuous hsupp).comp
        (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
          (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))))).neg
    exact isClosed_eq hL hR

/-- The anisotropic space-time Sobolev space $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ as a
complete real Hilbert space (`ClosedSubmodule`). -/
@[expose] def W162 (T : ℝ) : ClosedSubmodule ℝ (StripTriple T) :=
  ⟨w162Submodule T, isClosed_w162Submodule T⟩

namespace W162

/-- The $L^2(\mathbb{R} \times [0, T])$ function component $u$ of `w : W162 T`. -/
@[expose] def val {T : ℝ} (w : W162 T) : Lp ℝ 2 (μStrip T) :=
  w.1.ofLp.1

/-- The $L^2(\mathbb{R} \times [0, T])$ sixth-order spatial derivative $\partial_x^6 u$ of
`w : W162 T`. -/
@[expose] def dx6 {T : ℝ} (w : W162 T) : Lp ℝ 2 (μStrip T) :=
  w.1.ofLp.2.ofLp.1

/-- The $L^2(\mathbb{R} \times [0, T])$ first-order time derivative $\partial_t u$ of
`w : W162 T`. -/
@[expose] def dt {T : ℝ} (w : W162 T) : Lp ℝ 2 (μStrip T) :=
  w.1.ofLp.2.ofLp.2

/-- Weak space-time derivative compatibility satisfied by every `w : W162 T`. -/
theorem weakDeriv {T : ℝ} (w : W162 T) :
    IsWeakSpaceTimeDeriv6AndTime T (val w) (dx6 w) (dt w) :=
  w.2

/-- Constructor for `W162 T` from $L^2(\mathbb{R} \times [0, T])$ representatives of
$(u, \partial_x^6 u, \partial_t u)$ satisfying weak derivative compatibility. -/
@[expose] def mk' {T : ℝ} (u u6 ut : Lp ℝ 2 (μStrip T))
    (h : IsWeakSpaceTimeDeriv6AndTime T u u6 ut) : W162 T :=
  ⟨WithLp.toLp 2 (u, WithLp.toLp 2 (u6, ut)), h⟩

@[simp] lemma val_mk' {T : ℝ} (u u6 ut : Lp ℝ 2 (μStrip T))
    (h : IsWeakSpaceTimeDeriv6AndTime T u u6 ut) : val (mk' u u6 ut h) = u := rfl

@[simp] lemma dx6_mk' {T : ℝ} (u u6 ut : Lp ℝ 2 (μStrip T))
    (h : IsWeakSpaceTimeDeriv6AndTime T u u6 ut) : dx6 (mk' u u6 ut h) = u6 := rfl

@[simp] lemma dt_mk' {T : ℝ} (u u6 ut : Lp ℝ 2 (μStrip T))
    (h : IsWeakSpaceTimeDeriv6AndTime T u u6 ut) : dt (mk' u u6 ut h) = ut := rfl

@[ext]
theorem ext {T : ℝ} {w₁ w₂ : W162 T}
    (hval : val w₁ = val w₂) (hdx6 : dx6 w₁ = dx6 w₂) (hdt : dt w₁ = dt w₂) :
    w₁ = w₂ := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  exact Prod.ext hval ((WithLp.ofLp_injective 2) (Prod.ext hdx6 hdt))

@[simp] lemma val_sub {T : ℝ} (w₁ w₂ : W162 T) : val (w₁ - w₂) = val w₁ - val w₂ := rfl

@[simp] lemma dx6_sub {T : ℝ} (w₁ w₂ : W162 T) : dx6 (w₁ - w₂) = dx6 w₁ - dx6 w₂ := rfl

@[simp] lemma dt_sub {T : ℝ} (w₁ w₂ : W162 T) : dt (w₁ - w₂) = dt w₁ - dt w₂ := rfl

/-- Exact squared norm formula:
$\|u\|_{W^{1,(6,2)}(\mathbb{R} \times [0, T])}^2 =
  \|\partial_t u\|_{L^2(\mathbb{R}\times[0,T])}^2 +
  \|\partial_x^6 u\|_{L^2(\mathbb{R}\times[0,T])}^2 +
  \|u\|_{L^2(\mathbb{R}\times[0,T])}^2$. -/
theorem norm_sq_eq {T : ℝ} (w : W162 T) :
    ‖w‖ ^ 2 = ‖dt w‖ ^ 2 + ‖dx6 w‖ ^ 2 + ‖val w‖ ^ 2 := by
  change ‖w.1‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖val w‖ ^ 2 + (‖dx6 w‖ ^ 2 + ‖dt w‖ ^ 2) = _
  ring

end W162

/-! ### 3. Slicewise Fubini $L^2(\mathbb{R} \times [0, T])$ Identity & Global Predicates -/

/-- Fubini/Tonelli identity expressing $\|f\|_{L^2(\mathbb{R} \times [0, T])}^2$ as the time
integral $\int_0^T \int_{-\infty}^\infty |f(x, t)|^2 \, dx \, dt$. -/
theorem norm_sq_lp_strip_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) (f : Lp ℝ 2 (μStrip T)) :
    ‖f‖ ^ 2 = ∫ t in (0 : ℝ)..T, ∫ x : ℝ, |f (x, t)| ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f, intervalIntegral.integral_of_le hT]
  have hint : Integrable (fun p : ℝ × ℝ ↦ ‖f p‖ ^ 2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :=
    (Lp.memLp f).integrable_sq.congr (.of_forall fun p ↦ by simp [Real.norm_eq_abs])
  change ∫ p : ℝ × ℝ, ‖f p‖ ^ 2
      ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) = _
  rw [integral_prod_symm _ hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs]

/-- Product Lebesgue measure on the half-space $\mathbb{R} \times (0, \infty)$. -/
@[expose] def μHalfSpace : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0))

/-- Definitional unfolding of `μHalfSpace`. -/
theorem μHalfSpace_def :
    μHalfSpace = (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
  rfl

/-- Product restriction form of `μHalfSpace`. -/
theorem μHalfSpace_eq_restrict :
    μHalfSpace = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Set.Ioi 0) := by
  rw [μHalfSpace_def, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Local-in-time space-time Sobolev regularity $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times
\mathbb{R}^+)$: restriction to $\mathbb{R} \times [0, T]$ lies in $W^{1,(6,2)}(\mathbb{R} \times
[0, T])$ for every $T > 0$. -/
@[expose] def IsGlobalW162Loc (u u6 ut : ℝ × ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T →
    MemLp u 2 (μStrip T) ∧ MemLp u6 2 (μStrip T) ∧ MemLp ut 2 (μStrip T) ∧
      IsWeakSpaceTimeDeriv6AndTime T u u6 ut

/-- Definitional unfolding of `IsGlobalW162Loc`. -/
theorem isGlobalW162Loc_iff (u u6 ut : ℝ × ℝ → ℝ) :
    IsGlobalW162Loc u u6 ut ↔
      ∀ T : ℝ, 0 < T →
        MemLp u 2 (μStrip T) ∧ MemLp u6 2 (μStrip T) ∧ MemLp ut 2 (μStrip T) ∧
          IsWeakSpaceTimeDeriv6AndTime T u u6 ut :=
  Iff.rfl

/-- Global space-time Sobolev regularity $W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$ with
global $L^2(\mathbb{R} \times \mathbb{R}^+)$ integrability of $u, \partial_x^6 u, \partial_t u$. -/
@[expose] def IsGlobalW162 (u u6 ut : ℝ × ℝ → ℝ) : Prop :=
  MemLp u 2 μHalfSpace ∧ MemLp u6 2 μHalfSpace ∧ MemLp ut 2 μHalfSpace ∧
    IsGlobalW162Loc u u6 ut

/-- Definitional unfolding of `IsGlobalW162`. -/
theorem isGlobalW162_iff (u u6 ut : ℝ × ℝ → ℝ) :
    IsGlobalW162 u u6 ut ↔
      MemLp u 2 μHalfSpace ∧ MemLp u6 2 μHalfSpace ∧ MemLp ut 2 μHalfSpace ∧
        IsGlobalW162Loc u u6 ut :=
  Iff.rfl

end Papers.arxiv_2504_10628

end
