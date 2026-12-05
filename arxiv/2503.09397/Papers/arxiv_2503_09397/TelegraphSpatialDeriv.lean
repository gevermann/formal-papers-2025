module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.WaveRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Smooth Controls on $[0, T]$, Duhamel Representation, and First Spatial Derivative

Infrastructure and first-order spatial regularity for the Duhamel/Goursat solution
$u^{f_{\mathrm{v}}}_{\beta}$ of the half-line telegraph equation:
* Finite-horizon smooth boundary controls vanishing near zero (`IsSmoothControlOn`) and
  smoothness/derivative compatibility of `zeroExtendHalfLine`.
* Duhamel/Goursat solution formula `uBeta` with boundary, causality, support-delay, and joint
  continuity properties.
* Joint spacetime integrability of $\tilde w_{xx}$ on `spacetimeTri t`
  (`integrableOn_wtXX_spacetimeTri`) and reusable Fubini/IBP helpers.
* Explicit spatial derivatives `uBetaX`, `uBetaXX`, `uBetaXOn`, `uBetaXXOn` and the first
  spatial FTC identity (`uBeta_sub_zero_left_eq_integral_uBetaXOn`).

## Main declarations

* `Papers.arxiv_2503_09397.IsSmoothControlOn`, `Papers.arxiv_2503_09397.uBeta`.
* `Papers.arxiv_2503_09397.integrableOn_wtXX_spacetimeTri`,
  `Papers.arxiv_2503_09397.intervalIntegral_opMat_ibp`.
* `Papers.arxiv_2503_09397.uBetaX`, `Papers.arxiv_2503_09397.uBetaXX`,
  `Papers.arxiv_2503_09397.uBetaXOn`, `Papers.arxiv_2503_09397.uBetaXXOn`.
* `Papers.arxiv_2503_09397.uBeta_sub_zero_left_eq_integral_uBetaXOn`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3, equations
  `\eqref{u hat f}`, `\eqref{formula for u-f-hat}`, `\eqref{u2}`, `\eqref{u3}`, and the spatial
  differentiation in the proof of Theorem 1 (`\label{theorem solution}`, lines 566--620).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ContDiff ENNReal Interval Topology

/-! ### 1. Finite-Horizon Smooth Controls and `zeroExtendHalfLine` Derivatives -/

/-- Smooth boundary control on $[0, T]$: $f_{\mathrm{v}} \in C^\infty([0, T]; \mathbb{C}^n)$
vanishing on $[0, \delta]$ for some $\delta > 0$. -/
@[expose] def IsSmoothControlOn {n : ℕ} (T : ℝ) (fv : ℝ → Vec n) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) fv (Icc 0 T) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, fv t = 0

theorem isSmoothControlOn_def {n : ℕ} (T : ℝ) (fv : ℝ → Vec n) :
    IsSmoothControlOn T fv =
      (ContDiffOn ℝ (⊤ : ℕ∞) fv (Icc 0 T) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, fv t = 0) := rfl

@[simp, grind =]
theorem isSmoothControlOn_iff {n : ℕ} (T : ℝ) (fv : ℝ → Vec n) :
    IsSmoothControlOn T fv ↔
      ContDiffOn ℝ (⊤ : ℕ∞) fv (Icc 0 T) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, fv t = 0 := Iff.rfl

theorem IsSmoothControl.isSmoothControlOn {n : ℕ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) (T : ℝ) : IsSmoothControlOn T fv :=
  ⟨hfv.1.mono Icc_subset_Ici_self, hfv.2⟩

theorem IsSmoothControlOn.mono {n : ℕ} {T₁ T₂ : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T₂ fv) (hT : T₁ ≤ T₂) : IsSmoothControlOn T₁ fv :=
  ⟨hfv.1.mono (Icc_subset_Icc_right hT), hfv.2⟩

theorem IsSmoothControlOn.zero_at_zero {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) : fv 0 = 0 := by
  obtain ⟨_, δ, hδ, hz⟩ := hfv
  exact hz 0 ⟨le_rfl, hδ.le⟩

theorem IsSmoothControl.zero_at_zero {n : ℕ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) : fv 0 = 0 :=
  (hfv.isSmoothControlOn 0).zero_at_zero

theorem IsSmoothControlOn.zeroExtendHalfLine_eq_zero_of_le {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    ∃ δ > 0, ∀ t ≤ δ, zeroExtendHalfLine fv t = 0 := by
  obtain ⟨_, δ, hδ, hz⟩ := hfv
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact zeroExtendHalfLine_of_neg fv ht0
  · rw [zeroExtendHalfLine_of_nonneg fv ht0]
    exact hz t ⟨ht0, ht⟩

theorem IsSmoothControlOn.contDiffOn_zeroExtendHalfLine_Iic {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    ContDiffOn ℝ (⊤ : ℕ∞) (zeroExtendHalfLine fv) (Iic T) := by
  obtain ⟨hc, δ, hδ, hz⟩ := hfv
  intro t ht
  rcases lt_or_ge t (δ / 2) with hlt | hge
  · have hev : zeroExtendHalfLine fv =ᶠ[𝓝 t] fun _ ↦ (0 : Vec n) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      rcases lt_or_ge s 0 with hs0 | hs0
      · exact zeroExtendHalfLine_of_neg fv hs0
      · rw [zeroExtendHalfLine_of_nonneg fv hs0]
        exact hz s ⟨hs0, le_of_lt (hs.trans (half_lt_self hδ))⟩
    exact ((contDiffAt_const (c := (0 : Vec n))).congr_of_eventuallyEq hev).contDiffWithinAt
  · have hpos : 0 < t := (half_pos hδ).trans_le hge
    have hmem : Icc 0 T ∈ 𝓝[Iic T] t :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hpos, fun _ hs ↦ ⟨hs.1.le, hs.2⟩⟩
    have hev : zeroExtendHalfLine fv =ᶠ[𝓝[Iic T] t] fv := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with s hs
      exact zeroExtendHalfLine_of_nonneg fv hs.le
    exact ((hc t ⟨hpos.le, ht⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (zeroExtendHalfLine_of_nonneg fv hpos.le)

@[simp]
theorem zeroExtendHalfLine_deriv_eq {n : ℕ} (fv : ℝ → Vec n) :
    zeroExtendHalfLine (deriv (zeroExtendHalfLine fv)) = deriv (zeroExtendHalfLine fv) := by
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · rw [zeroExtendHalfLine_of_neg _ ht]
    have hev : zeroExtendHalfLine fv =ᶠ[𝓝 t] fun _ ↦ (0 : Vec n) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact zeroExtendHalfLine_of_neg fv hs
    rw [hev.deriv_eq, deriv_const]
  · exact zeroExtendHalfLine_of_nonneg _ ht

@[simp]
theorem zeroExtendHalfLine_derivWithin_Iic_eq {n : ℕ} (T : ℝ) (fv : ℝ → Vec n) :
    zeroExtendHalfLine (derivWithin (zeroExtendHalfLine fv) (Iic T)) =
      derivWithin (zeroExtendHalfLine fv) (Iic T) := by
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · rw [zeroExtendHalfLine_of_neg _ ht]
    by_cases htT : t ≤ T
    · have hev : zeroExtendHalfLine fv =ᶠ[𝓝 t] fun _ ↦ (0 : Vec n) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact zeroExtendHalfLine_of_neg fv hs
      have hd : HasDerivAt (zeroExtendHalfLine fv) 0 t :=
        (hasDerivAt_const t (0 : Vec n)).congr_of_eventuallyEq hev
      exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic T t htT)).symm
    · have hncl : t ∉ closure (Iic T) := by rw [closure_Iic]; exact htT
      exact (derivWithin_zero_of_notMem_closure hncl).symm
  · exact zeroExtendHalfLine_of_nonneg _ ht

theorem IsSmoothControlOn.derivWithin_Iic {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    IsSmoothControlOn T (derivWithin (zeroExtendHalfLine fv) (Iic T)) := by
  refine ⟨(hfv.contDiffOn_zeroExtendHalfLine_Iic.derivWithin (uniqueDiffOn_Iic T) le_rfl).mono
    Icc_subset_Iic_self, ?_⟩
  obtain ⟨δ, hδ, hz⟩ := hfv.zeroExtendHalfLine_eq_zero_of_le
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦ ?_⟩
  have hev : zeroExtendHalfLine fv =ᶠ[𝓝 t] fun _ ↦ (0 : Vec n) := by
    filter_upwards [Iio_mem_nhds (ht.2.trans_lt (half_lt_self hδ))] with s hs
    exact hz s hs.le
  have hd : HasDerivAt (zeroExtendHalfLine fv) 0 t :=
    (hasDerivAt_const t (0 : Vec n)).congr_of_eventuallyEq hev
  by_cases htT : t ≤ T
  · exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic T t htT)
  · exact derivWithin_zero_of_notMem_closure (by rwa [closure_Iic])

theorem IsSmoothControlOn.derivWithin_Iic_eq_deriv_of_lt {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (_hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t < T) :
    derivWithin (zeroExtendHalfLine fv) (Iic T) t = deriv (zeroExtendHalfLine fv) t :=
  derivWithin_of_mem_nhds (Iic_mem_nhds ht)

theorem IsSmoothControlOn.derivWithin_derivWithin_Iic_eq_of_lt {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t < T) :
    derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) t =
      deriv (deriv (zeroExtendHalfLine fv)) t := by
  have hev : derivWithin (zeroExtendHalfLine fv) (Iic T) =ᶠ[𝓝 t]
      deriv (zeroExtendHalfLine fv) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact hfv.derivWithin_Iic_eq_deriv_of_lt hs
  rw [derivWithin_of_mem_nhds (Iic_mem_nhds ht), hev.deriv_eq]

theorem IsSmoothControl.derivWithin_Iic_eq_deriv {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {t : ℝ} (ht : t ≤ T) :
    derivWithin (zeroExtendHalfLine fv) (Iic T) t = deriv (zeroExtendHalfLine fv) t :=
  ((contDiff_zeroExtendHalfLine hfv).differentiable (by simp) t).hasDerivAt
    |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic T t ht)

theorem IsSmoothControl.derivWithin_derivWithin_Iic_eq {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {t : ℝ} (ht : t ≤ T) :
    derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) t =
      deriv (deriv (zeroExtendHalfLine fv)) t := by
  have hev : derivWithin (zeroExtendHalfLine fv) (Iic T) =ᶠ[𝓝[Iic T] t]
      deriv (zeroExtendHalfLine fv) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hfv.derivWithin_Iic_eq_deriv hs
  rw [hev.derivWithin_eq (hfv.derivWithin_Iic_eq_deriv ht)]
  have h1 := (contDiff_deriv_zeroExtendHalfLine hfv).derivWithin_Iic_eq_deriv ht
  rwa [zeroExtendHalfLine_deriv_eq] at h1

theorem IsSmoothControlOn.hasDerivWithinAt_zeroExtendHalfLine_Iic {n : ℕ} {T : ℝ}
    {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ≤ T) :
    HasDerivWithinAt (zeroExtendHalfLine fv)
      (derivWithin (zeroExtendHalfLine fv) (Iic T) t) (Iic T) t :=
  ((hfv.contDiffOn_zeroExtendHalfLine_Iic t ht).differentiableWithinAt
    (by simp)).hasDerivWithinAt

theorem IsSmoothControlOn.hasDerivAt_zeroExtendHalfLine_of_lt {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t < T) :
    HasDerivAt (zeroExtendHalfLine fv) (deriv (zeroExtendHalfLine fv) t) t := by
  have hd := (hfv.hasDerivWithinAt_zeroExtendHalfLine_Iic ht.le).hasDerivAt (Iic_mem_nhds ht)
  rwa [hfv.derivWithin_Iic_eq_deriv_of_lt ht] at hd

theorem IsSmoothControlOn.integral_derivWithin_Iic_eq {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {a b : ℝ} (hab : a ≤ b) (hbT : b ≤ T) :
    ∫ s in a..b, derivWithin (zeroExtendHalfLine fv) (Iic T) s =
      zeroExtendHalfLine fv b - zeroExtendHalfLine fv a := by
  have hsub : Icc a b ⊆ Iic T := fun _ hx ↦ hx.2.trans hbT
  have hc' : ContinuousOn (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Icc a b) := by
    have h := hfv.derivWithin_Iic.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono hsub
    rwa [zeroExtendHalfLine_derivWithin_Iic_eq] at h
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hfv.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono hsub)
    (fun s hs ↦ ?_) (hc'.intervalIntegrable_of_Icc hab)
  have hsT : s < T := hs.2.trans_le hbT
  simpa only [hfv.derivWithin_Iic_eq_deriv_of_lt hsT] using
    hfv.hasDerivAt_zeroExtendHalfLine_of_lt hsT

/-! ### 2. Duhamel / Goursat Telegraph Solution `uBeta` -/

/-- Duhamel / Goursat telegraph solution on the half-line:
$$u^{f_{\mathrm{v}}}_{\beta}(x, t) = f_{\mathrm{v}}(t - x) +
\int_x^t w(x, s) f_{\mathrm{v}}(t - s)\,ds \quad (x \le t), \qquad 0 \quad (t < x),$$
extending $f_{\mathrm{v}}$ by zero to $(-\infty, 0)$. -/
@[expose] def uBeta {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  if x ≤ t then
    zeroExtendHalfLine fv (t - x) + ∫ s in x..t, wOp q x s (zeroExtendHalfLine fv (t - s))
  else 0

theorem uBeta_def {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBeta q fv x t =
      if x ≤ t then
        zeroExtendHalfLine fv (t - x) + ∫ s in x..t, wOp q x s (zeroExtendHalfLine fv (t - s))
      else 0 := rfl

@[simp, grind =]
theorem uBeta_of_le {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (hxt : x ≤ t) :
    uBeta q fv x t =
      zeroExtendHalfLine fv (t - x) + ∫ s in x..t, wOp q x s (zeroExtendHalfLine fv (t - s)) :=
  ite_eq_left hxt

@[simp, grind =]
theorem uBeta_of_gt {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (htx : t < x) :
    uBeta q fv x t = 0 :=
  ite_eq_right (not_le.mpr htx)

@[simp, grind =]
theorem uBeta_of_ge {n : ℕ} (q : ℝ → Mat n) {fv : ℝ → Vec n} (hf0 : fv 0 = 0)
    {x t : ℝ} (htx : t ≤ x) : uBeta q fv x t = 0 := by
  rcases eq_or_lt_of_le htx with rfl | hlt
  · simp [uBeta, hf0]
  · exact uBeta_of_gt q fv hlt

theorem IsSmoothControlOn.uBeta_of_ge {n : ℕ} (q : ℝ → Mat n) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (htx : t ≤ x) : uBeta q fv x t = 0 :=
  Papers.arxiv_2503_09397.uBeta_of_ge q hfv.zero_at_zero htx

theorem IsSmoothControl.uBeta_of_ge {n : ℕ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {x t : ℝ} (htx : t ≤ x) : uBeta q fv x t = 0 :=
  Papers.arxiv_2503_09397.uBeta_of_ge q hfv.zero_at_zero htx

@[grind =]
theorem uBeta_zero_left {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {t : ℝ} (ht : 0 ≤ t) :
    uBeta q fv 0 t = fv t := by
  rw [uBeta_of_le q fv ht, sub_zero, zeroExtendHalfLine_of_nonneg fv ht]
  have hint : ∫ s in (0 : ℝ)..t, wOp q 0 s (zeroExtendHalfLine fv (t - s)) = 0 := by
    simp [wOp_zero_left]
  rw [hint, add_zero]

theorem uBeta_zero_left_eq_zeroExtendHalfLine {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (t : ℝ) :
    uBeta q fv 0 t = zeroExtendHalfLine fv t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [uBeta_of_gt q fv ht, zeroExtendHalfLine_of_neg fv ht]
  · rw [uBeta_zero_left q fv ht, zeroExtendHalfLine_of_nonneg fv ht]

theorem uBeta_eq_zero_of_le_add {n : ℕ} (q : ℝ → Mat n) {fv : ℝ → Vec n} {δ : ℝ}
    (hzero : ∀ s ≤ δ, zeroExtendHalfLine fv s = 0) {x t : ℝ} (ht : t ≤ x + δ) :
    uBeta q fv x t = 0 := by
  rcases lt_or_ge t x with hlt | hle
  · exact uBeta_of_gt q fv hlt
  · rw [uBeta_of_le q fv hle, hzero (t - x) (by linarith), zero_add]
    have h : ∫ s in x..t, wOp q x s (zeroExtendHalfLine fv (t - s)) =
        ∫ _ in x..t, (0 : Vec n) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hle] at hs
        rw [hzero (t - s) (by linarith [hs.1]), map_zero]
    rw [h, intervalIntegral.integral_zero]

theorem IsSmoothControlOn.uBeta_eq_zero_of_lt {n : ℕ} (q : ℝ → Mat n) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    ∃ δ > 0, ∀ {x t : ℝ}, t < x + δ → uBeta q fv x t = 0 := by
  obtain ⟨δ, hδ, hz⟩ := hfv.zeroExtendHalfLine_eq_zero_of_le
  exact ⟨δ, hδ, fun ht ↦ uBeta_eq_zero_of_le_add q hz ht.le⟩

lemma continuousOn_volterra_integral {n : ℕ} {K : ℝ → ℝ → OpMat n} {g : ℝ → Vec n} {T : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (spacetimeTri T))
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in p.1..p.2, K p.1 s (g (p.2 - s))) (spacetimeTri T) := by
  rcases lt_or_ge T 0 with hT | hT
  · have hemp : spacetimeTri T = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h ↦ by linarith [h.1, h.2.1, h.2.2]
    rw [hemp]; exact continuousOn_empty _
  obtain ⟨MK, hMK⟩ := (isCompact_spacetimeTri T).exists_bound_of_continuousOn hK
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  intro p₀ hp₀
  rw [ContinuousWithinAt]
  let G : ℝ × ℝ → ℝ → Vec n := fun p s ↦ K p.1 s (g (p.2 - s))
  let F : ℝ × ℝ → ℝ → Vec n := fun p ↦ (Ioc p.1 p.2).indicator (G p)
  have heq : ∀ p ∈ spacetimeTri T, ∫ s in p.1..p.2, G p s = ∫ s in Ioc 0 T, F p s := by
    intro p hp
    rw [intervalIntegral.integral_of_le hp.2.1,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases hs : s ∈ Ioc p.1 p.2
    · have hsT : s ∈ Ioc 0 T := ⟨hp.1.trans_lt hs.1, hs.2.trans hp.2.2⟩
      simp only [F, indicator_of_mem hs, indicator_of_mem hsT]
    · by_cases hsT : s ∈ Ioc 0 T
      · simp only [F, indicator_of_notMem hs, indicator_of_mem hsT]
      · simp only [F, indicator_of_notMem hs, indicator_of_notMem hsT]
  have hF_meas : ∀ᶠ p in 𝓝[spacetimeTri T] p₀,
      AEStronglyMeasurable (F p) (volume.restrict (Ioc 0 T)) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hK_c : ContinuousOn (fun s ↦ K p.1 s) (Icc p.1 p.2) :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨hp.1, hs.1, hs.2.trans hp.2.2⟩
    have hg_c : ContinuousOn (fun s ↦ g (p.2 - s)) (Icc p.1 p.2) :=
      hg.comp (continuous_const.sub continuous_id).continuousOn
        fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hp.1, hs.1, hp.2.2]⟩
    have hG_c : ContinuousOn (G p) (Ioc p.1 p.2) :=
      (hK_c.clm_apply hg_c).mono Ioc_subset_Icc_self
    change AEStronglyMeasurable ((Ioc p.1 p.2).indicator (G p)) (volume.restrict (Ioc 0 T))
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc hp.1 hp.2.2)]
    exact hG_c.aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᶠ p in 𝓝[spacetimeTri T] p₀, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      ‖F p s‖ ≤ max MK 0 * max Mg 0 := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    refine Filter.Eventually.of_forall fun s ↦ ?_
    by_cases hs : s ∈ Ioc p.1 p.2
    · rw [show F p s = G p s from indicator_of_mem hs _]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul ((hMK (p.1, s) ⟨hp.1, hs.1.le, hs.2.trans hp.2.2⟩).trans (le_max_left _ _))
        ((hMg _ ⟨by linarith [hs.2], by linarith [hp.1, hs.1, hp.2.2]⟩).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · rw [show F p s = 0 from indicator_of_notMem hs _, norm_zero]
      positivity
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun p ↦ F p s) (𝓝[spacetimeTri T] p₀) (𝓝 (F p₀ s)) := by
    have hne1 : ∀ᵐ s ∂volume.restrict (Ioc 0 T), s ≠ p₀.1 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hne2 : ∀ᵐ s ∂volume.restrict (Ioc 0 T), s ≠ p₀.2 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [hne1, hne2] with s hne1 hne2
    by_cases hs : s ∈ Ioc p₀.1 p₀.2
    · have hev1 : ∀ᶠ p in 𝓝[spacetimeTri T] p₀, p.1 < s :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hs.1)
      have hev2 : ∀ᶠ p in 𝓝[spacetimeTri T] p₀, s < p.2 :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (lt_of_le_of_ne hs.2 hne2))
      have hK_map : Tendsto (fun p : ℝ × ℝ ↦ (p.1, s)) (𝓝[spacetimeTri T] p₀)
          (𝓝[spacetimeTri T] (p₀.1, s)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_fst.prodMk continuous_const).tendsto p₀ |>.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, hev1, hev2] with p hp h1 h2
        exact ⟨hp.1, h1.le, h2.le.trans hp.2.2⟩
      have hK_t : Tendsto (fun p : ℝ × ℝ ↦ K p.1 s) (𝓝[spacetimeTri T] p₀) (𝓝 (K p₀.1 s)) :=
        (hK (p₀.1, s) ⟨hp₀.1, hs.1.le, hs.2.trans hp₀.2.2⟩).tendsto.comp hK_map
      have hg_map : Tendsto (fun p : ℝ × ℝ ↦ p.2 - s) (𝓝[spacetimeTri T] p₀)
          (𝓝[Icc 0 T] (p₀.2 - s)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_snd.sub continuous_const).tendsto p₀ |>.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, hev1, hev2] with p hp h1 h2
        exact ⟨by linarith, by linarith [hp.1, h1, hp.2.2]⟩
      have hg_t : Tendsto (fun p : ℝ × ℝ ↦ g (p.2 - s)) (𝓝[spacetimeTri T] p₀)
          (𝓝 (g (p₀.2 - s))) :=
        (hg (p₀.2 - s) ⟨by linarith [hs.2], by linarith [hp₀.1, hs.1, hp₀.2.2]⟩).tendsto.comp
          hg_map
      have hG_t : Tendsto (fun p : ℝ × ℝ ↦ G p s) (𝓝[spacetimeTri T] p₀) (𝓝 (G p₀ s)) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec n) (F := Vec n)).continuous.tendsto
          (K p₀.1 s, g (p₀.2 - s))).comp (hK_t.prodMk_nhds hg_t)
      rw [show F p₀ s = G p₀ s from indicator_of_mem hs _]
      refine hG_t.congr' ?_
      filter_upwards [hev1, hev2] with p h1 h2
      exact (indicator_of_mem (⟨h1, h2.le⟩ : s ∈ Ioc p.1 p.2) (G p)).symm
    · have hor : s < p₀.1 ∨ p₀.2 < s := by
        rcases lt_or_gt_of_ne hne1 with h1 | h1
        · exact Or.inl h1
        · rcases lt_or_gt_of_ne hne2 with h2 | h2
          · exact absurd ⟨h1, h2.le⟩ hs
          · exact Or.inr h2
      rw [show F p₀ s = 0 from indicator_of_notMem hs _]
      refine tendsto_const_nhds.congr' ?_
      rcases hor with hlt | hgt
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds
          hlt)] with p hp
        exact (indicator_of_notMem (fun h : s ∈ Ioc p.1 p.2 ↦ not_lt.mpr hp.le h.1) (G p)).symm
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds
          hgt)] with p hp
        exact (indicator_of_notMem (fun h : s ∈ Ioc p.1 p.2 ↦ not_lt.mpr h.2 hp) (G p)).symm
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ max MK 0 * max Mg 0) hF_meas hbound (integrableOn_const (hs := by simp)) hlim
  rw [heq p₀ hp₀]
  exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with p hp; exact (heq p hp).symm)

theorem continuousOn_uBeta_spacetimeTri {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    ContinuousOn (Function.uncurry (uBeta q fv)) (spacetimeTri T) := by
  have hg : ContinuousOn (zeroExtendHalfLine fv) (Icc 0 T) :=
    hfv.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono Icc_subset_Iic_self
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ zeroExtendHalfLine fv (p.2 - p.1)) (spacetimeTri T) :=
    hg.comp (continuous_snd.sub continuous_fst).continuousOn fun _ hp ↦
      ⟨by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩
  have h2 := continuousOn_volterra_integral (continuousOn_wOp hq T) hg
  exact (h1.add h2).congr fun p hp ↦ uBeta_of_le q fv hp.2.1

theorem IsSmoothControlOn.continuousOn_uBeta {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    ContinuousOn (Function.uncurry (uBeta q fv)) (Ici 0 ×ˢ Iic T) := by
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ p.1 ∧ p.2 ≤ T}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_snd continuous_const))
  have hB_closed : IsClosed (spacetimeTri T) := (isCompact_spacetimeTri T).isClosed
  have hcov : Ici 0 ×ˢ Iic T = A ∪ spacetimeTri T := by
    ext p; simp only [mem_prod, mem_Ici, mem_Iic, mem_union, A]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total p.2 p.1 with hle | hle
      · exact Or.inl ⟨h1, hle, h2⟩
      · exact Or.inr ⟨h1, hle, h2⟩
    · rintro (⟨h1, _, h2⟩ | hmem)
      · exact ⟨h1, h2⟩
      · exact ⟨hmem.1, hmem.2.2⟩
  have hcA : ContinuousOn (Function.uncurry (uBeta q fv)) A :=
    (continuousOn_const (c := (0 : Vec n))).congr fun p hp ↦ hfv.uBeta_of_ge q hp.2.1
  rw [hcov]
  exact hcA.union_of_isClosed (continuousOn_uBeta_spacetimeTri hq hfv) hA_closed hB_closed

theorem IsSmoothControl.continuousOn_uBeta {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) :
    ContinuousOn (Function.uncurry (uBeta q fv)) (Ici 0 ×ˢ univ) := by
  intro p₀ hp₀
  obtain ⟨N, hN⟩ := exists_nat_gt p₀.2
  have hmem : Ici (0 : ℝ) ×ˢ Iic (N : ℝ) ∈ 𝓝[Ici 0 ×ˢ univ] p₀ :=
    mem_nhdsWithin.mpr ⟨univ ×ˢ Iio (N : ℝ), isOpen_univ.prod isOpen_Iio, ⟨trivial, hN⟩,
      fun p ⟨hp1, hp2⟩ ↦ ⟨hp2.1, hp1.2.le⟩⟩
  exact (((hfv.isSmoothControlOn N).continuousOn_uBeta hq) p₀ ⟨hp₀.1, hN.le⟩
    ).mono_of_mem_nhdsWithin hmem

/-! ### 3. Joint Integrability on `spacetimeTri` and Fubini / IBP Helpers -/

theorem integrableOn_wtXX_spacetimeTri {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (Function.uncurry (wtXX q)) (spacetimeTri t) volume := by
  have hms : MeasurableSet (spacetimeTri t) := measurableSet_charTri t
  let F : ℝ × ℝ → OpMat n := (spacetimeTri t).indicator (Function.uncurry (wtXX q))
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (aestronglyMeasurable_indicator_iff hms).mpr (aestronglyMeasurable_wtXX hq ht)
  have hae_x : ∀ x : ℝ, Integrable (fun y ↦ F (x, y)) volume := by
    intro x
    by_cases hx : x ∈ Icc 0 t
    · have hfun : (fun y ↦ F (x, y)) = (Icc x t).indicator (fun y ↦ wtXX q x y) := by
        funext y
        by_cases hy : y ∈ Icc x t
        · have hm : (x, y) ∈ spacetimeTri t := ⟨hx.1, hy.1, hy.2⟩
          rw [show F (x, y) = wtXX q x y from indicator_of_mem hm _, indicator_of_mem hy]
        · have hnm : (x, y) ∉ spacetimeTri t :=
            fun (h : (x, y) ∈ spacetimeTri t) ↦ hy ⟨h.2.1, h.2.2⟩
          rw [show F (x, y) = 0 from indicator_of_notMem hnm _, indicator_of_notMem hy]
      rw [hfun, integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_wtXX_t hq hx.1 hx.2
    · have hfun : (fun y ↦ F (x, y)) = 0 := by
        funext y
        have hnm : (x, y) ∉ spacetimeTri t := fun (h : (x, y) ∈ spacetimeTri t) ↦
          hx ⟨h.1, h.2.1.trans h.2.2⟩
        exact indicator_of_notMem hnm _
      rw [hfun]; exact integrable_zero _ _ _
  let a₁ : ℝ := (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖qCLM q s‖
  let b₄ : ℝ := sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri t)
  let C : ℝ := 2 * a₁ * b₄ + 6 * a₁ ^ 2 + 9 * t * a₁ ^ 2 * b₄
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri t) :=
    ((isCompact_spacetimeTri t).image_of_continuousOn ((continuousOn_wOp hq t).norm)).bddAbove
  have hw_le : ∀ y s, (y, s) ∈ spacetimeTri t → ‖wOp q y s‖ ≤ b₄ :=
    fun y s h ↦ le_csSup hbdd ⟨(y, s), h, rfl⟩
  have hb₄_nn : 0 ≤ b₄ := (norm_nonneg (wOp q 0 0)).trans (hw_le 0 0 ⟨le_rfl, le_rfl, ht⟩)
  have hint_maj : Integrable ((Icc 0 t).indicator fun x ↦ C + t * b₄ * ‖qCLM q x‖) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (integrableOn_const (hs := by simp)).add ((hq t ht).norm.const_mul _)
  have hint_norm : Integrable (fun x ↦ ∫ y, ‖F (x, y)‖) volume := by
    refine hint_maj.mono' hF_meas.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hx : x ∈ Icc 0 t
    · rw [indicator_of_mem hx]
      have hne_ae : ∀ᵐ y : ℝ ∂volume, y ≠ x :=
        ae_iff.mpr (by rw [show {y : ℝ | ¬y ≠ x} = {x} by ext y; simp, Real.volume_singleton])
      have hae_y : (fun y ↦ ‖F (x, y)‖) =ᵐ[volume]
          (Ioc x t).indicator (fun y ↦ ‖wtXX q x y‖) := by
        filter_upwards [hne_ae] with y hne
        by_cases hy_ioc : y ∈ Ioc x t
        · have hm : (x, y) ∈ spacetimeTri t := ⟨hx.1, hy_ioc.1.le, hy_ioc.2⟩
          rw [show F (x, y) = wtXX q x y from indicator_of_mem hm _, indicator_of_mem hy_ioc]
        · have hnm : (x, y) ∉ spacetimeTri t := fun (h : (x, y) ∈ spacetimeTri t) ↦
            hy_ioc ⟨lt_of_le_of_ne h.2.1 hne.symm, h.2.2⟩
          rw [show F (x, y) = 0 from indicator_of_notMem hnm _, norm_zero,
            indicator_of_notMem hy_ioc]
      rw [integral_congr_ae hae_y, MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hx.2]
      have h_ii_tt : IntervalIntegrable (fun s ↦ ‖wtTT q x s‖) volume x t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).mpr
          (integrableOn_wtTT_t hq hx.1 hx.2).norm
      have hc_slice : ContinuousOn (fun s : ℝ ↦ (x, s)) (Icc x t) :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hc_w : ContinuousOn (fun s ↦ ‖qCLM q x‖ * ‖wOp q x s‖) (Icc x t) :=
        ((continuousOn_wOp hq t).comp hc_slice fun _ hs ↦ ⟨hx.1, hs.1, hs.2⟩).norm.const_mul _
      have h_ii_qw : IntervalIntegrable (fun s ↦ ‖qCLM q x‖ * ‖wOp q x s‖) volume x t :=
        hc_w.intervalIntegrable_of_Icc hx.2
      have h_ii_xx : IntervalIntegrable (fun s ↦ ‖wtXX q x s‖) volume x t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).mpr
          (integrableOn_wtXX_t hq hx.1 hx.2).norm
      have h_pt : (∫ s in x..t, ‖wtXX q x s‖) ≤
          (∫ s in x..t, ‖wtTT q x s‖) + ∫ s in x..t, ‖qCLM q x‖ * ‖wOp q x s‖ := by
        rw [← intervalIntegral.integral_add h_ii_tt h_ii_qw]
        refine intervalIntegral.integral_mono_on hx.2 h_ii_xx (h_ii_tt.add h_ii_qw) fun s _ ↦ ?_
        rw [wtXX_def]
        exact (norm_add_le _ _).trans
          (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le (qCLM q x) (wOp q x s)))
      have h_qw_le : (∫ s in x..t, ‖qCLM q x‖ * ‖wOp q x s‖) ≤ t * b₄ * ‖qCLM q x‖ := by
        have hconst := intervalIntegral.integral_mono_on hx.2 h_ii_qw
          (intervalIntegrable_const (c := b₄ * ‖qCLM q x‖)) fun s hs ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hw_le x s ⟨hx.1, hs.1, hs.2⟩) (norm_nonneg _)
        refine hconst.trans ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        calc (t - x) * (b₄ * ‖qCLM q x‖) ≤ t * (b₄ * ‖qCLM q x‖) :=
              mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by positivity)
          _ = t * b₄ * ‖qCLM q x‖ := by ring
      exact h_pt.trans (add_le_add (integral_norm_wtTT_le hq ht hx) h_qw_le)
    · rw [indicator_of_notMem hx]
      have hzero : ∀ y, F (x, y) = 0 := fun y ↦
        indicator_of_notMem (fun (h : (x, y) ∈ spacetimeTri t) ↦ hx ⟨h.1, h.2.1.trans h.2.2⟩) _
      simp [hzero]
  rw [← integrable_indicator_iff hms, Measure.volume_eq_prod]
  exact (MeasureTheory.integrable_prod_iff hF_meas).mpr
    ⟨Filter.Eventually.of_forall hae_x, hint_norm⟩

lemma integrableOn_opMat_apply_cont {n : ℕ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {K : ℝ × ℝ → OpMat n} {v : ℝ × ℝ → Vec n} (hK : IntegrableOn K S volume)
    (hv : ContinuousOn v S) (hbd : ∃ M : ℝ, ∀ p ∈ S, ‖v p‖ ≤ M) :
    IntegrableOn (fun p ↦ K p (v p)) S volume := by
  obtain ⟨M, hM⟩ := hbd
  have hmeas : AEStronglyMeasurable (fun p ↦ K p (v p)) (volume.restrict S) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec n)
      (F := Vec n)).continuous.comp_aestronglyMeasurable
      (hK.aestronglyMeasurable.prodMk (hv.aestronglyMeasurable hS))
  refine (hK.norm.mul_const (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ((hM p hp).trans (le_max_left _ _)) (norm_nonneg _))

lemma integrableOn_opMat_apply_of_compact {n : ℕ} {S Kset : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hKcomp : IsCompact Kset) (hSK : S ⊆ Kset)
    {K : ℝ × ℝ → OpMat n} {v : ℝ × ℝ → Vec n} (hK : IntegrableOn K S volume)
    (hv : ContinuousOn v Kset) :
    IntegrableOn (fun p ↦ K p (v p)) S volume :=
  let ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn hv
  integrableOn_opMat_apply_cont hS hK (hv.mono hSK) ⟨M, fun p hp ↦ hM p (hSK hp)⟩

lemma fubini_tri_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ × ℝ → E}
    (hF : IntegrableOn F {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b} volume) :
    IntervalIntegrable (fun x ↦ ∫ s in x..b, F (x, s)) volume a b ∧
    IntervalIntegrable (fun s ↦ ∫ x in a..s, F (x, s)) volume a b ∧
    (∫ x in a..b, ∫ s in x..b, F (x, s)) = ∫ s in a..b, ∫ x in a..s, F (x, s) := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ p.1 < p.2 ∧ p.2 < b}
  have hD_eq : D = {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b} := by
    ext p; exact ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨h.1, h.2.1.trans h.2.2, h.2.1, h.2.2⟩⟩
  rw [← hD_eq] at hF
  exact fubini_intervalIntegral_region hab hab (fun _ hx ↦ hx.2.le) (fun _ hs ↦ hs.1.le)
    (measurableSet_Ioo_region continuous_id continuous_const)
    (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.1.trans hp.2.2.1, hp.2.2.2⟩⟩)
    (fun _ hx _ ↦ ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hx.1, hx.2, h.1, h.2⟩⟩)
    (fun _ hs _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2.1⟩, fun h ↦ ⟨h.1, h.2.trans hs.2, h.2, hs.2⟩⟩) hF

lemma fubini_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ × ℝ → E}
    (hF : IntegrableOn F (Ioo a b ×ˢ Ioo c d) volume) :
    IntervalIntegrable (fun x ↦ ∫ s in c..d, F (x, s)) volume a b ∧
    IntervalIntegrable (fun s ↦ ∫ x in a..b, F (x, s)) volume c d ∧
    (∫ x in a..b, ∫ s in c..d, F (x, s)) = ∫ s in c..d, ∫ x in a..b, F (x, s) := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d}
  have hD_eq : D = Ioo a b ×ˢ Ioo c d := by ext p; simp [D, and_assoc]
  rw [← hD_eq] at hF
  exact fubini_intervalIntegral_region hab hcd (fun _ _ ↦ hcd) (fun _ _ ↦ hab)
    (measurableSet_Ioo_region continuous_const continuous_const)
    (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩)
    (fun _ hx _ ↦ ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hx.1, hx.2, h.1, h.2⟩⟩)
    (fun _ hs _ ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hs.1, hs.2⟩⟩) hF

/-- Master Fubini integration-by-parts identity for an operator kernel $K(s) = K(a) +
\int_a^s K'(r)\,dr$ paired against $\phi(s)$ with antiderivative $h(r) = \int_r^b \phi(s)\,ds$. -/
theorem intervalIntegral_opMat_ibp {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {K K' : ℝ → OpMat n} {φ h : ℝ → Vec n}
    (hK : ∀ s ∈ Icc a b, K s - K a = ∫ r in a..s, K' r)
    (hK'_int : IntegrableOn K' (Icc a b) volume)
    (hh : ∀ r ∈ Icc a b, h r = ∫ s in r..b, φ s)
    (hφ_cont : ContinuousOn φ (Icc a b)) :
    ∫ s in a..b, (K s) (φ s) = (K a) (h a) + ∫ r in a..b, (K' r) (h r) := by
  have hK'_ii : IntervalIntegrable K' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hK'_int
  have hbox_K' : IntegrableOn (fun p : ℝ × ℝ ↦ K' p.1) (Icc a b ×ˢ Icc a b) volume := by
    have hK'_cut : Integrable ((Icc a b).indicator K') volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hK'_int
    have h1 : Integrable ((Icc a b).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp))
    have hprod : Integrable (fun p : ℝ × ℝ ↦
        (Icc a b).indicator (fun _ ↦ (1 : ℝ)) p.2 • (Icc a b).indicator K' p.1)
        (volume.prod volume) := by
      simpa [Function.comp_def, Prod.swap] using
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).integrable_comp_of_integrable (h1.smul_prod hK'_cut)
    rw [← Measure.volume_eq_prod] at hprod
    refine (hprod.integrableOn (s := Icc a b ×ˢ Icc a b)).congr_fun (fun p hp ↦ ?_)
      (measurableSet_Icc.prod measurableSet_Icc)
    simp only [indicator_of_mem hp.1, indicator_of_mem hp.2, one_smul]
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ K' p.1 (φ p.2))
      {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b} volume := by
    have hsub : {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b} ⊆ Icc a b ×ˢ Icc a b := fun p hp ↦
      ⟨⟨hp.1.le, (hp.2.1.trans hp.2.2).le⟩, ⟨(hp.1.trans hp.2.1).le, hp.2.2.le⟩⟩
    have hm : MeasurableSet {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b} := by
      have heq : {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b} =
          {p : ℝ × ℝ | a < p.1} ∩ ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < b}) := by
        ext p; simp
      rw [heq]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd continuous_const.measurable))
    refine integrableOn_opMat_apply_of_compact hm (isCompact_Icc.prod isCompact_Icc) hsub
      (hbox_K'.mono_set hsub) (hφ_cont.comp continuousOn_snd fun p hp ↦ hp.2)
  obtain ⟨_, hii_s, hfub⟩ := fubini_tri_lower hab hprod_int
  have hsplit : ∀ s ∈ Icc a b, (K s) (φ s) = (K a) (φ s) + ∫ r in a..s, (K' r) (φ s) := by
    intro s hs
    have h1 := eq_add_of_sub_eq' (hK s hs)
    have h2 : (∫ r in a..s, K' r) (φ s) = ∫ r in a..s, (K' r) (φ s) :=
      ContinuousLinearMap.intervalIntegral_apply
        (hK'_ii.mono_set
          (by rw [uIcc_of_le hab, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
        (φ s)
    rw [h1, add_apply, h2, add_comm]
  have hii_a : IntervalIntegrable (fun s ↦ (K a) (φ s)) volume a b :=
    ((continuousOn_const.clm_apply hφ_cont).intervalIntegrable_of_Icc hab)
  have heq_f : (∫ s in a..b, (K s) (φ s)) =
      (∫ s in a..b, (K a) (φ s)) + ∫ s in a..b, ∫ r in a..s, (K' r) (φ s) := by
    calc ∫ s in a..b, (K s) (φ s)
        = ∫ s in a..b, ((K a) (φ s) + ∫ r in a..s, (K' r) (φ s)) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hab] at hs; exact hsplit s hs
      _ = (∫ s in a..b, (K a) (φ s)) + ∫ s in a..b, ∫ r in a..s, (K' r) (φ s) :=
          intervalIntegral.integral_add hii_a hii_s
  have hKa : (∫ s in a..b, (K a) (φ s)) = (K a) (h a) := by
    rw [ContinuousLinearMap.intervalIntegral_comp_comm (K a)
        (hφ_cont.intervalIntegrable_of_Icc hab),
      hh a (left_mem_Icc.mpr hab)]
  have hK'r : (∫ r in a..b, ∫ s in r..b, (K' r) (φ s)) = ∫ r in a..b, (K' r) (h r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hab] at hr
    have hφ_r : IntervalIntegrable φ volume r b :=
      (hφ_cont.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
    rw [ContinuousLinearMap.intervalIntegral_comp_comm (K' r) hφ_r, hh r hr]
  rw [heq_f, hKa, ← hfub, hK'r]

lemma integrableOn_qCLM_add_shear {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM q ((p.2 + p.1) / 2)) (spacetimeTri t) volume := by
  let qCut : ℝ → OpMat n := (Icc 0 t).indicator (qCLM q)
  have hqCut : Integrable qCut volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hq t ht)
  let boxF : ℝ × ℝ → OpMat n :=
    fun z ↦ (Icc (-t) t).indicator (fun _ ↦ (1 : ℝ)) z.1 • qCut z.2
  have hboxF : Integrable boxF volume := by
    rw [Measure.volume_eq_prod]
    have h1 : Integrable (fun y : ℝ ↦ (Icc (-t) t).indicator (fun _ ↦ (1 : ℝ)) y) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp))
    exact h1.smul_prod hqCut
  have hcomp : Integrable (fun p : ℝ × ℝ ↦ boxF (p.1, (p.2 - p.1) / 2)) volume :=
    integrable_comp_shear_half hboxF
  have hneg_mp : MeasurePreserving ((-1 : ℝ) • · : ℝ → ℝ) volume volume :=
    ⟨measurable_const_smul _, by
      simpa using Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (-1 : ℝ) ≠ 0)⟩
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ ((-1 : ℝ) • p.1, p.2)) volume volume := by
    rw [Measure.volume_eq_prod]; exact hneg_mp.prod (MeasurePreserving.id volume)
  have hneg := hmp.integrable_comp_of_integrable hcomp
  refine (hneg.integrableOn (s := spacetimeTri t)).congr_fun (fun p hp ↦ ?_)
    (measurableSet_charTri t)
  have hp1 : -p.1 ∈ Icc (-t) t := ⟨by linarith [hp.2.1, hp.2.2], by linarith [hp.1]⟩
  have hp2 : (p.2 + p.1) / 2 ∈ Icc 0 t :=
    ⟨by linarith [hp.1, hp.2.1], by linarith [hp.2.1, hp.2.2]⟩
  change (Icc (-t) t).indicator (fun _ ↦ (1 : ℝ)) ((-1 : ℝ) • p.1) •
    qCut ((p.2 - (-1 : ℝ) • p.1) / 2) = qCLM q ((p.2 + p.1) / 2)
  rw [neg_one_smul, indicator_of_mem hp1, one_smul, sub_neg_eq_add]
  exact indicator_of_mem hp2 (f := qCLM q)

lemma integrableOn_qCLM_snd_Icc {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM q p.2) (Icc 0 t ×ˢ Icc 0 t) volume := by
  let qCut : ℝ → OpMat n := (Icc 0 t).indicator (qCLM q)
  have hqCut : Integrable qCut volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hq t ht)
  have h1 : Integrable ((Icc 0 t).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp))
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      (Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) p.1 • qCut p.2) volume := by
    rw [Measure.volume_eq_prod]; exact h1.smul_prod hqCut
  refine (hprod.integrableOn (s := Icc 0 t ×ˢ Icc 0 t)).congr_fun (fun p hp ↦ ?_)
    (measurableSet_Icc.prod measurableSet_Icc)
  simp only [indicator_of_mem hp.1, one_smul, qCut, indicator_of_mem hp.2]

lemma integrableOn_qCLM_fst_Icc {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM q p.1) (Icc 0 t ×ˢ Icc 0 t) volume := by
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have h := (hmp.integrable_comp_of_integrable
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (integrableOn_qCLM_snd_Icc hq ht)))
  refine (h.integrableOn (s := Icc 0 t ×ˢ Icc 0 t)).congr_fun (fun p hp ↦ ?_)
    (measurableSet_Icc.prod measurableSet_Icc)
  dsimp only [Function.comp_def, Prod.swap]
  exact indicator_of_mem (mem_prod.mpr ⟨hp.2, hp.1⟩) _

/-! ### 4. Spatial Derivatives and First Spatial FTC -/

/-- First spatial derivative $u^{f_{\mathrm{v}}}_x(x, t)$ of `uBeta` for controls on $[0, T]$. -/
@[expose] def uBetaXOn {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  if x ≤ t then
    -derivWithin (zeroExtendHalfLine fv) (Iic T) (t - x) +
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ) (zeroExtendHalfLine fv (t - x)) -
      (1 / 2 : ℂ) •
        (∫ σ in x..((t + x) / 2), qCLM q σ (zeroExtendHalfLine fv (t + x - 2 * σ))) -
      (1 / 2 : ℂ) •
        (∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (zeroExtendHalfLine fv (t - x - 2 * σ))) +
      ∫ s in x..t, wtX q x s (zeroExtendHalfLine fv (t - s))
  else 0

theorem uBetaXOn_def {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaXOn T q fv x t =
      if x ≤ t then
        -derivWithin (zeroExtendHalfLine fv) (Iic T) (t - x) +
          (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ) (zeroExtendHalfLine fv (t - x)) -
          (1 / 2 : ℂ) •
            (∫ σ in x..((t + x) / 2), qCLM q σ (zeroExtendHalfLine fv (t + x - 2 * σ))) -
          (1 / 2 : ℂ) •
            (∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (zeroExtendHalfLine fv (t - x - 2 * σ))) +
          ∫ s in x..t, wtX q x s (zeroExtendHalfLine fv (t - s))
      else 0 := rfl

/-- First spatial derivative $u^{f_{\mathrm{v}}}_x(x, t)$ of `uBeta`. -/
@[expose] def uBetaX {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  if x ≤ t then
    -deriv (zeroExtendHalfLine fv) (t - x) +
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ) (zeroExtendHalfLine fv (t - x)) -
      (1 / 2 : ℂ) •
        (∫ σ in x..((t + x) / 2), qCLM q σ (zeroExtendHalfLine fv (t + x - 2 * σ))) -
      (1 / 2 : ℂ) •
        (∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (zeroExtendHalfLine fv (t - x - 2 * σ))) +
      ∫ s in x..t, wtX q x s (zeroExtendHalfLine fv (t - s))
  else 0

theorem uBetaX_def {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaX q fv x t =
      if x ≤ t then
        -deriv (zeroExtendHalfLine fv) (t - x) +
          (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ) (zeroExtendHalfLine fv (t - x)) -
          (1 / 2 : ℂ) •
            (∫ σ in x..((t + x) / 2), qCLM q σ (zeroExtendHalfLine fv (t + x - 2 * σ))) -
          (1 / 2 : ℂ) •
            (∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (zeroExtendHalfLine fv (t - x - 2 * σ))) +
          ∫ s in x..t, wtX q x s (zeroExtendHalfLine fv (t - s))
      else 0 := rfl

/-- Second spatial derivative $u^{f_{\mathrm{v}}}_{xx}(x, t)$ of `uBeta` for controls on
$[0, T]$. -/
@[expose] def uBetaXXOn {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  if x ≤ t then
    derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) (t - x) +
      qCLM q x (zeroExtendHalfLine fv (t - x)) -
      (1 / 2 : ℂ) •
        (∫ τ in (0 : ℝ)..x, qCLM q τ) (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - x)) -
      (1 / 4 : ℂ) • (∫ s in x..t,
        (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
          (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - s))) -
      wtX q x x (zeroExtendHalfLine fv (t - x)) +
      ∫ s in x..t, wtXX q x s (zeroExtendHalfLine fv (t - s))
  else 0

theorem uBetaXXOn_def {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaXXOn T q fv x t =
      if x ≤ t then
        derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) (t - x) +
          qCLM q x (zeroExtendHalfLine fv (t - x)) -
          (1 / 2 : ℂ) •
            (∫ τ in (0 : ℝ)..x, qCLM q τ)
              (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - x)) -
          (1 / 4 : ℂ) • (∫ s in x..t,
            (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
              (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - s))) -
          wtX q x x (zeroExtendHalfLine fv (t - x)) +
          ∫ s in x..t, wtXX q x s (zeroExtendHalfLine fv (t - s))
      else 0 := rfl

/-- Second spatial derivative $u^{f_{\mathrm{v}}}_{xx}(x, t)$ of `uBeta`. -/
@[expose] def uBetaXX {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  if x ≤ t then
    deriv (deriv (zeroExtendHalfLine fv)) (t - x) +
      qCLM q x (zeroExtendHalfLine fv (t - x)) -
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ) (deriv (zeroExtendHalfLine fv) (t - x)) -
      (1 / 4 : ℂ) • (∫ s in x..t,
        (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2)) (deriv (zeroExtendHalfLine fv) (t - s))) -
      wtX q x x (zeroExtendHalfLine fv (t - x)) +
      ∫ s in x..t, wtXX q x s (zeroExtendHalfLine fv (t - s))
  else 0

theorem uBetaXX_def {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaXX q fv x t =
      if x ≤ t then
        deriv (deriv (zeroExtendHalfLine fv)) (t - x) +
          qCLM q x (zeroExtendHalfLine fv (t - x)) -
          (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ) (deriv (zeroExtendHalfLine fv) (t - x)) -
          (1 / 4 : ℂ) • (∫ s in x..t,
            (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
              (deriv (zeroExtendHalfLine fv) (t - s))) -
          wtX q x x (zeroExtendHalfLine fv (t - x)) +
          ∫ s in x..t, wtXX q x s (zeroExtendHalfLine fv (t - s))
      else 0 := rfl

@[simp, grind =]
theorem uBetaX_of_gt {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (htx : t < x) :
    uBetaX q fv x t = 0 := ite_eq_right (not_le.mpr htx)

@[simp, grind =]
theorem uBetaXX_of_gt {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (htx : t < x) :
    uBetaXX q fv x t = 0 := ite_eq_right (not_le.mpr htx)

theorem uBetaXOn_eq_uBetaX_of_pos {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 < x) (ht : t ≤ T) :
    uBetaXOn T q fv x t = uBetaX q fv x t := by
  by_cases hxt : x ≤ t
  · simp only [uBetaXOn_def, uBetaX_def, ite_eq_left hxt]
    rw [hfv.derivWithin_Iic_eq_deriv_of_lt (by linarith)]
  · simp only [uBetaXOn_def, uBetaX_def, ite_eq_right hxt]

theorem uBetaXXOn_eq_uBetaXX_of_pos {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 < x) (ht : t ≤ T) :
    uBetaXXOn T q fv x t = uBetaXX q fv x t := by
  by_cases hxt : x ≤ t
  · simp only [uBetaXXOn_def, uBetaXX_def, ite_eq_left hxt]
    have h1 := hfv.derivWithin_derivWithin_Iic_eq_of_lt (t := t - x) (by linarith)
    have h2 := hfv.derivWithin_Iic_eq_deriv_of_lt (t := t - x) (by linarith)
    have h3 : ∫ s in x..t,
        (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
          (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - s)) =
        ∫ s in x..t,
          (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
            (deriv (zeroExtendHalfLine fv) (t - s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hxt] at hs
      rw [hfv.derivWithin_Iic_eq_deriv_of_lt (by linarith [hs.1])]
    rw [h1, h2, h3]
  · simp only [uBetaXXOn_def, uBetaXX_def, ite_eq_right hxt]

theorem uBetaXOn_eq_uBetaX_of_isSmoothControl {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {x t : ℝ} (hx : 0 ≤ x) (ht : t ≤ T) :
    uBetaXOn T q fv x t = uBetaX q fv x t := by
  by_cases hxt : x ≤ t
  · simp only [uBetaXOn_def, uBetaX_def, ite_eq_left hxt]
    rw [hfv.derivWithin_Iic_eq_deriv (by linarith)]
  · simp only [uBetaXOn_def, uBetaX_def, ite_eq_right hxt]

theorem uBetaXXOn_eq_uBetaXX_of_isSmoothControl {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {x t : ℝ} (hx : 0 ≤ x) (ht : t ≤ T) :
    uBetaXXOn T q fv x t = uBetaXX q fv x t := by
  by_cases hxt : x ≤ t
  · simp only [uBetaXXOn_def, uBetaXX_def, ite_eq_left hxt]
    have h1 := hfv.derivWithin_derivWithin_Iic_eq (t := t - x) (by linarith)
    have h2 := hfv.derivWithin_Iic_eq_deriv (t := t - x) (by linarith)
    have h3 : ∫ s in x..t,
        (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
          (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - s)) =
        ∫ s in x..t,
          (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
            (deriv (zeroExtendHalfLine fv) (t - s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hxt] at hs
      rw [hfv.derivWithin_Iic_eq_deriv (by linarith [hs.1])]
    rw [h1, h2, h3]
  · simp only [uBetaXXOn_def, uBetaXX_def, ite_eq_right hxt]

lemma intervalIntegrable_qCLM_shear_op {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {z s : ℝ} (hz : 0 ≤ z) (hzs : z ≤ s) :
    IntervalIntegrable (fun y ↦ qCLM q ((s + y) / 2)) volume z s ∧
    IntervalIntegrable (fun y ↦ qCLM q ((s - y) / 2)) volume z s := by
  have h1 := ((hq.intervalIntegrable (by linarith : 0 ≤ (s + z) / 2)
    (hz.trans hzs)).comp_add_left (s / 2)).comp_mul_left (c := 1 / 2) (by norm_num)
  have hp : IntervalIntegrable (fun y ↦ qCLM q ((s + y) / 2)) volume z s := by
    rwa [show ((s + z) / 2 - s / 2) / (1 / 2) = z by ring,
      show (s - s / 2) / (1 / 2) = s by ring,
      show (fun y : ℝ ↦ qCLM q (s / 2 + 1 / 2 * y)) =
        fun y ↦ qCLM q ((s + y) / 2) by ext y; ring_nf] at h1
  have h2 := (((hq.intervalIntegrable le_rfl
    (by linarith : 0 ≤ (s - z) / 2)).comp_sub_left (s / 2)).symm).comp_mul_left
    (c := 1 / 2) (by norm_num)
  have hm : IntervalIntegrable (fun y ↦ qCLM q ((s - y) / 2)) volume z s := by
    rwa [show (s / 2 - (s - z) / 2) / (1 / 2) = z by ring,
      show (s / 2 - 0) / (1 / 2) = s by ring,
      show (fun y : ℝ ↦ qCLM q (s / 2 - 1 / 2 * y)) =
        fun y ↦ qCLM q ((s - y) / 2) by ext y; ring_nf] at h2
  exact ⟨hp, hm⟩

private lemma wZeroOp_sub_diag_x {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) :
    wZeroOp q x s - wZeroOp q s s =
      ∫ y in x..s, (1 / 4 : ℂ) • (qCLM q ((s + y) / 2) + qCLM q ((s - y) / 2)) := by
  have hs : 0 ≤ s := hx.trans hxs
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable le_rfl (by linarith : 0 ≤ (s - x) / 2))
    (hq.intervalIntegrable (by linarith : 0 ≤ (s - x) / 2) (by linarith : 0 ≤ (s + x) / 2))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable le_rfl (by linarith : 0 ≤ (s + x) / 2))
    (hq.intervalIntegrable (by linarith : 0 ≤ (s + x) / 2) hs)
  have hlhs : wZeroOp q x s - wZeroOp q s s =
      (1 / 2 : ℂ) • ((∫ τ in (0 : ℝ)..((s - x) / 2), qCLM q τ) +
        (∫ τ in ((s + x) / 2)..s, qCLM q τ)) := by
    rw [wZeroOp_def, wZeroOp_def, sub_self, vZeroOp_zero_left, vZeroOp_def,
      show s + s = 2 * s by ring, mul_div_cancel_left₀ s two_ne_zero, ← smul_sub]
    have hsum : (∫ τ in (0 : ℝ)..s, qCLM q τ) - (∫ τ in ((s - x) / 2)..((s + x) / 2), qCLM q τ) =
        (∫ τ in (0 : ℝ)..((s - x) / 2), qCLM q τ) + (∫ τ in ((s + x) / 2)..s, qCLM q τ) := by
      rw [← ha2, ← ha1]; abel
    rw [neg_smul, ← smul_neg, neg_sub, hsum]
  have hp : ∫ y in x..s, qCLM q ((s + y) / 2) =
      (2 : ℝ) • ∫ τ in ((s + x) / 2)..s, qCLM q τ := by
    have hs1 := intervalIntegral.integral_comp_div_add (f := qCLM q) (a := x) (b := s)
      two_ne_zero (s / 2)
    have hcongr : ∫ y in x..s, qCLM q (y / 2 + s / 2) = ∫ y in x..s, qCLM q ((s + y) / 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [show y / 2 + s / 2 = (s + y) / 2 by ring]
    rw [← hcongr, hs1, show x / 2 + s / 2 = (s + x) / 2 by ring, show s / 2 + s / 2 = s by ring]
  have hm : ∫ y in x..s, qCLM q ((s - y) / 2) =
      (2 : ℝ) • ∫ τ in (0 : ℝ)..((s - x) / 2), qCLM q τ := by
    have hs1 := intervalIntegral.integral_comp_sub_div (f := qCLM q) (a := x) (b := s)
      two_ne_zero (s / 2)
    have hcongr : ∫ y in x..s, qCLM q (s / 2 - y / 2) = ∫ y in x..s, qCLM q ((s - y) / 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [show s / 2 - y / 2 = (s - y) / 2 by ring]
    rw [← hcongr, hs1, sub_self, show s / 2 - x / 2 = (s - x) / 2 by ring]
  obtain ⟨hi_p, hi_m⟩ := intervalIntegrable_qCLM_shear_op hq hx hxs
  rw [hlhs, intervalIntegral.integral_smul, intervalIntegral.integral_add hi_p hi_m, hp, hm,
    ← smul_add, ← algebraMap_smul ℂ (2 : ℝ), smul_smul, add_comm]
  norm_num

lemma continuousOn_comp_sub_left {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {t a b : ℝ} (ha : 0 ≤ a) (hbt : b ≤ t) (hg : ContinuousOn g (Icc 0 t)) :
    ContinuousOn (fun s ↦ g (t - s)) (Icc a b) :=
  hg.comp (continuous_const.sub continuous_id).continuousOn
    fun _ hs ↦ ⟨by linarith [hs.2, hbt], by linarith [ha, hs.1]⟩

lemma intervalIntegrable_comp_sub_left {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) :
    IntervalIntegrable (fun s ↦ g (t - s)) volume a b :=
  (continuousOn_comp_sub_left ha hbt hg).intervalIntegrable_of_Icc hab

lemma integral_comp_sub_left_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {t a b : ℝ} (_ha : 0 ≤ a) (_hab : a ≤ b) (_hbt : b ≤ t)
    (hftc : ∀ u v : ℝ, u ≤ v → v ≤ t → g v - g u = ∫ r in u..v, g' r) :
    ∫ y in a..b, g' (t - y) = g (t - a) - g (t - b) := by
  have h := intervalIntegral.integral_comp_sub_left g' t (a := a) (b := b)
  rwa [← hftc (t - b) (t - a) (by linarith) (by linarith)] at h

lemma intervalIntegrable_qCLM_apply_cont {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {v : ℝ → Vec n}
    (hv : ContinuousOn v (Icc a b)) :
    IntervalIntegrable (fun s ↦ qCLM q s (v s)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hq_on := hq.integrableOn_Icc ha hab
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (hq_on.norm.mul_const (max M 0)).mono'
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec n)
      (F := Vec n)).continuous.comp_aestronglyMeasurable
      (hq_on.aestronglyMeasurable.prodMk (hv.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left _ _)) (norm_nonneg _))

lemma intervalIntegrable_q0_apply_sub {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    {v : ℝ → Vec n} (hv : ContinuousOn v (Icc 0 t)) :
    IntervalIntegrable (fun y ↦ (∫ τ in (0 : ℝ)..y, qCLM q τ) (v (t - y))) volume 0 x := by
  have hp := intervalIntegral.continuousOn_primitive_interval'
    (hq.intervalIntegrable le_rfl (hx.trans hxt)) left_mem_uIcc
  rw [uIcc_of_le (hx.trans hxt)] at hp
  exact ((hp.mono (Icc_subset_Icc_right hxt)).clm_apply
    (continuousOn_comp_sub_left le_rfl hxt hv)).intervalIntegrable_of_Icc hx

lemma integral_sub_tail_eq_neg_head {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (hF : IntervalIntegrable F volume 0 t) :
    (∫ y in x..t, F y) - ∫ y in (0 : ℝ)..t, F y = -∫ y in (0 : ℝ)..x, F y := by
  have ht := hx.trans hxt
  have h1 : IntervalIntegrable F volume 0 x :=
    hF.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact Icc_subset_Icc_right hxt)
  have h2 : IntervalIntegrable F volume x t :=
    hF.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hxt]; exact Icc_subset_Icc_left hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; abel

lemma integrableOn_shear_qCLM_apply {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t : ℝ} (ht : 0 ≤ t) {h : ℝ → Vec n}
    (hh_cont : ContinuousOn h (Icc 0 t)) (sgn : ℂ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      ((1 / 4 : ℂ) • (qCLM q ((p.2 + p.1) / 2) + sgn • qCLM q ((p.2 - p.1) / 2))) (h (t - p.2)))
      (spacetimeTri t) volume :=
  integrableOn_opMat_apply_of_compact (measurableSet_charTri t) (isCompact_spacetimeTri t) le_rfl
    (((integrableOn_qCLM_add_shear hq ht).add ((integrableOn_qCLM_shear hq t).smul sgn)).smul
      (1 / 4 : ℂ))
    (hh_cont.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ t - p.2) (spacetimeTri t))
      fun _ hp ↦ ⟨by linarith [hp.2.2], by linarith [hp.1, hp.2.1]⟩)

lemma integral_qCLM_apply_shear_split {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t y : ℝ} (hy : y ∈ Icc 0 t) {h : ℝ → Vec n}
    (hh_cont : ContinuousOn h (Icc 0 t)) (sgn : ℂ) :
    (1 / 4 : ℂ) • (∫ s in y..t,
        (qCLM q ((s + y) / 2) + sgn • qCLM q ((s - y) / 2)) (h (t - s))) =
      (1 / 2 : ℂ) • (∫ σ in y..((t + y) / 2), qCLM q σ (h (t + y - 2 * σ))) +
      sgn • (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (h (t - y - 2 * σ)) := by
  have hh_sub := continuousOn_comp_sub_left hy.1 le_rfl hh_cont (b := t)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_sub
  have hqp : IntervalIntegrable (fun s ↦ qCLM q ((s + y) / 2)) volume y t := by
    have h1 := ((hq.intervalIntegrable hy.1 (by linarith [hy.1, hy.2] : 0 ≤ (t + y) / 2)
      ).comp_add_right (y / 2)).comp_mul_left (c := 1 / 2) (by norm_num)
    rwa [show (y - y / 2) / (1 / 2) = y by ring,
      show ((t + y) / 2 - y / 2) / (1 / 2) = t by ring,
      show (fun s : ℝ ↦ qCLM q (1 / 2 * s + y / 2)) =
        fun s ↦ qCLM q ((s + y) / 2) by ext s; ring_nf] at h1
  have hqm : IntervalIntegrable (fun s ↦ qCLM q ((s - y) / 2)) volume y t := by
    have h2 := ((hq.intervalIntegrable le_rfl (by linarith [hy.2] : 0 ≤ (t - y) / 2)
      ).comp_sub_right (y / 2)).comp_mul_left (c := 1 / 2) (by norm_num)
    rwa [show (0 + y / 2) / (1 / 2) = y by ring,
      show ((t - y) / 2 + y / 2) / (1 / 2) = t by ring,
      show (fun s : ℝ ↦ qCLM q (1 / 2 * s - y / 2)) =
        fun s ↦ qCLM q ((s - y) / 2) by ext s; ring_nf] at h2
  have mk_ii : ∀ {K : ℝ → OpMat n}, IntervalIntegrable K volume y t →
      IntervalIntegrable (fun s ↦ K s (h (t - s))) volume y t := fun hK ↦ by
    have hKon := (intervalIntegrable_iff_integrableOn_Icc_of_le hy.2).mp hK
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.2]
    refine (hKon.norm.mul_const (max M 0)).mono'
      ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec n)
        (F := Vec n)).continuous.comp_aestronglyMeasurable
        (hKon.aestronglyMeasurable.prodMk (hh_sub.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left _ _)) (norm_nonneg _))
  have hsp : ∫ s in y..t, (qCLM q ((s + y) / 2) + sgn • qCLM q ((s - y) / 2)) (h (t - s)) =
      (∫ s in y..t, qCLM q ((s + y) / 2) (h (t - s))) +
      sgn • ∫ s in y..t, qCLM q ((s - y) / 2) (h (t - s)) := by
    simp_rw [add_apply, smul_apply]
    have h2 : IntervalIntegrable (fun s ↦ sgn • qCLM q ((s - y) / 2) (h (t - s))) volume y t :=
      (mk_ii hqm).smul sgn
    rw [intervalIntegral.integral_add (mk_ii hqp) h2, intervalIntegral.integral_smul]
  have hp_sub : ∫ s in y..t, qCLM q ((s + y) / 2) (h (t - s)) =
      (2 : ℝ) • ∫ σ in y..((t + y) / 2), qCLM q σ (h (t + y - 2 * σ)) := by
    have hs := intervalIntegral.integral_comp_div_add
      (f := fun σ ↦ qCLM q σ (h (t + y - 2 * σ))) (a := y) (b := t) two_ne_zero (y / 2)
    have hcongr : ∫ s in y..t, qCLM q (s / 2 + y / 2) (h (t + y - 2 * (s / 2 + y / 2))) =
        ∫ s in y..t, qCLM q ((s + y) / 2) (h (t - s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show s / 2 + y / 2 = (s + y) / 2 by ring,
          show t + y - 2 * ((s + y) / 2) = t - s by ring]
    rw [← hcongr, hs, show y / 2 + y / 2 = y by ring, show t / 2 + y / 2 = (t + y) / 2 by ring]
  have hm_sub : ∫ s in y..t, qCLM q ((s - y) / 2) (h (t - s)) =
      (2 : ℝ) • ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (h (t - y - 2 * σ)) := by
    have hs := intervalIntegral.integral_comp_div_sub
      (f := fun σ ↦ qCLM q σ (h (t - y - 2 * σ))) (a := y) (b := t) two_ne_zero (y / 2)
    have hcongr : ∫ s in y..t, qCLM q (s / 2 - y / 2) (h (t - y - 2 * (s / 2 - y / 2))) =
        ∫ s in y..t, qCLM q ((s - y) / 2) (h (t - s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show s / 2 - y / 2 = (s - y) / 2 by ring,
          show t - y - 2 * ((s - y) / 2) = t - s by ring]
    rw [← hcongr, hs, sub_self, show t / 2 - y / 2 = (t - y) / 2 by ring]
  rw [hsp, hp_sub, hm_sub, smul_add]
  simp_rw [← algebraMap_smul ℂ (2 : ℝ), map_ofNat]
  have h14 : ∀ v : Vec n, (1 / 4 : ℂ) • (2 : ℂ) • v = (1 / 2 : ℂ) • v := fun v ↦ by
    rw [smul_smul]; norm_num
  have h24 : ∀ v : Vec n, (1 / 4 : ℂ) • sgn • (2 : ℂ) • v = sgn • (1 / 2 : ℂ) • v := fun v ↦ by
    rw [smul_comm (1 / 4 : ℂ) sgn, h14]
  rw [h14, h24]

/-- First spatial FTC identity
$u^{f_{\mathrm{v}}}_{\beta}(x, t) - u^{f_{\mathrm{v}}}_{\beta}(0, t) =
\int_0^x (u^{f_{\mathrm{v}}}_{\beta})_x(y, t)\,dy$ for $0 \le x \le t \le T$. -/
theorem uBeta_sub_zero_left_eq_integral_uBetaXOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ x ∈ Icc 0 t,
      uBeta q fv x t - uBeta q fv 0 t = ∫ y in (0 : ℝ)..x, uBetaXOn T q fv y t := by
  let g := zeroExtendHalfLine fv
  let g' := derivWithin g (Iic T)
  have hsubT : Icc 0 t ⊆ Iic T := fun _ hx ↦ hx.2.trans ht.2
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hfv.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono hsubT
  have hg'_cont : ContinuousOn g' (Icc 0 t) := by
    have hc := hfv.derivWithin_Iic.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono hsubT
    rwa [zeroExtendHalfLine_derivWithin_Iic_eq] at hc
  have hg_ftc : ∀ a b : ℝ, a ≤ b → b ≤ t → g b - g a = ∫ r in a..b, g' r := fun a b hab hbt ↦
    (hfv.integral_derivWithin_Iic_eq hab (hbt.trans ht.2)).symm
  have hg_sub_ftc : ∀ x ∈ Icc 0 t, g (t - x) - g (t - 0) = ∫ y in (0 : ℝ)..x, -g' (t - y) := by
    intro x hx
    rw [sub_zero, intervalIntegral.integral_neg,
      integral_comp_sub_left_ftc le_rfl hx.1 hx.2 hg_ftc, sub_zero]
    abel
  let fw0 : ℝ × ℝ → Vec n := fun p ↦
    ((1 / 4 : ℂ) • (qCLM q ((p.2 + p.1) / 2) + (1 : ℂ) • qCLM q ((p.2 - p.1) / 2))) (g (t - p.2))
  have hfw0_int : IntegrableOn fw0 (spacetimeTri t) volume :=
    integrableOn_shear_qCLM_apply hq ht.1 hg_cont (1 : ℂ)
  let fwt : ℝ × ℝ → Vec n := fun p ↦ wtX q p.1 p.2 (g (t - p.2))
  have hfwt_int : IntegrableOn fwt (spacetimeTri t) volume :=
    ((continuousOn_wtX hq t).clm_apply
      (hg_cont.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ t - p.2) (spacetimeTri t))
        fun _ hp ↦ ⟨by linarith [hp.2.2], by linarith [hp.1, hp.2.1]⟩)).integrableOn_compact
      (isCompact_spacetimeTri t)
  have hsub_tri : ∀ x ∈ Icc 0 t,
      {p : ℝ × ℝ | x < p.1 ∧ p.1 < p.2 ∧ p.2 < t} ⊆ spacetimeTri t := fun x hx p hp ↦
    ⟨hx.1.trans hp.1.le, hp.2.1.le, hp.2.2.le⟩
  obtain ⟨hii_fw0, _, _⟩ := fubini_tri_lower ht.1 (hfw0_int.mono_set (hsub_tri 0 ⟨le_rfl, ht.1⟩))
  obtain ⟨hii_fwt, _, _⟩ := fubini_tri_lower ht.1 (hfwt_int.mono_set (hsub_tri 0 ⟨le_rfl, ht.1⟩))
  have hi_g' : IntervalIntegrable (fun y ↦ -g' (t - y)) volume 0 t :=
    (intervalIntegrable_comp_sub_left le_rfl ht.1 le_rfl hg'_cont).neg
  have hdiag_slice : ContinuousOn (fun s : ℝ ↦ (s, s)) (Icc 0 t) :=
    (continuous_id.prodMk continuous_id).continuousOn
  have hw0_s_cont : ContinuousOn (fun s ↦ wZeroOp q s s (g (t - s))) (Icc 0 t) :=
    ((continuousOn_wZeroOp hq t).comp hdiag_slice fun _ hs ↦ ⟨hs.1, le_rfl, hs.2⟩).clm_apply
      (continuousOn_comp_sub_left le_rfl le_rfl hg_cont)
  have hw0_diag_eq : ∀ y : ℝ,
      wZeroOp q y y = -(1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..y, qCLM q τ := fun y ↦ by
    rw [wZeroOp_def, sub_self, vZeroOp_zero_left, show y + y = 2 * y by ring,
      mul_div_cancel_left₀ y two_ne_zero, neg_smul]
  have hwt_sub : ∀ x ∈ Icc 0 t,
      (∫ s in x..t, wtOp q x s (g (t - s))) - ∫ s in (0 : ℝ)..t, wtOp q 0 s (g (t - s)) =
      ∫ y in (0 : ℝ)..x, ∫ s in y..t, wtX q y s (g (t - s)) := by
    intro x hx
    have hsplit : ∀ z ∈ Icc 0 t,
        ∫ s in z..t, wtOp q z s (g (t - s)) =
          -∫ y in z..t, ∫ s in y..t, wtX q y s (g (t - s)) := by
      intro z hz
      have hcongr : ∫ s in z..t, wtOp q z s (g (t - s)) =
          -∫ s in z..t, ∫ y in z..s, wtX q y s (g (t - s)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hz.2] at hs
        rw [wtOp_eq_neg_integral_wtX hq hz.1 hs.1, neg_apply, neg_inj]
        have hslice : ContinuousOn (fun y : ℝ ↦ (y, s)) (Icc z s) :=
          (continuous_id.prodMk continuous_const).continuousOn
        have hi_wtX : IntervalIntegrable (fun y ↦ wtX q y s) volume z s :=
          ((continuousOn_wtX hq t).comp hslice fun _ hy ↦
            ⟨hz.1.trans hy.1, hy.2, hs.2⟩).intervalIntegrable_of_Icc hs.1
        exact ContinuousLinearMap.intervalIntegral_apply hi_wtX (g (t - s))
      obtain ⟨_, _, hfub_z⟩ := fubini_tri_lower hz.2 (hfwt_int.mono_set (hsub_tri z hz))
      rw [hcongr, ← hfub_z]
    rw [hsplit x hx, hsplit 0 ⟨le_rfl, ht.1⟩, sub_neg_eq_add, neg_add_eq_sub,
      ← neg_sub (∫ y in x..t, _) (∫ y in (0 : ℝ)..t, _),
      integral_sub_tail_eq_neg_head hx.1 hx.2 hii_fwt, neg_neg]
  have hw0_sub : ∀ x ∈ Icc 0 t,
      (∫ s in x..t, wZeroOp q x s (g (t - s))) -
        ∫ s in (0 : ℝ)..t, wZeroOp q 0 s (g (t - s)) =
      ∫ y in (0 : ℝ)..x, (-(wZeroOp q y y (g (t - y))) - ∫ s in y..t, fw0 (y, s)) := by
    intro x hx
    have hsplit : ∀ z ∈ Icc 0 t,
        ∫ s in z..t, wZeroOp q z s (g (t - s)) =
          (∫ s in z..t, wZeroOp q s s (g (t - s))) +
            ∫ y in z..t, ∫ s in y..t, fw0 (y, s) := by
      intro z hz
      have hi_diag : IntervalIntegrable (fun s ↦ wZeroOp q s s (g (t - s))) volume z t :=
        (hw0_s_cont.mono (Icc_subset_Icc_left hz.1)).intervalIntegrable_of_Icc hz.2
      obtain ⟨_, hii_s, hfub_z⟩ := fubini_tri_lower hz.2 (hfw0_int.mono_set (hsub_tri z hz))
      have hcongr : ∫ s in z..t, wZeroOp q z s (g (t - s)) =
          (∫ s in z..t, wZeroOp q s s (g (t - s))) +
            ∫ s in z..t, ∫ y in z..s, fw0 (y, s) := by
        rw [← intervalIntegral.integral_add hi_diag hii_s]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hz.2] at hs
        obtain ⟨h1, h2⟩ := intervalIntegrable_qCLM_shear_op hq hz.1 hs.1
        have hsub_w : wZeroOp q z s = wZeroOp q s s +
            ∫ y in z..s, (1 / 4 : ℂ) • (qCLM q ((s + y) / 2) + qCLM q ((s - y) / 2)) :=
          sub_eq_iff_eq_add'.mp (wZeroOp_sub_diag_x hq hz.1 hs.1)
        have hi_q : IntervalIntegrable
            (fun y ↦ (1 / 4 : ℂ) • (qCLM q ((s + y) / 2) + qCLM q ((s - y) / 2)))
            volume z s := (h1.add h2).smul (1 / 4 : ℂ)
        rw [hsub_w, add_apply, ContinuousLinearMap.intervalIntegral_apply hi_q (g (t - s))]
        simp only [fw0, one_smul]
      rw [hcongr, hfub_z]
    rw [hsplit x hx, hsplit 0 ⟨le_rfl, ht.1⟩]
    have hi_d0 : IntervalIntegrable (fun s ↦ wZeroOp q s s (g (t - s))) volume 0 t :=
      hw0_s_cont.intervalIntegrable_of_Icc ht.1
    have hd1 : IntervalIntegrable (fun y ↦ wZeroOp q y y (g (t - y))) volume 0 x :=
      hi_d0.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have hf1 : IntervalIntegrable (fun y ↦ ∫ s in y..t, fw0 (y, s)) volume 0 x :=
      hii_fw0.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have hsub1 := integral_sub_tail_eq_neg_head hx.1 hx.2 hi_d0
    have hsub2 := integral_sub_tail_eq_neg_head hx.1 hx.2 hii_fw0
    have hrhs : ∫ y in (0 : ℝ)..x, (-(wZeroOp q y y (g (t - y))) - ∫ s in y..t, fw0 (y, s)) =
        (-∫ y in (0 : ℝ)..x, wZeroOp q y y (g (t - y))) -
          ∫ y in (0 : ℝ)..x, ∫ s in y..t, fw0 (y, s) := by
      have hd1n : IntervalIntegrable (fun y ↦ -(wZeroOp q y y (g (t - y)))) volume 0 x := hd1.neg
      rw [intervalIntegral.integral_sub hd1n hf1, intervalIntegral.integral_neg]
    rw [hrhs]
    calc (∫ s in x..t, wZeroOp q s s (g (t - s))) + (∫ y in x..t, ∫ s in y..t, fw0 (y, s)) -
          ((∫ s in (0 : ℝ)..t, wZeroOp q s s (g (t - s))) +
            ∫ y in (0 : ℝ)..t, ∫ s in y..t, fw0 (y, s))
        = ((∫ s in x..t, wZeroOp q s s (g (t - s))) -
            ∫ s in (0 : ℝ)..t, wZeroOp q s s (g (t - s))) +
          ((∫ y in x..t, ∫ s in y..t, fw0 (y, s)) -
            ∫ y in (0 : ℝ)..t, ∫ s in y..t, fw0 (y, s)) := by abel
      _ = (-∫ y in (0 : ℝ)..x, wZeroOp q y y (g (t - y))) -
            ∫ y in (0 : ℝ)..x, ∫ s in y..t, fw0 (y, s) := by rw [hsub1, hsub2]; abel
  intro x hx
  have hw_split : ∀ z ∈ Icc 0 t,
      ∫ s in z..t, wOp q z s (g (t - s)) =
        (∫ s in z..t, wZeroOp q z s (g (t - s))) + ∫ s in z..t, wtOp q z s (g (t - s)) := by
    intro z hz
    have hc_g := continuousOn_comp_sub_left hz.1 le_rfl hg_cont (b := t)
    have hslice : ContinuousOn (fun s : ℝ ↦ (z, s)) (Icc z t) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h_w0 : IntervalIntegrable (fun s ↦ wZeroOp q z s (g (t - s))) volume z t :=
      (((continuousOn_wZeroOp hq t).comp hslice fun _ hs ↦ ⟨hz.1, hs.1, hs.2⟩).clm_apply
        hc_g).intervalIntegrable_of_Icc hz.2
    have h_wt : IntervalIntegrable (fun s ↦ wtOp q z s (g (t - s))) volume z t :=
      (((continuousOn_wtOp hq t).comp hslice fun _ hs ↦ ⟨hz.1, hs.1, hs.2⟩).clm_apply
        hc_g).intervalIntegrable_of_Icc hz.2
    rw [← intervalIntegral.integral_add h_w0 h_wt]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hz.2] at hs
    rw [wOp_eq_wZeroOp_add_wtOp hq hz.1 hs.1, add_apply]
  have hi1 : IntervalIntegrable (fun y ↦ -g' (t - y)) volume 0 x :=
    hi_g'.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have hi2 : IntervalIntegrable
      (fun y ↦ -(wZeroOp q y y (g (t - y))) - ∫ s in y..t, fw0 (y, s)) volume 0 x :=
    (((hw0_s_cont.intervalIntegrable_of_Icc ht.1).neg).sub hii_fw0).mono_set
      (by rw [uIcc_of_le ht.1, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have hi3 : IntervalIntegrable (fun y ↦ ∫ s in y..t, wtX q y s (g (t - s))) volume 0 x :=
    hii_fwt.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have hsum :
      uBeta q fv x t - uBeta q fv 0 t =
      ∫ y in (0 : ℝ)..x,
        ((-g' (t - y) + (-(wZeroOp q y y (g (t - y))) - ∫ s in y..t, fw0 (y, s))) +
          ∫ s in y..t, wtX q y s (g (t - s))) := by
    rw [uBeta_of_le q fv hx.2, uBeta_of_le q fv ht.1]
    change (g (t - x) + ∫ s in x..t, wOp q x s (g (t - s))) -
        (g (t - 0) + ∫ s in (0 : ℝ)..t, wOp q 0 s (g (t - s))) = _
    rw [hw_split x hx, hw_split 0 ⟨le_rfl, ht.1⟩, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, ← hg_sub_ftc x hx, ← hw0_sub x hx, ← hwt_sub x hx]
    abel
  rw [hsum]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.1] at hy
  have hdiag : -(wZeroOp q y y (g (t - y))) =
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..y, qCLM q τ) (g (t - y)) := by
    rw [hw0_diag_eq y, smul_apply, neg_smul, neg_neg]
  have hfw0_y : ∫ s in y..t, fw0 (y, s) =
      (1 / 2 : ℂ) • (∫ σ in y..((t + y) / 2), qCLM q σ (g (t + y - 2 * σ))) +
      (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g (t - y - 2 * σ)) := by
    have heq : ∫ s in y..t, fw0 (y, s) =
        (1 / 4 : ℂ) • ∫ s in y..t, (qCLM q ((s + y) / 2) + qCLM q ((s - y) / 2)) (g (t - s)) := by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [fw0]
    have hsp := integral_qCLM_apply_shear_split hq ⟨hy.1, hy.2.trans hx.2⟩ hg_cont (1 : ℂ)
    simp only [one_smul] at hsp
    exact heq.trans hsp
  rw [uBetaXOn_def, ite_eq_left (hy.2.trans hx.2), hdiag, hfw0_y]
  dsimp only [g, g']; abel

lemma spatial_deriv_two_q_diag {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) {g g' : ℝ → Vec n}
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg'_cont : ContinuousOn g' (Icc 0 t))
    (hg_ftc : ∀ a b : ℝ, a ≤ b → b ≤ t → g b - g a = ∫ r in a..b, g' r) :
    (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ) (g (t - x)) =
      ∫ y in (0 : ℝ)..x,
        ((1 / 2 : ℂ) • qCLM q y (g (t - y)) -
          (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..y, qCLM q τ) (g' (t - y))) := by
  have ht : 0 ≤ t := hx.trans hxt
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < x}
  have hsub : D ⊆ Icc 0 t ×ˢ Icc 0 t := fun p hp ↦
    ⟨⟨hp.1.le, (hp.2.1.trans hp.2.2).le.trans hxt⟩,
      ⟨(hp.1.trans hp.2.1).le, hp.2.2.le.trans hxt⟩⟩
  have hm : MeasurableSet D := by
    have heq : D = {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < x}) := by
      ext p; simp [D]
    rw [heq]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  obtain ⟨_, _, hfub⟩ := fubini_tri_lower hx (integrableOn_opMat_apply_cont hm
    ((integrableOn_qCLM_fst_Icc hq ht).mono_set hsub)
    (hg'_cont.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ t - p.2) D) fun _ hp ↦
      ⟨by linarith [hp.2.2, hxt], by linarith [hp.1, hp.2.1]⟩)
    ⟨M, fun _ hp ↦ hM _ ⟨by linarith [hp.2.2, hxt], by linarith [hp.1, hp.2.1]⟩⟩)
  dsimp only [Function.comp_def] at hfub
  have h_lhs : ∫ τ in (0 : ℝ)..x, ∫ y in τ..x, qCLM q τ (g' (t - y)) =
      (∫ τ in (0 : ℝ)..x, qCLM q τ (g (t - τ))) - (∫ τ in (0 : ℝ)..x, qCLM q τ) (g (t - x)) := by
    have hi1 := intervalIntegrable_qCLM_apply_cont hq le_rfl hx
      (continuousOn_comp_sub_left le_rfl hxt hg_cont)
    have hi2 := intervalIntegrable_qCLM_apply_cont hq le_rfl hx
      (continuousOn_const (c := g (t - x)))
    rw [ContinuousLinearMap.intervalIntegral_apply (hq.intervalIntegrable le_rfl hx) (g (t - x)),
      ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hx] at hτ
    have h_g_int := intervalIntegrable_comp_sub_left hτ.1 hτ.2 hxt hg'_cont
    have h_sub := integral_comp_sub_left_ftc hτ.1 hτ.2 hxt hg_ftc
    rw [ContinuousLinearMap.intervalIntegral_comp_comm (qCLM q τ) h_g_int, h_sub, map_sub]
  have h_rhs : ∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..y, qCLM q τ (g' (t - y)) =
      ∫ y in (0 : ℝ)..x, (∫ τ in (0 : ℝ)..y, qCLM q τ) (g' (t - y)) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hx] at hy
      exact (ContinuousLinearMap.intervalIntegral_apply
        (hq.intervalIntegrable le_rfl hy.1) (g' (t - y))).symm
  have hi1 := intervalIntegrable_qCLM_apply_cont hq le_rfl hx
    (continuousOn_comp_sub_left le_rfl hxt hg_cont)
  have hi2 := intervalIntegrable_q0_apply_sub hq hx hxt hg'_cont
  have h1 : (∫ τ in (0 : ℝ)..x, qCLM q τ) (g (t - x)) =
      ∫ y in (0 : ℝ)..x, (qCLM q y (g (t - y)) - (∫ τ in (0 : ℝ)..y, qCLM q τ) (g' (t - y))) := by
    rw [intervalIntegral.integral_sub hi1 hi2]
    have heq := hfub.symm.trans h_lhs
    rw [h_rhs] at heq
    exact eq_sub_of_add_eq' (add_eq_of_eq_sub heq)
  rw [h1, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun y _ ↦ smul_sub _ _ _

lemma spatial_deriv_two_wtX {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) {g : ℝ → Vec n}
    (hg_cont : ContinuousOn g (Icc 0 t)) :
    (∫ s in x..t, wtX q x s (g (t - s))) - ∫ s in (0 : ℝ)..t, wtX q 0 s (g (t - s)) =
      ∫ y in (0 : ℝ)..x, (-wtX q y y (g (t - y)) + ∫ s in y..t, wtXX q y s (g (t - s))) := by
  have ht : 0 ≤ t := hx.trans hxt
  let fwtXX : ℝ × ℝ → Vec n := fun p ↦ wtXX q p.1 p.2 (g (t - p.2))
  have hfwtXX_int : IntegrableOn fwtXX (spacetimeTri t) volume :=
    integrableOn_opMat_apply_of_compact (measurableSet_charTri t) (isCompact_spacetimeTri t)
      le_rfl (integrableOn_wtXX_spacetimeTri hq ht)
      (hg_cont.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ t - p.2) (spacetimeTri t))
        fun _ hp ↦ ⟨by linarith [hp.2.2], by linarith [hp.1, hp.2.1]⟩)
  have hsub_tri : ∀ z ∈ Icc 0 t,
      {p : ℝ × ℝ | z < p.1 ∧ p.1 < p.2 ∧ p.2 < t} ⊆ spacetimeTri t := fun z hz p hp ↦
    ⟨hz.1.trans hp.1.le, hp.2.1.le, hp.2.2.le⟩
  obtain ⟨hii_xx, _, _⟩ := fubini_tri_lower ht (hfwtXX_int.mono_set (hsub_tri 0 ⟨le_rfl, ht⟩))
  have hdiag_slice : ContinuousOn (fun s : ℝ ↦ (s, s)) (Icc 0 t) :=
    (continuous_id.prodMk continuous_id).continuousOn
  have hdiag_cont : ContinuousOn (fun s ↦ wtX q s s (g (t - s))) (Icc 0 t) :=
    ((continuousOn_wtX hq t).comp hdiag_slice fun _ hs ↦ ⟨hs.1, le_rfl, hs.2⟩).clm_apply
      (continuousOn_comp_sub_left le_rfl le_rfl hg_cont)
  have hsplit : ∀ z ∈ Icc 0 t,
      ∫ s in z..t, wtX q z s (g (t - s)) =
        (∫ s in z..t, wtX q s s (g (t - s))) - ∫ y in z..t, ∫ s in y..t, fwtXX (y, s) := by
    intro z hz
    have hi_diag : IntervalIntegrable (fun s ↦ wtX q s s (g (t - s))) volume z t :=
      (hdiag_cont.mono (Icc_subset_Icc_left hz.1)).intervalIntegrable_of_Icc hz.2
    obtain ⟨_, hii_s, hfub_z⟩ := fubini_tri_lower hz.2 (hfwtXX_int.mono_set (hsub_tri z hz))
    have hcongr : ∫ s in z..t, wtX q z s (g (t - s)) =
        (∫ s in z..t, wtX q s s (g (t - s))) - ∫ s in z..t, ∫ y in z..s, fwtXX (y, s) := by
      rw [← intervalIntegral.integral_sub hi_diag hii_s]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hz.2] at hs
      have hii_y : IntervalIntegrable (fun y ↦ wtXX q y s) volume z s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          ((integrableOn_wtXX_x hq (hz.1.trans hs.1)).mono_set (Icc_subset_Icc_left hz.1))
      have hsub_w : wtX q z s = wtX q s s - ∫ y in z..s, wtXX q y s := by
        calc wtX q z s = wtX q s s - (wtX q s s - wtX q z s) := by abel
          _ = wtX q s s - ∫ y in z..s, wtXX q y s := by
              rw [wtX_sub_diag_eq_integral_wtXX hq hz.1 hs.1]
      rw [hsub_w, sub_apply, ContinuousLinearMap.intervalIntegral_apply hii_y (g (t - s))]
    rw [hcongr, hfub_z]
  rw [hsplit x ⟨hx, hxt⟩, hsplit 0 ⟨le_rfl, ht⟩]
  have hd0 : IntervalIntegrable (fun s ↦ wtX q s s (g (t - s))) volume 0 t :=
    hdiag_cont.intervalIntegrable_of_Icc ht
  have hd1 : IntervalIntegrable (fun y ↦ wtX q y y (g (t - y))) volume 0 x :=
    hd0.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact Icc_subset_Icc_right hxt)
  have hd1n : IntervalIntegrable (fun y ↦ -(wtX q y y (g (t - y)))) volume 0 x := hd1.neg
  have hf1 : IntervalIntegrable (fun y ↦ ∫ s in y..t, fwtXX (y, s)) volume 0 x :=
    hii_xx.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact Icc_subset_Icc_right hxt)
  have hs1 := integral_sub_tail_eq_neg_head hx hxt hd0
  have hs2 := integral_sub_tail_eq_neg_head hx hxt hii_xx
  have hrhs : ∫ y in (0 : ℝ)..x, (-wtX q y y (g (t - y)) + ∫ s in y..t, wtXX q y s (g (t - s))) =
      (-∫ y in (0 : ℝ)..x, wtX q y y (g (t - y))) +
        ∫ y in (0 : ℝ)..x, ∫ s in y..t, fwtXX (y, s) := by
    change ∫ y in (0 : ℝ)..x, (-wtX q y y (g (t - y)) + ∫ s in y..t, fwtXX (y, s)) = _
    rw [intervalIntegral.integral_add hd1n hf1, intervalIntegral.integral_neg]
  rw [hrhs]
  calc ((∫ s in x..t, wtX q s s (g (t - s))) - ∫ y in x..t, ∫ s in y..t, fwtXX (y, s)) -
        ((∫ s in (0 : ℝ)..t, wtX q s s (g (t - s))) -
          ∫ y in (0 : ℝ)..t, ∫ s in y..t, fwtXX (y, s))
      = ((∫ s in x..t, wtX q s s (g (t - s))) - ∫ s in (0 : ℝ)..t, wtX q s s (g (t - s))) -
        ((∫ y in x..t, ∫ s in y..t, fwtXX (y, s)) -
          ∫ y in (0 : ℝ)..t, ∫ s in y..t, fwtXX (y, s)) := by abel
    _ = (-∫ y in (0 : ℝ)..x, wtX q y y (g (t - y))) -
          (-∫ y in (0 : ℝ)..x, ∫ s in y..t, fwtXX (y, s)) := by rw [hs1, hs2]
    _ = (-∫ y in (0 : ℝ)..x, wtX q y y (g (t - y))) +
          ∫ y in (0 : ℝ)..x, ∫ s in y..t, fwtXX (y, s) := by abel

end Papers.arxiv_2503_09397
