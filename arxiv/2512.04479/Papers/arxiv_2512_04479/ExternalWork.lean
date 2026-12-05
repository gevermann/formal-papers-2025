module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2512_04479.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Forward Regularized Energy, Linear Momentum Balance, and External Boundary Work

Higher-order inverse-deformation chain rules, equivalence between the forward and inverse
strain-gradient regularized energies, directional first variation and integration-by-parts
reduction to linear momentum balance, and boundary external work transformation between forward and
inverse coordinates on $\Omega = [0, 1] \leftrightarrow \Omega^* = [0, \lambda]$.

## Main declarations

* `Papers.arxiv_2512_04479.contDiffOn_inv_Icc`,
  `Papers.arxiv_2512_04479.hasDerivWithinAt_inv_Icc`,
  `Papers.arxiv_2512_04479.derivWithin_inv_Icc`, `Papers.arxiv_2512_04479.hasDerivAt_inv_Ioo`,
  `Papers.arxiv_2512_04479.deriv_inv_Ioo`,
  `Papers.arxiv_2512_04479.iteratedDerivWithin_two_inv_Icc`,
  `Papers.arxiv_2512_04479.hasDerivAt_deriv_inv_Ioo`,
  `Papers.arxiv_2512_04479.iteratedDeriv_two_inv_Ioo`,
  `Papers.arxiv_2512_04479.iteratedDerivWithin_three_inv_Icc`,
  `Papers.arxiv_2512_04479.iteratedDeriv_three_inv_Ioo`: inverse smoothness and first-, second-,
  and third-derivative chain rules for mutually inverse deformations `(f, h)`.
* `Papers.arxiv_2512_04479.forwardRegEnergy`,
  `Papers.arxiv_2512_04479.forwardRegEnergy_eq_invEnergy`: forward regularized total energy
  $E_\varepsilon[\lambda, f]$ and Shield equivalence $E_\varepsilon[\lambda, f] =
  E^*_\varepsilon[\lambda, h]$ with `invEnergy` on `BarH2`.
* `Papers.arxiv_2512_04479.hasDerivAt_forwardRegEnergy_line`,
  `Papers.arxiv_2512_04479.forwardHyperstress`, `Papers.arxiv_2512_04479.forwardTotalStress`,
  `Papers.arxiv_2512_04479.forwardMomentumResidual`,
  `Papers.arxiv_2512_04479.forwardFirstVariation_ibp_subinterval`,
  `Papers.arxiv_2512_04479.forwardFirstVariation_ibp_unit`: directional derivative of
  $E_\varepsilon[\lambda, f + \alpha \eta]$ at $\alpha = 0$ and two-fold integration-by-parts
  identity on any subinterval $[x_1, x_2] \subseteq [0, 1]$ and on $[0, 1]$.
* `Papers.arxiv_2512_04479.externalWorkForward`,
  `Papers.arxiv_2512_04479.forwardFirstVariation_ibp_eq_externalWorkForward`,
  `Papers.arxiv_2512_04479.invCauchyStress`,
  `Papers.arxiv_2512_04479.forwardTotalStress_eq_invCauchyStress`,
  `Papers.arxiv_2512_04479.derivWithin_invCauchyStress_eq`,
  `Papers.arxiv_2512_04479.externalWorkForward_eq_inverse`,
  `Papers.arxiv_2512_04479.externalWorkForward_eq_inverse_of_const_stress`,
  `Papers.arxiv_2512_04479.externalWorkForward_eq_inverse_of_momentum_balance`: external
  boundary work on $[x_1, x_2]$, Cauchy stress identity and constancy under linear momentum
  balance, and inverse-deformation boundary work formulas `\eqref{wd}` and `\eqref{wd2}`.

## Source correspondence

* `1D_Dissipation.tex` (Section 2.3, lines 358–406):
  * Inverse derivative relations and forward regularized energy (lines 361–370):
    `hasDerivWithinAt_inv_Icc`, `derivWithin_inv_Icc`, `hasDerivAt_inv_Ioo`, `deriv_inv_Ioo`,
    `iteratedDerivWithin_two_inv_Icc`, `hasDerivAt_deriv_inv_Ioo`, `iteratedDeriv_two_inv_Ioo`,
    `iteratedDerivWithin_three_inv_Icc`, `iteratedDeriv_three_inv_Ioo`, `forwardRegEnergy`,
    `forwardRegEnergy_eq_invEnergy`.
  * Forward first variation and `\eqref{lmb}` (lines 371–382):
    `hasDerivAt_forwardRegEnergy_line`, `forwardHyperstress`, `forwardTotalStress`,
    `forwardMomentumResidual`, `forwardFirstVariation_ibp_subinterval`,
    `forwardFirstVariation_ibp_unit`.
  * External boundary work `\eqref{wd0}`, `\eqref{wd}`, `\eqref{wd2}`, and `\eqref{cauchy}`
    (lines 384–405): `externalWorkForward`, `forwardFirstVariation_ibp_eq_externalWorkForward`,
    `invCauchyStress`, `forwardTotalStress_eq_invCauchyStress`, `derivWithin_invCauchyStress_eq`,
    `externalWorkForward_eq_inverse`, `externalWorkForward_eq_inverse_of_const_stress`,
    `externalWorkForward_eq_inverse_of_momentum_balance`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 1. Inverse-Deformation Chain Rules & Regularized Energy Equivalence -/

section InverseChainRules

private lemma strictMonoOn_of_derivWithin_pos_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hf' : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) :
    StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hf' x (Ioo_subset_Icc_self hx)

private lemma lt_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d)
    (hf' : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) : c < d := by
  rw [← hfa, ← hfb]
  exact strictMonoOn_of_derivWithin_pos_Icc hf hf'
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

private lemma mapsTo_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d)
    (hf' : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) :
    MapsTo f (Icc a b) (Icc c d) := fun x hx ↦ by
  have hmono := (strictMonoOn_of_derivWithin_pos_Icc hf hf').monotoneOn
  exact ⟨hfa ▸ hmono (left_mem_Icc.2 hab.le) hx hx.1,
    hfb ▸ hmono hx (right_mem_Icc.2 hab.le) hx.2⟩

private lemma surjOn_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d) :
    SurjOn f (Icc a b) (Icc c d) := by
  rw [← hfa, ← hfb]
  exact intermediate_value_Icc hab.le hf.continuousOn

private lemma mapsTo_inv_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b) {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d)
    (hinv : InvOn h f (Icc a b) (Icc c d)) :
    MapsTo h (Icc c d) (Icc a b) := fun y hy ↦ by
  obtain ⟨x, hx, rfl⟩ := surjOn_of_derivWithin_pos_Icc hab hf hfa hfb hy
  rwa [hinv.1 hx]

private lemma mapsTo_inv_Ioo_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b) {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d)
    (hinv : InvOn h f (Icc a b) (Icc c d)) :
    MapsTo h (Ioo c d) (Ioo a b) := fun y hy ↦ by
  have hxIcc := mapsTo_inv_of_derivWithin_pos_Icc hab hf hfa hfb hinv (Ioo_subset_Icc_self hy)
  refine ⟨lt_of_le_of_ne hxIcc.1 fun heq ↦ ?_, lt_of_le_of_ne hxIcc.2 fun heq ↦ ?_⟩
  · have hyc : y = c := by rw [← hinv.2 (Ioo_subset_Icc_self hy), ← heq, hfa]
    exact hy.1.ne' hyc
  · have hyd : y = d := by rw [← hinv.2 (Ioo_subset_Icc_self hy), heq, hfb]
    exact hy.2.ne hyd

private lemma continuousOn_inv_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b) {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d)
    (hinv : InvOn h f (Icc a b) (Icc c d)) :
    ContinuousOn h (Icc c d) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (Icc a b ∩ t),
    ((isCompact_Icc.inter_right ht).image_of_continuousOn
      (hf.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, hy⟩
    exact ⟨⟨h y, ⟨mapsTo_inv_of_derivWithin_pos_Icc hab hf hfa hfb hinv hy, hyt⟩, hinv.2 hy⟩, hy⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hy⟩
    exact ⟨by rw [mem_preimage, hinv.1 hx]; exact hxt, hy⟩

private lemma hasDerivWithinAt_inv_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b)
    {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d)
    (hf' : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x)
    (hinv : InvOn h f (Icc a b) (Icc c d)) {y : ℝ} (hy : y ∈ Icc c d) :
    HasDerivWithinAt h (1 / derivWithin f (Icc a b) (h y)) (Icc c d) y := by
  have hmaps_h := mapsTo_inv_of_derivWithin_pos_Icc hab hf hfa hfb hinv
  have hhy : h y ∈ Icc a b := hmaps_h hy
  have hh_cont := continuousOn_inv_of_derivWithin_pos_Icc hab hf hfa hfb hinv
  have hdf_d : HasDerivWithinAt f (derivWithin f (Icc a b) (h y)) (Icc a b) (h y) :=
    (hf.differentiableOn one_ne_zero (h y) hhy).hasDerivWithinAt
  have hmap_tendsto : Tendsto h (𝓝[Icc c d \ {y}] y) (𝓝[Icc a b \ {h y}] (h y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hh_cont y hy).mono sdiff_subset |>.tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨hmaps_h hz.1, fun heq ↦ hz.2 ?_⟩
    rw [mem_singleton_iff, ← hinv.2 hz.1, heq, hinv.2 hy]
  have hslope_f : Tendsto (fun z ↦ slope f (h y) (h z)) (𝓝[Icc c d \ {y}] y)
      (𝓝 (derivWithin f (Icc a b) (h y))) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hdf_d).comp hmap_tendsto
  have hinv_slope := hslope_f.inv₀ (hf' (h y) hhy).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope, one_div]
  refine hinv_slope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [slope_def_field, hinv.2 hz.1, hinv.2 hy, inv_div]

private lemma derivWithin_inv_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b)
    {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = c) (hfb : f b = d)
    (hf' : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x)
    (hinv : InvOn h f (Icc a b) (Icc c d)) {y : ℝ} (hy : y ∈ Icc c d) :
    derivWithin h (Icc c d) y = 1 / derivWithin f (Icc a b) (h y) :=
  (hasDerivWithinAt_inv_of_derivWithin_pos_Icc hab hf hfa hfb hf' hinv hy).derivWithin
    (uniqueDiffOn_Icc (lt_of_derivWithin_pos_Icc hab hf hfa hfb hf') y hy)

private lemma contDiffOn_inv_of_derivWithin_pos_Icc {a b c d : ℝ} (hab : a < b)
    {f h : ℝ → ℝ} (hfa : f a = c) (hfb : f b = d)
    (hf' : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x)
    (hinv : InvOn h f (Icc a b) (Icc c d)) :
    ∀ n : ℕ, ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b) → ContDiffOn ℝ (n + 1 : ℕ) h (Icc c d)
  | 0, hf => by
    have hf1 : ContDiffOn ℝ 1 f (Icc a b) := by simpa using hf
    have hcd := lt_of_derivWithin_pos_Icc hab hf1 hfa hfb hf'
    have hmaps_h := mapsTo_inv_of_derivWithin_pos_Icc hab hf1 hfa hfb hinv
    have hh_cont := continuousOn_inv_of_derivWithin_pos_Icc hab hf1 hfa hfb hinv
    have hdf_cont := hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hrhs : ContinuousOn (fun y ↦ 1 / derivWithin f (Icc a b) (h y)) (Icc c d) :=
      (continuousOn_const (c := (1 : ℝ))).div (hdf_cont.comp hh_cont hmaps_h)
        fun y hy ↦ (hf' (h y) (hmaps_h hy)).ne'
    rw [Nat.zero_add, Nat.cast_one, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcd)]
    exact ⟨fun y hy ↦ (hasDerivWithinAt_inv_of_derivWithin_pos_Icc hab hf1 hfa hfb hf' hinv
      hy).differentiableWithinAt,
      hrhs.congr fun y hy ↦ derivWithin_inv_of_derivWithin_pos_Icc hab hf1 hfa hfb hf' hinv hy⟩
  | n + 1, hf => by
    have hf1 : ContDiffOn ℝ 1 f (Icc a b) := hf.of_le (by norm_cast; omega)
    have hcd := lt_of_derivWithin_pos_Icc hab hf1 hfa hfb hf'
    have hmaps_h := mapsTo_inv_of_derivWithin_pos_Icc hab hf1 hfa hfb hinv
    have hh_n : ContDiffOn ℝ (n + 1 : ℕ) h (Icc c d) :=
      contDiffOn_inv_of_derivWithin_pos_Icc hab hfa hfb hf' hinv n
        (hf.of_le (by norm_cast; omega))
    have hdf_n : ContDiffOn ℝ (n + 1 : ℕ) (derivWithin f (Icc a b)) (Icc a b) :=
      hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)
    have hrhs : ContDiffOn ℝ (n + 1 : ℕ) (fun y ↦ 1 / derivWithin f (Icc a b) (h y)) (Icc c d) :=
      contDiffOn_const.div (hdf_n.comp hh_n hmaps_h) fun y hy ↦ (hf' (h y) (hmaps_h hy)).ne'
    rw [show ((n + 1 + 1 : ℕ) : ℕ∞ω) = ((n + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hcd)]
    exact ⟨fun y hy ↦ (hasDerivWithinAt_inv_of_derivWithin_pos_Icc hab hf1 hfa hfb hf' hinv
      hy).differentiableWithinAt, by simp,
      hrhs.congr fun y hy ↦ derivWithin_inv_of_derivWithin_pos_Icc hab hf1 hfa hfb hf' hinv hy⟩

/-- If `f : [0, 1] → [0, lam]` is `C^{n+1}` with `f(0) = 0`, `f(1) = lam`, `f' > 0` on `[0, 1]`,
and `h` is its two-sided inverse on `[0, lam]`, then `h` is `C^{n+1}` on `[0, lam]`. -/
theorem contDiffOn_inv_Icc {lam : ℝ} {f h : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) :
    ContDiffOn ℝ (n + 1 : ℕ) h (Icc 0 lam) :=
  contDiffOn_inv_of_derivWithin_pos_Icc zero_lt_one hf0 hf1 hf' hinv n hf

/-- Within-interval `HasDerivWithinAt` inverse identity on `[0, lam]`. -/
theorem hasDerivWithinAt_inv_Icc {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    HasDerivWithinAt h (1 / derivWithin f (Icc 0 1) (h y)) (Icc 0 lam) y :=
  hasDerivWithinAt_inv_of_derivWithin_pos_Icc zero_lt_one hf hf0 hf1 hf' hinv hy

/-- First-derivative inverse identity `h'(y) = 1 / f'(h(y))` on `[0, lam]`. -/
theorem derivWithin_inv_Icc {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    derivWithin h (Icc 0 lam) y = 1 / derivWithin f (Icc 0 1) (h y) :=
  derivWithin_inv_of_derivWithin_pos_Icc zero_lt_one hf hf0 hf1 hf' hinv hy

/-- Interior `HasDerivAt` inverse identity on `(0, lam)`. -/
theorem hasDerivAt_inv_Ioo {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    HasDerivAt h (1 / deriv f (h y)) y := by
  have hhy : h y ∈ Ioo 0 1 :=
    mapsTo_inv_Ioo_of_derivWithin_pos_Icc zero_lt_one hf hf0 hf1 hinv hy
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hhy.1 hhy.2)]
  exact (hasDerivWithinAt_inv_Icc hf hf0 hf1 hf' hinv (Ioo_subset_Icc_self hy)).hasDerivAt
    (Icc_mem_nhds hy.1 hy.2)

/-- Interior first-derivative inverse identity `h'(y) = 1 / f'(h(y))` on `(0, lam)`. -/
theorem deriv_inv_Ioo {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    deriv h y = 1 / deriv f (h y) :=
  (hasDerivAt_inv_Ioo hf hf0 hf1 hf' hinv hy).deriv

/-- Second-derivative inverse identity `h''(y) = -f''(h(y)) / (f'(h(y)))^3` on `[0, lam]`. -/
theorem iteratedDerivWithin_two_inv_Icc {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    iteratedDerivWithin 2 h (Icc 0 lam) y =
      -iteratedDerivWithin 2 f (Icc 0 1) (h y) / (derivWithin f (Icc 0 1) (h y)) ^ 3 := by
  have hf1_c : ContDiffOn ℝ 1 f (Icc 0 1) := hf.of_le (by norm_num)
  have hlam : 0 < lam := lt_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf'
  have hmaps_h := mapsTo_inv_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hinv
  have hhy : h y ∈ Icc 0 1 := hmaps_h hy
  have hdf_d : HasDerivWithinAt (derivWithin f (Icc 0 1))
      (iteratedDerivWithin 2 f (Icc 0 1) (h y)) (Icc 0 1) (h y) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact ((hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) le_rfl).differentiableOn
      one_ne_zero (h y) hhy).hasDerivWithinAt
  have hh_d := hasDerivWithinAt_inv_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf' hinv hy
  have hcomp := ((hdf_d.comp y hh_d hmaps_h).inv (hf' (h y) hhy).ne').congr
    (fun z hz ↦ by
      simp only [Pi.inv_apply, Function.comp_apply, ← one_div]
      exact derivWithin_inv_Icc hf1_c hf0 hf1 hf' hinv hz)
    (by
      simp only [Pi.inv_apply, Function.comp_apply, ← one_div]
      exact derivWithin_inv_Icc hf1_c hf0 hf1 hf' hinv hy)
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rw [hcomp.derivWithin (uniqueDiffOn_Icc hlam y hy)]
  have hne : derivWithin f (Icc 0 1) (h y) ≠ 0 := (hf' (h y) hhy).ne'
  simp only [Function.comp_apply]
  field_simp [hne]

/-- Interior second-derivative inverse identity `h''(y) = -f''(h(y)) / (f'(h(y)))^3` on
`(0, lam)`. -/
theorem iteratedDeriv_two_inv_Ioo {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    iteratedDeriv 2 h y = -iteratedDeriv 2 f (h y) / (deriv f (h y)) ^ 3 := by
  have hf1_c : ContDiffOn ℝ 1 f (Icc 0 1) := hf.of_le (by norm_num)
  have hlam : 0 < lam := lt_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf'
  have hh2 : ContDiffOn ℝ 2 h (Icc 0 lam) := contDiffOn_inv_Icc (n := 1) hf hf0 hf1 hf' hinv
  have hhy : h y ∈ Ioo 0 1 :=
    mapsTo_inv_Ioo_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hinv hy
  have hh_at : ContDiffAt ℝ 2 h y := (hh2 y (Ioo_subset_Icc_self hy)).contDiffAt
    (Icc_mem_nhds hy.1 hy.2)
  have hf_at : ContDiffAt ℝ 2 f (h y) := (hf (h y) (Ioo_subset_Icc_self hhy)).contDiffAt
    (Icc_mem_nhds hhy.1 hhy.2)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlam) hh_at
      (Ioo_subset_Icc_self hy),
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hf_at
      (Ioo_subset_Icc_self hhy),
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hhy.1 hhy.2)]
  exact iteratedDerivWithin_two_inv_Icc hf hf0 hf1 hf' hinv (Ioo_subset_Icc_self hy)

/-- Interior `HasDerivAt` second-derivative inverse identity for `deriv h` on `(0, lam)`. -/
theorem hasDerivAt_deriv_inv_Ioo {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    HasDerivAt (deriv h) (-iteratedDeriv 2 f (h y) / (deriv f (h y)) ^ 3) y := by
  have hh2 : ContDiffOn ℝ 2 h (Icc 0 lam) := contDiffOn_inv_Icc (n := 1) hf hf0 hf1 hf' hinv
  have hh_at : ContDiffAt ℝ 2 h y := (hh2 y (Ioo_subset_Icc_self hy)).contDiffAt
    (Icc_mem_nhds hy.1 hy.2)
  have hd : HasDerivAt (deriv h) (iteratedDeriv 2 h y) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hh_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  rwa [iteratedDeriv_two_inv_Ioo hf hf0 hf1 hf' hinv hy] at hd

/-- Third-derivative inverse identity
`h'''(y) = (-f'''(h(y)) f'(h(y)) + 3 (f''(h(y)))^2) / (f'(h(y)))^5` on `[0, lam]`. -/
theorem iteratedDerivWithin_three_inv_Icc {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    iteratedDerivWithin 3 h (Icc 0 lam) y =
      (-iteratedDerivWithin 3 f (Icc 0 1) (h y) * derivWithin f (Icc 0 1) (h y) +
        3 * (iteratedDerivWithin 2 f (Icc 0 1) (h y)) ^ 2) /
          (derivWithin f (Icc 0 1) (h y)) ^ 5 := by
  have hf1_c : ContDiffOn ℝ 1 f (Icc 0 1) := hf.of_le (by norm_num)
  have hf2_c : ContDiffOn ℝ 2 f (Icc 0 1) := hf.of_le (by norm_num)
  have hlam : 0 < lam := lt_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf'
  have hmaps_h := mapsTo_inv_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hinv
  have hhy : h y ∈ Icc 0 1 := hmaps_h hy
  have hh_d := hasDerivWithinAt_inv_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf' hinv hy
  have hdf1_d : HasDerivWithinAt (derivWithin f (Icc 0 1))
      (iteratedDerivWithin 2 f (Icc 0 1) (h y)) (Icc 0 1) (h y) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact ((hf2_c.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) le_rfl).differentiableOn
      one_ne_zero (h y) hhy).hasDerivWithinAt
  have hdf2_d : HasDerivWithinAt (iteratedDerivWithin 2 f (Icc 0 1))
      (iteratedDerivWithin 3 f (Icc 0 1) (h y)) (Icc 0 1) (h y) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ (n := 2)]
    exact (hf.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one) (h y) hhy).hasDerivWithinAt
  have hne : derivWithin f (Icc 0 1) (h y) ≠ 0 := (hf' (h y) hhy).ne'
  have hquot_d := (((hdf2_d.comp y hh_d hmaps_h).neg).fun_div
    ((hdf1_d.comp y hh_d hmaps_h).pow 3) (pow_ne_zero 3 hne)).congr
    (fun z hz ↦ iteratedDerivWithin_two_inv_Icc hf2_c hf0 hf1 hf' hinv hz)
    (iteratedDerivWithin_two_inv_Icc hf2_c hf0 hf1 hf' hinv hy)
  conv_lhs => rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
  rw [hquot_d.derivWithin (uniqueDiffOn_Icc hlam y hy)]
  simp only [Pi.neg_apply, Pi.pow_apply, Function.comp_apply]
  field_simp [hne]
  ring

/-- Interior third-derivative inverse identity
`h'''(y) = (-f'''(h(y)) f'(h(y)) + 3 (f''(h(y)))^2) / (f'(h(y)))^5` on `(0, lam)`. -/
theorem iteratedDeriv_three_inv_Ioo {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    iteratedDeriv 3 h y =
      (-iteratedDeriv 3 f (h y) * deriv f (h y) + 3 * (iteratedDeriv 2 f (h y)) ^ 2) /
        (deriv f (h y)) ^ 5 := by
  have hf1_c : ContDiffOn ℝ 1 f (Icc 0 1) := hf.of_le (by norm_num)
  have hlam : 0 < lam := lt_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf'
  have hh3 : ContDiffOn ℝ 3 h (Icc 0 lam) := contDiffOn_inv_Icc (n := 2) hf hf0 hf1 hf' hinv
  have hhy : h y ∈ Ioo 0 1 :=
    mapsTo_inv_Ioo_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hinv hy
  have hh_at : ContDiffAt ℝ 3 h y := (hh3 y (Ioo_subset_Icc_self hy)).contDiffAt
    (Icc_mem_nhds hy.1 hy.2)
  have hf_at : ContDiffAt ℝ 3 f (h y) := (hf (h y) (Ioo_subset_Icc_self hhy)).contDiffAt
    (Icc_mem_nhds hhy.1 hhy.2)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlam) hh_at
      (Ioo_subset_Icc_self hy),
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hf_at
      (Ioo_subset_Icc_self hhy),
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hf_at.of_le (by norm_num)) (Ioo_subset_Icc_self hhy),
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hhy.1 hhy.2)]
  exact iteratedDerivWithin_three_inv_Icc hf hf0 hf1 hf' hinv (Ioo_subset_Icc_self hy)

end InverseChainRules

/-! ### 2. Forward Regularized Energy & Equivalence with `invEnergy` -/

/-- Forward regularized total elastic energy
`E_ε[lam, f] = ∫_0^1 (ε^2 / 2 * (f''(x))^2 / (f'(x))^5 + W(f'(x))) dx` on `[0, 1]`. -/
def forwardRegEnergy (ε : ℝ) (W : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (ε ^ 2 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x) ^ 2 / (derivWithin f (Icc 0 1) x) ^ 5 +
      W (derivWithin f (Icc 0 1) x))

theorem forwardRegEnergy_def (ε : ℝ) (W : ℝ → ℝ) (f : ℝ → ℝ) :
    forwardRegEnergy ε W f =
      ∫ x in (0 : ℝ)..1,
        (ε ^ 2 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x) ^ 2 /
            (derivWithin f (Icc 0 1) x) ^ 5 +
          W (derivWithin f (Icc 0 1) x)) := by rfl

@[simp, grind =]
theorem forwardRegEnergy_zero (W : ℝ → ℝ) (f : ℝ → ℝ) :
    forwardRegEnergy 0 W f = forwardEnergy W f := by
  simp [forwardRegEnergy_def, forwardEnergy_def]

/-- **Regularized Shield energy equivalence** (`E_ε[lam, f] = E*_ε[lam, h]`): for a `C²` forward
deformation `f : [0, 1] → [0, lam]` with `f(0) = 0`, `f(1) = lam`, `f' > 0` on `[0, 1]`, its
inverse `h` on `[0, lam]`, and any `h_bar : BarH2 lam` whose continuous representative agrees with
`h` on `[0, lam]`, `forwardRegEnergy ε W f = invEnergy ε W_star hlam h_bar`. -/
theorem forwardRegEnergy_eq_invEnergy (ε : ℝ) {W W_star : ℝ → ℝ}
    (hWs : IsSmoothInversePotential W W_star) {lam : ℝ} (hlam : 0 < lam)
    {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam))
    (h_bar : BarH2 lam) (hh_bar : ∀ y ∈ Icc 0 lam, invDefVal hlam h_bar y = h y) :
    forwardRegEnergy ε W f = invEnergy ε W_star hlam h_bar := by
  obtain ⟨_, _, hWs_pos⟩ := (isSmoothInversePotential_def W W_star).1 hWs
  have hf1_c : ContDiffOn ℝ 1 f (Icc 0 1) := hf.of_le (by norm_num)
  have hh2 : ContDiffOn ℝ 2 h (Icc 0 lam) := contDiffOn_inv_Icc (n := 1) hf hf0 hf1 hf' hinv
  have hae : (TauCeti.Wkp.value 2 h_bar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] h := by
    refine (value_ae_eq_invDefVal hlam h_bar).trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hh_bar y (Ioo_subset_Icc_self hy)
  rw [invEnergy_eq_of_contDiffOn_Icc ε W_star hlam h_bar hh2 hae]
  let g : ℝ → ℝ := fun y ↦
    ε ^ 2 / 2 * (iteratedDerivWithin 2 h (Icc 0 lam) y) ^ 2 +
      W_star (derivWithin h (Icc 0 lam) y)
  have hf_cont : ContinuousOn f [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le zero_le_one]; exact hf.continuousOn
  have hf_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf1_c x (Ioo_subset_Icc_self hx)).contDiffAt
      (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero |>.hasDerivAt
  have hf_deriv_eq : ∀ x ∈ Ioo (0 : ℝ) 1, derivWithin f (Icc 0 1) x = deriv f x := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hf_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv f x := fun x hx ↦
    hf_deriv_eq x hx ▸ hf' x (Ioo_subset_Icc_self hx)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 1)
    (g := g) hf_cont
    (fun x hx ↦ hf_diff x (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hx))
    (fun x hx ↦ (hf_pos x
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hx)).le)
  rw [hf0, hf1] at hsub
  change (∫ x in (0 : ℝ)..1, g (f x) * deriv f x) =
    ∫ y in (0 : ℝ)..lam,
      (ε ^ 2 / 2 * (iteratedDerivWithin 2 h (Icc 0 lam) y) ^ 2 +
        W_star (derivWithin h (Icc 0 lam) y)) at hsub
  rw [← hsub, forwardRegEnergy_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hne hx
  rw [uIoc_of_le zero_le_one] at hx
  have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
  have hfxIcc : f x ∈ Icc 0 lam :=
    mapsTo_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf' hxIcc
  dsimp only [g]
  rw [iteratedDerivWithin_two_inv_Icc hf hf0 hf1 hf' hinv hfxIcc,
    derivWithin_inv_Icc hf1_c hf0 hf1 hf' hinv hfxIcc, hinv.1 hxIcc,
    hWs_pos _ (one_div_pos.mpr (hf' x hxIcc)), one_div_one_div, ← hf_deriv_eq x hxIoo]
  have hdf_ne : derivWithin f (Icc 0 1) x ≠ 0 := (hf' x hxIcc).ne'
  field_simp [hdf_ne]

/-! ### 3. Forward First Variation & Linear Momentum Balance Integration by Parts -/

private lemma hasDerivAt_reg_integrand (ε F₀ F₁ E₀ E₁ : ℝ) {W : ℝ → ℝ} {α : ℝ}
    (hpos : 0 < F₀ + α * E₀) (hW_d : HasDerivAt W (deriv W (F₀ + α * E₀)) (F₀ + α * E₀)) :
    HasDerivAt
      (fun t : ℝ ↦ ε ^ 2 / 2 * (F₁ + t * E₁) ^ 2 / (F₀ + t * E₀) ^ 5 + W (F₀ + t * E₀))
      (ε ^ 2 * ((F₁ + α * E₁) / (F₀ + α * E₀) ^ 5 * E₁ -
        5 / 2 * ((F₁ + α * E₁) / (F₀ + α * E₀) ^ 3) ^ 2 * E₀) +
        deriv W (F₀ + α * E₀) * E₀) α := by
  have hin0 : HasDerivAt (fun t : ℝ ↦ F₀ + t * E₀) E₀ α := by
    simpa only [zero_add, one_mul, id_eq] using
      (hasDerivAt_const α F₀).fun_add ((hasDerivAt_id α).mul_const E₀)
  have hin1 : HasDerivAt (fun t : ℝ ↦ F₁ + t * E₁) E₁ α := by
    simpa only [zero_add, one_mul, id_eq] using
      (hasDerivAt_const α F₁).fun_add ((hasDerivAt_id α).mul_const E₁)
  have hterm1 := ((hin1.pow 2).const_mul (ε ^ 2 / 2)).fun_div (hin0.pow 5) (pow_ne_zero 5 hpos.ne')
  refine (hterm1.add (hW_d.comp α hin0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  have hne : F₀ + α * E₀ ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- Directional derivative of the forward regularized energy `α ↦ E_ε[lam, f + α η]` at `α = 0`. -/
theorem hasDerivAt_forwardRegEnergy_line (ε : ℝ) {W : ℝ → ℝ} (hW : ContDiffOn ℝ 1 W (Ioi 0))
    {f η : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hη : ContDiffOn ℝ 2 η (Icc 0 1))
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x) :
    HasDerivAt (fun α : ℝ ↦ forwardRegEnergy ε W (fun x ↦ f x + α * η x))
      (∫ x in (0 : ℝ)..1,
        (ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5 *
            iteratedDerivWithin 2 η (Icc 0 1) x -
          5 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) ^ 2 *
            derivWithin η (Icc 0 1) x) +
          deriv W (derivWithin f (Icc 0 1) x) * derivWithin η (Icc 0 1) x)) 0 := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hF₀_c : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin hs (by norm_num)
  have hF₁_c : ContinuousOn (iteratedDerivWithin 2 f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) hs
  have hE₀_c : ContinuousOn (derivWithin η (Icc 0 1)) (Icc 0 1) :=
    hη.continuousOn_derivWithin hs (by norm_num)
  have hE₁_c : ContinuousOn (iteratedDerivWithin 2 η (Icc 0 1)) (Icc 0 1) :=
    hη.continuousOn_iteratedDerivWithin (by norm_num) hs
  obtain ⟨x_min, hxmin_s, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩
    hF₀_c
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hE₀_c
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hE₁_c
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₀_c
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₁_c
  have hm_pos : 0 < derivWithin f (Icc 0 1) x_min := hf' x_min hxmin_s
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  let δ : ℝ := derivWithin f (Icc 0 1) x_min / (2 * B)
  have hδ_pos : 0 < δ := div_pos hm_pos (mul_pos zero_lt_two hB_pos)
  have hden_bounds : ∀ x ∈ Icc (0 : ℝ) 1, ∀ α : ℝ, |α| ≤ δ →
      derivWithin f (Icc 0 1) x_min / 2 ≤
        derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x ∧
      derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x ≤
        |M₀| + derivWithin f (Icc 0 1) x_min / 2 := fun x hx α hα ↦ by
    have hF₀_lo : derivWithin f (Icc 0 1) x_min ≤ derivWithin f (Icc 0 1) x := hxmin hx
    have hF₀_hi : derivWithin f (Icc 0 1) x ≤ |M₀| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_abs_self M₀))
    have hE₀x : |derivWithin η (Icc 0 1) x| ≤ B :=
      (Real.norm_eq_abs _ ▸ hB₀ x hx).trans (le_max_left B₀ 1)
    have hprod : |α * derivWithin η (Icc 0 1) x| ≤ derivWithin f (Icc 0 1) x_min / 2 := by
      calc |α * derivWithin η (Icc 0 1) x|
          = |α| * |derivWithin η (Icc 0 1) x| := abs_mul _ _
        _ ≤ δ * B := mul_le_mul hα hE₀x (abs_nonneg _) hδ_pos.le
        _ = derivWithin f (Icc 0 1) x_min / 2 := by dsimp [δ]; field_simp [hB_pos.ne']
    exact ⟨by linarith [(abs_le.mp hprod).1], by linarith [(abs_le.mp hprod).2]⟩
  have hdW_c : ContinuousOn (deriv W) (Ioi 0) :=
    (hW.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).congr fun u hu ↦
      (derivWithin_of_isOpen isOpen_Ioi hu).symm
  obtain ⟨KW, hKW⟩ := (isCompact_Icc (a := derivWithin f (Icc 0 1) x_min / 2)
    (b := |M₀| + derivWithin f (Icc 0 1) x_min / 2)).exists_bound_of_continuousOn
    (hdW_c.mono fun u hu ↦ lt_of_lt_of_le (half_pos hm_pos) hu.1)
  let m_lo : ℝ := derivWithin f (Icc 0 1) x_min / 2
  have hmlo_pos : 0 < m_lo := half_pos hm_pos
  let N_hi : ℝ := |M₁| + δ * |B₁|
  let C_dom : ℝ := |ε| ^ 2 * (N_hi / m_lo ^ 5 * |B₁| + 5 / 2 * (N_hi / m_lo ^ 3) ^ 2 * B) +
    |KW| * B
  have hG_cont : ∀ α ∈ Metric.ball (0 : ℝ) δ, ContinuousOn
      (fun x ↦ ε ^ 2 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x +
          α * iteratedDerivWithin 2 η (Icc 0 1) x) ^ 2 /
        (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) ^ 5 +
        W (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x)) [[(0 : ℝ), 1]] := by
    intro α hα
    rw [uIcc_of_le zero_le_one]
    have hα_le : |α| ≤ δ := (by simpa [Metric.mem_ball, Real.dist_eq] using hα : |α| < δ).le
    have hden_c := hF₀_c.add ((continuousOn_const (c := α)).mul hE₀_c)
    have hnum_c := hF₁_c.add ((continuousOn_const (c := α)).mul hE₁_c)
    have hden_pos : ∀ x ∈ Icc (0 : ℝ) 1,
        0 < derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x :=
      fun x hx ↦ lt_of_lt_of_le hmlo_pos (hden_bounds x hx α hα_le).1
    exact ((continuousOn_const.mul (hnum_c.pow 2)).div (hden_c.pow 5)
      fun x hx ↦ pow_ne_zero 5 (hden_pos x hx).ne').add
      (hW.continuousOn.comp hden_c fun x hx ↦ hden_pos x hx)
  have hG'0_cont : ContinuousOn
      (fun x ↦ ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x /
          (derivWithin f (Icc 0 1) x) ^ 5 * iteratedDerivWithin 2 η (Icc 0 1) x -
        5 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x /
          (derivWithin f (Icc 0 1) x) ^ 3) ^ 2 * derivWithin η (Icc 0 1) x) +
        deriv W (derivWithin f (Icc 0 1) x) * derivWithin η (Icc 0 1) x) [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul
      (((hF₁_c.div (hF₀_c.pow 5) fun x hx ↦ pow_ne_zero 5 (hf' x hx).ne').mul hE₁_c).sub
        ((continuousOn_const.mul
          ((hF₁_c.div (hF₀_c.pow 3) fun x hx ↦ pow_ne_zero 3 (hf' x hx).ne').pow 2)).mul
            hE₀_c))).add ((hdW_c.comp hF₀_c fun x hx ↦ hf' x hx).mul hE₀_c)
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := 1)
    (F := fun α x ↦ ε ^ 2 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x +
        α * iteratedDerivWithin 2 η (Icc 0 1) x) ^ 2 /
      (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) ^ 5 +
      W (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x))
    (F' := fun α x ↦ ε ^ 2 * ((iteratedDerivWithin 2 f (Icc 0 1) x +
        α * iteratedDerivWithin 2 η (Icc 0 1) x) /
        (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) ^ 5 *
          iteratedDerivWithin 2 η (Icc 0 1) x -
      5 / 2 * ((iteratedDerivWithin 2 f (Icc 0 1) x +
        α * iteratedDerivWithin 2 η (Icc 0 1) x) /
        (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) ^ 3) ^ 2 *
          derivWithin η (Icc 0 1) x) +
      deriv W (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) *
        derivWithin η (Icc 0 1) x)
    (bound := fun _ ↦ C_dom)
    (s := Metric.ball (0 : ℝ) δ) (Metric.ball_mem_nhds 0 hδ_pos)
    (by filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with α hα
        exact ((hG_cont α hα).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hG_cont 0 (Metric.mem_ball_self hδ_pos)).intervalIntegrable)
    (by simpa only [zero_mul, add_zero] using
        (hG'0_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const ?_
  · have hfn : (fun α : ℝ ↦ forwardRegEnergy ε W (fun x ↦ f x + α * η x)) =
        fun α : ℝ ↦ ∫ x in (0 : ℝ)..1,
          (ε ^ 2 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x +
              α * iteratedDerivWithin 2 η (Icc 0 1) x) ^ 2 /
            (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) ^ 5 +
            W (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x)) := by
      ext α
      rw [forwardRegEnergy_def]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      have hf_d : DifferentiableWithinAt ℝ f (Icc 0 1) x :=
        (hf.of_le (by norm_num)).differentiableOn one_ne_zero x hx
      have hη_d : DifferentiableWithinAt ℝ η (Icc 0 1) x :=
        (hη.of_le (by norm_num)).differentiableOn one_ne_zero x hx
      rw [derivWithin_fun_add hf_d (hη_d.const_mul α), derivWithin_const_mul _ hη_d,
        iteratedDerivWithin_fun_add hx hs (hf x hx)
          ((contDiffWithinAt_const (c := α)).mul (hη x hx)),
        iteratedDerivWithin_const_mul hx hs α (hη x hx)]
    rw [hfn]
    simpa only [zero_mul, add_zero] using hdom.2
  · refine Eventually.of_forall fun x hx α hα ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have hα_le : |α| ≤ δ := (by simpa [Metric.mem_ball, Real.dist_eq] using hα : |α| < δ).le
    have hbnd := hden_bounds x hxIcc α hα_le
    have hden_ge : m_lo ≤ derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x := hbnd.1
    have hden_pos : 0 < derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x :=
      lt_of_lt_of_le hmlo_pos hden_ge
    have hnum_le : |iteratedDerivWithin 2 f (Icc 0 1) x +
        α * iteratedDerivWithin 2 η (Icc 0 1) x| ≤ N_hi := by
      have h1 : |iteratedDerivWithin 2 f (Icc 0 1) x| ≤ |M₁| :=
        (Real.norm_eq_abs _ ▸ hM₁ x hxIcc).trans (le_abs_self M₁)
      have h2 : |iteratedDerivWithin 2 η (Icc 0 1) x| ≤ |B₁| :=
        (Real.norm_eq_abs _ ▸ hB₁ x hxIcc).trans (le_abs_self B₁)
      calc |iteratedDerivWithin 2 f (Icc 0 1) x + α * iteratedDerivWithin 2 η (Icc 0 1) x|
          ≤ |iteratedDerivWithin 2 f (Icc 0 1) x| + |α| * |iteratedDerivWithin 2 η (Icc 0 1) x| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ |M₁| + δ * |B₁| := add_le_add h1 (mul_le_mul hα_le h2 (abs_nonneg _) hδ_pos.le)
    have hE₀_le : |derivWithin η (Icc 0 1) x| ≤ B :=
      (Real.norm_eq_abs _ ▸ hB₀ x hxIcc).trans (le_max_left B₀ 1)
    have hE₁_le : |iteratedDerivWithin 2 η (Icc 0 1) x| ≤ |B₁| :=
      (Real.norm_eq_abs _ ▸ hB₁ x hxIcc).trans (le_abs_self B₁)
    have hdW_le : |deriv W (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x)| ≤ |KW| :=
      (Real.norm_eq_abs _ ▸ hKW _ hbnd).trans (le_abs_self KW)
    have hq5 : |(iteratedDerivWithin 2 f (Icc 0 1) x +
        α * iteratedDerivWithin 2 η (Icc 0 1) x) /
        (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) ^ 5| ≤ N_hi / m_lo ^ 5 := by
      rw [abs_div, abs_of_pos (pow_pos hden_pos 5)]
      exact div_le_div₀ (add_nonneg (abs_nonneg _) (mul_nonneg hδ_pos.le (abs_nonneg _)))
        hnum_le (pow_pos hmlo_pos 5) (pow_le_pow_left₀ hmlo_pos.le hden_ge 5)
    have hq3 : |(iteratedDerivWithin 2 f (Icc 0 1) x +
        α * iteratedDerivWithin 2 η (Icc 0 1) x) /
        (derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x) ^ 3| ≤ N_hi / m_lo ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hden_pos 3)]
      exact div_le_div₀ (add_nonneg (abs_nonneg _) (mul_nonneg hδ_pos.le (abs_nonneg _)))
        hnum_le (pow_pos hmlo_pos 3) (pow_le_pow_left₀ hmlo_pos.le hden_ge 3)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
      · rw [abs_mul]; exact mul_le_mul hq5 hE₁_le (abs_nonneg _)
          (div_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hδ_pos.le (abs_nonneg _)))
            (pow_nonneg hmlo_pos.le 5))
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hq3 2)
          (by norm_num)) hE₀_le (abs_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _))
    · rw [abs_mul]; exact mul_le_mul hdW_le hE₀_le (abs_nonneg _) (abs_nonneg _)
  · refine Eventually.of_forall fun x hx α hα ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hα_le : |α| ≤ δ := (by simpa [Metric.mem_ball, Real.dist_eq] using hα : |α| < δ).le
    have hpos : 0 < derivWithin f (Icc 0 1) x + α * derivWithin η (Icc 0 1) x :=
      lt_of_lt_of_le hmlo_pos (hden_bounds x (Ioc_subset_Icc_self hx) α hα_le).1
    exact hasDerivAt_reg_integrand ε _ _ _ _ hpos
      (((hW _ hpos).contDiffAt (isOpen_Ioi.mem_nhds hpos)).differentiableAt one_ne_zero
        |>.hasDerivAt)

/-- Forward hyperstress (double-force) `ε^2 (f'' / f'^5)`. -/
def forwardHyperstress (ε f' f'' : ℝ) : ℝ := ε ^ 2 * (f'' / f' ^ 5)

theorem forwardHyperstress_def (ε f' f'' : ℝ) :
    forwardHyperstress ε f' f'' = ε ^ 2 * (f'' / f' ^ 5) := by rfl

/-- Forward total (Piola-type) stress `-(ε^2 (f'' / f'^5)' + (5/2) ε^2 (f'' / f'^3)^2 - S(f'))`
on `[0, 1]`. -/
def forwardTotalStress (ε : ℝ) (W f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ε ^ 2 * derivWithin
        (fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 5)
        (Icc 0 1) x +
      5 / 2 * ε ^ 2 *
        (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) ^ 2 -
      deriv W (derivWithin f (Icc 0 1) x))

theorem forwardTotalStress_def (ε : ℝ) (W f : ℝ → ℝ) (x : ℝ) :
    forwardTotalStress ε W f x =
      -(ε ^ 2 * derivWithin
            (fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 5)
            (Icc 0 1) x +
          5 / 2 * ε ^ 2 *
            (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) ^ 2 -
          deriv W (derivWithin f (Icc 0 1) x)) := by rfl

/-- Forward strong-form linear momentum residual
`ε^2 (f'' / f'^5)'' + 5 ε^2 (f'' / f'^3) (f'' / f'^3)' - (S(f'))'` on `[0, 1]`. -/
def forwardMomentumResidual (ε : ℝ) (W f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε ^ 2 * iteratedDerivWithin 2
      (fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 5)
      (Icc 0 1) x +
    5 * ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) *
      derivWithin
        (fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 3)
        (Icc 0 1) x -
    derivWithin (fun z ↦ deriv W (derivWithin f (Icc 0 1) z)) (Icc 0 1) x

theorem forwardMomentumResidual_def (ε : ℝ) (W f : ℝ → ℝ) (x : ℝ) :
    forwardMomentumResidual ε W f x =
      ε ^ 2 * iteratedDerivWithin 2
          (fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 5)
          (Icc 0 1) x +
        5 * ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) *
          derivWithin
            (fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 3)
            (Icc 0 1) x -
        derivWithin (fun z ↦ deriv W (derivWithin f (Icc 0 1) z)) (Icc 0 1) x := by rfl

/-- The derivative of `forwardTotalStress` on `[0, 1]` equals `-forwardMomentumResidual`. -/
theorem hasDerivWithinAt_forwardTotalStress (ε : ℝ) {W : ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 1))
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (forwardTotalStress ε W f) (-forwardMomentumResidual ε W f x)
      (Icc 0 1) x := by
  let s : Set ℝ := Icc 0 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hf1_c3 : ContDiffOn ℝ 3 (derivWithin f s) s :=
    hf.derivWithin hs (by norm_num)
  have hf2_c2 : ContDiffOn ℝ 2 (iteratedDerivWithin 2 f s) s := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact hf1_c3.derivWithin hs (by norm_num)
  let A : ℝ → ℝ := fun z ↦ iteratedDerivWithin 2 f s z / (derivWithin f s z) ^ 5
  let B : ℝ → ℝ := fun z ↦ iteratedDerivWithin 2 f s z / (derivWithin f s z) ^ 3
  have hA_c2 : ContDiffOn ℝ 2 A s :=
    hf2_c2.div (hf1_c3.of_le (by norm_num) |>.pow 5) fun z hz ↦ pow_ne_zero 5 (hf' z hz).ne'
  have hB_c2 : ContDiffOn ℝ 2 B s :=
    hf2_c2.div (hf1_c3.of_le (by norm_num) |>.pow 3) fun z hz ↦ pow_ne_zero 3 (hf' z hz).ne'
  have hA'_d : HasDerivWithinAt (derivWithin A s) (iteratedDerivWithin 2 A s x) s x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact ((hA_c2.derivWithin hs (m := 1) le_rfl).differentiableOn
      one_ne_zero x hx).hasDerivWithinAt
  have hB_d : HasDerivWithinAt B (derivWithin B s x) s x :=
    ((hB_c2.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hdW_c1 : ContDiffOn ℝ 1 (deriv W) (Ioi 0) :=
    (hW.derivWithin isOpen_Ioi.uniqueDiffOn (m := 1) le_rfl).congr fun u hu ↦
      (derivWithin_of_isOpen isOpen_Ioi hu).symm
  have hS_c1 : ContDiffOn ℝ 1 (fun z ↦ deriv W (derivWithin f s z)) s :=
    hdW_c1.comp (hf1_c3.of_le (by norm_num)) fun z hz ↦ hf' z hz
  have hS_d : HasDerivWithinAt (fun z ↦ deriv W (derivWithin f s z))
      (derivWithin (fun z ↦ deriv W (derivWithin f s z)) s x) s x :=
    (hS_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hsum := (((hA'_d.const_mul (ε ^ 2)).add
    ((hB_d.pow 2).const_mul (5 / 2 * ε ^ 2))).sub hS_d).neg
  refine hsum.congr_of_eventuallyEq_of_mem (Eventually.of_forall fun z ↦ rfl) hx
    |>.congr_deriv ?_
  rw [forwardMomentumResidual_def]
  dsimp only [A, B, s]
  ring

/-- Within-interval derivative of `forwardTotalStress` on `[0, 1]` equals
`-forwardMomentumResidual`. -/
theorem derivWithin_forwardTotalStress_eq_neg_forwardMomentumResidual (ε : ℝ) {W : ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 1))
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x) {x : ℝ} (hx : x ∈ Icc 0 1) :
    derivWithin (forwardTotalStress ε W f) (Icc 0 1) x = -forwardMomentumResidual ε W f x :=
  (hasDerivWithinAt_forwardTotalStress ε hW hf hf' hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- **Forward integration-by-parts identity on any subinterval `[x₁, x₂] ⊆ [0, 1]`**: for `C⁴`
forward deformation `f` with `f' > 0` on `[0, 1]` and any `C²` variation `η`, the first-variation
integral on `x₁..x₂` decomposes into hyperstress and total-stress boundary terms plus the strong
linear-momentum residual integral. -/
theorem forwardFirstVariation_ibp_subinterval (ε : ℝ) {W : ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) {f η : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc 0 1)) (hη : ContDiffOn ℝ 2 η (Icc 0 1))
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) :
    (∫ x in x₁..x₂,
        (ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5 *
            iteratedDerivWithin 2 η (Icc 0 1) x -
          5 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) ^ 2 *
            derivWithin η (Icc 0 1) x) +
          deriv W (derivWithin f (Icc 0 1) x) * derivWithin η (Icc 0 1) x)) =
      (forwardHyperstress ε (derivWithin f (Icc 0 1) x₂)
          (iteratedDerivWithin 2 f (Icc 0 1) x₂) * derivWithin η (Icc 0 1) x₂ -
        forwardHyperstress ε (derivWithin f (Icc 0 1) x₁)
          (iteratedDerivWithin 2 f (Icc 0 1) x₁) * derivWithin η (Icc 0 1) x₁) +
      (forwardTotalStress ε W f x₂ * η x₂ - forwardTotalStress ε W f x₁ * η x₁) +
      ∫ x in x₁..x₂, forwardMomentumResidual ε W f x * η x := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu_sub : [[x₁, x₂]] ⊆ Icc 0 1 := Icc_subset_Icc (le_min hx₁.1 hx₂.1) (max_le hx₁.2 hx₂.2)
  have hf1_c3 : ContDiffOn ℝ 3 (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.derivWithin hs (by norm_num)
  have hf2_c2 : ContDiffOn ℝ 2 (iteratedDerivWithin 2 f (Icc 0 1)) (Icc 0 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact hf1_c3.derivWithin hs (by norm_num)
  let A : ℝ → ℝ := fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 5
  let B : ℝ → ℝ := fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 3
  have hA_c2 : ContDiffOn ℝ 2 A (Icc 0 1) :=
    hf2_c2.div (hf1_c3.of_le (by norm_num) |>.pow 5) fun z hz ↦ pow_ne_zero 5 (hf' z hz).ne'
  have hB_c2 : ContDiffOn ℝ 2 B (Icc 0 1) :=
    hf2_c2.div (hf1_c3.of_le (by norm_num) |>.pow 3) fun z hz ↦ pow_ne_zero 3 (hf' z hz).ne'
  have hdW_c1 : ContDiffOn ℝ 1 (deriv W) (Ioi 0) :=
    (hW.derivWithin isOpen_Ioi.uniqueDiffOn (m := 1) le_rfl).congr fun u hu ↦
      (derivWithin_of_isOpen isOpen_Ioi hu).symm
  have hS_c1 : ContDiffOn ℝ 1 (fun z ↦ deriv W (derivWithin f (Icc 0 1) z)) (Icc 0 1) :=
    hdW_c1.comp (hf1_c3.of_le (by norm_num)) fun z hz ↦ hf' z hz
  let Φ : ℝ → ℝ := fun x ↦
    forwardHyperstress ε (derivWithin f (Icc 0 1) x) (iteratedDerivWithin 2 f (Icc 0 1) x) *
      derivWithin η (Icc 0 1) x + forwardTotalStress ε W f x * η x
  let Φ' : ℝ → ℝ := fun x ↦
    (ε ^ 2 * (A x * iteratedDerivWithin 2 η (Icc 0 1) x -
        5 / 2 * B x ^ 2 * derivWithin η (Icc 0 1) x) +
      deriv W (derivWithin f (Icc 0 1) x) * derivWithin η (Icc 0 1) x) -
      forwardMomentumResidual ε W f x * η x
  have hΦ_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (Φ' x) (Icc 0 1) x := fun x hx ↦ by
    have hu₁ := ((hA_c2.of_le (by norm_num)).differentiableOn one_ne_zero x
      hx).hasDerivWithinAt.const_mul (ε ^ 2)
    have hv₁ : HasDerivWithinAt (derivWithin η (Icc 0 1))
        (iteratedDerivWithin 2 η (Icc 0 1) x) (Icc 0 1) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact ((hη.derivWithin hs (m := 1) le_rfl).differentiableOn
        one_ne_zero x hx).hasDerivWithinAt
    have hu₂ := hasDerivWithinAt_forwardTotalStress ε hW hf hf' hx
    have hv₂ := ((hη.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    refine ((hu₁.mul hv₁).add (hu₂.mul hv₂)).congr_of_eventuallyEq_of_mem
      (Eventually.of_forall fun _ ↦ rfl) hx |>.congr_deriv ?_
    dsimp only [Φ', A, B]
    rw [forwardTotalStress_def]
    ring
  have hΦ_cont : ContinuousOn Φ [[x₁, x₂]] :=
    fun x hx ↦ ((hΦ_d x (hu_sub hx)).mono hu_sub).continuousWithinAt
  have hres_cont : ContinuousOn (fun x ↦ forwardMomentumResidual ε W f x * η x) (Icc 0 1) :=
    (((continuousOn_const.mul (hA_c2.continuousOn_iteratedDerivWithin (by norm_num) hs)).add
      ((continuousOn_const.mul hB_c2.continuousOn).mul
        (hB_c2.continuousOn_derivWithin hs (by norm_num)))).sub
      (hS_c1.continuousOn_derivWithin hs le_rfl)).mul hη.continuousOn
  have hint_cont : ContinuousOn
      (fun x ↦ ε ^ 2 * (A x * iteratedDerivWithin 2 η (Icc 0 1) x -
          5 / 2 * B x ^ 2 * derivWithin η (Icc 0 1) x) +
        deriv W (derivWithin f (Icc 0 1) x) * derivWithin η (Icc 0 1) x) (Icc 0 1) :=
    (continuousOn_const.mul ((hA_c2.continuousOn.mul
      (hη.continuousOn_iteratedDerivWithin (by norm_num) hs)).sub
      ((continuousOn_const.mul (hB_c2.continuousOn.pow 2)).mul
        (hη.continuousOn_derivWithin hs (by norm_num))))).add
      (hS_c1.continuousOn.mul (hη.continuousOn_derivWithin hs (by norm_num)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hΦ_cont
    (fun x hx ↦ (hΦ_d x (hu_sub (mem_Icc_of_Ioo hx))).mono
      (Ioo_subset_Icc_self.trans hu_sub) |>.mono_of_mem_nhdsWithin
      (Ioo_mem_nhds hx.1 hx.2 |> mem_nhdsWithin_of_mem_nhds))
    ((hint_cont.sub hres_cont).mono hu_sub).intervalIntegrable
  rw [intervalIntegral.integral_sub (hint_cont.mono hu_sub).intervalIntegrable
    (hres_cont.mono hu_sub).intervalIntegrable] at hftc
  dsimp only [A, B, Φ] at hftc
  linarith

/-- **Forward linear momentum balance integration-by-parts identity on `[0, 1]`**: specialization
of `forwardFirstVariation_ibp_subinterval` to the full reference bar `[0, 1]`. -/
theorem forwardFirstVariation_ibp_unit (ε : ℝ) {W : ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) {f η : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc 0 1)) (hη : ContDiffOn ℝ 2 η (Icc 0 1))
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x) :
    (∫ x in (0 : ℝ)..1,
        (ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5 *
            iteratedDerivWithin 2 η (Icc 0 1) x -
          5 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) ^ 2 *
            derivWithin η (Icc 0 1) x) +
          deriv W (derivWithin f (Icc 0 1) x) * derivWithin η (Icc 0 1) x)) =
      (forwardHyperstress ε (derivWithin f (Icc 0 1) 1)
          (iteratedDerivWithin 2 f (Icc 0 1) 1) * derivWithin η (Icc 0 1) 1 -
        forwardHyperstress ε (derivWithin f (Icc 0 1) 0)
          (iteratedDerivWithin 2 f (Icc 0 1) 0) * derivWithin η (Icc 0 1) 0) +
      (forwardTotalStress ε W f 1 * η 1 - forwardTotalStress ε W f 0 * η 0) +
      ∫ x in (0 : ℝ)..1, forwardMomentumResidual ε W f x * η x :=
  forwardFirstVariation_ibp_subinterval ε hW hf hη hf'
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-! ### 4. External Boundary Work & Inverse-Deformation Reduction -/

/-- Work done on `[x₁, x₂] ⊆ [0, 1]` by forces external to `[x₁, x₂]` under boundary displacement
increments `Δ₁, Δ₂` and boundary strain increments `υ₁, υ₂`. -/
def externalWorkForward (ε : ℝ) (W f : ℝ → ℝ) (x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ : ℝ) : ℝ :=
  ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x₂ / (derivWithin f (Icc 0 1) x₂) ^ 5) * υ₂ -
    (ε ^ 2 * derivWithin
        (fun x ↦ iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5)
        (Icc 0 1) x₂ +
      5 / 2 * ε ^ 2 *
        (iteratedDerivWithin 2 f (Icc 0 1) x₂ / (derivWithin f (Icc 0 1) x₂) ^ 3) ^ 2 -
      deriv W (derivWithin f (Icc 0 1) x₂)) * Δ₂ -
    ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x₁ / (derivWithin f (Icc 0 1) x₁) ^ 5) * υ₁ +
    (ε ^ 2 * derivWithin
        (fun x ↦ iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5)
        (Icc 0 1) x₁ +
      5 / 2 * ε ^ 2 *
        (iteratedDerivWithin 2 f (Icc 0 1) x₁ / (derivWithin f (Icc 0 1) x₁) ^ 3) ^ 2 -
      deriv W (derivWithin f (Icc 0 1) x₁)) * Δ₁

theorem externalWorkForward_def (ε : ℝ) (W f : ℝ → ℝ) (x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ : ℝ) :
    externalWorkForward ε W f x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ =
      ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x₂ / (derivWithin f (Icc 0 1) x₂) ^ 5) * υ₂ -
        (ε ^ 2 * derivWithin
            (fun x ↦ iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5)
            (Icc 0 1) x₂ +
          5 / 2 * ε ^ 2 *
            (iteratedDerivWithin 2 f (Icc 0 1) x₂ / (derivWithin f (Icc 0 1) x₂) ^ 3) ^ 2 -
          deriv W (derivWithin f (Icc 0 1) x₂)) * Δ₂ -
        ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x₁ / (derivWithin f (Icc 0 1) x₁) ^ 5) * υ₁ +
        (ε ^ 2 * derivWithin
            (fun x ↦ iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5)
            (Icc 0 1) x₁ +
          5 / 2 * ε ^ 2 *
            (iteratedDerivWithin 2 f (Icc 0 1) x₁ / (derivWithin f (Icc 0 1) x₁) ^ 3) ^ 2 -
          deriv W (derivWithin f (Icc 0 1) x₁)) * Δ₁ := by rfl

/-- Decomposition of `externalWorkForward` in terms of `forwardHyperstress` and
`forwardTotalStress`. -/
theorem externalWorkForward_eq_hyperstress_totalStress (ε : ℝ) (W f : ℝ → ℝ)
    (x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ : ℝ) :
    externalWorkForward ε W f x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ =
      forwardHyperstress ε (derivWithin f (Icc 0 1) x₂)
          (iteratedDerivWithin 2 f (Icc 0 1) x₂) * υ₂ +
        forwardTotalStress ε W f x₂ * Δ₂ -
        forwardHyperstress ε (derivWithin f (Icc 0 1) x₁)
          (iteratedDerivWithin 2 f (Icc 0 1) x₁) * υ₁ -
        forwardTotalStress ε W f x₁ * Δ₁ := by
  simp only [externalWorkForward_def, forwardHyperstress_def, forwardTotalStress_def]
  ring

/-- The boundary terms in the forward integration-by-parts identity on `[x₁, x₂]` equal
`externalWorkForward` evaluated on `(η x₁, η x₂, η' x₁, η' x₂)`. -/
theorem forwardFirstVariation_ibp_eq_externalWorkForward (ε : ℝ) {W : ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) {f η : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc 0 1)) (hη : ContDiffOn ℝ 2 η (Icc 0 1))
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) :
    (∫ x in x₁..x₂,
        (ε ^ 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 5 *
            iteratedDerivWithin 2 η (Icc 0 1) x -
          5 / 2 * (iteratedDerivWithin 2 f (Icc 0 1) x / (derivWithin f (Icc 0 1) x) ^ 3) ^ 2 *
            derivWithin η (Icc 0 1) x) +
          deriv W (derivWithin f (Icc 0 1) x) * derivWithin η (Icc 0 1) x)) =
      externalWorkForward ε W f x₁ x₂ (η x₁) (η x₂)
        (derivWithin η (Icc 0 1) x₁) (derivWithin η (Icc 0 1) x₂) +
      ∫ x in x₁..x₂, forwardMomentumResidual ε W f x * η x := by
  rw [forwardFirstVariation_ibp_subinterval ε hW hf hη hf' hx₁ hx₂,
    externalWorkForward_eq_hyperstress_totalStress]
  ring

/-- Cauchy stress expression `σ = ε^2 (H'' H - H'^2 / 2) + W*(H) - H S*(H)` in inverse-deformation
variables `H = h'`, `H' = h''`, `H'' = h'''`. -/
def invCauchyStress (ε : ℝ) (W_star : ℝ → ℝ) (H H' H'' : ℝ) : ℝ :=
  ε ^ 2 * (H'' * H - H' ^ 2 / 2) + W_star H - H * invStress W_star H

theorem invCauchyStress_def (ε : ℝ) (W_star : ℝ → ℝ) (H H' H'' : ℝ) :
    invCauchyStress ε W_star H H' H'' =
      ε ^ 2 * (H'' * H - H' ^ 2 / 2) + W_star H - H * invStress W_star H := by rfl

/-- Pointwise hyperstress transformation `ε^2 f''(x) / f'(x)^5 = -ε^2 H'(f(x)) H(f(x))^2` with a
minus sign. -/
theorem forwardHyperstress_eq_neg_inverse (ε : ℝ) {lam : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    forwardHyperstress ε (derivWithin f (Icc 0 1) x) (iteratedDerivWithin 2 f (Icc 0 1) x) =
      -ε ^ 2 * iteratedDerivWithin 2 h (Icc 0 lam) (f x) *
        derivWithin h (Icc 0 lam) (f x) ^ 2 := by
  have hf1_c : ContDiffOn ℝ 1 f (Icc 0 1) := hf.of_le (by norm_num)
  have hfx : f x ∈ Icc 0 lam :=
    mapsTo_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf' hx
  rw [forwardHyperstress_def, iteratedDerivWithin_two_inv_Icc hf hf0 hf1 hf' hinv hfx,
    derivWithin_inv_Icc hf1_c hf0 hf1 hf' hinv hfx, hinv.1 hx]
  have hne : derivWithin f (Icc 0 1) x ≠ 0 := (hf' x hx).ne'
  field_simp [hne]

/-- Pointwise stress equivalence `forwardTotalStress ε W f x = invCauchyStress ε W_star H H' H''`
evaluated at `y = f x`. -/
theorem forwardTotalStress_eq_invCauchyStress (ε : ℝ) {W W_star : ℝ → ℝ}
    (hWs : IsSmoothInversePotential W W_star) (hW : DifferentiableOn ℝ W (Ioi 0))
    {lam : ℝ} {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    forwardTotalStress ε W f x =
      invCauchyStress ε W_star (derivWithin h (Icc 0 lam) (f x))
        (iteratedDerivWithin 2 h (Icc 0 lam) (f x))
        (iteratedDerivWithin 3 h (Icc 0 lam) (f x)) := by
  obtain ⟨_, _, hWs_pos⟩ := (isSmoothInversePotential_def W W_star).1 hWs
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hf1_c : ContDiffOn ℝ 1 f (Icc 0 1) := hf.of_le (by norm_num)
  have hf2_c : ContDiffOn ℝ 2 f (Icc 0 1) := hf.of_le (by norm_num)
  have hfx : f x ∈ Icc 0 lam :=
    mapsTo_of_derivWithin_pos_Icc zero_lt_one hf1_c hf0 hf1 hf' hx
  have hdf1_d : HasDerivWithinAt (derivWithin f (Icc 0 1))
      (iteratedDerivWithin 2 f (Icc 0 1) x) (Icc 0 1) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
    exact ((hf2_c.derivWithin hs (m := 1) le_rfl).differentiableOn
      one_ne_zero x hx).hasDerivWithinAt
  have hdf2_d : HasDerivWithinAt (iteratedDerivWithin 2 f (Icc 0 1))
      (iteratedDerivWithin 3 f (Icc 0 1) x) (Icc 0 1) x := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ (n := 2)]
    exact (hf.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
      hs x hx).hasDerivWithinAt
  have hF_pos : 0 < derivWithin f (Icc 0 1) x := hf' x hx
  have hF_ne : derivWithin f (Icc 0 1) x ≠ 0 := hF_pos.ne'
  have hA_d : derivWithin
        (fun z ↦ iteratedDerivWithin 2 f (Icc 0 1) z / (derivWithin f (Icc 0 1) z) ^ 5)
        (Icc 0 1) x =
      (iteratedDerivWithin 3 f (Icc 0 1) x * (derivWithin f (Icc 0 1) x) ^ 5 -
        iteratedDerivWithin 2 f (Icc 0 1) x * (5 * (derivWithin f (Icc 0 1) x) ^ (5 - 1) *
          iteratedDerivWithin 2 f (Icc 0 1) x)) / ((derivWithin f (Icc 0 1) x) ^ 5) ^ 2 :=
    (hdf2_d.fun_div (hdf1_d.pow 5) (pow_ne_zero 5 hF_ne)).derivWithin (hs x hx)
  have hH_pos : 0 < 1 / derivWithin f (Icc 0 1) x := one_div_pos.mpr hF_pos
  have hW_diff : DifferentiableAt ℝ W (1 / (1 / derivWithin f (Icc 0 1) x)) := by
    rw [one_div_one_div]
    exact (hW _ hF_pos).differentiableAt (isOpen_Ioi.mem_nhds hF_pos)
  rw [forwardTotalStress_def, invCauchyStress_def, hA_d,
    derivWithin_inv_Icc hf1_c hf0 hf1 hf' hinv hfx,
    iteratedDerivWithin_two_inv_Icc hf2_c hf0 hf1 hf' hinv hfx,
    iteratedDerivWithin_three_inv_Icc hf hf0 hf1 hf' hinv hfx, hinv.1 hx,
    hWs_pos _ hH_pos, invStress_of_pos hWs hH_pos hW_diff, one_div_one_div]
  field_simp [hF_ne]
  ring

/-- Spatial derivative of `invCauchyStress` along a `C⁴` inverse deformation `h` on `[0, lam]`:
`(d/dy) σ(y) = h'(y) * (ε^2 h''''(y) - M*(h'(y)) h''(y))`. -/
theorem derivWithin_invCauchyStress_eq (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    {lam : ℝ} (hlam : 0 < lam) {h : ℝ → ℝ} (hh : ContDiffOn ℝ 4 h (Icc 0 lam))
    {y : ℝ} (hy : y ∈ Icc 0 lam) :
    derivWithin
        (fun z ↦ invCauchyStress ε W_star (derivWithin h (Icc 0 lam) z)
          (iteratedDerivWithin 2 h (Icc 0 lam) z) (iteratedDerivWithin 3 h (Icc 0 lam) z))
        (Icc 0 lam) y =
      derivWithin h (Icc 0 lam) y *
        (ε ^ 2 * iteratedDerivWithin 4 h (Icc 0 lam) y -
          invModulus W_star (derivWithin h (Icc 0 lam) y) *
            iteratedDerivWithin 2 h (Icc 0 lam) y) := by
  have ht : UniqueDiffOn ℝ (Icc 0 lam) := uniqueDiffOn_Icc hlam
  have hd1 : HasDerivWithinAt (derivWithin h (Icc 0 lam))
      (iteratedDerivWithin 2 h (Icc 0 lam) y) (Icc 0 lam) y := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
    exact ((hh.derivWithin ht (m := 1) (by norm_num)).differentiableOn
      one_ne_zero y hy).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (iteratedDerivWithin 2 h (Icc 0 lam))
      (iteratedDerivWithin 3 h (Icc 0 lam) y) (Icc 0 lam) y := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ (n := 2)]
    exact (hh.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
      ht y hy).hasDerivWithinAt
  have hd3 : HasDerivWithinAt (iteratedDerivWithin 3 h (Icc 0 lam))
      (iteratedDerivWithin 4 h (Icc 0 lam) y) (Icc 0 lam) y := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDerivWithin_succ (n := 3)]
    exact (hh.differentiableOn_iteratedDerivWithin (m := 3) (by norm_num)
      ht y hy).hasDerivWithinAt
  have hW_d :=
    (hasDerivAt_W_star_invStress hWs (derivWithin h (Icc 0 lam) y)).comp_hasDerivWithinAt y hd1
  have hS_d :=
    (hasDerivAt_invStress_invModulus hWs (derivWithin h (Icc 0 lam) y)).comp_hasDerivWithinAt y hd1
  have hall : HasDerivWithinAt
      (fun z ↦ invCauchyStress ε W_star (derivWithin h (Icc 0 lam) z)
        (iteratedDerivWithin 2 h (Icc 0 lam) z) (iteratedDerivWithin 3 h (Icc 0 lam) z)) _
      (Icc 0 lam) y :=
    (((((hd3.fun_mul hd1).sub ((hd2.pow 2).div_const 2)).const_mul (ε ^ 2)).add
      hW_d).sub (hd1.fun_mul hS_d)).congr (fun _ _ ↦ rfl) rfl
  rw [hall.derivWithin (ht y hy)]
  simp only [Function.comp_apply]
  ring

/-- **Inverse-deformation reduction of external boundary work**: in terms of `H = h'`, `H' = h''`,
and `H'' = h'''` on `[0, lam]`, the hyperstress boundary terms carry signs
`-ε^2 H'(f x₂) H(f x₂)^2 υ₂ + ε^2 H'(f x₁) H(f x₁)^2 υ₁` while the Cauchy stress terms carry
`+σ(f x₂) Δ₂ - σ(f x₁) Δ₁`. -/
theorem externalWorkForward_eq_inverse (ε : ℝ) {W W_star : ℝ → ℝ}
    (hWs : IsSmoothInversePotential W W_star) (hW : DifferentiableOn ℝ W (Ioi 0))
    {lam : ℝ} {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) (Δ₁ Δ₂ υ₁ υ₂ : ℝ) :
    externalWorkForward ε W f x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ =
      -ε ^ 2 * iteratedDerivWithin 2 h (Icc 0 lam) (f x₂) *
          derivWithin h (Icc 0 lam) (f x₂) ^ 2 * υ₂ +
        invCauchyStress ε W_star (derivWithin h (Icc 0 lam) (f x₂))
          (iteratedDerivWithin 2 h (Icc 0 lam) (f x₂))
          (iteratedDerivWithin 3 h (Icc 0 lam) (f x₂)) * Δ₂ +
        ε ^ 2 * iteratedDerivWithin 2 h (Icc 0 lam) (f x₁) *
          derivWithin h (Icc 0 lam) (f x₁) ^ 2 * υ₁ -
        invCauchyStress ε W_star (derivWithin h (Icc 0 lam) (f x₁))
          (iteratedDerivWithin 2 h (Icc 0 lam) (f x₁))
          (iteratedDerivWithin 3 h (Icc 0 lam) (f x₁)) * Δ₁ := by
  have hf2_c : ContDiffOn ℝ 2 f (Icc 0 1) := hf.of_le (by norm_num)
  rw [externalWorkForward_eq_hyperstress_totalStress,
    forwardHyperstress_eq_neg_inverse ε hf2_c hf0 hf1 hf' hinv hx₂,
    forwardHyperstress_eq_neg_inverse ε hf2_c hf0 hf1 hf' hinv hx₁,
    forwardTotalStress_eq_invCauchyStress ε hWs hW hf hf0 hf1 hf' hinv hx₂,
    forwardTotalStress_eq_invCauchyStress ε hWs hW hf hf0 hf1 hf' hinv hx₁]
  ring

/-- **Constant-stress simplification of external boundary work**: when `invCauchyStress` equals `σ`
at both boundary images `f x₁` and `f x₂`, the displacement work reduces to `σ * (Δ₂ - Δ₁)`. -/
theorem externalWorkForward_eq_inverse_of_const_stress (ε : ℝ) {W W_star : ℝ → ℝ}
    (hWs : IsSmoothInversePotential W W_star) (hW : DifferentiableOn ℝ W (Ioi 0))
    {lam : ℝ} {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam))
    {x₁ x₂ σ : ℝ} (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1)
    (hσ₁ : invCauchyStress ε W_star (derivWithin h (Icc 0 lam) (f x₁))
      (iteratedDerivWithin 2 h (Icc 0 lam) (f x₁))
      (iteratedDerivWithin 3 h (Icc 0 lam) (f x₁)) = σ)
    (hσ₂ : invCauchyStress ε W_star (derivWithin h (Icc 0 lam) (f x₂))
      (iteratedDerivWithin 2 h (Icc 0 lam) (f x₂))
      (iteratedDerivWithin 3 h (Icc 0 lam) (f x₂)) = σ)
    (Δ₁ Δ₂ υ₁ υ₂ : ℝ) :
    externalWorkForward ε W f x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ =
      -ε ^ 2 * iteratedDerivWithin 2 h (Icc 0 lam) (f x₂) *
          derivWithin h (Icc 0 lam) (f x₂) ^ 2 * υ₂ +
        ε ^ 2 * iteratedDerivWithin 2 h (Icc 0 lam) (f x₁) *
          derivWithin h (Icc 0 lam) (f x₁) ^ 2 * υ₁ +
        σ * (Δ₂ - Δ₁) := by
  rw [externalWorkForward_eq_inverse ε hWs hW hf hf0 hf1 hf' hinv hx₁ hx₂, hσ₁, hσ₂]
  ring

/-- **Linear momentum balance implies constant Cauchy stress and simplified boundary work**: if
`forwardMomentumResidual ε W f` vanishes on `[x₁, x₂] ⊆ [0, 1]`, then `invCauchyStress` takes a
common value at `f x₁` and `f x₂`, yielding the simplified work identity with `σ` equal to the
Cauchy stress at `f x₁`. -/
theorem externalWorkForward_eq_inverse_of_momentum_balance (ε : ℝ) {W W_star : ℝ → ℝ}
    (hWs : IsSmoothInversePotential W W_star) (hW : ContDiffOn ℝ 2 W (Ioi 0))
    {lam : ℝ} {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = lam)
    (hf' : ∀ x ∈ Icc 0 1, 0 < derivWithin f (Icc 0 1) x)
    (hinv : InvOn h f (Icc 0 1) (Icc 0 lam))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) (hx₁₂ : x₁ ≤ x₂)
    (hlmb : ∀ x ∈ Icc x₁ x₂, forwardMomentumResidual ε W f x = 0) (Δ₁ Δ₂ υ₁ υ₂ : ℝ) :
    externalWorkForward ε W f x₁ x₂ Δ₁ Δ₂ υ₁ υ₂ =
      -ε ^ 2 * iteratedDerivWithin 2 h (Icc 0 lam) (f x₂) *
          derivWithin h (Icc 0 lam) (f x₂) ^ 2 * υ₂ +
        ε ^ 2 * iteratedDerivWithin 2 h (Icc 0 lam) (f x₁) *
          derivWithin h (Icc 0 lam) (f x₁) ^ 2 * υ₁ +
        invCauchyStress ε W_star (derivWithin h (Icc 0 lam) (f x₁))
          (iteratedDerivWithin 2 h (Icc 0 lam) (f x₁))
          (iteratedDerivWithin 3 h (Icc 0 lam) (f x₁)) * (Δ₂ - Δ₁) := by
  have hf3_c : ContDiffOn ℝ 3 f (Icc 0 1) := hf.of_le (by norm_num)
  have hW_diff : DifferentiableOn ℝ W (Ioi 0) :=
    (hW.of_le (by norm_num)).differentiableOn one_ne_zero
  have hsub : Icc x₁ x₂ ⊆ Icc 0 1 := Icc_subset_Icc hx₁.1 hx₂.2
  have hconst : forwardTotalStress ε W f x₂ = forwardTotalStress ε W f x₁ := by
    rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
    · rfl
    · have hT_cont : ContinuousOn (forwardTotalStress ε W f) (Icc x₁ x₂) := fun x hx ↦
        ((hasDerivWithinAt_forwardTotalStress ε hW hf hf' (hsub hx)).mono hsub).continuousWithinAt
      have hT_diff : DifferentiableOn ℝ (forwardTotalStress ε W f) (Ioo x₁ x₂) := fun x hx ↦
        ((hasDerivWithinAt_forwardTotalStress ε hW hf hf'
          (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hx₁.1 hx.1)
            (lt_of_lt_of_le hx.2 hx₂.2))).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (forwardTotalStress ε W f) hlt hT_cont hT_diff
      have hcIoo : c ∈ Ioo 0 1 := ⟨lt_of_le_of_lt hx₁.1 hc.1, lt_of_lt_of_le hc.2 hx₂.2⟩
      have hd := (hasDerivWithinAt_forwardTotalStress ε hW hf hf'
        (Ioo_subset_Icc_self hcIoo)).hasDerivAt (Icc_mem_nhds hcIoo.1 hcIoo.2)
      rw [hd.deriv, hlmb c (Ioo_subset_Icc_self hc), neg_zero, eq_comm,
        div_eq_zero_iff] at hslope
      rcases hslope with hsub0 | hne
      · linarith
      · exact absurd hne (sub_ne_zero.mpr hlt.ne')
  rw [forwardTotalStress_eq_invCauchyStress ε hWs hW_diff hf3_c hf0 hf1 hf' hinv hx₂,
    forwardTotalStress_eq_invCauchyStress ε hWs hW_diff hf3_c hf0 hf1 hf' hinv hx₁] at hconst
  exact externalWorkForward_eq_inverse_of_const_stress ε hWs hW_diff hf3_c hf0 hf1 hf' hinv
    hx₁ hx₂ rfl hconst Δ₁ Δ₂ υ₁ υ₂

end Papers.arxiv_2512_04479

end
