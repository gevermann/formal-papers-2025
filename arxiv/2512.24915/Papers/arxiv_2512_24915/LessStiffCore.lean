module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.LessStiffModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytical Solution Operator for the Linearized Melan Boundary Value Problem

This module defines under standard Lean axioms the strong `W^{4,1}[0, L]` Navier solution predicate
`IsLessStiffSol` and the explicit rank-one resolvent analytical solution `lessStiffAnalyticSol` of
the simplified linear nonlocal fourth-order suspension-bridge boundary value problem in
`arXiv:2512.24915v1`, proving domain regularity, the exact second-derivative formula, spatial
integration, two-sided solvability and uniqueness whenever `1 + N ζ_{M, L} ≠ 0`, and the closed-form
profile under uniform constant loads.

## Main declarations

* `Papers.arxiv_2512_24915.IsLessStiffSol`: strong `W^{4,1}[0, L]` Navier solution predicate for
  `y'''' - M y'' + N ∫₀^L y = p` a.e. on `(0, L)`.
* `Papers.arxiv_2512_24915.lessStiffAnalyticSol`: explicit rank-one Green-resolvent solution
  formula on `[0, L]`.
* `Papers.arxiv_2512_24915.lessStiffAnalyticSol_inDomainDK`,
  `Papers.arxiv_2512_24915.iteratedDerivWithin_two_lessStiffAnalyticSol`,
  `Papers.arxiv_2512_24915.integral_lessStiffAnalyticSol`: Navier Sobolev regularity, exact
  second-derivative representation, and total deflection integral.
* `Papers.arxiv_2512_24915.isLessStiffSol_lessStiffAnalyticSol`,
  `Papers.arxiv_2512_24915.eqOn_lessStiffAnalyticSol_of_isLessStiffSol`: exact solvability and
  uniqueness on `[0, L]` whenever `1 + N * melanZeta M L ≠ 0`.
* `Papers.arxiv_2512_24915.lessStiffAnalyticSol_const`,
  `Papers.arxiv_2512_24915.iteratedDerivWithin_two_lessStiffAnalyticSol_const`: closed-form
  deflection and bending-curvature formulas for constant loads.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 2 (`(2.1)`, `(2.9)`) and Section 3
  (`(3.4)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

section LessStiffAnalyticalCore

/-- Strong `W^{4,1}[0, L]` Navier solution predicate for the linearized nonlocal Melan problem
`y''''(x) - M y''(x) + N ∫₀^L y(t) dt = p(x)` almost everywhere on `(0, L)`. -/
def IsLessStiffSol (M N L : ℝ) (p y : ℝ → ℝ) : Prop :=
  InDomainDK L y ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L), opG M N L y x = p x

/-- Definitional unfolding of `IsLessStiffSol`. -/
theorem isLessStiffSol_def (M N L : ℝ) (p y : ℝ → ℝ) :
    IsLessStiffSol M N L p y =
      (InDomainDK L y ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L), opG M N L y x = p x) := by
  rfl

/-- Logical characterization of `IsLessStiffSol`. -/
@[simp, grind =]
theorem isLessStiffSol_iff {M N L : ℝ} {p y : ℝ → ℝ} :
    IsLessStiffSol M N L p y ↔
      InDomainDK L y ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L), opG M N L y x = p x := by
  rfl

/-- Congruence of `IsLessStiffSol` under `EqOn` on `[0, L]` (`0 < L`). -/
theorem IsLessStiffSol.congr {M N L : ℝ} (hL : 0 < L) {p y₁ y₂ : ℝ → ℝ}
    (hy : IsLessStiffSol M N L p y₁) (heq : EqOn y₁ y₂ (Icc 0 L)) :
    IsLessStiffSol M N L p y₂ := by
  obtain ⟨hy_dk, hy_ae⟩ := isLessStiffSol_iff.mp hy
  refine isLessStiffSol_iff.mpr ⟨hy_dk.congr hL.le heq, ?_⟩
  have hint : ∫ t in 0..L, y₁ t = ∫ t in 0..L, y₂ t :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact heq)
  filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hxIoo
  rw [opG_apply, ← iteratedDerivWithin_congr heq hxIcc, ← iteratedDerivWithin_congr heq hxIcc,
    ← hint, ← opG_apply, hx]

/-- Explicit rank-one Green-resolvent analytical solution formula for the linearized nonlocal
Melan boundary value problem on `[0, L]`. -/
noncomputable def lessStiffAnalyticSol (M N L : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  greenKOp M L p x -
    (N * ∫ s in 0..L, greenK M L x s) /
      (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s) *
      (∫ u in 0..L, greenKOp M L p u)

/-- Definitional unfolding of `lessStiffAnalyticSol`. -/
theorem lessStiffAnalyticSol_def (M N L : ℝ) (p : ℝ → ℝ) :
    lessStiffAnalyticSol M N L p = fun x ↦
      greenKOp M L p x -
        (N * ∫ s in 0..L, greenK M L x s) /
          (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s) *
          (∫ u in 0..L, greenKOp M L p u) := by
  rfl

/-- Pointwise evaluation of `lessStiffAnalyticSol`. -/
@[simp, grind =]
theorem lessStiffAnalyticSol_apply (M N L : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    lessStiffAnalyticSol M N L p x =
      greenKOp M L p x -
        (N * ∫ s in 0..L, greenK M L x s) /
          (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s) *
          (∫ u in 0..L, greenKOp M L p u) := by
  rfl

private lemma greenKOp_one_eq (M L x : ℝ) :
    greenKOp M L (fun _ ↦ (1 : ℝ)) x = ∫ s in 0..L, greenK M L x s := by
  simp [greenKOp_apply]

private lemma integrableOn_const_one (L : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 L) :=
  (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 L)).integrableOn_Icc

private lemma lessStiffAnalyticSol_eq_linear_comb (M N L : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    lessStiffAnalyticSol M N L p x =
      greenKOp M L p x -
        (N * ∫ u in 0..L, greenKOp M L p u) /
          (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s) *
          greenKOp M L (fun _ ↦ 1) x := by
  rw [lessStiffAnalyticSol_apply, greenKOp_one_eq]
  ring

/-- Congruence of `lessStiffAnalyticSol` under almost-everywhere equality of `p` on `(0, L)`. -/
theorem lessStiffAnalyticSol_congr_ae {M N L : ℝ} (hL : 0 < L) {p₁ p₂ : ℝ → ℝ}
    (hp : p₁ =ᵐ[volume.restrict (Ioo 0 L)] p₂) (x : ℝ) :
    lessStiffAnalyticSol M N L p₁ x = lessStiffAnalyticSol M N L p₂ x := by
  have hg_eq : ∀ z : ℝ, greenKOp M L p₁ z = greenKOp M L p₂ z := fun z ↦ by
    rw [greenKOp_apply, greenKOp_apply]
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae := (ae_restrict_iff' measurableSet_Ioo).mp hp
    filter_upwards [h_ae, volume.ae_ne L] with s hs hsL hsIoc
    rw [uIoc_of_le hL.le] at hsIoc
    rw [hs ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsL⟩]
  rw [lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply, hg_eq x,
    intervalIntegral.integral_congr fun u _ ↦ hg_eq u]

/-- Negation linearity of `lessStiffAnalyticSol`:
`lessStiffAnalyticSol M N L (fun s ↦ -p s) x = -lessStiffAnalyticSol M N L p x`. -/
theorem lessStiffAnalyticSol_neg (M N L : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    lessStiffAnalyticSol M N L (fun s ↦ -p s) x = -lessStiffAnalyticSol M N L p x := by
  have hg_neg : ∀ z : ℝ, greenKOp M L (fun s ↦ -p s) z = -greenKOp M L p z := fun z ↦ by
    simp [greenKOp_apply, intervalIntegral.integral_neg]
  rw [lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply, hg_neg x,
    intervalIntegral.integral_congr fun u _ ↦ hg_neg u, intervalIntegral.integral_neg]
  ring

/-- For every `p ∈ L¹[0, L]` (`0 < M`, `0 < L`), `lessStiffAnalyticSol M N L p` belongs to
`InDomainDK L`. -/
theorem lessStiffAnalyticSol_inDomainDK {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) :
    InDomainDK L (lessStiffAnalyticSol M N L p) := by
  set c : ℝ :=
    (N * ∫ u in 0..L, greenKOp M L p u) /
      (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s)
  have h1 : InDomainDK L (greenKOp M L p) := greenKOp_inDomainDK hM hL hp
  have h2 : InDomainDK L (fun x ↦ c * greenKOp M L (fun _ ↦ 1) x) :=
    (greenKOp_inDomainDK hM hL (integrableOn_const_one L)).const_mul c
  refine (h1.sub hL h2).congr hL.le fun x _ ↦ ?_
  dsimp only [c]
  exact (lessStiffAnalyticSol_eq_linear_comb M N L p x).symm

/-- Exact second derivative representation
`y''(x) = -∫₀^L G_M(x, s) p(s) ds + (N ∫₀^L (G p)(u) du / (1 + N ∫₀^L ∫₀^L G)) ∫₀^L G_M(x, s) ds`
on `[0, L]` (`0 < M`, `0 < L`). -/
theorem iteratedDerivWithin_two_lessStiffAnalyticSol {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x =
      -greenMOp M L p x +
        (N * ∫ u in 0..L, greenKOp M L p u) /
          (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s) *
          (∫ s in 0..L, greenM M L x s) := by
  set c : ℝ :=
    (N * ∫ u in 0..L, greenKOp M L p u) /
      (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s)
  have h1 : ContDiffOn ℝ 2 (greenKOp M L p) (Icc 0 L) :=
    ((inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hp)).1).contDiffOn_two
  have h2_dk : InDomainDK L (greenKOp M L (fun _ ↦ 1)) :=
    greenKOp_inDomainDK hM hL (integrableOn_const_one L)
  have h2 : ContDiffOn ℝ 2 (fun z ↦ c * greenKOp M L (fun _ ↦ 1) z) (Icc 0 L) :=
    ((inDomainDK_iff.mp (h2_dk.const_mul c)).1).contDiffOn_two
  have heq : EqOn (lessStiffAnalyticSol M N L p)
      (fun z ↦ greenKOp M L p z - c * greenKOp M L (fun _ ↦ 1) z) (Icc 0 L) :=
    fun z _ ↦ lessStiffAnalyticSol_eq_linear_comb M N L p z
  rw [iteratedDerivWithin_congr heq hx, iteratedDerivWithin_sub_Icc hL h1 h2 hx,
    iteratedDerivWithin_const_mul_Icc, iteratedDerivWithin_two_greenKOp hM hL hp hx,
    iteratedDerivWithin_two_greenKOp hM hL (integrableOn_const_one L) hx]
  have hm1 : greenMOp M L (fun _ ↦ 1) x = ∫ s in 0..L, greenM M L x s := by
    simp [greenMOp_apply]
  rw [hm1]
  ring

/-- Spatial integral identity
`∫₀^L y(x) dx = (∫₀^L (G p)(u) du) / (1 + N melanZeta M L)` whenever
`1 + N * melanZeta M L ≠ 0` (`0 < M`, `0 < L`). -/
theorem integral_lessStiffAnalyticSol {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hden : 1 + N * melanZeta M L ≠ 0) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    (∫ x in 0..L, lessStiffAnalyticSol M N L p x) =
      (∫ u in 0..L, greenKOp M L p u) / (1 + N * melanZeta M L) := by
  set c : ℝ := (N * ∫ u in 0..L, greenKOp M L p u) / (1 + N * melanZeta M L)
  have hdbl := double_integral_greenK hM hL
  have h1_cont : ContinuousOn (greenKOp M L p) (Icc 0 L) :=
    (memW41Icc_iff.mp (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hp)).1).1.continuousOn
  have h2_cont : ContinuousOn (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) :=
    (memW41Icc_iff.mp
      (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL (integrableOn_const_one L))).1).1.continuousOn
  have heq : EqOn (lessStiffAnalyticSol M N L p)
      (fun x ↦ greenKOp M L p x - c * greenKOp M L (fun _ ↦ 1) x) (uIcc 0 L) := fun x _ ↦ by
    rw [lessStiffAnalyticSol_eq_linear_comb, hdbl]
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_sub (h1_cont.intervalIntegrable_of_Icc hL.le)
      ((h2_cont.intervalIntegrable_of_Icc hL.le).const_mul c),
    intervalIntegral.integral_const_mul]
  have h_int1 : (∫ x in 0..L, greenKOp M L (fun _ ↦ 1) x) = melanZeta M L := by
    simp_rw [greenKOp_one_eq]
    exact hdbl
  rw [h_int1]
  dsimp only [c]
  field_simp [hden]
  ring

/-- Whenever `0 < M`, `0 < L`, `1 + N * melanZeta M L ≠ 0`, and `p ∈ L¹[0, L]`,
`lessStiffAnalyticSol M N L p` is a strong `W^{4,1}[0, L]` Navier solution of `(2.1)`. -/
theorem isLessStiffSol_lessStiffAnalyticSol {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hden : 1 + N * melanZeta M L ≠ 0) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    IsLessStiffSol M N L p (lessStiffAnalyticSol M N L p) := by
  refine isLessStiffSol_iff.mpr ⟨lessStiffAnalyticSol_inDomainDK hM hL hp, ?_⟩
  set c : ℝ := (N * ∫ u in 0..L, greenKOp M L p u) / (1 + N * melanZeta M L)
  have hdbl := double_integral_greenK hM hL
  have h1_w41 := (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hp)).1
  have h2_dk := greenKOp_inDomainDK hM hL (integrableOn_const_one L)
  have h2_w41 := (inDomainDK_iff.mp h2_dk).1
  have h1_c3 := (memW41Icc_iff.mp h1_w41).1
  have h2_c3 := (memW41Icc_iff.mp h2_w41).1
  have h1_d2 := h1_w41.contDiffOn_two
  have h2_d2 := ((inDomainDK_iff.mp (h2_dk.const_mul c)).1).contDiffOn_two
  have h1_ac := (memW41Icc_iff.mp h1_w41).2
  have h2_ac := (memW41Icc_iff.mp (inDomainDK_iff.mp (h2_dk.const_mul c)).1).2
  have hae_diff1 : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      DifferentiableAt ℝ (iteratedDerivWithin 3 (greenKOp M L p) (Icc 0 L)) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1_ac.ae_differentiableAt] with x hx hxIoo
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hxIoo)
  have hae_diff2 : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      DifferentiableAt ℝ
        (iteratedDerivWithin 3 (fun z ↦ c * greenKOp M L (fun _ ↦ 1) z) (Icc 0 L)) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h2_ac.ae_differentiableAt] with x hx hxIoo
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hxIoo)
  have hint_sol := integral_lessStiffAnalyticSol hM hL hden hp
  filter_upwards [opK_greenKOp_ae hM hL hp, opK_greenKOp_ae hM hL (integrableOn_const_one L),
    hae_diff1, hae_diff2, ae_restrict_mem measurableSet_Ioo] with x hkp hk1 hd1 hd2 hx
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
  have heq : EqOn (lessStiffAnalyticSol M N L p)
      (fun z ↦ greenKOp M L p z - c * greenKOp M L (fun _ ↦ 1) z) (Icc 0 L) := fun z _ ↦ by
    rw [lessStiffAnalyticSol_eq_linear_comb, hdbl]
  have hd3_eq : EqOn (iteratedDerivWithin 3 (lessStiffAnalyticSol M N L p) (Icc 0 L))
      (fun z ↦ iteratedDerivWithin 3 (greenKOp M L p) (Icc 0 L) z -
        iteratedDerivWithin 3 (fun w ↦ c * greenKOp M L (fun _ ↦ 1) w) (Icc 0 L) z)
      (Icc 0 L) := fun z hz ↦
    (iteratedDerivWithin_congr heq hz).trans
      (iteratedDerivWithin_sub_Icc hL h1_c3 (contDiffOn_const.mul h2_c3) hz)
  have hd4_lin : iteratedDerivWithin 4 (lessStiffAnalyticSol M N L p) (Icc 0 L) x =
      iteratedDerivWithin 4 (greenKOp M L p) (Icc 0 L) x -
        c * iteratedDerivWithin 4 (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) x := by
    have hnhds : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hloc : iteratedDerivWithin 3 (lessStiffAnalyticSol M N L p) (Icc 0 L) =ᶠ[𝓝 x]
        fun z ↦ iteratedDerivWithin 3 (greenKOp M L p) (Icc 0 L) z -
          iteratedDerivWithin 3 (fun w ↦ c * greenKOp M L (fun _ ↦ 1) w) (Icc 0 L) z := by
      filter_upwards [hnhds] with z hz; exact hd3_eq hz
    rw [iteratedDerivWithin_succ (n := 3), derivWithin_of_mem_nhds hnhds, hloc.deriv_eq,
      (hd1.hasDerivAt.fun_sub hd2.hasDerivAt).deriv, ← derivWithin_of_mem_nhds hnhds,
      ← derivWithin_of_mem_nhds hnhds, ← iteratedDerivWithin_succ (n := 3),
      ← iteratedDerivWithin_succ (n := 3), iteratedDerivWithin_const_mul_Icc]
  have hd2_lin : iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x =
      iteratedDerivWithin 2 (greenKOp M L p) (Icc 0 L) x -
        c * iteratedDerivWithin 2 (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) x :=
    (iteratedDerivWithin_congr heq hxIcc).trans
      ((iteratedDerivWithin_sub_Icc hL h1_d2 h2_d2 hxIcc).trans
        (by rw [iteratedDerivWithin_const_mul_Icc]))
  rw [opG_eq_opK_add, opK_apply, hd4_lin, hd2_lin, hint_sol]
  rw [opK_apply] at hkp hk1
  have hlin : iteratedDerivWithin 4 (greenKOp M L p) (Icc 0 L) x -
        c * iteratedDerivWithin 4 (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) x -
      M * (iteratedDerivWithin 2 (greenKOp M L p) (Icc 0 L) x -
        c * iteratedDerivWithin 2 (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) x) =
      p x - c := by
    linear_combination hkp - c * hk1
  rw [hlin]
  dsimp only [c]
  ring

/-- Uniqueness of solutions on `[0, L]`: whenever `0 < M`, `0 < L`, `1 + N * melanZeta M L ≠ 0`,
and `p ∈ L¹[0, L]`, every solution `y` of `(2.1)` agrees on `[0, L]` with
`lessStiffAnalyticSol M N L p`. -/
theorem eqOn_lessStiffAnalyticSol_of_isLessStiffSol {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hden : 1 + N * melanZeta M L ≠ 0) {p y : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hy : IsLessStiffSol M N L p y) :
    EqOn y (lessStiffAnalyticSol M N L p) (Icc 0 L) := by
  obtain ⟨hy_dk, hy_ae⟩ := isLessStiffSol_iff.mp hy
  set I : ℝ := ∫ t in 0..L, y t
  have hdbl := double_integral_greenK hM hL
  have hopK_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 L), opK M L y s = p s - N * I := by
    filter_upwards [hy_ae] with s hs
    rw [opG_eq_opK_add] at hs
    dsimp only [I]
    linarith
  have hy_rep : ∀ x ∈ Icc 0 L,
      y x = greenKOp M L p x - N * I * ∫ s in 0..L, greenK M L x s := fun x hx ↦ by
    rw [eq_greenKOp_opK hM hL hy_dk hx, greenKOp_apply]
    have hcongr : ∫ s in 0..L, greenK M L x s * opK M L y s =
        ∫ s in 0..L, (greenK M L x s * p s - N * I * greenK M L x s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h_ae := (ae_restrict_iff' measurableSet_Ioo).mp hopK_ae
      filter_upwards [h_ae, volume.ae_ne L] with s hs hsL hsIoc
      rw [uIoc_of_le hL.le] at hsIoc
      rw [hs ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsL⟩]
      ring
    have hg_cont : ContinuousOn (greenK M L x) (Icc 0 L) :=
      ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right x)).continuousOn
    have hi1 : IntervalIntegrable (fun s ↦ greenK M L x s * p s) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
        (hp.continuousOn_mul hg_cont isCompact_Icc)
    have hi2 : IntervalIntegrable (fun s ↦ N * I * greenK M L x s) volume 0 L :=
      (hg_cont.intervalIntegrable_of_Icc hL.le).const_mul (N * I)
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      ← greenKOp_apply]
  have h1_cont : ContinuousOn (greenKOp M L p) (Icc 0 L) :=
    (memW41Icc_iff.mp (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hp)).1).1.continuousOn
  have h2_cont : ContinuousOn (fun x ↦ ∫ s in 0..L, greenK M L x s) (Icc 0 L) := by
    have h2_gk : ContinuousOn (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) :=
      (memW41Icc_iff.mp
        (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL (integrableOn_const_one L))).1).1.continuousOn
    exact h2_gk.congr fun x _ ↦ (greenKOp_one_eq M L x).symm
  have hI_eq : I = (∫ u in 0..L, greenKOp M L p u) - N * I * melanZeta M L := by
    have heq : EqOn y (fun x ↦ greenKOp M L p x - N * I * ∫ s in 0..L, greenK M L x s)
        (uIcc 0 L) := fun x hx ↦ hy_rep x (uIcc_of_le hL.le ▸ hx)
    calc
      I = ∫ x in 0..L, y x := rfl
      _ = ∫ x in 0..L, (greenKOp M L p x - N * I * ∫ s in 0..L, greenK M L x s) :=
            intervalIntegral.integral_congr heq
      _ = (∫ u in 0..L, greenKOp M L p u) -
            (N * I) * ∫ x in 0..L, ∫ s in 0..L, greenK M L x s := by
            rw [intervalIntegral.integral_sub (h1_cont.intervalIntegrable_of_Icc hL.le)
              ((h2_cont.intervalIntegrable_of_Icc hL.le).const_mul (N * I)),
              intervalIntegral.integral_const_mul]
      _ = (∫ u in 0..L, greenKOp M L p u) - N * I * melanZeta M L := by rw [hdbl]
  have hI_solve : I = (∫ u in 0..L, greenKOp M L p u) / (1 + N * melanZeta M L) := by
    have hmul : I * (1 + N * melanZeta M L) = ∫ u in 0..L, greenKOp M L p u := by linarith
    exact eq_div_of_mul_eq hden hmul
  intro x hx
  rw [hy_rep x hx, hI_solve, lessStiffAnalyticSol_apply, hdbl]
  ring

/-- Closed-form analytical solution
`lessStiffAnalyticSol M N L (fun _ ↦ c₀) x = (c₀ / (1 + N * melanZeta M L)) * ∫₀^L G(x, s) ds`
under a uniform constant load `c₀` (`0 < M`, `0 < L`, `1 + N * melanZeta M L ≠ 0`). -/
theorem lessStiffAnalyticSol_const {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hden : 1 + N * melanZeta M L ≠ 0) (c₀ x : ℝ) :
    lessStiffAnalyticSol M N L (fun _ ↦ c₀) x =
      c₀ / (1 + N * melanZeta M L) * ∫ s in 0..L, greenK M L x s := by
  have hdbl := double_integral_greenK hM hL
  have hg_const : ∀ z : ℝ,
      greenKOp M L (fun _ ↦ c₀) z = c₀ * ∫ s in 0..L, greenK M L z s := fun z ↦ by
    rw [greenKOp_apply, intervalIntegral.integral_mul_const]
    ring
  rw [lessStiffAnalyticSol_apply, hg_const x,
    intervalIntegral.integral_congr fun u _ ↦ hg_const u,
    intervalIntegral.integral_const_mul, hdbl]
  field_simp [hden]
  ring

/-- Closed-form second derivative
`y''(x) = -(c₀ / (1 + N * melanZeta M L)) * ∫₀^L G_M(x, s) ds` on `[0, L]` under a uniform
constant load `c₀` (`0 < M`, `0 < L`, `1 + N * melanZeta M L ≠ 0`). -/
theorem iteratedDerivWithin_two_lessStiffAnalyticSol_const {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hden : 1 + N * melanZeta M L ≠ 0) (c₀ : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (lessStiffAnalyticSol M N L (fun _ ↦ c₀)) (Icc 0 L) x =
      -(c₀ / (1 + N * melanZeta M L)) * ∫ s in 0..L, greenM M L x s := by
  have hdbl := double_integral_greenK hM hL
  have hp : IntegrableOn (fun _ : ℝ ↦ c₀) (Icc 0 L) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c₀) (Icc 0 L)).integrableOn_Icc
  rw [iteratedDerivWithin_two_lessStiffAnalyticSol hM hL hp hx, hdbl]
  have hgm : greenMOp M L (fun _ ↦ c₀) x = c₀ * ∫ s in 0..L, greenM M L x s := by
    rw [greenMOp_apply, intervalIntegral.integral_mul_const]
    ring
  have hgk : ∀ z : ℝ,
      greenKOp M L (fun _ ↦ c₀) z = c₀ * ∫ s in 0..L, greenK M L z s := fun z ↦ by
    rw [greenKOp_apply, intervalIntegral.integral_mul_const]
    ring
  rw [hgm, intervalIntegral.integral_congr fun u _ ↦ hgk u, intervalIntegral.integral_const_mul,
    hdbl]
  field_simp [hden]
  ring

end LessStiffAnalyticalCore

end Papers.arxiv_2512_24915

end
