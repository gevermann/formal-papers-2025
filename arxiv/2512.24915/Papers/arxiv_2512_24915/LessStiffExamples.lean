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

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2512_24915.LessStiffCore

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Picard Contraction Theory and Benchmark Solutions for the Linearized Melan Equation

This module develops under standard Lean axioms the Banach contraction mapping and Picard
geometric-series theory for the simplified linear nonlocal fourth-order suspension-bridge
boundary value problem in `arXiv:2512.24915v1`, extends existence and uniqueness to all positive
restoring parameters `M, N > 0`, and verifies the two closed-form benchmark boundary value
problems on `[0, 1]` and `[0, 2]`.

## Main declarations

* `Papers.arxiv_2512_24915.lessStiff_contraction_threshold_lt`: strict comparison between
  `1 / (L (L² / (8 M)))` and `1 / (L sup_{x ∈ [0, L]} ∫₀^L G(x, s) ds)`.
* `Papers.arxiv_2512_24915.lessStiffPicardOp`,
  `Papers.arxiv_2512_24915.lessStiffPicardMap`,
  `Papers.arxiv_2512_24915.isLessStiffSol_iff_eqOn_lessStiffPicardOp`,
  `Papers.arxiv_2512_24915.supNormIcc_lessStiffPicardOp_sub_le`,
  `Papers.arxiv_2512_24915.contractingWith_lessStiffPicardMap`: Picard fixed-point operator,
  fixed-point equivalence with `IsLessStiffSol`, supremum-norm contraction estimate, and bundled
  `ContractingWith` structure on `C(Icc 0 L, ℝ)`.
* `Papers.arxiv_2512_24915.lessStiffPicardSeq`,
  `Papers.arxiv_2512_24915.lessStiffPicardSeq_eq_geom_sum`,
  `Papers.arxiv_2512_24915.tendstoUniformlyOn_lessStiffPicardSeq`,
  `Papers.arxiv_2512_24915.theorem_2_1_lessStiff_existsUnique`,
  `Papers.arxiv_2512_24915.corollary_2_1_lessStiff_pos`: exact partial geometric-series
  formula, uniform convergence on `[0, L]`, and existence and uniqueness under small `|N|` or
  `N > 0`.
* `Papers.arxiv_2512_24915.example21Load`, `Papers.arxiv_2512_24915.example21Sol`,
  `Papers.arxiv_2512_24915.isLessStiffSol_example21Sol`,
  `Papers.arxiv_2512_24915.eqOn_lessStiffAnalyticSol_example21`,
  `Papers.arxiv_2512_24915.deriv_example21Sol_half_neg`,
  `Papers.arxiv_2512_24915.example21Sol_midpoint_lt_supNorm`,
  `Papers.arxiv_2512_24915.example21Sol_existsUnique_maximizer`: exact verification and sharp
  interior maximum-deflection analysis for the asymmetric benchmark on `[0, 1]`.
* `Papers.arxiv_2512_24915.example22Load`, `Papers.arxiv_2512_24915.example22Sol`,
  `Papers.arxiv_2512_24915.eqOn_lessStiffAnalyticSol_example22`,
  `Papers.arxiv_2512_24915.isLessStiffSol_example22Sol`,
  `Papers.arxiv_2512_24915.example22Sol_max_at_one`: exact verification and midpoint maximum
  deflection for the uniform-load benchmark on `[0, 2]`.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 2, Theorem 2.1
  (`(2.8)`–`(2.10)`), Remark 2.1, Corollary 2.1, Example 2.1 (`(2.11)`), and Example 2.2
  (`(2.12)`).

## Formalization Notes

* In `arXiv:2512.24915v1`, Section 2, Example 2.1 (line 375), for the asymmetric benchmark
  solution `y(x) = 5 x - 6 sinh x / sinh 1 + x³` on `[0, 1]`, the text writes
  `max_{x ∈ (0, 1)} |y(x)| = |y(0.5)| = 0.03545665`. While `|y(1/2)| ≈ 0.03545665` holds to
  eight decimal places (`abs_example21Sol_half_approx`), `y'(1/2) = 23/4 - 3 / sinh(1/2) < 0`
  (`deriv_example21Sol_half_neg`), so `|y(1/2)| < |y(13/25)| ≤ sup_{x ∈ [0, 1]} |y(x)|`
  (`example21Sol_midpoint_lt_point`, `example21Sol_midpoint_lt_supNorm`). The unique maximum of
  `|y|` on `[0, 1]` is attained at a unique interior critical point `x₀ ∈ (1/2, 1)`
  (`example21Sol_existsUnique_maximizer`).
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2512_24915

/-! ### Section 1: Picard Operator, Banach Contraction, and Partial Geometric Series -/

section PicardContraction

/-- Strict contraction-threshold inequality comparing `1 / (L (L² / (8 M)))` against the sharp
reciprocal `1 / (L sup_{x ∈ [0, L]} ∫₀^L G(x, s) ds)` for `0 < M` and `0 < L`. -/
theorem lessStiff_contraction_threshold_lt {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    1 / (L * (L ^ 2 / (8 * M))) <
      1 / (L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)) := by
  rw [sSup_integral_greenK_right hM hL]
  exact inv_eight_bound_lt_inv_max_greenK hM hL

/-- Picard fixed-point operator
`[F u](x) = ∫₀^L G(x, s) p(s) ds - N (∫₀^L G(x, s) ds) (∫₀^L u(t) dt)`
associated with the linearized nonlocal Melan boundary value problem on `[0, L]`. -/
noncomputable def lessStiffPicardOp (M N L : ℝ) (p u : ℝ → ℝ) (x : ℝ) : ℝ :=
  greenKOp M L p x - N * (∫ s in 0..L, greenK M L x s) * (∫ t in 0..L, u t)

/-- Definitional unfolding of `lessStiffPicardOp`. -/
theorem lessStiffPicardOp_def (M N L : ℝ) (p u : ℝ → ℝ) :
    lessStiffPicardOp M N L p u = fun x ↦
      greenKOp M L p x - N * (∫ s in 0..L, greenK M L x s) * (∫ t in 0..L, u t) := by
  rfl

/-- Pointwise evaluation of `lessStiffPicardOp`. -/
@[simp, grind =]
theorem lessStiffPicardOp_apply (M N L : ℝ) (p u : ℝ → ℝ) (x : ℝ) :
    lessStiffPicardOp M N L p u x =
      greenKOp M L p x - N * (∫ s in 0..L, greenK M L x s) * (∫ t in 0..L, u t) := by
  rfl

private lemma greenKOp_const_one (M L x : ℝ) :
    greenKOp M L (fun _ ↦ (1 : ℝ)) x = ∫ s in 0..L, greenK M L x s := by
  simp [greenKOp_apply]

private lemma integrableOn_one_Icc (L : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 L) :=
  (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 L)).integrableOn_Icc

private lemma continuousOn_integral_greenK_right {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    ContinuousOn (fun x ↦ ∫ s in 0..L, greenK M L x s) (Icc 0 L) := by
  have hgk : ContinuousOn (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) :=
    (memW41Icc_iff.mp
      (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL (integrableOn_one_Icc L))).1).1.continuousOn
  exact hgk.congr fun x _ ↦ (greenKOp_const_one M L x).symm

private lemma integral_greenK_right_nonneg {M L x : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) : 0 ≤ ∫ s in 0..L, greenK M L x s :=
  intervalIntegral.integral_nonneg hL.le fun _ hs ↦ greenK_nonneg hM hL hx hs

private lemma integral_greenK_right_le_sSup {M L x : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) :
    ∫ s in 0..L, greenK M L x s ≤
      sSup ((fun z ↦ ∫ s in 0..L, greenK M L z s) '' Icc 0 L) := by
  have hbdd : BddAbove ((fun z ↦ ∫ s in 0..L, greenK M L z s) '' Icc 0 L) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_integral_greenK_right hM hL)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

private lemma sSup_integral_greenK_right_pos {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    0 < sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L) := by
  rw [sSup_integral_greenK_right hM hL]
  exact (max_greenK_integral_bounds hM hL).1

/-- For `0 < M`, `0 < L`, and `p ∈ L¹[0, L]`, the Picard image `lessStiffPicardOp M N L p u`
belongs to `InDomainDK L` for every `u : ℝ → ℝ`. -/
theorem lessStiffPicardOp_inDomainDK {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (u : ℝ → ℝ) :
    InDomainDK L (lessStiffPicardOp M N L p u) := by
  set c : ℝ := N * ∫ t in 0..L, u t
  have h1 : InDomainDK L (greenKOp M L p) := greenKOp_inDomainDK hM hL hp
  have h2 : InDomainDK L (fun x ↦ c * greenKOp M L (fun _ ↦ 1) x) :=
    (greenKOp_inDomainDK hM hL (integrableOn_one_Icc L)).const_mul c
  refine (h1.sub hL h2).congr hL.le fun x _ ↦ ?_
  dsimp only [c]
  rw [lessStiffPicardOp_apply, greenKOp_const_one]
  ring

private lemma continuousOn_lessStiffPicardOp {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) (u : ℝ → ℝ) :
    ContinuousOn (lessStiffPicardOp M N L p u) (Icc 0 L) :=
  (memW41Icc_iff.mp
    (inDomainDK_iff.mp (lessStiffPicardOp_inDomainDK hM hL hp u)).1).1.continuousOn

private lemma opK_lessStiffPicardOp_ae {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (u : ℝ → ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      opK M L (lessStiffPicardOp M N L p u) x = p x - N * ∫ t in 0..L, u t := by
  set c : ℝ := N * ∫ t in 0..L, u t
  have h1_w41 := (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hp)).1
  have h2_dk := greenKOp_inDomainDK hM hL (integrableOn_one_Icc L)
  have h2_w41 := (inDomainDK_iff.mp h2_dk).1
  have h1_c3 := (memW41Icc_iff.mp h1_w41).1
  have h2_c3 := (memW41Icc_iff.mp h2_w41).1
  have h1_d2 := h1_w41.contDiffOn_two
  have h2_d2 := ((inDomainDK_iff.mp (h2_dk.const_mul c)).1).contDiffOn_two
  have h1_ac := (memW41Icc_iff.mp h1_w41).2
  have h2_ac := (memW41Icc_iff.mp (inDomainDK_iff.mp (h2_dk.const_mul c)).1).2
  have hae1 : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      DifferentiableAt ℝ (iteratedDerivWithin 3 (greenKOp M L p) (Icc 0 L)) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1_ac.ae_differentiableAt] with x hx hxIoo
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hxIoo)
  have hae2 : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      DifferentiableAt ℝ
        (iteratedDerivWithin 3 (fun z ↦ c * greenKOp M L (fun _ ↦ 1) z) (Icc 0 L)) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h2_ac.ae_differentiableAt] with x hx hxIoo
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hxIoo)
  filter_upwards [opK_greenKOp_ae hM hL hp, opK_greenKOp_ae hM hL (integrableOn_one_Icc L),
    hae1, hae2, ae_restrict_mem measurableSet_Ioo] with x hkp hk1 hd1 hd2 hx
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
  have heq : EqOn (lessStiffPicardOp M N L p u)
      (fun z ↦ greenKOp M L p z - c * greenKOp M L (fun _ ↦ 1) z) (Icc 0 L) := fun z _ ↦ by
    dsimp only [c]; rw [lessStiffPicardOp_apply, greenKOp_const_one]; ring
  have hd3_eq : EqOn (iteratedDerivWithin 3 (lessStiffPicardOp M N L p u) (Icc 0 L))
      (fun z ↦ iteratedDerivWithin 3 (greenKOp M L p) (Icc 0 L) z -
        iteratedDerivWithin 3 (fun w ↦ c * greenKOp M L (fun _ ↦ 1) w) (Icc 0 L) z)
      (Icc 0 L) := fun z hz ↦
    (iteratedDerivWithin_congr heq hz).trans
      (iteratedDerivWithin_sub_Icc hL h1_c3 (contDiffOn_const.mul h2_c3) hz)
  have hnhds : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hloc : iteratedDerivWithin 3 (lessStiffPicardOp M N L p u) (Icc 0 L) =ᶠ[𝓝 x]
      fun z ↦ iteratedDerivWithin 3 (greenKOp M L p) (Icc 0 L) z -
        iteratedDerivWithin 3 (fun w ↦ c * greenKOp M L (fun _ ↦ 1) w) (Icc 0 L) z := by
    filter_upwards [hnhds] with z hz; exact hd3_eq hz
  have hd4_lin : iteratedDerivWithin 4 (lessStiffPicardOp M N L p u) (Icc 0 L) x =
      iteratedDerivWithin 4 (greenKOp M L p) (Icc 0 L) x -
        c * iteratedDerivWithin 4 (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) x := by
    rw [iteratedDerivWithin_succ (n := 3), derivWithin_of_mem_nhds hnhds, hloc.deriv_eq,
      (hd1.hasDerivAt.fun_sub hd2.hasDerivAt).deriv, ← derivWithin_of_mem_nhds hnhds,
      ← derivWithin_of_mem_nhds hnhds, ← iteratedDerivWithin_succ (n := 3),
      ← iteratedDerivWithin_succ (n := 3), iteratedDerivWithin_const_mul_Icc]
  have hd2_lin : iteratedDerivWithin 2 (lessStiffPicardOp M N L p u) (Icc 0 L) x =
      iteratedDerivWithin 2 (greenKOp M L p) (Icc 0 L) x -
        c * iteratedDerivWithin 2 (greenKOp M L (fun _ ↦ 1)) (Icc 0 L) x :=
    (iteratedDerivWithin_congr heq hxIcc).trans
      ((iteratedDerivWithin_sub_Icc hL h1_d2 h2_d2 hxIcc).trans
        (by rw [iteratedDerivWithin_const_mul_Icc]))
  rw [opK_apply, hd4_lin, hd2_lin]
  rw [opK_apply] at hkp hk1
  dsimp only [c] at *
  linear_combination hkp - (N * ∫ t in 0..L, u t) * hk1

/-- Every strong Navier solution `y` of `IsLessStiffSol M N L p y` (`0 < M`, `0 < L`,
`p ∈ L¹[0, L]`) is a fixed point of `lessStiffPicardOp M N L p` on `[0, L]`. -/
theorem eqOn_lessStiffPicardOp_of_isLessStiffSol {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {p y : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) (hy : IsLessStiffSol M N L p y) :
    EqOn (lessStiffPicardOp M N L p y) y (Icc 0 L) := by
  obtain ⟨hy_dk, hy_ae⟩ := isLessStiffSol_iff.mp hy
  set I : ℝ := ∫ t in 0..L, y t
  have hopK_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 L), opK M L y s = p s - N * I := by
    filter_upwards [hy_ae] with s hs
    rw [opG_eq_opK_add] at hs
    dsimp only [I]; linarith
  intro x hx
  rw [eq_greenKOp_opK hM hL hy_dk hx, greenKOp_apply, lessStiffPicardOp_apply]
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
  dsimp only [I]
  ring

/-- If `lessStiffPicardOp M N L p u` agrees with `u` on `[0, L]` (`0 < M`, `0 < L`,
`p ∈ L¹[0, L]`), then `lessStiffPicardOp M N L p u` solves `IsLessStiffSol M N L p`. -/
theorem isLessStiffSol_lessStiffPicardOp_of_eqOn {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {p u : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (heq : EqOn (lessStiffPicardOp M N L p u) u (Icc 0 L)) :
    IsLessStiffSol M N L p (lessStiffPicardOp M N L p u) := by
  refine isLessStiffSol_iff.mpr ⟨lessStiffPicardOp_inDomainDK hM hL hp u, ?_⟩
  have hint : ∫ t in 0..L, lessStiffPicardOp M N L p u t = ∫ t in 0..L, u t :=
    intervalIntegral.integral_congr (uIcc_of_le hL.le ▸ heq)
  filter_upwards [opK_lessStiffPicardOp_ae hM hL hp u] with x hx
  rw [opG_eq_opK_add, hx, hint]
  ring

/-- Fixed-point characterization on `[0, L]`: for `0 < M`, `0 < L`, and `p ∈ L¹[0, L]`,
`y : ℝ → ℝ` satisfies `IsLessStiffSol M N L p y` if and only if
`lessStiffPicardOp M N L p y` agrees with `y` on `[0, L]`. -/
theorem isLessStiffSol_iff_eqOn_lessStiffPicardOp {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {p y : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    IsLessStiffSol M N L p y ↔ EqOn (lessStiffPicardOp M N L p y) y (Icc 0 L) :=
  ⟨eqOn_lessStiffPicardOp_of_isLessStiffSol hM hL hp,
    fun heq ↦ (isLessStiffSol_lessStiffPicardOp_of_eqOn hM hL hp heq).congr hL heq⟩

/-- Supremum-norm Lipschitz estimate for `lessStiffPicardOp` on continuous functions over `[0, L]`
(`0 < M`, `0 < L`). -/
theorem supNormIcc_lessStiffPicardOp_sub_le {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (p : ℝ → ℝ) {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L))
    (hv : ContinuousOn v (Icc 0 L)) :
    supNormIcc L (fun x ↦ lessStiffPicardOp M N L p u x - lessStiffPicardOp M N L p v x) ≤
      (|N| * L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)) *
        supNormIcc L (fun x ↦ u x - v x) := by
  set Gmax : ℝ := sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)
  have hg_cont := continuousOn_integral_greenK_right hM hL
  have hdiff_eq : (fun x ↦ lessStiffPicardOp M N L p u x - lessStiffPicardOp M N L p v x) =
      fun x ↦ -N * (∫ s in 0..L, greenK M L x s) * (∫ t in 0..L, (u t - v t)) := by
    ext x
    have hsub_int : (∫ t in 0..L, u t) - (∫ t in 0..L, v t) = ∫ t in 0..L, (u t - v t) :=
      (intervalIntegral.integral_sub (hu.intervalIntegrable_of_Icc hL.le)
        (hv.intervalIntegrable_of_Icc hL.le)).symm
    rw [lessStiffPicardOp_apply, lessStiffPicardOp_apply]
    linear_combination -N * (∫ s in 0..L, greenK M L x s) * hsub_int
  have hdiff_cont : ContinuousOn
      (fun x ↦ lessStiffPicardOp M N L p u x - lessStiffPicardOp M N L p v x) (Icc 0 L) := by
    rw [hdiff_eq]
    exact (continuousOn_const.mul hg_cont).mul continuousOn_const
  have hint_le : |∫ t in 0..L, (u t - v t)| ≤ L * supNormIcc L (fun x ↦ u x - v x) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun t ↦ u t - v t) (C := supNormIcc L (fun x ↦ u x - v x)) fun t ht ↦ by
        rw [uIoc_of_le hL.le] at ht
        simpa only [Real.norm_eq_abs] using
          abs_le_supNormIcc (u := fun x ↦ u x - v x) (hu.sub hv) (Ioc_subset_Icc_self ht)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hL, mul_comm] using h1
  refine (supNormIcc_le_iff hL.le hdiff_cont).mpr fun x hx ↦ ?_
  rw [congrFun hdiff_eq x]
  have hg_nn := integral_greenK_right_nonneg hM hL hx
  have hg_le : ∫ s in 0..L, greenK M L x s ≤ Gmax := integral_greenK_right_le_sSup hM hL hx
  have hG_pos : 0 < Gmax := sSup_integral_greenK_right_pos hM hL
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hg_nn]
  calc
    |N| * (∫ s in 0..L, greenK M L x s) * |∫ t in 0..L, (u t - v t)|
      ≤ |N| * Gmax * (L * supNormIcc L (fun z ↦ u z - v z)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg_le (abs_nonneg N)) hint_le (abs_nonneg _)
          (mul_nonneg (abs_nonneg N) hG_pos.le)
    _ = (|N| * L * Gmax) * supNormIcc L (fun z ↦ u z - v z) := by ring

/-- Upper bound `melanZeta M L ≤ L * sSup ((fun x ↦ ∫₀^L G(x, s) ds) '' Icc 0 L)`
comparing the double Green integral against the row-integral supremum (`0 < M`, `0 < L`). -/
theorem melanZeta_le_mul_sSup_greenK {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    melanZeta M L ≤ L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L) := by
  rw [← double_integral_greenK hM hL]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
    (f := fun x ↦ ∫ s in 0..L, greenK M L x s)
    (C := sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)) fun x hx ↦ by
      rw [uIoc_of_le hL.le] at hx
      have hxIcc := Ioc_subset_Icc_self hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_greenK_right_nonneg hM hL hxIcc)]
      exact integral_greenK_right_le_sSup hM hL hxIcc
  have hle : ∫ x in 0..L, ∫ s in 0..L, greenK M L x s ≤
      |∫ x in 0..L, ∫ s in 0..L, greenK M L x s| := le_abs_self _
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hL, mul_comm] using hle.trans h1

/-- Sharp contraction-factor and resolvent-denominator bounds under
`|N| < 1 / (L sup_{x ∈ [0, L]} ∫₀^L G(x, s) ds)` (`0 < M`, `0 < L`). -/
theorem lessStiff_contraction_factor_bounds_of_lt {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN : |N| < 1 / (L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L))) :
    let d := |N| * L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)
    0 ≤ d ∧ d < 1 ∧ |N * melanZeta M L| ≤ d ∧ 0 < 1 + N * melanZeta M L := by
  set Gmax : ℝ := sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)
  have hG : 0 < Gmax := sSup_integral_greenK_right_pos hM hL
  have hd0 : 0 ≤ |N| * L * Gmax := mul_nonneg (mul_nonneg (abs_nonneg N) hL.le) hG.le
  have hd1 : |N| * L * Gmax < 1 := by
    have hmul := (lt_div_iff₀ (mul_pos hL hG)).mp hN
    linarith
  have hzeta_pos : 0 < melanZeta M L := melanZeta_pos hM hL
  have hzeta_le : |N * melanZeta M L| ≤ |N| * L * Gmax := by
    rw [abs_mul, abs_of_pos hzeta_pos]
    calc
      |N| * melanZeta M L ≤ |N| * (L * Gmax) :=
        mul_le_mul_of_nonneg_left (melanZeta_le_mul_sSup_greenK hM hL) (abs_nonneg N)
      _ = |N| * L * Gmax := by ring
  have hden_pos : 0 < 1 + N * melanZeta M L := by
    have habs : |N * melanZeta M L| < 1 := lt_of_le_of_lt hzeta_le hd1
    linarith [(abs_lt.mp habs).1]
  exact ⟨hd0, hd1, hzeta_le, hden_pos⟩

/-- Contraction-factor and resolvent-denominator bounds under `|N| ≤ 1 / (L (L² / (8 M)))`
(`0 < M`, `0 < L`). -/
theorem lessStiff_contraction_factor_bounds {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN : |N| ≤ 1 / (L * (L ^ 2 / (8 * M)))) :
    let d := |N| * L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)
    0 ≤ d ∧ d < 1 ∧ |N * melanZeta M L| ≤ d ∧ 0 < 1 + N * melanZeta M L :=
  lessStiff_contraction_factor_bounds_of_lt hM hL
    (lt_of_le_of_lt hN (lessStiff_contraction_threshold_lt hM hL))

/-- Bundled Picard self-map on the Banach space `C(Icc 0 L, ℝ)` for `0 < M`, `0 < L`, and
`p ∈ L¹[0, L]`. -/
noncomputable def lessStiffPicardMap (M N L : ℝ) (hM : 0 < M) (hL : 0 < L)
    (p : ℝ → ℝ) (hp : IntegrableOn p (Icc 0 L))
    (u : C(Icc 0 L, ℝ)) : C(Icc 0 L, ℝ) where
  toFun x := lessStiffPicardOp M N L p (fun t ↦ u (projIcc 0 L hL.le t)) x.1
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_lessStiffPicardOp hM hL hp (fun t ↦ u (projIcc 0 L hL.le t)))

/-- Pointwise evaluation of `lessStiffPicardMap` on `x : Icc 0 L`. -/
@[simp, grind =]
theorem lessStiffPicardMap_apply (M N L : ℝ) (hM : 0 < M) (hL : 0 < L)
    (p : ℝ → ℝ) (hp : IntegrableOn p (Icc 0 L)) (u : C(Icc 0 L, ℝ)) (x : Icc 0 L) :
    lessStiffPicardMap M N L hM hL p hp u x =
      lessStiffPicardOp M N L p (fun t ↦ u (projIcc 0 L hL.le t)) x.1 := by
  rfl

private lemma norm_continuousMap_eq_supNormIcc {L : ℝ} (hL : 0 < L) (u : C(Icc 0 L, ℝ)) :
    ‖u‖ = supNormIcc L (fun t ↦ u (projIcc 0 L hL.le t)) := by
  let uExt : ℝ → ℝ := fun t ↦ u (projIcc 0 L hL.le t)
  have hu_cont : ContinuousOn uExt (Icc 0 L) :=
    (u.continuous.comp continuous_projIcc).continuousOn
  refine le_antisymm ?_ ?_
  · refine (u.norm_le (supNormIcc_nonneg hL.le hu_cont)).mpr fun x ↦ ?_
    have hproj : uExt x.1 = u x := by
      dsimp only [uExt]; rw [projIcc_of_mem hL.le x.2]
    rw [Real.norm_eq_abs, ← hproj]
    exact abs_le_supNormIcc hu_cont x.2
  · refine (supNormIcc_le_iff hL.le hu_cont).mpr fun x hx ↦ ?_
    have hproj : uExt x = u ⟨x, hx⟩ := by
      dsimp only [uExt]; rw [projIcc_of_mem hL.le hx]
    rw [hproj, ← Real.norm_eq_abs]
    exact u.norm_coe_le_norm ⟨x, hx⟩

/-- Banach contraction property `ContractingWith` of `lessStiffPicardMap` on `C(Icc 0 L, ℝ)`
under the sharp condition `|N| < 1 / (L sup_{x ∈ [0, L]} ∫₀^L G(x, s) ds)`
(`0 < M`, `0 < L`). -/
theorem contractingWith_lessStiffPicardMap_of_lt {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN : |N| < 1 / (L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)))
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    ContractingWith
      ⟨|N| * L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L),
        (lessStiff_contraction_factor_bounds_of_lt hM hL hN).1⟩
      (lessStiffPicardMap M N L hM hL p hp) := by
  obtain ⟨hd0, hd1, -, -⟩ := lessStiff_contraction_factor_bounds_of_lt hM hL hN
  refine ⟨Subtype.mk_lt_mk.mpr hd1, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  let uExt : ℝ → ℝ := fun t ↦ u (projIcc 0 L hL.le t)
  let vExt : ℝ → ℝ := fun t ↦ v (projIcc 0 L hL.le t)
  have hu_cont : ContinuousOn uExt (Icc 0 L) :=
    (u.continuous.comp continuous_projIcc).continuousOn
  have hv_cont : ContinuousOn vExt (Icc 0 L) :=
    (v.continuous.comp continuous_projIcc).continuousOn
  rw [dist_eq_norm, dist_eq_norm, norm_continuousMap_eq_supNormIcc hL,
    norm_continuousMap_eq_supNormIcc hL]
  have hcongr1 : supNormIcc L
      (fun t ↦ (lessStiffPicardMap M N L hM hL p hp u - lessStiffPicardMap M N L hM hL p hp v)
        (projIcc 0 L hL.le t)) =
      supNormIcc L
        (fun x ↦ lessStiffPicardOp M N L p uExt x - lessStiffPicardOp M N L p vExt x) :=
    supNormIcc_congr fun x hx ↦ by
      simp only [ContinuousMap.sub_apply, lessStiffPicardMap_apply, projIcc_of_mem hL.le hx, uExt,
        vExt]
  have hcongr2 : supNormIcc L (fun t ↦ (u - v) (projIcc 0 L hL.le t)) =
      supNormIcc L (fun x ↦ uExt x - vExt x) :=
    supNormIcc_congr fun _ _ ↦ rfl
  rw [hcongr1, hcongr2]
  exact supNormIcc_lessStiffPicardOp_sub_le hM hL p hu_cont hv_cont

/-- Banach contraction property `ContractingWith` of `lessStiffPicardMap` on `C(Icc 0 L, ℝ)`
under `|N| ≤ 1 / (L (L² / (8 M)))` (`0 < M`, `0 < L`). -/
theorem contractingWith_lessStiffPicardMap {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN : |N| ≤ 1 / (L * (L ^ 2 / (8 * M)))) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    ContractingWith
      ⟨|N| * L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L),
        (lessStiff_contraction_factor_bounds hM hL hN).1⟩
      (lessStiffPicardMap M N L hM hL p hp) :=
  contractingWith_lessStiffPicardMap_of_lt hM hL
    (lt_of_le_of_lt hN (lessStiff_contraction_threshold_lt hM hL)) hp

/-- Picard iterative sequence `y₀ = G p`, `y_{n + 1} = F y_n` for the linearized nonlocal Melan
boundary value problem. -/
noncomputable def lessStiffPicardSeq (M N L : ℝ) (p : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => greenKOp M L p
  | n + 1 => lessStiffPicardOp M N L p (lessStiffPicardSeq M N L p n)

/-- Initial step `lessStiffPicardSeq M N L p 0 = greenKOp M L p`. -/
@[simp, grind =]
theorem lessStiffPicardSeq_zero (M N L : ℝ) (p : ℝ → ℝ) :
    lessStiffPicardSeq M N L p 0 = greenKOp M L p := by
  rfl

/-- Recursive step `lessStiffPicardSeq M N L p (n + 1) = F (lessStiffPicardSeq M N L p n)`. -/
@[simp, grind =]
theorem lessStiffPicardSeq_succ (M N L : ℝ) (p : ℝ → ℝ) (n : ℕ) :
    lessStiffPicardSeq M N L p (n + 1) =
      lessStiffPicardOp M N L p (lessStiffPicardSeq M N L p n) := by
  rfl

private lemma lessStiffPicardSeq_eq_iterate (M N L : ℝ) (p : ℝ → ℝ) (n : ℕ) :
    lessStiffPicardSeq M N L p n = (lessStiffPicardOp M N L p)^[n] (greenKOp M L p) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [lessStiffPicardSeq_succ, ih, Function.iterate_succ_apply']

/-- Exact partial geometric-series representation of the Picard iterates `lessStiffPicardSeq` for
`0 < M`, `0 < L`, and `p ∈ L¹[0, L]`. -/
theorem lessStiffPicardSeq_eq_geom_sum {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) (n : ℕ) (x : ℝ) :
    lessStiffPicardSeq M N L p n x =
      greenKOp M L p x +
        (∫ s in 0..L, greenK M L x s) * (∫ u in 0..L, greenKOp M L p u) * N *
          ∑ i ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ i * N ^ (i - 1) *
              (∫ u in 0..L, ∫ s in 0..L, greenK M L u s) ^ (i - 1) := by
  set I0 : ℝ := ∫ u in 0..L, greenKOp M L p u
  set Z : ℝ := ∫ u in 0..L, ∫ s in 0..L, greenK M L u s
  have hy0_cont : ContinuousOn (greenKOp M L p) (Icc 0 L) :=
    (memW41Icc_iff.mp (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hp)).1).1.continuousOn
  have hg_cont : ContinuousOn (fun u ↦ ∫ s in 0..L, greenK M L u s) (Icc 0 L) :=
    continuousOn_integral_greenK_right hM hL
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    set Sk : ℝ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ i * N ^ (i - 1) * Z ^ (i - 1)
    have hint_k : ∫ t in 0..L, lessStiffPicardSeq M N L p k t = I0 * (1 + N * Z * Sk) := by
      have heq : EqOn (lessStiffPicardSeq M N L p k)
          (fun t ↦ greenKOp M L p t + (I0 * N * Sk) * ∫ s in 0..L, greenK M L t s)
          (uIcc 0 L) := fun t _ ↦ by
        dsimp only [I0, Z, Sk]
        rw [ih t]
        ring
      rw [intervalIntegral.integral_congr heq,
        intervalIntegral.integral_add (hy0_cont.intervalIntegrable_of_Icc hL.le)
          ((hg_cont.intervalIntegrable_of_Icc hL.le).const_mul (I0 * N * Sk)),
        intervalIntegral.integral_const_mul]
      dsimp only [I0, Z]
      ring
    have hsum_rec : ∑ i ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ i * N ^ (i - 1) * Z ^ (i - 1) =
        -1 - N * Z * Sk := by
      have h1 : Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 1 + 1) := rfl
      have h2 : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := rfl
      rw [h1, Finset.sum_Ico_eq_sum_range]
      dsimp only [Sk]
      rw [h2, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have hpull :
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (1 + (j + 1)) * N ^ (j + 1) * Z ^ (j + 1) =
            -(N * Z) * ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (1 + j) * N ^ j * Z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show 1 + (j + 1) = (1 + j) + 1 by ring, pow_succ, pow_succ, pow_succ]
        ring
      rw [hpull]
      ring
    rw [lessStiffPicardSeq_succ, lessStiffPicardOp_apply, hint_k]
    dsimp only [I0, Z] at hsum_rec ⊢
    rw [hsum_rec]
    ring

/-- Convergence of the alternating scalar geometric partial sum in the Picard expansion to
`-1 / (1 + N Z)` whenever `|N Z| < 1`. -/
theorem tendsto_lessStiff_picard_geom_sum {N Z : ℝ} (hNZ : |N * Z| < 1) :
    Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ i * N ^ (i - 1) * Z ^ (i - 1))
      atTop (𝓝 (-1 / (1 + N * Z))) := by
  have hr : |-N * Z| < 1 := by rwa [neg_mul, abs_neg]
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  have heq :
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ i * N ^ (i - 1) * Z ^ (i - 1)) =
        fun n : ℕ ↦ -(∑ k ∈ Finset.range n, (-N * Z) ^ k) := by
    ext n
    have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
    rw [hIcc, Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel_left, pow_add, pow_one, mul_pow]
    ring
  rw [heq, show -1 / (1 + N * Z) = -((1 - (-N * Z))⁻¹) by rw [neg_div, one_div]; ring]
  exact hgeom.neg

private lemma lessStiffPicardOp_analyticSol_eq {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hden : 1 + N * melanZeta M L ≠ 0) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (x : ℝ) :
    lessStiffPicardOp M N L p (lessStiffAnalyticSol M N L p) x =
      lessStiffAnalyticSol M N L p x := by
  rw [lessStiffPicardOp_apply, integral_lessStiffAnalyticSol hM hL hden hp,
    lessStiffAnalyticSol_apply, double_integral_greenK hM hL]
  ring

private lemma continuousOn_iterate_lessStiffPicardOp {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {p y₀ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) (hy₀ : ContinuousOn y₀ (Icc 0 L))
    (n : ℕ) :
    ContinuousOn ((lessStiffPicardOp M N L p)^[n] y₀) (Icc 0 L) := by
  induction n with
  | zero => exact hy₀
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact continuousOn_lessStiffPicardOp hM hL hp _

/-- Uniform convergence on `[0, L]` of the Picard iterates
`(lessStiffPicardOp M N L p)^[n] y₀` to `lessStiffAnalyticSol M N L p` from any continuous
initial profile `y₀` under `|N| < 1 / (L sup_{x ∈ [0, L]} ∫₀^L G(x, s) ds)`
(`0 < M`, `0 < L`). -/
theorem tendstoUniformlyOn_iterate_lessStiffPicardOp_of_lt {M N L : ℝ} (hM : 0 < M)
    (hL : 0 < L)
    (hN : |N| < 1 / (L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)))
    {p y₀ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) (hy₀ : ContinuousOn y₀ (Icc 0 L)) :
    TendstoUniformlyOn (fun n ↦ (lessStiffPicardOp M N L p)^[n] y₀)
      (lessStiffAnalyticSol M N L p) atTop (Icc 0 L) := by
  obtain ⟨hd0, hd1, -, hden_pos⟩ := lessStiff_contraction_factor_bounds_of_lt hM hL hN
  set d : ℝ := |N| * L * sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L)
  set yStar : ℝ → ℝ := lessStiffAnalyticSol M N L p
  have hyStar_cont : ContinuousOn yStar (Icc 0 L) :=
    (memW41Icc_iff.mp
      (inDomainDK_iff.mp (lessStiffAnalyticSol_inDomainDK hM hL hp)).1).1.continuousOn
  have hiter_cont : ∀ n, ContinuousOn ((lessStiffPicardOp M N L p)^[n] y₀) (Icc 0 L) :=
    continuousOn_iterate_lessStiffPicardOp hM hL hp hy₀
  rw [tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le hiter_cont hyStar_cont]
  have hbound : ∀ n : ℕ,
      supNormIcc L (fun x ↦ (lessStiffPicardOp M N L p)^[n] y₀ x - yStar x) ≤
        d ^ n * supNormIcc L (fun x ↦ y₀ x - yStar x) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have hstep : supNormIcc L
          (fun x ↦ (lessStiffPicardOp M N L p)^[k + 1] y₀ x - yStar x) =
          supNormIcc L (fun x ↦
            lessStiffPicardOp M N L p ((lessStiffPicardOp M N L p)^[k] y₀) x -
              lessStiffPicardOp M N L p yStar x) :=
        supNormIcc_congr fun x _ ↦ by
          rw [Function.iterate_succ_apply',
            lessStiffPicardOp_analyticSol_eq hM hL hden_pos.ne' hp x]
      rw [hstep, pow_succ', mul_assoc]
      exact (supNormIcc_lessStiffPicardOp_sub_le hM hL p (hiter_cont k) hyStar_cont).trans
        (mul_le_mul_of_nonneg_left ih hd0)
  have htend : Tendsto (fun n : ℕ ↦ d ^ n * supNormIcc L (fun x ↦ y₀ x - yStar x))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const
        (supNormIcc L (fun x ↦ y₀ x - yStar x))
  exact squeeze_zero
    (fun n ↦ supNormIcc_nonneg hL.le ((hiter_cont n).sub hyStar_cont)) hbound htend

/-- Uniform convergence on `[0, L]` of the Picard iterates
`(lessStiffPicardOp M N L p)^[n] y₀` to `lessStiffAnalyticSol M N L p` from any continuous
initial profile `y₀` under `|N| ≤ 1 / (L (L² / (8 M)))` (`0 < M`, `0 < L`). -/
theorem tendstoUniformlyOn_iterate_lessStiffPicardOp {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN : |N| ≤ 1 / (L * (L ^ 2 / (8 * M)))) {p y₀ : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hy₀ : ContinuousOn y₀ (Icc 0 L)) :
    TendstoUniformlyOn (fun n ↦ (lessStiffPicardOp M N L p)^[n] y₀)
      (lessStiffAnalyticSol M N L p) atTop (Icc 0 L) :=
  tendstoUniformlyOn_iterate_lessStiffPicardOp_of_lt hM hL
    (lt_of_le_of_lt hN (lessStiff_contraction_threshold_lt hM hL)) hp hy₀

/-- Uniform convergence on `[0, L]` of `lessStiffPicardSeq M N L p` to
`lessStiffAnalyticSol M N L p` under `|N| ≤ 1 / (L (L² / (8 M)))` (`0 < M`, `0 < L`,
`p ∈ L¹[0, L]`). -/
theorem tendstoUniformlyOn_lessStiffPicardSeq {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN : |N| ≤ 1 / (L * (L ^ 2 / (8 * M)))) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    TendstoUniformlyOn (lessStiffPicardSeq M N L p) (lessStiffAnalyticSol M N L p)
      atTop (Icc 0 L) := by
  have hy0_cont : ContinuousOn (greenKOp M L p) (Icc 0 L) :=
    (memW41Icc_iff.mp (inDomainDK_iff.mp (greenKOp_inDomainDK hM hL hp)).1).1.continuousOn
  have heq : lessStiffPicardSeq M N L p =
      fun n ↦ (lessStiffPicardOp M N L p)^[n] (greenKOp M L p) :=
    funext (lessStiffPicardSeq_eq_iterate M N L p)
  rw [heq]
  exact tendstoUniformlyOn_iterate_lessStiffPicardOp hM hL hN hp hy0_cont

/-- Existence and uniqueness on `[0, L]` of the strong Navier solution
`lessStiffAnalyticSol M N L p` for `0 < M`, `0 < L`, `|N| ≤ 1 / (L (L² / (8 M)))`, and
`p ∈ L¹[0, L]`. -/
theorem theorem_2_1_lessStiff_existsUnique {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN : |N| ≤ 1 / (L * (L ^ 2 / (8 * M)))) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    IsLessStiffSol M N L p (lessStiffAnalyticSol M N L p) ∧
      ∀ y, IsLessStiffSol M N L p y → EqOn y (lessStiffAnalyticSol M N L p) (Icc 0 L) := by
  have hden : 1 + N * melanZeta M L ≠ 0 :=
    (lessStiff_contraction_factor_bounds hM hL hN).2.2.2.ne'
  exact ⟨isLessStiffSol_lessStiffAnalyticSol hM hL hden hp,
    fun y hy ↦ eqOn_lessStiffAnalyticSol_of_isLessStiffSol hM hL hden hp hy⟩

end PicardContraction

/-! ### Section 2: Unconditional Solvability and Uniqueness for Positive `M, N > 0` -/

section PositiveCoupling

/-- Unconditional existence and uniqueness on `[0, L]` of the analytical solution
`lessStiffAnalyticSol M N L p` for all `0 < M`, `0 < N`, `0 < L`, and `p ∈ L¹[0, L]`. -/
theorem corollary_2_1_lessStiff_pos {M N L : ℝ} (hM : 0 < M) (hN : 0 < N) (hL : 0 < L)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    IsLessStiffSol M N L p (lessStiffAnalyticSol M N L p) ∧
      ∀ y, IsLessStiffSol M N L p y → EqOn y (lessStiffAnalyticSol M N L p) (Icc 0 L) := by
  have hzeta : 0 < melanZeta M L := melanZeta_pos hM hL
  have hden : 1 + N * melanZeta M L ≠ 0 := (by positivity : 0 < 1 + N * melanZeta M L).ne'
  exact ⟨isLessStiffSol_lessStiffAnalyticSol hM hL hden hp,
    fun y hy ↦ eqOn_lessStiffAnalyticSol_of_isLessStiffSol hM hL hden hp hy⟩

end PositiveCoupling

/-! ### Section 3: Asymmetric Benchmark on `[0, 1]` and Interior Maximizer Analysis -/

section Example21

/-- Transverse load `p(x) = 2.75 - 6 (x + (e - 1) / (e + 1))` for the asymmetric benchmark
boundary value problem on `[0, 1]` (`M = N = L = 1`). -/
noncomputable def example21Load (x : ℝ) : ℝ :=
  2.75 - 6 * (x + (Real.exp 1 - 1) / (Real.exp 1 + 1))

/-- Definitional unfolding of `example21Load`. -/
theorem example21Load_def :
    example21Load = fun x ↦ 2.75 - 6 * (x + (Real.exp 1 - 1) / (Real.exp 1 + 1)) := by
  rfl

/-- Pointwise evaluation of `example21Load`. -/
@[simp, grind =]
theorem example21Load_apply (x : ℝ) :
    example21Load x = 2.75 - 6 * (x + (Real.exp 1 - 1) / (Real.exp 1 + 1)) := by
  rfl

/-- Closed-form benchmark deflection `y(x) = 5 x - 6 sinh x / sinh 1 + x³` on `[0, 1]`. -/
noncomputable def example21Sol (x : ℝ) : ℝ :=
  5 * x - 6 * Real.sinh x / Real.sinh 1 + x ^ 3

/-- Definitional unfolding of `example21Sol`. -/
theorem example21Sol_def :
    example21Sol = fun x ↦ 5 * x - 6 * Real.sinh x / Real.sinh 1 + x ^ 3 := by
  rfl

/-- Pointwise evaluation of `example21Sol`. -/
@[simp, grind =]
theorem example21Sol_apply (x : ℝ) :
    example21Sol x = 5 * x - 6 * Real.sinh x / Real.sinh 1 + x ^ 3 := by
  rfl

/-- Strict negativity `example21Load x < 0` for all `x ∈ [0, 1]`. -/
theorem example21Load_neg : ∀ x ∈ Icc 0 1, example21Load x < 0 := by
  intro x hx
  rw [example21Load_apply]
  have hexp : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hden : 0 < Real.exp 1 + 1 := by positivity
  have h0 : 2.75 - 6 * ((Real.exp 1 - 1) / (Real.exp 1 + 1)) =
      (35 - 13 * Real.exp 1) / (4 * (Real.exp 1 + 1)) := by
    field_simp [hden.ne']; ring
  have hlt0 : 2.75 - 6 * ((Real.exp 1 - 1) / (Real.exp 1 + 1)) < 0 := by
    rw [h0]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith [hx.1]

/-- Nonpositivity `example21Load x ≤ 0` for all `x ∈ [0, 1]`. -/
theorem example21Load_nonpos : ∀ x ∈ Icc 0 1, example21Load x ≤ 0 :=
  fun x hx ↦ (example21Load_neg x hx).le

private lemma hasDerivAt_example21Sol (x : ℝ) :
    HasDerivAt example21Sol (5 - 6 * Real.cosh x / Real.sinh 1 + 3 * x ^ 2) x := by
  change HasDerivAt (fun t ↦ 5 * t - 6 * Real.sinh t / Real.sinh 1 + t ^ 3) _ x
  have hd1 : HasDerivAt (fun t : ℝ ↦ 5 * t) 5 x :=
    ((hasDerivAt_id' x).const_mul 5).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t ↦ 6 * Real.sinh t / Real.sinh 1)
      (6 * Real.cosh x / Real.sinh 1) x :=
    (((Real.hasDerivAt_sinh x).const_mul 6).div_const (Real.sinh 1)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x :=
    (hasDerivAt_pow 3 x).congr_deriv (by push_cast; ring)
  exact (hd1.sub hd2).add hd3

/-- Exact first derivative `y'(x) = 5 - 6 cosh x / sinh 1 + 3 x²` of `example21Sol`. -/
theorem deriv_example21Sol (x : ℝ) :
    deriv example21Sol x = 5 - 6 * Real.cosh x / Real.sinh 1 + 3 * x ^ 2 :=
  (hasDerivAt_example21Sol x).deriv

private lemma hasDerivAt_deriv_example21Sol (x : ℝ) :
    HasDerivAt (deriv example21Sol) (6 * (x - Real.sinh x / Real.sinh 1)) x := by
  rw [funext deriv_example21Sol]
  have hd2 : HasDerivAt (fun t ↦ 6 * Real.cosh t / Real.sinh 1)
      (6 * Real.sinh x / Real.sinh 1) x :=
    (((Real.hasDerivAt_cosh x).const_mul 6).div_const (Real.sinh 1)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul 3).congr_deriv (by push_cast; ring)
  exact (((hasDerivAt_const x (5 : ℝ)).sub hd2).add hd3).congr_deriv (by ring)

/-- Exact second derivative `y''(x) = 6 (x - sinh x / sinh 1)` of `example21Sol`. -/
theorem iteratedDeriv_two_example21Sol (x : ℝ) :
    iteratedDeriv 2 example21Sol x = 6 * (x - Real.sinh x / Real.sinh 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_example21Sol x).deriv

private lemma hasDerivAt_d2_example21Sol (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 example21Sol) (6 - 6 * Real.cosh x / Real.sinh 1) x := by
  rw [funext iteratedDeriv_two_example21Sol]
  have hd : HasDerivAt (fun t ↦ t - Real.sinh t / Real.sinh 1)
      (1 - Real.cosh x / Real.sinh 1) x :=
    (hasDerivAt_id' x).sub ((Real.hasDerivAt_sinh x).div_const (Real.sinh 1))
  exact (hd.const_mul 6).congr_deriv (by ring)

private lemma hasDerivAt_d3_example21Sol (x : ℝ) :
    HasDerivAt (iteratedDeriv 3 example21Sol) (-6 * Real.sinh x / Real.sinh 1) x := by
  have hd3 : iteratedDeriv 3 example21Sol = fun t ↦ 6 - 6 * Real.cosh t / Real.sinh 1 :=
    funext fun t ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      exact (hasDerivAt_d2_example21Sol t).deriv
  rw [hd3]
  have hd : HasDerivAt (fun t ↦ 6 * Real.cosh t / Real.sinh 1)
      (6 * Real.sinh x / Real.sinh 1) x :=
    (((Real.hasDerivAt_cosh x).const_mul 6).div_const (Real.sinh 1)).congr_deriv (by ring)
  exact ((hasDerivAt_const x (6 : ℝ)).sub hd).congr_deriv (by ring)

private lemma iteratedDeriv_four_example21Sol (x : ℝ) :
    iteratedDeriv 4 example21Sol x = -6 * Real.sinh x / Real.sinh 1 := by
  rw [iteratedDeriv_succ (n := 3)]
  exact (hasDerivAt_d3_example21Sol x).deriv

private lemma contDiff_example21Sol {n : ℕ} : ContDiff ℝ n example21Sol := by
  rw [example21Sol_def]
  exact (((contDiff_const.mul contDiff_id).sub
    ((contDiff_const.mul Real.contDiff_sinh).div_const (Real.sinh 1))).add (contDiff_id.pow 3))

private lemma integral_example21Sol :
    ∫ t in (0 : ℝ)..1, example21Sol t = 2.75 - 6 * ((Real.exp 1 - 1) / (Real.exp 1 + 1)) := by
  let F : ℝ → ℝ := fun t ↦ 5 / 2 * t ^ 2 - 6 * Real.cosh t / Real.sinh 1 + 1 / 4 * t ^ 4
  have hF : ∀ t, HasDerivAt F (example21Sol t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 5 / 2 * s ^ 2) (5 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (5 / 2 : ℝ)).congr_deriv (by push_cast; ring)
    have hd2 : HasDerivAt (fun s ↦ 6 * Real.cosh s / Real.sinh 1)
        (6 * Real.sinh t / Real.sinh 1) t :=
      (((Real.hasDerivAt_cosh t).const_mul 6).div_const (Real.sinh 1)).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ 1 / 4 * s ^ 4) (t ^ 3) t :=
      ((hasDerivAt_pow 4 t).const_mul (1 / 4 : ℝ)).congr_deriv (by push_cast; ring)
    exact ((hd1.sub hd2).add hd3).congr_deriv (by rw [example21Sol_apply])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    (contDiff_example21Sol (n := 0).continuous.intervalIntegrable 0 1)]
  dsimp only [F]
  have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_add : Real.exp 1 + 1 ≠ 0 := (by positivity : 0 < Real.exp 1 + 1).ne'
  have hratio : (Real.cosh 1 - 1) / Real.sinh 1 = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [div_eq_div_iff hsh1 hexp_add, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp [hexp_pos.ne']
    ring
  rw [Real.cosh_zero]
  have hsub : 5 / 2 * 1 ^ 2 - 6 * Real.cosh 1 / Real.sinh 1 + 1 / 4 * 1 ^ 4 -
      (5 / 2 * 0 ^ 2 - 6 * 1 / Real.sinh 1 + 1 / 4 * 0 ^ 4) =
      2.75 - 6 * ((Real.cosh 1 - 1) / Real.sinh 1) := by ring
  rw [hsub, hratio]

/-- `example21Sol` is a strong `W^{4,1}[0, 1]` Navier solution of the linearized Melan problem
with `M = N = L = 1` and load `example21Load`. -/
theorem isLessStiffSol_example21Sol : IsLessStiffSol 1 1 1 example21Load example21Sol := by
  have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hw41 : MemW41Icc 1 example21Sol :=
    MemW41Icc.of_contDiffOn zero_le_one (contDiff_example21Sol (n := 4)).contDiffOn
  have hd2_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 example21Sol (Icc 0 1) x =
        6 * (x - Real.sinh x / Real.sinh 1) := fun x hx ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff zero_lt_one contDiff_example21Sol hx,
      iteratedDeriv_two_example21Sol]
  have hd4_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 4 example21Sol (Icc 0 1) x =
        -6 * Real.sinh x / Real.sinh 1 := fun x hx ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff zero_lt_one contDiff_example21Sol hx,
      iteratedDeriv_four_example21Sol]
  have hbc : IsNavierBC 1 example21Sol := by
    rw [isNavierBC_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [example21Sol_apply]
    · rw [example21Sol_apply, mul_div_cancel_right₀ 6 hsh1]; norm_num
    · rw [hd2_eq 0 (left_mem_Icc.mpr zero_le_one)]; simp
    · rw [hd2_eq 1 (right_mem_Icc.mpr zero_le_one), div_self hsh1]; norm_num
  refine isLessStiffSol_iff.mpr ⟨inDomainDK_iff.mpr ⟨hw41, hbc⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  rw [opG_apply, hd4_eq x hxIcc, hd2_eq x hxIcc, integral_example21Sol, example21Load_apply]
  ring

/-- On `[0, 1]`, the analytical solution operator `lessStiffAnalyticSol 1 1 1 example21Load`
coincides pointwise with `example21Sol`. -/
theorem eqOn_lessStiffAnalyticSol_example21 :
    EqOn (lessStiffAnalyticSol 1 1 1 example21Load) example21Sol (Icc 0 1) := by
  have hp : IntegrableOn example21Load (Icc 0 1) := by
    rw [example21Load_def]
    exact (continuous_const.sub
      (continuous_const.mul (continuous_id.add continuous_const))).continuousOn.integrableOn_Icc
  exact ((corollary_2_1_lessStiff_pos zero_lt_one zero_lt_one zero_lt_one hp).2
    example21Sol isLessStiffSol_example21Sol).symm

private lemma neg_of_strictMonoOn_deriv_zero_endpoints {f : ℝ → ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hmono : StrictMonoOn (deriv f) (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    f x < 0 := by
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_deriv_eq_slope f hx.1
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableWithinAt)
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_deriv_eq_slope f hx.2
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableWithinAt)
  have hc₁_mem : c₁ ∈ Icc 0 1 := ⟨hc₁.1.le, hc₁.2.le.trans hx.2.le⟩
  have hc₂_mem : c₂ ∈ Icc 0 1 := ⟨hx.1.le.trans hc₂.1.le, hc₂.2.le⟩
  have hlt : deriv f c₁ < deriv f c₂ := hmono hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1)
  rw [hmv₁, hmv₂, hf0, hf1, sub_zero, sub_zero, zero_sub] at hlt
  have hmul : (1 - x) * f x < -(x * f x) := by
    have h1 := (div_lt_div_iff₀ hx.1 (sub_pos.mpr hx.2)).mp hlt
    linarith
  linarith

private lemma sinh_lt_mul_sinh_one {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Real.sinh x < x * Real.sinh 1 := by
  let g : ℝ → ℝ := fun t ↦ Real.sinh t - t * Real.sinh 1
  have hg_deriv : ∀ t, HasDerivAt g (Real.cosh t - Real.sinh 1) t := fun t ↦
    (Real.hasDerivAt_sinh t).sub (((hasDerivAt_id' t).mul_const (Real.sinh 1)).congr_deriv
      (by ring))
  have hg_mono : StrictMonoOn (deriv g) (Icc 0 1) := by
    rw [funext fun t ↦ (hg_deriv t).deriv]
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t _ ↦ (Real.continuous_cosh.sub continuous_const).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((Real.hasDerivAt_cosh t).sub_const (Real.sinh 1)).hasDerivWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht).1
    exact Real.sinh_pos_iff.mpr ht0
  have hneg := neg_of_strictMonoOn_deriv_zero_endpoints
    (fun t ↦ (hg_deriv t).differentiableAt) (by simp [g]) (by simp [g]) hg_mono hx
  dsimp only [g] at hneg
  linarith

/-- `deriv example21Sol` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_deriv_example21Sol : StrictMonoOn (deriv example21Sol) (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t _ ↦ (hasDerivAt_deriv_example21Sol t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_deriv_example21Sol t).hasDerivWithinAt) fun t ht ↦ ?_
  have htIoo : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
  have hsh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hdiv : Real.sinh t / Real.sinh 1 < t :=
    (div_lt_iff₀ hsh1).mpr (sinh_lt_mul_sinh_one htIoo)
  linarith

/-- Strict interior negativity `example21Sol x < 0` for all `x ∈ (0, 1)`. -/
theorem example21Sol_neg : ∀ x ∈ Ioo 0 1, example21Sol x < 0 := by
  intro x hx
  have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  refine neg_of_strictMonoOn_deriv_zero_endpoints
    (fun t ↦ (hasDerivAt_example21Sol t).differentiableAt)
    (by simp [example21Sol_apply])
    (by rw [example21Sol_apply, mul_div_cancel_right₀ 6 hsh1]; norm_num)
    strictMonoOn_deriv_example21Sol hx

/-- Nonpositivity `example21Sol x ≤ 0` for all `x ∈ [0, 1]`. -/
theorem example21Sol_nonpos : ∀ x ∈ Icc 0 1, example21Sol x ≤ 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [example21Sol_apply]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
      rw [example21Sol_apply, mul_div_cancel_right₀ 6 hsh1]; norm_num
    · exact (example21Sol_neg x ⟨hx0, hx1⟩).le

private lemma nonneg_of_hasDerivAt_nonneg_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hnn : ∀ s ≥ 0, 0 ≤ f' s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).hasDerivWithinAt)
      fun s hs ↦ hnn s (le_of_lt (by simpa [interior_Ici] using hs))
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  rwa [hf0] at hle

private lemma cosh_ge_quartic {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 + t ^ 4 / 24 ≤ Real.cosh t := by
  have hcosh2 : ∀ s ≥ (0 : ℝ), 0 ≤ Real.cosh s - (1 + s ^ 2 / 2) := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg_Ici (fun r ↦ Real.cosh r - (1 + r ^ 2 / 2))
      (fun r ↦ Real.sinh r - r) (by norm_num [Real.cosh_zero])
      (fun r ↦ ((Real.hasDerivAt_cosh r).sub
        ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_pow 2 r).div_const 2))).congr_deriv
        (by push_cast; ring))
      (fun r hr ↦ by linarith [Real.self_le_sinh_iff.mpr hr]) hs
  have hsinh3 : ∀ s ≥ (0 : ℝ), 0 ≤ Real.sinh s - (s + s ^ 3 / 6) := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg_Ici (fun r ↦ Real.sinh r - (r + r ^ 3 / 6))
      (fun r ↦ Real.cosh r - (1 + r ^ 2 / 2)) (by norm_num [Real.sinh_zero])
      (fun r ↦ ((Real.hasDerivAt_sinh r).sub
        ((hasDerivAt_id' r).add ((hasDerivAt_pow 3 r).div_const 6))).congr_deriv
        (by push_cast; ring))
      hcosh2 hs
  have hcosh4 := nonneg_of_hasDerivAt_nonneg_Ici
    (fun r ↦ Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24))
    (fun r ↦ Real.sinh r - (r + r ^ 3 / 6)) (by norm_num [Real.cosh_zero])
    (fun r ↦ ((Real.hasDerivAt_cosh r).sub
      (((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_pow 2 r).div_const 2)).add
        ((hasDerivAt_pow 4 r).div_const 24))).congr_deriv (by push_cast; ring))
    hsinh3 ht
  linarith

private lemma deriv_example21Sol_thirteen_twentyfifths_neg :
    deriv example21Sol (13 / 25) < 0 := by
  rw [deriv_example21Sol]
  have hsh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hsh1_ub : Real.sinh 1 < (2.7182818286 - 0.36787944116) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  have hcosh_lb := cosh_ge_quartic (t := (13 / 25 : ℝ)) (by norm_num)
  have hdiv : (5 + 3 * (13 / 25 : ℝ) ^ 2) * Real.sinh 1 < 6 * Real.cosh (13 / 25) := by
    nlinarith
  have hlt := (lt_div_iff₀ hsh1_pos).mpr hdiv
  linarith

/-- Strict negativity `deriv example21Sol (1 / 2) < 0` at the midpoint `x = 1 / 2`, refuting the
claim that `|example21Sol|` attains its maximum at `x = 1 / 2`. -/
theorem deriv_example21Sol_half_neg : deriv example21Sol (1 / 2) < 0 :=
  lt_trans
    (strictMonoOn_deriv_example21Sol (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 13 / 25))
    deriv_example21Sol_thirteen_twentyfifths_neg

/-- Explicit rational counterexample witness
`|example21Sol (1 / 2)| < |example21Sol (13 / 25)|` on `(0, 1)`. -/
theorem example21Sol_midpoint_lt_point :
    |example21Sol (1 / 2)| < |example21Sol (13 / 25)| := by
  have hanti : StrictAntiOn example21Sol (Icc (1 / 2) (13 / 25)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (1 / 2) (13 / 25))
      (fun t _ ↦ (hasDerivAt_example21Sol t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_example21Sol t).hasDerivWithinAt) fun t ht ↦ by
        have htIoo : t ∈ Ioo (1 / 2 : ℝ) (13 / 25) := by rwa [interior_Icc] at ht
        have hlt := strictMonoOn_deriv_example21Sol
          ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩ (by norm_num) htIoo.2
        rw [deriv_example21Sol] at hlt
        exact lt_trans hlt deriv_example21Sol_thirteen_twentyfifths_neg
  have hval_lt : example21Sol (13 / 25) < example21Sol (1 / 2) :=
    hanti (by norm_num) (by norm_num) (by norm_num)
  have hneg_half : example21Sol (1 / 2) < 0 := example21Sol_neg (1 / 2) (by norm_num)
  have hneg_pt : example21Sol (13 / 25) < 0 := example21Sol_neg (13 / 25) (by norm_num)
  rw [abs_of_neg hneg_half, abs_of_neg hneg_pt]
  linarith

/-- Strict midpoint suboptimality `|example21Sol (1 / 2)| < supNormIcc 1 example21Sol`. -/
theorem example21Sol_midpoint_lt_supNorm :
    |example21Sol (1 / 2)| < supNormIcc 1 example21Sol :=
  lt_of_lt_of_le example21Sol_midpoint_lt_point
    (abs_le_supNormIcc (contDiff_example21Sol (n := 0)).continuous.continuousOn (by norm_num))

/-- Eight-decimal verification `|(|example21Sol (1 / 2)| - 0.03545665)| < 10⁻⁸` of the
midpoint deflection magnitude reported in the source text. -/
theorem abs_example21Sol_half_approx :
    |(|example21Sol (1 / 2)| - 0.03545665)| < 1e-8 := by
  have hneg : example21Sol (1 / 2) < 0 := example21Sol_neg (1 / 2) (by norm_num)
  have hsh_half : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
  have hch_half : 0 < Real.cosh (1 / 2) := Real.cosh_pos (1 / 2)
  have hsh1_eq : Real.sinh 1 = 2 * Real.sinh (1 / 2) * Real.cosh (1 / 2) := by
    conv_lhs => rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num]
    exact Real.sinh_two_mul (1 / 2)
  have hval : |example21Sol (1 / 2)| = 3 / Real.cosh (1 / 2) - 21 / 8 := by
    rw [abs_of_neg hneg, example21Sol_apply, hsh1_eq]
    field_simp [hsh_half.ne', hch_half.ne']
    ring
  have hch_sq : Real.cosh (1 / 2) ^ 2 = (Real.exp 1 + Real.exp (-1) + 2) / 4 := by
    have h2 : Real.cosh 1 = 2 * Real.cosh (1 / 2) ^ 2 - 1 := by
      have hc2 : Real.cosh 1 = Real.cosh (1 / 2) ^ 2 + Real.sinh (1 / 2) ^ 2 := by
        conv_lhs => rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num]
        exact Real.cosh_two_mul (1 / 2)
      rw [hc2]
      linear_combination -(Real.cosh_sq_sub_sinh_sq (1 / 2))
    rw [Real.cosh_eq] at h2
    linarith
  have hsq_lo : (1.127625965 : ℝ) ^ 2 < Real.cosh (1 / 2) ^ 2 := by
    rw [hch_sq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]
  have hsq_hi : Real.cosh (1 / 2) ^ 2 < (1.127625966 : ℝ) ^ 2 := by
    rw [hch_sq]; linarith [Real.exp_one_lt_d9, Real.exp_neg_one_lt_d9]
  have hch_lo : 1.127625965 < Real.cosh (1 / 2) := by nlinarith [hch_half]
  have hch_hi : Real.cosh (1 / 2) < 1.127625966 := by nlinarith [hch_half]
  have hdiv_lo : 3 / 1.127625966 < 3 / Real.cosh (1 / 2) :=
    div_lt_div_of_pos_left (by norm_num) hch_half hch_hi
  have hdiv_hi : 3 / Real.cosh (1 / 2) < 3 / 1.127625965 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hch_lo
  rw [hval, abs_lt]
  constructor <;> linarith

private lemma deriv_example21Sol_one_pos : 0 < deriv example21Sol 1 := by
  rw [deriv_example21Sol]
  have hsh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hdiff : 6 * Real.cosh 1 < 8 * Real.sinh 1 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
  have hlt : 6 * Real.cosh 1 / Real.sinh 1 < 8 := (div_lt_iff₀ hsh1_pos).mpr hdiff
  linarith

/-- Sharp interior maximizer characterization for `example21Sol`: there exists a unique critical
point `x₀ ∈ (1 / 2, 1)` where `deriv example21Sol x₀ = 0` and
`|example21Sol x₀| = supNormIcc 1 example21Sol`. -/
theorem example21Sol_existsUnique_maximizer :
    ∃! x₀ : ℝ, x₀ ∈ Ioo (1 / 2) 1 ∧ deriv example21Sol x₀ = 0 ∧
      |example21Sol x₀| = supNormIcc 1 example21Sol := by
  have hd_cont : ContinuousOn (deriv example21Sol) (Icc (1 / 2) 1) := by
    rw [funext deriv_example21Sol]
    exact ((continuous_const.sub
      ((continuous_const.mul Real.continuous_cosh).div_const _)).add
      (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (deriv example21Sol (1 / 2)) (deriv example21Sol 1) :=
    ⟨deriv_example21Sol_half_neg.le, deriv_example21Sol_one_pos.le⟩
  obtain ⟨x₀, hx₀Icc, hx₀_zero⟩ := intermediate_value_Icc (by norm_num) hd_cont h0_mem
  have hx₀_gt : 1 / 2 < x₀ := lt_of_le_of_ne hx₀Icc.1 fun h ↦ by
    rw [← h] at hx₀_zero; exact deriv_example21Sol_half_neg.ne hx₀_zero
  have hx₀_lt : x₀ < 1 := lt_of_le_of_ne hx₀Icc.2 fun h ↦ by
    rw [h] at hx₀_zero; exact deriv_example21Sol_one_pos.ne' hx₀_zero
  have hx₀Ioo : x₀ ∈ Ioo (1 / 2) 1 := ⟨hx₀_gt, hx₀_lt⟩
  have hx₀01 : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hx₀_lt.le⟩
  have hanti : AntitoneOn example21Sol (Icc 0 x₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x₀)
      (fun t _ ↦ (hasDerivAt_example21Sol t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_example21Sol t).hasDerivWithinAt) fun t ht ↦ by
        have ht0 : t ∈ Ioo 0 x₀ := by rwa [interior_Icc] at ht
        have hlt :=
          strictMonoOn_deriv_example21Sol ⟨ht0.1.le, ht0.2.le.trans hx₀01.2⟩ hx₀01 ht0.2
        rw [deriv_example21Sol, hx₀_zero] at hlt
        linarith
  have hmono : MonotoneOn example21Sol (Icc x₀ 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x₀ 1)
      (fun t _ ↦ (hasDerivAt_example21Sol t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_example21Sol t).hasDerivWithinAt) fun t ht ↦ by
        have ht0 : t ∈ Ioo x₀ 1 := by rwa [interior_Icc] at ht
        have hlt :=
          strictMonoOn_deriv_example21Sol hx₀01 ⟨hx₀01.1.trans ht0.1.le, ht0.2.le⟩ ht0.1
        rw [hx₀_zero, deriv_example21Sol] at hlt
        linarith
  have hy_cont : ContinuousOn example21Sol (Icc 0 1) :=
    (contDiff_example21Sol (n := 0)).continuous.continuousOn
  have hsup : |example21Sol x₀| = supNormIcc 1 example21Sol := by
    refine le_antisymm (abs_le_supNormIcc hy_cont hx₀01)
      ((supNormIcc_le_iff zero_le_one hy_cont).mpr fun x hx ↦ ?_)
    have hx_le0 : example21Sol x ≤ 0 := example21Sol_nonpos x hx
    have hx₀_le0 : example21Sol x₀ ≤ 0 := example21Sol_nonpos x₀ hx₀01
    have hmin : example21Sol x₀ ≤ example21Sol x := by
      rcases le_total x x₀ with hle | hge
      · exact hanti ⟨hx.1, hle⟩ ⟨hx₀01.1, le_rfl⟩ hle
      · exact hmono ⟨le_rfl, hx₀01.2⟩ ⟨hge, hx.2⟩ hge
    rw [abs_of_nonpos hx_le0, abs_of_nonpos hx₀_le0]
    linarith
  refine ⟨x₀, ⟨hx₀Ioo, hx₀_zero, hsup⟩, ?_⟩
  intro x₁ ⟨hx₁Ioo, hx₁_zero, _⟩
  have hx₁01 : x₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₁Ioo.1], hx₁Ioo.2.le⟩
  exact strictMonoOn_deriv_example21Sol.injOn hx₁01 hx₀01 (hx₁_zero.trans hx₀_zero.symm)

end Example21

/-! ### Section 4: Uniform-Load Benchmark on `[0, 2]` and Midpoint Maximum Deflection -/

section Example22

/-- Constant transverse load `p(x) = -5` for the uniform-load benchmark boundary value problem on
`[0, 2]` (`M = N = 1`, `L = 2`). -/
def example22Load : ℝ → ℝ := fun _ ↦ -5

/-- Definitional unfolding of `example22Load`. -/
theorem example22Load_def : example22Load = fun _ ↦ (-5 : ℝ) := by
  rfl

/-- Pointwise evaluation of `example22Load`. -/
@[simp, grind =]
theorem example22Load_apply (x : ℝ) : example22Load x = -5 := by
  rfl

/-- Closed-form benchmark deflection
`y(x) = -(15 sinh 2) / (6 (cosh 2 - 1) - sinh 2) *`
`((2 x - x²) / 2 + (sinh x + sinh(2 - x) - sinh 2) / sinh 2)` on `[0, 2]`. -/
noncomputable def example22Sol (x : ℝ) : ℝ :=
  -(15 * Real.sinh 2) / (6 * (Real.cosh 2 - 1) - Real.sinh 2) *
    ((2 * x - x ^ 2) / 2 + (Real.sinh x + Real.sinh (2 - x) - Real.sinh 2) / Real.sinh 2)

/-- Definitional unfolding of `example22Sol`. -/
theorem example22Sol_def :
    example22Sol = fun x ↦
      -(15 * Real.sinh 2) / (6 * (Real.cosh 2 - 1) - Real.sinh 2) *
        ((2 * x - x ^ 2) / 2 +
          (Real.sinh x + Real.sinh (2 - x) - Real.sinh 2) / Real.sinh 2) := by
  rfl

/-- Pointwise evaluation of `example22Sol`. -/
@[simp, grind =]
theorem example22Sol_apply (x : ℝ) :
    example22Sol x =
      -(15 * Real.sinh 2) / (6 * (Real.cosh 2 - 1) - Real.sinh 2) *
        ((2 * x - x ^ 2) / 2 +
          (Real.sinh x + Real.sinh (2 - x) - Real.sinh 2) / Real.sinh 2) := by
  rfl

private lemma one_add_melanZeta_one_two :
    1 + 1 * melanZeta 1 2 = (6 * (Real.cosh 2 - 1) - Real.sinh 2) / (3 * Real.sinh 2) := by
  have hsh2 : Real.sinh 2 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_two).ne'
  rw [melanZeta_def, Real.sqrt_one]
  simp only [one_mul, one_pow]
  field_simp [hsh2]
  ring

private lemma example22_denom_pos : 0 < 6 * (Real.cosh 2 - 1) - Real.sinh 2 := by
  have h1 : 0 < 1 + 1 * melanZeta 1 2 := by
    have hz := melanZeta_pos zero_lt_one zero_lt_two
    linarith
  have hsh2 : 0 < 3 * Real.sinh 2 := mul_pos zero_lt_three (Real.sinh_pos_iff.mpr zero_lt_two)
  rw [one_add_melanZeta_one_two, div_pos_iff_of_pos_right hsh2] at h1
  exact h1

/-- Pointwise representation of `example22Sol` on `[0, 2]` as a negative multiple of the Green row
integral `∫₀² G(x, s) ds`. -/
private lemma example22Sol_eq_const_mul_greenK {x : ℝ} (hx : x ∈ Icc 0 2) :
    example22Sol x = (-5 / (1 + 1 * melanZeta 1 2)) * ∫ s in 0..2, greenK 1 2 x s := by
  have hsh2 : Real.sinh 2 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_two).ne'
  have hden : 6 * (Real.cosh 2 - 1) - Real.sinh 2 ≠ 0 := example22_denom_pos.ne'
  rw [integral_greenK_right zero_lt_one zero_lt_two hx, melanTheta_def, Real.sqrt_one,
    one_add_melanZeta_one_two, example22Sol_apply]
  simp only [one_mul, one_pow]
  field_simp [hsh2, hden]
  ring

/-- On `[0, 2]`, the analytical solution operator `lessStiffAnalyticSol 1 1 2 example22Load`
coincides pointwise with `example22Sol`. -/
theorem eqOn_lessStiffAnalyticSol_example22 :
    EqOn (lessStiffAnalyticSol 1 1 2 example22Load) example22Sol (Icc 0 2) := by
  have hden : 1 + 1 * melanZeta 1 2 ≠ 0 := by
    have hz := melanZeta_pos zero_lt_one zero_lt_two
    linarith
  intro x hx
  rw [example22Load_def, lessStiffAnalyticSol_const zero_lt_one zero_lt_two hden (-5) x,
    example22Sol_eq_const_mul_greenK hx]

/-- `example22Sol` is a strong `W^{4,1}[0, 2]` Navier solution of the linearized Melan problem
with `M = N = 1`, `L = 2`, and constant load `example22Load`. -/
theorem isLessStiffSol_example22Sol : IsLessStiffSol 1 1 2 example22Load example22Sol := by
  have hp : IntegrableOn example22Load (Icc 0 2) := by
    rw [example22Load_def]
    exact continuousOn_const.integrableOn_Icc
  exact (corollary_2_1_lessStiff_pos zero_lt_one zero_lt_one zero_lt_two hp).1.congr zero_lt_two
    eqOn_lessStiffAnalyticSol_example22

/-- Strict interior negativity `example22Sol x < 0` for all `x ∈ (0, 2)`. -/
theorem example22Sol_neg : ∀ x ∈ Ioo 0 2, example22Sol x < 0 := by
  intro x hx
  rw [example22Sol_eq_const_mul_greenK (Ioo_subset_Icc_self hx)]
  have hden_pos : 0 < 1 + 1 * melanZeta 1 2 := by
    have hz := melanZeta_pos zero_lt_one zero_lt_two
    linarith
  have hcoef_neg : -5 / (1 + 1 * melanZeta 1 2) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hden_pos
  have hg_cont : ContinuousOn (greenK 1 2 x) (Icc 0 2) :=
    ((continuous_uncurry_greenK 1 2).comp (Continuous.prodMk_right x)).continuousOn
  have hg_pos : 0 < ∫ s in (0 : ℝ)..2, greenK 1 2 x s := by
    rw [intervalIntegral.integral_of_le zero_le_two]
    have hpos_one : 0 < greenK 1 2 x 1 := greenK_pos zero_lt_one zero_lt_two hx (by norm_num)
    exact ( setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        greenK_nonneg zero_lt_one zero_lt_two (Ioo_subset_Icc_self hx) (Ioc_subset_Icc_self hs))
      (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ).mpr <| by
        have hopen : IsOpen {s : ℝ | 0 < greenK 1 2 x s} :=
          isOpen_lt continuous_const
            ((continuous_uncurry_greenK 1 2).comp (Continuous.prodMk_right x))
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 hpos_one
        set δ := min (ε / 2) (1 / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
        have hsub : Ioo (1 - δ) (1 + δ) ⊆ Function.support (greenK 1 2 x) ∩ Ioc 0 2 := by
          intro s hs
          refine ⟨ne_of_gt (hball ?_), ⟨by linarith [hs.1, min_le_right (ε / 2) (1 / 2)],
            by linarith [hs.2, min_le_right (ε / 2) (1 / 2)]⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hδε : δ ≤ ε / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2]
        exact lt_of_lt_of_le
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
          (measure_mono hsub)
  exact mul_neg_of_neg_of_pos hcoef_neg hg_pos

/-- Nonpositivity `example22Sol x ≤ 0` for all `x ∈ [0, 2]`. -/
theorem example22Sol_nonpos : ∀ x ∈ Icc 0 2, example22Sol x ≤ 0 := by
  intro x hx
  rw [example22Sol_eq_const_mul_greenK hx]
  have hden_pos : 0 < 1 + 1 * melanZeta 1 2 := by
    have hz := melanZeta_pos zero_lt_one zero_lt_two
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le)
    (integral_greenK_right_nonneg zero_lt_one zero_lt_two hx)

private lemma continuousOn_example22Sol : ContinuousOn example22Sol (Icc 0 2) := by
  rw [example22Sol_def]
  exact (continuous_const.mul
    ((((continuous_const.mul continuous_id).sub (continuous_id.pow 2)).div_const 2).add
      (((Real.continuous_sinh.add
        (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).sub
        continuous_const).div_const _))).continuousOn

/-- Exact midpoint maximum deflection `supNormIcc 2 example22Sol = |example22Sol 1|`
on `[0, 2]`. -/
theorem example22Sol_max_at_one : supNormIcc 2 example22Sol = |example22Sol 1| := by
  have h1_mem : (1 : ℝ) ∈ Icc 0 2 := by norm_num
  refine le_antisymm
    ((supNormIcc_le_iff zero_le_two continuousOn_example22Sol).mpr fun x hx ↦ ?_)
    (abs_le_supNormIcc continuousOn_example22Sol h1_mem)
  have hden_pos : 0 < 1 + 1 * melanZeta 1 2 := by
    have hz := melanZeta_pos zero_lt_one zero_lt_two
    linarith
  have hC : 0 < 5 / (1 + 1 * melanZeta 1 2) := div_pos (by norm_num) hden_pos
  have habs : ∀ z ∈ Icc (0 : ℝ) 2,
      |example22Sol z| =
        5 / (1 + 1 * melanZeta 1 2) * ∫ s in 0..2, greenK 1 2 z s := fun z hz ↦ by
    rw [abs_of_nonpos (example22Sol_nonpos z hz), example22Sol_eq_const_mul_greenK hz]
    ring
  rw [habs x hx, habs 1 h1_mem]
  have hmid := integral_greenK_right_le_mid zero_lt_one zero_lt_two hx
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hmid
  exact mul_le_mul_of_nonneg_left hmid hC.le

/-- Four-decimal verification `|(|example22Sol 1| - 0.6222)| < 10⁻⁴` of the midpoint
deflection magnitude reported in the source text. -/
theorem abs_example22Sol_one_approx : |(|example22Sol 1| - 0.6222)| < 1e-4 := by
  have h1_mem : (1 : ℝ) ∈ Icc 0 2 := by norm_num
  have hnonpos : example22Sol 1 ≤ 0 := example22Sol_nonpos 1 h1_mem
  have hsh2 : Real.sinh 2 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_two).ne'
  have hden_pos : 0 < 6 * (Real.cosh 2 - 1) - Real.sinh 2 := example22_denom_pos
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
  have hexpm2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]; ring
  have hval : |example22Sol 1| =
      15 * (2 * Real.sinh 1 - Real.sinh 2 / 2) / (6 * (Real.cosh 2 - 1) - Real.sinh 2) := by
    rw [abs_of_nonpos hnonpos, example22Sol_apply, show (2 : ℝ) - 1 = 1 by norm_num]
    field_simp [hsh2, hden_pos.ne']
    ring
  have hsh1_lo : (2.7182818283 - 0.3678794412) / 2 < Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
  have hsh1_hi : Real.sinh 1 < (2.7182818286 - 0.36787944116) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  have hsh2_lo : (2.7182818283 ^ 2 - 0.3678794412 ^ 2) / 2 < Real.sinh 2 := by
    rw [Real.sinh_eq, hexp2, hexpm2]
    nlinarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9, Real.exp_pos (-1)]
  have hsh2_hi : Real.sinh 2 < (2.7182818286 ^ 2 - 0.36787944116 ^ 2) / 2 := by
    rw [Real.sinh_eq, hexp2, hexpm2]
    nlinarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9, Real.exp_pos 1]
  have hch2_lo : (2.7182818283 ^ 2 + 0.36787944116 ^ 2) / 2 < Real.cosh 2 := by
    rw [Real.cosh_eq, hexp2, hexpm2]
    nlinarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]
  have hch2_hi : Real.cosh 2 < (2.7182818286 ^ 2 + 0.3678794412 ^ 2) / 2 := by
    rw [Real.cosh_eq, hexp2, hexpm2]
    nlinarith [Real.exp_one_lt_d9, Real.exp_neg_one_lt_d9, Real.exp_pos 1, Real.exp_pos (-1)]
  have hlo : 0.6221 <
      15 * (2 * Real.sinh 1 - Real.sinh 2 / 2) / (6 * (Real.cosh 2 - 1) - Real.sinh 2) :=
    (lt_div_iff₀ hden_pos).mpr (by linarith)
  have hhi :
      15 * (2 * Real.sinh 1 - Real.sinh 2 / 2) / (6 * (Real.cosh 2 - 1) - Real.sinh 2) < 0.6222 :=
    (div_lt_iff₀ hden_pos).mpr (by linarith)
  rw [hval, abs_lt]
  constructor <;> linarith

end Example22

end Papers.arxiv_2512_24915

end
