module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Diatta, M. Ciss, A. S. Diallo, "Ricci
   Solitons on a family of three dimensional Lorentzian Walker manifolds", arXiv:2508.10217,
   https://arxiv.org/abs/2508.10217. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10217.SolitonCorollaries

/-!
# Counterexample Witnesses for Statement Discrepancies in `arXiv:2508.10217`

This module provides concrete, machine-checked counterexamples on genuine 3-dimensional
Lorentzian Walker manifolds `(U, walkerMetric U f hf 1 _)` (`U = walkerBox3 (-1) 1 (-1) 1 (-1) 1`,
`ε = 1`, signature `(2, 1)`) demonstrating each statement discrepancy documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2508_10217.erratum_eq2_3_dt_dy_dt_counterexample`,
  `Papers.arxiv_2508_10217.erratum_eq2_3_dt_dy_dy_skew_counterexample`: counterexamples to
  equation `eq2.3` (sign reversal across all six components and extraneous `f` factor on the
  `∂_y`-coefficients of `R(∂_t, ∂_y)∂_y` and `R(∂_x, ∂_y)∂_y`, violating last-pair metric
  skew-symmetry).
* `Papers.arxiv_2508_10217.erratum_c6_counterexample`: counterexample to condition `(C6)` in
  the proof of Theorem 3.1 (and `(C'6)`, `(C''6)` in Corollaries 3.2–3.3), showing
  `2(f C_y + 2 A_y)` fails on a genuine Ricci soliton whereas `2(f C_y + A_y)` holds.
* `Papers.arxiv_2508_10217.erratum_thm3_1_counterexample`,
  `Papers.arxiv_2508_10217.erratum_thm3_1_sufficiency_counterexample`: counterexamples to
  Theorem 3.1 (`eq3.3`) and Corollary 3.2 (`eq3.7`), showing both that omitting `x` on `ε H_y` in
  `A` produces a non-soliton and that the printed reduced equations of Theorem 3.1 / Corollaries
  3.2 and 3.4 are satisfied by a non-soliton.
* `Papers.arxiv_2508_10217.erratum_cor3_3_counterexample`,
  `Papers.arxiv_2508_10217.erratum_cor3_3_sufficiency_counterexample`: counterexamples to both
  directions of Corollary 3.3 (`eq3.8`) on flat Walker manifolds.
* `Papers.arxiv_2508_10217.erratum_cor3_4_counterexample`: counterexample to Corollary 3.4
  (`eq3.12`) on the strict Walker manifold `f(x, y) = x²`, showing that omitting `B f_x` in `(C6)`
  rejects a genuine non-Einstein Ricci soliton.

## Source correspondence

* `README.md#formalization-notes` items 1–5 corresponding to `eq2.3`, `(C6)`, Theorem 3.1
  (`eq3.3`), Corollary 3.3 (`eq3.8`), and Corollary 3.4 (`eq3.12`) in `arXiv:2508.10217`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Matrix Metric Set TopologicalSpace VectorField
open TauCeti.Manifold hiding IsShrinkingSoliton IsSteadySoliton IsExpandingSoliton
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2508_10217

/-- The reference open coordinate box `(-1, 1)³ ⊆ E3` used for counterexample witnesses. -/
abbrev errataBox : Opens E3 := walkerBox3 (-1) 1 (-1) 1 (-1) 1

/-- Membership of the test point `(1/2, 1/2, 1/2)` in `errataBox`. -/
theorem mem_errataBox_half :
    mkWalkerPt (1 / 2) (1 / 2) (1 / 2) ∈ (errataBox : Set E3) := by
  simp only [errataBox, SetLike.mem_coe, mem_walkerBox3, mkWalkerPt_zero, mkWalkerPt_one,
    mkWalkerPt_two, Set.mem_Ioo]
  norm_num

/-! ### 1. Counterexamples to Equation `eq2.3` (Curvature Tensor Components) -/

/-- **Counterexample to `eq2.3` (`R(∂_t, ∂_y)∂_t`)**: for `f(t, x, y) = t² + x²` and `ε = 1` on
`U = (-1, 1)³`, at `p = (1/2, 1/2, 1/2)` we have `f_{tt}(p) = 2` and `R(∂_t, ∂_y)∂_t = ∂_t`,
whereas `eq2.3` states `R(∂_t, ∂_y)∂_t = -(1/2) f_{tt} ∂_t = -∂_t`. -/
theorem erratum_eq2_3_dt_dy_dt_counterexample :
    let f : E3 → ℝ := fun q ↦ q 0 ^ 2 + q 1 ^ 2
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) :=
      (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).contDiffOn
    let p : errataBox := ⟨mkWalkerPt (1 / 2) (1 / 2) (1 / 2), mem_errataBox_half⟩
    partialT (partialT f) p.1 = 2 ∧
      (walkerMetric errataBox f hf 1 (by norm_num)).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec errataBox 0 p) (walkerFrameVec errataBox 2 p)
          (walkerFrameVec errataBox 0 p) =
        walkerFrameVec errataBox 0 p ∧
      (walkerMetric errataBox f hf 1 (by norm_num)).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec errataBox 0 p) (walkerFrameVec errataBox 2 p)
          (walkerFrameVec errataBox 0 p) ≠
        -((1 / 2 : ℝ) * partialT (partialT f) p.1) • walkerFrameVec errataBox 0 p := by
  let f : E3 → ℝ := fun q ↦ q 0 ^ 2 + q 1 ^ 2
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) :=
    (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).contDiffOn
  let p : errataBox := ⟨mkWalkerPt (1 / 2) (1 / 2) (1 / 2), mem_errataBox_half⟩
  have hft : partialT f = fun q : E3 ↦ 2 * q 0 := by
    funext q
    have h0 : DifferentiableAt ℝ (fun z : E3 ↦ z 0) q := differentiableAt_coord 0 q
    have h1 : DifferentiableAt ℝ (fun z : E3 ↦ z 1) q := differentiableAt_coord 1 q
    have hsq0 : (fun z : E3 ↦ z 0 ^ 2) = fun z : E3 ↦ z 0 * z 0 := by funext z; ring
    have hsq1 : (fun z : E3 ↦ z 1 ^ 2) = fun z : E3 ↦ z 1 * z 1 := by funext z; ring
    rw [partialT_def]
    change partialCoord 0 (fun z : E3 ↦ z 0 ^ 2 + z 1 ^ 2) q = 2 * q 0
    have h0sq : DifferentiableAt ℝ (fun z : E3 ↦ z 0 ^ 2) q := by
      simpa only [sq] using h0.fun_mul h0
    have h1sq : DifferentiableAt ℝ (fun z : E3 ↦ z 1 ^ 2) q := by
      simpa only [sq] using h1.fun_mul h1
    rw [partialCoord_add h0sq h1sq 0, hsq0, hsq1,
      partialCoord_mul h0 h0 0, partialCoord_mul h1 h1 0, partialCoord_proj, partialCoord_proj]
    simp; ring
  have hftt : partialT (partialT f) p.1 = 2 := by
    rw [hft, partialT_def, partialCoord_const_mul 2 (differentiableAt_coord 0 p.1) 0,
      partialCoord_proj]
    norm_num
  have hR := curvatureTensor_dt_dy_dt hf (ε := 1) (by norm_num) p
  rw [hftt] at hR
  norm_num at hR
  refine ⟨hftt, hR, ?_⟩
  rw [hR, hftt]
  intro heq
  have h0 := congrArg (fun v : TangentSpace I3 p ↦ (walkerTangentEquiv p v) 0) heq
  dsimp only [p] at h0
  simp only [walkerTangentEquiv_walkerFrameVec, walkerBasis_zero, mkWalkerPt_zero,
    map_smul, PiLp.smul_apply, smul_eq_mul] at h0
  norm_num at h0

/-- **Counterexample to `eq2.3` (`R(∂_t, ∂_y)∂_y` skew-symmetry failure)**: for
`f(t, x, y) = t² + x²` and `ε = 1` at `p = (1/2, 1/2, 1/2)`, we have `f(p) = 1/2` and
`f_{tt}(p) = 2`. The candidate expression `V_paper = -(1/2) f f_{tt} ∂_t + (1/(2ε)) f_{tx} ∂_x +
(1/2) f f_{tt} ∂_y` from `eq2.3` satisfies `g_f(V_paper, ∂_y) = -(1/4) ≠ 0`, violating metric
skew-symmetry `g_f(R(∂_t, ∂_y)∂_y, ∂_y) = 0`. -/
theorem erratum_eq2_3_dt_dy_dy_skew_counterexample :
    let f : E3 → ℝ := fun q ↦ q 0 ^ 2 + q 1 ^ 2
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) :=
      (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).contDiffOn
    let g := walkerMetric errataBox f hf 1 (by norm_num)
    let p : errataBox := ⟨mkWalkerPt (1 / 2) (1 / 2) (1 / 2), mem_errataBox_half⟩
    let vPaper : TangentSpace I3 p :=
      -((1 / 2 : ℝ) * f p.1 * 2) • walkerFrameVec errataBox 0 p +
        ((1 / (2 * (1 : ℝ))) * 0) • walkerFrameVec errataBox 1 p +
        ((1 / 2 : ℝ) * f p.1 * 2) • walkerFrameVec errataBox 2 p
    g p (g.leviCivitaConnection.curvatureTensor p
        (walkerFrameVec errataBox 0 p) (walkerFrameVec errataBox 2 p)
        (walkerFrameVec errataBox 2 p)) (walkerFrameVec errataBox 2 p) = 0 ∧
      g p vPaper (walkerFrameVec errataBox 2 p) ≠ 0 := by
  let f : E3 → ℝ := fun q ↦ q 0 ^ 2 + q 1 ^ 2
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) :=
    (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).contDiffOn
  refine ⟨curvature04_dt_dy_dy_dy hf (by norm_num) _, ?_⟩
  dsimp only
  simp only [map_add, map_smul, mkWalkerPt_zero, mkWalkerPt_one]
  norm_num

/-! ### 2. Counterexamples to `(C6)`, Theorem 3.1, Corollary 3.3, and Corollary 3.4 -/

/-- **Counterexample to `(C6)` (and `(C'6)`, `(C''6)`)**: on `U = (-1, 1)³` with `ε = 1`, `f = 1`,
`λ = 2`, and `X = (2t + y) ∂_t + x ∂_x` (`A = 2t + y, B = x, C = 0`), `(U, g_f, X, 2)` is a
genuine Ricci soliton, yet the paper's `(C6)` expression `X(f) + 2(f C_y + 2 A_y) + ρ_{yy}`
evaluates to `4 ≠ 2 = λ f`. -/
theorem erratum_c6_counterexample :
    let f : E3 → ℝ := fun _ ↦ 1
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := contDiffOn_const
    let A : E3 → ℝ := fun q ↦ 2 * q 0 + q 2
    let B : E3 → ℝ := fun q ↦ q 1
    let C : E3 → ℝ := fun _ ↦ 0
    let X := walkerField errataBox (fun q ↦ mkWalkerPt (A q) (B q) (C q))
    let p : errataBox := ⟨mkWalkerPt 0 0 0, by
      simp [errataBox, mem_walkerBox3]⟩
    IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num)) X 2 ∧
      (A p.1 * partialT f p.1 + B p.1 * partialX f p.1 + C p.1 * partialY f p.1) +
        2 * (f p.1 * partialY C p.1 + 2 * partialY A p.1) +
        (1 / (2 * (1 : ℝ))) *
          ((1 : ℝ) * f p.1 * partialT (partialT f) p.1 - partialX (partialX f) p.1) ≠
      2 * f p.1 := by
  let f : E3 → ℝ := fun _ ↦ 1
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := contDiffOn_const
  let A : E3 → ℝ := fun q ↦ 2 * q 0 + q 2
  let B : E3 → ℝ := fun q ↦ q 1
  let C : E3 → ℝ := fun _ ↦ 0
  have hA : ContDiffOn ℝ ∞ A (errataBox : Set E3) :=
    ((contDiff_const.mul (contDiff_coord 0)).add (contDiff_coord 2)).contDiffOn
  have hB : ContDiffOn ℝ ∞ B (errataBox : Set E3) := (contDiff_coord 1).contDiffOn
  have hC : ContDiffOn ℝ ∞ C (errataBox : Set E3) := contDiffOn_const
  have hAy : ∀ q : E3, partialY A q = 1 := fun q ↦ by
    rw [partialY_def,
      partialCoord_add ((differentiableAt_const 2).fun_mul (differentiableAt_coord 0 q))
        (differentiableAt_coord 2 q) 2,
      partialCoord_const_mul 2 (differentiableAt_coord 0 q) 2,
      partialCoord_proj, partialCoord_proj]
    norm_num
  have hsol : IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num))
      (walkerField errataBox (fun q ↦ mkWalkerPt (A q) (B q) (C q))) 2 := by
    rw [isPseudoRicciSoliton_walkerField_iff hf hA hB hC (by norm_num) 2, isWalkerSolitonPDE_def]
    intro q _
    have hAt : partialT A q = 2 := by
      rw [partialT_def,
        partialCoord_add ((differentiableAt_const 2).fun_mul (differentiableAt_coord 0 q))
          (differentiableAt_coord 2 q) 0,
        partialCoord_const_mul 2 (differentiableAt_coord 0 q) 0,
        partialCoord_proj, partialCoord_proj]
      norm_num
    have hAx : partialX A q = 0 := by
      rw [partialX_def,
        partialCoord_add ((differentiableAt_const 2).fun_mul (differentiableAt_coord 0 q))
          (differentiableAt_coord 2 q) 1,
        partialCoord_const_mul 2 (differentiableAt_coord 0 q) 1,
        partialCoord_proj, partialCoord_proj]
      norm_num
    have hBt : partialT B q = 0 := by rw [partialT_def, partialCoord_proj]; norm_num
    have hBx : partialX B q = 1 := by rw [partialX_def, partialCoord_proj]; norm_num
    have hBy : partialY B q = 0 := by rw [partialY_def, partialCoord_proj]; norm_num
    have hftt : partialT (partialT f) q = 0 := by rw [partialT_const_fun, partialT_const]
    have hftx : partialT (partialX f) q = 0 := by rw [partialX_const_fun, partialT_const]
    have hfxx : partialX (partialX f) q = 0 := by rw [partialX_const_fun, partialX_const]
    simp only [f, C, partialT_const, partialX_const, partialY_const, hAt, hBt, hBx, hBy, hAx,
      hAy q, hftt, hftx, hfxx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  refine ⟨hsol, ?_⟩
  have hftt0 : partialT (partialT f) (mkWalkerPt 0 0 0) = 0 := by
    rw [partialT_const_fun, partialT_const]
  have hfxx0 : partialX (partialX f) (mkWalkerPt 0 0 0) = 0 := by
    rw [partialX_const_fun, partialX_const]
  dsimp only [f, C]
  rw [partialT_const, partialX_const, partialY_const, hAy _, hftt0, hfxx0]
  norm_num

/-- **Counterexample to Theorem 3.1 (`eq3.3`)**: for `f = 0`, `ε = 1`, `λ = 0`, `H(t, y) = y`,
`K(y) = 0`, and `N(x, y) = -2x`, the repaired `A(t, x, y) = -x` gives a genuine Ricci soliton,
whereas omitting `x` on `ε H_y` as in `eq3.3` gives `A_paper(t, x, y) = 1 - 2x`, which is not a
Ricci soliton. -/
theorem erratum_thm3_1_counterexample :
    let f : E3 → ℝ := fun _ ↦ 0
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := contDiffOn_const
    let H : E3 → ℝ := fun q ↦ q 2
    let K : E3 → ℝ := fun _ ↦ 0
    let N : E3 → ℝ := fun q ↦ -2 * q 1
    let XTrue := walkerField errataBox (fun q ↦
      mkWalkerPt (walkerSolitonA f H K N 1 0 q)
        (walkerSolitonB H 0 q) (walkerSolitonC H K 1 q))
    let XPaper := walkerField errataBox (fun q ↦
      mkWalkerPt (1 + N q) (walkerSolitonB H 0 q) (walkerSolitonC H K 1 q))
    IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num)) XTrue 0 ∧
      ¬ IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num)) XPaper 0 := by
  let f : E3 → ℝ := fun _ ↦ 0
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := contDiffOn_const
  let H : E3 → ℝ := fun q ↦ q 2
  let K : E3 → ℝ := fun _ ↦ 0
  let N : E3 → ℝ := fun q ↦ -2 * q 1
  have hH : ContDiffOn ℝ ∞ H (errataBox : Set E3) := (contDiff_coord 2).contDiffOn
  have hN : ContDiffOn ℝ ∞ N (errataBox : Set E3) :=
    (contDiff_const.mul (contDiff_coord 1)).contDiffOn
  have hsys : IsWalkerReducedSolitonSystem errataBox f H K N 1 0 := by
    rw [isWalkerReducedSolitonSystem_def]
    refine ⟨hH, contDiffOn_const, hN, fun q _ ↦ ?_⟩
    have hHx : partialX H q = 0 := by rw [partialX_def, partialCoord_proj]; norm_num
    have hHy : partialY H q = 1 := by rw [partialY_def, partialCoord_proj]; norm_num
    have hHt : partialT H q = 0 := by rw [partialT_def, partialCoord_proj]; norm_num
    have hHtt : partialT (partialT H) q = 0 := by
      have h0 : partialT H = fun _ ↦ 0 := funext fun z ↦ by
        rw [partialT_def, partialCoord_proj]; norm_num
      rw [h0, partialT_const]
    have hHty : partialY (partialT H) q = 0 := by
      have h0 : partialT H = fun _ ↦ 0 := funext fun z ↦ by
        rw [partialT_def, partialCoord_proj]; norm_num
      rw [h0, partialY_const]
    have hHyy : partialY (partialY H) q = 0 := by
      have h0 : partialY H = fun _ ↦ 1 := funext fun z ↦ by
        rw [partialY_def, partialCoord_proj]; norm_num
      rw [h0, partialY_const]
    have hKyy : partialY (partialY K) q = 0 := by rw [partialY_const_fun, partialY_const]
    have hNt : partialT N q = 0 := by
      rw [partialT_def, partialCoord_const_mul (-2) (differentiableAt_coord 1 q) 0,
        partialCoord_proj]
      norm_num
    have hNx : partialX N q = -2 := by
      rw [partialX_def, partialCoord_const_mul (-2) (differentiableAt_coord 1 q) 1,
        partialCoord_proj]
      norm_num
    have hNy : partialY N q = 0 := by
      rw [partialY_def, partialCoord_const_mul (-2) (differentiableAt_coord 1 q) 2,
        partialCoord_proj]
      norm_num
    have hftt : partialT (partialT f) q = 0 := by rw [partialT_const_fun, partialT_const]
    have hfty : partialY (partialT f) q = 0 := by rw [partialT_const_fun, partialY_const]
    have hfxx : partialX (partialX f) q = 0 := by rw [partialX_const_fun, partialX_const]
    refine ⟨hHx, partialT_const 0 q, partialX_const 0 q, hNt, hHtt, ?_, ?_⟩
    · rw [hHy, hHt, hNx]; ring
    · simp only [walkerSolitonA_def, f, H, K, partialT_const, partialX_const, partialY_const,
        hHt, hHy, hHty, hHyy, hKyy, hftt, hfty, hfxx, hNy]
      ring
  refine ⟨isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf (by norm_num) 0 hsys, ?_⟩
  let AP : E3 → ℝ := fun q ↦ 1 + N q
  let BP : E3 → ℝ := walkerSolitonB H 0
  let CP : E3 → ℝ := walkerSolitonC H K 1
  have hBP_eq : BP = fun q : E3 ↦ q 2 := by
    funext q; simp [BP, walkerSolitonB_def, H]
  have hCP_eq : CP = fun _ : E3 ↦ 0 := by
    funext q
    have hHt : partialT H q = 0 := by rw [partialT_def, partialCoord_proj]; norm_num
    simp [CP, walkerSolitonC_def, K, hHt]
  have hAP : ContDiffOn ℝ ∞ AP (errataBox : Set E3) := contDiffOn_const.add hN
  have hBP : ContDiffOn ℝ ∞ BP (errataBox : Set E3) := by
    rw [hBP_eq]; exact (contDiff_coord 2).contDiffOn
  have hCP : ContDiffOn ℝ ∞ CP (errataBox : Set E3) := by
    rw [hCP_eq]; exact contDiffOn_const
  rw [isPseudoRicciSoliton_walkerField_iff hf hAP hBP hCP (by norm_num) 0, isWalkerSolitonPDE_def]
  intro hPDE
  have hc5 := (hPDE (mkWalkerPt 0 0 0) (by simp [errataBox, mem_walkerBox3])).2.2.2.2.1
  have hBy0 : partialY BP (mkWalkerPt 0 0 0) = 1 := by
    rw [hBP_eq, partialY_def, partialCoord_proj]; norm_num
  have hCx0 : partialX CP (mkWalkerPt 0 0 0) = 0 := by rw [hCP_eq, partialX_const]
  have hAx0 : partialX AP (mkWalkerPt 0 0 0) = -2 := by
    have h1 : AP = fun q : E3 ↦ 1 + (-2) * q 1 := rfl
    rw [partialX_def, h1,
      partialCoord_add (differentiableAt_const 1)
        ((differentiableAt_const (-2)).fun_mul (differentiableAt_coord 1 _)) 1,
      partialCoord_const, partialCoord_const_mul (-2) (differentiableAt_coord 1 _) 1,
      partialCoord_proj]
    norm_num
  have hftx0 : partialT (partialX f) (mkWalkerPt 0 0 0) = 0 := by
    rw [partialX_const_fun, partialT_const]
  rw [hBy0, hCx0, hAx0, hftx0] at hc5
  norm_num at hc5

/-- **Counterexample to Corollary 3.3 (`eq3.8`)**: on the flat Walker manifold `f(y) = 0` (`α = β =
γ = 0`) with `ε = 1` and `λ = 4`, the vector field `X = 3t ∂_t + 2x ∂_x + y ∂_y` (`H = 0, K(y) = y,
F = 0`) is a genuine Ricci soliton, yet `eq3.8` restricts `A(t, x, y)` to have `t`-coefficient
`λ / 2 = 2` and therefore misses this soliton for every smooth `F = F(x, y)` and `δ : ℝ`. -/
theorem erratum_cor3_3_counterexample :
    let f : E3 → ℝ := fun q ↦ 0 * q 2 ^ 2 + 0 * q 2 + 0
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := (contDiff_quadY 0 0 0).contDiffOn
    let X := walkerField errataBox (fun q ↦ mkWalkerPt (3 * q 0) (2 * q 1) (q 2))
    IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num)) X 4 ∧
      ¬ ∃ (δ : ℝ) (F : E3 → ℝ),
        ContDiffOn ℝ ∞ F (errataBox : Set E3) ∧
        (∀ q ∈ (errataBox : Set E3), partialT F q = 0) ∧
        ∀ q ∈ (errataBox : Set E3),
          3 * q 0 = -(0 : ℝ) / 2 * ((4 : ℝ) / 4 * q 2 + δ) * q 2 + (4 / 2) * q 0 + F q := by
  let f : E3 → ℝ := fun q ↦ 0 * q 2 ^ 2 + 0 * q 2 + 0
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := (contDiff_quadY 0 0 0).contDiffOn
  let A : E3 → ℝ := fun q ↦ 3 * q 0
  let B : E3 → ℝ := fun q ↦ 2 * q 1
  let C : E3 → ℝ := fun q ↦ q 2
  have hA : ContDiffOn ℝ ∞ A (errataBox : Set E3) :=
    (contDiff_const.mul (contDiff_coord 0)).contDiffOn
  have hB : ContDiffOn ℝ ∞ B (errataBox : Set E3) :=
    (contDiff_const.mul (contDiff_coord 1)).contDiffOn
  have hC : ContDiffOn ℝ ∞ C (errataBox : Set E3) := (contDiff_coord 2).contDiffOn
  have hf0 : f = fun _ ↦ 0 := by funext q; simp [f]
  have hsol : IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num))
      (walkerField errataBox (fun q ↦ mkWalkerPt (A q) (B q) (C q))) 4 := by
    rw [isPseudoRicciSoliton_walkerField_iff hf hA hB hC (by norm_num) 4, isWalkerSolitonPDE_def]
    intro q _
    have hAt : partialT A q = 3 := by
      rw [partialT_def, partialCoord_const_mul 3 (differentiableAt_coord 0 q) 0, partialCoord_proj]
      norm_num
    have hAx : partialX A q = 0 := by
      rw [partialX_def, partialCoord_const_mul 3 (differentiableAt_coord 0 q) 1, partialCoord_proj]
      norm_num
    have hAy : partialY A q = 0 := by
      rw [partialY_def, partialCoord_const_mul 3 (differentiableAt_coord 0 q) 2, partialCoord_proj]
      norm_num
    have hBt : partialT B q = 0 := by
      rw [partialT_def, partialCoord_const_mul 2 (differentiableAt_coord 1 q) 0, partialCoord_proj]
      norm_num
    have hBx : partialX B q = 2 := by
      rw [partialX_def, partialCoord_const_mul 2 (differentiableAt_coord 1 q) 1, partialCoord_proj]
      norm_num
    have hBy : partialY B q = 0 := by
      rw [partialY_def, partialCoord_const_mul 2 (differentiableAt_coord 1 q) 2, partialCoord_proj]
      norm_num
    have hCt : partialT C q = 0 := by rw [partialT_def, partialCoord_proj]; norm_num
    have hCx : partialX C q = 0 := by rw [partialX_def, partialCoord_proj]; norm_num
    have hCy : partialY C q = 1 := by rw [partialY_def, partialCoord_proj]; norm_num
    rw [hf0, partialT_const_fun, partialX_const_fun, partialT_const, partialX_const,
      partialY_const, hCt, hBt, hCx, hAt, hCy, hBx, hBy, hAx, hAy]
    refine ⟨rfl, by ring, by ring, by ring, by ring, by ring⟩
  refine ⟨hsol, ?_⟩
  rintro ⟨δ, F, hF_sm, hFt, hF⟩
  have hFconst : F (mkWalkerPt 0 0 0) = F (mkWalkerPt (1 / 2) 0 0) :=
    eq_const_alongT_of_partialT_eq_zero hF_sm hFt
      (by simp [Set.mem_Ioo]) (by simp only [Set.mem_Ioo]; constructor <;> norm_num)
      (by simp [Set.mem_Ioo]) (by simp [Set.mem_Ioo])
  have h0 := hF (mkWalkerPt 0 0 0) (by simp [errataBox, mem_walkerBox3])
  have h1 := hF (mkWalkerPt (1 / 2) 0 0) (by
    simp only [errataBox, SetLike.mem_coe, mem_walkerBox3, mkWalkerPt_zero, mkWalkerPt_one,
      mkWalkerPt_two, Set.mem_Ioo]
    norm_num)
  simp only [mkWalkerPt_zero, mkWalkerPt_two] at h0 h1
  linarith

/-- **Counterexample to Corollary 3.4 (`eq3.12`)**: on the strict Walker manifold `f(x, y) = x²`
with `ε = 1` and `λ = 2`, the solution `H = 0, K = 0, N(x, y) = (1/2) y` yields a genuine
non-Einstein Ricci soliton `X = (2t + (1/2) y) ∂_t + x ∂_x`, whereas Corollary 3.4's second
condition (which omits `B f_x`, uses `+ λ` instead of `- λ`, and uses factor `4` instead of `2`)
evaluates to `2 x² + 1 ≠ 0` at `p = (1/2, 1/2, 1/2)`. -/
theorem erratum_cor3_4_counterexample :
    let f : E3 → ℝ := fun q ↦ q 1 ^ 2
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) :=
      ((contDiff_coord 1).pow 2).contDiffOn
    let p : errataBox := ⟨mkWalkerPt (1 / 2) (1 / 2) (1 / 2), mem_errataBox_half⟩
    let H : E3 → ℝ := fun _ ↦ 0
    let K : E3 → ℝ := fun _ ↦ 0
    let N : E3 → ℝ := fun q ↦ (1 / 2 : ℝ) * q 2
    let X := walkerField errataBox (fun q ↦
      mkWalkerPt (walkerFlatSolitonA H K N 1 2 q)
        (walkerSolitonB H 2 q) (walkerSolitonC H K 1 q))
    IsNontrivialPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num)) X 2 ∧
      (-1 * partialT H p.1 * p.1 1 + K p.1) * partialY f p.1 +
        f p.1 * (2 * partialY K p.1 + 2 - 2 * 1 * partialY (partialT H) p.1 * p.1 1) +
        4 * (1 * partialY (partialY H) p.1 + partialY N p.1 -
          partialY (partialY K) p.1 * p.1 0) -
        (1 / (2 * (1 : ℝ))) * partialX (partialX f) p.1 ≠ 0 := by
  let f : E3 → ℝ := fun q ↦ q 1 ^ 2
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := ((contDiff_coord 1).pow 2).contDiffOn
  let p : errataBox := ⟨mkWalkerPt (1 / 2) (1 / 2) (1 / 2), mem_errataBox_half⟩
  let H : E3 → ℝ := fun _ ↦ 0
  let K : E3 → ℝ := fun _ ↦ 0
  let N : E3 → ℝ := fun q ↦ (1 / 2 : ℝ) * q 2
  have hN : ContDiffOn ℝ ∞ N (errataBox : Set E3) :=
    (contDiff_const.mul (contDiff_coord 2)).contDiffOn
  have hft_all : ∀ q : E3, partialT f q = 0 := fun q ↦ by
    have h1d : DifferentiableAt ℝ (fun z : E3 ↦ z 1) q := differentiableAt_coord 1 q
    have hsq : (fun z : E3 ↦ z 1 ^ 2) = fun z : E3 ↦ z 1 * z 1 := by funext z; ring
    rw [partialT_def]
    change partialCoord 0 (fun z : E3 ↦ z 1 ^ 2) q = 0
    rw [hsq, partialCoord_mul h1d h1d 0, partialCoord_proj]
    simp
  have hfx_all : ∀ q : E3, partialX f q = 2 * q 1 := fun q ↦ by
    have h1d : DifferentiableAt ℝ (fun z : E3 ↦ z 1) q := differentiableAt_coord 1 q
    have hsq : (fun z : E3 ↦ z 1 ^ 2) = fun z : E3 ↦ z 1 * z 1 := by funext z; ring
    rw [partialX_def]
    change partialCoord 1 (fun z : E3 ↦ z 1 ^ 2) q = 2 * q 1
    rw [hsq, partialCoord_mul h1d h1d 1, partialCoord_proj]
    simp; ring
  have hfy_all : ∀ q : E3, partialY f q = 0 := fun q ↦ by
    have h1d : DifferentiableAt ℝ (fun z : E3 ↦ z 1) q := differentiableAt_coord 1 q
    have hsq : (fun z : E3 ↦ z 1 ^ 2) = fun z : E3 ↦ z 1 * z 1 := by funext z; ring
    rw [partialY_def]
    change partialCoord 2 (fun z : E3 ↦ z 1 ^ 2) q = 0
    rw [hsq, partialCoord_mul h1d h1d 2, partialCoord_proj]
    simp
  have hftt_all : ∀ q : E3, partialT (partialT f) q = 0 := fun q ↦ by
    have h0 : partialT f = fun _ ↦ 0 := funext hft_all
    rw [h0, partialT_const]
  have hfty_all : ∀ q : E3, partialY (partialT f) q = 0 := fun q ↦ by
    have h0 : partialT f = fun _ ↦ 0 := funext hft_all
    rw [h0, partialY_const]
  have hfxx_all : ∀ q : E3, partialX (partialX f) q = 2 := fun q ↦ by
    have h1 : partialX f = fun z : E3 ↦ 2 * z 1 := funext hfx_all
    rw [h1, partialX_def, partialCoord_const_mul 2 (differentiableAt_coord 1 q) 1,
      partialCoord_proj]
    norm_num
  have hNy_all : ∀ q : E3, partialY N q = 1 / 2 := fun q ↦ by
    rw [partialY_def, partialCoord_const_mul (1 / 2 : ℝ) (differentiableAt_coord 2 q) 2,
      partialCoord_proj]
    norm_num
  have hNt_all : ∀ q : E3, partialT N q = 0 := fun q ↦ by
    rw [partialT_def, partialCoord_const_mul (1 / 2 : ℝ) (differentiableAt_coord 2 q) 0,
      partialCoord_proj]
    norm_num
  have hNx_all : ∀ q : E3, partialX N q = 0 := fun q ↦ by
    rw [partialX_def, partialCoord_const_mul (1 / 2 : ℝ) (differentiableAt_coord 2 q) 1,
      partialCoord_proj]
    norm_num
  have hsys : IsWalkerReducedSolitonSystem errataBox f H K N 1 2 := by
    rw [isWalkerReducedSolitonSystem_def]
    refine ⟨contDiffOn_const, contDiffOn_const, hN, fun q _ ↦ ?_⟩
    refine ⟨partialX_const 0 q, partialT_const 0 q, partialX_const 0 q, hNt_all q,
      by rw [partialT_const_fun, partialT_const], ?_, ?_⟩
    · rw [partialY_const, partialT_const, hNx_all q]; ring
    · rw [walkerSolitonA_def, partialT_const, partialY_const, partialT_const_fun,
        partialY_const_fun, partialY_const, hft_all q, hfx_all q, hfy_all q, hftt_all q,
        hfty_all q, hfxx_all q, hNy_all q]
      dsimp [f, H, K]
      ring
  have hsol_raw := isPseudoRicciSoliton_of_isWalkerReducedSolitonSystem hf (by norm_num) 2 hsys
  have hsol : IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num))
      (walkerField errataBox (fun q ↦
        mkWalkerPt (walkerFlatSolitonA H K N 1 2 q)
          (walkerSolitonB H 2 q) (walkerSolitonC H K 1 q))) 2 := by
    refine hsol_raw.congr_field ?_
    funext q
    rw [walkerField_def, walkerField_def, walkerSolitonA_eq_walkerFlatSolitonA 1 2 (hft_all q.1)]
  have hne : ¬ IsEinsteinMetric (walkerMetric errataBox f hf 1 (by norm_num)) := by
    rw [isEinsteinMetric_walkerMetric_iff]
    intro hric
    have hyy := congrArg (fun B : TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p →ₗ[ℝ] ℝ ↦
      B (walkerFrameVec errataBox 2 p) (walkerFrameVec errataBox 2 p)) (hric p)
    rw [ricciTensor_dy_dy hf (by norm_num) p, hftt_all p.1, hfxx_all p.1] at hyy
    simp only [LinearMap.zero_apply] at hyy
    norm_num at hyy
  refine ⟨(isNontrivialPseudoRicciSoliton_iff ..).2 ⟨hsol, hne⟩, ?_⟩
  rw [hfy_all p.1, hfxx_all p.1, hNy_all p.1, partialT_const, partialY_const, partialT_const_fun,
    partialY_const_fun, partialY_const]
  dsimp [f, K, p]
  simp only [mkWalkerPt_zero, mkWalkerPt_one]
  norm_num

/-- **Sufficiency counterexample to Theorem 3.1 (`eq3.3`), Corollary 3.2 (`eq3.7`), and
Corollary 3.4 (`eq3.12`)**: for the constant defining function `f(t, x, y) = 1` (`a = b = 0,
d = 1`) with `ε = 1`, `λ = 2`, `H = 0`, `K = 0`, and `N(x, y) = -(1/2) y`, all printed reduced
equations of Theorem 3.1, Corollary 3.2, and Corollary 3.4 hold identically on `(-1, 1)³`, yet
the resulting vector field `X = (2t - (1/2) y) ∂_t + x ∂_x` is not a Ricci soliton. -/
theorem erratum_thm3_1_sufficiency_counterexample :
    let f : E3 → ℝ := fun _ ↦ 1
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := contDiffOn_const
    let H : E3 → ℝ := fun _ ↦ 0
    let K : E3 → ℝ := fun _ ↦ 0
    let N : E3 → ℝ := fun q ↦ -(1 / 2 : ℝ) * q 2
    let A : E3 → ℝ := fun q ↦ 2 * q 0 + N q
    let B : E3 → ℝ := fun q ↦ q 1
    let C : E3 → ℝ := fun _ ↦ 0
    let X := walkerField errataBox (fun q ↦ mkWalkerPt (A q) (B q) (C q))
    (∀ q ∈ (errataBox : Set E3),
      (1 : ℝ) * partialY H q + partialX N q - (1 : ℝ) * f q * partialT H q = 0 ∧
      (K q - (1 : ℝ) * partialT H q * q 1) * partialY f q +
        f q * (2 * partialY K q - 2 * (1 : ℝ) * partialY (partialT H) q * q 1 + 2 +
          (1 / 2 : ℝ) * partialT (partialT f) q) +
        ((2 - q 0 * partialY K q) + 1 * partialY H q - 0 + N q) * partialT f q +
        4 * (partialY N q + (1 : ℝ) * partialY (partialY H) q - partialY (partialY K) q * q 0) -
        (1 / (2 * (1 : ℝ))) * partialX (partialX f) q = 0) ∧
      ¬ IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num)) X 2 := by
  let f : E3 → ℝ := fun _ ↦ 1
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := contDiffOn_const
  let H : E3 → ℝ := fun _ ↦ 0
  let K : E3 → ℝ := fun _ ↦ 0
  let N : E3 → ℝ := fun q ↦ -(1 / 2 : ℝ) * q 2
  let A : E3 → ℝ := fun q ↦ 2 * q 0 + N q
  let B : E3 → ℝ := fun q ↦ q 1
  let C : E3 → ℝ := fun _ ↦ 0
  have hNx : ∀ q : E3, partialX N q = 0 := fun q ↦ by
    rw [partialX_def, partialCoord_const_mul (-(1 / 2 : ℝ)) (differentiableAt_coord 2 q) 1,
      partialCoord_proj]
    norm_num
  have hNy : ∀ q : E3, partialY N q = -(1 / 2 : ℝ) := fun q ↦ by
    rw [partialY_def, partialCoord_const_mul (-(1 / 2 : ℝ)) (differentiableAt_coord 2 q) 2,
      partialCoord_proj]
    norm_num
  have hAy : ∀ q : E3, partialY A q = -(1 / 2 : ℝ) := fun q ↦ by
    rw [partialY_def,
      partialCoord_add ((differentiableAt_const 2).fun_mul (differentiableAt_coord 0 q))
        ((differentiableAt_const (-(1 / 2 : ℝ))).fun_mul (differentiableAt_coord 2 q)) 2,
      partialCoord_const_mul 2 (differentiableAt_coord 0 q) 2, partialCoord_proj, ← partialY_def,
      hNy q]
    norm_num
  refine ⟨fun q _ ↦ ?_, ?_⟩
  · have hftt : partialT (partialT f) q = 0 := by rw [partialT_const_fun, partialT_const]
    have hfxx : partialX (partialX f) q = 0 := by rw [partialX_const_fun, partialX_const]
    have hHty : partialY (partialT H) q = 0 := by rw [partialT_const_fun, partialY_const]
    have hHyy : partialY (partialY H) q = 0 := by rw [partialY_const_fun, partialY_const]
    have hNxq := hNx q
    have hNyq := hNy q
    dsimp only [N] at hNxq hNyq
    dsimp only [H] at hHty hHyy
    simp only [f, hNxq, hNyq, partialT_const, partialY_const, hftt, hfxx, hHty, hHyy]
    constructor <;> norm_num
  · have hA : ContDiffOn ℝ ∞ A (errataBox : Set E3) :=
      ((contDiff_const.mul (contDiff_coord 0)).add
        (contDiff_const.mul (contDiff_coord 2))).contDiffOn
    have hB : ContDiffOn ℝ ∞ B (errataBox : Set E3) := (contDiff_coord 1).contDiffOn
    have hC : ContDiffOn ℝ ∞ C (errataBox : Set E3) := contDiffOn_const
    rw [isPseudoRicciSoliton_walkerField_iff hf hA hB hC (by norm_num) 2, isWalkerSolitonPDE_def]
    intro hPDE
    have hc6 := (hPDE (mkWalkerPt 0 0 0) (by simp [errataBox, mem_walkerBox3])).2.2.2.2.2
    have hftt0 : partialT (partialT f) (mkWalkerPt 0 0 0) = 0 := by
      rw [partialT_const_fun, partialT_const]
    have hfxx0 : partialX (partialX f) (mkWalkerPt 0 0 0) = 0 := by
      rw [partialX_const_fun, partialX_const]
    dsimp only [f, C] at hc6
    rw [hAy _, partialT_const, partialX_const, partialY_const, hftt0, hfxx0] at hc6
    norm_num at hc6

/-- **Sufficiency counterexample to Corollary 3.3 (`eq3.8`)**: on the flat Walker manifold
`f(y) = 1` (`α = 0, β = 0, γ = 1`) with `ε = 1`, `λ = 2`, `H = 0`, `K = 0`, and `F(x, y) = -y`,
both printed conditions of Corollary 3.3 hold identically on `(-1, 1)³`, yet the vector field
`X = (t - y) ∂_t + x ∂_x` defined by `eq3.8` is not a Ricci soliton. -/
theorem erratum_cor3_3_sufficiency_counterexample :
    let f : E3 → ℝ := fun q ↦ 0 * q 2 ^ 2 + 0 * q 2 + 1
    let hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := (contDiff_quadY 0 0 1).contDiffOn
    let H : E3 → ℝ := fun _ ↦ 0
    let K : E3 → ℝ := fun _ ↦ 0
    let F : E3 → ℝ := fun q ↦ -q 2
    let A : E3 → ℝ := fun q ↦ (2 / 2 : ℝ) * q 0 + F q
    let B : E3 → ℝ := fun q ↦ (2 / 2 : ℝ) * q 1 + H q
    let C : E3 → ℝ := fun _ ↦ 0
    let X := walkerField errataBox (fun q ↦ mkWalkerPt (A q) (B q) (C q))
    (∀ q ∈ (errataBox : Set E3),
      2 * partialY H q - (1 : ℝ) * f q * partialT H q + partialX F q = 0 ∧
      (K q - (1 : ℝ) * partialT H q * q 1) * partialY f q +
        2 * (1 : ℝ) * partialY (partialY H) q * q 1 - 2 * partialY (partialY K) q * q 0 +
        2 * partialY F q + f q * (2 * partialY K q + 2) = 0) ∧
      ¬ IsPseudoRicciSoliton (walkerMetric errataBox f hf 1 (by norm_num)) X 2 := by
  let f : E3 → ℝ := fun q ↦ 0 * q 2 ^ 2 + 0 * q 2 + 1
  have hf : ContDiffOn ℝ ∞ f (errataBox : Set E3) := (contDiff_quadY 0 0 1).contDiffOn
  have hf1 : f = fun _ ↦ 1 := by funext q; simp [f]
  have hf1' : (fun q : E3 ↦ 0 * q 2 ^ 2 + 0 * q 2 + 1) = fun _ ↦ 1 := hf1
  let H : E3 → ℝ := fun _ ↦ 0
  let K : E3 → ℝ := fun _ ↦ 0
  let F : E3 → ℝ := fun q ↦ -q 2
  let A : E3 → ℝ := fun q ↦ (2 / 2 : ℝ) * q 0 + F q
  let B : E3 → ℝ := fun q ↦ (2 / 2 : ℝ) * q 1 + H q
  let C : E3 → ℝ := fun _ ↦ 0
  have hFx : ∀ q : E3, partialX F q = 0 := fun q ↦ by
    rw [partialX_def, partialCoord_neg (fun z : E3 ↦ z 2) q 1, partialCoord_proj]
    norm_num
  have hFy : ∀ q : E3, partialY F q = -1 := fun q ↦ by
    rw [partialY_def, partialCoord_neg (fun z : E3 ↦ z 2) q 2, partialCoord_proj]
    norm_num
  have hAt : ∀ q : E3, partialT A q = 1 := fun q ↦ by
    have hFt : partialT F q = 0 := by
      rw [partialT_def, partialCoord_neg (fun z : E3 ↦ z 2) q 0, partialCoord_proj]
      norm_num
    rw [partialT_def,
      partialCoord_add ((differentiableAt_const (2 / 2 : ℝ)).fun_mul (differentiableAt_coord 0 q))
        (differentiableAt_coord 2 q).fun_neg 0,
      partialCoord_const_mul (2 / 2 : ℝ) (differentiableAt_coord 0 q) 0, partialCoord_proj,
      ← partialT_def, hFt]
    norm_num
  refine ⟨fun q _ ↦ ?_, ?_⟩
  · have hHyy : partialY (partialY H) q = 0 := by rw [partialY_const_fun, partialY_const]
    have hFxq := hFx q
    have hFyq := hFy q
    dsimp only [F] at hFxq hFyq
    dsimp only [H] at hHyy
    simp only [hf1', hFxq, hFyq, partialT_const, partialY_const, hHyy]
    constructor <;> norm_num
  · have hA : ContDiffOn ℝ ∞ A (errataBox : Set E3) :=
      ((contDiff_const.mul (contDiff_coord 0)).add (contDiff_coord 2).neg).contDiffOn
    have hB : ContDiffOn ℝ ∞ B (errataBox : Set E3) :=
      ((contDiff_const.mul (contDiff_coord 1)).add contDiff_const).contDiffOn
    have hC : ContDiffOn ℝ ∞ C (errataBox : Set E3) := contDiffOn_const
    rw [isPseudoRicciSoliton_walkerField_iff hf hA hB hC (by norm_num) 2, isWalkerSolitonPDE_def]
    intro hPDE
    have hc3 := (hPDE (mkWalkerPt 0 0 0) (by simp [errataBox, mem_walkerBox3])).2.2.1
    have hftt0 : partialT (partialT (fun _ : E3 ↦ (1 : ℝ))) (mkWalkerPt 0 0 0) = 0 := by
      rw [partialT_const_fun, partialT_const]
    rw [hAt _, hf1, hftt0] at hc3
    dsimp only [C] at hc3
    rw [partialT_const, partialY_const] at hc3
    norm_num at hc3

end Papers.arxiv_2508_10217

end
