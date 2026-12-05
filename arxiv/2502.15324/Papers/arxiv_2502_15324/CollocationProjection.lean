module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Functional equation arising
   in behavioral sciences: solvability and collocation scheme in Hölder spaces",
   arXiv:2502.15324, https://arxiv.org/abs/2502.15324, DOI:
   https://doi.org/10.1016/j.apnum.2025.02.010. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.Approximation.PolygonalHolder
public import Papers.arxiv_2502_15324.HolderInterval

import TauCeti.Topology.MetricSpace.Holder

/-!
# Piecewise Linear Collocation Projection and Error Bounds on Hölder Spaces

Formalizes the uniform-grid piecewise linear projection operator and its stability and
approximation error estimates from Section 4 of *Functional equation arising in behavioral
sciences: solvability and collocation scheme in Hölder spaces*:

1. **Differentiable-to-Hölder embedding** (`C1HolderInterval.toHolderInterval`): every element
   of `C1HolderInterval β hab` is Lipschitz on `[a, b]` by the Mean Value Theorem
   (`C1HolderInterval.holderWith_one_toFun`) and therefore embeds canonically into
   `HolderInterval γ a b` for every `0 < γ ≤ 1`.
2. **Uniform piecewise linear projection `P_h`** (`Papers.arxiv_2502_15324.projOp`,
   `Papers.arxiv_2502_15324.projOpVanishing`): bounded idempotent linear projection on
   `HolderInterval γ a b` (`a < b`, `γ ≤ 1`) and on the vanishing-boundary subspace
   `vanishingSubspace γ a b hab.le`, with supremum contraction `projOp_supNorm_le`, tight
   seminorm bound `projOp_seminorm_le`, and operator norm bound `1 + 2 ^ (1 - γ)`
   (`norm_projOp_le`, `norm_projOpVanishing_le`), together with cellwise affine interpolation,
   nodal extremum/nonnegativity lemmas, and reproduction characterization
   (`projOp_eq_self_iff_affineOnCells`).
3. **Uniform ($L^\infty$) projection error bounds**: optimal $O(N^{-\gamma})$ and
   $O(N^{-(1+\gamma)})$ error estimates on `[0, 1]` for `HolderInterval γ 0 1`
   (`supNorm_projOp_sub_le_k0`) and `C1HolderInterval γ zero_lt_one`
   (`supNorm_projOp_sub_le_k1`).
4. **Hölder-norm projection error bounds**: $O(N^{-(\beta-\gamma)})$ and
   $O(N^{-(1+\beta-\gamma)})$ error estimates in `HolderInterval γ 0 1` for
   `HolderInterval β 0 1` (`norm_projOp_sub_le_k0`) and `C1HolderInterval β zero_lt_one`
   (`norm_projOp_sub_le_k1`).

## Main declarations

* `Papers.arxiv_2502_15324.C1HolderInterval.holderWith_one_toFun`,
  `Papers.arxiv_2502_15324.C1HolderInterval.toHolderInterval`,
  `Papers.arxiv_2502_15324.C1HolderInterval.toHolderInterval_apply`,
  `Papers.arxiv_2502_15324.C1HolderInterval.toHolderInterval_self`: canonical embedding of
  `C1HolderInterval β hab` into `HolderInterval γ a b` for `0 < γ ≤ 1`.
* `Papers.arxiv_2502_15324.projOp`, `Papers.arxiv_2502_15324.projOp_def`,
  `Papers.arxiv_2502_15324.projOp_apply`,
  `Papers.arxiv_2502_15324.projOp_apply_eq_piecewiseLinear`,
  `Papers.arxiv_2502_15324.projOp_apply_node`, `Papers.arxiv_2502_15324.projOp_comp_self`,
  `Papers.arxiv_2502_15324.projOp_supNorm_le`, `Papers.arxiv_2502_15324.projOp_seminorm_le`,
  `Papers.arxiv_2502_15324.norm_projOp_le`: uniform piecewise linear projection on
  `HolderInterval γ a b` and its operator norm bound.
* `Papers.arxiv_2502_15324.projOp_apply_eq_lineMap`,
  `Papers.arxiv_2502_15324.projOp_apply_ge_min_nodes`,
  `Papers.arxiv_2502_15324.projOp_apply_le_max_nodes`,
  `Papers.arxiv_2502_15324.projOp_nonneg_of_nodes`,
  `Papers.arxiv_2502_15324.projOp_eq_self_iff_affineOnCells`: cellwise affine, nodal positivity,
  and reproduction properties of `projOp`.
* `Papers.arxiv_2502_15324.projOp_mem_vanishingSubspace`,
  `Papers.arxiv_2502_15324.projOpVanishing`, `Papers.arxiv_2502_15324.projOpVanishing_apply`,
  `Papers.arxiv_2502_15324.projOpVanishing_comp_self`,
  `Papers.arxiv_2502_15324.norm_projOpVanishing_le`: restriction of `projOp` to
  `vanishingSubspace`.
* `Papers.arxiv_2502_15324.supNorm_projOp_sub_le_k0`,
  `Papers.arxiv_2502_15324.supNorm_projOp_sub_le_k1`: supremum-norm projection error bounds.
* `Papers.arxiv_2502_15324.norm_projOp_sub_le_k0`,
  `Papers.arxiv_2502_15324.norm_projOp_sub_le_k1`: Hölder-norm projection error bounds.

## Source correspondence

Corresponds to Section 4 (projection estimates) of
`collocationHolder.tex`:
* `\label{eqn:Projection}`: `projOp`, `projOp_apply_eq_lineMap`,
  `projOp_apply_eq_piecewiseLinear`.
* `\label{prop:ProjectionErrorSupremum}`: `supNorm_projOp_sub_le_k0`, `supNorm_projOp_sub_le_k1`.
* `\label{prop:ProjectionErrorHolder}`: `norm_projOp_sub_le_k0`, `norm_projOp_sub_le_k1`.
* `\label{lem:ProjectionNorm}`: `norm_projOp_le`, `norm_projOpVanishing_le`.

## Formalization Notes

None. Note that `norm_projOp_le` and `norm_projOpVanishing_le` generalize
`\label{lem:ProjectionNorm}` from `[0, 1]` and `0 < γ < 1` to arbitrary `[a, b]` (`a < b`) and
`γ ≤ 1`, and `norm_projOp_sub_le_k1` generalizes `\label{prop:ProjectionErrorHolder}` ($k = 1$)
by dropping the unneeded upper bound `β ≤ 1`.
-/

@[expose] public section

noncomputable section
namespace Papers.arxiv_2502_15324

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Canonical Embedding `C1HolderInterval β hab → HolderInterval γ a b` -/

namespace C1HolderInterval

section Embedding
variable {β γ : ℝ≥0} {a b : ℝ} {hab : a < b}

/-- By the Mean Value Theorem on `[a, b]`, the underlying function of any
`f : C1HolderInterval β hab` is Lipschitz (`1`-Hölder) with constant
`Real.toNNReal f.derivFun.supNorm`. -/
theorem holderWith_one_toFun (f : C1HolderInterval β hab) :
    HolderWith (Real.toNNReal f.derivFun.supNorm) 1 (f.toFun : Set.Icc a b → ℝ) := by
  intro t s
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ f.toFun (Set.projIcc a b hab.le x))
    (f' := fun x ↦ f.derivFun (Set.projIcc a b hab.le x)) (C := f.derivFun.supNorm)
    (fun x hx ↦ by simpa only [Set.projIcc_of_mem hab.le hx] using f.hasDerivWithinAt x hx)
    (fun x _ ↦ f.derivFun.abs_apply_le_supNorm (Set.projIcc a b hab.le x))
    s.2 t.2
  rw [Set.projIcc_of_mem hab.le t.2, Set.projIcc_of_mem hab.le s.2,
    Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [edist_dist, edist_dist, NNReal.coe_one, ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.coe_toNNReal _ f.derivFun.supNorm_nonneg, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  exact hmvt

/-- Every `f : C1HolderInterval β hab` is `γ`-Hölder on `Set.Icc a b` for `γ ≤ 1`. -/
theorem holderWith_toFun (hγ1 : γ ≤ 1) (f : C1HolderInterval β hab) :
    HolderWith (Real.toNNReal f.derivFun.supNorm *
      (Real.toNNReal (b - a)) ^ (1 - (γ : ℝ))) γ (f.toFun : Set.Icc a b → ℝ) := by
  refine f.holderWith_one_toFun.of_le (D := Real.toNNReal (b - a)) (fun t s ↦ ?_) hγ1
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]
  exact abs_sub_le_of_le_of_le t.2.1 t.2.2 s.2.1 s.2.2

/-- Canonical embedding of `C1HolderInterval β hab` into `HolderInterval γ a b` for `0 < γ ≤ 1`. -/
def toHolderInterval (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (f : C1HolderInterval β hab) :
    HolderInterval γ a b :=
  HolderInterval.ofHolderWith hγ0 (holderWith_toFun hγ1 f)

@[simp, grind =]
theorem toHolderInterval_apply (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (f : C1HolderInterval β hab)
    (t : Set.Icc a b) : f.toHolderInterval hγ0 hγ1 t = f t :=
  HolderInterval.ofHolderWith_apply hγ0 (holderWith_toFun hγ1 f) t

/-- When `β = γ` and `0 < γ ≤ 1`, `f.toHolderInterval hγ0 hγ1` equals `f.toFun`. -/
@[simp]
theorem toHolderInterval_self (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (f : C1HolderInterval γ hab) :
    f.toHolderInterval hγ0 hγ1 = f.toFun :=
  HolderInterval.ext fun t ↦ toHolderInterval_apply hγ0 hγ1 f t

end Embedding

end C1HolderInterval

/-! ### 2. Uniform Piecewise Linear Projection `projOp` and Operator Norm -/

section Projection

private lemma piecewiseLinear_congr_pts {a b : ℝ} (P : IntervalSubdivision a b) {u₁ u₂ : ℝ → ℝ}
    (h : ∀ j : Fin (P.n + 1), u₁ (P.pts j) = u₂ (P.pts j)) :
    P.piecewiseLinear u₁ = P.piecewiseLinear u₂ := by
  funext t
  rcases le_or_gt t a with hta | hat
  · rw [P.piecewiseLinear_of_le_left u₁ hta, P.piecewiseLinear_of_le_left u₂ hta]
    simpa only [P.pts_zero] using h 0
  · rcases le_or_gt b t with hbt | htb
    · rw [P.piecewiseLinear_of_right_le u₁ hbt, P.piecewiseLinear_of_right_le u₂ hbt]
      simpa only [P.pts_last] using h (Fin.last P.n)
    · obtain ⟨i, hti⟩ := P.exists_mem_Icc ⟨hat.le, htb.le⟩
      rw [P.piecewiseLinear_eq_lineMap u₁ i hti, P.piecewiseLinear_eq_lineMap u₂ i hti,
        h i.castSucc, h i.succ]

private lemma rawProj_apply {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) (t : Set.Icc a b) :
    HolderInterval.equivHolderSpace.symm
      (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
        (HolderInterval.equivHolderSpace f)) t =
      (IntervalSubdivision.uniform hab.le N hN).piecewiseLinear
        (fun x ↦ f (Set.projIcc a b hab.le x)) t := by
  simp only [HolderInterval.equivHolderSpace_symm_apply, HolderInterval.mk_apply,
    IntervalSubdivision.uniformPiecewiseLinearCLM_apply, HolderInterval.equivHolderSpace_apply,
    HolderInterval.toHolderSpace_apply]

private lemma rawProj_seminorm_le {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N)
    {γ : ℝ≥0} (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) :
    (HolderInterval.equivHolderSpace.symm
      (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
        (HolderInterval.equivHolderSpace f))).seminorm ≤
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * f.seminorm := by
  let g := HolderInterval.equivHolderSpace.symm
    (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
      (HolderInterval.equivHolderSpace f))
  have heq1 : (g : Set.Icc a b → ℝ) =
      (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
        (HolderInterval.equivHolderSpace f) : Set.Icc a b → ℝ) := funext fun t ↦ by
    change HolderInterval.equivHolderSpace.symm _ t = _
    rw [rawProj_apply]
    simp only [IntervalSubdivision.uniformPiecewiseLinearCLM_apply,
      HolderInterval.equivHolderSpace_apply, HolderInterval.toHolderSpace_apply]
  have heq2 : (HolderInterval.equivHolderSpace f : Set.Icc a b → ℝ) = (f : Set.Icc a b → ℝ) :=
    funext fun t ↦ by simp
  have hnn := IntervalSubdivision.nnHolderNorm_uniformPiecewiseLinearCLM_le hab N hN hγ1
    (HolderInterval.equivHolderSpace f)
  have hnn' : (nnHolderNorm γ (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
      (HolderInterval.equivHolderSpace f) : Set.Icc a b → ℝ) : ℝ) ≤
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) *
        (nnHolderNorm γ (HolderInterval.equivHolderSpace f : Set.Icc a b → ℝ) : ℝ) := by
    refine (NNReal.coe_le_coe.mpr hnn).trans_eq ?_
    push_cast
    rfl
  change g.seminorm ≤ _
  rw [HolderInterval.seminorm_def, heq1, HolderInterval.seminorm_def, ← heq2]
  exact hnn'

/-- Uniform-grid piecewise linear collocation projection `P_h : H^γ[a, b] →L[ℝ] H^γ[a, b]`
for `a < b`, `0 < N`, and `γ ≤ 1`, with operator norm bound `1 + 2 ^ (1 - γ)`. -/
def projOp {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    HolderInterval γ a b →L[ℝ] HolderInterval γ a b :=
  LinearMap.mkContinuous
    { toFun f := HolderInterval.equivHolderSpace.symm
        (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
          (HolderInterval.equivHolderSpace f))
      map_add' f g := by simp only [map_add]
      map_smul' c f := by simp only [map_smul, RingHom.id_apply] }
    (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        HolderInterval.norm_eq_abs_left_add_seminorm hab.le,
        HolderInterval.norm_eq_abs_left_add_seminorm hab.le]
      have hleft : HolderInterval.equivHolderSpace.symm
          (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
            (HolderInterval.equivHolderSpace f)) ⟨a, Set.left_mem_Icc.mpr hab.le⟩ =
          f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ := by
        rw [rawProj_apply, IntervalSubdivision.piecewiseLinear_left,
          Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le)]
      have hsem := rawProj_seminorm_le hab N hN hγ1 f
      have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) :=
        le_add_of_nonneg_right (by positivity)
      rw [hleft]
      nlinarith [abs_nonneg (f ⟨a, Set.left_mem_Icc.mpr hab.le⟩)]

/-- Definitional formula expressing `projOp` via `IntervalSubdivision.uniformPiecewiseLinearCLM`
and `HolderInterval.equivHolderSpace`. -/
theorem projOp_def {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : HolderInterval γ a b) :
    projOp hab N hN hγ1 f = HolderInterval.equivHolderSpace.symm
      (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
        (HolderInterval.equivHolderSpace f)) := rfl

@[simp, grind =]
theorem projOp_apply {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : HolderInterval γ a b) (t : Set.Icc a b) :
    projOp hab N hN hγ1 f t =
      (IntervalSubdivision.uniform hab.le N hN).piecewiseLinear
        (fun x ↦ f (Set.projIcc a b hab.le x)) t := by
  rw [projOp_def]
  exact rawProj_apply hab N hN hγ1 f t

/-- On `Set.Icc a b`, `projOp hab N hN hγ1 f` agrees with the piecewise linear interpolant of any
function `u : ℝ → ℝ` extending `f` on `[a, b]`. -/
theorem projOp_apply_eq_piecewiseLinear {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N)
    {γ : ℝ≥0} (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) {u : ℝ → ℝ}
    (hu : ∀ x (hx : x ∈ Set.Icc a b), u x = f ⟨x, hx⟩) (t : Set.Icc a b) :
    projOp hab N hN hγ1 f t = (IntervalSubdivision.uniform hab.le N hN).piecewiseLinear u t := by
  rw [projOp_apply]
  refine congrFun (piecewiseLinear_congr_pts (IntervalSubdivision.uniform hab.le N hN) fun j ↦ ?_) t
  have hj := (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc j
  rw [Set.projIcc_of_mem hab.le hj, hu _ hj]

/-- `projOp` agrees with `f` at every grid node of the uniform `N`-cell subdivision. -/
theorem projOp_apply_node {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : HolderInterval γ a b) (j : Fin (N + 1)) :
    projOp hab N hN hγ1 f
        ⟨(IntervalSubdivision.uniform hab.le N hN).pts j,
          (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc j⟩ =
      f ⟨(IntervalSubdivision.uniform hab.le N hN).pts j,
        (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc j⟩ := by
  let P := IntervalSubdivision.uniform hab.le N hN
  let j' : Fin (P.n + 1) := j
  rw [projOp_apply]
  change P.piecewiseLinear (fun x ↦ f (Set.projIcc a b hab.le x)) (P.pts j') = _
  rw [P.piecewiseLinear_pts, Set.projIcc_of_mem hab.le (P.pts_mem_Icc j')]

/-- Two functions agreeing at all grid nodes of the uniform `N`-cell subdivision have equal
projections under `projOp`. -/
theorem projOp_congr_pts {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    {f g : HolderInterval γ a b}
    (h : ∀ j : Fin (N + 1),
      f ⟨(IntervalSubdivision.uniform hab.le N hN).pts j,
        (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc j⟩ =
      g ⟨(IntervalSubdivision.uniform hab.le N hN).pts j,
        (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc j⟩) :
    projOp hab N hN hγ1 f = projOp hab N hN hγ1 g := by
  ext t
  simp only [projOp_apply]
  refine congrFun (piecewiseLinear_congr_pts (IntervalSubdivision.uniform hab.le N hN) fun j ↦ ?_) t
  have hj := (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc j
  simpa only [Set.projIcc_of_mem hab.le hj] using h j

/-- `projOp` is an idempotent projection operator on `HolderInterval γ a b`. -/
theorem projOp_comp_self {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    (projOp (γ := γ) hab N hN hγ1).comp (projOp hab N hN hγ1) = projOp hab N hN hγ1 := by
  ext f t
  rw [ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun
    (projOp_congr_pts hab N hN hγ1 (fun j ↦ projOp_apply_node hab N hN hγ1 f j)) t

/-- `projOp` does not increase the supremum norm: `‖P_h f‖_∞ ≤ ‖f‖_∞`. -/
theorem projOp_supNorm_le {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : HolderInterval γ a b) : (projOp hab N hN hγ1 f).supNorm ≤ f.supNorm := by
  rw [HolderInterval.supNorm_eq_norm_toBoundedContinuousFunction,
    HolderInterval.supNorm_eq_norm_toBoundedContinuousFunction, projOp_def]
  have h1 : (HolderInterval.equivHolderSpace.symm
      (IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
        (HolderInterval.equivHolderSpace f))).toHolderSpace =
      IntervalSubdivision.uniformPiecewiseLinearCLM hab N hN hγ1
        (HolderInterval.equivHolderSpace f) := by
    simp only [HolderInterval.equivHolderSpace_symm_apply]
  have h2 : (HolderInterval.equivHolderSpace f).toBoundedContinuousFunction =
      f.toHolderSpace.toBoundedContinuousFunction := by
    simp only [HolderInterval.equivHolderSpace_apply]
  rw [h1, ← h2]
  exact IntervalSubdivision.norm_toBoundedContinuousFunction_uniformPiecewiseLinearCLM_le
    hab N hN hγ1 (HolderInterval.equivHolderSpace f)

/-- `γ`-Hölder seminorm stability of `projOp`: `[P_h f]_γ ≤ (1 + 2 ^ (1 - γ)) * [f]_γ`. -/
theorem projOp_seminorm_le {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : HolderInterval γ a b) :
    (projOp hab N hN hγ1 f).seminorm ≤ (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * f.seminorm := by
  rw [projOp_def]
  exact rawProj_seminorm_le hab N hN hγ1 f

/-- Operator norm bound for `projOp` on `HolderInterval γ a b`:
`‖P_h‖ ≤ 1 + 2 ^ (1 - γ)`. -/
theorem norm_projOp_le {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    ‖projOp (γ := γ) hab N hN hγ1‖ ≤ 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Since `P_h f` agrees with `f` at the left endpoint `a`, the anchored Hölder norm of
`P_h f - f` equals its `γ`-Hölder seminorm. -/
theorem norm_projOp_sub_eq_seminorm {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) :
    ‖projOp hab N hN hγ1 f - f‖ = (projOp hab N hN hγ1 f - f).seminorm := by
  have h0 : (projOp hab N hN hγ1 f - f) ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [HolderInterval.sub_apply]
    simpa only [IntervalSubdivision.uniform_pts, Fin.val_zero, CharP.cast_eq_zero, zero_mul,
      add_zero, sub_eq_zero] using projOp_apply_node hab N hN hγ1 f 0
  rw [HolderInterval.norm_eq_abs_left_add_seminorm hab.le, h0, abs_zero, zero_add]

end Projection

/-! ### 3. Cellwise Affine Structure, Nodal Bounds, and `projOpVanishing` -/

section CellwiseAndVanishing

/-- On each cell `[t_i, t_{i+1}]` of the uniform `N`-cell subdivision of `[a, b]`,
`projOp hab N hN hγ1 f` equals `AffineMap.lineMap` between its nodal values. -/
theorem projOp_apply_eq_lineMap {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) (i : Fin N) (t : Set.Icc a b)
    (ht : (t : ℝ) ∈ Set.Icc
      ((IntervalSubdivision.uniform hab.le N hN).pts i.castSucc)
      ((IntervalSubdivision.uniform hab.le N hN).pts i.succ)) :
    projOp hab N hN hγ1 f t =
      AffineMap.lineMap
        (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.castSucc,
          (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.castSucc⟩)
        (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.succ,
          (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.succ⟩)
        (((t : ℝ) - (IntervalSubdivision.uniform hab.le N hN).pts i.castSucc) /
          ((b - a) / N)) := by
  let P := IntervalSubdivision.uniform hab.le N hN
  let i' : Fin P.n := i
  have hti' : (t : ℝ) ∈ Set.Icc (P.pts i'.castSucc) (P.pts i'.succ) := ht
  have hlen : P.pts i'.succ - P.pts i'.castSucc = (b - a) / N :=
    IntervalSubdivision.uniform_cell_length hab.le N hN i
  rw [projOp_apply]
  change P.piecewiseLinear (fun x ↦ f (Set.projIcc a b hab.le x)) t = _
  rw [P.piecewiseLinear_eq_lineMap _ i' hti', Set.projIcc_of_mem hab.le (P.pts_mem_Icc i'.castSucc),
    Set.projIcc_of_mem hab.le (P.pts_mem_Icc i'.succ), hlen]
  rfl

/-- On each cell `[t_i, t_{i+1}]`, `projOp hab N hN hγ1 f t` is bounded below by the minimum of the
endpoint values `f(t_i)` and `f(t_{i+1})`. -/
theorem projOp_apply_ge_min_nodes {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) (i : Fin N) (t : Set.Icc a b)
    (ht : (t : ℝ) ∈ Set.Icc
      ((IntervalSubdivision.uniform hab.le N hN).pts i.castSucc)
      ((IntervalSubdivision.uniform hab.le N hN).pts i.succ)) :
    min
      (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.castSucc,
        (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.castSucc⟩)
      (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.succ,
        (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.succ⟩) ≤
      projOp hab N hN hγ1 f t := by
  let P := IntervalSubdivision.uniform hab.le N hN
  let i' : Fin P.n := i
  let y₀ := f ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩
  let y₁ := f ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩
  let r := ((t : ℝ) - P.pts i.castSucc) / ((b - a) / N)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have hr' := P.subintervalRatio_mem_Icc i' ht
    have hlen : P.pts i'.succ - P.pts i'.castSucc = (b - a) / N :=
      IntervalSubdivision.uniform_cell_length hab.le N hN i
    change ((t : ℝ) - P.pts i'.castSucc) / (P.pts i'.succ - P.pts i'.castSucc) ∈ _ at hr'
    rwa [hlen] at hr'
  rw [projOp_apply_eq_lineMap hab N hN hγ1 f i t ht, AffineMap.lineMap_apply_module,
    smul_eq_mul, smul_eq_mul]
  change min y₀ y₁ ≤ (1 - r) * y₀ + r * y₁
  have hmin0 : min y₀ y₁ ≤ y₀ := min_le_left _ _
  have hmin1 : min y₀ y₁ ≤ y₁ := min_le_right _ _
  calc
    min y₀ y₁ = (1 - r) * min y₀ y₁ + r * min y₀ y₁ := by ring
    _ ≤ (1 - r) * y₀ + r * y₁ :=
      add_le_add (mul_le_mul_of_nonneg_left hmin0 (sub_nonneg.mpr hr.2))
        (mul_le_mul_of_nonneg_left hmin1 hr.1)

/-- On each cell `[t_i, t_{i+1}]`, `projOp hab N hN hγ1 f t` is bounded above by the maximum of the
endpoint values `f(t_i)` and `f(t_{i+1})`. -/
theorem projOp_apply_le_max_nodes {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) (i : Fin N) (t : Set.Icc a b)
    (ht : (t : ℝ) ∈ Set.Icc
      ((IntervalSubdivision.uniform hab.le N hN).pts i.castSucc)
      ((IntervalSubdivision.uniform hab.le N hN).pts i.succ)) :
    projOp hab N hN hγ1 f t ≤
      max
        (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.castSucc,
          (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.castSucc⟩)
        (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.succ,
          (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.succ⟩) := by
  let P := IntervalSubdivision.uniform hab.le N hN
  let i' : Fin P.n := i
  let y₀ := f ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩
  let y₁ := f ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩
  let r := ((t : ℝ) - P.pts i.castSucc) / ((b - a) / N)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have hr' := P.subintervalRatio_mem_Icc i' ht
    have hlen : P.pts i'.succ - P.pts i'.castSucc = (b - a) / N :=
      IntervalSubdivision.uniform_cell_length hab.le N hN i
    change ((t : ℝ) - P.pts i'.castSucc) / (P.pts i'.succ - P.pts i'.castSucc) ∈ _ at hr'
    rwa [hlen] at hr'
  rw [projOp_apply_eq_lineMap hab N hN hγ1 f i t ht, AffineMap.lineMap_apply_module,
    smul_eq_mul, smul_eq_mul]
  change (1 - r) * y₀ + r * y₁ ≤ max y₀ y₁
  have hmax0 : y₀ ≤ max y₀ y₁ := le_max_left _ _
  have hmax1 : y₁ ≤ max y₀ y₁ := le_max_right _ _
  calc
    (1 - r) * y₀ + r * y₁ ≤ (1 - r) * max y₀ y₁ + r * max y₀ y₁ :=
      add_le_add (mul_le_mul_of_nonneg_left hmax0 (sub_nonneg.mpr hr.2))
        (mul_le_mul_of_nonneg_left hmax1 hr.1)
    _ = max y₀ y₁ := by ring

/-- If `f` is nonnegative at all grid nodes of the uniform `N`-cell subdivision, then
`projOp hab N hN hγ1 f` is nonnegative everywhere on `[a, b]`. -/
theorem projOp_nonneg_of_nodes {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) {f : HolderInterval γ a b}
    (hf : ∀ j : Fin (N + 1),
      0 ≤ f ⟨(IntervalSubdivision.uniform hab.le N hN).pts j,
        (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc j⟩)
    (t : Set.Icc a b) : 0 ≤ projOp hab N hN hγ1 f t := by
  obtain ⟨i, hti⟩ := (IntervalSubdivision.uniform hab.le N hN).exists_mem_Icc t.2
  exact (le_min (hf i.castSucc) (hf i.succ)).trans
    (projOp_apply_ge_min_nodes hab N hN hγ1 f i t hti)

/-- A function `f : HolderInterval γ a b` is a fixed point of `projOp hab N hN hγ1` if and only
if it is affine on every closed cell `[t_i, t_{i+1}]` of the uniform `N`-cell subdivision. -/
theorem projOp_eq_self_iff_affineOnCells {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N)
    {γ : ℝ≥0} (hγ1 : γ ≤ 1) (f : HolderInterval γ a b) :
    projOp hab N hN hγ1 f = f ↔
      ∀ i : Fin N, ∀ t : Set.Icc a b,
        (t : ℝ) ∈ Set.Icc
          ((IntervalSubdivision.uniform hab.le N hN).pts i.castSucc)
          ((IntervalSubdivision.uniform hab.le N hN).pts i.succ) →
        f t = AffineMap.lineMap
          (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.castSucc,
            (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.castSucc⟩)
          (f ⟨(IntervalSubdivision.uniform hab.le N hN).pts i.succ,
            (IntervalSubdivision.uniform hab.le N hN).pts_mem_Icc i.succ⟩)
          (((t : ℝ) - (IntervalSubdivision.uniform hab.le N hN).pts i.castSucc) /
            ((b - a) / N)) := by
  constructor
  · intro hf i t ht
    have hline := projOp_apply_eq_lineMap hab N hN hγ1 f i t ht
    rw [hf] at hline
    exact hline
  · intro hcell
    refine HolderInterval.ext fun t ↦ ?_
    obtain ⟨i, hti⟩ := (IntervalSubdivision.uniform hab.le N hN).exists_mem_Icc t.2
    rw [projOp_apply_eq_lineMap hab N hN hγ1 f i t hti, ← hcell i t hti]

/-- `projOp` preserves `vanishingSubspace γ a b hab.le`. -/
theorem projOp_mem_vanishingSubspace {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) {f : HolderInterval γ a b}
    (hf : f ∈ vanishingSubspace γ a b hab.le) :
    projOp hab N hN hγ1 f ∈ vanishingSubspace γ a b hab.le := by
  rw [mem_vanishingSubspace_iff] at hf ⊢
  refine ⟨?_, ?_⟩
  · rw [projOp_apply, IntervalSubdivision.piecewiseLinear_left,
      Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le), hf.1]
  · rw [projOp_apply, IntervalSubdivision.piecewiseLinear_right,
      Set.projIcc_of_mem hab.le (Set.right_mem_Icc.mpr hab.le), hf.2]

/-- Restriction of `projOp` to the closed boundary-vanishing subspace `vanishingSubspace`
($H_0^\gamma[a, b]$). -/
def projOpVanishing {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    vanishingSubspace γ a b hab.le →L[ℝ] vanishingSubspace γ a b hab.le :=
  ((projOp hab N hN hγ1).comp (vanishingSubspace γ a b hab.le).subtypeL).codRestrict
    (vanishingSubspace γ a b hab.le)
    fun f ↦ projOp_mem_vanishingSubspace hab N hN hγ1 f.2

@[simp, grind =]
theorem projOpVanishing_apply {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) (f : vanishingSubspace γ a b hab.le) :
    (projOpVanishing hab N hN hγ1 f : HolderInterval γ a b) =
      projOp hab N hN hγ1 (f : HolderInterval γ a b) := rfl

/-- `projOpVanishing` is an idempotent projection operator on `vanishingSubspace γ a b hab.le`. -/
theorem projOpVanishing_comp_self {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) :
    (projOpVanishing (γ := γ) hab N hN hγ1).comp (projOpVanishing hab N hN hγ1) =
      projOpVanishing hab N hN hγ1 := by
  ext f t
  simp only [ContinuousLinearMap.comp_apply, projOpVanishing_apply]
  exact DFunLike.congr_fun
    (DFunLike.congr_fun (projOp_comp_self hab N hN hγ1) (f : HolderInterval γ a b)) t

/-- Operator norm bound for `projOpVanishing` on `vanishingSubspace γ a b hab.le`:
`‖P_h‖ ≤ 1 + 2 ^ (1 - γ)`. -/
theorem norm_projOpVanishing_le {a b : ℝ} (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (hγ1 : γ ≤ 1) :
    ‖projOpVanishing (γ := γ) hab N hN hγ1‖ ≤ 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  change ‖(projOpVanishing hab N hN hγ1 f : HolderInterval γ a b)‖ ≤
    (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * ‖(f : HolderInterval γ a b)‖
  rw [projOpVanishing_apply]
  exact ((projOp hab N hN hγ1).le_opNorm (f : HolderInterval γ a b)).trans
    (mul_le_mul_of_nonneg_right (norm_projOp_le hab N hN hγ1) (norm_nonneg _))

end CellwiseAndVanishing

/-! ### 4. Uniform ($L^\infty$) Projection Error Bounds on `[0, 1]` -/

section SupremumError

private lemma holderOnWith_projIcc {γ : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (u : HolderInterval γ a b) :
    HolderOnWith (nnHolderNorm γ (u : Set.Icc a b → ℝ)) γ
      (fun x ↦ u (Set.projIcc a b hab x)) (Set.Icc a b) :=
  HolderOnWith.of_dist_le fun s hs t ht ↦ by
    rw [Set.projIcc_of_mem hab hs, Set.projIcc_of_mem hab ht]
    exact u.holderWith.dist_le ⟨s, hs⟩ ⟨t, ht⟩

/-- Uniform ($L^\infty$) projection error bound on `HolderInterval γ 0 1` (`0 < γ ≤ 1`):
`‖P_h u - u‖_∞ ≤ 2 ^ (-γ) * (1 / N) ^ γ * ‖u‖`. -/
theorem supNorm_projOp_sub_le_k0 {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (N : ℕ) (hN : 0 < N) (u : HolderInterval γ 0 1) :
    (projOp zero_lt_one N hN hγ1 u - u).supNorm ≤
      (2 : ℝ) ^ (-(γ : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ) * ‖u‖ := by
  let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
  let uExt : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have huExt : HolderOnWith (nnHolderNorm γ (u : Set.Icc (0 : ℝ) 1 → ℝ)) γ uExt (Set.Icc 0 1) :=
    holderOnWith_projIcc zero_le_one u
  refine (projOp zero_lt_one N hN hγ1 u - u).supNorm_le (by positivity) fun t ↦ ?_
  have hpt : |(projOp zero_lt_one N hN hγ1 u - u) t| = ‖P.piecewiseLinear uExt t - uExt t‖ := by
    rw [HolderInterval.sub_apply, projOp_apply, Real.norm_eq_abs]
    dsimp only [uExt, P]
    rw [Set.projIcc_of_mem zero_le_one t.2]
  have hbd := IntervalSubdivision.norm_piecewiseLinear_sub_le_of_holderOnWith
    zero_lt_one P hγ0 hγ1 huExt t.2
  have hmesh : P.mesh = 1 / (N : ℝ) := by
    dsimp only [P]
    rw [IntervalSubdivision.mesh_uniform, sub_zero]
  have hsem : (nnHolderNorm γ (u : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤ ‖u‖ := by
    rw [← u.seminorm_def]
    exact u.seminorm_le_norm zero_le_one
  rw [hpt]
  calc
    ‖P.piecewiseLinear uExt t - uExt t‖
        ≤ (2 : ℝ) ^ (-(γ : ℝ)) * (nnHolderNorm γ (u : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
            P.mesh ^ (γ : ℝ) := hbd
    _ = (2 : ℝ) ^ (-(γ : ℝ)) * (nnHolderNorm γ (u : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
          (1 / (N : ℝ)) ^ (γ : ℝ) := by rw [hmesh]
    _ ≤ (2 : ℝ) ^ (-(γ : ℝ)) * ‖u‖ * (1 / (N : ℝ)) ^ (γ : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (-(γ : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ) * ‖u‖ := by ring

/-- Uniform ($L^\infty$) projection error bound on `C1HolderInterval γ zero_lt_one` (`0 < γ ≤ 1`):
`‖P_h u - u‖_∞ ≤ 2 ^ (-2) * (1 / N) ^ (1 + γ) * ‖u‖`. -/
theorem supNorm_projOp_sub_le_k1 {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (N : ℕ) (hN : 0 < N) (u : C1HolderInterval γ (zero_lt_one' ℝ)) :
    (projOp zero_lt_one N hN hγ1 u.toFun - u.toFun).supNorm ≤
      (2 : ℝ) ^ (-2 : ℝ) * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) * ‖u‖ := by
  let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
  let uExt : ℝ → ℝ := fun x ↦ u.toFun (Set.projIcc 0 1 zero_le_one x)
  let u'Ext : ℝ → ℝ := fun x ↦ u.derivFun (Set.projIcc 0 1 zero_le_one x)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt uExt (u'Ext t) (Set.Icc 0 1) t := fun t ht ↦ by
    simpa only [u'Ext, Set.projIcc_of_mem zero_le_one ht] using u.hasDerivWithinAt t ht
  have hu'Ext : HolderOnWith (nnHolderNorm γ (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ)) γ u'Ext
      (Set.Icc 0 1) := holderOnWith_projIcc zero_le_one u.derivFun
  refine (projOp zero_lt_one N hN hγ1 u.toFun - u.toFun).supNorm_le (by positivity) fun t ↦ ?_
  have hpt : |(projOp zero_lt_one N hN hγ1 u.toFun - u.toFun) t| =
      ‖P.piecewiseLinear uExt t - uExt t‖ := by
    rw [HolderInterval.sub_apply, projOp_apply, Real.norm_eq_abs]
    dsimp only [uExt, P]
    rw [Set.projIcc_of_mem zero_le_one t.2]
  have hbd := IntervalSubdivision.norm_piecewiseLinear_sub_le_of_hasDerivWithinAt_holderOnWith
    zero_lt_one P hγ0 hderiv hu'Ext t.2
  have hmesh : P.mesh = 1 / (N : ℝ) := by
    dsimp only [P]
    rw [IntervalSubdivision.mesh_uniform, sub_zero]
  have hsem : (nnHolderNorm γ (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤ ‖u‖ := by
    rw [← u.derivFun.seminorm_def]
    exact (u.derivFun.seminorm_le_norm zero_le_one).trans u.norm_derivFun_le
  rw [hpt]
  calc
    ‖P.piecewiseLinear uExt t - uExt t‖
        ≤ (2 : ℝ) ^ (-2 : ℝ) * (nnHolderNorm γ (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
            P.mesh ^ (1 + (γ : ℝ)) := hbd
    _ = (2 : ℝ) ^ (-2 : ℝ) * (nnHolderNorm γ (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
          (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) := by rw [hmesh]
    _ ≤ (2 : ℝ) ^ (-2 : ℝ) * ‖u‖ * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (-2 : ℝ) * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) * ‖u‖ := by ring

end SupremumError

/-! ### 5. Hölder-Norm Projection Error Bounds on `[0, 1]` -/

section HolderError

/-- `γ`-Hölder norm projection error bound for `u : HolderInterval β 0 1` (`0 < γ ≤ β ≤ 1`):
`‖P_h u - u‖_γ ≤ 2 ^ (2 - γ) * (1 / N) ^ (β - γ) * ‖u‖_β`. -/
theorem norm_projOp_sub_le_k0 {γ β : ℝ≥0} (hγ0 : 0 < γ) (hγβ : γ ≤ β) (hβ1 : β ≤ 1)
    (N : ℕ) (hN : 0 < N) (u : HolderInterval β 0 1) :
    ‖projOp zero_lt_one N hN (hγβ.trans hβ1) (HolderInterval.ofExponentLe hγβ u) -
        HolderInterval.ofExponentLe hγβ u‖ ≤
      (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 / (N : ℝ)) ^ ((β : ℝ) - γ) * ‖u‖ := by
  let v := HolderInterval.ofExponentLe hγβ u
  let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
  let uExt : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have huExt := holderOnWith_projIcc zero_le_one u
  have hhold := IntervalSubdivision.holderOnWith_piecewiseLinear_sub_of_holderOnWith
    zero_lt_one P hγ0 hγβ hβ1 huExt
  have heq : ((projOp zero_lt_one N hN (hγβ.trans hβ1) v - v : HolderInterval γ 0 1) :
      Set.Icc (0 : ℝ) 1 → ℝ) =
      (Set.Icc (0 : ℝ) 1).domRestrict (P.piecewiseLinear uExt - uExt) := by
    ext t
    rw [HolderInterval.sub_apply, projOp_apply, Set.domRestrict_apply, Pi.sub_apply]
    have hcongr : P.piecewiseLinear (fun x ↦ v (Set.projIcc 0 1 zero_le_one x)) =
        P.piecewiseLinear uExt := by
      refine piecewiseLinear_congr_pts P fun j ↦ ?_
      dsimp only [v, uExt]
      rw [HolderInterval.ofExponentLe_apply]
    rw [hcongr]
    dsimp only [v, uExt]
    rw [HolderInterval.ofExponentLe_apply, Set.projIcc_of_mem zero_le_one t.2]
  have hnn : nnHolderNorm γ ((projOp zero_lt_one N hN (hγβ.trans hβ1) v - v :
      HolderInterval γ 0 1) : Set.Icc (0 : ℝ) 1 → ℝ) ≤
      ⟨2 ^ (2 - (γ : ℝ)), by positivity⟩ * nnHolderNorm β (u : Set.Icc (0 : ℝ) 1 → ℝ) *
        ⟨P.mesh ^ ((β : ℝ) - γ), Real.rpow_nonneg P.mesh_nonneg _⟩ := by
    rw [heq]
    exact hhold.holderWith.nnholderNorm_le
  have hmesh : P.mesh = 1 / (N : ℝ) := by
    dsimp only [P]
    rw [IntervalSubdivision.mesh_uniform, sub_zero]
  have hsem : (nnHolderNorm β (u : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤ ‖u‖ := by
    rw [← u.seminorm_def]
    exact u.seminorm_le_norm zero_le_one
  have hle : (projOp zero_lt_one N hN (hγβ.trans hβ1) v - v).seminorm ≤
      (2 : ℝ) ^ (2 - (γ : ℝ)) * (nnHolderNorm β (u : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
        (1 / (N : ℝ)) ^ ((β : ℝ) - γ) := by
    rw [HolderInterval.seminorm_def, ← hmesh]
    exact NNReal.coe_le_coe.mpr hnn
  rw [norm_projOp_sub_eq_seminorm zero_lt_one N hN (hγβ.trans hβ1) v]
  calc
    (projOp zero_lt_one N hN (hγβ.trans hβ1) v - v).seminorm
        ≤ (2 : ℝ) ^ (2 - (γ : ℝ)) * (nnHolderNorm β (u : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
            (1 / (N : ℝ)) ^ ((β : ℝ) - γ) := hle
    _ ≤ (2 : ℝ) ^ (2 - (γ : ℝ)) * ‖u‖ * (1 / (N : ℝ)) ^ ((β : ℝ) - γ) := by gcongr
    _ = (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 / (N : ℝ)) ^ ((β : ℝ) - γ) * ‖u‖ := by ring

/-- `γ`-Hölder norm projection error bound for `u : C1HolderInterval β zero_lt_one`
(`0 < β`, `0 < γ ≤ 1`): `‖P_h u - u‖_γ ≤ 2 ^ (1 - γ) * (1 / N) ^ (1 + β - γ) * ‖u‖_{1,β}`. -/
theorem norm_projOp_sub_le_k1 {γ β : ℝ≥0} (hβ0 : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (N : ℕ) (hN : 0 < N) (u : C1HolderInterval β (zero_lt_one' ℝ)) :
    ‖projOp zero_lt_one N hN hγ1 (u.toHolderInterval hγ0 hγ1) - u.toHolderInterval hγ0 hγ1‖ ≤
      (2 : ℝ) ^ (1 - (γ : ℝ)) * (1 / (N : ℝ)) ^ (1 + (β : ℝ) - γ) * ‖u‖ := by
  let v := u.toHolderInterval hγ0 hγ1
  let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
  let uExt : ℝ → ℝ := fun x ↦ u.toFun (Set.projIcc 0 1 zero_le_one x)
  let u'Ext : ℝ → ℝ := fun x ↦ u.derivFun (Set.projIcc 0 1 zero_le_one x)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt uExt (u'Ext t) (Set.Icc 0 1) t := fun t ht ↦ by
    simpa only [u'Ext, Set.projIcc_of_mem zero_le_one ht] using u.hasDerivWithinAt t ht
  have hu'Ext := holderOnWith_projIcc zero_le_one u.derivFun
  have hhold :=
    IntervalSubdivision.holderOnWith_piecewiseLinear_sub_of_hasDerivWithinAt_holderOnWith
      zero_lt_one P hβ0 hγ0 hγ1 hderiv hu'Ext
  have heq : ((projOp zero_lt_one N hN hγ1 v - v : HolderInterval γ 0 1) :
      Set.Icc (0 : ℝ) 1 → ℝ) =
      (Set.Icc (0 : ℝ) 1).domRestrict (P.piecewiseLinear uExt - uExt) := by
    ext t
    rw [HolderInterval.sub_apply, projOp_apply, Set.domRestrict_apply, Pi.sub_apply]
    have hcongr : P.piecewiseLinear (fun x ↦ v (Set.projIcc 0 1 zero_le_one x)) =
        P.piecewiseLinear uExt := by
      refine piecewiseLinear_congr_pts P fun j ↦ ?_
      dsimp only [v, uExt]
      rw [C1HolderInterval.toHolderInterval_apply, C1HolderInterval.toFun_apply]
    rw [hcongr]
    dsimp only [v, uExt]
    rw [C1HolderInterval.toHolderInterval_apply, C1HolderInterval.toFun_apply,
      Set.projIcc_of_mem zero_le_one t.2]
  have hnn : nnHolderNorm γ ((projOp zero_lt_one N hN hγ1 v - v :
      HolderInterval γ 0 1) : Set.Icc (0 : ℝ) 1 → ℝ) ≤
      ⟨2 ^ (1 - (γ : ℝ)), by positivity⟩ *
        nnHolderNorm β (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) *
        ⟨P.mesh ^ (1 + (β : ℝ) - γ), Real.rpow_nonneg P.mesh_nonneg _⟩ := by
    rw [heq]
    exact hhold.holderWith.nnholderNorm_le
  have hmesh : P.mesh = 1 / (N : ℝ) := by
    dsimp only [P]
    rw [IntervalSubdivision.mesh_uniform, sub_zero]
  have hsem : (nnHolderNorm β (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤ ‖u‖ := by
    rw [← u.derivFun.seminorm_def]
    exact (u.derivFun.seminorm_le_norm zero_le_one).trans u.norm_derivFun_le
  have hle : (projOp zero_lt_one N hN hγ1 v - v).seminorm ≤
      (2 : ℝ) ^ (1 - (γ : ℝ)) * (nnHolderNorm β (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
        (1 / (N : ℝ)) ^ (1 + (β : ℝ) - γ) := by
    rw [HolderInterval.seminorm_def, ← hmesh]
    exact NNReal.coe_le_coe.mpr hnn
  rw [norm_projOp_sub_eq_seminorm zero_lt_one N hN hγ1 v]
  calc
    (projOp zero_lt_one N hN hγ1 v - v).seminorm
        ≤ (2 : ℝ) ^ (1 - (γ : ℝ)) * (nnHolderNorm β (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) *
            (1 / (N : ℝ)) ^ (1 + (β : ℝ) - γ) := hle
    _ ≤ (2 : ℝ) ^ (1 - (γ : ℝ)) * ‖u‖ * (1 / (N : ℝ)) ^ (1 + (β : ℝ) - γ) := by gcongr
    _ = (2 : ℝ) ^ (1 - (γ : ℝ)) * (1 / (N : ℝ)) ^ (1 + (β : ℝ) - γ) * ‖u‖ := by ring

/-- Same-exponent specialization (`β = γ`) of `norm_projOp_sub_le_k1`: for
`u : C1HolderInterval γ zero_lt_one` (`0 < γ ≤ 1`),
`‖P_h u - u‖_γ ≤ 2 ^ (1 - γ) * (1 / N) * ‖u‖_{1,γ}`. -/
theorem norm_projOp_sub_le_k1_self {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (N : ℕ) (hN : 0 < N) (u : C1HolderInterval γ (zero_lt_one' ℝ)) :
    ‖projOp zero_lt_one N hN hγ1 u.toFun - u.toFun‖ ≤
      (2 : ℝ) ^ (1 - (γ : ℝ)) * (1 / (N : ℝ)) * ‖u‖ := by
  have h := norm_projOp_sub_le_k1 hγ0 hγ0 hγ1 N hN u
  rw [C1HolderInterval.toHolderInterval_self hγ0 hγ1] at h
  simpa only [add_sub_cancel_right, Real.rpow_one] using h

end HolderError

end Papers.arxiv_2502_15324

end
