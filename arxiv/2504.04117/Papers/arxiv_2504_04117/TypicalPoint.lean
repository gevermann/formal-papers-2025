module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Convex.LowerDiniSubgradient
public import PaperLib.Analysis.Normed.AnnulusInterpolation
public import PaperLib.Topology.Baire.BanachMazurGame
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Extreme Non-Differentiability at a Typical Point of a Set

Formalization of Sections 2 and 3 (including the first main theorem and its Euclidean unit-cube
corollary) of Michael Dymond and Olga Maleva, *Extreme non-differentiability of typical Lipschitz
mappings* (`arXiv:2504.04117`).

## Main declarations

- `LipOneMap`, `isClosed_lipOneSet`, `LipOneMap.ofLipschitzWith`, `LipOneMap.ofLipschitzOnWith`:
  space $\mathrm{Lip}_1(Q, Y)$ with the supremum metric, closedness, completeness, and
  constructors.
- `approxDerivRatio`, `approxDerivSet`, `approxDerivSetOn`, `approxDerivSetOn_subset_closedBall`,
  `approxDerivSet_of_hasFDerivAt`, `not_hasGateauxDerivAt_of_two_mem_approxDerivSet`,
  `not_differentiableAt_of_two_mem_approxDerivSet`: $\mathcal{D}_f(x)$ and its differentiability
  properties.
- `isClosed_approxDerivSet`, `isClosed_approxDerivSetOn`, `isSeparable_approxDerivSet`,
  `isSeparable_approxDerivSetOn`: closedness and separability of $\mathcal{D}_f(x)$.
- `lowerDiniDeriv_le_of_mem_approxDerivSet`, `lowerDiniSubdiff_eq_empty_of_mem_approxDerivSet`,
  `lowerDiniSubdiff_eq_empty_of_sphere_subset_approxDerivSet`, `approxDerivSet_neg_norm_zero`:
  comparison of $\mathcal{D}_f(x)$ with the lower Dini directional derivative `lowerDiniDeriv` and
  Dini subgradient `lowerDiniSubdiff`, the Hahn--Banach dual-sphere criterion, and non-converse for
  $y \mapsto -\|y\|$.
- `exists_lipOneMap_dist_lt_and_apply_add_eq`,
  `exists_monotone_uniformlySeparated_dense_subset`,
  `mem_residual_single_op_approxDerivSetOn`: simultaneous perturbation on uniformly separated sets,
  nested separated exhaustion, and single-operator Banach--Mazur residuality.
- `mem_residual_typical_nonsep`, `mem_residual_nondiff_unitCube`:
  residual extreme non-differentiability on $E \subseteq \mathrm{Int}\,Q$ and unit-cube corollary.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{thm:typical_nonsep}`: `mem_residual_typical_nonsep`.
  - `\label{eq:Dfx}`: `approxDerivRatio`, `approxDerivSet`, `approxDerivSetOn`,
    `approxDerivSetOn_subset_closedBall`, `approxDerivSet_subset_closedBall`,
    `approxDerivSet_of_hasFDerivAt`, `not_hasGateauxDerivAt_of_two_mem_approxDerivSet`,
    `not_gateauxDifferentiableAt_of_two_mem_approxDerivSet`,
    `not_differentiableAt_of_two_mem_approxDerivSet`,
    `not_differentiableWithinAt_of_two_mem_approxDerivSetOn`.
  - `\label{sec2.1}`: `Metric.IsSeparatedBy` and `Metric.IsUniformlySeparated` (in
    `PaperLib.Topology.MetricSpace.SeparatedSet`).
  - `\label{lemma:Df_separable}`: `isClosed_approxDerivSetOn`, `isSeparable_approxDerivSetOn`,
    `isClosed_approxDerivSet`, `isSeparable_approxDerivSet`.
  - `\label{lemma:Dini}`: `lowerDiniDeriv_le_of_mem_approxDerivSet`,
    `lowerDiniSubdiff_eq_empty_of_mem_approxDerivSet` (on `lowerDiniDeriv` and `lowerDiniSubdiff`
    from `PaperLib.Analysis.Convex.LowerDiniSubgradient`).
  - `td25.tex`, lines 299--307: `lowerDiniSubdiff_eq_empty_of_sphere_subset_approxDerivSet`,
    `approxDerivSet_neg_norm_zero` (together with `lowerDiniSubdiff_neg_norm_zero` from
    `PaperLib.Analysis.Convex.LowerDiniSubgradient`).
  - `\label{cor}`: `euclideanUnitCube`, `euclideanOpenUnitCube`, `isBounded_euclideanUnitCube`,
    `euclideanOpenUnitCube_subset_interior`, `mem_residual_nondiff_unitCube`.
  - `\label{sec:Lip}`: `lipOneSet`, `isClosed_lipOneSet`, `LipOneMap`,
    `LipOneMap.instCompleteSpace`, `LipOneMap.ofLipschitzWith`, `LipOneMap.ofLipschitzOnWith`.
  - `\label{lemma:general}`: `annulusInterp` and `exists_annulusInterp` (in
    `PaperLib.Analysis.Normed.AnnulusInterpolation`).
  - `\label{lemma:PlayerII_nonsep-1}`: `exists_lipOneMap_dist_lt_and_apply_add_eq`.
  - `\label{lemma:Gamma1}`: `exists_monotone_uniformlySeparated_dense_subset`.
  - `\label{lemma:BMgame1}`: `mem_residual_single_op_approxDerivSetOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2504_04117

/-! ### 1. The Space $\mathrm{Lip}_1(Q, Y)$ with the Supremum Metric -/

section LipOneMap
variable {X : Type*} [NormedAddCommGroup X]

/-- The subset of bounded continuous mappings $Q \to Y$ that are $1$-Lipschitz. -/
def lipOneSet (Q : Set X) (Y : Type*) [NormedAddCommGroup Y] : Set (Q →ᵇ Y) :=
  {f : Q →ᵇ Y | LipschitzWith 1 f}
theorem lipOneSet_def (Q : Set X) (Y : Type*) [NormedAddCommGroup Y] :
    lipOneSet Q Y = {f : Q →ᵇ Y | LipschitzWith 1 f} := rfl
@[simp, grind =] theorem mem_lipOneSet_iff {Y : Type*} [NormedAddCommGroup Y] {Q : Set X}
    {f : Q →ᵇ Y} : f ∈ lipOneSet Q Y ↔ LipschitzWith 1 f := Iff.rfl

/-- `lipOneSet Q Y` is closed in the supremum norm topology on `Q →ᵇ Y`. -/
theorem isClosed_lipOneSet (Q : Set X) (Y : Type*) [NormedAddCommGroup Y] :
    IsClosed (lipOneSet Q Y) := by
  have heq : lipOneSet Q Y = ⋂ (x : Q) (y : Q), {f : Q →ᵇ Y | dist (f x) (f y) ≤ dist x y} := by
    ext f; simp [mem_lipOneSet_iff, lipschitzWith_iff_dist_le_mul]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le (continuous_dist.comp
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.prodMk
      (BoundedContinuousFunction.lipschitz_eval_const y).continuous)) continuous_const

/-- The space $\mathrm{Lip}_1(Q, Y)$ of $1$-Lipschitz bounded continuous mappings from
$Q \subseteq X$ into $Y$, equipped with the supremum metric `dist f g = ‖f.1 - g.1‖`. -/
abbrev LipOneMap (Q : Set X) (Y : Type*) [NormedAddCommGroup Y] : Type _ :=
  {f : Q →ᵇ Y // LipschitzWith 1 f}

namespace LipOneMap
variable {Y : Type*} [NormedAddCommGroup Y] {Q : Set X}

/-- Coercion of `f : LipOneMap Q Y` to a function `Q → Y`. -/
instance instFunLike : FunLike (LipOneMap Q Y) Q Y where
  coe f := ⇑f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.ext _ _ (congrFun h))
@[simp, grind =] theorem coe_val (f : LipOneMap Q Y) : ⇑f.1 = ⇑f := rfl
@[simp, grind =] theorem val_apply (f : LipOneMap Q Y) (x : Q) : f.1 x = f x := rfl
@[simp, grind =] theorem mk_apply (f : Q →ᵇ Y) (hf : LipschitzWith 1 f) (x : Q) :
    (⟨f, hf⟩ : LipOneMap Q Y) x = f x := rfl

/-- Every element of `LipOneMap Q Y` is $1$-Lipschitz on `Q`. -/
protected theorem lipschitzWith (f : LipOneMap Q Y) : LipschitzWith 1 f := f.2
/-- Pointwise distance bound `dist (f x) (f y) ≤ dist x y` for `f : LipOneMap Q Y`. -/
protected theorem dist_le (f : LipOneMap Q Y) (x y : Q) : dist (f x) (f y) ≤ dist x y := by
  simpa using f.2.dist_le_mul x y
/-- Pointwise norm difference bound `‖f x - f y‖ ≤ ‖(x : X) - y‖` for `f : LipOneMap Q Y`. -/
protected theorem norm_sub_le (f : LipOneMap Q Y) (x y : Q) : ‖f x - f y‖ ≤ ‖(x : X) - y‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← Subtype.dist_eq]; exact f.dist_le x y

/-- Constant $1$-Lipschitz map on `Q` with value `c : Y`. -/
def const (Q : Set X) (c : Y) : LipOneMap Q Y :=
  ⟨BoundedContinuousFunction.const Q c, (LipschitzWith.const c).weaken zero_le_one⟩
@[simp, grind =] theorem const_apply (c : Y) (x : Q) : const Q c x = c := rfl
/-- The zero $1$-Lipschitz mapping on `Q`. -/
instance instZero : Zero (LipOneMap Q Y) := ⟨⟨0, LipschitzWith.mk_one fun _ _ ↦ by simp⟩⟩
/-- `LipOneMap Q Y` is inhabited by `0`. -/
instance instInhabited : Inhabited (LipOneMap Q Y) := ⟨0⟩
theorem val_zero : (0 : LipOneMap Q Y).1 = 0 := rfl
@[simp, grind =] theorem zero_apply (x : Q) : (0 : LipOneMap Q Y) x = 0 := rfl

/-- Completeness of $\mathrm{Lip}_1(Q, Y)$ under the supremum metric when $Y$ is a Banach space. -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (LipOneMap Q Y) :=
  (isClosed_lipOneSet Q Y).completeSpace_coe

/-- Supremum metric characterization of `dist` on `LipOneMap Q Y` as `‖f.1 - g.1‖`. -/
theorem dist_eq_norm (f g : LipOneMap Q Y) : dist f g = ‖f.1 - g.1‖ := _root_.dist_eq_norm f.1 g.1
/-- Pointwise distance between `f x` and `g x` is bounded by `dist f g`. -/
theorem dist_apply_le_dist (f g : LipOneMap Q Y) (x : Q) : dist (f x) (g x) ≤ dist f g :=
  BoundedContinuousFunction.dist_coe_le_dist x
/-- Pointwise norm difference `‖f x - g x‖` is bounded by `dist f g`. -/
theorem norm_sub_apply_le_dist (f g : LipOneMap Q Y) (x : Q) : ‖f x - g x‖ ≤ dist f g := by
  rw [← _root_.dist_eq_norm]; exact dist_apply_le_dist f g x

/-- Upper bound criterion for the supremum distance on `LipOneMap Q Y`. -/
theorem dist_le_iff {f g : LipOneMap Q Y} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ x : Q, ‖f x - g x‖ ≤ C := by
  rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le hC]
  simp_rw [_root_.dist_eq_norm, val_apply]

/-- Construct a `LipOneMap Q Y` from a $1$-Lipschitz map `f : Q → Y` on a bounded set `Q`. -/
noncomputable def ofLipschitzWith (hQ : Bornology.IsBounded Q) (f : Q → Y)
    (hf : LipschitzWith 1 f) : LipOneMap Q Y :=
  ⟨BoundedContinuousFunction.mkOfBound ⟨f, hf.continuous⟩ (Metric.diam Q) (fun x y ↦
      (hf.dist_le_mul x y).trans <| by
        simpa [Subtype.dist_eq] using Metric.dist_le_diam_of_mem hQ x.2 y.2), hf⟩
theorem ofLipschitzWith_def (hQ : Bornology.IsBounded Q) (f : Q → Y) (hf : LipschitzWith 1 f) :
    ofLipschitzWith hQ f hf =
      ⟨BoundedContinuousFunction.mkOfBound ⟨f, hf.continuous⟩ (Metric.diam Q) (fun x y ↦
          (hf.dist_le_mul x y).trans <| by
            simpa [Subtype.dist_eq] using Metric.dist_le_diam_of_mem hQ x.2 y.2), hf⟩ := rfl
@[simp, grind =] theorem ofLipschitzWith_apply (hQ : Bornology.IsBounded Q) (f : Q → Y)
    (hf : LipschitzWith 1 f) (x : Q) : ofLipschitzWith hQ f hf x = f x := rfl

/-- Construct a `LipOneMap Q Y` from `LipschitzOnWith 1 f Q` on a bounded set `Q`. -/
noncomputable def ofLipschitzOnWith (hQ : Bornology.IsBounded Q) (f : X → Y)
    (hf : LipschitzOnWith 1 f Q) : LipOneMap Q Y :=
  ofLipschitzWith hQ (Q.domRestrict f) hf.to_restrict
theorem ofLipschitzOnWith_def (hQ : Bornology.IsBounded Q) (f : X → Y)
    (hf : LipschitzOnWith 1 f Q) :
    ofLipschitzOnWith hQ f hf = ofLipschitzWith hQ (Q.domRestrict f) hf.to_restrict := rfl
@[simp, grind =] theorem ofLipschitzOnWith_apply (hQ : Bornology.IsBounded Q) (f : X → Y)
    (hf : LipschitzOnWith 1 f Q) (x : Q) : ofLipschitzOnWith hQ f hf x = f x := rfl

/-- Add a constant vector `c : Y` to `f : LipOneMap Q Y`. -/
def addConst (f : LipOneMap Q Y) (c : Y) : LipOneMap Q Y :=
  ⟨f.1 + BoundedContinuousFunction.const Q c, LipschitzWith.mk_one fun x y ↦ by
    change dist (f x + c) (f y + c) ≤ dist x y; rw [dist_add_right]; exact f.dist_le x y⟩
@[simp, grind =] theorem addConst_apply (f : LipOneMap Q Y) (c : Y) (x : Q) :
    f.addConst c x = f x + c := rfl
@[simp] theorem dist_addConst_addConst (f g : LipOneMap Q Y) (c : Y) :
    dist (f.addConst c) (g.addConst c) = dist f g := dist_add_right f.1 g.1 _

end LipOneMap
end LipOneMap

/-! ### 2. Derivative-Ratio Approximation Set $\mathcal{D}_f(x)$ and Basic Properties -/

section ApproxDerivSet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Extended-nonnegative-real supremum of difference-quotient errors of `f : X → Y` relative to a
continuous linear operator `T : X →L[ℝ] Y` on `Metric.closedBall 0 r` at scale `r : ℝ`. -/
noncomputable def approxDerivRatio (f : X → Y) (x : X) (T : X →L[ℝ] Y) (r : ℝ) : ℝ≥0∞ :=
  ⨆ u ∈ Metric.closedBall (0 : X) r, ENNReal.ofReal (‖f (x + u) - f x - T u‖ / r)
theorem approxDerivRatio_def (f : X → Y) (x : X) (T : X →L[ℝ] Y) (r : ℝ) :
    approxDerivRatio f x T r =
      ⨆ u ∈ Metric.closedBall (0 : X) r, ENNReal.ofReal (‖f (x + u) - f x - T u‖ / r) := rfl

/-- The set $\mathcal{D}_f(x)$ of continuous linear operators $T \in \mathcal{L}(X, Y)$ that
approximate $f : X \to Y$ at $x$ along arbitrarily small positive scales (`\eqref{eq:Dfx}`). -/
def approxDerivSet (f : X → Y) (x : X) : Set (X →L[ℝ] Y) :=
  {T | Filter.liminf (approxDerivRatio f x T) (𝓝[>] 0) = 0}
theorem approxDerivSet_def (f : X → Y) (x : X) :
    approxDerivSet f x = {T | Filter.liminf (approxDerivRatio f x T) (𝓝[>] 0) = 0} := rfl
@[simp, grind =] theorem mem_approxDerivSet_iff {f : X → Y} {x : X} {T : X →L[ℝ] Y} :
    T ∈ approxDerivSet f x ↔ Filter.liminf (approxDerivRatio f x T) (𝓝[>] 0) = 0 := Iff.rfl

/-- The set $\mathcal{D}_f(x)$ for `f : Q → Y` on `Q ⊆ X`, extending `f` by `0` outside `Q`. -/
noncomputable def approxDerivSetOn (Q : Set X) (f : Q → Y) (x : X) : Set (X →L[ℝ] Y) :=
  approxDerivSet (Function.extend Subtype.val f 0) x
theorem approxDerivSetOn_def (Q : Set X) (f : Q → Y) (x : X) :
    approxDerivSetOn Q f x = approxDerivSet (Function.extend Subtype.val f 0) x := rfl
@[simp, grind =] theorem mem_approxDerivSetOn_iff {Q : Set X} {f : Q → Y} {x : X} {T : X →L[ℝ] Y} :
    T ∈ approxDerivSetOn Q f x ↔
      Filter.liminf (approxDerivRatio (Function.extend Subtype.val f 0) x T) (𝓝[>] 0) = 0 := Iff.rfl

/-- Scale characterization of membership in `approxDerivSet f x`. -/
theorem mem_approxDerivSet_iff_forall_pos {f : X → Y} {x : X} {T : X →L[ℝ] Y} :
    T ∈ approxDerivSet f x ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ r ∈ Set.Ioo 0 δ,
        ∀ u ∈ Metric.closedBall (0 : X) r, ‖f (x + u) - f x - T u‖ ≤ ε * r := by
  rw [mem_approxDerivSet_iff, ← nonpos_iff_eq_zero]
  constructor
  · intro hlim ε hε δ hδ
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
      (lt_of_le_of_lt hlim (ENNReal.ofReal_pos.mpr hε))
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo 0 δ := eventually_nhdsWithin_iff.mpr <|
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hδ) fun r hr hr0 ↦
        ⟨hr0, by simpa [Real.dist_eq, abs_of_pos hr0] using hr⟩
    obtain ⟨r, hr_lt, hr_mem⟩ := (hfreq.and_eventually hev).exists
    exact ⟨r, hr_mem, fun u hu ↦ (div_le_iff₀ hr_mem.1).mp <|
      (ENNReal.ofReal_le_ofReal_iff hε.le).mp <|
        (le_iSup₂ (f := fun u (_ : u ∈ Metric.closedBall (0 : X) r) ↦
          ENNReal.ofReal (‖f (x + u) - f x - T u‖ / r)) u hu).trans hr_lt.le⟩
  · intro h
    refine le_of_forall_gt fun c hc ↦ ?_
    have hc_pos : 0 < c := bot_lt_iff_ne_bot.mpr (ne_of_gt hc)
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < c := by
      rcases eq_or_ne c ⊤ with rfl | hc_top
      · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
      · have hpos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top
        exact ⟨c.toReal / 2, half_pos hpos,
          ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)).trans_eq
            (ENNReal.ofReal_toReal hc_top)⟩
    have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), approxDerivRatio f x T r ≤ ENNReal.ofReal ε := by
      rw [Filter.frequently_iff]; intro U hU
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
      obtain ⟨r, ⟨hr0, hrδ⟩, hr_est⟩ := h ε hε_pos δ hδ_pos
      refine ⟨r, hδU ⟨by simpa [Real.dist_eq, abs_of_pos hr0] using hrδ, hr0⟩, ?_⟩
      rw [approxDerivRatio_def]
      exact iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr0).mpr (hr_est u hu))
    exact (Filter.liminf_le_of_frequently_le' hfreq).trans_lt hε_lt

/-- If two functions agree on a neighborhood of `x`, their `approxDerivSet` at `x` coincide. -/
theorem approxDerivSet_congr_nhds {f g : X → Y} {x : X} (hfg : f =ᶠ[𝓝 x] g) :
    approxDerivSet f x = approxDerivSet g x := by
  obtain ⟨δ₀, hδ₀, hEq⟩ := Metric.eventually_nhds_iff.mp hfg
  have hxEq : f x = g x := hEq (y := x) (by simp [hδ₀])
  ext T; simp only [mem_approxDerivSet_iff]
  have hev : approxDerivRatio f x T =ᶠ[𝓝[>] (0 : ℝ)] approxDerivRatio g x T := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ₀)] with r hr hr0
    have hr_lt : r < δ₀ := by
      have : r < δ₀ / 2 := by simpa [Real.dist_eq, abs_of_pos hr0] using hr
      linarith
    simp only [approxDerivRatio_def, hxEq]
    refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
    have hu_le : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall] using hu
    rw [hEq (by simpa [dist_eq_norm] using lt_of_le_of_lt hu_le hr_lt)]
  rw [Filter.liminf_congr hev]

/-- Intrinsic interior-point characterization of `mem_approxDerivSetOn` on `Q`. -/
theorem mem_approxDerivSetOn_iff_forall_pos {Q : Set X} {f : Q → Y} {x : X} (hx : x ∈ interior Q)
    {T : X →L[ℝ] Y} :
    T ∈ approxDerivSetOn Q f x ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ r ∈ Set.Ioo 0 δ,
        ∃ hsub : Metric.closedBall x r ⊆ Q,
          ∀ u (hu : u ∈ Metric.closedBall (0 : X) r),
            ‖f ⟨x + u, hsub (by simpa [dist_eq_norm] using hu)⟩ -
              f ⟨x, interior_subset hx⟩ - T u‖ ≤ ε * r := by
  obtain ⟨r₀, hr₀_pos, hr₀Q⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [approxDerivSetOn_def, mem_approxDerivSet_iff_forall_pos]
  have hx_ext := Subtype.val_injective.extend_apply f 0 ⟨x, interior_subset hx⟩
  constructor
  · intro h ε hε δ hδ
    obtain ⟨r, ⟨hr0, hr_min⟩, hr_est⟩ :=
      h ε hε (min δ (r₀ / 2)) (lt_min hδ (half_pos hr₀_pos))
    have hrr₀ : r < r₀ := by
      have : r < r₀ / 2 := lt_of_lt_of_le hr_min (min_le_right _ _); linarith
    have hsub : Metric.closedBall x r ⊆ Q := (Metric.closedBall_subset_ball hrr₀).trans hr₀Q
    refine ⟨r, ⟨hr0, lt_of_lt_of_le hr_min (min_le_left _ _)⟩, hsub, fun u hu ↦ ?_⟩
    have hxu_ext := Subtype.val_injective.extend_apply f 0
      ⟨x + u, hsub (by simpa [dist_eq_norm] using hu)⟩
    simpa only [hxu_ext, hx_ext] using hr_est u hu
  · intro h ε hε δ hδ
    obtain ⟨r, hr_mem, hsub, hr_est⟩ := h ε hε δ hδ
    refine ⟨r, hr_mem, fun u hu ↦ ?_⟩
    have hxu_ext := Subtype.val_injective.extend_apply f 0
      ⟨x + u, hsub (by simpa [dist_eq_norm] using hu)⟩
    simpa only [hxu_ext, hx_ext] using hr_est u hu

/-- If `g : X → Y` agrees on `Q` with `f : Q → Y` and `x ∈ interior Q`, then
`approxDerivSetOn Q f x = approxDerivSet g x`. -/
theorem approxDerivSetOn_eq_approxDerivSet_of_eqOn {Q : Set X} {f : Q → Y} {g : X → Y} {x : X}
    (hx : x ∈ interior Q) (hfg : ∀ z : Q, f z = g z) :
    approxDerivSetOn Q f x = approxDerivSet g x := by
  refine approxDerivSet_congr_nhds ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  rw [show y = (⟨y, hy⟩ : Q).1 from rfl, Subtype.val_injective.extend_apply, hfg]

/-- Adding a constant vector to `f : X → Y` leaves `approxDerivSet f x` unchanged. -/
@[simp]
theorem approxDerivSet_add_const (f : X → Y) (c : Y) (x : X) :
    approxDerivSet (fun z ↦ f z + c) x = approxDerivSet f x := by
  have heq : ∀ T, approxDerivRatio (fun z ↦ f z + c) x T = approxDerivRatio f x T := fun T ↦ by
    ext r; rw [approxDerivRatio_def, approxDerivRatio_def]
    exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by rw [add_sub_add_right_eq_sub]
  ext T; simp [mem_approxDerivSet_iff, heq T]

/-- Adding a constant vector to `f : LipOneMap Q Y` leaves `approxDerivSetOn Q f x` unchanged at
every interior point `x ∈ interior Q`. -/
@[simp]
theorem approxDerivSetOn_addConst {Q : Set X} (f : LipOneMap Q Y) (c : Y) {x : X}
    (hx : x ∈ interior Q) :
    approxDerivSetOn Q (f.addConst c) x = approxDerivSetOn Q f x := by
  have hfg : Function.extend Subtype.val (⇑(f.addConst c)) 0 =ᶠ[𝓝 x]
      fun z ↦ Function.extend Subtype.val (⇑f) 0 z + c := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    have h1 : Function.extend Subtype.val (⇑(f.addConst c)) 0 y = f ⟨y, hy⟩ + c := by
      simpa using Subtype.val_injective.extend_apply (⇑(f.addConst c)) 0 ⟨y, hy⟩
    rw [h1, Subtype.val_injective.extend_apply (⇑f) 0 ⟨y, hy⟩]
  rw [approxDerivSetOn_def, approxDerivSet_congr_nhds hfg, approxDerivSet_add_const,
    ← approxDerivSetOn_def]

private lemma opNorm_le_of_closedBall {T : X →L[ℝ] Y} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ u ∈ Metric.closedBall (0 : X) r, ‖T u‖ ≤ C * r) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun v ↦ ?_
  by_cases hv : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv]
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hmem : (r / ‖v‖) • v ∈ Metric.closedBall (0 : X) r := by
    simp [Metric.mem_closedBall, norm_smul, Real.norm_of_nonneg (div_pos hr hv_pos).le,
      div_mul_cancel₀ _ hv_pos.ne']
  have hest := h ((r / ‖v‖) • v) hmem
  rw [map_smul, norm_smul, Real.norm_of_nonneg (div_pos hr hv_pos).le] at hest
  have hmul := mul_le_mul_of_nonneg_left hest hv_pos.le
  rw [show ‖v‖ * (r / ‖v‖ * ‖T v‖) = r * ‖T v‖ by field_simp [hv_pos.ne']] at hmul
  nlinarith

/-- For a $K$-Lipschitz mapping `f : Q → Y` and an interior point `x ∈ interior Q`, every operator
in `approxDerivSetOn Q f x` has operator norm at most `K`. -/
theorem approxDerivSetOn_subset_closedBall_of_lipschitzWith {Q : Set X} {f : Q → Y} {K : ℝ≥0}
    (hf : LipschitzWith K f) {x : X} (hx : x ∈ interior Q) :
    approxDerivSetOn Q f x ⊆ Metric.closedBall (0 : X →L[ℝ] Y) K := by
  intro T hT
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, ⟨hr0, -⟩, hsub, hr_est⟩ :=
    (mem_approxDerivSetOn_iff_forall_pos hx).mp hT ε hε 1 one_pos
  refine opNorm_le_of_closedBall hr0 (add_nonneg K.coe_nonneg hε.le) fun u hu ↦ ?_
  have hu_norm : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall] using hu
  set a : Y := f ⟨x + u, hsub (by simpa [dist_eq_norm] using hu)⟩ - f ⟨x, interior_subset hx⟩
  set b : Y := a - T u
  have hlip : ‖a‖ ≤ (K : ℝ) * r := by
    calc ‖a‖ = dist (f ⟨x + u, hsub (by simpa [dist_eq_norm] using hu)⟩)
            (f ⟨x, interior_subset hx⟩) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist (⟨x + u, hsub (by simpa [dist_eq_norm] using hu)⟩ : Q)
            ⟨x, interior_subset hx⟩ := hf.dist_le_mul _ _
      _ = (K : ℝ) * ‖u‖ := by simp [Subtype.dist_eq, dist_eq_norm]
      _ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hu_norm K.coe_nonneg
  have htri : ‖T u‖ ≤ ‖a‖ + ‖b‖ := by
    have hEq : T u = a - b := by simp [b]
    rw [hEq]; exact norm_sub_le a b
  linarith [hr_est u hu]

/-- For `f : LipOneMap Q Y` and `x ∈ interior Q`, every operator in `approxDerivSetOn Q f x` lies
in the closed unit ball `Metric.closedBall 0 1` of `X →L[ℝ] Y`. -/
theorem approxDerivSetOn_subset_closedBall {Q : Set X} (f : LipOneMap Q Y) {x : X}
    (hx : x ∈ interior Q) :
    approxDerivSetOn Q f x ⊆ Metric.closedBall (0 : X →L[ℝ] Y) 1 := by
  simpa using approxDerivSetOn_subset_closedBall_of_lipschitzWith f.lipschitzWith hx

/-- For a $1$-Lipschitz mapping `f : X → Y`, `approxDerivSet f x ⊆ Metric.closedBall 0 1`. -/
theorem approxDerivSet_subset_closedBall {f : X → Y} (hf : LipschitzWith 1 f) (x : X) :
    approxDerivSet f x ⊆ Metric.closedBall (0 : X →L[ℝ] Y) 1 := by
  rw [← approxDerivSetOn_eq_approxDerivSet_of_eqOn (Q := Set.univ) (f := Set.univ.domRestrict f)
    (by simp) fun _ ↦ rfl]
  simpa using approxDerivSetOn_subset_closedBall_of_lipschitzWith
    (Q := Set.univ) (x := x) hf.lipschitzOnWith.to_restrict (by simp)

/-- If `f` has Gâteaux derivative `L` at `x`, then `approxDerivSet f x ⊆ {L}`. -/
theorem approxDerivSet_subset_singleton_of_hasGateauxDerivAt {f : X → Y} {L : X →L[ℝ] Y} {x : X}
    (hf : HasGateauxDerivAt f L x) : approxDerivSet f x ⊆ {L} := by
  intro T hT; rw [Set.mem_singleton_iff]; ext v
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_contra hne
  have hdiff_pos : 0 < ‖(L - T) v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  set ε₁ : ℝ := ‖(L - T) v‖ / 3
  set ε₂ : ℝ := ‖(L - T) v‖ / (3 * ‖v‖)
  have hε₁_pos : 0 < ε₁ := div_pos hdiff_pos (by norm_num)
  have hd_lit : (fun t : ℝ ↦ f (x + t • v) - f x - t • L v) =o[𝓝 0] (fun t : ℝ ↦ t) := by
    simpa using (hasDerivAt_iff_isLittleO.mp (hf v))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hd_lit.bound hε₁_pos)
  obtain ⟨r, ⟨hr0, hrδ⟩, hr_est⟩ := mem_approxDerivSet_iff_forall_pos.mp hT ε₂
    (div_pos hdiff_pos (by positivity)) (δ₁ * ‖v‖) (mul_pos hδ₁_pos hv_pos)
  set t : ℝ := r / ‖v‖
  have ht_pos : 0 < t := div_pos hr0 hv_pos
  have ht_dist : dist t 0 < δ₁ := by
    simpa [Real.dist_eq, abs_of_pos ht_pos] using (div_lt_iff₀ hv_pos).mpr hrδ
  have hL_mul : ‖f (x + t • v) - f x - t • L v‖ ≤ ε₁ * t := by
    simpa [Real.norm_of_nonneg ht_pos.le] using hδ₁ ht_dist
  have hT_est : ‖f (x + t • v) - f x - T (t • v)‖ ≤ ε₂ * r := hr_est (t • v) <| by
    simp [Metric.mem_closedBall, norm_smul, Real.norm_of_nonneg ht_pos.le, t,
      div_mul_cancel₀ _ hv_pos.ne']
  set a : Y := f (x + t • v) - f x - T (t • v)
  set b : Y := f (x + t • v) - f x - t • L v
  have htri : t * ‖(L - T) v‖ ≤ ‖a‖ + ‖b‖ := by
    have hEq : t • ((L - T) v) = a - b := by simp only [a, b, sub_apply, map_smul, smul_sub]; abel
    have h1 : ‖t • ((L - T) v)‖ ≤ ‖a‖ + ‖b‖ := by rw [hEq]; exact norm_sub_le a b
    simpa [norm_smul, Real.norm_of_nonneg ht_pos.le] using h1
  have hε₂r : ε₂ * r = ε₁ * t := by simp only [ε₂, ε₁, t]; field_simp [hv_pos.ne']
  have h3 : 3 * ε₁ = ‖(L - T) v‖ := by simp [ε₁]; ring
  nlinarith

/-- Two distinct operators in `approxDerivSet f x` rule out `HasGateauxDerivAt f L x`. -/
theorem not_hasGateauxDerivAt_of_two_mem_approxDerivSet {f : X → Y} {x : X}
    {T₁ T₂ L : X →L[ℝ] Y} (h₁ : T₁ ∈ approxDerivSet f x) (h₂ : T₂ ∈ approxDerivSet f x)
    (hne : T₁ ≠ T₂) : ¬ HasGateauxDerivAt f L x := fun hL ↦
  hne <| (Set.mem_singleton_iff.mp
      (approxDerivSet_subset_singleton_of_hasGateauxDerivAt hL h₁)).trans
    (Set.mem_singleton_iff.mp (approxDerivSet_subset_singleton_of_hasGateauxDerivAt hL h₂)).symm

/-- Two distinct operators in `approxDerivSet f x` rule out Gâteaux differentiability at `x`. -/
theorem not_gateauxDifferentiableAt_of_two_mem_approxDerivSet {f : X → Y} {x : X}
    {T₁ T₂ : X →L[ℝ] Y} (h₁ : T₁ ∈ approxDerivSet f x) (h₂ : T₂ ∈ approxDerivSet f x)
    (hne : T₁ ≠ T₂) : ¬ GateauxDifferentiableAt ℝ f x :=
  fun ⟨_, hL⟩ ↦ not_hasGateauxDerivAt_of_two_mem_approxDerivSet h₁ h₂ hne hL

/-- Two distinct operators in `approxDerivSet f x` rule out Fréchet differentiability at `x`. -/
theorem not_differentiableAt_of_two_mem_approxDerivSet {f : X → Y} {x : X}
    {T₁ T₂ : X →L[ℝ] Y} (h₁ : T₁ ∈ approxDerivSet f x) (h₂ : T₂ ∈ approxDerivSet f x)
    (hne : T₁ ≠ T₂) : ¬ DifferentiableAt ℝ f x := fun hf ↦
  not_gateauxDifferentiableAt_of_two_mem_approxDerivSet h₁ h₂ hne hf.gateauxDifferentiableAt

/-- Two distinct operators in `approxDerivSetOn Q f x` at `x ∈ interior Q` rule out
Fréchet differentiability within `Q` at `x`. -/
theorem not_differentiableWithinAt_of_two_mem_approxDerivSetOn {Q : Set X} {f : Q → Y} {x : X}
    (hx : x ∈ interior Q) {T₁ T₂ : X →L[ℝ] Y}
    (h₁ : T₁ ∈ approxDerivSetOn Q f x) (h₂ : T₂ ∈ approxDerivSetOn Q f x) (hne : T₁ ≠ T₂) :
    ¬ DifferentiableWithinAt ℝ (Function.extend Subtype.val f 0) Q x :=
  fun hd ↦ not_differentiableAt_of_two_mem_approxDerivSet h₁ h₂ hne
    (hd.differentiableAt (mem_interior_iff_mem_nhds.mp hx))

/-- If `f` has Fréchet derivative `L` at `x`, then `approxDerivSet f x = {L}`. -/
theorem approxDerivSet_of_hasFDerivAt {f : X → Y} {L : X →L[ℝ] Y} {x : X}
    (hf : HasFDerivAt f L x) : approxDerivSet f x = {L} := by
  refine Subset.antisymm
    (approxDerivSet_subset_singleton_of_hasGateauxDerivAt hf.hasGateauxDerivAt) ?_
  rw [Set.singleton_subset_iff, mem_approxDerivSet_iff_forall_pos]; intro ε hε δ hδ
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hε)
  set r : ℝ := min (δ / 2) (δ₁ / 2)
  refine ⟨r, ⟨lt_min (half_pos hδ) (half_pos hδ₁_pos),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩, fun u hu ↦ ?_⟩
  have hu_norm : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall] using hu
  have hr_δ₁ : r < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
  have h_est := hδ₁ (y := x + u) (by simpa [dist_eq_norm] using lt_of_le_of_lt hu_norm hr_δ₁)
  rw [show x + u - x = u by abel] at h_est
  exact h_est.trans (mul_le_mul_of_nonneg_left hu_norm hε.le)

/-- **Closedness of $\mathcal{D}_f(x)$**. -/
theorem isClosed_approxDerivSet (f : X → Y) (x : X) : IsClosed (approxDerivSet f x) := by
  rw [← closure_subset_iff_isClosed]; intro T₀ hT₀
  rw [Metric.mem_closure_iff] at hT₀; rw [mem_approxDerivSet_iff_forall_pos]; intro ε hε δ hδ
  obtain ⟨T, hT_mem, hdist⟩ := hT₀ (ε / 2) (half_pos hε)
  have hnorm_diff : ‖T - T₀‖ < ε / 2 := by simpa [dist_eq_norm'] using hdist
  obtain ⟨r, hr_mem, hr_est⟩ :=
    mem_approxDerivSet_iff_forall_pos.mp hT_mem (ε / 2) (half_pos hε) δ hδ
  refine ⟨r, hr_mem, fun u hu ↦ ?_⟩
  have hu_norm : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall] using hu
  have hsplit : f (x + u) - f x - T₀ u = (f (x + u) - f x - T u) + (T - T₀) u := by
    simp only [sub_apply]; abel
  calc ‖f (x + u) - f x - T₀ u‖
      ≤ ‖f (x + u) - f x - T u‖ + ‖(T - T₀) u‖ := hsplit ▸ norm_add_le _ _
    _ ≤ ε / 2 * r + ‖T - T₀‖ * ‖u‖ := add_le_add (hr_est u hu) ((T - T₀).le_opNorm u)
    _ ≤ ε / 2 * r + ε / 2 * r :=
        add_le_add_right (mul_le_mul hnorm_diff.le hu_norm (norm_nonneg _) (half_pos hε).le) _
    _ = ε * r := by ring

/-- **Closedness of $\mathcal{D}_f(x)$ on $Q$**. -/
theorem isClosed_approxDerivSetOn (Q : Set X) (f : Q → Y) (x : X) :
    IsClosed (approxDerivSetOn Q f x) := isClosed_approxDerivSet _ x

/-- **Separability of $\mathcal{D}_f(x)$**. -/
theorem isSeparable_approxDerivSet (f : X → Y) (x : X) :
    TopologicalSpace.IsSeparable (approxDerivSet f x) := by
  classical
  let PosRat := {q : ℚ // 0 < q}
  let α : PosRat → ℝ≥0∞ := fun q ↦ ⨅ T : X →L[ℝ] Y, approxDerivRatio f x T (q : ℝ)
  have hex : ∀ p : PosRat × ℕ,
      (α p.1 < ⊤ → ∃ T : X →L[ℝ] Y,
        approxDerivRatio f x T (p.1 : ℝ) ≤ α p.1 + ENNReal.ofReal (1 / ((p.2 : ℝ) + 1))) := by
    rintro ⟨q, n⟩ htop
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨T, hT⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right htop.ne hpos.ne')
    exact ⟨T, hT.le⟩
  let pick : PosRat × ℕ → X →L[ℝ] Y := fun p ↦ if h : α p.1 < ⊤ then (hex p h).choose else 0
  refine ⟨Set.range pick, Set.countable_range pick, fun T₀ hT₀ ↦ Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / ε)
  have h1n_lt : 1 / ((n : ℝ) + 1) < ε / 6 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hn]
  obtain ⟨r, ⟨hr0, -⟩, hr_est⟩ :=
    mem_approxDerivSet_iff_forall_pos.mp hT₀ (ε / 6) (by positivity) 1 one_pos
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (half_lt_self hr0)
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := lt_trans (half_pos hr0) hq_gt
  let q' : PosRat := ⟨q, Rat.cast_pos.mp hq_pos_real⟩
  have hT₀_q : ∀ u ∈ Metric.closedBall (0 : X) (q : ℝ),
      ‖f (x + u) - f x - T₀ u‖ ≤ (ε / 3) * (q : ℝ) := fun u hu ↦ by
    calc ‖f (x + u) - f x - T₀ u‖
        ≤ (ε / 6) * r := hr_est u (Metric.closedBall_subset_closedBall hq_lt.le hu)
      _ ≤ (ε / 6) * (2 * (q : ℝ)) := by gcongr; linarith
      _ = (ε / 3) * (q : ℝ) := by ring
  have hα_le : α q' ≤ ENNReal.ofReal (ε / 3) := (iInf_le _ T₀).trans <| by
    rw [approxDerivRatio_def]
    exact iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ((div_le_iff₀ hq_pos_real).mpr (hT₀_q u hu))
  have hα_lt_top : α q' < ⊤ := lt_of_le_of_lt hα_le ENNReal.ofReal_lt_top
  let T₁ := pick (q', n)
  have hT₁_ratio : approxDerivRatio f x T₁ (q : ℝ) ≤
      ENNReal.ofReal (ε / 3 + 1 / ((n : ℝ) + 1)) := by
    have hspec : approxDerivRatio f x T₁ (q : ℝ) ≤
        α q' + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      simp only [T₁, pick, hα_lt_top, ↓reduceDIte]; exact (hex (q', n) hα_lt_top).choose_spec
    exact (hspec.trans (add_le_add_left hα_le _)).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hT₁_q : ∀ u ∈ Metric.closedBall (0 : X) (q : ℝ),
      ‖f (x + u) - f x - T₁ u‖ ≤ (ε / 3 + 1 / ((n : ℝ) + 1)) * (q : ℝ) := fun u hu ↦
    (div_le_iff₀ hq_pos_real).mp <| (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
      (le_iSup₂ (f := fun u (_ : u ∈ Metric.closedBall (0 : X) (q : ℝ)) ↦
        ENNReal.ofReal (‖f (x + u) - f x - T₁ u‖ / (q : ℝ))) u hu).trans hT₁_ratio
  have hnorm_le : ‖T₀ - T₁‖ ≤ 2 * ε / 3 + 1 / ((n : ℝ) + 1) := by
    refine opNorm_le_of_closedBall hq_pos_real (by positivity) fun u hu ↦ ?_
    set a : Y := f (x + u) - f x - T₁ u
    set b : Y := f (x + u) - f x - T₀ u
    calc ‖(T₀ - T₁) u‖ ≤ ‖a‖ + ‖b‖ :=
          (show (T₀ - T₁) u = a - b by simp only [a, b, sub_apply]; abel) ▸ norm_sub_le a b
      _ ≤ (ε / 3 + 1 / ((n : ℝ) + 1)) * (q : ℝ) + (ε / 3) * (q : ℝ) :=
          add_le_add (hT₁_q u hu) (hT₀_q u hu)
      _ = (2 * ε / 3 + 1 / ((n : ℝ) + 1)) * (q : ℝ) := by ring
  exact ⟨T₁, ⟨(q', n), rfl⟩, by rw [dist_eq_norm]; linarith⟩

/-- **Separability of $\mathcal{D}_f(x)$ on $Q$**. -/
theorem isSeparable_approxDerivSetOn (Q : Set X) (f : Q → Y) (x : X) :
    TopologicalSpace.IsSeparable (approxDerivSetOn Q f x) := isSeparable_approxDerivSet _ x

end ApproxDerivSet

/-! ### 3. Lower Dini Directional Derivative and Dini Subgradient -/

section DiniSubgradient
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every `yStar ∈ approxDerivSet f x` bounds the lower Dini directional derivative from above:
`lowerDiniDeriv f x v ≤ yStar v` for all `v : X`. -/
theorem lowerDiniDeriv_le_of_mem_approxDerivSet {f : X → ℝ} {x : X}
    {yStar : StrongDual ℝ X} (hy : yStar ∈ approxDerivSet f x) (v : X) :
    lowerDiniDeriv f x v ≤ (yStar v : EReal) := by
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine lowerDiniDeriv_le_of_forall_pos_frequently fun ε hε ↦ Filter.frequently_iff.mpr ?_
  intro U hU
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨r, ⟨hr0, hrδ⟩, hr_est⟩ := mem_approxDerivSet_iff_forall_pos.mp hy
    (ε / ‖v‖) (div_pos hε hv_pos) (δ * ‖v‖) (mul_pos hδ_pos hv_pos)
  set t : ℝ := r / ‖v‖
  have ht_pos : 0 < t := div_pos hr0 hv_pos
  refine ⟨t, hδU ⟨by simpa [Real.dist_eq, abs_of_pos ht_pos] using (div_lt_iff₀ hv_pos).mpr hrδ,
    ht_pos⟩, ?_⟩
  have hest := hr_est (t • v) (by simp [Metric.mem_closedBall, norm_smul,
    Real.norm_of_nonneg ht_pos.le, t, div_mul_cancel₀ _ hv_pos.ne'])
  rw [Real.norm_eq_abs, map_smul, smul_eq_mul] at hest
  have hbound : f (x + t • v) - f x - t * yStar v ≤ (ε / ‖v‖) * r := (le_abs_self _).trans hest
  have htr : (ε / ‖v‖) * r = ε * t := by simp only [t]; field_simp [hv_pos.ne']
  rw [div_le_iff₀ ht_pos]; linarith

/-- **Empty Dini subgradient from opposite-sign approximate derivatives**:
for a $1$-Lipschitz function $f : X \to \mathbb{R}$, if $y^*, z^* \in \mathcal{D}_f(x)$ satisfy
$z^*(v) < 0 < y^*(v)$, then $\hat{\partial} f(x) = \emptyset$. -/
theorem lowerDiniSubdiff_eq_empty_of_mem_approxDerivSet {f : X → ℝ} (hf : LipschitzWith 1 f)
    {x v : X} {yStar zStar : StrongDual ℝ X}
    (hy : yStar ∈ approxDerivSet f x) (hz : zStar ∈ approxDerivSet f x)
    (hzv : zStar v < 0) (hyv : 0 < yStar v) : lowerDiniSubdiff f x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro xStar hxStar
  have hlim_v := (hf.mem_lowerDiniSubdiff_iff_liminf.mp hxStar) v
  have hlim_neg := (hf.mem_lowerDiniSubdiff_iff_liminf.mp hxStar) (-v)
  have h1 : (((Filter.liminf (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) : ℝ) : EReal)) ≤
      (zStar v : EReal) := by
    rw [← hf.lowerDiniDeriv_eq_coe_liminf]
    exact lowerDiniDeriv_le_of_mem_approxDerivSet hz v
  have h2 : (((Filter.liminf (fun t : ℝ ↦ (f (x + t • (-v)) - f x) / t) (𝓝[>] 0) : ℝ) : EReal)) ≤
      (yStar (-v) : EReal) := by
    rw [← hf.lowerDiniDeriv_eq_coe_liminf]
    exact lowerDiniDeriv_le_of_mem_approxDerivSet hy (-v)
  have h2' : Filter.liminf (fun t : ℝ ↦ (f (x + t • (-v)) - f x) / t) (𝓝[>] 0) ≤ -yStar v := by
    simpa [map_neg] using EReal.coe_le_coe_iff.mp h2
  linarith [EReal.coe_le_coe_iff.mp h1, map_neg xStar v]

/-- In a nontrivial real normed space, if the dual unit sphere $\mathbb{S}_{X^*}$ is contained in
$\mathcal{D}_f(x)$ for a $1$-Lipschitz function $f : X \to \mathbb{R}$, then the Dini subgradient
$\hat{\partial} f(x)$ is empty. -/
theorem lowerDiniSubdiff_eq_empty_of_sphere_subset_approxDerivSet [Nontrivial X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) {x : X}
    (hsph : Metric.sphere (0 : StrongDual ℝ X) 1 ⊆ approxDerivSet f x) :
    lowerDiniSubdiff f x = ∅ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨yStar, hy_norm, hy_eval⟩ := exists_dual_vector ℝ v hv_pos.ne'
  have hy_eval' : yStar v = ‖v‖ := by simpa using hy_eval
  have hy_mem : yStar ∈ approxDerivSet f x := hsph (by simp [hy_norm])
  have hz_mem : -yStar ∈ approxDerivSet f x := hsph (by simp [hy_norm])
  exact lowerDiniSubdiff_eq_empty_of_mem_approxDerivSet (v := v) hf hy_mem hz_mem
    (by rw [neg_apply, hy_eval']; linarith) (hy_eval'.symm ▸ hv_pos)

/-- In any nontrivial real normed space, the $1$-Lipschitz function $y \mapsto -\|y\|$ has empty
approximate derivative set $\mathcal{D}_f(0) = \emptyset$ at the origin; together with
`lowerDiniSubdiff_neg_norm_zero`, this shows that $\hat{\partial} f(0) = \emptyset$ admits no
converse forcing $\mathcal{D}_f(0)$ to be nonempty. -/
theorem approxDerivSet_neg_norm_zero [Nontrivial X] :
    approxDerivSet (fun y : X ↦ -‖y‖) 0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro T hT
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨r, ⟨hr0, -⟩, hr_est⟩ :=
    mem_approxDerivSet_iff_forall_pos.mp hT (1 / 2) (by norm_num) 1 one_pos
  let u : X := (r / ‖v‖) • v
  have hu_norm : ‖u‖ = r := by
    simp [u, norm_smul, Real.norm_of_nonneg (div_pos hr0 hv_pos).le,
      div_mul_cancel₀ _ hv_pos.ne']
  have h1 := hr_est u (by simp [Metric.mem_closedBall, hu_norm])
  have h2 := hr_est (-u) (by simp [Metric.mem_closedBall, hu_norm])
  simp only [zero_add, norm_zero, neg_zero, sub_zero, norm_neg, hu_norm, map_neg,
    Real.norm_eq_abs] at h1 h2
  have htri : |(-r - T u) + (-r - -T u)| ≤ |-r - T u| + |-r - -T u| := abs_add_le _ _
  have hsum : (-r - T u) + (-r - -T u) = -(2 * r) := by ring
  rw [hsum, abs_neg, abs_of_pos (by positivity)] at htri
  linarith

end DiniSubgradient

/-! ### 4. Simultaneous Perturbation on Uniformly Separated Sets -/

section DisjointBallLipschitz
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]

private lemma ball_subset_of_ofReal_le_infEDist_frontier {Q : Set X} {x : X} {r : ℝ}
    (hx : x ∈ interior Q) (hr : ENNReal.ofReal r ≤ Metric.infEDist x (frontier Q)) :
    Metric.ball x r ⊆ Q := by
  rcases le_or_gt r 0 with hr0 | hr_pos
  · simp [Metric.ball_eq_empty.mpr hr0]
  have hdisj : Disjoint (Metric.ball x r) (frontier Q) := by
    refine Set.disjoint_left.mpr fun y hy hy_fr ↦ ?_
    have hlt : edist x y < ENNReal.ofReal r := by
      rw [edist_dist, dist_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (Metric.mem_ball.mp hy)
    exact not_le_of_gt hlt (hr.trans (Metric.infEDist_le_edist_of_mem hy_fr))
  rcases (convex_ball x r).isPreconnected.subset_interior_or_subset_compl_closure hdisj with
      hsub | hsub
  · exact hsub.trans interior_subset
  · exact False.elim (hsub (Metric.mem_ball_self hr_pos) (subset_closure (interior_subset hx)))

private lemma closedBall_subset_interior_of_lt_ofReal_le_infEDist_frontier {Q : Set X} {x : X}
    {r s : ℝ} (hx : x ∈ interior Q) (hrs : r < s)
    (hs : ENNReal.ofReal s ≤ Metric.infEDist x (frontier Q)) :
    Metric.closedBall x r ⊆ interior Q :=
  (Metric.closedBall_subset_ball hrs).trans <|
    interior_maximal (ball_subset_of_ofReal_le_infEDist_frontier hx hs) Metric.isOpen_ball

private lemma exists_boundary_point_on_segment {Q Γ : Set X} {ρ : ℝ}
    (hdisj : Γ.Pairwise fun x₁ x₂ ↦ 2 * ρ ≤ dist x₁ x₂)
    (hsub : ∀ x ∈ Γ, Metric.closedBall x ρ ⊆ Q)
    {u v : Q} {x : X} (hxΓ : x ∈ Γ) (hux : dist (u : X) x < ρ) (hvx : ρ ≤ dist (v : X) x) :
    ∃ p : Q, dist (p : X) x = ρ ∧ (∀ y ∈ Γ, ρ ≤ dist (p : X) y) ∧
      dist u p + dist p v = dist u v := by
  let γ : ℝ → X := fun t ↦ (1 - t) • (u : X) + t • (v : X)
  have hγ_cont : ContinuousOn (fun t ↦ dist (γ t) x) (Set.Icc (0 : ℝ) 1) :=
    (continuous_dist.comp
      ((show Continuous γ by fun_prop).prodMk continuous_const)).continuousOn
  have hmem : ρ ∈ Set.Icc (dist (γ 0) x) (dist (γ 1) x) :=
    ⟨by simpa [γ] using hux.le, by simpa [γ] using hvx⟩
  obtain ⟨t, ht, hγt_eq⟩ := intermediate_value_Icc zero_le_one hγ_cont hmem
  let p : Q := ⟨γ t, hsub x hxΓ (Metric.mem_closedBall.mpr hγt_eq.le)⟩
  refine ⟨p, hγt_eq, fun y hyΓ ↦ ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hyx : y = x := by
      by_contra hne
      have htri := dist_triangle y (p : X) x; rw [dist_comm y (p : X)] at htri
      linarith [hdisj hyΓ hxΓ hne]
    exact hlt.ne (hyx ▸ hγt_eq)
  · have hdu : dist u p = t * dist u v := by
      have hvec : (u : X) - γ t = t • ((u : X) - (v : X)) := by
        simp only [γ, sub_smul, one_smul, smul_sub]; abel
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hvec,
        norm_smul, Real.norm_of_nonneg ht.1]
    have hdv : dist p v = (1 - t) * dist u v := by
      have hvec : γ t - (v : X) = (1 - t) • ((u : X) - (v : X)) := by
        simp only [γ, sub_smul, one_smul, smul_sub]; abel
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hvec,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hdu, hdv]; ring

private lemma dist_le_mul_of_disjoint_balls {Q Γ : Set X} {ρ C : ℝ} {G : Q → Y}
    (hdisj : Γ.Pairwise fun x₁ x₂ ↦ 2 * ρ ≤ dist x₁ x₂)
    (hsub : ∀ x ∈ Γ, Metric.closedBall x ρ ⊆ Q)
    (hout : ∀ z w : Q,
      (∀ x ∈ Γ, ρ ≤ dist (z : X) x) → (∀ x ∈ Γ, ρ ≤ dist (w : X) x) →
      dist (G z) (G w) ≤ C * dist z w)
    (hin : ∀ x ∈ Γ, ∀ z w : Q,
      dist (z : X) x ≤ ρ → dist (w : X) x ≤ ρ → dist (G z) (G w) ≤ C * dist z w)
    (z w : Q) : dist (G z) (G w) ≤ C * dist z w := by
  have hone_in : ∀ u v : Q, (∀ x ∈ Γ, ρ ≤ dist (v : X) x) → dist (G u) (G v) ≤ C * dist u v := by
    intro u v hv_out
    by_cases hu_in : ∃ x ∈ Γ, dist (u : X) x < ρ
    · obtain ⟨x, hxΓ, hux⟩ := hu_in
      obtain ⟨p, hpx, hp_out, hsum⟩ :=
        exists_boundary_point_on_segment hdisj hsub hxΓ hux (hv_out x hxΓ)
      calc dist (G u) (G v) ≤ dist (G u) (G p) + dist (G p) (G v) := dist_triangle _ _ _
        _ ≤ C * dist u p + C * dist p v :=
            add_le_add (hin x hxΓ u p hux.le hpx.le) (hout p v hp_out hv_out)
        _ = C * dist u v := by rw [← mul_add, hsum]
    · push Not at hu_in; exact hout u v hu_in hv_out
  by_cases hw_in : ∃ y ∈ Γ, dist (w : X) y < ρ
  · obtain ⟨y, hyΓ, hwy⟩ := hw_in
    by_cases hz_same : dist (z : X) y ≤ ρ
    · exact hin y hyΓ z w hz_same hwy.le
    · push Not at hz_same
      obtain ⟨p, hpy, hp_out, hsum⟩ :=
        exists_boundary_point_on_segment hdisj hsub hyΓ hwy hz_same.le
      calc dist (G z) (G w) ≤ dist (G z) (G p) + dist (G p) (G w) := dist_triangle _ _ _
        _ ≤ C * dist z p + C * dist p w :=
            add_le_add (hone_in z p hp_out) (hin y hyΓ p w hpy.le hwy.le)
        _ = C * (dist w p + dist p z) := by rw [dist_comm z p, dist_comm p w]; ring
        _ = C * dist z w := by rw [hsum, dist_comm w z]
  · push Not at hw_in; exact hone_in z w hw_in

end DisjointBallLipschitz

section PairwiseUniqueness
variable {X : Type*} [PseudoMetricSpace X]

private lemma choose_eq_of_two_mul_sep {Γ : Set X} {ρ : ℝ}
    (hsep : Γ.Pairwise fun x y ↦ 2 * ρ ≤ dist x y) {z x : X}
    (hex : ∃ y ∈ Γ, dist z y < ρ) (hx : x ∈ Γ) (hzx : dist z x ≤ ρ) : hex.choose = x := by
  by_contra hne; have htri := dist_triangle hex.choose z x; rw [dist_comm hex.choose z] at htri
  linarith [hsep hex.choose_spec.1 hx hne, hex.choose_spec.2]

private lemma not_exists_lt_of_two_mul_sep {Γ : Set X} {ρ : ℝ}
    (hsep : Γ.Pairwise fun x y ↦ 2 * ρ ≤ dist x y) {z x : X}
    (hx : x ∈ Γ) (hzx : dist z x = ρ) : ¬ ∃ y ∈ Γ, dist z y < ρ := by
  rintro ⟨y, hy, hzy⟩
  have hyx : y = x := by
    by_contra hne; have htri := dist_triangle y z x; rw [dist_comm y z] at htri
    linarith [hsep hy hx hne]
  exact hzy.ne (hyx ▸ hzx)
end PairwiseUniqueness

section PlayerIIPerturbation
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma norm_annulusZeroToId_le_right {β s : ℝ} (hβ : 0 < β) (hβs : β < s)
    {u : X} (hu : ‖u‖ ≤ s) : ‖annulusZeroToId β s u‖ ≤ s := by
  have hs_pos : 0 < s := lt_trans hβ hβs
  have hs_sub : 0 < s - β := sub_pos.mpr hβs
  by_cases huβ : ‖u‖ ≤ β
  · simp [annulusZeroToId_of_norm_le huβ, hs_pos.le]
  · push Not at huβ
    rcases eq_or_lt_of_le hu with hus_eq | hus
    · rw [annulusZeroToId_of_le_norm hβs hus_eq.ge, hus_eq]
    · rw [annulusZeroToId_of_mem_annulus huβ hus, norm_smul]
      have hu_pos : 0 < ‖u‖ := lt_trans hβ huβ
      have hcoef : 0 ≤ s * (‖u‖ - β) / (‖u‖ * (s - β)) := div_nonneg
        (mul_nonneg hs_pos.le (sub_nonneg.mpr huβ.le)) (mul_nonneg hu_pos.le hs_sub.le)
      rw [Real.norm_of_nonneg hcoef,
        show s * (‖u‖ - β) / (‖u‖ * (s - β)) * ‖u‖ = s * ((‖u‖ - β) / (s - β)) by
          field_simp [hu_pos.ne', hs_sub.ne']]
      nlinarith [(div_le_one hs_sub).mpr (by linarith : ‖u‖ - β ≤ s - β)]

/-- **Simultaneous $1$-Lipschitz perturbation**:
for bounded $Q \subseteq X$, $r \in (0, 1)$, $\|L\| \le 1 - r$, $f \in \mathrm{Lip}_1(Q, Y)$, and
uniformly separated $\emptyset \neq \Gamma \subseteq \mathrm{Int}\,Q$ bounded away from
$\partial Q$, there exist $\alpha \in (0, r)$ and $g \in \mathrm{Lip}_1(Q, Y)$ with
$\mathrm{dist}(g, f) < r$ and $g(x + u) = g(x) + L u$ on $\overline{B}(0, \alpha)$ for all
$x \in \Gamma$. -/
theorem exists_lipOneMap_dist_lt_and_apply_add_eq {Q : Set X} (hQ_bdd : Bornology.IsBounded Q)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {L : X →L[ℝ] Y} (hL : ‖L‖ ≤ 1 - r) (f : LipOneMap Q Y)
    {Γ : Set X} (hΓ_ne : Γ.Nonempty) (hΓ_sub : Γ ⊆ interior Q)
    (hΓ_sep : Metric.IsUniformlySeparated Γ)
    (hΓ_fr : 0 < ⨅ x ∈ Γ, Metric.infEDist x (frontier Q)) :
    ∃ α ∈ Set.Ioo (0 : ℝ) r, ∃ g : LipOneMap Q Y,
      dist g f < r ∧
      ∃ hball : ∀ x ∈ Γ, ∀ u ∈ Metric.closedBall (0 : X) α, x + u ∈ Q,
        ∀ x (hx : x ∈ Γ) u (hu : u ∈ Metric.closedBall (0 : X) α),
          g ⟨x + u, hball x hx u hu⟩ = g ⟨x, interior_subset (hΓ_sub hx)⟩ + L u := by
  classical
  obtain ⟨x₀, hx₀Γ⟩ := hΓ_ne
  let c₀ : Y := f ⟨x₀, interior_subset (hΓ_sub hx₀Γ)⟩
  let f₀ : LipOneMap Q Y := f.addConst (-c₀)
  have hf₀_x₀ : f₀ ⟨x₀, interior_subset (hΓ_sub hx₀Γ)⟩ = 0 := by simp [f₀, c₀]
  obtain ⟨s₁, hs₁_pos, hs₁_sep⟩ := Metric.isUniformlySeparated_iff.mp hΓ_sep
  obtain ⟨s₂, hs₂_pos, hs₂_le⟩ : ∃ s₂ : ℝ, 0 < s₂ ∧
      ∀ x ∈ Γ, ENNReal.ofReal s₂ ≤ Metric.infEDist x (frontier Q) := by
    set d : ℝ≥0∞ := ⨅ x ∈ Γ, Metric.infEDist x (frontier Q)
    rcases eq_or_ne d ⊤ with hd_top | hd_ne
    · exact ⟨1, one_pos, fun x hx ↦ le_top.trans (hd_top ▸ iInf₂_le x hx)⟩
    · refine ⟨d.toReal, ENNReal.toReal_pos hΓ_fr.ne' hd_ne, fun x hx ↦ ?_⟩
      rw [ENNReal.ofReal_toReal hd_ne]; exact iInf₂_le x hx
  let s : ℝ := min (1 / 2) (min (s₁ / 4) (s₂ / 4))
  have hs_pos : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hs_lt_one : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h4s_s₁ : 4 * s ≤ s₁ := by
    have : s ≤ s₁ / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h4s_s₂ : 4 * s ≤ s₂ := by
    have : s ≤ s₂ / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hΓ_2s : Γ.Pairwise fun x y ↦ 2 * s ≤ dist x y := fun x hx y hy hne ↦
    (by linarith : 2 * s ≤ s₁).trans (Metric.isSeparatedBy_iff.mp hs₁_sep x hx y hy hne)
  have hsub_s : ∀ x ∈ Γ, Metric.closedBall x s ⊆ Q := fun x hx ↦
    (closedBall_subset_interior_of_lt_ofReal_le_infEDist_frontier (hΓ_sub hx)
      (by linarith : s < 4 * s) ((ENNReal.ofReal_le_ofReal h4s_s₂).trans (hs₂_le x hx))).trans
      interior_subset
  have hdiam_nonneg : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  have hden_pos : 0 < 5 * (1 + Metric.diam Q) := by positivity
  let β : ℝ := r * s / (5 * (1 + Metric.diam Q))
  have hβ_pos : 0 < β := div_pos (mul_pos hr0 hs_pos) hden_pos
  have hβ_le_rs5 : β ≤ r * s / 5 := by
    dsimp only [β]; rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 5)]
    nlinarith [mul_nonneg hr0.le hs_pos.le]
  have hβ_lt_half_s : β < s / 2 := by nlinarith
  have hβ_lt_s : β < s := by linarith
  have hs_sub_β_pos : 0 < s - β := sub_pos.mpr hβ_lt_s
  let α : ℝ := β ^ 2 / s
  have hα_pos : 0 < α := div_pos (sq_pos_of_pos hβ_pos) hs_pos
  have hα_lt_β : α < β := by dsimp only [α]; rw [div_lt_iff₀ hs_pos]; nlinarith
  have hα_lt_r : α < r := by
    have h1 : β < r * s := by nlinarith [mul_pos hr0 hs_pos]
    dsimp only [α]; rw [div_lt_iff₀ hs_pos]; nlinarith
  have hβ_sub_α_pos : 0 < β - α := sub_pos.mpr hα_lt_β
  have hΓ_2β : Γ.Pairwise fun x y ↦ 2 * β ≤ dist x y :=
    fun x hx y hy hne ↦ (by linarith : 2 * β ≤ 2 * s).trans (hΓ_2s hx hy hne)
  have hsub_β : ∀ x ∈ Γ, Metric.closedBall x β ⊆ Q :=
    fun x hx ↦ (Metric.closedBall_subset_closedBall hβ_lt_s.le).trans (hsub_s x hx)
  let Φ : X → X := annulusZeroToId β s
  have hxΦ_mem : ∀ x ∈ Γ, ∀ z : X, dist z x ≤ s → x + Φ (z - x) ∈ Q := fun x hx z hzx ↦
    hsub_s x hx <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact norm_annulusZeroToId_le_right hβ_pos hβ_lt_s (by simpa [dist_eq_norm] using hzx)
  let g₀ : Q → Y := fun z ↦
    if h : ∃ x ∈ Γ, dist (z : X) x < s then
      f₀ ⟨h.choose + Φ ((z : X) - h.choose), hxΦ_mem h.choose h.choose_spec.1 z h.choose_spec.2.le⟩
    else f₀ z
  have hg₀_on_closedBall : ∀ x (hx : x ∈ Γ) (z : Q) (hz : dist (z : X) x ≤ s),
      g₀ z = f₀ ⟨x + Φ ((z : X) - x), hxΦ_mem x hx z hz⟩ := by
    intro x hx z hz
    rcases eq_or_lt_of_le hz with h_eq | h_lt
    · simp only [g₀, not_exists_lt_of_two_mul_sep hΓ_2s hx h_eq, ↓reduceDIte]
      have hΦ_id : Φ ((z : X) - x) = (z : X) - x :=
        annulusZeroToId_of_le_norm hβ_lt_s (by simpa [dist_eq_norm] using h_eq.ge)
      congr 1; ext; simp [hΦ_id]
    · have hex : ∃ y ∈ Γ, dist (z : X) y < s := ⟨x, hx, h_lt⟩
      simp only [g₀, hex, ↓reduceDIte]
      congr 1; ext; simp [choose_eq_of_two_mul_sep hΓ_2s hex hx hz]
  have hg₀_const_β : ∀ x (hx : x ∈ Γ) (z : Q), dist (z : X) x ≤ β →
      g₀ z = f₀ ⟨x, interior_subset (hΓ_sub hx)⟩ := fun x hx z hz ↦ by
    rw [hg₀_on_closedBall x hx z (hz.trans hβ_lt_s.le)]
    congr 1; ext; simp [Φ, annulusZeroToId_of_norm_le (by simpa [dist_eq_norm] using hz)]
  have hg₀_sub_f₀ : ∀ z : Q, ‖g₀ z - f₀ z‖ ≤ β := fun z ↦ by
    by_cases h : ∃ x ∈ Γ, dist (z : X) x < s
    · obtain ⟨x, hx, hzx⟩ := h
      rw [hg₀_on_closedBall x hx z hzx.le]
      calc ‖f₀ ⟨x + Φ ((z : X) - x), hxΦ_mem x hx z hzx.le⟩ - f₀ z‖
          ≤ ‖(x + Φ ((z : X) - x)) - (z : X)‖ := f₀.norm_sub_le _ _
        _ = ‖Φ ((z : X) - x) - ((z : X) - x)‖ := by congr 1; abel
        _ ≤ β := norm_annulusZeroToId_sub_le hβ_pos hβ_lt_s _
    · simp [g₀, h, hβ_pos.le]
  let K₀ : ℝ := 1 + β / (s - β)
  have hK₀_eq : K₀ = s / (s - β) := by dsimp only [K₀]; field_simp [hs_sub_β_pos.ne']; ring
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  have hg₀_dist : ∀ z w : Q, dist (g₀ z) (g₀ w) ≤ K₀ * dist z w := by
    refine dist_le_mul_of_disjoint_balls hΓ_2s hsub_s (fun z w hz hw ↦ ?_) (fun x hx z w hz hw ↦ ?_)
    · have hnz : ¬ ∃ x ∈ Γ, dist (z : X) x < s := fun ⟨x, hx, hlt⟩ ↦ not_le_of_gt hlt (hz x hx)
      have hnw : ¬ ∃ x ∈ Γ, dist (w : X) x < s := fun ⟨x, hx, hlt⟩ ↦ not_le_of_gt hlt (hw x hx)
      simp only [g₀, hnz, hnw, ↓reduceDIte]
      have h1 : (1 : ℝ) ≤ K₀ := by dsimp only [K₀]; linarith [div_pos hβ_pos hs_sub_β_pos]
      exact (f₀.dist_le z w).trans (by simpa using mul_le_mul_of_nonneg_right h1 dist_nonneg)
    · rw [hg₀_on_closedBall x hx z hz, hg₀_on_closedBall x hx w hw]
      calc dist (f₀ ⟨x + Φ ((z : X) - x), hxΦ_mem x hx z hz⟩)
            (f₀ ⟨x + Φ ((w : X) - x), hxΦ_mem x hx w hw⟩)
          ≤ dist (Φ ((z : X) - x)) (Φ ((w : X) - x)) := by
            simpa [Subtype.dist_eq, dist_add_left] using f₀.dist_le
              ⟨x + Φ ((z : X) - x), hxΦ_mem x hx z hz⟩ ⟨x + Φ ((w : X) - x), hxΦ_mem x hx w hw⟩
        _ ≤ ((1 + Real.toNNReal (β / (s - β)) : ℝ≥0) : ℝ) * dist ((z : X) - x) ((w : X) - x) :=
            (lipschitzWith_annulusZeroToId hβ_pos hβ_lt_s).dist_le_mul _ _
        _ = K₀ * dist z w := by
            simp [K₀, Real.coe_toNNReal _ (div_nonneg hβ_pos.le hs_sub_β_pos.le), Subtype.dist_eq]
  let T : X →L[ℝ] Y := (s / (s - β)) • L
  have hT_norm : ‖T‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hs_pos hs_sub_β_pos).le]
    calc s / (s - β) * ‖L‖
        ≤ s / (s - β) * (1 - r) := mul_le_mul_of_nonneg_left hL (div_pos hs_pos hs_sub_β_pos).le
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hs_sub_β_pos]; linarith [mul_pos hr0 hs_pos]
  let Ψ : X → X := annulusIdToZero α β
  have hΨ_norm : ∀ u : X, ‖Ψ u‖ ≤ β := norm_annulusIdToZero_le hα_pos hα_lt_β
  let g₁ : Q → Y := fun z ↦
    if h : ∃ x ∈ Γ, dist (z : X) x < β then
      g₀ ⟨h.choose, interior_subset (hΓ_sub h.choose_spec.1)⟩ + T (Ψ ((z : X) - h.choose))
    else g₀ z
  have hg₁_on_closedBall : ∀ x (hx : x ∈ Γ) (z : Q), dist (z : X) x ≤ β →
      g₁ z = g₀ ⟨x, interior_subset (hΓ_sub hx)⟩ + T (Ψ ((z : X) - x)) := by
    intro x hx z hz
    rcases eq_or_lt_of_le hz with h_eq | h_lt
    · simp only [g₁, not_exists_lt_of_two_mul_sep hΓ_2β hx h_eq, ↓reduceDIte]
      have hΨ0 : Ψ ((z : X) - x) = 0 :=
        annulusIdToZero_of_le_norm hα_lt_β (by simpa [dist_eq_norm] using h_eq.ge)
      rw [hΨ0, map_zero, add_zero, hg₀_const_β x hx z hz,
        hg₀_const_β x hx ⟨x, interior_subset (hΓ_sub hx)⟩ (by simp [hβ_pos.le])]
    · have hex : ∃ y ∈ Γ, dist (z : X) y < β := ⟨x, hx, h_lt⟩
      simp only [g₁, hex, ↓reduceDIte]
      have hch := choose_eq_of_two_mul_sep hΓ_2β hex hx hz
      have hval : g₀ ⟨hex.choose, interior_subset (hΓ_sub hex.choose_spec.1)⟩ =
          g₀ ⟨x, interior_subset (hΓ_sub hx)⟩ := by congr 1; ext; exact hch
      rw [hval, hch]
  have hg₁_sub_g₀ : ∀ z : Q, ‖g₁ z - g₀ z‖ ≤ β := fun z ↦ by
    by_cases h : ∃ x ∈ Γ, dist (z : X) x < β
    · obtain ⟨x, hx, hzx⟩ := h
      rw [hg₁_on_closedBall x hx z hzx.le, hg₀_const_β x hx z hzx.le,
        hg₀_const_β x hx ⟨x, interior_subset (hΓ_sub hx)⟩ (by simp [hβ_pos.le]),
        add_sub_cancel_left]
      exact (T.le_of_opNorm_le hT_norm _).trans (by simpa using hΨ_norm ((z : X) - x))
    · simp [g₁, h, hβ_pos.le]
  have hg₁_x₀ : g₁ ⟨x₀, interior_subset (hΓ_sub hx₀Γ)⟩ = 0 := by
    rw [hg₁_on_closedBall x₀ hx₀Γ ⟨x₀, interior_subset (hΓ_sub hx₀Γ)⟩ (by simp [hβ_pos.le])]
    have hΨ0 : Ψ ((x₀ : X) - x₀) = 0 := by simp [Ψ, annulusIdToZero_zero hα_pos.le]
    rw [hΨ0, map_zero, add_zero, hg₀_const_β x₀ hx₀Γ _ (by simp [hβ_pos.le]), hf₀_x₀]
  have hα_ratio_le : α / (β - α) ≤ β / (s - β) := by
    rw [div_le_div_iff₀ hβ_sub_α_pos hs_sub_β_pos]; linarith [div_mul_cancel₀ (β ^ 2) hs_pos.ne']
  have hg₁_dist : ∀ z w : Q, dist (g₁ z) (g₁ w) ≤ K₀ * dist z w := by
    refine dist_le_mul_of_disjoint_balls hΓ_2β hsub_β (fun z w hz hw ↦ ?_) (fun x hx z w hz hw ↦ ?_)
    · have hnz : ¬ ∃ x ∈ Γ, dist (z : X) x < β := fun ⟨x, hx, hlt⟩ ↦ not_le_of_gt hlt (hz x hx)
      have hnw : ¬ ∃ x ∈ Γ, dist (w : X) x < β := fun ⟨x, hx, hlt⟩ ↦ not_le_of_gt hlt (hw x hx)
      simp only [g₁, hnz, hnw, ↓reduceDIte]; exact hg₀_dist z w
    · rw [hg₁_on_closedBall x hx z hz, hg₁_on_closedBall x hx w hw, dist_add_left,
        dist_eq_norm, ← map_sub]
      calc ‖T (Ψ ((z : X) - x) - Ψ ((w : X) - x))‖
          ≤ 1 * ‖Ψ ((z : X) - x) - Ψ ((w : X) - x)‖ := T.le_of_opNorm_le hT_norm _
        _ = dist (Ψ ((z : X) - x)) (Ψ ((w : X) - x)) := by rw [one_mul, dist_eq_norm]
        _ ≤ ((1 + Real.toNNReal (α / (β - α)) : ℝ≥0) : ℝ) * dist ((z : X) - x) ((w : X) - x) :=
            (lipschitzWith_annulusIdToZero hα_pos hα_lt_β).dist_le_mul _ _
        _ ≤ K₀ * dist z w := by
            have hK_le : ((1 + Real.toNNReal (α / (β - α)) : ℝ≥0) : ℝ) ≤ K₀ := by
              simp only [NNReal.coe_add, NNReal.coe_one,
                Real.coe_toNNReal _ (div_nonneg hα_pos.le hβ_sub_α_pos.le), K₀]; linarith
            rw [dist_sub_right, ← Subtype.dist_eq]
            exact mul_le_mul_of_nonneg_right hK_le dist_nonneg
  let scale : ℝ := (s - β) / s
  have hscale_pos : 0 < scale := div_pos hs_sub_β_pos hs_pos
  have hscale_K₀ : scale * K₀ = 1 := by
    rw [hK₀_eq]; dsimp only [scale]; field_simp [hs_pos.ne', hs_sub_β_pos.ne']
  let g_raw : Q → Y := fun z ↦ scale • g₁ z
  have hg_raw_lip : LipschitzWith 1 g_raw := LipschitzWith.mk_one fun z w ↦ by
    rw [dist_eq_norm, show g_raw z - g_raw w = scale • (g₁ z - g₁ w) from (smul_sub _ _ _).symm,
      norm_smul, Real.norm_of_nonneg hscale_pos.le, ← dist_eq_norm]
    calc scale * dist (g₁ z) (g₁ w)
        ≤ scale * (K₀ * dist z w) := mul_le_mul_of_nonneg_left (hg₁_dist z w) hscale_pos.le
      _ = dist z w := by rw [← mul_assoc, hscale_K₀, one_mul]
  let g₀_map : LipOneMap Q Y := LipOneMap.ofLipschitzWith hQ_bdd g_raw hg_raw_lip
  let g : LipOneMap Q Y := g₀_map.addConst c₀
  have hg_raw_sub_g₁ : ∀ z : Q, ‖g_raw z - g₁ z‖ ≤ 2 * β * Metric.diam Q / s := fun z ↦ by
    let p₀ : Q := ⟨x₀, interior_subset (hΓ_sub hx₀Γ)⟩
    have hd := hg₁_dist z p₀; rw [hg₁_x₀, dist_zero_right] at hd
    have hnorm_g₁ : ‖g₁ z‖ ≤ K₀ * Metric.diam Q := hd.trans (mul_le_mul_of_nonneg_left
      (by simpa [Subtype.dist_eq] using Metric.dist_le_diam_of_mem hQ_bdd z.2 p₀.2) hK₀_nonneg)
    have hc : scale - 1 = -(β / s) := by dsimp only [scale]; field_simp [hs_pos.ne']; ring
    rw [show g_raw z - g₁ z = (scale - 1) • g₁ z by rw [sub_smul, one_smul], hc,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hβ_pos hs_pos)]
    calc β / s * ‖g₁ z‖
        ≤ β / s * (K₀ * Metric.diam Q) :=
          mul_le_mul_of_nonneg_left hnorm_g₁ (div_pos hβ_pos hs_pos).le
      _ = β * Metric.diam Q / (s - β) := by rw [hK₀_eq]; field_simp [hs_pos.ne', hs_sub_β_pos.ne']
      _ ≤ β * Metric.diam Q / (s / 2) := div_le_div_of_nonneg_left
          (mul_nonneg hβ_pos.le hdiam_nonneg) (half_pos hs_pos) (by linarith)
      _ = 2 * β * Metric.diam Q / s := by field_simp [hs_pos.ne']
  have hC_lt_r : 2 * β * (s + Metric.diam Q) / s < r := by
    have h1 : 2 * β * (s + Metric.diam Q) / s < 2 * β * (1 + Metric.diam Q) / s :=
      (div_lt_div_iff_of_pos_right hs_pos).mpr (by nlinarith)
    have hcalc : 2 * β * (1 + Metric.diam Q) / s = 2 * r / 5 := by
      dsimp only [β]; field_simp [hs_pos.ne', (by positivity : (1 : ℝ) + Metric.diam Q ≠ 0)]
    linarith
  have hdist_g₀_f₀ : dist g₀_map f₀ ≤ 2 * β * (s + Metric.diam Q) / s := by
    refine (LipOneMap.dist_le_iff (by positivity)).mpr fun z ↦ ?_
    rw [LipOneMap.ofLipschitzWith_apply]
    have hsplit : g_raw z - f₀ z = (g_raw z - g₁ z) + (g₁ z - g₀ z) + (g₀ z - f₀ z) := by abel
    calc ‖g_raw z - f₀ z‖
        ≤ ‖g_raw z - g₁ z‖ + ‖g₁ z - g₀ z‖ + ‖g₀ z - f₀ z‖ :=
          (hsplit ▸ norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 2 * β * Metric.diam Q / s + β + β :=
          add_le_add (add_le_add (hg_raw_sub_g₁ z) (hg₁_sub_g₀ z)) (hg₀_sub_f₀ z)
      _ = 2 * β * (s + Metric.diam Q) / s := by field_simp [hs_pos.ne']; ring
  have hdist_eq : dist g f = dist g₀_map f₀ := by
    have hf_eq : f₀.addConst c₀ = f := by ext z; simp [f₀]
    rw [← hf_eq]; exact LipOneMap.dist_addConst_addConst g₀_map f₀ c₀
  have hball : ∀ x ∈ Γ, ∀ u ∈ Metric.closedBall (0 : X) α, x + u ∈ Q := fun x hx u hu ↦
    hsub_β x hx <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (by simpa [Metric.mem_closedBall] using hu : ‖u‖ ≤ α).trans hα_lt_β.le
  refine ⟨α, ⟨hα_pos, hα_lt_r⟩, g, hdist_eq ▸ lt_of_le_of_lt hdist_g₀_f₀ hC_lt_r, hball, ?_⟩
  intro x hx u hu
  have hu_α : ‖u‖ ≤ α := by simpa [Metric.mem_closedBall] using hu
  have hdist_xu : dist (x + u) x ≤ β := by simpa [dist_eq_norm] using hu_α.trans hα_lt_β.le
  have hΨ_u : Ψ u = u := annulusIdToZero_of_norm_le hu_α
  have hΨ_0 : Ψ 0 = 0 := annulusIdToZero_zero hα_pos.le
  have hscale_T : scale • T u = L u := by
    simp only [T, smul_apply, smul_smul, scale]
    rw [show (s - β) / s * (s / (s - β)) = 1 by field_simp [hs_pos.ne', hs_sub_β_pos.ne'], one_smul]
  have hgx_u : g ⟨x + u, hball x hx u hu⟩ =
      scale • (g₀ ⟨x, interior_subset (hΓ_sub hx)⟩ + T u) + c₀ := by
    simp only [g, g₀_map, LipOneMap.addConst_apply, LipOneMap.ofLipschitzWith_apply, g_raw]
    rw [hg₁_on_closedBall x hx ⟨x + u, hball x hx u hu⟩ hdist_xu,
      show (x + u) - x = u by abel, hΨ_u]
  have hgx : g ⟨x, interior_subset (hΓ_sub hx)⟩ =
      scale • g₀ ⟨x, interior_subset (hΓ_sub hx)⟩ + c₀ := by
    simp only [g, g₀_map, LipOneMap.addConst_apply, LipOneMap.ofLipschitzWith_apply, g_raw]
    rw [hg₁_on_closedBall x hx ⟨x, interior_subset (hΓ_sub hx)⟩ (by simp [hβ_pos.le]),
      sub_self, hΨ_0, map_zero, add_zero]
  rw [hgx_u, hgx, smul_add, hscale_T]; abel

end PlayerIIPerturbation

/-! ### 5. Nested Separated Exhaustion of $E \subseteq \mathrm{Int}\,Q$ -/

section GammaExhaustion
variable {X : Type*} [NormedAddCommGroup X]

/-- **Nested separated exhaustion**: for any subset $Q \subseteq X$ and
$E \subseteq \mathrm{Int}\,Q$, there exists a nested sequence $(\Gamma_k)_{k \in \mathbb{N}}$ of
subsets $\Gamma_k \subseteq \Gamma_{k+1} \subseteq E$ whose union $\bigcup_{k \in \mathbb{N}}
\Gamma_k$ is dense in $E$, such that each $\Gamma_k$ is uniformly separated, bounded away from
$\partial Q$, and nonempty whenever $E$ is nonempty. -/
theorem exists_monotone_uniformlySeparated_dense_subset {Q E : Set X} (hE : E ⊆ interior Q) :
    ∃ Γ : ℕ → Set X, Monotone Γ ∧ (∀ k, Γ k ⊆ E) ∧ (E ⊆ closure (⋃ k, Γ k)) ∧
      (∀ k, Metric.IsUniformlySeparated (Γ k)) ∧
      (∀ k, 0 < ⨅ x ∈ Γ k, Metric.infEDist x (frontier Q)) ∧
      (E.Nonempty → ∀ k, (Γ k).Nonempty) := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · refine ⟨fun _ ↦ ∅, monotone_const, fun _ ↦ Set.empty_subset _, by simp,
      fun _ ↦ Metric.IsUniformlySeparated.empty,
      fun _ ↦ by simp, fun h ↦ False.elim (Set.not_nonempty_empty h)⟩
  · let C : ℕ → Set X := fun k ↦
      {x ∈ E | ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ≤ Metric.infEDist x (frontier Q)}
    have hC_mono : Monotone C := fun _ _ hij _ hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)).trans hx.2⟩
    have hC_union : (⋃ k, C k) = E := by
      refine Subset.antisymm (iUnion_subset fun _ _ hx ↦ hx.1) fun x hxE ↦ ?_
      have hx_not_fr : x ∉ closure (frontier Q) := by
        rw [isClosed_frontier.closure_eq]; exact fun hfr ↦ hfr.2 (hE hxE)
      have hed_pos := Metric.infEDist_pos_iff_notMem_closure.mpr hx_not_fr
      obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧
          ENNReal.ofReal r ≤ Metric.infEDist x (frontier Q) := by
        rcases eq_or_ne (Metric.infEDist x (frontier Q)) ⊤ with htop | hne
        · exact ⟨1, one_pos, htop ▸ le_top⟩
        · exact ⟨(Metric.infEDist x (frontier Q)).toReal, ENNReal.toReal_pos hed_pos.ne' hne,
            by rw [ENNReal.ofReal_toReal hne]⟩
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact Set.mem_iUnion.mpr ⟨k, hxE, (ENNReal.ofReal_le_ofReal hk.le).trans hr_lt⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, (C n₀).Nonempty := by
      obtain ⟨x, hx⟩ := hE_ne; rw [← hC_union, Set.mem_iUnion] at hx
      exact let ⟨n₀, hxn₀⟩ := hx; ⟨n₀, x, hxn₀⟩
    let C' : ℕ → Set X := fun k ↦ C (k + n₀)
    let δ : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + n₀)
    have hC'_mono : Monotone C' := fun _ _ hij ↦ hC_mono (Nat.add_le_add_right hij n₀)
    have hδ_pos : ∀ k, 0 < δ k := fun _ ↦ pow_pos (by norm_num) _
    obtain ⟨Γ, hΓ_mono, hΓ_sub_C', hΓ_sep, -, hΓ_ne_of_C', hΓ_dense⟩ :=
      Metric.exists_monotone_isSeparatedBy_exhaustion hC'_mono
        (fun _ _ hij ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.add_le_add_right hij n₀)) hδ_pos
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat n₀))
    have hC'_union : (⋃ k, C' k) = E := Subset.antisymm (iUnion_subset fun _ _ hx ↦ hx.1)
      fun x hx ↦ by
        rw [← hC_union, Set.mem_iUnion] at hx
        exact let ⟨m, hxm⟩ := hx; Set.mem_iUnion.mpr ⟨m, hC_mono (Nat.le_add_right m n₀) hxm⟩
    exact ⟨Γ, hΓ_mono, fun k _ hx ↦ (hΓ_sub_C' k hx).1, hC'_union ▸ hΓ_dense,
      fun k ↦ (hΓ_sep k).isUniformlySeparated (hδ_pos k),
      fun k ↦ lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hδ_pos k))
        (le_iInf₂ fun x hx ↦ (hΓ_sub_C' k hx).2),
      fun _ k ↦ hΓ_ne_of_C' k (hn₀.mono (hC_mono (Nat.le_add_left n₀ k)))⟩
end GammaExhaustion

/-! ### 6. Banach--Mazur Game for a Single Operator -/

section BanachMazurSingleOp
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Single-operator residuality**: let $X$ be a normed space, $Y$ be a
Banach space, $Q \subseteq X$ be bounded, $E \subseteq \mathrm{Int}\,Q$, and
$T \in \mathcal{L}(X, Y)$ with $\|T\| < 1$. Then the set
$\mathcal{H}_T = \{f \in \mathrm{Lip}_1(Q, Y) : \{x \in E : T \in \mathcal{D}_f(x)\}
\text{ is residual in } E\}$ is residual in $\mathrm{Lip}_1(Q, Y)$. -/
theorem mem_residual_single_op_approxDerivSetOn {Q E : Set X}
    (hQ_bdd : Bornology.IsBounded Q) (hE : E ⊆ interior Q) {T : X →L[ℝ] Y} (hT : ‖T‖ < 1) :
    {f : LipOneMap Q Y | {x : E | T ∈ approxDerivSetOn Q f x} ∈ residual E} ∈
      residual (LipOneMap Q Y) := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · refine Filter.mem_of_superset Filter.univ_mem fun f _ ↦ ?_
    have heq : {x : (∅ : Set X) | T ∈ approxDerivSetOn Q f x} = Set.univ :=
      Set.eq_univ_of_forall fun x : (∅ : Set X) ↦ x.2.elim
    change {x : (∅ : Set X) | T ∈ approxDerivSetOn Q f x} ∈ residual (∅ : Set X)
    rw [heq]; exact Filter.univ_mem
  obtain ⟨Γ, hΓ_mono, hΓ_sub_E, hΓ_dense, hΓ_sep, hΓ_fr, hΓ_ne⟩ :=
    exists_monotone_uniformlySeparated_dense_subset hE
  have h1T_pos : 0 < 1 - ‖T‖ := sub_pos.mpr hT
  let P : ℕ → LipOneMap Q Y → ℝ → LipOneMap Q Y → ℝ → Prop := fun k f r g s ↦
    Metric.closedBall g s ⊆ Metric.ball f r ∧
    ∃ α ∈ Set.Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ (k + 1) * (1 - ‖T‖)),
      s < α / (4 * ((k : ℝ) + 1)) ∧
      ∃ hball : ∀ x ∈ Γ k, ∀ u ∈ Metric.closedBall (0 : X) α, x + u ∈ Q,
        ∀ x (hx : x ∈ Γ k) u (hu : u ∈ Metric.closedBall (0 : X) α),
          g ⟨x + u, hball x hx u hu⟩ = g ⟨x, interior_subset (hE (hΓ_sub_E k hx))⟩ + T u
  refine TopologicalSpace.mem_residual_of_ball_strategy (P := P) ?_ ?_
  · intro k f r hr
    let r' : ℝ := min (r / 2) ((2 : ℝ)⁻¹ ^ (k + 1) * (1 - ‖T‖))
    have hr'_pos : 0 < r' := lt_min (half_pos hr) (by positivity)
    have hr'_le_half : r' ≤ r / 2 := min_le_left _ _
    have hr'_le_bound : r' ≤ (2 : ℝ)⁻¹ ^ (k + 1) * (1 - ‖T‖) := min_le_right _ _
    have hr'_lt_one : r' < 1 := by
      have hpow_lt : (2 : ℝ)⁻¹ ^ (k + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
      have h1T_le : 1 - ‖T‖ ≤ 1 := sub_le_self 1 (norm_nonneg T)
      exact lt_of_le_of_lt hr'_le_bound (by nlinarith)
    have hT_le : ‖T‖ ≤ 1 - r' := by
      have hbound_le : (2 : ℝ)⁻¹ ^ (k + 1) * (1 - ‖T‖) ≤ 1 * (1 - ‖T‖) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) h1T_pos.le
      linarith
    obtain ⟨α, ⟨hα_pos, hα_lt_r'⟩, g, hdist_gf, hball, hg_eq⟩ :=
      exists_lipOneMap_dist_lt_and_apply_add_eq hQ_bdd hr'_pos hr'_lt_one hT_le f
        (hΓ_ne hE_ne k) (fun x hx ↦ hE (hΓ_sub_E k hx)) (hΓ_sep k) (hΓ_fr k)
    have hdist_lt_r : dist g f < r :=
      lt_of_lt_of_le hdist_gf (hr'_le_half.trans (half_lt_self hr).le)
    let s : ℝ := min ((r - dist g f) / 2) (α / (8 * ((k : ℝ) + 1)))
    have hs_pos : 0 < s := lt_min (half_pos (sub_pos.mpr hdist_lt_r)) (by positivity)
    have hs_closed_sub : Metric.closedBall g s ⊆ Metric.ball f r := fun h hh ↦ by
      rw [Metric.mem_ball]
      have hhg := Metric.mem_closedBall.mp hh
      have hs_gap : s ≤ (r - dist g f) / 2 := min_le_left _ _
      linarith [dist_triangle h g f]
    have hs_lt_α : s < α / (4 * ((k : ℝ) + 1)) := lt_of_le_of_lt (min_le_right _ _)
      (div_lt_div_of_pos_left hα_pos (by positivity) (by linarith))
    exact ⟨g, s, hs_pos, Metric.ball_subset_closedBall.trans hs_closed_sub,
      hs_closed_sub, ⟨α, ⟨hα_pos, lt_of_lt_of_le hα_lt_r' hr'_le_bound⟩, hs_lt_α, hball, hg_eq⟩⟩
  · intro _ gSeq _ sSeq _ hs _ hsub_fg hP
    have hpow_lim : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hgeom : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * (1 - ‖T‖)) atTop (𝓝 0) := by
      simpa using (hpow_lim.comp (tendsto_add_atTop_nat 1)).mul_const (1 - ‖T‖)
    have hs_lim : Tendsto sSeq atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hs k).le) (fun k ↦ ?_) hgeom
      obtain ⟨-, α, ⟨_, hα_ub⟩, hs_lt, -⟩ := hP k
      have h4k : (1 : ℝ) ≤ 4 * ((k : ℝ) + 1) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hdiv_le : α / (4 * ((k : ℝ) + 1)) ≤ α := div_le_self (by linarith) h4k
      linarith
    obtain ⟨g, hg_iInter, _⟩ := Metric.exists_iInter_ball_eq_singleton_of_closedBall_subset
      (fun k ↦ (hs k).le) (fun k ↦ (hP (k + 1)).1.trans (hsub_fg k)) hs_lim
    rw [hg_iInter, Set.singleton_subset_iff]
    change {x : E | T ∈ approxDerivSetOn Q g x} ∈ residual E
    have hg_mem_ball : ∀ k, dist g (gSeq k) < sSeq k := fun k ↦
      Metric.mem_ball.mp (Set.mem_iInter.mp (hg_iInter.symm ▸ Set.mem_singleton g) k)
    let U : ℕ → Set E := fun k ↦ Subtype.val ⁻¹' (⋃ x ∈ Γ k, Metric.ball x (sSeq k))
    have hU_open : ∀ k, IsOpen (U k) := fun k ↦
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).preimage continuous_subtype_val
    let V : ℕ → Set E := fun n ↦ ⋃ k ≥ n, U k
    have hV_open : ∀ n, IsOpen (V n) :=
      fun _ ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hU_open k
    have hV_dense : ∀ n, Dense (V n) := fun n ↦ Metric.dense_iff.mpr fun y ε hε ↦ by
      obtain ⟨w, hw_union, hwy⟩ := Metric.mem_closure_iff.mp (hΓ_dense y.2) ε hε
      obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp hw_union
      let k := max m n
      have hwk : w ∈ Γ k := hΓ_mono (le_max_left m n) hwm
      exact ⟨⟨w, hΓ_sub_E k hwk⟩, by simpa [Subtype.dist_eq, dist_comm] using hwy,
        Set.mem_iUnion₂.mpr ⟨k, le_max_right m n,
          Set.mem_iUnion₂.mpr ⟨w, hwk, Metric.mem_ball_self (hs k)⟩⟩⟩
    have hJ_res : (⋂ n, V n) ∈ residual E := countable_iInter_mem.mpr fun n ↦
      residual_of_dense_open (hV_open n) (hV_dense n)
    refine Filter.mem_of_superset hJ_res fun y hyJ ↦ ?_
    have hy_int : (y : X) ∈ interior Q := hE y.2
    change T ∈ approxDerivSetOn Q g y
    rw [mem_approxDerivSetOn_iff_forall_pos hy_int]
    intro ε hε δ hδ
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hgeom (δ / 2) (half_pos hδ)
    obtain ⟨k, hkN, hyUk⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hyJ (max N₁ N₂))
    obtain ⟨xk, hxkΓ, hy_xk⟩ := Set.mem_iUnion₂.mp hyUk
    have hdist_yxk : dist (y : X) xk < sSeq k := Metric.mem_ball.mp hy_xk
    obtain ⟨-, αk, ⟨hαk_pos, hαk_ub⟩, hsk_lt_αk, hball_k, hgk_eq⟩ := hP k
    have h1_div_k : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hle : (N₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hkN)
      nlinarith [(div_lt_iff₀ hε).mp hN₁]
    have hαk_lt_half_δ : αk < δ / 2 := by
      have hN₂_est := hN₂ k ((le_max_right N₁ N₂).trans hkN)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN₂_est
      exact lt_trans hαk_ub hN₂_est
    have hsk_lt_αk4 : sSeq k < αk / 4 := lt_of_lt_of_le hsk_lt_αk <|
      div_le_div_of_nonneg_left hαk_pos.le (by norm_num)
        (by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
    let ρ : ℝ := αk / 2
    have hρ_pos : 0 < ρ := half_pos hαk_pos
    have hyxk_norm : ‖(y : X) - xk‖ < sSeq k := by simpa [dist_eq_norm] using hdist_yxk
    have hsub_yρ : Metric.closedBall (y : X) ρ ⊆ Q := fun z hz ↦ by
      have hzy : ‖z - (y : X)‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hzxk_mem : z - xk ∈ Metric.closedBall (0 : X) αk := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖z - xk‖ ≤ ‖z - (y : X)‖ + ‖(y : X) - xk‖ := by
          simpa using norm_add_le (z - (y : X)) ((y : X) - xk)
        dsimp only [ρ] at hzy; linarith
      exact add_sub_cancel xk z ▸ hball_k xk hxkΓ (z - xk) hzxk_mem
    refine ⟨ρ, ⟨hρ_pos, by dsimp only [ρ]; linarith⟩, hsub_yρ, fun u hu ↦ ?_⟩
    have hu_ρ : ‖u‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hu
    let w : X := ((y : X) - xk) + u
    have hw_αk : w ∈ Metric.closedBall (0 : X) αk := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le ((y : X) - xk) u; dsimp only [ρ] at hu_ρ; linarith
    have hyxk_αk : (y : X) - xk ∈ Metric.closedBall (0 : X) αk := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    let pyu : Q := ⟨(y : X) + u, hsub_yρ (by simpa [dist_eq_norm] using hu)⟩
    let py : Q := ⟨y, interior_subset hy_int⟩
    let pxk : Q := ⟨xk, interior_subset (hE (hΓ_sub_E k hxkΓ))⟩
    have hgk_yu : gSeq k pyu = gSeq k pxk + T w :=
      (show pyu = ⟨xk + w, hball_k xk hxkΓ w hw_αk⟩ by ext; dsimp only [pyu, w]; abel) ▸
        hgk_eq xk hxkΓ w hw_αk
    have hgk_y : gSeq k py = gSeq k pxk + T ((y : X) - xk) :=
      (show py = ⟨xk + ((y : X) - xk), hball_k xk hxkΓ _ hyxk_αk⟩ by ext; dsimp only [py]; abel) ▸
        hgk_eq xk hxkΓ ((y : X) - xk) hyxk_αk
    have hgk_cancel : gSeq k pyu - gSeq k py - T u = 0 := by
      rw [hgk_yu, hgk_y, show T w = T ((y : X) - xk) + T u from map_add T _ u]; abel
    have hsplit : g pyu - g py - T u =
        (g pyu - gSeq k pyu) + (gSeq k py - g py) + (gSeq k pyu - gSeq k py - T u) := by abel
    have h1 := LipOneMap.norm_sub_apply_le_dist g (gSeq k) pyu
    have h2 : ‖gSeq k py - g py‖ ≤ dist g (gSeq k) := by
      rw [norm_sub_rev]; exact LipOneMap.norm_sub_apply_le_dist g (gSeq k) py
    have hg_dist : dist g (gSeq k) < sSeq k := hg_mem_ball k
    calc ‖g pyu - g py - T u‖
        ≤ ‖g pyu - gSeq k pyu‖ + ‖gSeq k py - g py‖ + ‖gSeq k pyu - gSeq k py - T u‖ :=
          (hsplit ▸ norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ sSeq k + sSeq k + 0 := by rw [hgk_cancel, norm_zero]; linarith
      _ ≤ 2 * (αk / (4 * ((k : ℝ) + 1))) := by linarith
      _ = (1 / ((k : ℝ) + 1)) * ρ := by
          dsimp only [ρ]; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring
      _ ≤ ε * ρ := mul_le_mul_of_nonneg_right h1_div_k.le hρ_pos.le
end BanachMazurSingleOp

/-! ### 7. Main Theorem: Residual Extreme Non-Differentiability at a Typical Point -/

section MainTheorem
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Extreme non-differentiability at a typical point of a set**:
for any normed space $X$, Banach space $Y$, separable subspace $W \subseteq \mathcal{L}(X, Y)$,
bounded $Q \subseteq X$, and $E \subseteq \mathrm{Int}\,Q$, the set of $f \in \mathrm{Lip}_1(Q, Y)$
whose extreme non-differentiability locus $\{x \in E : \mathcal{D}_f(x) \supseteq \mathbb{B}_W\}$
is residual in $E$ is residual in $\mathrm{Lip}_1(Q, Y)$. -/
theorem mem_residual_typical_nonsep {Q E : Set X} (W : Submodule ℝ (X →L[ℝ] Y))
    [SeparableSpace W] (hQ_bdd : Bornology.IsBounded Q) (hE : E ⊆ interior Q) :
    {f : LipOneMap Q Y |
      {x : E | (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x} ∈
        residual E} ∈ residual (LipOneMap Q Y) := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · refine Filter.mem_of_superset Filter.univ_mem fun f _ ↦ ?_
    have heq : {x : (∅ : Set X) |
        (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x} = Set.univ :=
      Set.eq_univ_of_forall fun x : (∅ : Set X) ↦ x.2.elim
    change {x : (∅ : Set X) |
      (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x} ∈
      residual (∅ : Set X)
    rw [heq]; exact Filter.univ_mem
  let openBallW : Set W := Metric.ball (0 : W) 1
  have : SeparableSpace openBallW :=
    (TopologicalSpace.IsSeparable.of_separableSpace openBallW).separableSpace
  have : Nonempty openBallW := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq openBallW
  let TSeq : ℕ → X →L[ℝ] Y := fun n ↦ ((seq n : openBallW) : W)
  have hTSeq_norm : ∀ n, ‖TSeq n‖ < 1 := fun n ↦ by
    have hmem : (seq n : W) ∈ Metric.ball (0 : W) 1 := (seq n).2
    rwa [Metric.mem_ball, dist_zero_right] at hmem
  have hInter_res :
      (⋂ n, {f : LipOneMap Q Y | {x : E | TSeq n ∈ approxDerivSetOn Q f x} ∈ residual E}) ∈
        residual (LipOneMap Q Y) := countable_iInter_mem.mpr fun n ↦
    mem_residual_single_op_approxDerivSetOn hQ_bdd hE (hTSeq_norm n)
  refine Filter.mem_of_superset hInter_res fun f hf ↦ ?_
  have hP_res : (⋂ n, {x : E | TSeq n ∈ approxDerivSetOn Q f x}) ∈ residual E :=
    countable_iInter_mem.mpr fun n ↦ Set.mem_iInter.mp hf n
  refine Filter.mem_of_superset hP_res fun x hx T ⟨hTW, hT_ball⟩ ↦ ?_
  apply (isClosed_approxDerivSetOn Q f x).closure_subset_iff.mpr
    (Set.range_subset_iff.mpr fun n ↦ Set.mem_iInter.mp hx n)
  rw [Metric.mem_closure_iff]; intro ε hε
  have hw_cl_open : (⟨T, hTW⟩ : W) ∈ closure openBallW := by
    rw [closure_ball (0 : W) one_ne_zero]
    simpa [Metric.mem_closedBall, dist_zero_right] using hT_ball
  obtain ⟨y, hy_open, hwy⟩ := Metric.mem_closure_iff.mp hw_cl_open (ε / 2) (half_pos hε)
  obtain ⟨n, hny⟩ := Metric.denseRange_iff.mp hseq_dense ⟨y, hy_open⟩ (ε / 2) (half_pos hε)
  refine ⟨TSeq n, ⟨n, rfl⟩, ?_⟩
  have hd1 : dist T y.1 < ε / 2 := by simpa [Subtype.dist_eq] using hwy
  have hd2 : dist y.1 (TSeq n) < ε / 2 := by
    have : dist (seq n) ⟨y, hy_open⟩ < ε / 2 := by simpa [dist_comm] using hny
    simpa [TSeq, Subtype.dist_eq, dist_comm] using this
  linarith [dist_triangle T y.1 (TSeq n)]
end MainTheorem

/-! ### 8. Euclidean Unit-Cube Corollary -/

section UnitCubeCorollary

/-- The closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
theorem euclideanUnitCube_def (d : ℕ) :
    euclideanUnitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_euclideanUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanUnitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The open unit cube $(0, 1)^d \subseteq \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanOpenUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}
theorem euclideanOpenUnitCube_def (d : ℕ) :
    euclideanOpenUnitCube d = {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_euclideanOpenUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanOpenUnitCube d ↔ ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- `[0, 1]^d` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_euclideanUnitCube (d : ℕ) : Bornology.IsBounded (euclideanUnitCube d) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
  have himg : euclideanUnitCube d = e '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, hEq⟩ i ↦ hEq ▸ hy i (Set.mem_univ i)⟩
  rw [himg]; exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous).isBounded

/-- `(0, 1)^d` is open and contained in `interior ([0, 1]^d)`. -/
theorem euclideanOpenUnitCube_subset_interior (d : ℕ) :
    euclideanOpenUnitCube d ⊆ interior (euclideanUnitCube d) := by
  have heq : euclideanOpenUnitCube d =
      ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [mem_euclideanOpenUnitCube_iff]
  refine interior_maximal (fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)) ?_
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- **Euclidean unit-cube non-differentiability corollary**:
let $d \ge 1$ and $S \subseteq (0, 1)^d$ be arbitrary. Then there is a residual subset of
$\mathrm{Lip}_1([0, 1]^d, \mathbb{R})$ such that for every $f$ in that residual subset, the set of
points in $S$ at which $f$ fails to be differentiable is residual in $S$. -/
theorem mem_residual_nondiff_unitCube {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ euclideanOpenUnitCube d) :
    {f : LipOneMap (euclideanUnitCube d) ℝ |
      {x : S | ¬ DifferentiableWithinAt ℝ
        (Function.extend Subtype.val (⇑f) 0) (euclideanUnitCube d) x} ∈ residual S} ∈
      residual (LipOneMap (euclideanUnitCube d) ℝ) := by
  have hS_int : S ⊆ interior (euclideanUnitCube d) :=
    hS.trans (euclideanOpenUnitCube_subset_interior d)
  let W : Submodule ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) := ⊤
  have hres := mem_residual_typical_nonsep (X := EuclideanSpace ℝ (Fin d)) (Y := ℝ)
    W (isBounded_euclideanUnitCube d) hS_int
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj i₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hL_norm : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v ↦ by
    simpa [L, one_mul] using PiLp.norm_apply_le v i₀
  have hL_e₀ : L e₀ = 1 := by simp [L, e₀]
  have hL_ne_neg : L ≠ -L := fun h ↦ by
    have hv := DFunLike.congr_fun h e₀; simp only [neg_apply, hL_e₀] at hv; linarith
  refine Filter.mem_of_superset hres fun f hf ↦ ?_
  have hf' : {x : S | (W : Set (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) ∩
      Metric.closedBall 0 1 ⊆ approxDerivSetOn (euclideanUnitCube d) f x} ∈ residual S := hf
  refine Filter.mem_of_superset hf' fun x hx ↦ ?_
  have hL_mem : L ∈ approxDerivSetOn (euclideanUnitCube d) f x :=
    hx ⟨trivial, by simpa [Metric.mem_closedBall, dist_zero_right] using hL_norm⟩
  have hnegL_mem : -L ∈ approxDerivSetOn (euclideanUnitCube d) f x :=
    hx ⟨trivial, by simpa [Metric.mem_closedBall, dist_zero_right] using hL_norm⟩
  exact not_differentiableWithinAt_of_two_mem_approxDerivSetOn (hS_int x.2)
    hL_mem hnegL_mem hL_ne_neg

end UnitCubeCorollary

end Papers.arxiv_2504_04117
