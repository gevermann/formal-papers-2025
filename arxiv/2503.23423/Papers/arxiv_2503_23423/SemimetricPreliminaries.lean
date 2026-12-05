module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Construction of
   graph-directed invariant sets of weak contractions on semi-metric spaces", arXiv:2503.23423,
   https://arxiv.org/abs/2503.23423, DOI: https://doi.org/10.1007/s00010-025-01189-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import PaperLib.Topology.UniformSpace.Premetric

/-!
# Semimetric and Premetric Preliminaries, Weak Contractions, and Kuratowski Noncompactness

This module formalizes the foundational definitions, preliminary lemmas, and statement-sharpness
counterexamples from Section 1.1 and Subsections 2.1–2.3 of Kazuki Okamura, *Construction of
graph-directed invariant sets of weak contractions on semi-metric spaces* (`arXiv:2503.23423v2`).

## Main declarations

- `Metric.semimetricBall`, `Metric.semimetricThickening`, `Metric.semimetricClosure`,
  `Metric.IsSemimetricClosed`, `Metric.IsSemimetricCompact`, `Metric.IsSemimetricRelCompact`:
  open $d$-balls $B(x, r)$, $r$-neighborhoods $H(r)$, closures, and closed, compact, and relatively
  compact subsets in `Metric.semimetricTopology d`.
- `Metric.isSemimetric_iff_isSymmetricPremetric`, `Metric.basicTriangleSet`,
  `Metric.basicTriangleFun`, `Metric.basicTriangleFun_eq_semimetricTriangleModulus`,
  `Metric.IsRegularPremetric`, `Metric.isRegularPremetric_iff_isRegularSemimetric`,
  `Metric.IsNormalPremetric`, `Metric.IsNormalSemimetric`, `Metric.isNormalSemimetric_dist`:
  symmetric premetrics, basic triangle sets and functions, and regular and normal properties.
- `Metric.IsSemimetricBounded`, `Metric.semimetricDiam`,
  `Metric.isSemimetricBounded_iff_semimetricDiam_lt_top`,
  `Metric.isSemimetricBounded_range_of_isSemimetricCauchy`,
  `Metric.isSemimetricBounded_semimetricThickening`, `Metric.isSemimetricBounded_union`:
  boundedness, diameter characterization, and permanence properties on normal spaces.
- `IsRightContComparison`, `isComparisonFunction_zero_and_apply_lt_self`,
  `IsRightContComparison.sup`, `IsRightContComparison.finsetSup'`,
  `Metric.IsSemimetricPhiContraction`,
  `Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction`,
  `Metric.tendsto_iterate_fixedPt_of_isSemimetricPhiContraction`,
  `Metric.isSemimetricCauchy_and_bounded_iterate`: right-continuous comparison functions,
  $\varphi$-contractions, the Bessenyei–Páles fixed-point theorem, and Cauchy bounded orbits.
- `Metric.semimetricKuratowski`, `Metric.semimetricKuratowski_union_le`,
  `Metric.semimetricKuratowski_biUnion_finset_le`, `Metric.semimetricKuratowski_image_lt`,
  `Metric.semimetricKuratowski_eq_zero_of_isSemimetricRelCompact`,
  `Metric.semimetricKuratowski_eq_zero_iff_isSemimetricRelCompact`: Kuratowski measure of
  noncompactness, condensing property, and relative-compactness characterization.
- `Metric.nonRegularOptionDist`, `Metric.nonRegularOptionShift`,
  `Metric.not_exists_fixedPt_nonRegularOptionShift`,
  `Metric.semimetricKuratowski_univ_Ioo_zero_one`,
  `Metric.not_isSemimetricRelCompact_univ_Ioo_zero_one`: sharpness counterexamples in Lean with
  standard axioms illustrating the omitted regularity and completeness hypotheses.

## Source correspondence

- Source file: `gdset-arXiv-v2.tex` (`arXiv:2503.23423v2`)
- Section 1.1 (`lines 101–141`) and `\label{subsec:premetric}` (`lines 191–260`):
  `Metric.semimetricBall`, `Metric.semimetricThickening`, `Metric.semimetricClosure`,
  `Metric.IsSemimetricClosed`, `Metric.IsSemimetricCompact`, `Metric.IsSemimetricRelCompact`,
  `Metric.isSemimetric_iff_isSymmetricPremetric`, `Metric.basicTriangleSet`,
  `Metric.diag_mem_basicTriangleSet`, `Metric.basicTriangleFun`,
  `Metric.basicTriangleFun_eq_semimetricTriangleModulus`, `Metric.IsRegularPremetric`,
  `Metric.isRegularPremetric_iff_isRegularSemimetric`, `Metric.IsNormalPremetric`,
  `Metric.IsNormalSemimetric`, `Metric.isNormalSemimetric_dist`, `Metric.IsSemimetricBounded`,
  `Metric.semimetricDiam`.
- `\label{lem:bounded-basic}`: `Metric.isSemimetricBounded_iff_semimetricDiam_lt_top`,
  `Metric.isSemimetricBounded_iff_semimetricDiam_lt_top_of_isNormalPremetric`.
- `\label{lem:conseq-normal-semi}`: `Metric.isSemimetricBounded_range_of_isSemimetricCauchy`,
  `Metric.isSemimetricBounded_range_of_isSemimetricCauchy_of_isNormalPremetric`,
  `Metric.isSemimetricBounded_semimetricThickening`,
  `Metric.isSemimetricBounded_semimetricThickening_of_isNormalPremetric`,
  `Metric.isSemimetricBounded_union`, `Metric.isSemimetricBounded_union_of_isNormalPremetric`,
  `Metric.isSemimetricBounded_biUnion_finset`,
  `Metric.isSemimetricBounded_biUnion_finset_of_isNormalPremetric`.
- `\label{subsec:contra-fix}` (`lines 262–366`) and `\label{lem:comparison-basic}`:
  `IsRightContComparison`, `isComparisonFunction_zero_and_apply_lt_self`,
  `IsRightContComparison.sup`, `IsRightContComparison.finsetSup'`,
  `Metric.IsSemimetricPhiContraction`.
- `\label{thm:Bessenyei-Pales-FP}`:
  `Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction`,
  `Metric.tendsto_iterate_fixedPt_of_isSemimetricPhiContraction`,
  `Metric.nonRegularOptionDist`, `Metric.nonRegularOptionShift`,
  `Metric.not_exists_fixedPt_nonRegularOptionShift`.
- `\label{lem:Cauchy-bounded-normal-regular}`: `Metric.isSemimetricCauchy_and_bounded_iterate`.
- `\label{subsec:Kuratowski}` (`lines 369–410`) and `\label{eq:Kuratowski-union}`:
  `Metric.semimetricKuratowski`, `Metric.semimetricKuratowski_lt_top_of_bounded`,
  `Metric.semimetricKuratowski_union_le`, `Metric.semimetricKuratowski_biUnion_finset_le`.
- `\label{lem:condense}`: `Metric.semimetricKuratowski_image_lt`,
  `Metric.semimetricKuratowski_image_eq_zero_of_eq_zero`.
- `\label{lem:zero-Kuratowski-implies-rel-cpt}`:
  `Metric.semimetricKuratowski_eq_zero_of_isSemimetricRelCompact`,
  `Metric.semimetricKuratowski_eq_zero_iff_isSemimetricRelCompact`,
  `Metric.semimetricKuratowski_univ_Ioo_zero_one`,
  `Metric.not_isSemimetricRelCompact_univ_Ioo_zero_one`.
-/

@[expose] public section

open Metric

namespace Papers.arxiv_2503_23423

section RightContComparison

open Filter Set Topology

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *right-continuous comparison function* if
it is a Matkowski–Rus comparison function and is right-continuous at every $t \ge 0$. -/
def IsRightContComparison (φ : ℝ → ℝ) : Prop :=
  IsComparisonFunction φ ∧ ∀ t ≥ 0, ContinuousWithinAt φ (Set.Ici t) t
theorem isRightContComparison_def (φ : ℝ → ℝ) :
    IsRightContComparison φ =
      (IsComparisonFunction φ ∧ ∀ t ≥ 0, ContinuousWithinAt φ (Set.Ici t) t) := rfl
@[simp, grind =] theorem isRightContComparison_iff {φ : ℝ → ℝ} :
    IsRightContComparison φ ↔
      IsComparisonFunction φ ∧ ∀ t ≥ 0, ContinuousWithinAt φ (Set.Ici t) t := Iff.rfl
theorem IsRightContComparison.isComparisonFunction {φ : ℝ → ℝ} (hφ : IsRightContComparison φ) :
    IsComparisonFunction φ := hφ.1
theorem IsRightContComparison.continuousWithinAt {φ : ℝ → ℝ} (hφ : IsRightContComparison φ)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousWithinAt φ (Set.Ici t) t := hφ.2 t ht

/-- Right-hand limit bound: if $b \le \varphi(r)$ for all $r > a$ with $a \ge 0$, then
$b \le \varphi(a)$. -/
theorem IsRightContComparison.le_apply_of_forall_gt {φ : ℝ → ℝ} (hφ : IsRightContComparison φ)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ r > a, b ≤ φ r) : b ≤ φ a :=
  ge_of_tendsto ((hφ.continuousWithinAt ha).tendsto.mono_left
    (nhdsWithin_mono a Set.Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall h)

/-- Extended-real right-hand limit bound: if $B \le \mathrm{ofReal}(\varphi(r))$ for all $r > a$
with $a \ge 0$, then $B \le \mathrm{ofReal}(\varphi(a))$. -/
theorem IsRightContComparison.le_ofReal_apply_of_forall_gt {φ : ℝ → ℝ}
    (hφ : IsRightContComparison φ) {a : ℝ} {B : ENNReal} (ha : 0 ≤ a)
    (h : ∀ r > a, B ≤ ENNReal.ofReal (φ r)) : B ≤ ENNReal.ofReal (φ a) :=
  ge_of_tendsto ((ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
    (hφ.continuousWithinAt ha)).tendsto.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall h)

/-- Every linear contraction profile $t \mapsto c t$ with $c \in [0, 1)$ is right-continuous. -/
theorem isRightContComparison_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsRightContComparison (fun t ↦ c * t) :=
  ⟨isComparisonFunction_const_mul hc0 hc1,
    fun _ _ ↦ (continuous_const.mul continuous_id).continuousAt.continuousWithinAt⟩

/-- The rational comparison function $t \mapsto t / (t + 1)$ is right-continuous. -/
theorem isRightContComparison_ratComparison : IsRightContComparison ratComparison :=
  ⟨isComparisonFunction_ratComparison, fun _ ht ↦ by
    rw [ratComparison_def]
    exact (ContinuousAt.div continuousAt_id (continuousAt_id.add continuousAt_const)
      (by dsimp; linarith)).continuousWithinAt⟩

/-- Every comparison function $\varphi$ satisfies $\varphi(0) = 0$ and $\varphi(t) < t$ for all
$t > 0$. -/
theorem isComparisonFunction_zero_and_apply_lt_self {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ) :
    φ 0 = 0 ∧ ∀ t > 0, φ t < t :=
  ⟨hφ.map_zero, fun _ ht ↦ hφ.apply_lt_self ht⟩

/-- The pointwise maximum $\max(\varphi_1, \varphi_2)$ of two right-continuous comparison functions
is a right-continuous comparison function. -/
theorem IsRightContComparison.sup {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsRightContComparison φ₁)
    (h₂ : IsRightContComparison φ₂) : IsRightContComparison (fun t ↦ max (φ₁ t) (φ₂ t)) := by
  let φ : ℝ → ℝ := fun t ↦ max (φ₁ t) (φ₂ t)
  have hrc : ∀ t ≥ 0, ContinuousWithinAt φ (Set.Ici t) t := fun t ht ↦
    (h₁.continuousWithinAt ht).sup (h₂.continuousWithinAt ht)
  have hmaps : MapsTo φ (Set.Ici 0) (Set.Ici 0) := fun t ht ↦
    (h₁.isComparisonFunction.apply_nonneg ht).trans (le_max_left _ _)
  have hmono : MonotoneOn φ (Set.Ici 0) := fun _ ha _ hb hab ↦
    max_le_max (h₁.isComparisonFunction.monotoneOn ha hb hab)
      (h₂.isComparisonFunction.monotoneOn ha hb hab)
  have hlt : ∀ s > 0, φ s < s := fun s hs ↦
    max_lt (h₁.isComparisonFunction.apply_lt_self hs) (h₂.isComparisonFunction.apply_lt_self hs)
  have hle : ∀ s ≥ 0, φ s ≤ s := fun s hs ↦ hs.eq_or_lt.elim
    (fun h ↦ by simp [← h, φ, h₁.isComparisonFunction.map_zero, h₂.isComparisonFunction.map_zero])
    fun h ↦ (hlt s h).le
  refine ⟨⟨hmaps, hmono, fun t ht ↦ ?_⟩, hrc⟩
  let u : ℕ → ℝ := fun n ↦ (φ^[n]) t
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ (hmaps.iterate n) ht.le
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    simpa only [u, Function.iterate_succ_apply'] using hle (u n) (hu_nn n)
  have hbdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nn n⟩
  let t₀ : ℝ := ⨅ n, u n
  have htend : Tendsto u atTop (𝓝 t₀) := tendsto_atTop_ciInf hu_anti hbdd
  have ht₀_nn : 0 ≤ t₀ := le_ciInf hu_nn
  have htend_within : Tendsto u atTop (𝓝[Set.Ici t₀] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
      (Eventually.of_forall fun n ↦ ciInf_le hbdd n)
  have htend_phi : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 (φ t₀)) := by
    simpa only [u, Function.iterate_succ_apply', Function.comp_def] using
      (hrc t₀ ht₀_nn).tendsto.comp htend_within
  have hfix : φ t₀ = t₀ :=
    tendsto_nhds_unique htend_phi ((tendsto_add_atTop_iff_nat 1).mpr htend)
  have ht₀_eq : t₀ = 0 := by
    by_contra hne; exact (hlt t₀ (lt_of_le_of_ne ht₀_nn (Ne.symm hne))).ne hfix
  exact ht₀_eq ▸ htend

/-- The pointwise supremum over a nonempty `Finset` of right-continuous comparison functions is a
right-continuous comparison function. -/
theorem IsRightContComparison.finsetSup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i ∈ s, IsRightContComparison (φ i)) :
    IsRightContComparison (fun t ↦ s.sup' hs (fun i ↦ φ i t)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.sup'_singleton] using hφ a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun x ↦ (t.cons a ha).sup' (t.cons_nonempty ha) (fun i ↦ φ i x)) =
        fun x ↦ max (φ a x) (t.sup' ht (fun i ↦ φ i x)) :=
      funext fun x ↦ Finset.sup'_cons ht (fun i ↦ φ i x)
    exact heq ▸ (hφ a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))

end RightContComparison

open Filter Set Topology
open scoped ENNReal NNReal

namespace Metric

/-! ### Balls, thickenings, closures, and compact sets in `semimetricTopology` -/

section BallsAndTopology

variable {X : Type*}

/-- The open $d$-ball $B(x, r) = \{y \in X \mid d(x, y) < r\}$ centered at $x$ of radius $r$. -/
def semimetricBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y : X | d x y < r}
theorem semimetricBall_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    semimetricBall d x r = {y : X | d x y < r} := rfl
@[simp, grind =] theorem mem_semimetricBall_iff {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ semimetricBall d x r ↔ d x y < r := Iff.rfl

/-- Center membership $x \in B(x, r)$ when $d(x, x) = 0$ and $r > 0$. -/
theorem self_mem_semimetricBall {d : X → X → ℝ} {x : X} {r : ℝ} (h0 : d x x = 0) (hr : 0 < r) :
    x ∈ semimetricBall d x r := by simpa only [mem_semimetricBall_iff, h0] using hr

/-- Monotonicity of `Metric.semimetricBall` in the radius. -/
theorem semimetricBall_mono {d : X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    semimetricBall d x r₁ ⊆ semimetricBall d x r₂ := fun _ hy ↦ lt_of_lt_of_le hy hr

/-- On any pseudometric space, `semimetricBall dist x r` agrees with `Metric.ball x r`. -/
theorem semimetricBall_dist [PseudoMetricSpace X] (x : X) (r : ℝ) :
    semimetricBall (dist : X → X → ℝ) x r = _root_.Metric.ball x r := by
  ext y; simp [mem_semimetricBall_iff, _root_.Metric.mem_ball, dist_comm]

/-- The $r$-neighborhood (thickening) $H(r) = \bigcup_{x \in H} B(x, r)$ of $H \subseteq X$. -/
def semimetricThickening (d : X → X → ℝ) (H : Set X) (r : ℝ) : Set X :=
  ⋃ x ∈ H, semimetricBall d x r
theorem semimetricThickening_def (d : X → X → ℝ) (H : Set X) (r : ℝ) :
    semimetricThickening d H r = ⋃ x ∈ H, semimetricBall d x r := rfl
@[simp, grind =] theorem mem_semimetricThickening_iff {d : X → X → ℝ} {H : Set X} {r : ℝ} {y : X} :
    y ∈ semimetricThickening d H r ↔ ∃ x ∈ H, d x y < r := by simp [semimetricThickening_def]
@[simp] theorem semimetricThickening_empty (d : X → X → ℝ) (r : ℝ) :
    semimetricThickening d (∅ : Set X) r = ∅ := by simp [semimetricThickening_def]
@[simp] theorem semimetricThickening_singleton (d : X → X → ℝ) (x : X) (r : ℝ) :
    semimetricThickening d ({x} : Set X) r = semimetricBall d x r := by
  simp [semimetricThickening_def]

/-- Every subset $H \subseteq X$ is contained in $H(r)$ for $r > 0$ when $d(x, x) = 0$. -/
theorem subset_semimetricThickening {d : X → X → ℝ} (h0 : ∀ x, d x x = 0) {H : Set X} {r : ℝ}
    (hr : 0 < r) : H ⊆ semimetricThickening d H r :=
  fun x hx ↦ mem_semimetricThickening_iff.mpr ⟨x, hx, by simpa only [h0 x] using hr⟩

/-- Monotonicity of `Metric.semimetricThickening` in the subset argument. -/
theorem semimetricThickening_mono_set {d : X → X → ℝ} {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) (r : ℝ) :
    semimetricThickening d H₁ r ⊆ semimetricThickening d H₂ r :=
  fun _ hy ↦ let ⟨x, hx, hxy⟩ := mem_semimetricThickening_iff.mp hy
    mem_semimetricThickening_iff.mpr ⟨x, h hx, hxy⟩

/-- Monotonicity of `Metric.semimetricThickening` in the radius argument. -/
theorem semimetricThickening_mono_radius {d : X → X → ℝ} (H : Set X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    semimetricThickening d H r₁ ⊆ semimetricThickening d H r₂ :=
  fun _ hy ↦ let ⟨x, hx, hxy⟩ := mem_semimetricThickening_iff.mp hy
    mem_semimetricThickening_iff.mpr ⟨x, hx, hxy.trans_le hr⟩

/-- Closure $\overline{H}$ of $H \subseteq X$ in `Metric.semimetricTopology d`. -/
def semimetricClosure (d : X → X → ℝ) (H : Set X) : Set X := @closure X (semimetricTopology d) H
theorem semimetricClosure_def (d : X → X → ℝ) (H : Set X) :
    semimetricClosure d H = @closure X (semimetricTopology d) H := rfl

/-- Closedness of $H \subseteq X$ in `Metric.semimetricTopology d`. -/
def IsSemimetricClosed (d : X → X → ℝ) (H : Set X) : Prop := @IsClosed X (semimetricTopology d) H
theorem isSemimetricClosed_def (d : X → X → ℝ) (H : Set X) :
    IsSemimetricClosed d H = @IsClosed X (semimetricTopology d) H := rfl
@[simp, grind =] theorem isSemimetricClosed_iff {d : X → X → ℝ} {H : Set X} :
    IsSemimetricClosed d H ↔ @IsClosed X (semimetricTopology d) H := Iff.rfl

/-- Compactness of $H \subseteq X$ in `Metric.semimetricTopology d`. -/
def IsSemimetricCompact (d : X → X → ℝ) (H : Set X) : Prop := @IsCompact X (semimetricTopology d) H
theorem isSemimetricCompact_def (d : X → X → ℝ) (H : Set X) :
    IsSemimetricCompact d H = @IsCompact X (semimetricTopology d) H := rfl
@[simp, grind =] theorem isSemimetricCompact_iff {d : X → X → ℝ} {H : Set X} :
    IsSemimetricCompact d H ↔ @IsCompact X (semimetricTopology d) H := Iff.rfl

/-- Relative compactness of $H \subseteq X$ in `Metric.semimetricTopology d`. -/
def IsSemimetricRelCompact (d : X → X → ℝ) (H : Set X) : Prop :=
  @IsCompact X (semimetricTopology d) (semimetricClosure d H)
theorem isSemimetricRelCompact_def (d : X → X → ℝ) (H : Set X) :
    IsSemimetricRelCompact d H = @IsCompact X (semimetricTopology d) (semimetricClosure d H) := rfl
@[simp, grind =] theorem isSemimetricRelCompact_iff {d : X → X → ℝ} {H : Set X} :
    IsSemimetricRelCompact d H ↔ @IsCompact X (semimetricTopology d) (semimetricClosure d H) :=
  Iff.rfl

/-- Every set is contained in its semimetric closure. -/
theorem subset_semimetricClosure (d : X → X → ℝ) (H : Set X) : H ⊆ semimetricClosure d H :=
  @subset_closure X (semimetricTopology d) H

/-- Monotonicity of `Metric.semimetricClosure`. -/
theorem semimetricClosure_mono {d : X → X → ℝ} {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    semimetricClosure d H₁ ⊆ semimetricClosure d H₂ :=
  @closure_mono X (semimetricTopology d) H₁ H₂ h

/-- `Metric.semimetricClosure d H` is closed with respect to $d$. -/
theorem isSemimetricClosed_semimetricClosure (d : X → X → ℝ) (H : Set X) :
    IsSemimetricClosed d (semimetricClosure d H) := @isClosed_closure X (semimetricTopology d) H

/-- A $d$-closed set equals its `Metric.semimetricClosure`. -/
theorem IsSemimetricClosed.semimetricClosure_eq {d : X → X → ℝ} {H : Set X}
    (hH : IsSemimetricClosed d H) : semimetricClosure d H = H :=
  @IsClosed.closure_eq X (semimetricTopology d) H hH

/-- Minimality of `Metric.semimetricClosure` among $d$-closed supersets. -/
theorem semimetricClosure_minimal {d : X → X → ℝ} {H K : Set X} (hHK : H ⊆ K)
    (hK : IsSemimetricClosed d K) : semimetricClosure d H ⊆ K :=
  @closure_minimal X (semimetricTopology d) H K hHK hK

@[simp] theorem semimetricClosure_idem (d : X → X → ℝ) (H : Set X) :
    semimetricClosure d (semimetricClosure d H) = semimetricClosure d H :=
  @closure_closure X (semimetricTopology d) H

@[simp] theorem semimetricClosure_nonempty_iff {d : X → X → ℝ} {H : Set X} :
    (semimetricClosure d H).Nonempty ↔ H.Nonempty :=
  @closure_nonempty_iff X (semimetricTopology d) H

/-- Every $d$-closed set contains every point $x$ admitting $u_n \in H$ with $d(x, u_n) \to 0$. -/
theorem IsSemimetricClosed.mem_of_tendsto {d : X → X → ℝ} {H : Set X}
    (hH : IsSemimetricClosed d H) {x : X} {u : ℕ → X} (hu : ∀ n, u n ∈ H)
    (htend : Tendsto (fun n ↦ d x (u n)) atTop (𝓝 0)) : x ∈ H := by
  by_contra hx
  obtain ⟨r, hr, hsub⟩ := isOpen_semimetricTopology_iff.mp
    (@IsClosed.isOpen_compl X (semimetricTopology d) H hH) x hx
  obtain ⟨n, hn⟩ := _root_.Metric.tendsto_atTop.mp htend r hr
  have habs := hn n le_rfl
  rw [Real.dist_eq, sub_zero] at habs
  exact hsub ((le_abs_self _).trans_lt habs) (hu n)

/-- Sequential characterization of `Metric.semimetricClosure` for a regular semimetric $d$. -/
theorem mem_semimetricClosure_iff_exists_seq_tendsto {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    {H : Set X} {x : X} :
    x ∈ semimetricClosure d H ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ H) ∧ Tendsto (fun n ↦ d x (u n)) atTop (𝓝 0) := by
  let _ : MetricSpace X := hd.toMetricSpace
  rw [semimetricClosure_def, ← hd.toTopologicalSpace_toMetricSpace, mem_closure_iff_seq_limit]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [hd.toTopologicalSpace_toMetricSpace, tendsto_semimetricTopology_iff hd]

/-- For a regular semimetric $d$, every $d$-compact set is $d$-closed. -/
theorem IsSemimetricCompact.isSemimetricClosed {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    {H : Set X} (hH : IsSemimetricCompact d H) : IsSemimetricClosed d H := by
  let _ : TopologicalSpace X := semimetricTopology d
  have _ : T2Space X := t2Space_semimetricTopology hd
  exact (isSemimetricCompact_iff.mp hH).isClosed

/-- Continuous maps in `semimetricTopology` preserve `Metric.IsSemimetricCompact`. -/
theorem IsSemimetricCompact.image_of_continuous {Y : Type*} {d₁ : X → X → ℝ} {d₂ : Y → Y → ℝ}
    {H : Set X} (hH : IsSemimetricCompact d₁ H) {f : X → Y}
    (hf : @Continuous X Y (semimetricTopology d₁) (semimetricTopology d₂) f) :
    IsSemimetricCompact d₂ (f '' H) :=
  @IsCompact.image X Y (semimetricTopology d₁) (semimetricTopology d₂) H f hH hf

/-- Binary union of $d$-compact sets is $d$-compact. -/
theorem IsSemimetricCompact.union {d : X → X → ℝ} {H₁ H₂ : Set X}
    (h₁ : IsSemimetricCompact d H₁) (h₂ : IsSemimetricCompact d H₂) :
    IsSemimetricCompact d (H₁ ∪ H₂) := @IsCompact.union X (semimetricTopology d) H₁ H₂ h₁ h₂

/-- `Finset`-indexed union of $d$-compact sets is $d$-compact. -/
theorem IsSemimetricCompact.biUnion_finset {ι : Type*} {d : X → X → ℝ} (s : Finset ι)
    {H : ι → Set X} (hH : ∀ i ∈ s, IsSemimetricCompact d (H i)) :
    IsSemimetricCompact d (⋃ i ∈ s, H i) :=
  @Finset.isCompact_biUnion X ι (semimetricTopology d) s H hH

end BallsAndTopology

/-! ### Symmetric premetrics, basic triangle function, and regular/normal properties -/

section PremetricModulusAndProperties

variable {X : Type*}

/-- A binary function $d : X \to X \to \mathbb{R}$ is a semimetric if and only if it is a
symmetric premetric satisfying positivity ($d(x, y) = 0 \implies x = y$). -/
theorem isSemimetric_iff_isSymmetricPremetric {d : X → X → ℝ} :
    IsSemimetric d ↔ QuasiUniformity.IsSymmetricPremetric d ∧ ∀ x y, d x y = 0 → x = y := by
  rw [isSemimetric_iff, QuasiUniformity.isSymmetricPremetric_iff, QuasiUniformity.isPremetric_iff]
  exact ⟨fun ⟨hnn, h0, hsym⟩ ↦ ⟨⟨⟨hnn, fun x ↦ (h0 x x).mpr rfl⟩, hsym⟩, fun x y h ↦ (h0 x y).mp h⟩,
    fun ⟨⟨⟨hnn, hself⟩, hsym⟩, hsep⟩ ↦
      ⟨hnn, fun x y ↦ ⟨hsep x y, fun hxy ↦ hxy ▸ hself x⟩, hsym⟩⟩

/-- Every semimetric is a symmetric premetric. -/
theorem IsSemimetric.isSymmetricPremetric {d : X → X → ℝ} (hd : IsSemimetric d) :
    QuasiUniformity.IsSymmetricPremetric d := (isSemimetric_iff_isSymmetricPremetric.mp hd).1

/-- The basic triangle set
$\mathcal{I}(u, v) = \{(x, y) \in X \times X \mid \exists z \in X,\; d(x, z) \le u \wedge
d(y, z) \le v\}$. -/
def basicTriangleSet (d : X → X → ℝ) (u v : ℝ) : Set (X × X) :=
  {p : X × X | ∃ z : X, d p.1 z ≤ u ∧ d p.2 z ≤ v}
theorem basicTriangleSet_def (d : X → X → ℝ) (u v : ℝ) :
    basicTriangleSet d u v = {p : X × X | ∃ z : X, d p.1 z ≤ u ∧ d p.2 z ≤ v} := rfl
@[simp, grind =] theorem mem_basicTriangleSet_iff {d : X → X → ℝ} {u v : ℝ} {p : X × X} :
    p ∈ basicTriangleSet d u v ↔ ∃ z : X, d p.1 z ≤ u ∧ d p.2 z ≤ v := Iff.rfl

/-- Every diagonal pair $(x, x)$ belongs to `basicTriangleSet d u v` whenever $d(x, x) = 0$ and
$u, v \ge 0$. -/
theorem diag_mem_basicTriangleSet {d : X → X → ℝ} {x : X} {u v : ℝ} (hx : d x x = 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : (x, x) ∈ basicTriangleSet d u v :=
  ⟨x, hx.le.trans hu, hx.le.trans hv⟩

/-- On a nonempty space where $d$ vanishes on the diagonal, `basicTriangleSet d u v` is nonempty
for all $u, v \ge 0$. -/
theorem basicTriangleSet_nonempty [Nonempty X] {d : X → X → ℝ} (hd : ∀ x, d x x = 0) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : (basicTriangleSet d u v).Nonempty :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨(x, x), diag_mem_basicTriangleSet (hd x) hu hv⟩

/-- The basic triangle function
$\Phi_d(u, v) = \sup_{(x, y) \in \mathcal{I}(u, v)} \mathrm{ofReal}(d(x, y)) \in [0, \infty]$. -/
noncomputable def basicTriangleFun (d : X → X → ℝ) (u v : ℝ) : ℝ≥0∞ :=
  ⨆ p ∈ basicTriangleSet d u v, ENNReal.ofReal (d p.1 p.2)
theorem basicTriangleFun_def (d : X → X → ℝ) (u v : ℝ) :
    basicTriangleFun d u v = ⨆ p ∈ basicTriangleSet d u v, ENNReal.ofReal (d p.1 p.2) := rfl

/-- For any symmetric $d : X \to X \to \mathbb{R}$, `basicTriangleFun d u v` agrees identically
with `semimetricTriangleModulus d u v`. -/
theorem basicTriangleFun_eq_semimetricTriangleModulus {d : X → X → ℝ}
    (hcomm : ∀ x y, d x y = d y x) (u v : ℝ) :
    basicTriangleFun d u v = semimetricTriangleModulus d u v := by
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) ?_
  · obtain ⟨z, hxz, hyz⟩ := mem_basicTriangleSet_iff.mp hp
    exact ofReal_le_semimetricTriangleModulus hxz (hcomm z p.2 ▸ hyz)
  · rw [semimetricTriangleModulus_def, basicTriangleFun_def]
    exact iSup_le fun x ↦ iSup_le fun z ↦ iSup_le fun y ↦ iSup_le fun hxz ↦ iSup_le fun hzy ↦
      le_iSup₂_of_le (x, y) ⟨z, hxz, hcomm y z ▸ hzy⟩ le_rfl

/-- A symmetric premetric $d$ satisfies the *regular* property if its basic triangle function is
continuous at $(0, 0)$ within $[0, \infty) \times [0, \infty)$. -/
def IsRegularPremetric (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsSymmetricPremetric d ∧
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ semimetricTriangleModulus d p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (0, 0)
theorem isRegularPremetric_def (d : X → X → ℝ) :
    IsRegularPremetric d =
      (QuasiUniformity.IsSymmetricPremetric d ∧
        ContinuousWithinAt (fun p : ℝ × ℝ ↦ semimetricTriangleModulus d p.1 p.2)
          (Set.Ici 0 ×ˢ Set.Ici 0) (0, 0)) := rfl
@[simp, grind =] theorem isRegularPremetric_iff {d : X → X → ℝ} :
    IsRegularPremetric d ↔
      QuasiUniformity.IsSymmetricPremetric d ∧
        ContinuousWithinAt (fun p : ℝ × ℝ ↦ semimetricTriangleModulus d p.1 p.2)
          (Set.Ici 0 ×ˢ Set.Ici 0) (0, 0) := Iff.rfl
theorem IsRegularPremetric.isSymmetricPremetric {d : X → X → ℝ} (hd : IsRegularPremetric d) :
    QuasiUniformity.IsSymmetricPremetric d := hd.1

/-- For any semimetric $d$, `IsRegularPremetric d` is equivalent to `IsRegularSemimetric d`. -/
theorem isRegularPremetric_iff_isRegularSemimetric {d : X → X → ℝ} (hd : IsSemimetric d) :
    IsRegularPremetric d ↔ IsRegularSemimetric d := by
  refine ⟨fun hpre ↦ ?_, fun hreg ↦ ⟨IsSemimetric.isSymmetricPremetric hd,
    ((isRegularSemimetric_iff_continuousAt_triangleModulus.mp hreg).2).continuousWithinAt⟩⟩
  have hsub : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ⊆ Set.Ici 0 ×ˢ Set.Ici 0 :=
    fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  have h0 := hpre.2.tendsto.mono_left (nhdsWithin_mono (0, 0) hsub)
  rw [semimetricTriangleModulus_zero_zero hd] at h0
  exact isRegularSemimetric_iff_tendsto_triangleModulus_nhdsWithin.mpr ⟨hd, h0⟩

/-- Every regular semimetric is a regular symmetric premetric. -/
theorem IsRegularSemimetric.isRegularPremetric {d : X → X → ℝ} (hd : IsRegularSemimetric d) :
    IsRegularPremetric d := (isRegularPremetric_iff_isRegularSemimetric hd.isSemimetric).mpr hd

/-- Sufficient criterion for `Metric.IsRegularPremetric`: convergence of
`semimetricTriangleModulus` to $0$ within $[0, \infty) \times [0, \infty)$ at $(0, 0)$. -/
theorem isRegularPremetric_of_tendsto_nhdsWithin_zero {d : X → X → ℝ}
    (hd : QuasiUniformity.IsSymmetricPremetric d)
    (htend : Tendsto (fun p : ℝ × ℝ ↦ semimetricTriangleModulus d p.1 p.2)
      (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (0, 0)) (𝓝 0)) : IsRegularPremetric d := by
  have hpure : pure ((0 : ℝ), (0 : ℝ)) ≤ 𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (0, 0) :=
    le_inf (pure_le_nhds (0, 0)) (le_principal_iff.mpr ⟨le_rfl, le_rfl⟩)
  have h00 : semimetricTriangleModulus d 0 0 = 0 :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (htend.mono_left hpure)
  exact ⟨hd, by rw [ContinuousWithinAt, h00]; exact htend⟩

/-- Scale extraction for `Metric.IsRegularPremetric`: for any $M > \Phi_d(0, 0)$, there exists
$\delta > 0$ with $\Phi_d(\delta, \delta) < M$. -/
theorem IsRegularPremetric.exists_pos_triangleModulus_lt {d : X → X → ℝ}
    (hd : IsRegularPremetric d) {M : ℝ≥0∞} (hM : semimetricTriangleModulus d 0 0 < M) :
    ∃ δ > 0, semimetricTriangleModulus d δ δ < M := by
  obtain ⟨r, hr, hball⟩ := _root_.Metric.mem_nhdsWithin_iff.mp (hd.2.eventually (Iio_mem_nhds hM))
  refine ⟨r / 2, half_pos hr, @hball (r / 2, r / 2)
    ⟨?_, Set.mk_mem_prod (half_pos hr).le (half_pos hr).le⟩⟩
  rw [_root_.Metric.mem_ball, Prod.dist_eq, max_self, Real.dist_eq, sub_zero,
    abs_of_pos (half_pos hr)]
  exact half_lt_self hr

/-- A symmetric premetric $d$ satisfies the *normal* property if $\Phi_d(u, v) \ne \infty$ for all
$u, v \ge 0$. -/
def IsNormalPremetric (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsSymmetricPremetric d ∧ ∀ u ≥ 0, ∀ v ≥ 0, semimetricTriangleModulus d u v ≠ ⊤
theorem isNormalPremetric_def (d : X → X → ℝ) :
    IsNormalPremetric d =
      (QuasiUniformity.IsSymmetricPremetric d ∧
        ∀ u ≥ 0, ∀ v ≥ 0, semimetricTriangleModulus d u v ≠ ⊤) := rfl
@[simp, grind =] theorem isNormalPremetric_iff {d : X → X → ℝ} :
    IsNormalPremetric d ↔
      QuasiUniformity.IsSymmetricPremetric d ∧
        ∀ u ≥ 0, ∀ v ≥ 0, semimetricTriangleModulus d u v ≠ ⊤ := Iff.rfl
theorem IsNormalPremetric.isSymmetricPremetric {d : X → X → ℝ} (hd : IsNormalPremetric d) :
    QuasiUniformity.IsSymmetricPremetric d := hd.1
theorem IsNormalPremetric.triangleModulus_ne_top {d : X → X → ℝ} (hd : IsNormalPremetric d)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : semimetricTriangleModulus d u v ≠ ⊤ := hd.2 u hu v hv
theorem IsNormalPremetric.triangleModulus_lt_top {d : X → X → ℝ} (hd : IsNormalPremetric d)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : semimetricTriangleModulus d u v < ⊤ :=
  (hd.triangleModulus_ne_top hu hv).lt_top

/-- Real-valued two-step triangle bound $d(x, z) \le \Phi_d(u, v).\mathrm{toReal}$ for a normal
premetric whenever $0 \le u$, $0 \le v$, $d(x, y) \le u$, and $d(y, z) \le v$. -/
theorem IsNormalPremetric.dist_le_toReal_triangleModulus {d : X → X → ℝ}
    (hd : IsNormalPremetric d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {x y z : X}
    (hxy : d x y ≤ u) (hyz : d y z ≤ v) : d x z ≤ (semimetricTriangleModulus d u v).toReal := by
  have hle := ENNReal.toReal_mono (hd.triangleModulus_ne_top hu hv)
    (ofReal_le_semimetricTriangleModulus hxy hyz)
  rwa [ENNReal.toReal_ofReal (hd.isSymmetricPremetric.isPremetric.nonneg x z)] at hle

/-- A semimetric $d$ satisfies the *normal* property if $\Phi_d(u, v) \ne \infty$ for all
$u, v \ge 0$. -/
def IsNormalSemimetric (d : X → X → ℝ) : Prop :=
  IsSemimetric d ∧ ∀ u ≥ 0, ∀ v ≥ 0, semimetricTriangleModulus d u v ≠ ⊤
theorem isNormalSemimetric_def (d : X → X → ℝ) :
    IsNormalSemimetric d =
      (IsSemimetric d ∧ ∀ u ≥ 0, ∀ v ≥ 0, semimetricTriangleModulus d u v ≠ ⊤) := rfl
@[simp, grind =] theorem isNormalSemimetric_iff {d : X → X → ℝ} :
    IsNormalSemimetric d ↔
      IsSemimetric d ∧ ∀ u ≥ 0, ∀ v ≥ 0, semimetricTriangleModulus d u v ≠ ⊤ := Iff.rfl
theorem IsNormalSemimetric.isSemimetric {d : X → X → ℝ} (hd : IsNormalSemimetric d) :
    IsSemimetric d := hd.1

/-- Every normal semimetric is a normal symmetric premetric. -/
theorem IsNormalSemimetric.isNormalPremetric {d : X → X → ℝ} (hd : IsNormalSemimetric d) :
    IsNormalPremetric d := ⟨IsSemimetric.isSymmetricPremetric hd.1, hd.2⟩

/-- For any semimetric $d$, `IsNormalPremetric d` is equivalent to `IsNormalSemimetric d`. -/
theorem isNormalPremetric_iff_isNormalSemimetric {d : X → X → ℝ} (hd : IsSemimetric d) :
    IsNormalPremetric d ↔ IsNormalSemimetric d :=
  ⟨fun h ↦ ⟨hd, h.2⟩, IsNormalSemimetric.isNormalPremetric⟩

variable (X) in
/-- Every metric `dist` on a metric space $X$ is a normal semimetric. -/
theorem isNormalSemimetric_dist [MetricSpace X] : IsNormalSemimetric (dist : X → X → ℝ) := by
  refine ⟨isSemimetric_dist X, fun u _ v _ ↦ ?_⟩
  have hle : semimetricTriangleModulus (dist : X → X → ℝ) u v ≤ ENNReal.ofReal (u + v) := by
    rw [semimetricTriangleModulus_def]
    exact iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦
      ENNReal.ofReal_le_ofReal ((dist_triangle x y z).trans (add_le_add hxy hyz))
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

end PremetricModulusAndProperties

/-! ### Bounded sets, diameter, and consequences of the normal property -/

section BoundedAndDiameter

variable {X : Type*}

/-- A subset $H \subseteq X$ is *bounded* with respect to $d$ if $H \subseteq B(x_0, r_0)$ for some
$x_0 \in X$ and $r_0 > 0$. -/
def IsSemimetricBounded (d : X → X → ℝ) (H : Set X) : Prop :=
  ∃ x₀ : X, ∃ r₀ > 0, H ⊆ semimetricBall d x₀ r₀
theorem isSemimetricBounded_def (d : X → X → ℝ) (H : Set X) :
    IsSemimetricBounded d H = (∃ x₀ : X, ∃ r₀ > 0, H ⊆ semimetricBall d x₀ r₀) := rfl
@[simp, grind =] theorem isSemimetricBounded_iff {d : X → X → ℝ} {H : Set X} :
    IsSemimetricBounded d H ↔ ∃ x₀ : X, ∃ r₀ > 0, H ⊆ semimetricBall d x₀ r₀ := Iff.rfl

/-- Subsets of bounded sets remain bounded. -/
theorem IsSemimetricBounded.mono {d : X → X → ℝ} {H₁ H₂ : Set X}
    (hH : IsSemimetricBounded d H₂) (hsub : H₁ ⊆ H₂) : IsSemimetricBounded d H₁ :=
  let ⟨x₀, r₀, hr₀, h⟩ := hH; ⟨x₀, r₀, hr₀, hsub.trans h⟩

/-- Every singleton $\{x\}$ is bounded when $d(x, x) = 0$. -/
theorem isSemimetricBounded_singleton {d : X → X → ℝ} {x : X} (hx : d x x = 0) :
    IsSemimetricBounded d ({x} : Set X) :=
  ⟨x, 1, zero_lt_one, singleton_subset_iff.mpr (self_mem_semimetricBall hx zero_lt_one)⟩

/-- Extended-real diameter $\mathrm{diam}(H) = \sup_{x, y \in H} \mathrm{ofReal}(d(x, y)) \in
[0, \infty]$ of a subset $H \subseteq X$. -/
noncomputable def semimetricDiam (d : X → X → ℝ) (H : Set X) : ℝ≥0∞ :=
  ⨆ (x ∈ H) (y ∈ H), ENNReal.ofReal (d x y)
theorem semimetricDiam_def (d : X → X → ℝ) (H : Set X) :
    semimetricDiam d H = ⨆ (x ∈ H) (y ∈ H), ENNReal.ofReal (d x y) := rfl
@[simp] theorem semimetricDiam_empty (d : X → X → ℝ) : semimetricDiam d (∅ : Set X) = 0 := by
  simp [semimetricDiam_def]

/-- Pairwise distance bound `ofReal (d x y) ≤ semimetricDiam d H` for $x, y \in H$. -/
theorem ofReal_le_semimetricDiam {d : X → X → ℝ} {H : Set X} {x y : X} (hx : x ∈ H) (hy : y ∈ H) :
    ENNReal.ofReal (d x y) ≤ semimetricDiam d H :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Real-valued pairwise bound `d x y ≤ (semimetricDiam d H).toReal` when $d \ge 0$ and
$\mathrm{diam}(H) \ne \top$. -/
theorem dist_le_toReal_semimetricDiam {d : X → X → ℝ} (hnn : ∀ x y, 0 ≤ d x y) {H : Set X}
    (hfin : semimetricDiam d H ≠ ⊤) {x y : X} (hx : x ∈ H) (hy : y ∈ H) :
    d x y ≤ (semimetricDiam d H).toReal := by
  have hle := ENNReal.toReal_mono hfin (ofReal_le_semimetricDiam hx hy)
  rwa [ENNReal.toReal_ofReal (hnn x y)] at hle

/-- Monotonicity of `Metric.semimetricDiam`. -/
theorem semimetricDiam_mono {d : X → X → ℝ} {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    semimetricDiam d H₁ ≤ semimetricDiam d H₂ :=
  iSup₂_le fun _ hx ↦ iSup₂_le fun _ hy ↦ ofReal_le_semimetricDiam (h hx) (h hy)

/-- On a normal symmetric premetric space, a nonempty subset $H \subseteq X$ is bounded if and only
if $\mathrm{diam}(H) < \infty$. -/
theorem isSemimetricBounded_iff_semimetricDiam_lt_top_of_isNormalPremetric {d : X → X → ℝ}
    (hd : IsNormalPremetric d) {H : Set X} (hH : H.Nonempty) :
    IsSemimetricBounded d H ↔ semimetricDiam d H < ⊤ := by
  refine ⟨fun ⟨x₀, r₀, hr₀, hsub⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · refine (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_).trans_lt
      (hd.triangleModulus_lt_top hr₀.le hr₀.le)
    exact ofReal_le_semimetricTriangleModulus
      (hd.isSymmetricPremetric.symm x x₀ ▸ (hsub hx).le) (hsub hy).le
  · obtain ⟨x₀, hx₀⟩ := hH
    refine ⟨x₀, (semimetricDiam d H).toReal + 1, by positivity, fun y hy ↦ ?_⟩
    exact (dist_le_toReal_semimetricDiam hd.isSymmetricPremetric.isPremetric.nonneg hlt.ne
      hx₀ hy).trans_lt (lt_add_one _)

/-- On a normal semimetric space, a nonempty subset $H \subseteq X$ is bounded if and only if
$\mathrm{diam}(H) < \infty$. -/
theorem isSemimetricBounded_iff_semimetricDiam_lt_top {d : X → X → ℝ} (hd : IsNormalSemimetric d)
    {H : Set X} (hH : H.Nonempty) : IsSemimetricBounded d H ↔ semimetricDiam d H < ⊤ :=
  isSemimetricBounded_iff_semimetricDiam_lt_top_of_isNormalPremetric hd.isNormalPremetric hH

/-- Every $d$-Cauchy sequence in a normal symmetric premetric space has bounded range. -/
theorem isSemimetricBounded_range_of_isSemimetricCauchy_of_isNormalPremetric {d : X → X → ℝ}
    (hd : IsNormalPremetric d) {u : ℕ → X} (hu : IsSemimetricCauchy d u) :
    IsSemimetricBounded d (Set.range u) := by
  have hnn := hd.isSymmetricPremetric.isPremetric.nonneg
  obtain ⟨N, hN⟩ := isSemimetricCauchy_iff.mp hu 1 zero_lt_one
  let S : ℝ := ∑ i ∈ Finset.range N, d (u 0) (u i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hnn (u 0) (u i)
  let M : ℝ := (semimetricTriangleModulus d (d (u 0) (u N)) 1).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨u 0, S + M + 1, by positivity, ?_⟩
  rintro _ ⟨i, rfl⟩; rw [mem_semimetricBall_iff]
  rcases lt_or_ge i N with hi | hi
  · linarith [Finset.single_le_sum (fun j _ ↦ hnn (u 0) (u j)) (Finset.mem_range.mpr hi)]
  · linarith [hd.dist_le_toReal_triangleModulus (hnn (u 0) (u N)) zero_le_one le_rfl
      (hN le_rfl hi).le]

/-- Every $d$-Cauchy sequence in a normal semimetric space has bounded range. -/
theorem isSemimetricBounded_range_of_isSemimetricCauchy {d : X → X → ℝ}
    (hd : IsNormalSemimetric d) {u : ℕ → X} (hu : IsSemimetricCauchy d u) :
    IsSemimetricBounded d (Set.range u) :=
  isSemimetricBounded_range_of_isSemimetricCauchy_of_isNormalPremetric hd.isNormalPremetric hu

/-- On a normal symmetric premetric space, $H(r)$ is bounded whenever $H$ is bounded and $r > 0$. -/
theorem isSemimetricBounded_semimetricThickening_of_isNormalPremetric {d : X → X → ℝ}
    (hd : IsNormalPremetric d) {H : Set X} (hH : IsSemimetricBounded d H) {r : ℝ} (hr : 0 < r) :
    IsSemimetricBounded d (semimetricThickening d H r) := by
  obtain ⟨x₀, r₀, hr₀, hsub⟩ := hH
  refine ⟨x₀, (semimetricTriangleModulus d r₀ r).toReal + 1, by positivity, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := mem_semimetricThickening_iff.mp hy
  exact (hd.dist_le_toReal_triangleModulus hr₀.le hr.le (hsub hz).le hzy.le).trans_lt (lt_add_one _)

/-- On a normal semimetric space, $H(r)$ is bounded whenever $H$ is bounded and $r > 0$. -/
theorem isSemimetricBounded_semimetricThickening {d : X → X → ℝ} (hd : IsNormalSemimetric d)
    {H : Set X} (hH : IsSemimetricBounded d H) {r : ℝ} (hr : 0 < r) :
    IsSemimetricBounded d (semimetricThickening d H r) :=
  isSemimetricBounded_semimetricThickening_of_isNormalPremetric hd.isNormalPremetric hH hr

/-- On a normal symmetric premetric space, the union of two bounded subsets is bounded. -/
theorem isSemimetricBounded_union_of_isNormalPremetric {d : X → X → ℝ} (hd : IsNormalPremetric d)
    {H₁ H₂ : Set X} (h₁ : IsSemimetricBounded d H₁) (h₂ : IsSemimetricBounded d H₂) :
    IsSemimetricBounded d (H₁ ∪ H₂) := by
  obtain ⟨x₁, r₁, hr₁, hsub₁⟩ := h₁
  obtain ⟨x₂, r₂, hr₂, hsub₂⟩ := h₂
  have hnn := hd.isSymmetricPremetric.isPremetric.nonneg
  let M : ℝ := (semimetricTriangleModulus d (d x₁ x₂) r₂).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨x₁, r₁ + M + 1, by positivity, ?_⟩
  rintro y (hy₁ | hy₂)
  · have hlt : d x₁ y < r₁ := hsub₁ hy₁; rw [mem_semimetricBall_iff]; linarith
  · have hle : d x₁ y ≤ M :=
      hd.dist_le_toReal_triangleModulus (hnn x₁ x₂) hr₂.le le_rfl (hsub₂ hy₂).le
    rw [mem_semimetricBall_iff]; linarith

/-- On a normal semimetric space, the union of two bounded subsets is bounded. -/
theorem isSemimetricBounded_union {d : X → X → ℝ} (hd : IsNormalSemimetric d) {H₁ H₂ : Set X}
    (h₁ : IsSemimetricBounded d H₁) (h₂ : IsSemimetricBounded d H₂) :
    IsSemimetricBounded d (H₁ ∪ H₂) :=
  isSemimetricBounded_union_of_isNormalPremetric hd.isNormalPremetric h₁ h₂

/-- On a normal symmetric premetric space, a nonempty `Finset`-indexed union of bounded subsets is
bounded. -/
theorem isSemimetricBounded_biUnion_finset_of_isNormalPremetric {ι : Type*} {d : X → X → ℝ}
    (hd : IsNormalPremetric d) {s : Finset ι} (hs : s.Nonempty) {H : ι → Set X}
    (hH : ∀ i ∈ s, IsSemimetricBounded d (H i)) : IsSemimetricBounded d (⋃ i ∈ s, H i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hH a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hunion : (⋃ i ∈ t.cons a ha, H i) = H a ∪ ⋃ i ∈ t, H i := by ext x; simp
    exact hunion ▸ isSemimetricBounded_union_of_isNormalPremetric hd
      (hH a (Finset.mem_cons_self a t)) (ih fun i hi ↦ hH i (Finset.mem_cons_of_mem hi))

/-- On a normal semimetric space, a nonempty `Finset`-indexed union of bounded subsets is bounded.
-/
theorem isSemimetricBounded_biUnion_finset {ι : Type*} {d : X → X → ℝ} (hd : IsNormalSemimetric d)
    {s : Finset ι} (hs : s.Nonempty) {H : ι → Set X} (hH : ∀ i ∈ s, IsSemimetricBounded d (H i)) :
    IsSemimetricBounded d (⋃ i ∈ s, H i) :=
  isSemimetricBounded_biUnion_finset_of_isNormalPremetric hd.isNormalPremetric hs hH

end BoundedAndDiameter

/-! ### Weak $\varphi$-contractions, Bessenyei–Páles fixed point, and Cauchy bounded orbits -/

section ContractionsAndFixedPoint

variable {X : Type*}

/-- A map $T : X \to X$ is a *$\varphi$-contraction* with respect to $d : X \to X \to \mathbb{R}$
if $d(Tx, Ty) \le \varphi(d(x, y))$ for all $x, y \in X$. -/
def IsSemimetricPhiContraction (d : X → X → ℝ) (φ : ℝ → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, d (T x) (T y) ≤ φ (d x y)
theorem isSemimetricPhiContraction_def (d : X → X → ℝ) (φ : ℝ → ℝ) (T : X → X) :
    IsSemimetricPhiContraction d φ T = ∀ x y : X, d (T x) (T y) ≤ φ (d x y) := rfl
@[simp, grind =] theorem isSemimetricPhiContraction_iff {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X} :
    IsSemimetricPhiContraction d φ T ↔ ∀ x y : X, d (T x) (T y) ≤ φ (d x y) := Iff.rfl

/-- Monotonicity of `Metric.IsSemimetricPhiContraction` in the profile $\varphi$ on $[0, \infty)$
when $d \ge 0$. -/
theorem IsSemimetricPhiContraction.mono_phi {d : X → X → ℝ} {φ₁ φ₂ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction d φ₁ T) (hnn : ∀ x y, 0 ≤ d x y)
    (hle : ∀ t ≥ 0, φ₁ t ≤ φ₂ t) : IsSemimetricPhiContraction d φ₂ T :=
  fun x y ↦ (hT x y).trans (hle (d x y) (hnn x y))

/-- Iterating a $\varphi$-contraction $n$ times yields a $\varphi^{[n]}$-contraction when $d \ge 0$
and $\varphi$ is a comparison function. -/
theorem IsSemimetricPhiContraction.iterate {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction d φ T) (hnn : ∀ x y, 0 ≤ d x y)
    (hφ : IsComparisonFunction φ) (n : ℕ) : IsSemimetricPhiContraction d (φ^[n]) (T^[n]) := by
  induction n with
  | zero => intro _ _; exact le_rfl
  | succ k ih =>
    intro x y; simp only [Function.iterate_succ_apply']
    exact (hT _ _).trans (hφ.monotoneOn (hnn _ _) (hφ.iterate_nonneg k (hnn x y)) (ih x y))

/-- Every $\varphi$-contraction with respect to a nonnegative $d$ and comparison function $\varphi$
is continuous in `Metric.semimetricTopology d`. -/
theorem IsSemimetricPhiContraction.continuous {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction d φ T) (hnn : ∀ x y, 0 ≤ d x y)
    (hφ : IsComparisonFunction φ) :
    @Continuous X X (semimetricTopology d) (semimetricTopology d) T := by
  refine @continuous_def X X (semimetricTopology d) (semimetricTopology d) T |>.mpr fun U hU ↦ ?_
  rw [isOpen_semimetricTopology_iff] at hU ⊢
  intro x hx
  obtain ⟨r, hr, hsub⟩ := hU (T x) hx
  exact ⟨r, hr, fun y hy ↦ hsub ((hT x y).trans_lt ((hφ.apply_le_self (hnn x y)).trans_lt hy))⟩

/-- On any pseudometric space $X$, `IsPhiContraction φ T` is equivalent to `IsComparisonFunction φ`
together with `IsSemimetricPhiContraction dist φ T`. -/
theorem isPhiContraction_iff_isSemimetricPhiContraction [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {T : X → X} :
    IsPhiContraction φ T ↔ IsComparisonFunction φ ∧ IsSemimetricPhiContraction dist φ T := Iff.rfl

private lemma exists_iterate_ball_trap {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hnn : ∀ x y, 0 ≤ d x y) (hself : ∀ x, d x x = 0) (hφ : IsComparisonFunction φ)
    (hT : IsSemimetricPhiContraction d φ T) (x₀ : X) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (htri : ∀ a b c : X, d a b ≤ δ → d b c ≤ δ → d a c < ε) :
    ∃ N₀ : ℕ, ∀ k ≥ N₀, ∃ b : X, d ((T^[N₀]) x₀) b ≤ δ ∧ d b ((T^[k]) x₀) ≤ ε := by
  let u : ℕ → X := fun n ↦ (T^[n]) x₀
  have htend_ε : Tendsto (fun k ↦ (φ^[k + 1]) ε) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hφ.tendsto_iterate_of_pos hε)
  obtain ⟨n₁, hn₁⟩ := (htend_ε.eventually (Iio_mem_nhds hδ)).exists
  let n₀ : ℕ := n₁ + 1
  have hn₀_pos : 0 < n₀ := Nat.succ_pos n₁
  let S : ℝ := ∑ r ∈ Finset.range (n₀ + 1), d (u 0) (u r)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ hnn (u 0) (u r)
  obtain ⟨N₀, hN₀⟩ :=
    ((hφ.tendsto_iterate_of_nonneg hS_nn).eventually (Iio_mem_nhds hδ)).exists
  have hshift : ∀ r ≤ n₀, d (u N₀) (u (N₀ + r)) ≤ δ := fun r hr ↦ by
    have heq : u (N₀ + r) = (T^[N₀]) (u r) := Function.iterate_add_apply T N₀ r x₀
    have hle_S : d (u 0) (u r) ≤ S :=
      Finset.single_le_sum (fun j _ ↦ hnn (u 0) (u j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    exact heq ▸ ((hT.iterate hnn hφ N₀) (u 0) (u r)).trans
      ((hφ.monotoneOn_iterate N₀ (hnn _ _) hS_nn hle_S).trans hN₀.le)
  have htrap : MapsTo (T^[n₀]) (semimetricBall d (u N₀) ε) (semimetricBall d (u N₀) ε) :=
    fun y hy ↦ by
      rw [mem_semimetricBall_iff] at hy ⊢
      have heq : u (N₀ + n₀) = (T^[n₀]) (u N₀) := by
        rw [Nat.add_comm]; exact Function.iterate_add_apply T n₀ N₀ x₀
      have h2 : d (u (N₀ + n₀)) ((T^[n₀]) y) ≤ δ := heq ▸
        ((hT.iterate hnn hφ n₀) (u N₀) y).trans
          ((hφ.monotoneOn_iterate n₀ (hnn _ _) hε.le hy.le).trans hn₁.le)
      exact htri (u N₀) (u (N₀ + n₀)) ((T^[n₀]) y) (hshift n₀ le_rfl) h2
  have hmult : ∀ q : ℕ, u (n₀ * q + N₀) ∈ semimetricBall d (u N₀) ε := fun q ↦ by
    have heq : u (n₀ * q + N₀) = ((T^[n₀])^[q]) (u N₀) := by
      dsimp only [u]; rw [Function.iterate_add_apply, Function.iterate_mul]
    exact heq ▸ (htrap.iterate q) (self_mem_semimetricBall (hself _) hε)
  refine ⟨N₀, fun k hk ↦ ?_⟩
  let q : ℕ := (k - N₀) / n₀
  let r : ℕ := (k - N₀) % n₀
  have hr_lt : r < n₀ := Nat.mod_lt _ hn₀_pos
  have hk_eq : k = r + (n₀ * q + N₀) := by
    have hdiv : n₀ * q + r = k - N₀ := Nat.div_add_mod (k - N₀) n₀; omega
  let y : X := u (n₀ * q + N₀)
  have hy : d (u N₀) y < ε := hmult q
  have huk : (T^[k]) x₀ = (T^[r]) y := by dsimp only [y, u]; rw [hk_eq, Function.iterate_add_apply]
  have hb_eq : u (N₀ + r) = (T^[r]) (u N₀) := by
    rw [Nat.add_comm]; exact Function.iterate_add_apply T r N₀ x₀
  refine ⟨u (N₀ + r), hshift r hr_lt.le, ?_⟩
  rw [huk, hb_eq]
  exact ((hT.iterate hnn hφ r) (u N₀) y).trans
    ((hφ.monotoneOn_iterate r (hnn _ _) hε.le hy.le).trans (hφ.iterate_le_self r hε.le))

/-- **Bessenyei–Páles fixed-point theorem**: on a nonempty complete regular semimetric space
$(X, d)$, every $\varphi$-contraction for a Matkowski–Rus comparison function $\varphi$ admits a
unique fixed point. -/
theorem existsUnique_fixedPt_of_isSemimetricPhiContraction [Nonempty X] {d : X → X → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d)
    (hφ : IsComparisonFunction φ) (hT : IsSemimetricPhiContraction d φ T) :
    ∃! x : X, Function.IsFixedPt T x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let u : ℕ → X := fun n ↦ (T^[n]) x₀
  have hnn := hd.isSemimetric.nonneg
  have hcomm := hd.isSemimetric.comm
  have hcauchy : IsSemimetricCauchy d u := isSemimetricCauchy_iff.mpr fun η hη ↦ by
    obtain ⟨η₁, hη₁, htri_η⟩ := hd.exists_le hη
    obtain ⟨ε, hε, htri_η₁⟩ := hd.exists_le hη₁
    obtain ⟨δ₀, hδ₀, htri_ε⟩ := hd.exists_le hε
    let δ : ℝ := min δ₀ (ε / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_ε : δ ≤ ε := (min_le_right _ _).trans (half_lt_self hε).le
    obtain ⟨N₀, htrap⟩ := exists_iterate_ball_trap hnn hd.isSemimetric.self hφ hT x₀ hε hδ
      fun a b c hab hbc ↦ htri_ε a b c (hab.trans hδ_le_δ₀) (hbc.trans hδ_le_δ₀)
    have htail : ∀ k ≥ N₀, d (u N₀) (u k) ≤ η₁ := fun k hk ↦ by
      obtain ⟨b, hb1, hb2⟩ := htrap k hk
      exact (htri_η₁ (u N₀) b (u k) (hb1.trans hδ_le_ε) hb2).le
    exact ⟨N₀, fun m n hm hn ↦
      htri_η (u m) (u N₀) (u n) (hcomm (u m) (u N₀) ▸ htail m hm) (htail n hn)⟩
  obtain ⟨x_inf, hx_inf⟩ := isSemimetricComplete_iff.mp hcomp u hcauchy
  have hfix : Function.IsFixedPt T x_inf := by
    refine hd.isSemimetric.eq_of_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun α hα ↦ ?_)
      (hnn _ _))
    rw [zero_add]
    obtain ⟨β, hβ, htri_α⟩ := hd.exists_lt hα
    obtain ⟨N₁, hN₁⟩ := _root_.Metric.tendsto_atTop.mp hx_inf β hβ
    obtain ⟨N₂, hN₂⟩ :=
      _root_.Metric.tendsto_atTop.mp ((tendsto_add_atTop_iff_nat 1).mpr hx_inf) β hβ
    let n : ℕ := max N₁ N₂
    have hn1 : d x_inf (u n) < β := by
      have habs := hN₁ n (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn _ _)] at habs
    have hn2 : d x_inf (u (n + 1)) < β := by
      have habs := hN₂ n (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn _ _)] at habs
    have hstep1 : d (T x_inf) (u (n + 1)) < β := by
      have heq : u (n + 1) = T (u n) := Function.iterate_succ_apply' T n x₀
      exact heq ▸ (hT x_inf (u n)).trans_lt ((hφ.apply_le_self (hnn _ _)).trans_lt hn1)
    exact htri_α (T x_inf) (u (n + 1)) x_inf hstep1 (hcomm _ _ ▸ hn2)
  refine ⟨x_inf, hfix, fun y hy ↦ hd.isSemimetric.eq_of_eq_zero ?_⟩
  by_contra hne
  have hpos : 0 < d y x_inf := lt_of_le_of_ne (hnn y x_inf) (Ne.symm hne)
  exact lt_irrefl (d y x_inf) <| calc
    d y x_inf = d (T y) (T x_inf) := by rw [hy.eq, hfix.eq]
    _ ≤ φ (d y x_inf) := hT y x_inf
    _ < d y x_inf := hφ.apply_lt_self hpos

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a $\varphi$-contraction on a regular semimetric
space converges in `Metric.semimetricTopology d` to any fixed point $x$ of $T$. -/
theorem tendsto_iterate_fixedPt_of_isSemimetricPhiContraction {d : X → X → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hd : IsRegularSemimetric d) (hφ : IsComparisonFunction φ)
    (hT : IsSemimetricPhiContraction d φ T) {x : X} (hx : Function.IsFixedPt T x) (x₀ : X) :
    Tendsto (fun n ↦ (T^[n]) x₀) atTop (@nhds X (semimetricTopology d) x) := by
  rw [tendsto_semimetricTopology_iff hd]
  have hnn := hd.isSemimetric.nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hφ.tendsto_iterate_of_nonneg (hnn x x₀)) (fun n ↦ hnn x ((T^[n]) x₀)) fun n ↦ ?_
  calc d x ((T^[n]) x₀) = d ((T^[n]) x) ((T^[n]) x₀) := by rw [hx.iterate n]
    _ ≤ (φ^[n]) (d x x₀) := (hT.iterate hnn hφ n) x x₀

/-- On a regular and normal symmetric premetric space $(X, d)$, every Picard orbit
$n \mapsto T^{[n]}(x)$ of a $\varphi$-contraction is both $d$-Cauchy and bounded. -/
theorem isSemimetricCauchy_and_bounded_iterate {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hreg : IsRegularPremetric d) (hnorm : IsNormalPremetric d) (hφ : IsComparisonFunction φ)
    (hT : IsSemimetricPhiContraction d φ T) (x : X) :
    IsSemimetricCauchy d (fun n ↦ (T^[n]) x) ∧
      IsSemimetricBounded d (Set.range fun n ↦ (T^[n]) x) := by
  let u : ℕ → X := fun n ↦ (T^[n]) x
  have hnn := hreg.isSymmetricPremetric.isPremetric.nonneg
  have hself := hreg.isSymmetricPremetric.isPremetric.self
  have h00_ne_top : semimetricTriangleModulus d 0 0 ≠ ⊤ :=
    hnorm.triangleModulus_ne_top le_rfl le_rfl
  let ε : ℝ := (semimetricTriangleModulus d 0 0).toReal + 1
  have hε : 0 < ε := by positivity
  have h00_lt : semimetricTriangleModulus d 0 0 < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal h00_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (lt_add_one _)
  obtain ⟨δ, hδ, hδ_lt⟩ := hreg.exists_pos_triangleModulus_lt h00_lt
  obtain ⟨N₀, htrap⟩ := exists_iterate_ball_trap hnn hself hφ hT x hε hδ fun a b c hab hbc ↦
    (ENNReal.ofReal_lt_ofReal_iff hε).mp
      ((ofReal_le_semimetricTriangleModulus hab hbc).trans_lt hδ_lt)
  let M : ℝ := (semimetricTriangleModulus d δ ε).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let P : ℝ := ∑ j ∈ Finset.range N₀, d (u N₀) (u j)
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun j _ ↦ hnn (u N₀) (u j)
  have hbdd : IsSemimetricBounded d (Set.range u) := by
    refine ⟨u N₀, P + M + 1, by positivity, ?_⟩
    rintro _ ⟨k, rfl⟩; rw [mem_semimetricBall_iff]
    rcases lt_or_ge k N₀ with hk | hk
    · linarith [Finset.single_le_sum (fun j _ ↦ hnn (u N₀) (u j)) (Finset.mem_range.mpr hk)]
    · obtain ⟨b, hb1, hb2⟩ := htrap k hk
      linarith [hnorm.dist_le_toReal_triangleModulus hδ.le hε.le hb1 hb2]
  have hdiam_lt : semimetricDiam d (Set.range u) < ⊤ :=
    (isSemimetricBounded_iff_semimetricDiam_lt_top_of_isNormalPremetric hnorm
      (Set.range_nonempty u)).mp hbdd
  let D : ℝ := (semimetricDiam d (Set.range u)).toReal
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨isSemimetricCauchy_iff.mpr fun η hη ↦ ?_, hbdd⟩
  obtain ⟨K, hK⟩ :=
    ((hφ.tendsto_iterate_of_nonneg hD_nn).eventually (Iio_mem_nhds hη)).exists
  refine ⟨K, fun m n hm hn ↦ ?_⟩
  have hm_eq : (T^[m]) x = (T^[K]) (u (m - K)) := by
    dsimp only [u]; rw [← Function.iterate_add_apply, Nat.add_sub_of_le hm]
  have hn_eq : (T^[n]) x = (T^[K]) (u (n - K)) := by
    dsimp only [u]; rw [← Function.iterate_add_apply, Nat.add_sub_of_le hn]
  have hd_le : d (u (m - K)) (u (n - K)) ≤ D :=
    dist_le_toReal_semimetricDiam hnn hdiam_lt.ne ⟨m - K, rfl⟩ ⟨n - K, rfl⟩
  rw [hm_eq, hn_eq]
  exact (((hT.iterate hnn hφ K) _ _).trans
    (hφ.monotoneOn_iterate K (hnn _ _) hD_nn hd_le)).trans_lt hK

end ContractionsAndFixedPoint

/-! ### Counterexample to the regularity omission in Bessenyei–Páles fixed point -/

section NonRegularFixedPointCounterexample

/-- Non-regular complete normal semimetric on `Option ℕ` defined by $0$ on the diagonal,
$(1/2)^{\max(n, m)}$ between distinct `some n` and `some m`, and $(1/2)^n$ between `none` and
`some n`. -/
noncomputable def nonRegularOptionDist : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some n => (1 / 2 : ℝ) ^ n
  | some n, none => (1 / 2 : ℝ) ^ n
  | some n, some m => if n = m then 0 else (1 / 2 : ℝ) ^ max n m
theorem nonRegularOptionDist_def (x y : Option ℕ) :
    nonRegularOptionDist x y =
      match x, y with
      | none, none => 0
      | none, some n => (1 / 2 : ℝ) ^ n
      | some n, none => (1 / 2 : ℝ) ^ n
      | some n, some m => if n = m then 0 else (1 / 2 : ℝ) ^ max n m := rfl
@[simp, grind =] theorem nonRegularOptionDist_none_none : nonRegularOptionDist none none = 0 := rfl
@[simp, grind =] theorem nonRegularOptionDist_none_some (n : ℕ) :
    nonRegularOptionDist none (some n) = (1 / 2 : ℝ) ^ n := rfl
@[simp, grind =] theorem nonRegularOptionDist_some_none (n : ℕ) :
    nonRegularOptionDist (some n) none = (1 / 2 : ℝ) ^ n := rfl
@[simp, grind =] theorem nonRegularOptionDist_some_some (n m : ℕ) :
    nonRegularOptionDist (some n) (some m) = if n = m then 0 else (1 / 2 : ℝ) ^ max n m := rfl

/-- Fixed-point-free shift on `Option ℕ` mapping `none` to `some 0` and `some n` to `some (n + 1)`.
-/
def nonRegularOptionShift : Option ℕ → Option ℕ
  | none => some 0
  | some n => some (n + 1)
theorem nonRegularOptionShift_def (x : Option ℕ) :
    nonRegularOptionShift x =
      match x with
      | none => some 0
      | some n => some (n + 1) := rfl
@[simp, grind =] theorem nonRegularOptionShift_none : nonRegularOptionShift none = some 0 := rfl
@[simp, grind =] theorem nonRegularOptionShift_some (n : ℕ) :
    nonRegularOptionShift (some n) = some (n + 1) := rfl

private lemma nonRegularOptionDist_le_one (x y : Option ℕ) : nonRegularOptionDist x y ≤ 1 := by
  cases x <;> cases y <;> simp only [nonRegularOptionDist_none_none,
    nonRegularOptionDist_none_some, nonRegularOptionDist_some_none,
    nonRegularOptionDist_some_some]
  · exact zero_le_one
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · split_ifs
    · exact zero_le_one
    · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- `Metric.nonRegularOptionDist` is a semimetric on `Option ℕ`. -/
theorem isSemimetric_nonRegularOptionDist : IsSemimetric nonRegularOptionDist := by
  rw [isSemimetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · cases x <;> cases y <;> simp only [nonRegularOptionDist_none_none,
      nonRegularOptionDist_none_some, nonRegularOptionDist_some_none,
      nonRegularOptionDist_some_some]
    · exact le_rfl
    · positivity
    · positivity
    · split_ifs <;> positivity
  · rcases x with _ | n <;> rcases y with _ | m
    · simp
    · exact ⟨fun h ↦ False.elim ((pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _).ne' h),
        by rintro ⟨⟩⟩
    · exact ⟨fun h ↦ False.elim ((pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _).ne' h),
        by rintro ⟨⟩⟩
    · simp only [nonRegularOptionDist_some_some, Option.some.injEq]
      by_cases hnm : n = m
      · simp [hnm]
      · simp only [hnm, ↓reduceIte]
        exact ⟨fun h ↦ False.elim ((pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _).ne' h), False.elim⟩
  · cases x <;> cases y <;> simp only [nonRegularOptionDist_none_none,
      nonRegularOptionDist_none_some, nonRegularOptionDist_some_none,
      nonRegularOptionDist_some_some]
    rename_i n m
    by_cases hnm : n = m
    · subst hnm; simp
    · have hmn : m ≠ n := Ne.symm hnm; simp [hnm, hmn, max_comm]

/-- `Metric.nonRegularOptionDist` is a normal semimetric on `Option ℕ` (bounded above by $1$). -/
theorem isNormalSemimetric_nonRegularOptionDist : IsNormalSemimetric nonRegularOptionDist := by
  refine ⟨isSemimetric_nonRegularOptionDist, fun u _ v _ ↦ ?_⟩
  have hle : semimetricTriangleModulus nonRegularOptionDist u v ≤ 1 := by
    rw [semimetricTriangleModulus_def]
    exact iSup_le fun x ↦ iSup_le fun _ ↦ iSup_le fun z ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
      (ENNReal.ofReal_le_ofReal (nonRegularOptionDist_le_one x z)).trans_eq ENNReal.ofReal_one
  exact (hle.trans_lt ENNReal.one_lt_top).ne

/-- `Metric.nonRegularOptionDist` is complete on `Option ℕ`. -/
theorem isSemimetricComplete_nonRegularOptionDist :
    IsSemimetricComplete nonRegularOptionDist := by
  rw [isSemimetricComplete_iff]
  intro u hu
  have hnn := isSemimetric_nonRegularOptionDist.nonneg
  by_cases hfreq : ∃ x : Option ℕ, ∀ N : ℕ, ∃ m ≥ N, u m = x
  · obtain ⟨x, hx⟩ := hfreq
    refine ⟨x, _root_.Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := isSemimetricCauchy_iff.mp hu ε hε
    obtain ⟨m, hm, hmx⟩ := hx N
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn x (u n)), ← hmx]
    exact hN hm hn
  · push Not at hfreq
    refine ⟨none, _root_.Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K, hK⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
    choose idx hidx using hfreq
    let N : ℕ := max (idx none) ((Finset.range K).sup fun k ↦ idx (some k))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn none (u n))]
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hidx none n ((le_max_left _ _).trans hn))
    rw [hj, nonRegularOptionDist_none_some]
    have hj_ge : K ≤ j := by
      by_contra hlt; push Not at hlt
      have hle_sup : idx (some j) ≤ (Finset.range K).sup fun k ↦ idx (some k) :=
        Finset.le_sup (f := fun k ↦ idx (some k)) (Finset.mem_range.mpr hlt)
      exact hidx (some j) n ((hle_sup.trans (le_max_right _ _)).trans hn) hj
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_ge).trans_lt hK

/-- `Metric.nonRegularOptionDist` fails to be regular on `Option ℕ`. -/
theorem not_isRegularSemimetric_nonRegularOptionDist :
    ¬ IsRegularSemimetric nonRegularOptionDist := by
  intro hreg
  obtain ⟨δ, hδ, htri⟩ := hreg.exists_lt zero_lt_one
  have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds hδ)).exists
  have h1 : nonRegularOptionDist (some 0) (some (m + 1)) < δ := by
    simpa [nonRegularOptionDist_some_some] using hm
  have h2 : nonRegularOptionDist (some (m + 1)) none < δ := by
    simpa [nonRegularOptionDist_some_none] using hm
  have h3 := htri (some 0) (some (m + 1)) none h1 h2
  norm_num [nonRegularOptionDist_some_none] at h3

/-- The profile $t \mapsto \max(0, t / 2)$ is a right-continuous comparison function. -/
theorem isRightContComparison_max_zero_half :
    IsRightContComparison (fun t : ℝ ↦ max 0 (t / 2)) :=
  ⟨(isComparisonFunction_const_mul (c := 1 / 2) (by norm_num) (by norm_num)).congr
      fun t (ht : 0 ≤ t) ↦ by rw [max_eq_right (by positivity)]; ring,
    fun _ _ ↦ (continuous_const.max (continuous_id.div_const 2)).continuousAt.continuousWithinAt⟩

/-- `Metric.nonRegularOptionShift` is a $\varphi$-contraction for $\varphi(t) = \max(0, t / 2)$
with respect to `Metric.nonRegularOptionDist`. -/
theorem isSemimetricPhiContraction_nonRegularOptionShift :
    IsSemimetricPhiContraction nonRegularOptionDist (fun t ↦ max 0 (t / 2))
      nonRegularOptionShift := by
  have hhalf : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ max 0 ((1 / 2 : ℝ) ^ k / 2) := fun k ↦ by
    have heq : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
    exact heq ▸ le_max_right 0 _
  intro x y
  cases x <;> cases y <;> simp only [nonRegularOptionShift_none, nonRegularOptionShift_some,
    nonRegularOptionDist_none_none, nonRegularOptionDist_none_some,
    nonRegularOptionDist_some_none, nonRegularOptionDist_some_some]
  · norm_num
  · exact hhalf _
  · exact hhalf _
  · rename_i n m; by_cases hnm : n = m
    · subst hnm; norm_num
    · have hsucc : n + 1 ≠ m + 1 := by omega
      simp only [hnm, hsucc, ↓reduceIte, Nat.succ_max_succ]; exact hhalf (max n m)

/-- `Metric.nonRegularOptionShift` has no fixed point on `Option ℕ`. -/
theorem not_exists_fixedPt_nonRegularOptionShift :
    ¬ ∃ x : Option ℕ, Function.IsFixedPt nonRegularOptionShift x := by
  rintro ⟨none | n, hx⟩ <;> simp [Function.IsFixedPt] at hx

end NonRegularFixedPointCounterexample

/-! ### Kuratowski measure of noncompactness, condensing maps, and relative compactness -/

section KuratowskiMeasure

variable {X : Type*}

/-- The *Kuratowski measure of noncompactness* $\chi(H) \in [0, \infty]$ of $H \subseteq X$ with
respect to $d$, defined as the infimum of $\mathrm{ofReal}(r_0)$ over all $r_0 > 0$ such that $H$
is covered by finitely many (at least one) open $d$-balls of radius $r_0$. -/
noncomputable def semimetricKuratowski (d : X → X → ℝ) (H : Set X) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ r₀ : ℝ, 0 < r₀ ∧ r = ENNReal.ofReal r₀ ∧
    ∃ s : Finset X, s.Nonempty ∧ H ⊆ ⋃ x ∈ s, semimetricBall d x r₀}
theorem semimetricKuratowski_def (d : X → X → ℝ) (H : Set X) :
    semimetricKuratowski d H =
      sInf {r : ℝ≥0∞ | ∃ r₀ : ℝ, 0 < r₀ ∧ r = ENNReal.ofReal r₀ ∧
        ∃ s : Finset X, s.Nonempty ∧ H ⊆ ⋃ x ∈ s, semimetricBall d x r₀} := rfl

/-- Upper bound on `Metric.semimetricKuratowski` from a nonempty finite open-ball cover. -/
theorem semimetricKuratowski_le_of_cover {d : X → X → ℝ} {H : Set X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {s : Finset X} (hs : s.Nonempty) (hcov : H ⊆ ⋃ x ∈ s, semimetricBall d x r₀) :
    semimetricKuratowski d H ≤ ENNReal.ofReal r₀ := sInf_le ⟨r₀, hr₀, rfl, s, hs, hcov⟩

/-- Extraction of a nonempty finite open-ball cover of radius $r$ whenever
`semimetricKuratowski d H < ENNReal.ofReal r`. -/
theorem exists_finset_cover_of_semimetricKuratowski_lt {d : X → X → ℝ} {H : Set X} {r : ℝ}
    (hlt : semimetricKuratowski d H < ENNReal.ofReal r) :
    0 < r ∧ ∃ s : Finset X, s.Nonempty ∧ H ⊆ ⋃ x ∈ s, semimetricBall d x r := by
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hlt)
  obtain ⟨_, ⟨r₀, _, rfl, s, hs, hcov⟩, hr₀_lt⟩ := sInf_lt_iff.mp hlt
  have hle : r₀ ≤ r := ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hr₀_lt).le
  exact ⟨hr_pos, s, hs, hcov.trans (iUnion₂_mono fun _ _ ↦ semimetricBall_mono hle)⟩

@[simp] theorem semimetricKuratowski_empty [Nonempty X] (d : X → X → ℝ) :
    semimetricKuratowski d (∅ : Set X) = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hpos : 0 < (ε : ℝ) := by exact_mod_cast hε
  simpa [ENNReal.ofReal_coe_nnreal] using semimetricKuratowski_le_of_cover hpos
    (Finset.singleton_nonempty x₀) (empty_subset _)

/-- Monotonicity of `Metric.semimetricKuratowski`. -/
theorem semimetricKuratowski_mono {d : X → X → ℝ} {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    semimetricKuratowski d H₁ ≤ semimetricKuratowski d H₂ :=
  sInf_le_sInf fun _ ⟨r₀, hr₀, hEq, s, hs, hcov⟩ ↦ ⟨r₀, hr₀, hEq, s, hs, h.trans hcov⟩

/-- Every bounded subset $H \subseteq X$ has finite Kuratowski measure $\chi(H) < \top$. -/
theorem semimetricKuratowski_lt_top_of_bounded {d : X → X → ℝ} {H : Set X}
    (hH : IsSemimetricBounded d H) : semimetricKuratowski d H < ⊤ := by
  obtain ⟨x₀, r₀, hr₀, hsub⟩ := hH
  exact (semimetricKuratowski_le_of_cover hr₀ (Finset.singleton_nonempty x₀)
    (by simpa using hsub)).trans_lt ENNReal.ofReal_lt_top

/-- Finite-union bound $\chi(H_1 \cup H_2) \le \max(\chi(H_1), \chi(H_2))$ for the Kuratowski
measure of noncompactness. -/
theorem semimetricKuratowski_union_le (d : X → X → ℝ) (H₁ H₂ : Set X) :
    semimetricKuratowski d (H₁ ∪ H₂) ≤
      max (semimetricKuratowski d H₁) (semimetricKuratowski d H₂) := by
  classical
  set M := max (semimetricKuratowski d H₁) (semimetricKuratowski d H₂)
  by_cases htop : M = ⊤
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let r : ℝ := M.toReal + ε
    have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
    have hr_pos : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos
    have hM_lt : M < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_add_of_pos_right _ hε_pos)
    obtain ⟨_, s₁, hs₁, hcov₁⟩ :=
      exists_finset_cover_of_semimetricKuratowski_lt ((le_max_left _ _).trans_lt hM_lt)
    obtain ⟨_, s₂, _, hcov₂⟩ :=
      exists_finset_cover_of_semimetricKuratowski_lt ((le_max_right _ _).trans_lt hM_lt)
    have hcov : H₁ ∪ H₂ ⊆ ⋃ x ∈ s₁ ∪ s₂, semimetricBall d x r :=
      union_subset
        (hcov₁.trans (biUnion_mono Finset.subset_union_left fun _ _ ↦ Subset.rfl))
        (hcov₂.trans (biUnion_mono Finset.subset_union_right fun _ _ ↦ Subset.rfl))
    calc semimetricKuratowski d (H₁ ∪ H₂)
        ≤ ENNReal.ofReal r :=
          semimetricKuratowski_le_of_cover hr_pos (hs₁.mono Finset.subset_union_left) hcov
      _ = ENNReal.ofReal M.toReal + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le
      _ = M + ε := by rw [ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]

/-- `Finset`-indexed union bound for `Metric.semimetricKuratowski` over a nonempty `Finset`. -/
theorem semimetricKuratowski_biUnion_finset_le {ι : Type*} (d : X → X → ℝ) {s : Finset ι}
    (hs : s.Nonempty) (H : ι → Set X) :
    semimetricKuratowski d (⋃ i ∈ s, H i) ≤
      s.sup' hs (fun i ↦ semimetricKuratowski d (H i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    have hunion : (⋃ i ∈ t.cons a ha, H i) = H a ∪ ⋃ i ∈ t, H i := by ext x; simp
    rw [hunion, Finset.sup'_cons ht]
    exact (semimetricKuratowski_union_le d (H a) _).trans (max_le_max le_rfl ih)

/-- Condensing property of right-continuous $\varphi$-contractions: if $0 < \chi(H) < \top$, then
$\chi(f(H)) < \chi(H)$. -/
theorem semimetricKuratowski_image_lt {d : X → X → ℝ} {φ : ℝ → ℝ} {f : X → X} {H : Set X}
    (hd : IsSemimetric d) (hφ : IsRightContComparison φ)
    (hf : IsSemimetricPhiContraction d φ f) (hpos : 0 < semimetricKuratowski d H)
    (htop : semimetricKuratowski d H < ⊤) :
    semimetricKuratowski d (f '' H) < semimetricKuratowski d H := by
  classical
  let a : ℝ := (semimetricKuratowski d H).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hpos.ne' htop.ne
  have ha_eq : ENNReal.ofReal a = semimetricKuratowski d H := ENNReal.ofReal_toReal htop.ne
  have hle_phi : semimetricKuratowski d (f '' H) ≤ ENNReal.ofReal (φ a) := by
    refine hφ.le_ofReal_apply_of_forall_gt ha_pos.le fun r hr ↦ ?_
    have hr_pos : 0 < r := ha_pos.trans hr
    have hlt_r : semimetricKuratowski d H < ENNReal.ofReal r :=
      ha_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr
    obtain ⟨_, s, hs, hcov⟩ := exists_finset_cover_of_semimetricKuratowski_lt hlt_r
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
    have hphi_nn : 0 ≤ φ r := hφ.isComparisonFunction.apply_nonneg hr_pos.le
    have hrad_pos : 0 < φ r + (ε : ℝ) := add_pos_of_nonneg_of_pos hphi_nn hε_pos
    have hcov_img : f '' H ⊆ ⋃ y ∈ s.image f, semimetricBall d y (φ r + (ε : ℝ)) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hxw⟩ := Set.mem_iUnion₂.mp (hcov hw)
      refine Set.mem_iUnion₂.mpr ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
      rw [mem_semimetricBall_iff] at hxw ⊢
      linarith [(hf x w).trans (hφ.isComparisonFunction.monotoneOn (hd.nonneg x w) hr_pos.le
        hxw.le)]
    calc semimetricKuratowski d (f '' H)
        ≤ ENNReal.ofReal (φ r + (ε : ℝ)) :=
          semimetricKuratowski_le_of_cover hrad_pos (hs.image f) hcov_img
      _ = ENNReal.ofReal (φ r) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add hphi_nn hε_pos.le
      _ = ENNReal.ofReal (φ r) + ε := by rw [ENNReal.ofReal_coe_nnreal]
  exact hle_phi.trans_lt
    (ha_eq ▸ (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr
      (hφ.isComparisonFunction.apply_lt_self ha_pos))

/-- Every $\varphi$-contraction preserves $\chi(H) = 0$. -/
theorem semimetricKuratowski_image_eq_zero_of_eq_zero {d : X → X → ℝ} {φ : ℝ → ℝ} {f : X → X}
    {H : Set X} (hd : IsSemimetric d) (hφ : IsComparisonFunction φ)
    (hf : IsSemimetricPhiContraction d φ f) (h0 : semimetricKuratowski d H = 0) :
    semimetricKuratowski d (f '' H) = 0 := by
  classical
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
  have hlt : semimetricKuratowski d H < ENNReal.ofReal ((ε : ℝ) / 2) := by
    rw [h0]; exact ENNReal.ofReal_pos.mpr (half_pos hε_pos)
  obtain ⟨_, s, hs, hcov⟩ := exists_finset_cover_of_semimetricKuratowski_lt hlt
  have hcov_img : f '' H ⊆ ⋃ y ∈ s.image f, semimetricBall d y (ε : ℝ) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hxw⟩ := Set.mem_iUnion₂.mp (hcov hw)
    refine Set.mem_iUnion₂.mpr ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
    rw [mem_semimetricBall_iff] at hxw ⊢
    exact ((hf x w).trans (hφ.apply_le_self (hd.nonneg x w))).trans_lt
      (hxw.trans (half_lt_self hε_pos))
  simpa [ENNReal.ofReal_coe_nnreal] using
    semimetricKuratowski_le_of_cover hε_pos (hs.image f) hcov_img

private lemma semimetricKuratowski_eq_zero_of_totallyBounded [PseudoMetricSpace X] [Nonempty X]
    {d : X → X → ℝ} {H : Set X} (hequiv : AreUniformlyEquiv d dist) (htb : TotallyBounded H) :
    semimetricKuratowski d H = 0 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨δ, hδ, hδ_imp⟩ := (areUniformlyEquiv_iff.mp hequiv).2 (ε : ℝ) hε_pos
  obtain ⟨t, ht_fin, ht_cov⟩ := _root_.Metric.totallyBounded_iff.mp htb δ hδ
  have hcov : H ⊆ ⋃ x ∈ insert x₀ ht_fin.toFinset, semimetricBall d x (ε : ℝ) := fun y hy ↦ by
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    refine Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hxt), ?_⟩
    rw [_root_.Metric.mem_ball, dist_comm] at hyx
    exact hδ_imp x y hyx
  simpa [ENNReal.ofReal_coe_nnreal] using
    semimetricKuratowski_le_of_cover hε_pos (Finset.insert_nonempty x₀ _) hcov

/-- On any nonempty regular semimetric space $(X, d)$, every relatively compact subset $H$ has
Kuratowski measure $\chi(H) = 0$ (without assuming completeness). -/
theorem semimetricKuratowski_eq_zero_of_isSemimetricRelCompact [Nonempty X] {d : X → X → ℝ}
    {H : Set X} (hd : IsRegularSemimetric d) (hH : IsSemimetricRelCompact d H) :
    semimetricKuratowski d H = 0 := by
  let _ : MetricSpace X := hd.toMetricSpace
  have htop := hd.toTopologicalSpace_toMetricSpace
  have hH_cpt : IsCompact (closure H) := by
    rw [isSemimetricRelCompact_iff, semimetricClosure_def] at hH; exact htop.symm ▸ hH
  exact semimetricKuratowski_eq_zero_of_totallyBounded hd.areUniformlyEquiv_toMetricSpace
    (hH_cpt.totallyBounded.subset subset_closure)

/-- On a nonempty complete regular semimetric space $(X, d)$, $\chi(H) = 0$ if and only if $H$ is
relatively compact in `Metric.semimetricTopology d`. -/
theorem semimetricKuratowski_eq_zero_iff_isSemimetricRelCompact [Nonempty X] {d : X → X → ℝ}
    {H : Set X} (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) :
    semimetricKuratowski d H = 0 ↔ IsSemimetricRelCompact d H := by
  refine ⟨fun h0 ↦ ?_, semimetricKuratowski_eq_zero_of_isSemimetricRelCompact hd⟩
  let _ : MetricSpace X := hd.toMetricSpace
  have _ : CompleteSpace X :=
    completeSpace_of_isSemimetricComplete hcomp hd.areUniformlyEquiv_toMetricSpace
  have htb : TotallyBounded H := _root_.Metric.totallyBounded_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hδ_imp⟩ :=
      (areUniformlyEquiv_iff.mp hd.areUniformlyEquiv_toMetricSpace).1 ε hε
    have hlt : semimetricKuratowski d H < ENNReal.ofReal δ := by
      rw [h0]; exact ENNReal.ofReal_pos.mpr hδ
    obtain ⟨_, s, _, hcov⟩ := exists_finset_cover_of_semimetricKuratowski_lt hlt
    refine ⟨(s : Set X), s.finite_toSet, fun y hy ↦ ?_⟩
    obtain ⟨x, hxs, hxy⟩ := Set.mem_iUnion₂.mp (hcov hy)
    refine Set.mem_iUnion₂.mpr ⟨x, hxs, ?_⟩
    rw [_root_.Metric.mem_ball, dist_comm]; exact hδ_imp x y hxy
  have hK : IsCompact (closure H) := htb.closure.isCompact_of_isClosed isClosed_closure
  rw [isSemimetricRelCompact_iff, semimetricClosure_def]
  exact hd.toTopologicalSpace_toMetricSpace ▸ hK

end KuratowskiMeasure

/-! ### Counterexample to the completeness omission in Kuratowski relative compactness -/

section IncompleteKuratowskiCounterexample

/-- The Euclidean metric on the open interval `Set.Ioo (0 : ℝ) 1` is a regular semimetric. -/
theorem isRegularSemimetric_dist_Ioo_zero_one :
    IsRegularSemimetric (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) :=
  isRegularSemimetric_dist (Set.Ioo (0 : ℝ) 1)

/-- The Euclidean metric on `Set.Ioo (0 : ℝ) 1` is a normal semimetric. -/
theorem isNormalSemimetric_dist_Ioo_zero_one :
    IsNormalSemimetric (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) :=
  isNormalSemimetric_dist (Set.Ioo (0 : ℝ) 1)

/-- On the incomplete regular normal metric space `Set.Ioo (0 : ℝ) 1`, the whole space `Set.univ`
has Kuratowski measure of noncompactness equal to $0$. -/
theorem semimetricKuratowski_univ_Ioo_zero_one :
    semimetricKuratowski (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) Set.univ = 0 := by
  have _ : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  have htb : TotallyBounded (Set.univ : Set (Set.Ioo (0 : ℝ) 1)) :=
    TotallyBounded.subset
      (fun y _ ↦ Set.mem_preimage.mpr (Set.mem_Icc.mpr ⟨y.2.1.le, y.2.2.le⟩))
      (totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded)
  exact semimetricKuratowski_eq_zero_of_totallyBounded (AreUniformlyEquiv.refl dist) htb

/-- On `Set.Ioo (0 : ℝ) 1`, `Set.univ` is not relatively compact with respect to `dist`. -/
theorem not_isSemimetricRelCompact_univ_Ioo_zero_one :
    ¬ IsSemimetricRelCompact (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) Set.univ := by
  intro hrel
  rw [isSemimetricRelCompact_iff, semimetricClosure_def, semimetricTopology_dist] at hrel
  have hK : IsCompact (Set.univ : Set (Set.Ioo (0 : ℝ) 1)) := by
    simpa only [closure_univ] using hrel
  have himg : IsCompact (Subtype.val '' (Set.univ : Set (Set.Ioo (0 : ℝ) 1))) :=
    hK.image continuous_subtype_val
  rw [Subtype.coe_image_univ] at himg
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hu_mem : ∀ n, u n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have hshift : u = fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) :=
      funext fun n ↦ by dsimp only [u]; push_cast; ring
    exact hshift ▸ (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
  exact lt_irrefl (0 : ℝ)
    (himg.isClosed.mem_of_tendsto hu_tend (Eventually.of_forall hu_mem)).1

/-- `Set.Ioo (0 : ℝ) 1` is not complete with respect to `dist`. -/
theorem not_isSemimetricComplete_dist_Ioo_zero_one :
    ¬ IsSemimetricComplete (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) := by
  have _ : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  exact fun hcomp ↦ not_isSemimetricRelCompact_univ_Ioo_zero_one
    ((semimetricKuratowski_eq_zero_iff_isSemimetricRelCompact
      isRegularSemimetric_dist_Ioo_zero_one hcomp).mp semimetricKuratowski_univ_Ioo_zero_one)

end IncompleteKuratowskiCounterexample

end Metric

end Papers.arxiv_2503_23423
