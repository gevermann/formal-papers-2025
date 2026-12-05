module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Regularizers, Mirror Maps, Steepness, and Primal Convergence (`arXiv:2512.08138v1`)

This module formalizes the convex-analytic foundation of regularized learning in continuous games
from Section 2.2, Appendix A.1, and Appendix C.1 of Lotidis, Mertikopoulos, Bambos, and Blanchet,
*Robust equilibria in continuous games: From strategic to dynamic robustness*
(`arXiv:2512.08138v1`), proved completely under standard Lean axioms. Concrete Euclidean,
simplex-logit, and unit-interval regularizer instances live in
`Papers.«arxiv-2512.08138».MirrorExamples`.

## Main declarations

* `Papers.«arxiv-2512.08138».regSubdiff`: constrained subdifferential `∂h(x)` on `X` and its
  exact equivalence (`regSubdiff_eq_erealSubdifferential`, `regSubdiff_eq_subdifferential`) with
  `Optimization.erealSubdifferential` and `TauCeti.subdifferential` of the indicator-restricted
  functional `z ↦ (h z : EReal) + Optimization.erealIndicator X z`.
* `Papers.«arxiv-2512.08138».proxDom`, `IsSteep`, `IsNonSteep`,
  `intrinsicInterior_subset_proxDom`: domain of subdifferentiability `X_h`, steep and non-steep
  regimes, and the inclusion `intrinsicInterior ℝ X ⊆ proxDom X h ⊆ X`.
* `Papers.«arxiv-2512.08138».Regularizer`, `Regularizer.mirrorMap`, `Regularizer.pi`: strongly
  convex continuous regularizers on nonempty compact convex strategy sets, induced mirror map
  `Q(y) = argmax_{x ∈ X} (⟪y, x⟫_ℝ - h(x))`, quadratic growth, `(1 / μ)`-Lipschitz continuity,
  optimality equivalence `x = Q(y) ↔ y ∈ ∂h(x)`, `Set.range Q = proxDom X h`, and `N`-player
  product regularizers on `PiLp 2 E`.
* `Papers.«arxiv-2512.08138».Regularizer.tendsto_mirrorMap_of_tendsto_inner_atBot`,
  `Regularizer.exists_sublevel_norm_mirrorMap_sub_lt`: primal convergence criterion along dual
  rays tending to `-∞` on a finite unit-vector cover of the Bouligand tangent cone, together with
  its quantitative sublevel neighborhood corollary.

## Source correspondence

* `\eqref{eq:mirror}` (`Body/Prelims.tex:120-139`): `Regularizer`, `Regularizer.mirrorMap`,
  `Regularizer.pi`, `Regularizer.mirrorMap_pi`.
* `\eqref{eq:subdiff}`, `\eqref{eq:domdiff}`, `\eqref{eq:mirror-app}`
  (`Appendix/App-Mirror.tex:36-82`): `regSubdiff`, `proxDom`,
  `Regularizer.mirrorMap_eq_iff_mem_regSubdiff`, `Regularizer.range_mirrorMap_eq_proxDom`,
  `intrinsicInterior_subset_proxDom`, `IsSteep`, `IsNonSteep`.
* `prop:aux-conv` and sublevel Corollary (`Appendix/App-Dynamic.tex:16-75`):
  `Regularizer.tendsto_mirrorMap_of_tendsto_inner_atBot`,
  `Regularizer.exists_sublevel_norm_mirrorMap_sub_lt`.

## Formalization notes

None.
-/

public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2512_08138

section SubdifferentialAndSteepness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Constrained subdifferential `{y : F | x ∈ X ∧ ∀ x' ∈ X, h x + ⟪y, x' - x⟫_ℝ ≤ h x'}` of a
regularizer `h : F → ℝ` relative to a strategy set `X : Set F` at `x : F`. -/
def regSubdiff (X : Set F) (h : F → ℝ) (x : F) : Set F :=
  {y : F | x ∈ X ∧ ∀ x' ∈ X, h x + ⟪y, x' - x⟫_ℝ ≤ h x'}

/-- Definitional unfolding of `regSubdiff`. -/
theorem regSubdiff_def (X : Set F) (h : F → ℝ) (x : F) :
    regSubdiff X h x = {y : F | x ∈ X ∧ ∀ x' ∈ X, h x + ⟪y, x' - x⟫_ℝ ≤ h x'} := by
  rfl

/-- Membership characterization for `regSubdiff`. -/
@[simp, grind =]
theorem mem_regSubdiff_iff {X : Set F} {h : F → ℝ} {x y : F} :
    y ∈ regSubdiff X h x ↔ x ∈ X ∧ ∀ x' ∈ X, h x + ⟪y, x' - x⟫_ℝ ≤ h x' := by
  rfl

/-- Any point carrying a constrained subgradient lies in `X`. -/
theorem mem_of_mem_regSubdiff {X : Set F} {h : F → ℝ} {x y : F} (hy : y ∈ regSubdiff X h x) :
    x ∈ X :=
  hy.1

/-- Subgradient supporting inequality on `X`. -/
theorem add_inner_le_of_mem_regSubdiff {X : Set F} {h : F → ℝ} {x y : F}
    (hy : y ∈ regSubdiff X h x) {x' : F} (hx' : x' ∈ X) :
    h x + ⟪y, x' - x⟫_ℝ ≤ h x' :=
  hy.2 x' hx'

/-- Outside `X`, the constrained subdifferential `regSubdiff X h x` is empty. -/
theorem regSubdiff_of_notMem {X : Set F} {h : F → ℝ} {x : F} (hx : x ∉ X) :
    regSubdiff X h x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ hx hy.1

/-- Bridge identifying `regSubdiff X h x` with `Optimization.erealSubdifferential` of the
indicator-restricted functional `z ↦ (h z : EReal) + Optimization.erealIndicator X z`. -/
theorem regSubdiff_eq_erealSubdifferential (X : Set F) (h : F → ℝ) (x : F) :
    regSubdiff X h x =
      Optimization.erealSubdifferential
        (fun z ↦ (h z : EReal) + Optimization.erealIndicator X z) x := by
  ext y
  rw [mem_regSubdiff_iff, Optimization.mem_erealSubdifferential_iff]
  by_cases hx : x ∈ X
  · simp only [hx, Optimization.erealIndicator_of_mem, add_zero, ne_eq, EReal.coe_ne_bot,
      EReal.coe_ne_top, not_false_eq_true, true_and]
    refine ⟨fun hy x' ↦ ?_, fun hy x' hx' ↦ ?_⟩
    · by_cases hx' : x' ∈ X
      · rw [Optimization.erealIndicator_of_mem hx', add_zero, ← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (hy x' hx')
      · rw [Optimization.erealIndicator_of_notMem hx',
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    · have hle := hy x'
      rw [Optimization.erealIndicator_of_mem hx', add_zero, ← EReal.coe_add] at hle
      exact EReal.coe_le_coe_iff.mp hle
  · simp [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Bridge identifying `regSubdiff X h x` with `TauCeti.subdifferential (innerₗ F)` of the
indicator-restricted functional `z ↦ (h z : EReal) + Optimization.erealIndicator X z`. -/
theorem regSubdiff_eq_subdifferential (X : Set F) (h : F → ℝ) (x : F) :
    regSubdiff X h x =
      TauCeti.subdifferential (innerₗ F)
        (fun z ↦ (h z : EReal) + Optimization.erealIndicator X z) x := by
  rw [regSubdiff_eq_erealSubdifferential, Optimization.erealSubdifferential_def]

/-- Domain of subdifferentiability `proxDom X h = {x ∈ X | (regSubdiff X h x).Nonempty}`. -/
def proxDom (X : Set F) (h : F → ℝ) : Set F :=
  {x ∈ X | (regSubdiff X h x).Nonempty}

/-- Definitional unfolding of `proxDom`. -/
theorem proxDom_def (X : Set F) (h : F → ℝ) :
    proxDom X h = {x ∈ X | (regSubdiff X h x).Nonempty} := by
  rfl

/-- Membership characterization for `proxDom`. -/
@[simp, grind =]
theorem mem_proxDom_iff {X : Set F} {h : F → ℝ} {x : F} :
    x ∈ proxDom X h ↔ x ∈ X ∧ (regSubdiff X h x).Nonempty := by
  rfl

/-- The domain of subdifferentiability is contained in `X`. -/
theorem proxDom_subset (X : Set F) (h : F → ℝ) : proxDom X h ⊆ X :=
  fun _ hx ↦ hx.1

/-- Steepness of a regularizer `h` on `X`: its domain of subdifferentiability coincides with the
relative interior `intrinsicInterior ℝ X`. -/
def IsSteep (X : Set F) (h : F → ℝ) : Prop :=
  proxDom X h = intrinsicInterior ℝ X

/-- Definitional unfolding of `IsSteep`. -/
theorem isSteep_def (X : Set F) (h : F → ℝ) :
    IsSteep X h ↔ proxDom X h = intrinsicInterior ℝ X := by
  rfl

/-- Simp characterization of `IsSteep`. -/
@[simp, grind =]
theorem isSteep_iff {X : Set F} {h : F → ℝ} :
    IsSteep X h ↔ proxDom X h = intrinsicInterior ℝ X := by
  rfl

/-- Non-steepness of a regularizer `h` on `X`: its domain of subdifferentiability equals all of
`X`. -/
def IsNonSteep (X : Set F) (h : F → ℝ) : Prop :=
  proxDom X h = X

/-- Definitional unfolding of `IsNonSteep`. -/
theorem isNonSteep_def (X : Set F) (h : F → ℝ) :
    IsNonSteep X h ↔ proxDom X h = X := by
  rfl

/-- Simp characterization of `IsNonSteep`. -/
@[simp, grind =]
theorem isNonSteep_iff {X : Set F} {h : F → ℝ} :
    IsNonSteep X h ↔ proxDom X h = X := by
  rfl

/-- Every convex function `h` on a subset `X` of a finite-dimensional real inner product space is
subdifferentiable on the relative interior `intrinsicInterior ℝ X`:
`intrinsicInterior ℝ X ⊆ proxDom X h`. -/
theorem intrinsicInterior_subset_proxDom [FiniteDimensional ℝ F] {X : Set F} {h : F → ℝ}
    (hconv : ConvexOn ℝ X h) :
    intrinsicInterior ℝ X ⊆ proxDom X h := by
  intro x₀ hx₀
  have hx₀X : x₀ ∈ X := intrinsicInterior_subset hx₀
  let W : Submodule ℝ F := (affineSpan ℝ X).direction
  let S : Set W := {v : W | x₀ + (v : F) ∈ X}
  have hS_conv : Convex ℝ S := TauCeti.convex_setOf_add_mem hconv.1
  have h0_nhds : S ∈ 𝓝 (0 : W) := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀
  have h0_int : (0 : W) ∈ interior S := mem_interior_iff_mem_nhds.mpr h0_nhds
  have hu_conv : ConvexOn ℝ (interior S) (fun v : W ↦ h (x₀ + (v : F))) := by
    refine ⟨hS_conv.interior, fun v hv w hw a b ha hb hab ↦ ?_⟩
    have hvS : v ∈ S := interior_subset hv
    have hwS : w ∈ S := interior_subset hw
    have hcomb : x₀ + ((a • v + b • w : W) : F) = a • (x₀ + (v : F)) + b • (x₀ + (w : F)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc x₀ + (a • (v : F) + b • (w : F))
          = (a + b) • x₀ + (a • (v : F) + b • (w : F)) := by rw [hab, one_smul]
        _ = a • (x₀ + (v : F)) + b • (x₀ + (w : F)) := by rw [add_smul, smul_add, smul_add]; abel
    change h (x₀ + ((a • v + b • w : W) : F)) ≤ a • h (x₀ + (v : F)) + b • h (x₀ + (w : F))
    rw [hcomb]
    exact hconv.2 hvS hwS ha hb hab
  obtain ⟨p, hp⟩ := ConvexOn.exists_forall_add_inner_le isOpen_interior hu_conv h0_int
  refine ⟨hx₀X, ⟨(p : F), hx₀X, fun x' hx' ↦ ?_⟩⟩
  have hdir : x' - x₀ ∈ W :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ X hx') (subset_affineSpan ℝ X hx₀X)
  let v : W := ⟨x' - x₀, hdir⟩
  have hvS : v ∈ S := by
    change x₀ + (x' - x₀) ∈ X
    simpa using hx'
  have hmid_int : (1 / 2 : ℝ) • v ∈ interior S := by
    simpa using hS_conv.combo_interior_self_mem_interior h0_int hvS (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hp_mid := hp ((1 / 2 : ℝ) • v) hmid_int
  simp only [Submodule.coe_zero, add_zero, sub_zero, Submodule.coe_inner,
    Submodule.coe_smul_of_tower] at hp_mid
  have hmid_eq : x₀ + (1 / 2 : ℝ) • (x' - x₀) = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x' := by
    rw [smul_sub]
    calc x₀ + ((1 / 2 : ℝ) • x' - (1 / 2 : ℝ) • x₀)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x₀ +
            ((1 / 2 : ℝ) • x' - (1 / 2 : ℝ) • x₀) := by norm_num
      _ = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x' := by rw [add_smul]; abel
  have hconv_mid :
      h (x₀ + (1 / 2 : ℝ) • (x' - x₀)) ≤ (1 / 2 : ℝ) * h x₀ + (1 / 2 : ℝ) * h x' := by
    rw [hmid_eq]
    simpa [smul_eq_mul] using hconv.2 hx₀X hx' (by norm_num) (by norm_num) (by norm_num)
  have hinner_mid :
      ⟪(1 / 2 : ℝ) • (x' - x₀), (p : F)⟫_ℝ = (1 / 2 : ℝ) * ⟪(p : F), x' - x₀⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_comm]
  linarith

end SubdifferentialAndSteepness

/-! ### Strongly convex regularizers and induced mirror maps -/

/-- A regularizer on a feasible strategy set `X ⊆ F` in a real inner product space: a continuous,
`μ`-strongly convex function (`μ > 0`) on a nonempty compact convex set `X`. -/
@[ext]
structure Regularizer (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (X : Set F) where
  /-- Underlying regularizer function `h : F → ℝ`. -/
  toFun : F → ℝ
  /-- Strong convexity modulus `μ > 0` of `h` on `X`. -/
  modulus : ℝ
  /-- Strict positivity of the strong convexity modulus `μ`. -/
  modulus_pos : 0 < modulus
  /-- Nonemptiness of the feasible strategy set `X`. -/
  nonempty : X.Nonempty
  /-- Compactness of the feasible strategy set `X`. -/
  isCompact : IsCompact X
  /-- Continuity of `h` on the compact feasible set `X`. -/
  continuousOn : ContinuousOn toFun X
  /-- `μ`-strong convexity of `h` on `X`. -/
  strongConvexOn : StrongConvexOn X modulus toFun

/-- Function coercion evaluating a `Regularizer F X` on vectors in `F`. -/
instance instCoeFunRegularizer {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} : CoeFun (Regularizer F X) (fun _ ↦ F → ℝ) where
  coe := Regularizer.toFun

namespace Regularizer

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set F}

/-- Coercion of `R : Regularizer F X` unfolds to `R.toFun`. -/
@[simp]
theorem coe_mk (f : F → ℝ) (μ : ℝ) (hμ : 0 < μ) (hne : X.Nonempty) (hcomp : IsCompact X)
    (hcont : ContinuousOn f X) (hstrong : StrongConvexOn X μ f) :
    ((Regularizer.mk f μ hμ hne hcomp hcont hstrong : Regularizer F X) : F → ℝ) = f := by
  rfl

/-- Convexity of the strategy set `X` carried by `R : Regularizer F X`. -/
theorem convex (R : Regularizer F X) : Convex ℝ X :=
  R.strongConvexOn.1

/-- Closedness of the compact strategy set `X`. -/
theorem isClosed (R : Regularizer F X) : IsClosed X :=
  R.isCompact.isClosed

/-- Completeness of the compact strategy set `X`. -/
theorem isComplete (R : Regularizer F X) : IsComplete X :=
  R.isCompact.isComplete

/-- Strict convexity of `R` on `X`. -/
theorem strictConvexOn (R : Regularizer F X) : StrictConvexOn ℝ X R :=
  R.strongConvexOn.strictConvexOn R.modulus_pos

/-- Convexity of `R` on `X`. -/
theorem convexOn (R : Regularizer F X) : ConvexOn ℝ X R :=
  R.strictConvexOn.convexOn

/-- Minimum value `min_{x ∈ X} R(x)` attained by `R` on the nonempty compact set `X`. -/
noncomputable def minVal (R : Regularizer F X) : ℝ :=
  R (R.isCompact.exists_isMinOn R.nonempty R.continuousOn).choose

/-- Definitional unfolding of `Regularizer.minVal`. -/
theorem minVal_def (R : Regularizer F X) :
    R.minVal = R (R.isCompact.exists_isMinOn R.nonempty R.continuousOn).choose := by
  rfl

/-- `R.minVal` is a lower bound for `R` over `X`. -/
theorem minVal_le (R : Regularizer F X) {x : F} (hx : x ∈ X) : R.minVal ≤ R x :=
  (R.isCompact.exists_isMinOn R.nonempty R.continuousOn).choose_spec.2 hx

/-- `R.minVal` is attained at some point of `X`. -/
theorem exists_mem_eq_minVal (R : Regularizer F X) : ∃ x₀ ∈ X, R x₀ = R.minVal :=
  ⟨(R.isCompact.exists_isMinOn R.nonempty R.continuousOn).choose,
    (R.isCompact.exists_isMinOn R.nonempty R.continuousOn).choose_spec.1, rfl⟩

private lemma le_of_forall_one_sub_mul_le {A B C : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → A + (1 - t) * B ≤ C) : A + B ≤ C := by
  by_contra hlt
  push Not at hlt
  rcases le_or_gt B 0 with hB | hB
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    linarith
  · set t := min (1 / 2) ((A + B - C) / (2 * B))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have htB : t * B ≤ (A + B - C) / 2 := by
      have hle : t ≤ (A + B - C) / (2 * B) := min_le_right _ _
      calc t * B ≤ ((A + B - C) / (2 * B)) * B := mul_le_mul_of_nonneg_right hle hB.le
        _ = (A + B - C) / 2 := by field_simp [hB.ne']
    have hval := h t ht_pos ht_lt
    linarith

/-- Strong-convexity quadratic growth inequality at any maximizer of `x ↦ ⟪y, x⟫_ℝ - R x` on `X`. -/
theorem quadratic_growth_of_isMaxOn (R : Regularizer F X) {y x₀ : F} (hx₀ : x₀ ∈ X)
    (hmax : IsMaxOn (fun x ↦ ⟪y, x⟫_ℝ - R x) X x₀) {x : F} (hx : x ∈ X) :
    R x₀ - ⟪y, x₀⟫_ℝ + (R.modulus / 2) * ‖x - x₀‖ ^ 2 ≤ R x - ⟪y, x⟫_ℝ := by
  refine le_of_forall_one_sub_mul_le fun t ht0 ht1 ↦ ?_
  have ha : 0 ≤ 1 - t := by linarith
  have hb : 0 ≤ t := ht0.le
  have hab : (1 - t) + t = 1 := sub_add_cancel 1 t
  let xt : F := (1 - t) • x₀ + t • x
  have hxt_mem : xt ∈ X := R.convex hx₀ hx ha hb hab
  have hopt : ⟪y, xt⟫_ℝ - R xt ≤ ⟪y, x₀⟫_ℝ - R x₀ := isMaxOn_iff.mp hmax xt hxt_mem
  have hsc := R.strongConvexOn.2 hx₀ hx ha hb hab
  simp only [smul_eq_mul] at hsc
  rw [norm_sub_rev x₀ x] at hsc
  have hinner : ⟪y, xt⟫_ℝ = (1 - t) * ⟪y, x₀⟫_ℝ + t * ⟪y, x⟫_ℝ := by
    simp [xt, inner_add_right, inner_smul_right]
  have hmul :
      t * (R x₀ - ⟪y, x₀⟫_ℝ + (1 - t) * ((R.modulus / 2) * ‖x - x₀‖ ^ 2)) ≤
        t * (R x - ⟪y, x⟫_ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul ht0

/-- Strong-convexity quadratic lower bound for any subgradient `y ∈ regSubdiff X R x₀`. -/
theorem add_inner_add_norm_sq_le_of_mem_regSubdiff (R : Regularizer F X) {x₀ y : F}
    (hy : y ∈ regSubdiff X R x₀) {x : F} (hx : x ∈ X) :
    R x₀ + ⟪y, x - x₀⟫_ℝ + (R.modulus / 2) * ‖x - x₀‖ ^ 2 ≤ R x := by
  have hx₀ : x₀ ∈ X := hy.1
  have hmax : IsMaxOn (fun z ↦ ⟪y, z⟫_ℝ - R z) X x₀ := by
    rw [isMaxOn_iff]
    intro z hz
    have hsub := hy.2 z hz
    rw [inner_sub_right] at hsub
    linarith
  have hq := R.quadratic_growth_of_isMaxOn hx₀ hmax hx
  rw [inner_sub_right]
  linarith

/-- First-order optimality for the mirror maximization problem: `x₀ ∈ X` maximizes
`x ↦ ⟪y, x⟫_ℝ - R x` over `X` if and only if `y ∈ regSubdiff X R x₀`. -/
theorem isMaxOn_sub_iff_mem_regSubdiff (R : Regularizer F X) {y x₀ : F} :
    (x₀ ∈ X ∧ IsMaxOn (fun x ↦ ⟪y, x⟫_ℝ - R x) X x₀) ↔ y ∈ regSubdiff X R x₀ := by
  refine ⟨fun ⟨hx₀, hmax⟩ ↦ ⟨hx₀, fun x hx ↦ ?_⟩, fun hy ↦ ⟨hy.1, ?_⟩⟩
  · have hq := R.quadratic_growth_of_isMaxOn hx₀ hmax hx
    have hnn : 0 ≤ (R.modulus / 2) * ‖x - x₀‖ ^ 2 := by
      have hμ := R.modulus_pos.le
      positivity
    rw [inner_sub_right]
    linarith
  · rw [isMaxOn_iff]
    intro x hx
    have hsub := hy.2 x hx
    rw [inner_sub_right] at hsub
    linarith

/-- Existence and uniqueness of the maximizer `argmax_{x ∈ X} (⟪y, x⟫_ℝ - R x)` for every dual
vector `y : F`. -/
theorem existsUnique_isMaxOn_sub (R : Regularizer F X) (y : F) :
    ∃! x₀ : F, x₀ ∈ X ∧ IsMaxOn (fun x ↦ ⟪y, x⟫_ℝ - R x) X x₀ := by
  have hcont : ContinuousOn (fun x ↦ ⟪y, x⟫_ℝ - R x) X :=
    (continuous_const.inner continuous_id).continuousOn.sub R.continuousOn
  obtain ⟨x₀, hx₀, hmax₀⟩ := R.isCompact.exists_isMaxOn R.nonempty hcont
  refine ⟨x₀, ⟨hx₀, hmax₀⟩, fun x₁ ⟨hx₁, hmax₁⟩ ↦ ?_⟩
  have hq₀ := R.quadratic_growth_of_isMaxOn hx₀ hmax₀ hx₁
  have hq₁ := R.quadratic_growth_of_isMaxOn hx₁ hmax₁ hx₀
  rw [norm_sub_rev x₀ x₁] at hq₁
  have hsq : R.modulus * ‖x₁ - x₀‖ ^ 2 ≤ 0 := by linarith
  have hzero : ‖x₁ - x₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq R.modulus_pos
  have hnorm : ‖x₁ - x₀‖ = 0 := by
    nlinarith [norm_nonneg (x₁ - x₀), sq_nonneg ‖x₁ - x₀‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Mirror map `Q(y) = argmax_{x ∈ X} (⟪y, x⟫_ℝ - R x)` induced by a strongly convex regularizer
`R : Regularizer F X`. -/
noncomputable def mirrorMap (R : Regularizer F X) (y : F) : F :=
  (R.existsUnique_isMaxOn_sub y).choose

/-- Definitional unfolding of `Regularizer.mirrorMap`. -/
theorem mirrorMap_def (R : Regularizer F X) (y : F) :
    R.mirrorMap y = (R.existsUnique_isMaxOn_sub y).choose := by
  rfl

/-- `R.mirrorMap y` always belongs to the strategy set `X`. -/
@[simp]
theorem mirrorMap_mem (R : Regularizer F X) (y : F) : R.mirrorMap y ∈ X :=
  (R.existsUnique_isMaxOn_sub y).choose_spec.1.1

/-- `R.mirrorMap y` maximizes `x ↦ ⟪y, x⟫_ℝ - R x` over `X`. -/
theorem isMaxOn_mirrorMap (R : Regularizer F X) (y : F) :
    IsMaxOn (fun x ↦ ⟪y, x⟫_ℝ - R x) X (R.mirrorMap y) :=
  (R.existsUnique_isMaxOn_sub y).choose_spec.1.2

/-- Strong-convexity quadratic growth bound around `R.mirrorMap y`: for every `x ∈ X`,
`R (Q y) - ⟪y, Q y⟫_ℝ + (μ / 2) * ‖x - Q y‖ ^ 2 ≤ R x - ⟪y, x⟫_ℝ`. -/
theorem quadratic_growth_mirrorMap (R : Regularizer F X) (y : F) {x : F} (hx : x ∈ X) :
    R (R.mirrorMap y) - ⟪y, R.mirrorMap y⟫_ℝ + (R.modulus / 2) * ‖x - R.mirrorMap y‖ ^ 2 ≤
      R x - ⟪y, x⟫_ℝ :=
  R.quadratic_growth_of_isMaxOn (R.mirrorMap_mem y) (R.isMaxOn_mirrorMap y) hx

/-- Every dual vector `y` belongs to the constrained subdifferential of `R` at `R.mirrorMap y`. -/
theorem mirrorMap_mem_regSubdiff (R : Regularizer F X) (y : F) :
    y ∈ regSubdiff X R (R.mirrorMap y) :=
  (R.isMaxOn_sub_iff_mem_regSubdiff).mp ⟨R.mirrorMap_mem y, R.isMaxOn_mirrorMap y⟩

/-- First-order optimality equivalence for the mirror map: `x = R.mirrorMap y` if and only if
`y ∈ regSubdiff X R x`. -/
theorem mirrorMap_eq_iff_mem_regSubdiff (R : Regularizer F X) {x y : F} :
    x = R.mirrorMap y ↔ y ∈ regSubdiff X R x := by
  rw [← R.isMaxOn_sub_iff_mem_regSubdiff]
  refine ⟨?_, fun h ↦
    (R.existsUnique_isMaxOn_sub y).unique h ⟨R.mirrorMap_mem y, R.isMaxOn_mirrorMap y⟩⟩
  rintro rfl
  exact ⟨R.mirrorMap_mem y, R.isMaxOn_mirrorMap y⟩

/-- Symmetric form of `mirrorMap_eq_iff_mem_regSubdiff`:
`R.mirrorMap y = x ↔ y ∈ regSubdiff X R x`. -/
theorem eq_mirrorMap_iff_mem_regSubdiff (R : Regularizer F X) {x y : F} :
    R.mirrorMap y = x ↔ y ∈ regSubdiff X R x := by
  rw [eq_comm, R.mirrorMap_eq_iff_mem_regSubdiff]

/-- If `y ∈ regSubdiff X R x`, then `R.mirrorMap y = x`. -/
theorem mirrorMap_eq_of_mem_regSubdiff (R : Regularizer F X) {x y : F}
    (hy : y ∈ regSubdiff X R x) : R.mirrorMap y = x :=
  R.eq_mirrorMap_iff_mem_regSubdiff.mpr hy

/-- The image of the mirror map equals the domain of subdifferentiability:
`Set.range R.mirrorMap = proxDom X R`. -/
theorem range_mirrorMap_eq_proxDom (R : Regularizer F X) :
    Set.range R.mirrorMap = proxDom X R := by
  ext x
  simp only [Set.mem_range, R.eq_mirrorMap_iff_mem_regSubdiff, mem_proxDom_iff, Set.Nonempty]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨hy.1, y, hy⟩, fun ⟨_, y, hy⟩ ↦ ⟨y, hy⟩⟩

/-- Strong monotonicity / cocoercivity bound for `R.mirrorMap`:
`R.modulus * ‖Q y₁ - Q y₂‖ ^ 2 ≤ ⟪y₁ - y₂, Q y₁ - Q y₂⟫_ℝ`. -/
theorem modulus_mul_norm_mirrorMap_sub_sq_le_inner (R : Regularizer F X) (y₁ y₂ : F) :
    R.modulus * ‖R.mirrorMap y₁ - R.mirrorMap y₂‖ ^ 2 ≤
      ⟪y₁ - y₂, R.mirrorMap y₁ - R.mirrorMap y₂⟫_ℝ := by
  have h₁ := R.add_inner_add_norm_sq_le_of_mem_regSubdiff
    (R.mirrorMap_mem_regSubdiff y₁) (R.mirrorMap_mem y₂)
  have h₂ := R.add_inner_add_norm_sq_le_of_mem_regSubdiff
    (R.mirrorMap_mem_regSubdiff y₂) (R.mirrorMap_mem y₁)
  rw [norm_sub_rev (R.mirrorMap y₂) (R.mirrorMap y₁)] at h₁
  have hinner :
      ⟪y₁, R.mirrorMap y₂ - R.mirrorMap y₁⟫_ℝ + ⟪y₂, R.mirrorMap y₁ - R.mirrorMap y₂⟫_ℝ =
        -⟪y₁ - y₂, R.mirrorMap y₁ - R.mirrorMap y₂⟫_ℝ := by
    rw [show R.mirrorMap y₂ - R.mirrorMap y₁ = -(R.mirrorMap y₁ - R.mirrorMap y₂) by abel,
      inner_neg_right, inner_sub_left]
    ring
  linarith

/-- Norm Lipschitz bound for `R.mirrorMap` with constant `1 / R.modulus`:
`‖Q y₁ - Q y₂‖ ≤ (1 / R.modulus) * ‖y₁ - y₂‖`. -/
theorem norm_mirrorMap_sub_le (R : Regularizer F X) (y₁ y₂ : F) :
    ‖R.mirrorMap y₁ - R.mirrorMap y₂‖ ≤ (1 / R.modulus) * ‖y₁ - y₂‖ := by
  set d := ‖R.mirrorMap y₁ - R.mirrorMap y₂‖
  rcases eq_or_lt_of_le (norm_nonneg (R.mirrorMap y₁ - R.mirrorMap y₂)) with hd0 | hd_pos
  · have hd_zero : d = 0 := hd0.symm
    rw [hd_zero]
    have hμ := R.modulus_pos.le
    positivity
  · have hco := R.modulus_mul_norm_mirrorMap_sub_sq_le_inner y₁ y₂
    have hcs : ⟪y₁ - y₂, R.mirrorMap y₁ - R.mirrorMap y₂⟫_ℝ ≤ ‖y₁ - y₂‖ * d :=
      real_inner_le_norm _ _
    have hmul : d * (R.modulus * d) ≤ d * ‖y₁ - y₂‖ := by
      calc d * (R.modulus * d) = R.modulus * d ^ 2 := by ring
        _ ≤ ⟪y₁ - y₂, R.mirrorMap y₁ - R.mirrorMap y₂⟫_ℝ := hco
        _ ≤ ‖y₁ - y₂‖ * d := hcs
        _ = d * ‖y₁ - y₂‖ := mul_comm _ _
    have hle : R.modulus * d ≤ ‖y₁ - y₂‖ := le_of_mul_le_mul_left hmul hd_pos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' R.modulus_pos]
    exact hle

/-- `(1 / R.modulus)`-Lipschitz continuity of the mirror map `R.mirrorMap`. -/
theorem lipschitzWith_mirrorMap (R : Regularizer F X) :
    LipschitzWith (Real.toNNReal (1 / R.modulus)) R.mirrorMap := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  have hμ : 0 ≤ 1 / R.modulus := one_div_nonneg.mpr R.modulus_pos.le
  rw [Real.coe_toNNReal _ hμ, dist_eq_norm, dist_eq_norm]
  exact R.norm_mirrorMap_sub_le y₁ y₂

/-- Continuity of the mirror map `R.mirrorMap : F → F`. -/
@[fun_prop]
theorem continuous_mirrorMap (R : Regularizer F X) : Continuous R.mirrorMap :=
  R.lipschitzWith_mirrorMap.continuous

/-- Inclusion `intrinsicInterior ℝ X ⊆ proxDom X R` for a regularizer in finite dimensions. -/
theorem intrinsicInterior_subset_proxDom [FiniteDimensional ℝ F] (R : Regularizer F X) :
    intrinsicInterior ℝ X ⊆ proxDom X R :=
  Papers.arxiv_2512_08138.intrinsicInterior_subset_proxDom R.convexOn

end General

/-! ### Product regularizer and joint mirror map for `N`-player games -/

section Product

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {X : ∀ i, Set (E i)}

/-- Joint `L²`-product regularizer `h(x) = ∑ i, R_i(x_i)` on `{x : PiLp 2 E | ∀ i, x i ∈ X i}` for
a finite family of per-player regularizers `R : ∀ i, Regularizer (E i) (X i)`. -/
noncomputable def pi (R : ∀ i, Regularizer (E i) (X i)) :
    Regularizer (PiLp 2 E) {x : PiLp 2 E | ∀ i, x i ∈ X i} where
  toFun x := ∑ i, R i (x i)
  modulus :=
    @dite ℝ (Nonempty ι) (Classical.propDecidable _)
      (fun hι ↦ Finset.univ.inf' (@Finset.univ_nonempty ι _ hι) (fun i ↦ (R i).modulus))
      (fun _ ↦ 1)
  modulus_pos := by
    split_ifs with hι
    · rw [Finset.lt_inf'_iff]
      intro i _
      exact (R i).modulus_pos
    · exact zero_lt_one
  nonempty := ⟨WithLp.toLp 2 (fun i ↦ (R i).nonempty.some), fun i ↦ (R i).nonempty.some_mem⟩
  isCompact := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ E).toHomeomorph
    have hcomp_pi : IsCompact (Set.univ.pi X) := isCompact_univ_pi fun i ↦ (R i).isCompact
    have heq : {x : PiLp 2 E | ∀ i, x i ∈ X i} = e ⁻¹' Set.univ.pi X := by
      ext x
      simp [e]
    rw [heq]
    exact e.isCompact_preimage.mpr hcomp_pi
  continuousOn := by
    have hsum : ∀ s : Finset ι, ContinuousOn (fun x : PiLp 2 E ↦ ∑ i ∈ s, R i (x i))
        {x : PiLp 2 E | ∀ i, x i ∈ X i} := by
      intro s
      classical
      refine Finset.induction_on s (by simp [continuousOn_const]) fun i s his ih ↦ ?_
      simp only [Finset.sum_insert his]
      have hproj : Continuous (fun x : PiLp 2 E ↦ x i) :=
        (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ E).continuous
      have hmaps : Set.MapsTo (fun x : PiLp 2 E ↦ x i) {x | ∀ j, x j ∈ X j} (X i) :=
        fun x hx ↦ hx i
      exact ((R i).continuousOn.comp hproj.continuousOn hmaps).add ih
    exact hsum Finset.univ
  strongConvexOn := by
    refine ⟨?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · intro x hx y hy a b ha hb hab i
      exact (R i).convex (hx i) (hy i) ha hb hab
    · split_ifs with hι
      · set μ := Finset.univ.inf' (@Finset.univ_nonempty ι _ hι) (fun i ↦ (R i).modulus)
        have hle : ∀ i : ι,
            R i (a • x i + b • y i) ≤
              a * R i (x i) + b * R i (y i) - a * b * (μ / 2 * ‖x i - y i‖ ^ 2) := by
          intro i
          have hμi : μ ≤ (R i).modulus := Finset.inf'_le _ (Finset.mem_univ i)
          simpa [smul_eq_mul] using ((R i).strongConvexOn.mono hμi).2 (hx i) (hy i) ha hb hab
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        have hnorm : ‖x - y‖ ^ 2 = ∑ i, ‖x i - y i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 E (x - y)
        rw [← hnorm] at hsum
        simpa [smul_eq_mul] using hsum
      · have : IsEmpty ι := not_nonempty_iff.mp hι
        have hxy : x = y := Subsingleton.elim x y
        simp [hxy]

/-- Evaluation of the product regularizer `Regularizer.pi R` at `x : PiLp 2 E`. -/
@[simp]
theorem pi_apply (R : ∀ i, Regularizer (E i) (X i)) (x : PiLp 2 E) :
    Regularizer.pi R x = ∑ i, R i (x i) := by
  rfl

/-- Componentwise decomposition of `regSubdiff` for `Regularizer.pi R`. -/
theorem regSubdiff_pi (R : ∀ i, Regularizer (E i) (X i)) (x : PiLp 2 E) :
    regSubdiff {z : PiLp 2 E | ∀ i, z i ∈ X i} (Regularizer.pi R) x =
      {y : PiLp 2 E | ∀ i, y i ∈ regSubdiff (X i) (R i) (x i)} := by
  classical
  ext y
  simp only [mem_regSubdiff_iff, Set.mem_ofPred_eq, pi_apply, PiLp.inner_apply]
  refine ⟨fun ⟨hx, hle⟩ i ↦ ⟨hx i, fun u hu ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun x' hx' ↦ ?_⟩⟩
  · let x' : PiLp 2 E := WithLp.toLp 2 (Function.update x.ofLp i u)
    have hx' : ∀ j, x' j ∈ X j := by
      intro j
      change Function.update x.ofLp i u j ∈ X j
      rcases eq_or_ne j i with rfl | hji
      · simpa using hu
      · simpa [Function.update_of_ne hji] using hx j
    have hmain := hle x' hx'
    have hdiff : ∑ j, (R j (x' j) - R j (x j)) = R i u - R i (x i) := by
      rw [Finset.sum_eq_single i]
      · change R i (Function.update x.ofLp i u i) - R i (x i) = R i u - R i (x i)
        simp
      · intro j _ hji
        change R j (Function.update x.ofLp i u j) - R j (x j) = 0
        simp [Function.update_of_ne hji]
      · simp
    have hinner : ∑ j, ⟪y j, (x' - x) j⟫_ℝ = ⟪y i, u - x i⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · change ⟪y i, Function.update x.ofLp i u i - x i⟫_ℝ = ⟪y i, u - x i⟫_ℝ
        simp
      · intro j _ hji
        change ⟪y j, Function.update x.ofLp i u j - x j⟫_ℝ = 0
        simp [Function.update_of_ne hji]
      · simp
    have hsum_sub : ∑ j, R j (x' j) - ∑ j, R j (x j) = R i u - R i (x i) := by
      simpa [Finset.sum_sub_distrib] using hdiff
    linarith
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (h i).2 (x' i) (hx' i)
    simpa [Finset.sum_add_distrib] using hsum

/-- The mirror map of `Regularizer.pi R` evaluates playerwise:
`(Regularizer.pi R).mirrorMap y = (fun i ↦ (R i).mirrorMap (y i))`. -/
theorem mirrorMap_pi (R : ∀ i, Regularizer (E i) (X i)) (y : PiLp 2 E) :
    (Regularizer.pi R).mirrorMap y = WithLp.toLp 2 (fun i ↦ (R i).mirrorMap (y i)) := by
  symm
  rw [(Regularizer.pi R).mirrorMap_eq_iff_mem_regSubdiff, regSubdiff_pi]
  intro i
  exact (R i).mirrorMap_mem_regSubdiff (y i)

/-- Coordinate evaluation of `(Regularizer.pi R).mirrorMap`. -/
@[simp]
theorem mirrorMap_pi_apply (R : ∀ i, Regularizer (E i) (X i)) (y : PiLp 2 E) (i : ι) :
    (Regularizer.pi R).mirrorMap y i = (R i).mirrorMap (y i) := by
  rw [mirrorMap_pi]

/-- The domain of subdifferentiability of `Regularizer.pi R` is the product of the individual
domains `proxDom (X i) (R i)`. -/
theorem proxDom_pi (R : ∀ i, Regularizer (E i) (X i)) :
    proxDom {z : PiLp 2 E | ∀ i, z i ∈ X i} (Regularizer.pi R) =
      {x : PiLp 2 E | ∀ i, x i ∈ proxDom (X i) (R i)} := by
  ext x
  simp only [mem_proxDom_iff, regSubdiff_pi, Set.Nonempty, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, y, hy⟩ i ↦ ⟨hx i, y i, hy i⟩, fun h ↦ ⟨fun i ↦ (h i).1, ?_⟩⟩
  exact ⟨WithLp.toLp 2 (fun i ↦ (h i).2.choose), fun i ↦ (h i).2.choose_spec⟩

end Product

/-! ### Sufficient condition for primal convergence -/

section PrimalConvergence

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set F}

/-- Quantitative sublevel estimate for the mirror map: if `D` is a finite set of unit vectors
whose conical hull covers `Optimization.bouligandTangentCone X xStar`, then whenever `0 < M` and
`∀ z ∈ D, ⟪y, z⟫_ℝ ≤ -M`, the mirror iterate satisfies
`‖R.mirrorMap y - xStar‖ ≤ (R xStar - R.minVal) / M`. -/
theorem norm_mirrorMap_sub_le_of_forall_inner_le (R : Regularizer F X) {xStar : F}
    (hxStar : xStar ∈ X) {D : Finset F} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone :
      Optimization.bouligandTangentCone X xStar ⊆ (PointedCone.hull ℝ (D : Set F) : Set F))
    {M : ℝ} (hM : 0 < M) {y : F} (hy : ∀ z ∈ D, ⟪y, z⟫_ℝ ≤ -M) :
    ‖R.mirrorMap y - xStar‖ ≤ (R xStar - R.minVal) / M := by
  set x := R.mirrorMap y
  rcases eq_or_ne x xStar with hxeq | hxne
  · rw [hxeq, sub_self, norm_zero]
    exact div_nonneg (sub_nonneg.mpr (R.minVal_le hxStar)) hM.le
  · set r := ‖x - xStar‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
    let d : F := r⁻¹ • (x - xStar)
    have hd_norm : ‖d‖ = 1 := by
      change ‖r⁻¹ • (x - xStar)‖ = 1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hd_rad : d ∈ Optimization.radialCone X xStar :=
      ⟨hxStar, r⁻¹, (inv_pos.mpr hr_pos).le, x, R.mirrorMap_mem y, rfl⟩
    have hd_tan : d ∈ Optimization.bouligandTangentCone X xStar :=
      Optimization.radialCone_subset_bouligandTangentCone R.convex hxStar hd_rad
    have hd_hull : d ∈ PointedCone.hull ℝ (D : Set F) := hD_cone hd_tan
    obtain ⟨c, hc_supp, hc_nonneg, hc_sum⟩ := PointedCone.mem_hull_set.mp hd_hull
    have hcsum_ge_one : 1 ≤ ∑ z ∈ c.support, c z := by
      calc (1 : ℝ) = ‖d‖ := hd_norm.symm
        _ = ‖∑ z ∈ c.support, c z • z‖ := by rw [← hc_sum, Finsupp.sum]
        _ ≤ ∑ z ∈ c.support, ‖c z • z‖ := norm_sum_le _ _
        _ = ∑ z ∈ c.support, c z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzD : z ∈ D := hc_supp hz
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc_nonneg z), hD_unit z hzD, mul_one]
    have hinner_d : ⟪y, d⟫_ℝ ≤ -M := by
      rw [← hc_sum, Finsupp.sum, inner_sum]
      calc ∑ z ∈ c.support, ⟪y, c z • z⟫_ℝ
          = ∑ z ∈ c.support, c z * ⟪y, z⟫_ℝ := by
            refine Finset.sum_congr rfl fun z _ ↦ by rw [inner_smul_right]
        _ ≤ ∑ z ∈ c.support, c z * (-M) :=
            Finset.sum_le_sum fun z hz ↦
              mul_le_mul_of_nonneg_left (hy z (hc_supp hz)) (hc_nonneg z)
        _ = (-M) * ∑ z ∈ c.support, c z := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ -M := by nlinarith
    have hsub := (R.mirrorMap_mem_regSubdiff y).2 xStar hxStar
    have hxd : xStar - x = -(r • d) := by
      simp [d, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have hinner_x : r * M ≤ ⟪y, xStar - x⟫_ℝ := by
      rw [hxd, inner_neg_right, inner_smul_right]
      nlinarith
    have hmin : R.minVal ≤ R x := R.minVal_le (R.mirrorMap_mem y)
    rw [le_div_iff₀ hM]
    linarith

/-- Sufficient condition for primal convergence of the mirror map: if `xStar ∈ X`, `D` is a finite
set of unit vectors whose conical hull covers `Optimization.bouligandTangentCone X xStar`, and
`⟪y n, z⟫_ℝ → -∞` for every `z ∈ D`, then `R.mirrorMap (y n) → xStar`. -/
theorem tendsto_mirrorMap_of_tendsto_inner_atBot (R : Regularizer F X) {xStar : F}
    (hxStar : xStar ∈ X) {D : Finset F} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone :
      Optimization.bouligandTangentCone X xStar ⊆ (PointedCone.hull ℝ (D : Set F) : Set F))
    {y : ℕ → F}
    (hy : ∀ z ∈ D, Filter.Tendsto (fun n ↦ ⟪y n, z⟫_ℝ) Filter.atTop Filter.atBot) :
    Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (R xStar - R.minVal) / ε + 1
  have hdiff_nonneg : 0 ≤ R xStar - R.minVal := sub_nonneg.mpr (R.minVal_le hxStar)
  have hM_pos : 0 < M := by positivity
  have hev : ∀ᶠ n in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -M :=
    D.eventually_all.mpr fun z hz ↦
      (hy z hz).eventually (Filter.eventually_le_atBot (-M))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound := R.norm_mirrorMap_sub_le_of_forall_inner_le hxStar hD_unit hD_cone hM_pos (hN n hn)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt hbound ?_
  rw [div_lt_iff₀ hM_pos]
  have hdiv : ((R xStar - R.minVal) / ε) * ε = R xStar - R.minVal :=
    div_mul_cancel₀ _ hε.ne'
  have hM_def : M = (R xStar - R.minVal) / ε + 1 := rfl
  nlinarith

/-- Sublevel neighborhood bound for the mirror map: under a finite unit-vector cover `D` of
`Optimization.bouligandTangentCone X xStar`, for every `ε > 0` there exists `M > 0` such that
every dual vector `y : F` satisfying `∀ z ∈ D, ⟪y, z⟫_ℝ < -M` has
`‖xStar - R.mirrorMap y‖ < ε`. -/
theorem exists_sublevel_norm_mirrorMap_sub_lt (R : Regularizer F X) {xStar : F}
    (hxStar : xStar ∈ X) {D : Finset F} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone :
      Optimization.bouligandTangentCone X xStar ⊆ (PointedCone.hull ℝ (D : Set F) : Set F))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ y : F, (∀ z ∈ D, ⟪y, z⟫_ℝ < -M) → ‖xStar - R.mirrorMap y‖ < ε := by
  let M : ℝ := (R xStar - R.minVal) / ε + 1
  have hdiff_nonneg : 0 ≤ R xStar - R.minVal := sub_nonneg.mpr (R.minVal_le hxStar)
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun y hy ↦ ?_⟩
  have hbound := R.norm_mirrorMap_sub_le_of_forall_inner_le hxStar hD_unit hD_cone hM_pos
    (fun z hz ↦ (hy z hz).le)
  rw [norm_sub_rev]
  refine lt_of_le_of_lt hbound ?_
  rw [div_lt_iff₀ hM_pos]
  have hdiv : ((R xStar - R.minVal) / ε) * ε = R xStar - R.minVal :=
    div_mul_cancel₀ _ hε.ne'
  have hM_def : M = (R xStar - R.minVal) / ε + 1 := rfl
  nlinarith

end PrimalConvergence

end Regularizer


end Papers.arxiv_2512_08138
