module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Oberta, "On the existence of
   solutions of fractional differential equations in Banach spaces", arXiv:2511.01944v1,
   https://arxiv.org/abs/2511.01944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.Noncompactness.Operator
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Functional Analysis Preliminaries and Measures of Non-Compactness in Banach Spaces

This module formalizes the functional-analytic preliminaries, singular-kernel Banach-space mean
value theorem, and axiomatic and concrete measures of non-compactness in Banach spaces in Lean with
standard axioms for Dušan Oberta, *On the existence of solutions of fractional differential
equations in Banach spaces* (`arXiv:2511.01944v1`).

## Main declarations

* Functional analysis preliminaries and singular-kernel mean value theorem:
  * `Papers.«arxiv-2511.01944».isCompact_closure_iff_isBounded_and_uniformEquicontinuous`:
    Arzelà–Ascoli characterization of relative compactness in `C(Set.Icc a b, ℝ)`.
  * `Papers.«arxiv-2511.01944».schauder_fixedPoint`: Schauder fixed-point theorem on closed
    convex subsets of real normed spaces.
  * `Papers.«arxiv-2511.01944».hahn_banach_strict_separation`: strict hyperplane separation of
    disjoint closed convex and compact convex sets.
  * `Papers.«arxiv-2511.01944».singularKernel_average_mem_closure_convexHull` and
    `Papers.«arxiv-2511.01944».singularKernel_average_mem_closure_convexHull_of_continuousOn`:
    singular-kernel Banach-space mean value theorem into the closed convex hull.
* Axiomatic and concrete measures of non-compactness in Banach spaces:
  * `Papers.«arxiv-2511.01944».IsNonemptyBounded`,
    `Papers.«arxiv-2511.01944».IsNonemptyRelCompact`: families $\mathcal{M}_E$ and $\mathcal{N}_E$.
  * `Papers.«arxiv-2511.01944».IsMeasureOfNoncompactness`,
    `Papers.«arxiv-2511.01944».IsSublinearMNC`,
    `Papers.«arxiv-2511.01944».HasSingletonProperty`: Banaś–Goebel axiomatic measures of
    non-compactness, sublinear measures of non-compactness, and the singleton property.
  * `Papers.«arxiv-2511.01944».supNormMNC`, `Papers.«arxiv-2511.01944».isSublinearMNC_supNormMNC`,
    `Papers.«arxiv-2511.01944».not_hasSingletonProperty_supNormMNC`: norm-supremum sublinear
    measure of non-compactness failing the singleton property.
  * `Papers.«arxiv-2511.01944».isSublinearMNC_hausdorffNoncompactness`,
    `Papers.«arxiv-2511.01944».hasSingletonProperty_hausdorffNoncompactness`,
    `Papers.«arxiv-2511.01944».hausdorffNoncompactness_eq_zero_iff_relCompact`,
    `Papers.«arxiv-2511.01944».tendsto_tailSup_hausdorffNoncompactness`: Hausdorff measure of
    non-compactness in Banach spaces and its coordinate-tail formula in $c_0$.

## Source correspondence

* `main.tex` (Sections 2.5–2.6):
  * `\label{thm_10}`:
    `Papers.«arxiv-2511.01944».isCompact_closure_iff_isBounded_and_uniformEquicontinuous`.
  * `\label{thm_11}`: `Papers.«arxiv-2511.01944».schauder_fixedPoint`.
  * `\label{thm_12}`: `Papers.«arxiv-2511.01944».hahn_banach_strict_separation`.
  * `\label{lm_01}`: `Papers.«arxiv-2511.01944».singularKernel_average_mem_closure_convexHull`,
    `Papers.«arxiv-2511.01944».singularKernel_average_mem_closure_convexHull_of_continuousOn`.
  * `\label{def_04}`: `Papers.«arxiv-2511.01944».IsMeasureOfNoncompactness`,
    `Papers.«arxiv-2511.01944».IsMeasureOfNoncompactness.cantor_iInter`.
  * `\label{def_05}`: `Papers.«arxiv-2511.01944».IsSublinearMNC`.
  * `\label{def_06}`: `Papers.«arxiv-2511.01944».HasSingletonProperty`.
  * `\label{rem_09}`: `Papers.«arxiv-2511.01944».supNormMNC`,
    `Papers.«arxiv-2511.01944».isSublinearMNC_supNormMNC`,
    `Papers.«arxiv-2511.01944».supNormMNC_eq_zero_iff`,
    `Papers.«arxiv-2511.01944».not_hasSingletonProperty_supNormMNC`.
  * `\label{rem_10}`: `Papers.«arxiv-2511.01944».isSublinearMNC_hausdorffNoncompactness`,
    `Papers.«arxiv-2511.01944».hasSingletonProperty_hausdorffNoncompactness`,
    `Papers.«arxiv-2511.01944».hausdorffNoncompactness_eq_zero_iff_relCompact`.
  * `\label{thm_13}`: `Papers.«arxiv-2511.01944».tendsto_tailSup_hausdorffNoncompactness`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology Bornology
open scoped NNReal Pointwise ZeroAtInfty

namespace Papers.arxiv_2511_01944

/-! ### Functional Analysis Preliminaries and Singular-Kernel Mean Value Theorem -/

section FunctionalAnalysis

/-- **Arzelà–Ascoli theorem in `C(Set.Icc a b, ℝ)`**: a subset `X` of continuous real-valued
functions on `[a, b]` has compact closure if and only if `X` is bounded in the supremum norm and
uniformly equicontinuous on `[a, b]`. -/
theorem isCompact_closure_iff_isBounded_and_uniformEquicontinuous {a b : ℝ}
    (X : Set C(Set.Icc a b, ℝ)) :
    IsCompact (closure X) ↔
      IsBounded X ∧
        UniformEquicontinuous (fun (f : X) (t : Set.Icc a b) ↦ (f : C(Set.Icc a b, ℝ)) t) := by
  constructor
  · intro hK
    refine ⟨hK.isBounded.subset subset_closure, ?_⟩
    have hequi : Equicontinuous (fun (f : X) (t : Set.Icc a b) ↦ (f : C(Set.Icc a b, ℝ)) t) :=
      hK.equicontinuous.comp fun f : X ↦ (⟨f.1, subset_closure f.2⟩ : closure X)
    exact CompactSpace.uniformEquicontinuous_of_equicontinuous hequi
  · rintro ⟨hbdd, huequi⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hcomp := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (f := fun f : X ↦ (f : C(Set.Icc a b, ℝ))) huequi.equicontinuous fun t ↦
        ⟨closedBall (0 : ℝ) R, isCompact_closedBall 0 R, fun f ↦
          mem_closedBall_zero_iff.mpr ((ContinuousMap.norm_coe_le_norm f.1 t).trans (hR f.1 f.2))⟩
    rwa [Subtype.range_coe] at hcomp

/-- **Schauder fixed-point theorem**: a continuous self-map `F : X → X` of a nonempty closed
convex subset `X` of a real normed space whose image has compact closure in `E` admits a fixed
point in `X`. -/
theorem schauder_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {F : X → X} (hF_cont : Continuous F)
    (hF_comp : IsCompact (closure (range fun x : X ↦ (F x : E)))) :
    ∃ x : X, IsFixedPt F x :=
  TauCeti.schauderFixedPoint_closedConvex hX_cl hX_conv hX_ne ⟨F, hF_cont⟩ hF_comp

/-- **Hahn–Banach strict hyperplane separation**: disjoint closed convex and compact convex sets
`X, Y` in a real normed space can be strictly separated by a continuous linear functional with a
positive margin `ε > 0`. -/
theorem hahn_banach_strict_separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Set E} (hdisj : Disjoint X Y) (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    (hX_cl : IsClosed X) (hY_comp : IsCompact Y) :
    ∃ (f : StrongDual ℝ E) (c ε : ℝ), 0 < ε ∧
      (∀ x ∈ X, f x ≤ c - ε) ∧ (∀ y ∈ Y, c + ε ≤ f y) := by
  obtain ⟨f, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_closed_compact hX_conv hX_cl hY_conv hY_comp hdisj
  exact ⟨f, (u + v) / 2, (v - u) / 2, by linarith,
    fun x hx ↦ by linarith [hu x hx], fun y hy ↦ by linarith [hv y hy]⟩

private lemma integrableOn_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (α - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ s in Ioo a x, (x - s) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero]

private lemma integrableOn_sub_rpow_smul_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α a t : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hg : ContinuousOn g (Icc a t)) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) • g s) (Ioo a t) := by
  have hrl : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • g s) (Ioo a t) :=
    (riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα hg))
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hsmul : IntegrableOn
      (fun s ↦ Real.Gamma α • (((t - s) ^ (α - 1) / Real.Gamma α) • g s)) (Ioo a t) :=
    hrl.smul (Real.Gamma α)
  exact IntegrableOn.congr_fun hsmul
    (fun s _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hG.ne']) measurableSet_Ioo

private lemma integrableOn_sub_rpow_mul_of_continuousOn {α a t : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ContinuousOn g (Icc a t)) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * g s) (Ioo a t) :=
  integrableOn_sub_rpow_smul_of_continuousOn hα hg

/-- **Singular-kernel Banach-space mean value theorem** (`ContinuousOn` form): for a real Banach
space `E`, `0 < α`, `g : ℝ → E` continuous on `[a, b]`, and `t ∈ (a, b]`, the singular-kernel
average `(∫ s in Ioo a t, (t - s)^(α - 1))⁻¹ • ∫ s in Ioo a t, (t - s)^(α - 1) • g s` lies in
`closure (convexHull ℝ (g '' Icc a t))`. -/
theorem singularKernel_average_mem_closure_convexHull_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b t : ℝ} (hα : 0 < α) {g : ℝ → E} (hg : ContinuousOn g (Icc a b))
    (ht : t ∈ Ioc a b) :
    (∫ s in Ioo a t, (t - s) ^ (α - 1))⁻¹ • (∫ s in Ioo a t, (t - s) ^ (α - 1) • g s) ∈
      closure (convexHull ℝ (g '' Icc a t)) := by
  set K : Set E := closure (convexHull ℝ (g '' Icc a t))
  set A : ℝ := ∫ s in Ioo a t, (t - s) ^ (α - 1)
  set z : E := A⁻¹ • ∫ s in Ioo a t, (t - s) ^ (α - 1) • g s
  have hat : a < t := ht.1
  have hA_pos : 0 < A := by
    dsimp only [A]
    rw [integral_sub_rpow_Ioo_local hα hat.le]
    exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hat) α) hα
  have hg_at : ContinuousOn g (Icc a t) := hg.mono (Icc_subset_Icc_right ht.2)
  have hint_vec := integrableOn_sub_rpow_smul_of_continuousOn hα hg_at
  have hint_ker := integrableOn_sub_rpow_Ioo_local hα hat.le
  by_contra hzK
  obtain ⟨l, u, hlK, huz⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hzK
  have hl_int : l (∫ s in Ioo a t, (t - s) ^ (α - 1) • g s) =
      ∫ s in Ioo a t, (t - s) ^ (α - 1) * l (g s) := by
    rw [← l.integral_comp_comm hint_vec]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ l.map_smul _ _
  have hl_le : ∫ s in Ioo a t, (t - s) ^ (α - 1) * l (g s) ≤
      ∫ s in Ioo a t, (t - s) ^ (α - 1) * u := by
    have hint_lhs : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * l (g s)) (Ioo a t) :=
      integrableOn_sub_rpow_mul_of_continuousOn hα (l.continuous.comp_continuousOn hg_at)
    refine setIntegral_mono_on hint_lhs (hint_ker.mul_const u) measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < (t - s) ^ (α - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
    have hmem : g s ∈ K :=
      subset_closure (subset_convexHull ℝ _ (mem_image_of_mem g (Ioo_subset_Icc_self hs)))
    exact mul_le_mul_of_nonneg_left (hlK (g s) hmem).le hts.le
  have hlz_le : l z ≤ u := by
    dsimp only [z]
    rw [l.map_smul, smul_eq_mul, hl_int]
    calc
      A⁻¹ * ∫ s in Ioo a t, (t - s) ^ (α - 1) * l (g s)
        ≤ A⁻¹ * ∫ s in Ioo a t, (t - s) ^ (α - 1) * u :=
          mul_le_mul_of_nonneg_left hl_le (inv_nonneg.mpr hA_pos.le)
      _ = A⁻¹ * (A * u) := by rw [integral_mul_const]
      _ = u := inv_mul_cancel_left₀ hA_pos.ne' u
  exact huz.not_ge hlz_le

/-- **Singular-kernel Banach-space mean value theorem** (`C(Set.Icc a b, E)` form): for a real
Banach space `E`, `0 < α`, `a < b`, `f : C(Set.Icc a b, E)`, and `t ∈ (a, b]`, the singular-kernel
average of `Set.IccExtend hab.le f` over `(a, t)` belongs to the closed convex hull of its values
on `[a, t]`. -/
theorem singularKernel_average_mem_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b t : ℝ} (hα : 0 < α) (hab : a < b) (f : C(Set.Icc a b, E)) (ht : t ∈ Ioc a b) :
    (∫ s in Ioo a t, (t - s) ^ (α - 1))⁻¹ •
        (∫ s in Ioo a t, (t - s) ^ (α - 1) • IccExtend hab.le f s) ∈
      closure (convexHull ℝ (IccExtend hab.le f '' Icc a t)) :=
  singularKernel_average_mem_closure_convexHull_of_continuousOn hα
    ((continuous_IccExtend_iff.mpr f.continuous).continuousOn) ht

end FunctionalAnalysis

/-! ### Axiomatic and Concrete Measures of Non-Compactness in Banach Spaces -/

section MeasuresOfNoncompactness

/-- The family $\mathcal{M}_E$ of nonempty bounded subsets of a metric or normed space `E`. -/
def IsNonemptyBounded {E : Type*} [PseudoMetricSpace E] (X : Set E) : Prop :=
  X.Nonempty ∧ IsBounded X

/-- Definitional unfolding of `IsNonemptyBounded`. -/
lemma isNonemptyBounded_def {E : Type*} [PseudoMetricSpace E] (X : Set E) :
    IsNonemptyBounded X = (X.Nonempty ∧ IsBounded X) :=
  rfl

@[simp, grind =]
theorem isNonemptyBounded_iff {E : Type*} [PseudoMetricSpace E] {X : Set E} :
    IsNonemptyBounded X ↔ X.Nonempty ∧ IsBounded X :=
  Iff.rfl

/-- The family $\mathcal{N}_E$ of nonempty relatively compact subsets of a topological space `E`
(nonempty subsets whose closure is compact). -/
def IsNonemptyRelCompact {E : Type*} [TopologicalSpace E] (X : Set E) : Prop :=
  X.Nonempty ∧ IsCompact (closure X)

/-- Definitional unfolding of `IsNonemptyRelCompact`. -/
lemma isNonemptyRelCompact_def {E : Type*} [TopologicalSpace E] (X : Set E) :
    IsNonemptyRelCompact X = (X.Nonempty ∧ IsCompact (closure X)) :=
  rfl

@[simp, grind =]
theorem isNonemptyRelCompact_iff {E : Type*} [TopologicalSpace E] {X : Set E} :
    IsNonemptyRelCompact X ↔ X.Nonempty ∧ IsCompact (closure X) :=
  Iff.rfl

/-- Every nonempty relatively compact subset of a pseudometric space is nonempty and bounded. -/
theorem IsNonemptyRelCompact.isNonemptyBounded {E : Type*} [PseudoMetricSpace E] {X : Set E}
    (hX : IsNonemptyRelCompact X) : IsNonemptyBounded X :=
  ⟨hX.1, hX.2.isBounded.subset subset_closure⟩

/-- Singleton sets are nonempty and bounded. -/
theorem isNonemptyBounded_singleton {E : Type*} [PseudoMetricSpace E] (x : E) :
    IsNonemptyBounded ({x} : Set E) :=
  ⟨singleton_nonempty x, isBounded_singleton⟩

/-- Closed balls of nonnegative radius are nonempty and bounded. -/
theorem isNonemptyBounded_closedBall {E : Type*} [PseudoMetricSpace E] (x : E) {r : ℝ}
    (hr : 0 ≤ r) : IsNonemptyBounded (closedBall x r) :=
  ⟨nonempty_closedBall.mpr hr, isBounded_closedBall⟩

/-- Closure preserves `IsNonemptyBounded`. -/
theorem IsNonemptyBounded.closure {E : Type*} [PseudoMetricSpace E] {X : Set E}
    (hX : IsNonemptyBounded X) : IsNonemptyBounded (_root_.closure X) :=
  ⟨hX.1.closure, hX.2.closure⟩

/-- Convex hull preserves `IsNonemptyBounded`. -/
theorem IsNonemptyBounded.convexHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : IsNonemptyBounded X) : IsNonemptyBounded (_root_.convexHull ℝ X) :=
  ⟨hX.1.convexHull, isBounded_convexHull.mpr hX.2⟩

/-- Scalar multiplication preserves `IsNonemptyBounded`. -/
theorem IsNonemptyBounded.smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {X : Set E} (hX : IsNonemptyBounded X) : IsNonemptyBounded (c • X) := by
  refine ⟨hX.1.smul_set, ?_⟩
  have hlip : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  simpa only [Set.image_smul] using hlip.isBounded_image hX.2

/-- Minkowski addition preserves `IsNonemptyBounded`. -/
theorem IsNonemptyBounded.add {E : Type*} [SeminormedAddCommGroup E] {X Y : Set E}
    (hX : IsNonemptyBounded X) (hY : IsNonemptyBounded Y) : IsNonemptyBounded (X + Y) :=
  ⟨hX.1.add hY.1, hX.2.add hY.2⟩

/-- **Axiomatic measure of non-compactness** in a real normed space `E` (Banaś–Goebel axioms):
a nonnegative functional `μ : Set E → ℝ` on nonempty bounded subsets whose kernel is nonempty and
contained in $\mathcal{N}_E$, invariant under closure and convex hull, monotone under inclusion,
convex on convex combinations of sets, and satisfying the generalized Cantor intersection
property for chains of nonempty closed bounded sets with arbitrarily small `μ`. -/
structure IsMeasureOfNoncompactness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Set E → ℝ) : Prop where
  /-- Nonnegativity on nonempty bounded sets. -/
  nonneg : ∀ {X : Set E}, IsNonemptyBounded X → 0 ≤ μ X
  /-- Nonemptiness of the kernel `{X ∈ ℳ_E | μ X = 0}`. -/
  ker_nonempty : ∃ X : Set E, IsNonemptyBounded X ∧ μ X = 0
  /-- Every nonempty bounded set of measure zero is relatively compact. -/
  ker_subset_relCompact : ∀ {X : Set E}, IsNonemptyBounded X → μ X = 0 → IsNonemptyRelCompact X
  /-- Closure invariance on nonempty bounded sets. -/
  map_closure : ∀ {X : Set E}, IsNonemptyBounded X → μ (closure X) = μ X
  /-- Monotonicity under set inclusion on nonempty bounded sets. -/
  mono : ∀ {X Y : Set E}, IsNonemptyBounded X → IsNonemptyBounded Y → X ⊆ Y → μ X ≤ μ Y
  /-- Convex-hull invariance on nonempty bounded sets. -/
  map_convexHull : ∀ {X : Set E}, IsNonemptyBounded X → μ (convexHull ℝ X) = μ X
  /-- Convexity under Minkowski convex combinations of nonempty bounded sets. -/
  map_convex_comb :
    ∀ {X Y : Set E}, IsNonemptyBounded X → IsNonemptyBounded Y →
      ∀ {c : ℝ}, c ∈ Icc 0 1 → μ (c • X + (1 - c) • Y) ≤ c * μ X + (1 - c) * μ Y
  /-- Generalized Cantor intersection property for totally ordered families of nonempty closed
  bounded sets. -/
  cantor_sInter :
    ∀ {ℱ : Set (Set E)}, ℱ.Nonempty →
      (∀ X ∈ ℱ, IsClosed X ∧ IsNonemptyBounded X) →
      (∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ⊆ Y ∨ Y ⊆ X) →
      (∀ ε > 0, ∃ X ∈ ℱ, μ X ≤ ε) →
      (⋂₀ ℱ).Nonempty ∧ μ (⋂₀ ℱ) = 0

/-- Indexed Cantor intersection property for an axiomatic measure of non-compactness over any
nonempty index type `Λ`. -/
theorem IsMeasureOfNoncompactness.cantor_iInter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Set E → ℝ} (hμ : IsMeasureOfNoncompactness μ)
    {Λ : Type*} [Nonempty Λ] (X : Λ → Set E)
    (hX : ∀ i, IsClosed (X i) ∧ IsNonemptyBounded (X i))
    (htot : ∀ i j, X i ⊆ X j ∨ X j ⊆ X i)
    (hε : ∀ ε > 0, ∃ i, μ (X i) ≤ ε) :
    (⋂ i, X i).Nonempty ∧ μ (⋂ i, X i) = 0 ∧ IsNonemptyRelCompact (⋂ i, X i) := by
  have hs := hμ.cantor_sInter (range_nonempty X)
    (by rintro _ ⟨i, rfl⟩; exact hX i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact htot i j)
    (fun ε hε_pos ↦ by obtain ⟨i, hi⟩ := hε ε hε_pos; exact ⟨X i, mem_range_self i, hi⟩)
  rw [sInter_range] at hs
  obtain ⟨i₀⟩ := ‹Nonempty Λ›
  have hbdd : IsNonemptyBounded (⋂ i, X i) :=
    ⟨hs.1, (hX i₀).2.2.subset (iInter_subset X i₀)⟩
  exact ⟨hs.1, hs.2, hμ.ker_subset_relCompact hbdd hs.2⟩

/-- Sequential Cantor intersection property for an antitone sequence of nonempty closed bounded
sets whose measure of non-compactness tends to `0`. -/
theorem IsMeasureOfNoncompactness.cantor_iInter_nat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Set E → ℝ} (hμ : IsMeasureOfNoncompactness μ)
    (X : ℕ → Set E) (hanti : Antitone X)
    (hX : ∀ n, IsClosed (X n) ∧ IsNonemptyBounded (X n))
    (hlim : Tendsto (fun n ↦ μ (X n)) atTop (𝓝 0)) :
    (⋂ n, X n).Nonempty ∧ μ (⋂ n, X n) = 0 ∧ IsCompact (⋂ n, X n) := by
  have htot : ∀ i j, X i ⊆ X j ∨ X j ⊆ X i := fun i j ↦
    (le_total j i).imp (fun hji ↦ hanti hji) (fun hij ↦ hanti hij)
  have hε : ∀ ε > 0, ∃ n, μ (X n) ≤ ε := fun ε hε_pos ↦ by
    obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hε_pos)).exists
    exact ⟨n, hn.le⟩
  obtain ⟨hne, hzero, hrel⟩ := hμ.cantor_iInter X hX htot hε
  have hcl : IsClosed (⋂ n, X n) := isClosed_iInter fun n ↦ (hX n).1
  rw [isNonemptyRelCompact_iff, hcl.closure_eq] at hrel
  exact ⟨hne, hzero, hrel.2⟩

/-- **Sublinear measure of non-compactness**: a measure of non-compactness that is positively
homogeneous with respect to scalar multiplication (`μ (c • X) = |c| * μ X`) and subadditive under
Minkowski addition (`μ (X + Y) ≤ μ X + μ Y`). -/
structure IsSublinearMNC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Set E → ℝ) : Prop extends IsMeasureOfNoncompactness μ where
  /-- Scalar homogeneity `μ (c • X) = |c| * μ X` on nonempty bounded sets. -/
  map_smul : ∀ (c : ℝ) {X : Set E}, IsNonemptyBounded X → μ (c • X) = |c| * μ X
  /-- Minkowski subadditivity `μ (X + Y) ≤ μ X + μ Y` on nonempty bounded sets. -/
  map_add_le : ∀ {X Y : Set E}, IsNonemptyBounded X → IsNonemptyBounded Y → μ (X + Y) ≤ μ X + μ Y

/-- Every sublinear measure of non-compactness vanishes on `{0}`. -/
theorem IsSublinearMNC.map_zero_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) : μ ({0} : Set E) = 0 := by
  have h := hμ.map_smul 0 (isNonemptyBounded_singleton (0 : E))
  have hz : (0 : ℝ) • ({0} : Set E) = {0} := Set.zero_smul_set (singleton_nonempty (0 : E))
  rw [hz, abs_zero, zero_mul] at h
  exact h

/-- Finite Minkowski-sum subadditivity for a sublinear measure of non-compactness. -/
theorem IsSublinearMNC.finset_sum_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) (s : Finset ι) {A : ι → Set E}
    (hA : ∀ i ∈ s, IsNonemptyBounded (A i)) :
    IsNonemptyBounded (∑ i ∈ s, A i) ∧ μ (∑ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isNonemptyBounded_singleton 0, hμ.map_zero_singleton.le⟩
  | @insert a s ha ih =>
    have ha_bdd : IsNonemptyBounded (A a) := hA a (Finset.mem_insert_self a s)
    obtain ⟨hs_bdd, hs_le⟩ := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_bdd.add hs_bdd,
      (hμ.map_add_le ha_bdd hs_bdd).trans (add_le_add le_rfl hs_le)⟩

/-- **Singleton property** for a set functional `μ : Set E → ℝ`: every singleton `{x}` has value
`0`. -/
def HasSingletonProperty {E : Type*} (μ : Set E → ℝ) : Prop :=
  ∀ x : E, μ {x} = 0

/-- Definitional unfolding of `HasSingletonProperty`. -/
lemma hasSingletonProperty_def {E : Type*} (μ : Set E → ℝ) :
    HasSingletonProperty μ = ∀ x : E, μ {x} = 0 :=
  rfl

@[simp, grind =]
theorem hasSingletonProperty_iff {E : Type*} {μ : Set E → ℝ} :
    HasSingletonProperty μ ↔ ∀ x : E, μ {x} = 0 :=
  Iff.rfl

/-- Translation invariance of a sublinear measure of non-compactness satisfying the singleton
property. -/
theorem IsSublinearMNC.map_singleton_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) (hsing : HasSingletonProperty μ)
    (x : E) {X : Set E} (hX : IsNonemptyBounded X) :
    μ ({x} + X) = μ X := by
  refine le_antisymm ?_ ?_
  · simpa only [hsing x, zero_add] using hμ.map_add_le (isNonemptyBounded_singleton x) hX
  · have hsub : X = {-x} + ({x} + X) := by
      ext y
      simp only [Set.mem_add, mem_singleton_iff, exists_eq_left]
      exact ⟨fun hy ↦ ⟨x + y, ⟨y, hy, rfl⟩, neg_add_cancel_left x y⟩,
        fun ⟨z, ⟨w, hw, hwz⟩, hyz⟩ ↦ by subst hyz; subst hwz; simpa using hw⟩
    have hle := hμ.map_add_le (isNonemptyBounded_singleton (-x))
      ((isNonemptyBounded_singleton x).add hX)
    rw [← hsub, hsing (-x), zero_add] at hle
    exact hle

/-! #### Norm-Supremum Measure of Non-Compactness -/

/-- The norm-supremum functional $\mu(X) = \sup_{x \in X} \|x\|_E$, which forms a sublinear
measure of non-compactness whose kernel consists solely of `{{0}}`. -/
noncomputable def supNormMNC {E : Type*} [NormedAddCommGroup E] (X : Set E) : ℝ :=
  sSup (norm '' X)

/-- Definitional unfolding of `supNormMNC`. -/
lemma supNormMNC_def {E : Type*} [NormedAddCommGroup E] (X : Set E) :
    supNormMNC X = sSup (norm '' X) :=
  rfl

private lemma bddAbove_norm_image {E : Type*} [NormedAddCommGroup E] {X : Set E}
    (hX : IsBounded X) : BddAbove (norm '' X) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hX
  exact ⟨R, by rintro _ ⟨x, hx, rfl⟩; exact hR x hx⟩

/-- Every element of a bounded set has norm at most `supNormMNC X`. -/
theorem norm_le_supNormMNC {E : Type*} [NormedAddCommGroup E] {X : Set E} (hX : IsBounded X)
    {x : E} (hx : x ∈ X) : ‖x‖ ≤ supNormMNC X :=
  le_csSup (bddAbove_norm_image hX) (mem_image_of_mem norm hx)

/-- Upper bound criterion for `supNormMNC` on nonempty sets. -/
theorem supNormMNC_le {E : Type*} [NormedAddCommGroup E] {X : Set E} (hX : X.Nonempty) {C : ℝ}
    (hC : ∀ x ∈ X, ‖x‖ ≤ C) : supNormMNC X ≤ C :=
  csSup_le (hX.image norm) (by rintro _ ⟨x, hx, rfl⟩; exact hC x hx)

/-- Nonnegativity of `supNormMNC`. -/
theorem supNormMNC_nonneg {E : Type*} [NormedAddCommGroup E] (X : Set E) : 0 ≤ supNormMNC X :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)

@[simp, grind =]
theorem supNormMNC_singleton {E : Type*} [NormedAddCommGroup E] (x : E) :
    supNormMNC ({x} : Set E) = ‖x‖ := by
  simp [supNormMNC]

/-- For a nonempty bounded set `X`, `supNormMNC X = 0` if and only if `X = {0}`. -/
theorem supNormMNC_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {X : Set E}
    (hX : IsNonemptyBounded X) : supNormMNC X = 0 ↔ X = {0} := by
  constructor
  · intro h0
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · exact mem_singleton_iff.mpr (norm_le_zero_iff.mp ((norm_le_supNormMNC hX.2 hx).trans_eq h0))
    · obtain ⟨x₀, hx₀⟩ := hX.1
      have hx₀0 : x₀ = 0 :=
        norm_le_zero_iff.mp ((norm_le_supNormMNC hX.2 hx₀).trans_eq h0)
      rwa [singleton_subset_iff, ← hx₀0]
  · rintro rfl
    simp

/-- `supNormMNC` is a sublinear measure of non-compactness on every real normed space. -/
theorem isSublinearMNC_supNormMNC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSublinearMNC (supNormMNC (E := E)) where
  nonneg _ := supNormMNC_nonneg _
  ker_nonempty := ⟨{0}, isNonemptyBounded_singleton 0, by simp⟩
  ker_subset_relCompact {X} hX h0 := by
    rw [(supNormMNC_eq_zero_iff hX).mp h0]
    exact ⟨singleton_nonempty 0, by simpa only [closure_singleton] using isCompact_singleton⟩
  map_closure {X} hX := by
    refine le_antisymm ?_
      (csSup_le_csSup (bddAbove_norm_image hX.2.closure) (hX.1.image norm)
        (image_mono subset_closure))
    refine supNormMNC_le hX.1.closure fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyX, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    rw [dist_eq_norm] at hxy
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      simpa only [add_sub_cancel] using norm_add_le y (x - y)
    exact htri.trans (add_le_add (norm_le_supNormMNC hX.2 hyX) hxy.le)
  mono {X Y} hX hY hXY :=
    csSup_le_csSup (bddAbove_norm_image hY.2) (hX.1.image norm) (image_mono hXY)
  map_convexHull {X} hX := by
    refine le_antisymm ?_
      (csSup_le_csSup (bddAbove_norm_image hX.convexHull.2) (hX.1.image norm)
        (image_mono (subset_convexHull ℝ X)))
    have hsub : convexHull ℝ X ⊆ closedBall (0 : E) (supNormMNC X) :=
      convexHull_min
        (fun x hx ↦ mem_closedBall_zero_iff.mpr (norm_le_supNormMNC hX.2 hx))
        (convex_closedBall 0 _)
    exact supNormMNC_le hX.convexHull.1 fun x hx ↦ mem_closedBall_zero_iff.mp (hsub hx)
  map_convex_comb {X Y} hX hY {c} hc := by
    refine supNormMNC_le ((hX.smul c).add (hY.smul (1 - c))).1 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    calc
      ‖c • x + (1 - c) • y‖ ≤ ‖c • x‖ + ‖(1 - c) • y‖ := norm_add_le _ _
      _ = c * ‖x‖ + (1 - c) * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr hc.2)]
      _ ≤ c * supNormMNC X + (1 - c) * supNormMNC Y :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_le_supNormMNC hX.2 hx) hc.1)
          (mul_le_mul_of_nonneg_left (norm_le_supNormMNC hY.2 hy) (sub_nonneg.mpr hc.2))
  cantor_sInter {ℱ} _ hℱ htot hε := by
    have h0_mem : (0 : E) ∈ ⋂₀ ℱ := by
      rw [mem_sInter]
      intro X hXℱ
      rw [← (hℱ X hXℱ).1.closure_eq, Metric.mem_closure_iff]
      intro ε hε_pos
      obtain ⟨Y, hYℱ, hYε⟩ := hε (ε / 2) (half_pos hε_pos)
      rcases htot X hXℱ Y hYℱ with hXY | hYX
      · obtain ⟨x, hxX⟩ := (hℱ X hXℱ).2.1
        exact ⟨x, hxX, by
          rw [dist_zero_left]
          exact ((norm_le_supNormMNC (hℱ Y hYℱ).2.2 (hXY hxX)).trans hYε).trans_lt (by linarith)⟩
      · obtain ⟨y, hyY⟩ := (hℱ Y hYℱ).2.1
        exact ⟨y, hYX hyY, by
          rw [dist_zero_left]
          exact ((norm_le_supNormMNC (hℱ Y hYℱ).2.2 hyY).trans hYε).trans_lt (by linarith)⟩
    refine ⟨⟨0, h0_mem⟩, le_antisymm ?_ (supNormMNC_nonneg _)⟩
    refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
    rw [zero_add]
    obtain ⟨Y, hYℱ, hYε⟩ := hε ε hε_pos
    exact (supNormMNC_le ⟨0, h0_mem⟩ fun x hx ↦
      norm_le_supNormMNC (hℱ Y hYℱ).2.2 (hx Y hYℱ)).trans hYε
  map_smul c {X} hX := by
    refine le_antisymm ?_ ?_
    · refine supNormMNC_le (hX.smul c).1 ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_supNormMNC hX.2 hx) (abs_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp [supNormMNC_nonneg]
      · have hc_pos : 0 < |c| := abs_pos.mpr hc
        have hle : supNormMNC X ≤ |c|⁻¹ * supNormMNC (c • X) := by
          refine supNormMNC_le hX.1 fun x hx ↦ ?_
          have hx_c : |c| * ‖x‖ ≤ supNormMNC (c • X) := by
            simpa only [norm_smul, Real.norm_eq_abs] using
              norm_le_supNormMNC (hX.smul c).2 ⟨x, hx, rfl⟩
          exact (le_inv_mul_iff₀ hc_pos).mpr hx_c
        calc
          |c| * supNormMNC X ≤ |c| * (|c|⁻¹ * supNormMNC (c • X)) :=
            mul_le_mul_of_nonneg_left hle hc_pos.le
          _ = supNormMNC (c • X) := mul_inv_cancel_left₀ hc_pos.ne' _
  map_add_le {X Y} hX hY := by
    refine supNormMNC_le (hX.add hY).1 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (norm_add_le x y).trans
      (add_le_add (norm_le_supNormMNC hX.2 hx) (norm_le_supNormMNC hY.2 hy))

/-- On any nontrivial normed space, `supNormMNC` fails the singleton property. -/
theorem not_hasSingletonProperty_supNormMNC {E : Type*} [NormedAddCommGroup E] [Nontrivial E] :
    ¬ HasSingletonProperty (supNormMNC (E := E)) := by
  intro hsing
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h0 : ‖x‖ = 0 := by simpa only [supNormMNC_singleton] using hsing x
  exact hx (norm_eq_zero.mp h0)

/-! #### Hausdorff Measure of Non-Compactness -/

/-- In a complete metric or Banach space, a nonempty bounded set has Hausdorff measure of
non-compactness `0` if and only if it belongs to $\mathcal{N}_E$. -/
theorem hausdorffNoncompactness_eq_zero_iff_relCompact {E : Type*} [PseudoMetricSpace E]
    [CompleteSpace E] {X : Set E} (hX : IsNonemptyBounded X) :
    hausdorffNoncompactness X = 0 ↔ IsNonemptyRelCompact X := by
  rw [hausdorffNoncompactness_eq_zero_iff_isCompact_closure hX.2, isNonemptyRelCompact_iff]
  exact ⟨fun h ↦ ⟨hX.1, h⟩, And.right⟩

/-- The Hausdorff measure of non-compactness satisfies the singleton property on every
pseudometric space. -/
theorem hasSingletonProperty_hausdorffNoncompactness {E : Type*} [PseudoMetricSpace E] :
    HasSingletonProperty (hausdorffNoncompactness (X := E)) :=
  hausdorffNoncompactness_singleton

private lemma cantor_sInter_of_compact_member {E : Type*} [TopologicalSpace E] [T2Space E]
    {ℱ : Set (Set E)} (hℱ : ∀ X ∈ ℱ, IsClosed X ∧ X.Nonempty)
    (htot : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ⊆ Y ∨ Y ⊆ X)
    {A : Set E} (hAℱ : A ∈ ℱ) (hA_comp : IsCompact A) :
    (⋂₀ ℱ).Nonempty := by
  let _ : Nonempty ℱ := ⟨⟨A, hAℱ⟩⟩
  let t : ℱ → Set E := fun X ↦ A ∩ X.1
  have htd : Directed (· ⊇ ·) t := fun X Y ↦ by
    rcases htot X.1 X.2 Y.1 Y.2 with hXY | hYX
    · refine ⟨X, fun z hz ↦ hz, fun z hz ↦ ⟨hz.1, hXY hz.2⟩⟩
    · refine ⟨Y, fun z hz ↦ ⟨hz.1, hYX hz.2⟩, fun z hz ↦ hz⟩
  have htn : ∀ X : ℱ, (t X).Nonempty := fun X ↦ by
    change (A ∩ X.1).Nonempty
    rcases htot A hAℱ X.1 X.2 with hAX | hXA
    · rw [inter_eq_left.mpr hAX]; exact (hℱ A hAℱ).2
    · rw [inter_eq_right.mpr hXA]; exact (hℱ X.1 X.2).2
  have htcl : ∀ X : ℱ, IsClosed (t X) := fun X ↦
    hA_comp.isClosed.inter (hℱ X.1 X.2).1
  have htc : ∀ X : ℱ, IsCompact (t X) := fun X ↦
    hA_comp.of_isClosed_subset (htcl X) inter_subset_left
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  exact ⟨z, mem_sInter.mpr fun X hX ↦ (mem_iInter.mp hz ⟨X, hX⟩).2⟩

private lemma exists_antitone_chain_sInter_eq {E : Type*}
    {ℱ : Set (Set E)} {μ : Set E → ℝ}
    (hpos : ∀ X ∈ ℱ, 0 < μ X)
    (hmono : ∀ {X Y : Set E}, X ∈ ℱ → Y ∈ ℱ → X ⊆ Y → μ X ≤ μ Y)
    (htot : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ⊆ Y ∨ Y ⊆ X)
    (hε : ∀ ε > 0, ∃ X ∈ ℱ, μ X ≤ ε) :
    ∃ A : ℕ → Set E, (∀ n, A n ∈ ℱ) ∧ Antitone A ∧
      (∀ n, μ (A n) ≤ 1 / ((n : ℝ) + 1)) ∧ ⋂₀ ℱ = ⋂ n, A n := by
  obtain ⟨A0, hA0_mem, hA0_le⟩ := hε 1 one_pos
  have hstep : ∀ (B : {X : Set E // X ∈ ℱ}) (k : ℕ),
      ∃ C : {X : Set E // X ∈ ℱ}, C.1 ⊆ B.1 ∧ μ C.1 ≤ 1 / ((k : ℝ) + 1) := fun B k ↦ by
    have hB_pos : 0 < μ B.1 := hpos B.1 B.2
    have hmin_pos : 0 < min (μ B.1 / 2) (1 / ((k : ℝ) + 1)) :=
      lt_min (half_pos hB_pos) Nat.one_div_pos_of_nat
    obtain ⟨C, hC_mem, hC_le⟩ := hε _ hmin_pos
    refine ⟨⟨C, hC_mem⟩, ?_, hC_le.trans (min_le_right _ _)⟩
    rcases htot C hC_mem B.1 B.2 with hCB | hBC
    · exact hCB
    · linarith [hmono B.2 hC_mem hBC, hC_le.trans (min_le_left _ _)]
  choose nxt hnxt_sub hnxt_le using hstep
  let seq : ℕ → {X : Set E // X ∈ ℱ} :=
    Nat.rec ⟨A0, hA0_mem⟩ fun k B ↦ nxt B (k + 1)
  have hseq_le : ∀ n : ℕ, μ (seq n).1 ≤ 1 / ((n : ℝ) + 1) := by
    rintro (_ | k)
    · simpa [seq] using hA0_le
    · exact hnxt_le (seq k) (k + 1)
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2,
    antitone_nat_of_succ_le (fun k ↦ hnxt_sub (seq k) (k + 1)), hseq_le, ?_⟩
  refine Subset.antisymm (subset_iInter fun n ↦ sInter_subset_of_mem (seq n).2) ?_
  intro z hz
  rw [mem_sInter]
  intro X hXℱ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hpos X hXℱ)
  have hsub : (seq k).1 ⊆ X := by
    rcases htot (seq k).1 (seq k).2 X hXℱ with h1 | h2
    · exact h1
    · linarith [hmono hXℱ (seq k).2 h2, hseq_le k]
  exact hsub (mem_iInter.mp hz k)

/-- On any real Banach space `E`, the Hausdorff measure of non-compactness
`Metric.hausdorffNoncompactness` is a sublinear measure of non-compactness. -/
theorem isSublinearMNC_hausdorffNoncompactness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    IsSublinearMNC (hausdorffNoncompactness (X := E)) where
  nonneg _ := hausdorffNoncompactness_nonneg _
  ker_nonempty := ⟨{0}, isNonemptyBounded_singleton 0, hausdorffNoncompactness_singleton 0⟩
  ker_subset_relCompact {X} hX h0 := (hausdorffNoncompactness_eq_zero_iff_relCompact hX).mp h0
  map_closure {X} hX := hausdorffNoncompactness_closure hX.2
  mono {X Y} _ hY hXY := hausdorffNoncompactness_mono hXY hY.2
  map_convexHull {X} hX := hausdorffNoncompactness_convexHull hX.2
  map_convex_comb {X Y} hX hY {c} hc := by
    calc
      hausdorffNoncompactness (c • X + (1 - c) • Y)
        ≤ hausdorffNoncompactness (c • X) + hausdorffNoncompactness ((1 - c) • Y) :=
          hausdorffNoncompactness_add_le (hX.smul c).2 (hY.smul (1 - c)).2
      _ = c * hausdorffNoncompactness X + (1 - c) * hausdorffNoncompactness Y := by
        rw [hausdorffNoncompactness_smul c hX.2, hausdorffNoncompactness_smul (1 - c) hY.2,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc.1,
          abs_of_nonneg (sub_nonneg.mpr hc.2)]
  cantor_sInter {ℱ} _ hℱ htot hε := by
    have hzero : hausdorffNoncompactness (⋂₀ ℱ) = 0 := by
      refine le_antisymm ?_ (hausdorffNoncompactness_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
      rw [zero_add]
      obtain ⟨Y, hYℱ, hYε⟩ := hε ε hε_pos
      exact (hausdorffNoncompactness_mono (sInter_subset_of_mem hYℱ) (hℱ Y hYℱ).2.2).trans hYε
    refine ⟨?_, hzero⟩
    by_cases hex0 : ∃ A ∈ ℱ, hausdorffNoncompactness A = 0
    · obtain ⟨A, hAℱ, hA0⟩ := hex0
      have hA_comp : IsCompact A := by
        have hrel := (hausdorffNoncompactness_eq_zero_iff_isCompact_closure (hℱ A hAℱ).2.2).mp hA0
        rwa [(hℱ A hAℱ).1.closure_eq] at hrel
      exact cantor_sInter_of_compact_member
        (fun X hX ↦ ⟨(hℱ X hX).1, (hℱ X hX).2.1⟩) htot hAℱ hA_comp
    · push Not at hex0
      have hpos : ∀ X ∈ ℱ, 0 < hausdorffNoncompactness X := fun X hX ↦
        lt_of_le_of_ne (hausdorffNoncompactness_nonneg X) (Ne.symm (hex0 X hX))
      obtain ⟨A, hAℱ, hanti, hA_le, hsInter_eq⟩ := exists_antitone_chain_sInter_eq hpos
        (fun hX hY hXY ↦ hausdorffNoncompactness_mono hXY (hℱ _ hY).2.2) htot hε
      choose x hxA using fun n : ℕ ↦ (hℱ (A n) (hAℱ n)).2.1
      have hxbdd : IsBounded (range x) :=
        (hℱ (A 0) (hAℱ 0)).2.2.subset <|
          range_subset_iff.mpr fun n ↦ hanti (Nat.zero_le n) (hxA n)
      have hx_chi : hausdorffNoncompactness (range x) = 0 := by
        refine le_antisymm ?_ (hausdorffNoncompactness_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
        rw [zero_add]
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε_pos
        let headSet : Set E := x '' (Finset.range k : Set ℕ)
        let tailSet : Set E := range fun m : ℕ ↦ x (k + m)
        have hhead_fin : headSet.Finite := (Finset.finite_toSet _).image x
        have hhead_chi := hausdorffNoncompactness_eq_zero_of_totallyBounded hhead_fin.totallyBounded
        have htail_sub : tailSet ⊆ A k := by
          rintro _ ⟨m, rfl⟩; exact hanti (Nat.le_add_right k m) (hxA (k + m))
        have hunion : range x = headSet ∪ tailSet := by
          ext y
          simp only [mem_range, headSet, tailSet, mem_union, mem_image, Finset.mem_coe,
            Finset.mem_range]
          exact ⟨fun ⟨n, hn⟩ ↦ (lt_or_ge n k).imp (fun hnk ↦ ⟨n, hnk, hn⟩)
            (fun hkn ↦ ⟨n - k, by rw [Nat.add_sub_of_le hkn, hn]⟩),
            fun h ↦ h.elim (fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩) (fun ⟨m, hm⟩ ↦ ⟨k + m, hm⟩)⟩
        rw [hunion, hausdorffNoncompactness_union hhead_fin.isBounded
          ((hℱ (A k) (hAℱ k)).2.2.subset htail_sub), hhead_chi]
        exact max_le hε_pos.le
          (((hausdorffNoncompactness_mono htail_sub (hℱ (A k) (hAℱ k)).2.2).trans
            (hA_le k)).trans hk.le)
      have hx_comp := (hausdorffNoncompactness_eq_zero_iff_isCompact_closure hxbdd).mp hx_chi
      obtain ⟨z, -, φ, hφ, hlim⟩ :=
        hx_comp.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
      rw [hsInter_eq]
      refine ⟨z, mem_iInter.mpr fun n ↦ (hℱ (A n) (hAℱ n)).1.mem_of_tendsto hlim ?_⟩
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n] with m hm
      exact hanti hm (hxA (φ m))
  map_smul c {X} hX := by
    simpa only [Real.norm_eq_abs] using hausdorffNoncompactness_smul c hX.2
  map_add_le {X Y} hX hY := hausdorffNoncompactness_add_le hX.2 hY.2

/-- **Hausdorff measure of non-compactness in `c₀ = C₀(ℕ, ℝ)`**: for every nonempty bounded subset
`X` of `C₀(ℕ, ℝ)`, the coordinate-tail suprema `sup_{x ∈ X} sup_{l ≥ k} |x l|` converge to
`Metric.hausdorffNoncompactness X` as `k → ∞`. -/
theorem tendsto_tailSup_hausdorffNoncompactness {X : Set C₀(ℕ, ℝ)} (hX : IsNonemptyBounded X) :
    Tendsto (fun k : ℕ ↦ ⨆ x : X, ⨆ l : {l : ℕ // k ≤ l}, |(x : C₀(ℕ, ℝ)) l|)
      atTop (𝓝 (hausdorffNoncompactness X)) := by
  have hlim := ZeroAtInftyContinuousMap.tendsto_projRemainderSup_hausdorffNoncompactness hX.2
  refine hlim.congr fun k ↦ ?_
  let b := (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).toSchauderBasis
  have hnorm : ∀ x : C₀(ℕ, ℝ),
      ‖x - b.proj k x‖ = ⨆ l : {l : ℕ // k ≤ l}, |x l| := fun x ↦ by
    have hbdd : BddAbove (range fun l : {l : ℕ // k ≤ l} ↦ |x l|) :=
      ⟨‖x‖, by rintro _ ⟨l, rfl⟩; simpa only [Real.norm_eq_abs] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm x l.1⟩
    have happly : ∀ l : ℕ, (x - b.proj k x) l = if k ≤ l then x l else 0 := fun l ↦ by
      rw [FunLike.coe_sub, Pi.sub_apply, UnconditionalSchauderBasis.toSchauderBasis_proj,
        ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply]
      simp only [Finset.mem_range]
      split_ifs with h1 h2 <;> first | omega | exact sub_self (x l) | exact sub_zero (x l)
    refine le_antisymm ?_ ?_
    · have hnn : 0 ≤ ⨆ l : {l : ℕ // k ≤ l}, |x l| :=
        (abs_nonneg (x k)).trans (le_ciSup hbdd ⟨k, le_rfl⟩)
      refine (ZeroAtInftyContinuousMap.norm_le hnn).mpr fun l ↦ ?_
      rw [Real.norm_eq_abs, happly l]
      split_ifs with hkl
      · exact le_ciSup hbdd ⟨l, hkl⟩
      · simpa only [abs_zero] using hnn
    · refine ciSup_le fun l ↦ ?_
      have hval : |x l.1| = ‖(x - b.proj k x) l.1‖ := by
        rw [Real.norm_eq_abs, happly l.1]
        have hl : k ≤ l.1 := l.2
        split_ifs
        rfl
      exact hval.trans_le (ZeroAtInftyContinuousMap.norm_coe_le_norm (x - b.proj k x) l.1)
  rw [NormedSpace.projRemainderSup_def, iSup]
  congr 1; ext r
  simp only [mem_image, mem_range, Subtype.exists, exists_prop]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, (hnorm x).symm.trans hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, (hnorm x).trans hr⟩⟩

end MeasuresOfNoncompactness

end Papers.arxiv_2511_01944
