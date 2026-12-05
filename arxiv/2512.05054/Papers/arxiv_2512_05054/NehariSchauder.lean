module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Hybrid
   Nehari-Schauder type fixed point results and applications", arXiv:2512.05054,
   https://arxiv.org/abs/2512.05054. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.ConeDegree
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Papers.arxiv_2512_05054.FixedPointIndex

/-!
# Hybrid Nehari--Schauder and Nehari--Schaefer Fixed-Point Theorems (Part I: Nehari--Schauder)

This module formalizes Section 2.1 of *Hybrid Nehari-Schauder type fixed point results and
applications* (`arXiv:2512.05054`): non-degenerate cones, product and projection helpers for
completely continuous operators (`FixedPoint.IsCompletelyContinuousOn`), the scaling-zero
property of the comparison functional $\mathcal{F}$, radial Nehari scaling factors $s(u, v)$,
continuity and boundary characterization of the open Nehari set $U$, and the hybrid
Nehari--Schauder fixed-point theorem (`exists_fixedPoint_nehariSchauder`) proved directly via the
fixed-point index (`convexFixedPointIndex`) on $K_1 \times D$ using homotopy invariance and
normalization. All results hold over arbitrary real normed spaces (`NormedAddCommGroup` and
`NormedSpace ℝ`), generalizing real Banach spaces without requiring completeness.

## Main declarations

- `IsNondegenerateCone`, `coneUnitSphere`, `HasScalingZeroProperty`: cones, cone unit sphere
  $S_K^1$, and scaling-zero functional property.
- `isCompletelyContinuousOn_prodMk`, `isCompletelyContinuousOn_fst`,
  `isCompletelyContinuousOn_snd`: product and projection helpers for
  `FixedPoint.IsCompletelyContinuousOn`.
- `HasUniqueNehariScale`, `nehariScale`, `HasSphereScaleBounds`, `nehariScale_smul`,
  `continuousOn_nehariScale`, `continuous_nehariScale`: Nehari scaling factor $s(u, v)$, positive
  homogeneity, and continuity on $(K_1 \setminus \{0\}) \times D$.
- `nehariBoundary`, `nehariOpenSet`, `nehariBoundary_eq_zero_locus`,
  `mem_nehariOpenSet_iff_nehariScale_gt_one`, `tendsto_nehariScale_atTop_of_tendsto_zero`,
  `isOpen_nehariOpenSet`, `isBounded_nehariBoundary`, `isBounded_nehariOpenSet`,
  `closure_nehariOpenSet_sdiff_eq_nehariBoundary`, `frontier_nehariOpenSet_eq_nehariBoundary`:
  topology and boundary of $U$ and $U_b$.
- `exists_fixedPoint_nehariSchauder`, `exists_fixedPoint_nehariSchauder_of_components`,
  `exists_fixedPoint_nehariBoundary_nehariSchauder`: the hybrid Nehari--Schauder fixed-point
  theorem (via `convexFixedPointIndex`) and boundary localization.

## Source correspondence

Corresponds to Section 2.1 (`\subsection{Nehari-Schauder fixed point theorem}`) of
`bjourdoc.tex`:
- Standing cone, operator, functional `\eqref{proprietate F}`, `(h1)`, `(h2)`:
  `IsNondegenerateCone`, `FixedPoint.IsCompletelyContinuousOn` (with
  `isCompletelyContinuousOn_prodMk`, `isCompletelyContinuousOn_fst`,
  `isCompletelyContinuousOn_snd`), `HasScalingZeroProperty`, `HasUniqueNehariScale`, `nehariScale`,
  `HasSphereScaleBounds`.
- First Proposition (`\eqref{prop_s_homogeneity}` and continuity of $s$):
  `nehariScale_smul`, `continuousOn_nehariScale`, `continuous_nehariScale`.
- Definitions of $U_b$, $U$, and `Remark \ref{remarca_echivalenta_cu_nehari}`:
  `nehariBoundary`, `nehariOpenSet`, `nehariBoundary_eq_zero_locus`.
- `Proposition \ref{lema_conv_zero}`:
  `tendsto_nehariScale_atTop_of_tendsto_zero`, `tendsto_nehariScale_atTop_of_tendsto_prod_zero`.
- `Lemma \ref{U open}`:
  `isOpen_nehariOpenSet`, `isBounded_nehariBoundary`, `isBounded_nehariOpenSet`.
- Boundary `Remark` ($\partial U = U_b$ relative to $K_1 \times D$):
  `closure_nehariOpenSet_sdiff_eq_nehariBoundary`, `frontier_nehariOpenSet_eq_nehariBoundary`.
- `Theorem \ref{thm principala}`: `exists_fixedPoint_nehariSchauder` (direct
  `convexFixedPointIndex` proof via homotopy invariance and normalization) and
  `exists_fixedPoint_nehariBoundary_nehariSchauder`. (The source theorem refers to
  `(h1)-(h3)` for conditions `(h1)-(h2)`.)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05054

open Bornology Filter Metric Set Topology

/-! ### Section 2.1: Nehari--Schauder fixed-point theorem -/

section CorePredicates

/-- A subset $K \subseteq X$ of a real normed space is a *non-degenerate cone* if it is closed,
convex, closed under nonnegative scalar multiplication, and contains at least one nonzero vector. -/
def IsNondegenerateCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) ∧
    (K \ {(0 : X)}).Nonempty

/-- Definitional equality expanding `IsNondegenerateCone`. -/
lemma isNondegenerateCone_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) :
    IsNondegenerateCone K =
      (IsClosed K ∧ Convex ℝ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) ∧
        (K \ {(0 : X)}).Nonempty) := rfl

/-- Equivalence characterizing `IsNondegenerateCone`. -/
@[simp, grind =]
lemma isNondegenerateCone_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} :
    IsNondegenerateCone K ↔
      IsClosed K ∧ Convex ℝ K ∧ (∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) ∧
        (K \ {(0 : X)}).Nonempty := Iff.rfl

namespace IsNondegenerateCone

/-- A non-degenerate cone is closed. -/
lemma isClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsNondegenerateCone K) : IsClosed K := hK.1

/-- A non-degenerate cone is convex over $\mathbb{R}$. -/
lemma convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsNondegenerateCone K) : Convex ℝ K := hK.2.1

/-- A non-degenerate cone is invariant under nonnegative scalar multiplication. -/
lemma smul_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsNondegenerateCone K) {c : ℝ} (hc : 0 ≤ c) {u : X} (hu : u ∈ K) :
    c • u ∈ K := hK.2.2.1 c hc u hu

/-- A non-degenerate cone contains at least one nonzero vector. -/
lemma nonempty_sdiff_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsNondegenerateCone K) : (K \ {(0 : X)}).Nonempty := hK.2.2.2

/-- A non-degenerate cone is nonempty. -/
lemma nonempty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsNondegenerateCone K) : K.Nonempty :=
  let ⟨u, hu, _⟩ := hK.nonempty_sdiff_zero; ⟨u, hu⟩

/-- Every non-degenerate cone contains the origin. -/
lemma zero_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsNondegenerateCone K) : (0 : X) ∈ K := by
  obtain ⟨u, hu, _⟩ := hK.nonempty_sdiff_zero
  simpa only [zero_smul] using hK.smul_mem le_rfl hu

/-- A non-degenerate cone is closed under addition. -/
lemma add_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsNondegenerateCone K) {u v : X} (hu : u ∈ K) (hv : v ∈ K) : u + v ∈ K := by
  have hmid : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ K :=
    hK.convex hu hv (by positivity) (by positivity) (by ring)
  have hsc := hK.smul_mem (by norm_num : (0 : ℝ) ≤ 2) hmid
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at hsc

end IsNondegenerateCone

/-- The unit sphere slice $S_K^1 = \{u \in K : \|u\| = 1\}$ of a cone $K$ in a real normed
space. -/
def coneUnitSphere {X : Type*} [NormedAddCommGroup X] (K : Set X) : Set X :=
  {u : X | u ∈ K ∧ ‖u‖ = 1}

/-- Definitional equality expanding `coneUnitSphere`. -/
lemma coneUnitSphere_def {X : Type*} [NormedAddCommGroup X] (K : Set X) :
    coneUnitSphere K = {u : X | u ∈ K ∧ ‖u‖ = 1} := rfl

/-- Membership characterization for `coneUnitSphere`. -/
@[simp, grind =]
lemma mem_coneUnitSphere_iff {X : Type*} [NormedAddCommGroup X] {K : Set X} {u : X} :
    u ∈ coneUnitSphere K ↔ u ∈ K ∧ ‖u‖ = 1 := Iff.rfl

/-- Every non-degenerate cone has a nonempty unit sphere slice $S_K^1$. -/
lemma IsNondegenerateCone.nonempty_coneUnitSphere {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set X} (hK : IsNondegenerateCone K) :
    (coneUnitSphere K).Nonempty := by
  obtain ⟨u, hu, hu0⟩ := hK.nonempty_sdiff_zero
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  refine ⟨‖u‖⁻¹ • u, hK.smul_mem (inv_nonneg.mpr hpos.le) hu, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Scaling-zero property of a functional $\mathcal{F} : X \times X \to \mathbb{R}$ on a cone
$K$: for every $u \in K \setminus \{0\}$ and $\lambda > 0$,
$\mathcal{F}(\lambda u, u) = 0 \iff \lambda = 1$. -/
def HasScalingZeroProperty {X : Type*} [Zero X] [SMul ℝ X] (K : Set X)
    (F : X × X → ℝ) : Prop :=
  ∀ u ∈ K, u ≠ (0 : X) → ∀ lam : ℝ, 0 < lam → (F (lam • u, u) = 0 ↔ lam = 1)

/-- Definitional equality expanding `HasScalingZeroProperty`. -/
lemma hasScalingZeroProperty_def {X : Type*} [Zero X] [SMul ℝ X] (K : Set X)
    (F : X × X → ℝ) :
    HasScalingZeroProperty K F =
      (∀ u ∈ K, u ≠ (0 : X) → ∀ lam : ℝ, 0 < lam → (F (lam • u, u) = 0 ↔ lam = 1)) := rfl

/-- Equivalence characterizing `HasScalingZeroProperty`. -/
@[simp, grind =]
lemma hasScalingZeroProperty_iff {X : Type*} [Zero X] [SMul ℝ X] {K : Set X}
    {F : X × X → ℝ} :
    HasScalingZeroProperty K F ↔
      ∀ u ∈ K, u ≠ (0 : X) → ∀ lam : ℝ, 0 < lam → (F (lam • u, u) = 0 ↔ lam = 1) := Iff.rfl

/-- Under `HasScalingZeroProperty`, $\mathcal{F}(u, u) = 0$ for every $u \in K \setminus \{0\}$. -/
lemma HasScalingZeroProperty.apply_self {X : Type*} [Zero X] [MulAction ℝ X] {K : Set X}
    {F : X × X → ℝ} (hF : HasScalingZeroProperty K F) {u : X} (hu : u ∈ K) (hu0 : u ≠ 0) :
    F (u, u) = 0 := by
  have h1 := (hF u hu hu0 1 one_pos).mpr rfl
  rwa [one_smul] at h1

/-- Pairing two completely continuous maps on a common domain yields a completely continuous map
into the product. -/
lemma isCompletelyContinuousOn_prodMk {E F₁ F₂ : Type*} [TopologicalSpace E] [Bornology E]
    [TopologicalSpace F₁] [TopologicalSpace F₂] {T₁ : E → F₁} {T₂ : E → F₂} {S : Set E}
    (hT₁ : FixedPoint.IsCompletelyContinuousOn T₁ S)
    (hT₂ : FixedPoint.IsCompletelyContinuousOn T₂ S) :
    FixedPoint.IsCompletelyContinuousOn (fun x ↦ (T₁ x, T₂ x)) S := by
  refine FixedPoint.isCompletelyContinuousOn_iff.mpr
    ⟨hT₁.continuousOn.prodMk hT₂.continuousOn, fun B hBS hB ↦ ?_⟩
  have hprod_comp : IsCompact (closure (T₁ '' B) ×ˢ closure (T₂ '' B)) :=
    (hT₁.isCompact_closure_image hBS hB).prod (hT₂.isCompact_closure_image hBS hB)
  refine hprod_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩
  · exact isClosed_closure.prod isClosed_closure

/-- First projection of a completely continuous product map is completely continuous. -/
lemma isCompletelyContinuousOn_fst {E F₁ F₂ : Type*} [TopologicalSpace E] [Bornology E]
    [TopologicalSpace F₁] [T2Space F₁] [TopologicalSpace F₂] {T₁ : E → F₁} {T₂ : E → F₂}
    {S : Set E} (hT : FixedPoint.IsCompletelyContinuousOn (fun x ↦ (T₁ x, T₂ x)) S) :
    FixedPoint.IsCompletelyContinuousOn T₁ S := by
  refine FixedPoint.isCompletelyContinuousOn_iff.mpr
    ⟨continuous_fst.comp_continuousOn hT.continuousOn, fun B hBS hB ↦ ?_⟩
  have himg_comp : IsCompact (Prod.fst '' closure ((fun x ↦ (T₁ x, T₂ x)) '' B)) :=
    (hT.isCompact_closure_image hBS hB).image continuous_fst
  refine himg_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg_comp.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(T₁ x, T₂ x), subset_closure ⟨x, hx, rfl⟩, rfl⟩

/-- Second projection of a completely continuous product map is completely continuous. -/
lemma isCompletelyContinuousOn_snd {E F₁ F₂ : Type*} [TopologicalSpace E] [Bornology E]
    [TopologicalSpace F₁] [TopologicalSpace F₂] [T2Space F₂] {T₁ : E → F₁} {T₂ : E → F₂}
    {S : Set E} (hT : FixedPoint.IsCompletelyContinuousOn (fun x ↦ (T₁ x, T₂ x)) S) :
    FixedPoint.IsCompletelyContinuousOn T₂ S := by
  refine FixedPoint.isCompletelyContinuousOn_iff.mpr
    ⟨continuous_snd.comp_continuousOn hT.continuousOn, fun B hBS hB ↦ ?_⟩
  have himg_comp : IsCompact (Prod.snd '' closure ((fun x ↦ (T₁ x, T₂ x)) '' B)) :=
    (hT.isCompact_closure_image hBS hB).image continuous_snd
  refine himg_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg_comp.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(T₁ x, T₂ x), subset_closure ⟨x, hx, rfl⟩, rfl⟩

end CorePredicates

section NehariScaleAPI

/-- Uniqueness-and-existence condition for the radial scaling factor $s(u, v) > 0$ solving
$\mathcal{F}(T_1(s(u, v) u, v), s(u, v) u) = 0$ on $(K_1 \setminus \{0\}) \times D$. -/
def HasUniqueNehariScale {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] (K₁ : Set X₁) (D : Set X₂)
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) : Prop :=
  ∀ u ∈ K₁, u ≠ (0 : X₁) → ∀ v ∈ D,
    ∃! s : ℝ, 0 < s ∧ F (T₁ (s • u, v), s • u) = 0

/-- Definitional equality expanding `HasUniqueNehariScale`. -/
lemma hasUniqueNehariScale_def {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] (K₁ : Set X₁) (D : Set X₂)
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) :
    HasUniqueNehariScale K₁ D F T₁ =
      (∀ u ∈ K₁, u ≠ (0 : X₁) → ∀ v ∈ D,
        ∃! s : ℝ, 0 < s ∧ F (T₁ (s • u, v), s • u) = 0) := rfl

/-- Equivalence characterizing `HasUniqueNehariScale`. -/
@[simp, grind =]
lemma hasUniqueNehariScale_iff {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] {K₁ : Set X₁}
    {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} :
    HasUniqueNehariScale K₁ D F T₁ ↔
      ∀ u ∈ K₁, u ≠ (0 : X₁) → ∀ v ∈ D,
        ∃! s : ℝ, 0 < s ∧ F (T₁ (s • u, v), s • u) = 0 := Iff.rfl

/-- Radial scaling factor $s(u, v)$ solving $\mathcal{F}(T_1(s u, v), s u) = 0$ with $s > 0$
when such a positive number exists, and $0$ otherwise. -/
noncomputable def nehariScale {X₁ X₂ : Type*} [SMul ℝ X₁]
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) (u : X₁) (v : X₂) : ℝ :=
  @dite ℝ (∃ s : ℝ, 0 < s ∧ F (T₁ (s • u, v), s • u) = 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional equality for `nehariScale`. -/
lemma nehariScale_def {X₁ X₂ : Type*} [SMul ℝ X₁]
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) (u : X₁) (v : X₂) :
    nehariScale F T₁ u v =
      @dite ℝ (∃ s : ℝ, 0 < s ∧ F (T₁ (s • u, v), s • u) = 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Positivity of `nehariScale F T₁ u v` on $(K_1 \setminus \{0\}) \times D$ under
`HasUniqueNehariScale`. -/
lemma nehariScale_pos {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} (hu : u ∈ K₁) (hu0 : u ≠ 0) {v : X₂} (hv : v ∈ D) :
    0 < nehariScale F T₁ u v := by
  obtain ⟨s, hs, _⟩ := h1 u hu hu0 v hv
  have hex : ∃ s' : ℝ, 0 < s' ∧ F (T₁ (s' • u, v), s' • u) = 0 := ⟨s, hs⟩
  rw [nehariScale]
  split_ifs
  exact (Classical.choose_spec hex).1

/-- Defining equation $\mathcal{F}(T_1(s(u, v) u, v), s(u, v) u) = 0$ satisfied by
`nehariScale` on $(K_1 \setminus \{0\}) \times D$. -/
lemma nehariScale_spec {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} (hu : u ∈ K₁) (hu0 : u ≠ 0) {v : X₂} (hv : v ∈ D) :
    F (T₁ (nehariScale F T₁ u v • u, v), nehariScale F T₁ u v • u) = 0 := by
  obtain ⟨s, hs, _⟩ := h1 u hu hu0 v hv
  have hex : ∃ s' : ℝ, 0 < s' ∧ F (T₁ (s' • u, v), s' • u) = 0 := ⟨s, hs⟩
  rw [nehariScale]
  split_ifs
  exact (Classical.choose_spec hex).2

/-- Uniqueness characterization of `nehariScale`: any $s > 0$ solving
$\mathcal{F}(T_1(s u, v), s u) = 0$ equals `nehariScale F T₁ u v`. -/
lemma eq_nehariScale_of_pos_of_zero {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] {K₁ : Set X₁}
    {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} (hu : u ∈ K₁) (hu0 : u ≠ 0) {v : X₂} (hv : v ∈ D) {s : ℝ} (hs : 0 < s)
    (hF : F (T₁ (s • u, v), s • u) = 0) :
    s = nehariScale F T₁ u v := by
  obtain ⟨s₀, _, huniq⟩ := h1 u hu hu0 v hv
  exact (huniq s ⟨hs, hF⟩).trans
    (huniq _ ⟨nehariScale_pos h1 hu hu0 hv, nehariScale_spec h1 hu hu0 hv⟩).symm

/-- Equivalence characterizing `nehariScale F T₁ u v = s` for $s > 0$. -/
lemma nehariScale_eq_iff {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} (hu : u ∈ K₁) (hu0 : u ≠ 0) {v : X₂} (hv : v ∈ D) {s : ℝ} (hs : 0 < s) :
    nehariScale F T₁ u v = s ↔ F (T₁ (s • u, v), s • u) = 0 :=
  ⟨fun h ↦ h ▸ nehariScale_spec h1 hu hu0 hv,
    fun hF ↦ (eq_nehariScale_of_pos_of_zero h1 hu hu0 hv hs hF).symm⟩

/-- Positive homogeneity $s(t u, v) = t^{-1} s(u, v)$ of `nehariScale` for $t > 0$. -/
theorem nehariScale_smul {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hK₁ : IsNondegenerateCone K₁) (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} (hu : u ∈ K₁) (hu0 : u ≠ 0) {v : X₂} (hv : v ∈ D) {t : ℝ} (ht : 0 < t) :
    nehariScale F T₁ (t • u) v = t⁻¹ * nehariScale F T₁ u v := by
  have htu : t • u ∈ K₁ := hK₁.smul_mem ht.le hu
  have htu0 : t • u ≠ 0 := smul_ne_zero ht.ne' hu0
  have hs_pos : 0 < nehariScale F T₁ (t • u) v := nehariScale_pos h1 htu htu0 hv
  have hs_spec : F (T₁ ((nehariScale F T₁ (t • u) v * t) • u, v),
      (nehariScale F T₁ (t • u) v * t) • u) = 0 := by
    rw [mul_smul]
    exact nehariScale_spec h1 htu htu0 hv
  have hlam : nehariScale F T₁ (t • u) v * t = nehariScale F T₁ u v :=
    eq_nehariScale_of_pos_of_zero h1 hu hu0 hv (mul_pos hs_pos ht) hs_spec
  calc nehariScale F T₁ (t • u) v
      = t⁻¹ * (nehariScale F T₁ (t • u) v * t) := by
          rw [mul_comm _ t, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    _ = t⁻¹ * nehariScale F T₁ u v := by rw [hlam]

private lemma nehariScale_eq_inv_norm_mul {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hK₁ : IsNondegenerateCone K₁) (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} (hu : u ∈ K₁) (hu0 : u ≠ 0) {v : X₂} (hv : v ∈ D) :
    nehariScale F T₁ u v = ‖u‖⁻¹ * nehariScale F T₁ (‖u‖⁻¹ • u) v := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hw : ‖u‖⁻¹ • u ∈ K₁ := hK₁.smul_mem (inv_nonneg.mpr hn.le) hu
  have hw0 : ‖u‖⁻¹ • u ≠ 0 := smul_ne_zero (inv_pos.mpr hn).ne' hu0
  have hsub := nehariScale_smul hK₁ h1 hw hw0 hv hn
  rwa [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at hsub

/-- Uniform strict lower and upper bounds on $s$ over $S_{K_1}^1 \times D$ with guarded infimum
and supremum (requiring $S_{K_1}^1 \times D$ nonempty, bounded below, and bounded above). -/
def HasSphereScaleBounds {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    (K₁ : Set X₁) (D : Set X₂) (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ m < M ∧
    (coneUnitSphere K₁ ×ˢ D).Nonempty ∧
    BddBelow ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
    BddAbove ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
    m < sInf ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
    sSup ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) < M

/-- Definitional equality expanding `HasSphereScaleBounds`. -/
lemma hasSphereScaleBounds_def {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    (K₁ : Set X₁) (D : Set X₂) (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) :
    HasSphereScaleBounds K₁ D F T₁ =
      (∃ m M : ℝ, 0 < m ∧ m < M ∧
        (coneUnitSphere K₁ ×ˢ D).Nonempty ∧
        BddBelow ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
        BddAbove ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
        m < sInf ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
        sSup ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) < M) :=
  rfl

/-- Equivalence characterizing `HasSphereScaleBounds`. -/
@[simp, grind =]
lemma hasSphereScaleBounds_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} :
    HasSphereScaleBounds K₁ D F T₁ ↔
      ∃ m M : ℝ, 0 < m ∧ m < M ∧
        (coneUnitSphere K₁ ×ˢ D).Nonempty ∧
        BddBelow ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
        BddAbove ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
        m < sInf ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) ∧
        sSup ((fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)) < M :=
  Iff.rfl

/-- Equivalence between `HasSphereScaleBounds` and closed bounds $[a, b] \subset (m, M)$
on $S_{K_1}^1 \times D$ whenever $S_{K_1}^1 \times D$ is nonempty. -/
theorem hasSphereScaleBounds_iff_exists_closed_bounds {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hne : (coneUnitSphere K₁ ×ˢ D).Nonempty) :
    HasSphereScaleBounds K₁ D F T₁ ↔
      ∃ m M a b : ℝ, 0 < m ∧ m < a ∧ b < M ∧
        ∀ u ∈ coneUnitSphere K₁, ∀ v ∈ D,
          a ≤ nehariScale F T₁ u v ∧ nehariScale F T₁ u v ≤ b := by
  let S : Set ℝ := (fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) '' (coneUnitSphere K₁ ×ˢ D)
  have hSne : S.Nonempty := hne.image _
  constructor
  · rintro ⟨m, M, hm, _, _, hbb, hba, hinf, hsup⟩
    refine ⟨m, M, sInf S, sSup S, hm, hinf, hsup, fun u hu v hv ↦ ?_⟩
    exact ⟨csInf_le hbb ⟨(u, v), ⟨hu, hv⟩, rfl⟩, le_csSup hba ⟨(u, v), ⟨hu, hv⟩, rfl⟩⟩
  · rintro ⟨m, M, a, b, hm, hma, hbM, hbd⟩
    have ⟨⟨u₀, v₀⟩, hu₀, hv₀⟩ := hne
    have hab : a ≤ b := (hbd u₀ hu₀ v₀ hv₀).1.trans (hbd u₀ hu₀ v₀ hv₀).2
    have hbb : BddBelow S := ⟨a, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hbd p.1 hp.1 p.2 hp.2).1⟩
    have hba : BddAbove S := ⟨b, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hbd p.1 hp.1 p.2 hp.2).2⟩
    have hle_inf : a ≤ sInf S :=
      le_csInf hSne fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hbd p.1 hp.1 p.2 hp.2).1
    have hsup_le : sSup S ≤ b :=
      csSup_le hSne fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hbd p.1 hp.1 p.2 hp.2).2
    exact ⟨m, M, hm, hma.trans (hab.trans_lt hbM), hne, hbb, hba,
      hma.trans_le hle_inf, hsup_le.trans_lt hbM⟩

/-- Equivalence between `HasSphereScaleBounds` and positive uniform closed bounds
$0 < a \le s(u, v) \le b$ on $S_{K_1}^1 \times D$ when $S_{K_1}^1 \times D$ is nonempty. -/
theorem hasSphereScaleBounds_iff_exists_pos_bounds {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hne : (coneUnitSphere K₁ ×ˢ D).Nonempty) :
    HasSphereScaleBounds K₁ D F T₁ ↔
      ∃ a b : ℝ, 0 < a ∧
        ∀ u ∈ coneUnitSphere K₁, ∀ v ∈ D,
          a ≤ nehariScale F T₁ u v ∧ nehariScale F T₁ u v ≤ b := by
  have hne' := hne
  rw [hasSphereScaleBounds_iff_exists_closed_bounds hne']
  constructor
  · rintro ⟨m, _, a, b, hm, hma, -, hbd⟩
    exact ⟨a, b, hm.trans hma, hbd⟩
  · rintro ⟨a, b, ha, hbd⟩
    exact ⟨a / 2, b + 1, a, b, half_pos ha, half_lt_self ha, lt_add_one b, hbd⟩

/-- Sufficient condition for `HasSphereScaleBounds` from uniform positive closed bounds
$0 < a \le s(u, v) \le b$ on $S_{K_1}^1 \times D$. -/
lemma hasSphereScaleBounds_of_bounds {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hne : (coneUnitSphere K₁ ×ˢ D).Nonempty) {a b : ℝ} (ha : 0 < a)
    (hb : ∀ u ∈ coneUnitSphere K₁, ∀ v ∈ D,
      a ≤ nehariScale F T₁ u v ∧ nehariScale F T₁ u v ≤ b) :
    HasSphereScaleBounds K₁ D F T₁ :=
  (hasSphereScaleBounds_iff_exists_pos_bounds hne).2 ⟨a, b, ha, hb⟩

/-- Extract uniform strict bounds $0 < m < s(u, v) < M$ on $S_{K_1}^1 \times D$ from
`HasSphereScaleBounds`. -/
lemma HasSphereScaleBounds.exists_strict_bounds {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (h2 : HasSphereScaleBounds K₁ D F T₁) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧
      ∀ u ∈ coneUnitSphere K₁, ∀ v ∈ D,
        m < nehariScale F T₁ u v ∧ nehariScale F T₁ u v < M := by
  obtain ⟨m, M, hm, hmM, _, hbb, hba, hinf, hsup⟩ := h2
  refine ⟨m, M, hm, hmM, fun u hu v hv ↦ ?_⟩
  exact ⟨hinf.trans_le (csInf_le hbb ⟨(u, v), ⟨hu, hv⟩, rfl⟩),
    (le_csSup hba ⟨(u, v), ⟨hu, hv⟩, rfl⟩).trans_lt hsup⟩

end NehariScaleAPI

section ContinuityAndTopology

private lemma continuousOn_nehariScale_aux {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
    {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hK₁ : IsNondegenerateCone K₁) (hT₁_cont : ContinuousOn T₁ (K₁ ×ˢ D))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁) (hF_cont : ContinuousOn F (K₁ ×ˢ K₁))
    (h1 : HasUniqueNehariScale K₁ D F T₁) (h2 : HasSphereScaleBounds K₁ D F T₁) :
    SeqContinuous (fun p : ↥((K₁ \ {(0 : X₁)}) ×ˢ D) ↦ nehariScale F T₁ p.1.1 p.1.2) := by
  intro x y hx_lim
  obtain ⟨m, M, hm, _, hbd⟩ := h2.exists_strict_bounds
  have hx_val_lim : Tendsto (fun k ↦ (x k : X₁ × X₂)) atTop (𝓝 (y : X₁ × X₂)) :=
    (continuous_subtype_val.tendsto y).comp hx_lim
  have hu_lim : Tendsto (fun k ↦ (x k : X₁ × X₂).1) atTop (𝓝 (y : X₁ × X₂).1) :=
    continuous_fst.continuousAt.tendsto.comp hx_val_lim
  have hv_lim : Tendsto (fun k ↦ (x k : X₁ × X₂).2) atTop (𝓝 (y : X₁ × X₂).2) :=
    continuous_snd.continuousAt.tendsto.comp hx_val_lim
  let u₀ : X₁ := (y : X₁ × X₂).1
  let v₀ : X₂ := (y : X₁ × X₂).2
  have hu₀ : u₀ ∈ K₁ := y.2.1.1
  have hu₀0 : u₀ ≠ 0 := by simpa [u₀] using y.2.1.2
  have hv₀ : v₀ ∈ D := y.2.2
  have hnorm₀ : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hev_norm : ∀ᶠ k in atTop, ‖u₀‖ / 2 ≤ ‖(x k : X₁ × X₂).1‖ ∧
      ‖(x k : X₁ × X₂).1‖ ≤ 2 * ‖u₀‖ := by
    have hnorm_lim : Tendsto (fun k ↦ ‖(x k : X₁ × X₂).1‖) atTop (𝓝 ‖u₀‖) := hu_lim.norm
    have hlt1 : ‖u₀‖ / 2 < ‖u₀‖ := half_lt_self hnorm₀
    have hlt2 : ‖u₀‖ < 2 * ‖u₀‖ := by linarith
    exact (hnorm_lim.eventually (le_mem_nhds hlt1)).and (hnorm_lim.eventually (ge_mem_nhds hlt2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_norm
  have hstep : ∀ n : ℕ, ∃ k ≥ n, N₀ ≤ k ∧
      ε ≤ dist (nehariScale F T₁ (x k : X₁ × X₂).1 (x k : X₁ × X₂).2)
        (nehariScale F T₁ u₀ v₀) := fun n ↦ by
    obtain ⟨k, hk_ge, hk_dist⟩ := hfreq (max n N₀)
    exact ⟨k, (le_max_left n N₀).trans hk_ge, (le_max_right n N₀).trans hk_ge, hk_dist⟩
  choose f hf_ge hf_N₀ hf_dist using hstep
  let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hf_ge (φ k + 1))
  have hφ_N₀ : ∀ k, N₀ ≤ φ k := fun k ↦ by
    cases k with
    | zero => exact hf_N₀ 0
    | succ k => exact hf_N₀ (φ k + 1)
  have hφ_dist : ∀ k, ε ≤ dist (nehariScale F T₁ (x (φ k) : X₁ × X₂).1 (x (φ k) : X₁ × X₂).2)
      (nehariScale F T₁ u₀ v₀) := fun k ↦ by
    cases k with
    | zero => exact hf_dist 0
    | succ k => exact hf_dist (φ k + 1)
  let c : ℝ := (2 * ‖u₀‖)⁻¹ * m
  let C : ℝ := (‖u₀‖ / 2)⁻¹ * M
  have hc_pos : 0 < c := by positivity
  have hs_mem : ∀ k, nehariScale F T₁ (x (φ k) : X₁ × X₂).1 (x (φ k) : X₁ × X₂).2 ∈
      Set.Icc c C := fun k ↦ by
    let uk : X₁ := (x (φ k) : X₁ × X₂).1
    let vk : X₂ := (x (φ k) : X₁ × X₂).2
    have huk : uk ∈ K₁ := (x (φ k)).2.1.1
    have huk0 : uk ≠ 0 := by simpa [uk] using (x (φ k)).2.1.2
    have hvk : vk ∈ D := (x (φ k)).2.2
    have hn_lo : ‖u₀‖ / 2 ≤ ‖uk‖ := (hN₀ (φ k) (hφ_N₀ k)).1
    have hn_hi : ‖uk‖ ≤ 2 * ‖u₀‖ := (hN₀ (φ k) (hφ_N₀ k)).2
    have hnk_pos : 0 < ‖uk‖ := norm_pos_iff.mpr huk0
    have hunit : ‖uk‖⁻¹ • uk ∈ coneUnitSphere K₁ := by
      refine ⟨hK₁.smul_mem (inv_nonneg.mpr hnk_pos.le) huk, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnk_pos.le), inv_mul_cancel₀ hnk_pos.ne']
    have hhom : nehariScale F T₁ uk vk = ‖uk‖⁻¹ * nehariScale F T₁ (‖uk‖⁻¹ • uk) vk :=
      nehariScale_eq_inv_norm_mul hK₁ h1 huk huk0 hvk
    obtain ⟨hs_lo, hs_hi⟩ := hbd (‖uk‖⁻¹ • uk) hunit vk hvk
    constructor
    · rw [hhom]
      exact mul_le_mul (inv_anti₀ hnk_pos hn_hi) hs_lo.le hm.le (inv_nonneg.mpr hnk_pos.le)
    · rw [hhom]
      have hpos2 : 0 < ‖u₀‖ / 2 := half_pos hnorm₀
      exact mul_le_mul (inv_anti₀ hpos2 hn_lo) hs_hi.le
        (hm.trans hs_lo).le (inv_nonneg.mpr hpos2.le)
  obtain ⟨s_star, hs_mem_Icc, ψ, hψ_strict, hs_lim⟩ :=
    isCompact_Icc.tendsto_subseq hs_mem
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_strict : StrictMono η := hφ_strict.comp hψ_strict
  have huη_lim : Tendsto (fun k ↦ (x (η k) : X₁ × X₂).1) atTop (𝓝 u₀) :=
    hu_lim.comp hη_strict.tendsto_atTop
  have hvη_lim : Tendsto (fun k ↦ (x (η k) : X₁ × X₂).2) atTop (𝓝 v₀) :=
    hv_lim.comp hη_strict.tendsto_atTop
  have hsu_lim : Tendsto
      (fun k ↦ nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
        (x (η k) : X₁ × X₂).1) atTop (𝓝 (s_star • u₀)) :=
    hs_lim.smul huη_lim
  have hp_mem : ∀ k, (nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
      (x (η k) : X₁ × X₂).1, (x (η k) : X₁ × X₂).2) ∈ K₁ ×ˢ D := fun k ↦ by
    have huk : (x (η k) : X₁ × X₂).1 ∈ K₁ := (x (η k)).2.1.1
    have huk0 : (x (η k) : X₁ × X₂).1 ≠ 0 := by simpa using (x (η k)).2.1.2
    have hvk : (x (η k) : X₁ × X₂).2 ∈ D := (x (η k)).2.2
    exact ⟨hK₁.smul_mem (nehariScale_pos h1 huk huk0 hvk).le huk, hvk⟩
  have hs_star_pos : 0 < s_star := hc_pos.trans_le hs_mem_Icc.1
  have hp₀_mem : (s_star • u₀, v₀) ∈ K₁ ×ˢ D :=
    ⟨hK₁.smul_mem hs_star_pos.le hu₀, hv₀⟩
  have hT₁_lim : Tendsto
      (fun k ↦ T₁ (nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
        (x (η k) : X₁ × X₂).1, (x (η k) : X₁ × X₂).2))
      atTop (𝓝 (T₁ (s_star • u₀, v₀))) := by
    refine (hT₁_cont (s_star • u₀, v₀) hp₀_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hp_mem⟩)
    simpa only [nhds_prod_eq] using hsu_lim.prodMk hvη_lim
  have hpair_mem : ∀ k, (T₁ (nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
      (x (η k) : X₁ × X₂).1, (x (η k) : X₁ × X₂).2),
      nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
        (x (η k) : X₁ × X₂).1) ∈ K₁ ×ˢ K₁ := fun k ↦
    ⟨hT₁_maps (hp_mem k), (hp_mem k).1⟩
  have hpair₀_mem : (T₁ (s_star • u₀, v₀), s_star • u₀) ∈ K₁ ×ˢ K₁ :=
    ⟨hT₁_maps hp₀_mem, hp₀_mem.1⟩
  have hF_lim : Tendsto
      (fun k ↦ F (T₁ (nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
        (x (η k) : X₁ × X₂).1, (x (η k) : X₁ × X₂).2),
        nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
          (x (η k) : X₁ × X₂).1))
      atTop (𝓝 (F (T₁ (s_star • u₀, v₀), s_star • u₀))) := by
    refine (hF_cont _ hpair₀_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hpair_mem⟩)
    simpa only [nhds_prod_eq] using hT₁_lim.prodMk hsu_lim
  have hF_zero_seq : ∀ k, F (T₁ (nehariScale F T₁ (x (η k) : X₁ × X₂).1
      (x (η k) : X₁ × X₂).2 • (x (η k) : X₁ × X₂).1, (x (η k) : X₁ × X₂).2),
      nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2 •
        (x (η k) : X₁ × X₂).1) = 0 := fun k ↦
    nehariScale_spec h1 (x (η k)).2.1.1 (by simpa using (x (η k)).2.1.2) (x (η k)).2.2
  have hF_zero : F (T₁ (s_star • u₀, v₀), s_star • u₀) = 0 :=
    tendsto_nhds_unique (hF_lim.congr fun k ↦ hF_zero_seq k) tendsto_const_nhds
  have hs_eq : s_star = nehariScale F T₁ u₀ v₀ :=
    eq_nehariScale_of_pos_of_zero h1 hu₀ hu₀0 hv₀ hs_star_pos hF_zero
  have hdist_lim : Tendsto
      (fun k ↦ dist (nehariScale F T₁ (x (η k) : X₁ × X₂).1 (x (η k) : X₁ × X₂).2)
        (nehariScale F T₁ u₀ v₀)) atTop (𝓝 0) := by
    have h0 : dist s_star (nehariScale F T₁ u₀ v₀) = 0 := by rw [hs_eq, dist_self]
    exact h0 ▸ (hs_lim.dist tendsto_const_nhds)
  have hle_zero : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hφ_dist (ψ k))
  linarith

/-- Continuity of `nehariScale` on $(K_1 \setminus \{0\}) \times D$ under `(h1)-(h2)`. -/
theorem continuousOn_nehariScale {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (hT₁_cont : ContinuousOn T₁ (K₁ ×ˢ D)) (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁)
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (h1 : HasUniqueNehariScale K₁ D F T₁)
    (h2 : HasSphereScaleBounds K₁ D F T₁) :
    ContinuousOn (fun p : X₁ × X₂ ↦ nehariScale F T₁ p.1 p.2) ((K₁ \ {(0 : X₁)}) ×ˢ D) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  exact continuousOn_nehariScale_aux hK₁ hT₁_cont hT₁_maps hF_cont h1 h2

/-- Subtype continuity of `nehariScale` on $\bigl((K_1 \setminus \{0\}) \times D\bigr)$. -/
theorem continuous_nehariScale {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (hT₁_cont : ContinuousOn T₁ (K₁ ×ˢ D)) (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁)
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (h1 : HasUniqueNehariScale K₁ D F T₁)
    (h2 : HasSphereScaleBounds K₁ D F T₁) :
    Continuous (fun p : ↥((K₁ \ {(0 : X₁)}) ×ˢ D) ↦ nehariScale F T₁ p.1.1 p.1.2) :=
  continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_nehariScale hK₁ hT₁_cont hT₁_maps hF_cont h1 h2)

/-- The Nehari-type boundary locus
$U_b = \{(u, v) \in (K_1 \setminus \{0\}) \times D : s(u, v) = 1\}$. -/
noncomputable def nehariBoundary {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] (K₁ : Set X₁)
    (D : Set X₂) (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) : Set (X₁ × X₂) :=
  {p : X₁ × X₂ | p.1 ∈ K₁ ∧ p.1 ≠ 0 ∧ p.2 ∈ D ∧ nehariScale F T₁ p.1 p.2 = 1}

/-- Definitional equality expanding `nehariBoundary`. -/
lemma nehariBoundary_def {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] (K₁ : Set X₁) (D : Set X₂)
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) :
    nehariBoundary K₁ D F T₁ =
      {p : X₁ × X₂ | p.1 ∈ K₁ ∧ p.1 ≠ 0 ∧ p.2 ∈ D ∧ nehariScale F T₁ p.1 p.2 = 1} := rfl

/-- Membership characterization for `nehariBoundary`. -/
@[simp, grind =]
lemma mem_nehariBoundary_iff {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} {p : X₁ × X₂} :
    p ∈ nehariBoundary K₁ D F T₁ ↔
      p.1 ∈ K₁ ∧ p.1 ≠ 0 ∧ p.2 ∈ D ∧ nehariScale F T₁ p.1 p.2 = 1 := Iff.rfl

/-- Inclusion `nehariBoundary K₁ D F T₁ ⊆ K₁ ×ˢ D`. -/
lemma nehariBoundary_subset {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] (K₁ : Set X₁) (D : Set X₂)
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) :
    nehariBoundary K₁ D F T₁ ⊆ K₁ ×ˢ D := by
  intro _ hp
  rw [mem_nehariBoundary_iff] at hp
  exact ⟨hp.1, hp.2.2.1⟩

/-- Equivalent characterization of $U_b$ as the zero locus
$\{(u, v) \in (K_1 \setminus \{0\}) \times D : \mathcal{F}(T_1(u, v), u) = 0\}$. -/
theorem nehariBoundary_eq_zero_locus {X₁ X₂ : Type*} [Zero X₁] [MulAction ℝ X₁] {K₁ : Set X₁}
    {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (h1 : HasUniqueNehariScale K₁ D F T₁) :
    nehariBoundary K₁ D F T₁ =
      {p : X₁ × X₂ | p.1 ∈ K₁ ∧ p.1 ≠ 0 ∧ p.2 ∈ D ∧ F (T₁ p, p.1) = 0} := by
  ext ⟨u, v⟩
  simp only [mem_nehariBoundary_iff, mem_ofPred_eq]
  refine and_congr_right fun hu ↦ and_congr_right fun hu0 ↦ and_congr_right fun hv ↦ ?_
  simpa only [one_smul] using nehariScale_eq_iff h1 hu hu0 hv one_pos

/-- Membership in `nehariBoundary` expressed via $\mathcal{F}(T_1(u, v), u) = 0$. -/
lemma mem_nehariBoundary_iff_zero {X₁ X₂ : Type*} [Zero X₁] [MulAction ℝ X₁] {K₁ : Set X₁}
    {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} {v : X₂} :
    (u, v) ∈ nehariBoundary K₁ D F T₁ ↔
      u ∈ K₁ ∧ u ≠ 0 ∧ v ∈ D ∧ F (T₁ (u, v), u) = 0 := by
  rw [nehariBoundary_eq_zero_locus h1]
  rfl

/-- The Nehari open neighborhood $U = \{(\lambda u, v) : 0 \le \lambda < 1,\; (u, v) \in U_b\}$
inside $K_1 \times D$. -/
noncomputable def nehariOpenSet {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] (K₁ : Set X₁)
    (D : Set X₂) (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) : Set (X₁ × X₂) :=
  {p : X₁ × X₂ | ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∃ u : X₁,
    p.1 = lam • u ∧ (u, p.2) ∈ nehariBoundary K₁ D F T₁}

/-- Definitional equality expanding `nehariOpenSet`. -/
lemma nehariOpenSet_def {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] (K₁ : Set X₁) (D : Set X₂)
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) :
    nehariOpenSet K₁ D F T₁ =
      {p : X₁ × X₂ | ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∃ u : X₁,
        p.1 = lam • u ∧ (u, p.2) ∈ nehariBoundary K₁ D F T₁} := rfl

/-- Membership characterization for `nehariOpenSet`. -/
@[simp, grind =]
lemma mem_nehariOpenSet_iff {X₁ X₂ : Type*} [Zero X₁] [SMul ℝ X₁] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} {p : X₁ × X₂} :
    p ∈ nehariOpenSet K₁ D F T₁ ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∃ u : X₁,
        p.1 = lam • u ∧ (u, p.2) ∈ nehariBoundary K₁ D F T₁ := Iff.rfl

/-- Inclusion `nehariOpenSet K₁ D F T₁ ⊆ K₁ ×ˢ D` for a non-degenerate cone $K_1$. -/
lemma nehariOpenSet_subset {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    {K₁ : Set X₁} (hK₁ : IsNondegenerateCone K₁) (D : Set X₂)
    (F : X₁ × X₁ → ℝ) (T₁ : X₁ × X₂ → X₁) :
    nehariOpenSet K₁ D F T₁ ⊆ K₁ ×ˢ D := by
  rintro ⟨_, v⟩ ⟨lam, hlam0, -, u, rfl, hub⟩
  rw [mem_nehariBoundary_iff] at hub
  exact ⟨hK₁.smul_mem hlam0 hub.1, hub.2.2.1⟩

/-- For every $v \in D$, $(0, v)$ lies in `nehariOpenSet K₁ D F T₁`. -/
lemma zero_mem_nehariOpenSet {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hK₁ : IsNondegenerateCone K₁) (h1 : HasUniqueNehariScale K₁ D F T₁)
    {v : X₂} (hv : v ∈ D) :
    ((0 : X₁), v) ∈ nehariOpenSet K₁ D F T₁ := by
  obtain ⟨u₀, hu₀, hu₀0⟩ := hK₁.nonempty_sdiff_zero
  have hs₀ : 0 < nehariScale F T₁ u₀ v := nehariScale_pos h1 hu₀ hu₀0 hv
  refine ⟨0, le_rfl, zero_lt_one, nehariScale F T₁ u₀ v • u₀, (zero_smul ℝ _).symm, ?_⟩
  rw [mem_nehariBoundary_iff]
  refine ⟨hK₁.smul_mem hs₀.le hu₀, smul_ne_zero hs₀.ne' hu₀0, hv, ?_⟩
  rw [nehariScale_smul hK₁ h1 hu₀ hu₀0 hv hs₀, inv_mul_cancel₀ hs₀.ne']

/-- Characterization of `nehariOpenSet` inside $K_1 \times D$ via $u = 0 \vee 1 < s(u, v)$. -/
theorem mem_nehariOpenSet_iff_nehariScale_gt_one {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hK₁ : IsNondegenerateCone K₁) (h1 : HasUniqueNehariScale K₁ D F T₁)
    {u : X₁} (hu : u ∈ K₁) {v : X₂} (hv : v ∈ D) :
    (u, v) ∈ nehariOpenSet K₁ D F T₁ ↔ (u = 0 ∨ 1 < nehariScale F T₁ u v) := by
  by_cases hu0 : u = 0
  · subst hu0
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ zero_mem_nehariOpenSet hK₁ h1 hv⟩
  · constructor
    · rintro ⟨lam, hlam0, hlam1, w, hu_eq, hub⟩
      rw [mem_nehariBoundary_iff] at hub
      obtain ⟨hw, hw0, _, hsw⟩ := hub
      have hu_eq' : u = lam • w := hu_eq
      rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
      · exfalso
        exact hu0 (hu_eq'.trans (zero_smul ℝ w))
      · right
        rw [hu_eq', nehariScale_smul hK₁ h1 hw hw0 hv hlam_pos, hsw, mul_one]
        exact (one_lt_inv₀ hlam_pos).2 hlam1
    · rintro (habs | hs)
      · exact absurd habs hu0
      · have hspos : 0 < nehariScale F T₁ u v := zero_lt_one.trans hs
        refine ⟨(nehariScale F T₁ u v)⁻¹, (inv_pos.mpr hspos).le, inv_lt_one_of_one_lt₀ hs,
          nehariScale F T₁ u v • u, ?_, ?_⟩
        · rw [smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
        · rw [mem_nehariBoundary_iff]
          refine ⟨hK₁.smul_mem hspos.le hu, smul_ne_zero hspos.ne' hu0, hv, ?_⟩
          rw [nehariScale_smul hK₁ h1 hu hu0 hv hspos, inv_mul_cancel₀ hspos.ne']

/-- The sets `nehariOpenSet` and `nehariBoundary` are disjoint. -/
lemma nehariOpenSet_disjoint_nehariBoundary {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hK₁ : IsNondegenerateCone K₁) (h1 : HasUniqueNehariScale K₁ D F T₁) :
    Disjoint (nehariOpenSet K₁ D F T₁) (nehariBoundary K₁ D F T₁) := by
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ hU hub
  rw [mem_nehariBoundary_iff] at hub
  obtain ⟨hu, hu0, hv, hs1⟩ := hub
  rcases (mem_nehariOpenSet_iff_nehariScale_gt_one hK₁ h1 hu hv).1 hU with rfl | hgt
  · exact hu0 rfl
  · linarith

/-- Blow-up $s(u_k, v_k) \to \infty$ as $u_k \to 0$ in $K_1 \setminus \{0\}$ with $v_k \in D$. -/
theorem tendsto_nehariScale_atTop_of_tendsto_zero {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] {K₁ : Set X₁} {D : Set X₂} {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁}
    (hK₁ : IsNondegenerateCone K₁) (h1 : HasUniqueNehariScale K₁ D F T₁)
    (h2 : HasSphereScaleBounds K₁ D F T₁) {u : ℕ → X₁} {v : ℕ → X₂}
    (huv : ∀ k, u k ∈ K₁ ∧ u k ≠ 0 ∧ v k ∈ D) (hu_lim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k ↦ nehariScale F T₁ (u k) (v k)) atTop atTop := by
  obtain ⟨m, _, hm, _, hbd⟩ := h2.exists_strict_bounds
  have hnorm_lim : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ norm_pos_iff.mpr (huv k).2.1⟩
    simpa only [norm_zero] using hu_lim.norm
  have hinv_lim : Tendsto (fun k ↦ m * (‖u k‖)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hnorm_lim).const_mul_atTop hm
  refine tendsto_atTop_mono (fun k ↦ ?_) hinv_lim
  obtain ⟨huk, huk0, hvk⟩ := huv k
  have hnk_pos : 0 < ‖u k‖ := norm_pos_iff.mpr huk0
  have hunit : ‖u k‖⁻¹ • u k ∈ coneUnitSphere K₁ := by
    refine ⟨hK₁.smul_mem (inv_nonneg.mpr hnk_pos.le) huk, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnk_pos.le), inv_mul_cancel₀ hnk_pos.ne']
  have hs_gt : m < nehariScale F T₁ (‖u k‖⁻¹ • u k) (v k) := (hbd _ hunit (v k) hvk).1
  rw [nehariScale_eq_inv_norm_mul hK₁ h1 huk huk0 hvk, mul_comm m]
  exact mul_le_mul_of_nonneg_left hs_gt.le (inv_nonneg.mpr hnk_pos.le)

/-- Sequence blow-up along $(u_k, v_k) \to (0, v)$ in $(K_1 \setminus \{0\}) \times D$. -/
theorem tendsto_nehariScale_atTop_of_tendsto_prod_zero {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [TopologicalSpace X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (h1 : HasUniqueNehariScale K₁ D F T₁) (h2 : HasSphereScaleBounds K₁ D F T₁)
    {u : ℕ → X₁} {v : ℕ → X₂} {v₀ : X₂} (huv : ∀ k, u k ∈ K₁ ∧ u k ≠ 0 ∧ v k ∈ D)
    (hlim : Tendsto (fun k ↦ (u k, v k)) atTop (𝓝 (0, v₀))) :
    Tendsto (fun k ↦ nehariScale F T₁ (u k) (v k)) atTop atTop :=
  tendsto_nehariScale_atTop_of_tendsto_zero hK₁ h1 h2 huv
    (continuous_fst.continuousAt.tendsto.comp hlim)

/-- Relative openness of `nehariOpenSet` in $K_1 \times D$. -/
theorem isOpen_nehariOpenSet {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (hT₁_cont : ContinuousOn T₁ (K₁ ×ˢ D)) (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁)
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (h1 : HasUniqueNehariScale K₁ D F T₁)
    (h2 : HasSphereScaleBounds K₁ D F T₁) :
    IsOpen ((Subtype.val : ↥(K₁ ×ˢ D) → X₁ × X₂) ⁻¹' nehariOpenSet K₁ D F T₁) := by
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro p_seq p hp_seq hp_lim
  have hval_lim : Tendsto (fun k ↦ (p_seq k : X₁ × X₂)) atTop (𝓝 (p : X₁ × X₂)) :=
    (continuous_subtype_val.tendsto p).comp hp_lim
  have hu_lim : Tendsto (fun k ↦ (p_seq k : X₁ × X₂).1) atTop (𝓝 (p : X₁ × X₂).1) :=
    continuous_fst.continuousAt.tendsto.comp hval_lim
  have h_le : ∀ k, (p_seq k : X₁ × X₂).1 ≠ 0 ∧
      nehariScale F T₁ (p_seq k : X₁ × X₂).1 (p_seq k : X₁ × X₂).2 ≤ 1 := fun k ↦ by
    have hk_mem : (p_seq k : X₁ × X₂) ∈ K₁ ×ˢ D := (p_seq k).2
    have hk_not : (p_seq k : X₁ × X₂) ∉ nehariOpenSet K₁ D F T₁ := hp_seq k
    rw [mem_nehariOpenSet_iff_nehariScale_gt_one hK₁ h1 hk_mem.1 hk_mem.2] at hk_not
    push Not at hk_not
    exact hk_not
  have hu0_ne : (p : X₁ × X₂).1 ≠ 0 := by
    intro hu0
    have hblow := tendsto_nehariScale_atTop_of_tendsto_zero hK₁ h1 h2
      (fun k ↦ ⟨(p_seq k).2.1, (h_le k).1, (p_seq k).2.2⟩) (hu0 ▸ hu_lim)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hblow.eventually_gt_atTop 1)
    linarith [hN N le_rfl, (h_le N).2]
  have hp_mem_punct : (p : X₁ × X₂) ∈ (K₁ \ {(0 : X₁)}) ×ˢ D :=
    ⟨⟨p.2.1, hu0_ne⟩, p.2.2⟩
  have hseq_mem_punct : ∀ k, (p_seq k : X₁ × X₂) ∈ (K₁ \ {(0 : X₁)}) ×ˢ D := fun k ↦
    ⟨⟨(p_seq k).2.1, (h_le k).1⟩, (p_seq k).2.2⟩
  have hs_lim : Tendsto
      (fun k ↦ nehariScale F T₁ (p_seq k : X₁ × X₂).1 (p_seq k : X₁ × X₂).2)
      atTop (𝓝 (nehariScale F T₁ (p : X₁ × X₂).1 (p : X₁ × X₂).2)) :=
    ((continuousOn_nehariScale hK₁ hT₁_cont hT₁_maps hF_cont h1 h2)
      (p : X₁ × X₂) hp_mem_punct).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hval_lim, Eventually.of_forall hseq_mem_punct⟩)
  have hs_le : nehariScale F T₁ (p : X₁ × X₂).1 (p : X₁ × X₂).2 ≤ 1 :=
    le_of_tendsto hs_lim (Eventually.of_forall fun k ↦ (h_le k).2)
  intro hpU
  have hp_gt : (p : X₁ × X₂).1 = 0 ∨
      1 < nehariScale F T₁ (p : X₁ × X₂).1 (p : X₁ × X₂).2 :=
    (mem_nehariOpenSet_iff_nehariScale_gt_one hK₁ h1 p.2.1 p.2.2).1 hpU
  rcases hp_gt with hzero | hgt
  · exact hu0_ne hzero
  · linarith

/-- Boundedness of $U_b$ in $X_1 \times X_2$ whenever $D$ is bounded. -/
theorem isBounded_nehariBoundary {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (hD_bdd : Bornology.IsBounded D) (h1 : HasUniqueNehariScale K₁ D F T₁)
    (h2 : HasSphereScaleBounds K₁ D F T₁) :
    Bornology.IsBounded (nehariBoundary K₁ D F T₁) := by
  obtain ⟨_, M, hm, hmM, hbd⟩ := h2.exists_strict_bounds
  obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_closedBall (0 : X₂)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max M R₀, ?_⟩
  rintro ⟨u, v⟩ hub
  rw [mem_nehariBoundary_iff] at hub
  obtain ⟨hu, hu0, hv, hs1⟩ := hub
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hunit : ‖u‖⁻¹ • u ∈ coneUnitSphere K₁ := by
    refine ⟨hK₁.smul_mem (inv_nonneg.mpr hnu.le) hu, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']
  have hs_lt : nehariScale F T₁ (‖u‖⁻¹ • u) v < M := (hbd _ hunit v hv).2
  have hhom : 1 = ‖u‖⁻¹ * nehariScale F T₁ (‖u‖⁻¹ • u) v := by
    rw [← hs1]
    exact nehariScale_eq_inv_norm_mul hK₁ h1 hu hu0 hv
  have hu_le : ‖u‖ ≤ M := by
    have hmul : 1 ≤ ‖u‖⁻¹ * M := by
      calc (1 : ℝ) = ‖u‖⁻¹ * nehariScale F T₁ (‖u‖⁻¹ • u) v := hhom
        _ ≤ ‖u‖⁻¹ * M := mul_le_mul_of_nonneg_left hs_lt.le (inv_nonneg.mpr hnu.le)
    have := mul_le_mul_of_nonneg_left hmul hnu.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul] at this
  have hv_le : ‖v‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hR₀ hv)
  rw [Prod.norm_def]
  exact max_le (hu_le.trans (le_max_left M R₀)) (hv_le.trans (le_max_right M R₀))

/-- Boundedness of $U$ in $X_1 \times X_2$ whenever $D$ is bounded. -/
theorem isBounded_nehariOpenSet {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (hD_bdd : Bornology.IsBounded D) (h1 : HasUniqueNehariScale K₁ D F T₁)
    (h2 : HasSphereScaleBounds K₁ D F T₁) :
    Bornology.IsBounded (nehariOpenSet K₁ D F T₁) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_nehariBoundary hK₁ hD_bdd h1 h2)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro ⟨x, v⟩ ⟨lam, hlam0, hlam1, u, rfl, hub⟩
  have hnorm_uv : max ‖u‖ ‖v‖ ≤ C := by simpa [Prod.norm_def] using hC (u, v) hub
  have hlamu : ‖lam • u‖ ≤ C := by
    rw [norm_smul, Real.norm_of_nonneg hlam0]
    calc lam * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hlam1.le (norm_nonneg u)
      _ = ‖u‖ := one_mul _
      _ ≤ C := (le_max_left ‖u‖ ‖v‖).trans hnorm_uv
  rw [Prod.norm_def]
  exact max_le hlamu ((le_max_right ‖u‖ ‖v‖).trans hnorm_uv)

/-- The relative boundary $\overline{U} \setminus U$ in $X_1 \times X_2$ equals
`nehariBoundary K₁ D F T₁`. -/
theorem closure_nehariOpenSet_sdiff_eq_nehariBoundary {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (hD_closed : IsClosed D) (hT₁_cont : ContinuousOn T₁ (K₁ ×ˢ D))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁) (hF_cont : ContinuousOn F (K₁ ×ˢ K₁))
    (h1 : HasUniqueNehariScale K₁ D F T₁) (h2 : HasSphereScaleBounds K₁ D F T₁) :
    closure (nehariOpenSet K₁ D F T₁) \ nehariOpenSet K₁ D F T₁ =
      nehariBoundary K₁ D F T₁ := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨hcl, hnotU⟩
    have hKD_closed : IsClosed (K₁ ×ˢ D) := hK₁.isClosed.prod hD_closed
    have hpKD : (u, v) ∈ K₁ ×ˢ D :=
      closure_minimal (nehariOpenSet_subset hK₁ D F T₁) hKD_closed hcl
    have hle : u ≠ 0 ∧ nehariScale F T₁ u v ≤ 1 := by
      have h' := hnotU
      rw [mem_nehariOpenSet_iff_nehariScale_gt_one hK₁ h1 hpKD.1 hpKD.2] at h'
      push Not at h'
      exact h'
    obtain ⟨p_seq, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.1 hcl
    have hu_lim : Tendsto (fun k ↦ (p_seq k).1) atTop (𝓝 u) :=
      continuous_fst.continuousAt.tendsto.comp hp_lim
    have hev_ne : ∀ᶠ k in atTop, (p_seq k).1 ≠ 0 := hu_lim.eventually_ne hle.1
    have hev_gt : ∀ᶠ k in atTop, 1 < nehariScale F T₁ (p_seq k).1 (p_seq k).2 := by
      filter_upwards [hev_ne] with k hk0
      have hkKD : p_seq k ∈ K₁ ×ˢ D := nehariOpenSet_subset hK₁ D F T₁ (hp_mem k)
      rcases (mem_nehariOpenSet_iff_nehariScale_gt_one hK₁ h1 hkKD.1 hkKD.2).1
          (hp_mem k) with h0 | hgt
      · exact absurd h0 hk0
      · exact hgt
    have hev_punct : ∀ᶠ k in atTop, p_seq k ∈ (K₁ \ {(0 : X₁)}) ×ˢ D := by
      filter_upwards [hev_ne] with k hk0
      have hkKD : p_seq k ∈ K₁ ×ˢ D := nehariOpenSet_subset hK₁ D F T₁ (hp_mem k)
      exact ⟨⟨hkKD.1, hk0⟩, hkKD.2⟩
    have hs_lim : Tendsto (fun k ↦ nehariScale F T₁ (p_seq k).1 (p_seq k).2) atTop
        (𝓝 (nehariScale F T₁ u v)) :=
      ((continuousOn_nehariScale hK₁ hT₁_cont hT₁_maps hF_cont h1 h2)
        (u, v) ⟨⟨hpKD.1, hle.1⟩, hpKD.2⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hp_lim, hev_punct⟩)
    have hge : 1 ≤ nehariScale F T₁ u v :=
      ge_of_tendsto hs_lim (hev_gt.mono fun _ h ↦ h.le)
    exact ⟨hpKD.1, hle.1, hpKD.2, le_antisymm hle.2 hge⟩
  · intro hub
    refine ⟨?_, Set.disjoint_right.1 (nehariOpenSet_disjoint_nehariBoundary hK₁ h1) hub⟩
    let p_seq : ℕ → X₁ × X₂ := fun k ↦ ((1 - ((k : ℝ) + 2)⁻¹) • u, v)
    have hp_mem : ∀ k, p_seq k ∈ nehariOpenSet K₁ D F T₁ := fun k ↦ by
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      refine ⟨1 - ((k : ℝ) + 2)⁻¹, sub_nonneg.mpr hdiv_le, ?_, u, rfl, hub⟩
      linarith [inv_pos.mpr hk2]
    have hcoeff_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      have h1_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1 + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          simp [one_div, add_assoc]
      have hzero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        h1_lim.congr fun k ↦ by ring_nf
      simpa only [sub_zero] using tendsto_const_nhds.sub hzero
    have hu_seq_lim : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) • u) atTop (𝓝 u) := by
      simpa only [one_smul] using hcoeff_lim.smul (tendsto_const_nhds (x := u))
    have hp_lim : Tendsto p_seq atTop (𝓝 (u, v)) := by
      simpa only [nhds_prod_eq] using hu_seq_lim.prodMk (tendsto_const_nhds (x := v))
    exact mem_closure_of_tendsto hp_lim (Eventually.of_forall hp_mem)

/-- The frontier of $U$ in the subspace topology of $K_1 \times D$ maps onto
`nehariBoundary K₁ D F T₁`. -/
theorem frontier_nehariOpenSet_eq_nehariBoundary {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] {K₁ : Set X₁} {D : Set X₂}
    {F : X₁ × X₁ → ℝ} {T₁ : X₁ × X₂ → X₁} (hK₁ : IsNondegenerateCone K₁)
    (hD_closed : IsClosed D) (hT₁_cont : ContinuousOn T₁ (K₁ ×ˢ D))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁) (hF_cont : ContinuousOn F (K₁ ×ˢ K₁))
    (h1 : HasUniqueNehariScale K₁ D F T₁) (h2 : HasSphereScaleBounds K₁ D F T₁) :
    ((↑) : ↥(K₁ ×ˢ D) → X₁ × X₂) ''
        frontier ((Subtype.val : ↥(K₁ ×ˢ D) → X₁ × X₂) ⁻¹' nehariOpenSet K₁ D F T₁) =
      nehariBoundary K₁ D F T₁ := by
  let O : Set (X₁ × X₂) := nehariOpenSet K₁ D F T₁
  let Usub : Set ↥(K₁ ×ˢ D) := (Subtype.val : ↥(K₁ ×ˢ D) → X₁ × X₂) ⁻¹' O
  have hO_sub : O ⊆ K₁ ×ˢ D := nehariOpenSet_subset hK₁ D F T₁
  have hO_open : IsOpen Usub := isOpen_nehariOpenSet hK₁ hT₁_cont hT₁_maps hF_cont h1 h2
  have himg_U : ((↑) : ↥(K₁ ×ˢ D) → X₁ × X₂) '' Usub = O := by
    rw [Subtype.image_preimage_val, inter_eq_right.2 hO_sub]
  have hC_emb : IsClosedEmbedding ((↑) : ↥(K₁ ×ˢ D) → X₁ × X₂) :=
    (hK₁.isClosed.prod hD_closed).isClosedEmbedding_subtypeVal
  have himg_cl : ((↑) : ↥(K₁ ×ˢ D) → X₁ × X₂) '' closure Usub = closure O := by
    apply Subset.antisymm
    · rw [← himg_U]
      exact image_closure_subset_closure_image continuous_subtype_val
    · exact closure_minimal (himg_U ▸ image_mono subset_closure)
        (hC_emb.isClosed_iff_image_isClosed.1 isClosed_closure)
  rw [frontier, hO_open.interior_eq, image_sdiff Subtype.val_injective, himg_cl, himg_U]
  exact closure_nehariOpenSet_sdiff_eq_nehariBoundary hK₁ hD_closed hT₁_cont hT₁_maps hF_cont h1 h2

end ContinuityAndTopology

section NehariSchauderTheorem

/-- **Nehari--Schauder fixed-point theorem**: let $K_1 \subseteq X_1$ be a non-degenerate cone
and $D \subseteq X_2$ a nonempty, bounded, closed, convex subset of real normed spaces. Suppose
$T = (T_1, T_2) : K_1 \times D \to K_1 \times D$ is completely continuous and $\mathcal{F} :
K_1 \times K_1 \to \mathbb{R}$ is continuous with the scaling-zero property. Under the Nehari
scale existence/uniqueness condition `(h1)` and uniform sphere scale bounds `(h2)`, $(T_1, T_2)$
admits a fixed point $(u, v) \in K_1 \times D$ with either $u = 0$ or $(u, v) \in U_b$; in
particular, if $(T_1, T_2)$ has no fixed point $(0, \bar{v})$ with $\bar{v} \in D$, then
$(u, v) \in U_b$. -/
theorem exists_fixedPoint_nehariSchauder {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} {D : Set X₂} {T₁ : X₁ × X₂ → X₁} {T₂ : X₁ × X₂ → X₂} {F : X₁ × X₁ → ℝ}
    (hK₁ : IsNondegenerateCone K₁) (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hT_cc : FixedPoint.IsCompletelyContinuousOn (fun p ↦ (T₁ p, T₂ p)) (K₁ ×ˢ D))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁) (hT₂_maps : MapsTo T₂ (K₁ ×ˢ D) D)
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (hF_prop : HasScalingZeroProperty K₁ F)
    (h1 : HasUniqueNehariScale K₁ D F T₁) (h2 : HasSphereScaleBounds K₁ D F T₁) :
    ∃ u ∈ K₁, ∃ v ∈ D, T₁ (u, v) = u ∧ T₂ (u, v) = v ∧
      (u = 0 ∨ (u, v) ∈ nehariBoundary K₁ D F T₁) ∧
      ((∀ v' ∈ D, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v') →
        (u, v) ∈ nehariBoundary K₁ D F T₁) := by
  obtain ⟨ω, hω⟩ := hD_ne
  let C : Set (X₁ × X₂) := K₁ ×ˢ D
  let Usub : Set ↥C := (Subtype.val : ↥C → X₁ × X₂) ⁻¹' nehariOpenSet K₁ D F T₁
  let H : (X₁ × X₂) × ℝ → X₁ × X₂ := fun q ↦ (q.2 • T₁ q.1, q.2 • T₂ q.1 + (1 - q.2) • ω)
  have hT₁_cont : ContinuousOn T₁ C := continuous_fst.comp_continuousOn hT_cc.continuousOn
  have hT₂_cont : ContinuousOn T₂ C := continuous_snd.comp_continuousOn hT_cc.continuousOn
  have hC_closed : IsClosed C := hK₁.isClosed.prod hD_closed
  have hC_conv : Convex ℝ C := hK₁.convex.prod hD_conv
  have hU : IsOpen Usub := isOpen_nehariOpenSet hK₁ hT₁_cont hT₁_maps hF_cont h1 h2
  have hcl_sub_C : (Subtype.val : ↥C → X₁ × X₂) '' closure Usub ⊆ C :=
    Subtype.coe_image_subset C (closure Usub)
  have hH_cont : ContinuousOn H ((Subtype.val '' closure Usub) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1_cont : ContinuousOn (fun q : (X₁ × X₂) × ℝ ↦ q.2 • T₁ q.1)
        (C ×ˢ Set.Icc (0 : ℝ) 1) :=
      continuous_snd.continuousOn.smul
        (hT₁_cont.comp continuous_fst.continuousOn (prod_subset_preimage_fst C _))
    have h2_cont : ContinuousOn (fun q : (X₁ × X₂) × ℝ ↦ q.2 • T₂ q.1 + (1 - q.2) • ω)
        (C ×ˢ Set.Icc (0 : ℝ) 1) :=
      (continuous_snd.continuousOn.smul
        (hT₂_cont.comp continuous_fst.continuousOn (prod_subset_preimage_fst C _))).add
        ((continuous_const.sub continuous_snd).smul continuous_const).continuousOn
    exact (h1_cont.prodMk h2_cont).mono (prod_mono_left hcl_sub_C)
  have hH_maps : MapsTo H ((Subtype.val '' closure Usub) ×ˢ Set.Icc (0 : ℝ) 1) C := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    have hpC : p ∈ C := hcl_sub_C hp
    exact ⟨hK₁.smul_mem ht.1 (hT₁_maps hpC),
      hD_conv (hT₂_maps hpC) hω ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩
  have hH_comp :
      IsCompact (closure (H '' ((Subtype.val '' closure Usub) ×ˢ Set.Icc (0 : ℝ) 1))) := by
    let B : Set (X₁ × X₂) := closure (nehariOpenSet K₁ D F T₁)
    have hB_sub : B ⊆ C := closure_minimal (nehariOpenSet_subset hK₁ D F T₁) hC_closed
    have hB_bdd : Bornology.IsBounded B := (isBounded_nehariOpenSet hK₁ hD_bdd h1 h2).closure
    have hKT_comp : IsCompact (closure ((fun p ↦ (T₁ p, T₂ p)) '' B)) :=
      hT_cc.isCompact_closure_image hB_sub hB_bdd
    let φ : (X₁ × X₂) × ℝ → X₁ × X₂ :=
      fun q ↦ (q.2 • q.1.1, q.2 • q.1.2 + (1 - q.2) • ω)
    have hφ_cont : Continuous φ :=
      (continuous_snd.smul (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.smul (continuous_snd.comp continuous_fst)).add
          ((continuous_const.sub continuous_snd).smul continuous_const))
    let KH : Set (X₁ × X₂) := φ '' (closure ((fun p ↦ (T₁ p, T₂ p)) '' B) ×ˢ Set.Icc (0 : ℝ) 1)
    have hKH_comp : IsCompact KH := (hKT_comp.prod isCompact_Icc).image hφ_cont
    have himg_U : (Subtype.val : ↥C → X₁ × X₂) '' Usub = nehariOpenSet K₁ D F T₁ := by
      rw [Subtype.image_preimage_val, inter_eq_right.2 (nehariOpenSet_subset hK₁ D F T₁)]
    have himg_cl_sub : (Subtype.val : ↥C → X₁ × X₂) '' closure Usub ⊆ B := by
      dsimp only [B]
      rw [← himg_U]
      exact image_closure_subset_closure_image continuous_subtype_val
    have hH_sub : H '' ((Subtype.val '' closure Usub) ×ˢ Set.Icc (0 : ℝ) 1) ⊆ KH := by
      rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      exact ⟨((T₁ p, T₂ p), t), ⟨subset_closure ⟨p, himg_cl_sub hp, rfl⟩, ht⟩, rfl⟩
    exact hKH_comp.of_isClosed_subset isClosed_closure (closure_minimal hH_sub hKH_comp.isClosed)
  by_cases hbdry : ∀ p ∈ frontier Usub, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (p.1, t) ≠ p.1
  · let u₀ : ↥C := ⟨((0 : X₁), ω), ⟨hK₁.zero_mem, hω⟩⟩
    have hu₀ : u₀ ∈ Usub := zero_mem_nehariOpenSet hK₁ h1 hω
    have hH1 : (fun x ↦ H (x, 1)) = fun x ↦ (T₁ x, T₂ x) := by
      ext x <;> simp [H]
    have hH0 : (fun x ↦ H (x, 0)) = fun _ ↦ u₀.1 := by
      ext x <;> simp [H, u₀]
    have hind : convexFixedPointIndex C (fun x ↦ (T₁ x, T₂ x)) Usub = 1 := by
      calc convexFixedPointIndex C (fun x ↦ (T₁ x, T₂ x)) Usub
          = convexFixedPointIndex C (fun x ↦ H (x, 1)) Usub := by rw [hH1]
        _ = convexFixedPointIndex C (fun x ↦ H (x, 0)) Usub :=
          convexFixedPointIndex_homotopy hC_closed hC_conv hU hH_cont hH_maps hH_comp hbdry
        _ = convexFixedPointIndex C (fun _ ↦ u₀.1) Usub := by rw [hH0]
        _ = 1 := convexFixedPointIndex_const_of_mem hC_conv hU hu₀
    have hT_maps_U : MapsTo (fun x ↦ (T₁ x, T₂ x)) (Subtype.val '' Usub) C := by
      intro x hx
      have hxC : x ∈ C := Subtype.coe_image_subset C Usub hx
      exact ⟨hT₁_maps hxC, hT₂_maps hxC⟩
    obtain ⟨p, hpU, hp_fix⟩ :=
      exists_fixedPoint_of_convexFixedPointIndex_ne_zero hT_maps_U (hind ▸ one_ne_zero)
    have hT₁_eq : T₁ p.1 = p.1.1 := (congrArg Prod.fst hp_fix).symm
    have hT₂_eq : T₂ p.1 = p.1.2 := (congrArg Prod.snd hp_fix).symm
    have hp1_zero : p.1.1 = 0 := by
      by_contra hp1_ne
      have hF0 : F (T₁ p.1, p.1.1) = 0 := by
        rw [hT₁_eq]
        exact hF_prop.apply_self p.2.1 hp1_ne
      have hp_bd : p.1 ∈ nehariBoundary K₁ D F T₁ :=
        (mem_nehariBoundary_iff_zero h1).2 ⟨p.2.1, hp1_ne, p.2.2, hF0⟩
      exact Set.disjoint_left.1 (nehariOpenSet_disjoint_nehariBoundary hK₁ h1) hpU hp_bd
    refine ⟨p.1.1, p.2.1, p.1.2, p.2.2, hT₁_eq, hT₂_eq, Or.inl hp1_zero, fun hno0 ↦ ?_⟩
    exfalso
    have hpair : p.1 = (0, p.1.2) := Prod.ext hp1_zero rfl
    have h10 : T₁ (0, p.1.2) = 0 := by
      calc T₁ (0, p.1.2) = T₁ p.1 := congrArg T₁ hpair.symm
        _ = p.1.1 := hT₁_eq
        _ = 0 := hp1_zero
    have h20 : T₂ (0, p.1.2) = p.1.2 := by
      calc T₂ (0, p.1.2) = T₂ p.1 := congrArg T₂ hpair.symm
        _ = p.1.2 := hT₂_eq
    rcases hno0 p.1.2 p.2.2 with hne1 | hne2
    · exact hne1 h10
    · exact hne2 h20
  · push Not at hbdry
    obtain ⟨p, hp_fr, t, ht, hp_eq⟩ := hbdry
    have hp_bd : p.1 ∈ nehariBoundary K₁ D F T₁ := by
      rw [← frontier_nehariOpenSet_eq_nehariBoundary hK₁ hD_closed hT₁_cont hT₁_maps hF_cont h1 h2]
      exact ⟨p, hp_fr, rfl⟩
    obtain ⟨hp1_K, hp1_ne, hp2_D, _⟩ := (mem_nehariBoundary_iff).1 hp_bd
    have hfst : t • T₁ p.1 = p.1.1 := congrArg Prod.fst hp_eq
    have hsnd : t • T₂ p.1 + (1 - t) • ω = p.1.2 := congrArg Prod.snd hp_eq
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hfst
      exact hp1_ne hfst.symm
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hT₁_inv : T₁ p.1 = t⁻¹ • p.1.1 := by
      rw [← hfst, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    have hF0 : F (t⁻¹ • p.1.1, p.1.1) = 0 := by
      rw [← hT₁_inv]
      exact ((mem_nehariBoundary_iff_zero h1).1 hp_bd).2.2.2
    have ht_inv_one : t⁻¹ = 1 := (hF_prop p.1.1 hp1_K hp1_ne t⁻¹ (inv_pos.mpr ht_pos)).1 hF0
    have ht1 : t = 1 := inv_eq_one.mp ht_inv_one
    have hT₁_eq : T₁ p.1 = p.1.1 := by
      simpa only [ht1, one_smul] using hfst
    have hT₂_eq : T₂ p.1 = p.1.2 := by
      simpa only [ht1, one_smul, sub_self, zero_smul, add_zero] using hsnd
    exact ⟨p.1.1, hp1_K, p.1.2, hp2_D, hT₁_eq, hT₂_eq, Or.inr hp_bd, fun _ ↦ hp_bd⟩

/-- Variant of the Nehari--Schauder theorem taking componentwise complete continuity hypotheses
on $T_1$ and $T_2$. -/
theorem exists_fixedPoint_nehariSchauder_of_components {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} {D : Set X₂} {T₁ : X₁ × X₂ → X₁} {T₂ : X₁ × X₂ → X₂} {F : X₁ × X₁ → ℝ}
    (hK₁ : IsNondegenerateCone K₁) (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hT₁_cc : FixedPoint.IsCompletelyContinuousOn T₁ (K₁ ×ˢ D))
    (hT₂_cc : FixedPoint.IsCompletelyContinuousOn T₂ (K₁ ×ˢ D))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁) (hT₂_maps : MapsTo T₂ (K₁ ×ˢ D) D)
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (hF_prop : HasScalingZeroProperty K₁ F)
    (h1 : HasUniqueNehariScale K₁ D F T₁) (h2 : HasSphereScaleBounds K₁ D F T₁) :
    ∃ u ∈ K₁, ∃ v ∈ D, T₁ (u, v) = u ∧ T₂ (u, v) = v ∧
      (u = 0 ∨ (u, v) ∈ nehariBoundary K₁ D F T₁) ∧
      ((∀ v' ∈ D, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v') →
        (u, v) ∈ nehariBoundary K₁ D F T₁) :=
  exists_fixedPoint_nehariSchauder hK₁ hD_ne hD_bdd hD_closed hD_conv
    (isCompletelyContinuousOn_prodMk hT₁_cc hT₂_cc) hT₁_maps hT₂_maps hF_cont hF_prop h1 h2

/-- Nehari-boundary localization form of the Nehari--Schauder theorem when $(T_1, T_2)$ has no
fixed point of the form $(0, \bar{v})$ with $\bar{v} \in D$. -/
theorem exists_fixedPoint_nehariBoundary_nehariSchauder {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {K₁ : Set X₁} {D : Set X₂} {T₁ : X₁ × X₂ → X₁} {T₂ : X₁ × X₂ → X₂} {F : X₁ × X₁ → ℝ}
    (hK₁ : IsNondegenerateCone K₁) (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hT_cc : FixedPoint.IsCompletelyContinuousOn (fun p ↦ (T₁ p, T₂ p)) (K₁ ×ˢ D))
    (hT₁_maps : MapsTo T₁ (K₁ ×ˢ D) K₁) (hT₂_maps : MapsTo T₂ (K₁ ×ˢ D) D)
    (hF_cont : ContinuousOn F (K₁ ×ˢ K₁)) (hF_prop : HasScalingZeroProperty K₁ F)
    (h1 : HasUniqueNehariScale K₁ D F T₁) (h2 : HasSphereScaleBounds K₁ D F T₁)
    (hno0 : ∀ v' ∈ D, T₁ (0, v') ≠ 0 ∨ T₂ (0, v') ≠ v') :
    ∃ u ∈ K₁, ∃ v ∈ D, T₁ (u, v) = u ∧ T₂ (u, v) = v ∧ (u, v) ∈ nehariBoundary K₁ D F T₁ := by
  obtain ⟨u, hu, v, hv, hT₁, hT₂, -, hloc⟩ := exists_fixedPoint_nehariSchauder hK₁ hD_ne hD_bdd
    hD_closed hD_conv hT_cc hT₁_maps hT₂_maps hF_cont hF_prop h1 h2
  exact ⟨u, hu, v, hv, hT₁, hT₂, hloc hno0⟩

end NehariSchauderTheorem

end Papers.arxiv_2512_05054
