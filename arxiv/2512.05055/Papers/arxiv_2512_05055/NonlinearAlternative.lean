module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Section 1: Complete Continuity, Nondegenerate Cones, and the Nonlinear Alternative

This module formalizes complete continuity, nondegenerate cones (wedges), and the Leray–Schauder
nonlinear alternative on convex subsets of real Banach spaces from Section 1 and Section 2.1 of
Radu Precup and Andrei Stan, *A Nehari manifold method for nonvariational problems*
(`arXiv:2512.05055`), proved under standard Lean axioms via Urysohn truncation, Schauder polytope
projections, Mazur's precompactness theorem, and the Fan–Glicksberg fixed-point theorem.

## Main declarations

- `Papers.«arxiv-2512.05055».IsCompletelyContinuousOn`: complete continuity of an operator on a
  subset.
- `Papers.«arxiv-2512.05055».IsNondegenerateCone`: nondegenerate closed convex cones (wedges).
- `Papers.«arxiv-2512.05055».nonlinear_alternative`,
  `Papers.«arxiv-2512.05055».nonlinear_alternative_closed`: Leray–Schauder nonlinear alternative on
  convex subsets of real Banach spaces.

## Source correspondence

- `sn-article.tex`, lines 327–339 (`\label{tna}`):
  `nonlinear_alternative`, `nonlinear_alternative_closed`.
- `sn-article.tex`, lines 359–373 (cones and complete continuity):
  `IsCompletelyContinuousOn`, `IsNondegenerateCone`.

-/

public section

namespace Papers.arxiv_2512_05055

open Filter Set Topology

/-! ### 2. Complete Continuity and Nondegenerate Cones -/

/-- Complete continuity of an operator $T : X \to Y$ on a subset $S \subseteq X$: $T$ is continuous
on $S$ and maps every bounded subset $B \subseteq S$ into a set with compact closure in $Y$. -/
@[expose] def IsCompletelyContinuousOn {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) (S : Set X) : Prop :=
  ContinuousOn T S ∧ ∀ B, B ⊆ S → Bornology.IsBounded B → IsCompact (closure (T '' B))

/-- Definitional unfolding of `IsCompletelyContinuousOn`. -/
lemma isCompletelyContinuousOn_def {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) (S : Set X) :
    IsCompletelyContinuousOn T S =
      (ContinuousOn T S ∧ ∀ B, B ⊆ S → Bornology.IsBounded B → IsCompact (closure (T '' B))) := by
  rfl

/-- Characterization of `IsCompletelyContinuousOn`. -/
@[simp, grind =]
lemma isCompletelyContinuousOn_iff {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {T : X → Y} {S : Set X} :
    IsCompletelyContinuousOn T S ↔
      ContinuousOn T S ∧ ∀ B, B ⊆ S → Bornology.IsBounded B → IsCompact (closure (T '' B)) := by
  rfl

/-- Continuity component of `IsCompletelyContinuousOn`. -/
lemma IsCompletelyContinuousOn.continuousOn {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {T : X → Y} {S : Set X} (h : IsCompletelyContinuousOn T S) :
    ContinuousOn T S :=
  h.1

/-- Relative compactness component of `IsCompletelyContinuousOn`. -/
lemma IsCompletelyContinuousOn.isCompact_closure_image {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {T : X → Y} {S B : Set X} (h : IsCompletelyContinuousOn T S)
    (hBS : B ⊆ S) (hB : Bornology.IsBounded B) :
    IsCompact (closure (T '' B)) :=
  h.2 B hBS hB

/-- On a bounded set $S$, complete continuity reduces to continuity on $S$ together with
compactness of $\overline{T(S)}$. -/
lemma isCompletelyContinuousOn_iff_of_isBounded {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {T : X → Y} {S : Set X} (hS : Bornology.IsBounded S) :
    IsCompletelyContinuousOn T S ↔ ContinuousOn T S ∧ IsCompact (closure (T '' S)) :=
  ⟨fun h ↦ ⟨h.1, h.2 S Subset.rfl hS⟩, fun h ↦
    ⟨h.1, fun _ hBS _ ↦ h.2.of_isClosed_subset isClosed_closure (closure_mono (image_mono hBS))⟩⟩

/-- Restriction of `IsCompletelyContinuousOn` to a subset. -/
lemma IsCompletelyContinuousOn.mono {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {T : X → Y} {S₁ S₂ : Set X} (h : IsCompletelyContinuousOn T S₂) (hsub : S₁ ⊆ S₂) :
    IsCompletelyContinuousOn T S₁ :=
  ⟨h.1.mono hsub, fun B hBS₁ hB ↦ h.2 B (hBS₁.trans hsub) hB⟩

/-- Congruence of `IsCompletelyContinuousOn` for operators agreeing on $S$. -/
lemma IsCompletelyContinuousOn.congr {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {T₁ T₂ : X → Y} {S : Set X} (h : IsCompletelyContinuousOn T₁ S) (heq : EqOn T₁ T₂ S) :
    IsCompletelyContinuousOn T₂ S :=
  ⟨h.1.congr heq.symm, fun B hBS hB ↦ by
    rw [← (heq.mono hBS).image_eq]
    exact h.2 B hBS hB⟩

/-- Post-composition of a completely continuous operator with a continuous map into a Hausdorff
space remains completely continuous. -/
lemma ContinuousOn.comp_isCompletelyContinuousOn {X Y Z : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z] {T : X → Y} {g : Y → Z} {S : Set X}
    {S' : Set Y} (hg : ContinuousOn g S') (hT : IsCompletelyContinuousOn T S)
    (hmaps : closure (T '' S) ⊆ S') :
    IsCompletelyContinuousOn (g ∘ T) S := by
  refine ⟨hg.comp hT.1 fun x hx ↦ hmaps (subset_closure (mem_image_of_mem T hx)),
    fun B hBS hB ↦ ?_⟩
  have hclB : closure (T '' B) ⊆ S' := (closure_mono (image_mono hBS)).trans hmaps
  have hcpt : IsCompact (g '' closure (T '' B)) :=
    (hT.2 B hBS hB).image_of_continuousOn (hg.mono hclB)
  refine hcpt.of_isClosed_subset isClosed_closure ?_
  rw [image_comp]
  exact hcpt.isClosed.closure_subset_iff.mpr (image_mono subset_closure)

/-- Pre-composition of a completely continuous operator with a continuous bounded-set-preserving
map remains completely continuous. -/
lemma IsCompletelyContinuousOn.comp_continuousOn {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [TopologicalSpace Z] {f : X → Y} {T : Y → Z} {S : Set X} {S' : Set Y}
    (hT : IsCompletelyContinuousOn T S') (hf : ContinuousOn f S) (hmaps : MapsTo f S S')
    (hbdd : ∀ B, B ⊆ S → Bornology.IsBounded B → Bornology.IsBounded (f '' B)) :
    IsCompletelyContinuousOn (T ∘ f) S :=
  ⟨hT.1.comp hf hmaps, fun B hBS hB ↦ by
    rw [image_comp]
    exact hT.2 (f '' B) (hmaps.mono_left hBS).image_subset (hbdd B hBS hB)⟩

/-- A nondegenerate cone (wedge) $K \subseteq X$ in a real normed space: $K$ is closed, convex,
closed under nonnegative scalar multiplication, and contains at least one nonzero vector. Note that
this definition allows $K = X$ when $X$ is nontrivial. -/
@[expose] def IsNondegenerateCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (∀ c : ℝ, 0 ≤ c → MapsTo (c • ·) K K) ∧ (K \ {0}).Nonempty

/-- Definitional unfolding of `IsNondegenerateCone`. -/
lemma isNondegenerateCone_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X) :
    IsNondegenerateCone K =
      (IsClosed K ∧ Convex ℝ K ∧ (∀ c : ℝ, 0 ≤ c → MapsTo (c • ·) K K) ∧ (K \ {0}).Nonempty) := by
  rfl

/-- Characterization of `IsNondegenerateCone`. -/
@[simp, grind =]
lemma isNondegenerateCone_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} :
    IsNondegenerateCone K ↔
      IsClosed K ∧ Convex ℝ K ∧ (∀ c : ℝ, 0 ≤ c → MapsTo (c • ·) K K) ∧ (K \ {0}).Nonempty := by
  rfl

/-- A nondegenerate cone is closed. -/
lemma IsNondegenerateCone.isClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (h : IsNondegenerateCone K) : IsClosed K :=
  h.1

/-- A nondegenerate cone is convex. -/
lemma IsNondegenerateCone.convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (h : IsNondegenerateCone K) : Convex ℝ K :=
  h.2.1

/-- A nondegenerate cone is closed under nonnegative scalar multiplication. -/
lemma IsNondegenerateCone.smul_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (h : IsNondegenerateCone K) {c : ℝ} (hc : 0 ≤ c) {x : X} (hx : x ∈ K) : c • x ∈ K :=
  h.2.2.1 c hc hx

/-- Every nondegenerate cone contains a nonzero element. -/
lemma IsNondegenerateCone.diff_zero_nonempty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (h : IsNondegenerateCone K) : (K \ {0}).Nonempty :=
  h.2.2.2

/-- Every nondegenerate cone contains $0$. -/
lemma IsNondegenerateCone.zero_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (h : IsNondegenerateCone K) : (0 : X) ∈ K := by
  obtain ⟨v, hvK, -⟩ := h.2.2.2
  simpa using h.smul_mem le_rfl hvK

/-- Every nondegenerate cone is closed under addition. -/
lemma IsNondegenerateCone.add_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (h : IsNondegenerateCone K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    h.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have htwo := h.smul_mem (show (0 : ℝ) ≤ 2 by norm_num) hmid
  rwa [smul_add, smul_smul, smul_smul, (by norm_num : (2 : ℝ) * (1 / 2) = 1), one_smul,
    one_smul] at htwo

/-- The whole space `Set.univ` is a nondegenerate cone whenever $X$ is nontrivial. -/
lemma isNondegenerateCone_univ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] : IsNondegenerateCone (Set.univ : Set X) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact ⟨isClosed_univ, convex_univ, fun _ _ ↦ mapsTo_univ _ _, ⟨v, trivial, hv⟩⟩

/-! ### 3. Leray–Schauder Nonlinear Alternative on Convex Sets -/

/-- Continuity of a finite sum of continuous functions into a topological additive monoid. -/
private lemma continuous_finset_sum_local {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Schauder fixed-point lemma for a continuous map $F : K \to K_0$ on a convex subset $K$ of a
real Banach space taking values in a nonempty compact subset $K_0 \subseteq K$, proved from
`exists_isFixedPt_of_locallyConvexSpace` via Schauder polytope projections and Mazur's
precompactness theorem. -/
private lemma schauder_fixedPt_of_mapsTo_compact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {K K₀ : Set X} (hK : Convex ℝ K) (hK₀_sub : K₀ ⊆ K)
    (hK₀_ne : K₀.Nonempty) (hK₀_cpt : IsCompact K₀) {F : X → X} (hF_cont : ContinuousOn F K)
    (hF_maps : MapsTo F K K₀) :
    ∃ y ∈ K₀, F y = y := by
  let M : Set X := closure (convexHull ℝ K₀)
  have hM_cpt : IsCompact M :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨hK₀_cpt.totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩
  have hex_approx : ∀ n : ℕ, ∃ x ∈ M ∩ K, dist (F x) x ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨s, hsK₀, hs_cov⟩ :=
      hK₀_cpt.elim_nhds_subcover (fun z ↦ Metric.ball z ε) fun z _ ↦ Metric.ball_mem_nhds z hε
    have hs_ne : s.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hK₀_ne
      obtain ⟨z, hzs, -⟩ := mem_iUnion₂.mp (hs_cov hy₀)
      exact ⟨z, hzs⟩
    let w : X → X → ℝ := fun z y ↦ max 0 (ε - dist y z)
    have hw_cont : ∀ z, Continuous (w z) := fun _ ↦
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hw_nn : ∀ z y, 0 ≤ w z y := fun _ _ ↦ le_max_left _ _
    let W : X → ℝ := fun y ↦ ∑ z ∈ s, w z y
    have hW_cont : Continuous W := continuous_finset_sum_local s fun z _ ↦ hw_cont z
    have hW_pos : ∀ y ∈ K₀, 0 < W y := fun y hy ↦ by
      obtain ⟨z₀, hz₀s, hyz₀⟩ := mem_iUnion₂.mp (hs_cov hy)
      exact lt_of_lt_of_le (lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hyz₀)))
        (Finset.single_le_sum (fun z _ ↦ hw_nn z y) hz₀s)
    let P : X → X := fun y ↦ s.centerMass (fun z ↦ w z y) id
    have hP_cont : ContinuousOn P K₀ := by
      change ContinuousOn (fun y ↦ (W y)⁻¹ • ∑ z ∈ s, w z y • z) K₀
      refine (ContinuousOn.inv₀ hW_cont.continuousOn fun y hy ↦ (hW_pos y hy).ne').smul ?_
      exact (continuous_finset_sum_local s fun z _ ↦ (hw_cont z).smul continuous_const).continuousOn
    let D : Set X := convexHull ℝ (s : Set X)
    have hs_sub_K₀ : (s : Set X) ⊆ K₀ := fun z hz ↦ hsK₀ z hz
    have hD_sub_K : D ⊆ K := convexHull_min (hs_sub_K₀.trans hK₀_sub) hK
    have hD_sub_M : D ⊆ M := (convexHull_mono hs_sub_K₀).trans subset_closure
    have hP_maps : MapsTo P K₀ D := fun y hy ↦
      s.centerMass_mem_convexHull (fun z _ ↦ hw_nn z y) (hW_pos y hy) fun _ hz ↦ hz
    obtain ⟨x, hxD, hx_fix⟩ := exists_isFixedPt_of_locallyConvexSpace
      (Finset.coe_nonempty.mpr hs_ne).convexHull (s.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ℝ (s : Set X))
      (hP_cont.comp (hF_cont.mono hD_sub_K) (hF_maps.mono_left hD_sub_K))
      (hP_maps.comp (hF_maps.mono_left hD_sub_K))
    refine ⟨x, ⟨hD_sub_M hxD, hD_sub_K hxD⟩, ?_⟩
    have hWy : 0 < W (F x) := hW_pos (F x) (hF_maps (hD_sub_K hxD))
    have hfx_eq : x = (W (F x))⁻¹ • ∑ z ∈ s, w z (F x) • z := hx_fix.symm
    have hdiff : x - F x = ∑ z ∈ s, ((W (F x))⁻¹ * w z (F x)) • (z - F x) := by
      nth_rw 1 [hfx_eq]; rw [Finset.smul_sum]
      have hsum1 : (∑ z ∈ s, (W (F x))⁻¹ * w z (F x)) = 1 := by
        rw [← Finset.mul_sum, inv_mul_cancel₀ hWy.ne']
      conv_lhs => rhs; rw [← one_smul ℝ (F x), ← hsum1, Finset.sum_smul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [smul_sub, smul_smul]
    rw [dist_comm, dist_eq_norm, hdiff]
    calc
      ‖∑ z ∈ s, ((W (F x))⁻¹ * w z (F x)) • (z - F x)‖
          ≤ ∑ z ∈ s, ‖((W (F x))⁻¹ * w z (F x)) • (z - F x)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ s, ((W (F x))⁻¹ * w z (F x)) * ε := Finset.sum_le_sum fun z _ ↦ by
        have hcoeff_nn : 0 ≤ (W (F x))⁻¹ * w z (F x) :=
          mul_nonneg (inv_nonneg.mpr hWy.le) (hw_nn z (F x))
        rw [norm_smul, Real.norm_of_nonneg hcoeff_nn, ← dist_eq_norm, dist_comm]
        rcases lt_or_ge (dist (F x) z) ε with hlt | hge
        · exact mul_le_mul_of_nonneg_left hlt.le hcoeff_nn
        · simp [w, max_eq_left (sub_nonpos.mpr hge)]
      _ = ε := by rw [← Finset.sum_mul, ← Finset.mul_sum, inv_mul_cancel₀ hWy.ne', one_mul]
  choose x hxMK hx_dist using hex_approx
  obtain ⟨y, _, φ, hφ_mono, hx_tend⟩ := hM_cpt.tendsto_subseq fun n ↦ (hxMK n).1
  have hdist_zero : Tendsto (fun n ↦ dist (F (x (φ n))) (x (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hx_dist (φ n))
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hFx_tend : Tendsto (fun n ↦ F (x (φ n))) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero] at hx_tend ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ (x (φ n)) _) ?_
    simpa using hdist_zero.add hx_tend
  have hyK₀ : y ∈ K₀ :=
    hK₀_cpt.isClosed.mem_of_tendsto hFx_tend (Eventually.of_forall fun n ↦ hF_maps (hxMK (φ n)).2)
  have hFx_tend' : Tendsto (fun n ↦ F (x (φ n))) atTop (𝓝 (F y)) :=
    (hF_cont y (hK₀_sub hyK₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_tend, Eventually.of_forall fun n ↦ (hxMK (φ n)).2⟩)
  exact ⟨y, hyK₀, tendsto_nhds_unique hFx_tend' hFx_tend⟩

/-- **Nonlinear alternative** (Leray–Schauder type) on a convex subset $K$ of a real Banach space
$X$: let $U \subseteq K$ be relatively open in $K$, bounded, with $0 \in U$, and let
$T : \overline{U} \cap K \to K$ be continuous with $\overline{T(\overline{U} \cap K)} \cap K$
compact. Then either $T$ has a fixed point in $\overline{U} \cap K$, or there exist
$x \in (\overline{U} \cap K) \setminus U$ and $\lambda \in (0, 1)$ such that $x = \lambda T(x)$. -/
theorem nonlinear_alternative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K U : Set X} (hK : Convex ℝ K) (hUK : U ⊆ K) (hU_open : IsOpen ((↑) ⁻¹' U : Set K))
    (hU_bdd : Bornology.IsBounded U) (h0U : (0 : X) ∈ U) {T : X → X}
    (hTK : MapsTo T (closure U ∩ K) K) (hT_cont : ContinuousOn T (closure U ∩ K))
    (hT_cpt : IsCompact (closure (T '' (closure U ∩ K)) ∩ K)) :
    (∃ x ∈ closure U ∩ K, T x = x) ∨
      (∃ x ∈ (closure U ∩ K) \ U, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, x = lam • T x) := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact Or.inl ⟨0, ⟨subset_closure h0U, hUK h0U⟩, Subsingleton.elim _ _⟩
  by_contra! hnot
  rcases hnot with ⟨hno_fix, hno_eig⟩
  let C : Set X := closure (T '' (closure U ∩ K)) ∩ K
  have h0_clUK : (0 : X) ∈ closure U ∩ K := ⟨subset_closure h0U, hUK h0U⟩
  have hTC : MapsTo T (closure U ∩ K) C := fun x hx ↦
    ⟨subset_closure (mem_image_of_mem T hx), hTK hx⟩
  let K₀ : Set X := (fun p : ℝ × X ↦ p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ C)
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_Icc.prod hT_cpt).image (continuous_fst.smul continuous_snd)
  have h0K₀ : (0 : X) ∈ K₀ := ⟨(0, T 0), ⟨⟨le_rfl, zero_le_one⟩, hTC h0_clUK⟩, zero_smul ℝ (T 0)⟩
  have hK₀_sub : K₀ ⊆ K := by
    rintro _ ⟨⟨t, c⟩, ⟨ht, hc⟩, rfl⟩
    simpa using hK (hUK h0U) hc.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let A : Set X := {x ∈ closure U ∩ K | ∃ lam ∈ Set.Icc (0 : ℝ) 1, x = lam • T x}
  have hA_ne : A.Nonempty := ⟨0, h0_clUK, 0, ⟨le_rfl, zero_le_one⟩, (zero_smul ℝ (T 0)).symm⟩
  have hA_sub_K₀ : A ⊆ K₀ := fun x ⟨hx, lam, hlam, hxeq⟩ ↦ ⟨(lam, T x), ⟨hlam, hTC hx⟩, hxeq.symm⟩
  have hA_cpt : IsCompact A := by
    rw [isCompact_iff_isSeqCompact]
    intro u hu
    choose hu_cl lam hlam hu_eq using hu
    obtain ⟨x, hxK₀, φ₁, hφ₁, hu_tend⟩ :=
      hK₀_cpt.isSeqCompact fun n ↦ hA_sub_K₀ ⟨hu_cl n, lam n, hlam n, hu_eq n⟩
    obtain ⟨l, hl, φ₂, hφ₂, hlam_tend⟩ := isCompact_Icc.isSeqCompact fun n ↦ hlam (φ₁ n)
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have huψ_tend : Tendsto (u ∘ ψ) atTop (𝓝 x) := hu_tend.comp hφ₂.tendsto_atTop
    have hx_clUK : x ∈ closure U ∩ K :=
      ⟨isClosed_closure.mem_of_tendsto huψ_tend (Eventually.of_forall fun n ↦ (hu_cl (ψ n)).1),
        hK₀_sub hxK₀⟩
    have hTu_tend : Tendsto (fun n ↦ T (u (ψ n))) atTop (𝓝 (T x)) :=
      (hT_cont x hx_clUK).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨huψ_tend, Eventually.of_forall fun n ↦ hu_cl (ψ n)⟩)
    have huψ_eq : (u ∘ ψ) = fun n ↦ lam (φ₁ (φ₂ n)) • T (u (ψ n)) := funext fun n ↦ hu_eq (ψ n)
    exact ⟨x, ⟨hx_clUK, l, hl, tendsto_nhds_unique huψ_tend (huψ_eq ▸ hlam_tend.smul hTu_tend)⟩,
      ψ, hφ₁.comp hφ₂, huψ_tend⟩
  have hA_sub_U : A ⊆ U := by
    rintro x ⟨hx_clUK, lam, hlam, hx_eq⟩
    by_contra hxU
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · exact hxU ((zero_smul ℝ (T x) ▸ hx_eq) ▸ h0U)
    · rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
      · exact hno_fix x hx_clUK (one_smul ℝ (T x) ▸ hx_eq).symm
      · exact hno_eig x ⟨hx_clUK, hxU⟩ lam ⟨hlam_pos, hlam_lt⟩ hx_eq
  obtain ⟨V₀, hV₀_open, hV₀K⟩ := isOpen_induced_iff.mp hU_open
  obtain ⟨R₀, hUR₀⟩ := hU_bdd.subset_ball (0 : X)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hUR : U ⊆ Metric.ball 0 R := hUR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let V : Set X := V₀ ∩ Metric.ball 0 R
  have hV_open : IsOpen V := hV₀_open.inter Metric.isOpen_ball
  have hVK_iff : ∀ x ∈ K, x ∈ V ↔ x ∈ U := fun x hxK ↦ by
    have hV₀_iff : x ∈ V₀ ↔ x ∈ U := Set.ext_iff.mp hV₀K ⟨x, hxK⟩
    exact ⟨fun hxV ↦ hV₀_iff.mp hxV.1, fun hxU ↦ ⟨hV₀_iff.mpr hxU, hUR hxU⟩⟩
  have hVc_ne : Vᶜ.Nonempty := by
    obtain ⟨x₁, hx₁⟩ := exists_ne (0 : X)
    have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
    refine ⟨(R / ‖x₁‖) • x₁, fun hmem ↦ ?_⟩
    have hlt : ‖(R / ‖x₁‖) • x₁‖ < R := by simpa [dist_zero_right] using hmem.2
    rw [norm_smul, Real.norm_of_nonneg (div_pos hR_pos hx₁_pos).le,
      div_mul_cancel₀ _ hx₁_pos.ne'] at hlt
    exact lt_irrefl R hlt
  have hAVc : Disjoint A Vᶜ := Set.disjoint_left.mpr fun x hxA hxVc ↦
    hxVc ((hVK_iff x (hK₀_sub (hA_sub_K₀ hxA))).mpr (hA_sub_U hxA))
  let μ : X → ℝ := fun x ↦ Metric.infDist x Vᶜ / (Metric.infDist x A + Metric.infDist x Vᶜ)
  have hden_pos : ∀ x : X, 0 < Metric.infDist x A + Metric.infDist x Vᶜ := fun x ↦ by
    by_contra! hle
    have hdA : Metric.infDist x A = 0 :=
      le_antisymm (by linarith [Metric.infDist_nonneg (x := x) (s := Vᶜ)]) Metric.infDist_nonneg
    have hdVc : Metric.infDist x Vᶜ = 0 :=
      le_antisymm (by linarith [Metric.infDist_nonneg (x := x) (s := A)]) Metric.infDist_nonneg
    exact Set.disjoint_left.mp hAVc
      ((hA_cpt.isClosed.mem_iff_infDist_zero hA_ne).mpr hdA)
      ((hV_open.isClosed_compl.mem_iff_infDist_zero hVc_ne).mpr hdVc)
  have hμ_cont : Continuous μ :=
    (Metric.continuous_infDist_pt Vᶜ).div
      ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt Vᶜ))
      fun x ↦ (hden_pos x).ne'
  have hμ_mem : ∀ x : X, μ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨div_nonneg Metric.infDist_nonneg (hden_pos x).le,
      (div_le_one (hden_pos x)).mpr (by linarith [Metric.infDist_nonneg (x := x) (s := A)])⟩
  have hμ_eq_one : ∀ x ∈ A, μ x = 1 := fun x hxA ↦ by
    have hdA : Metric.infDist x A = 0 := (hA_cpt.isClosed.mem_iff_infDist_zero hA_ne).mp hxA
    have hdVc_ne : Metric.infDist x Vᶜ ≠ 0 := by linarith [hden_pos x]
    dsimp [μ]; rw [hdA, zero_add, div_self hdVc_ne]
  have hμ_eq_zero : ∀ x ∈ Vᶜ, μ x = 0 := fun x hxVc ↦ by
    have hdVc : Metric.infDist x Vᶜ = 0 :=
      (hV_open.isClosed_compl.mem_iff_infDist_zero hVc_ne).mp hxVc
    dsimp [μ]; rw [hdVc, zero_div]
  classical
  let F : X → X := fun x ↦ if x ∈ closure U then μ x • T x else 0
  have hF_maps : MapsTo F K K₀ := fun x hxK ↦ by
    dsimp [F]; split_ifs with hxcl
    · exact ⟨(μ x, T x), ⟨hμ_mem x, hTC ⟨hxcl, hxK⟩⟩, rfl⟩
    · exact h0K₀
  have hF_cont : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    let C₁ : Set K := Subtype.val ⁻¹' closure U
    let C₂ : Set K := Subtype.val ⁻¹' Vᶜ
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext ⟨x, hxK⟩
      simp only [C₁, C₂, mem_union, mem_preimage, mem_compl_iff, mem_univ, iff_true]
      exact if hxU : x ∈ U then Or.inl (subset_closure hxU)
        else Or.inr fun hxV ↦ hxU ((hVK_iff x hxK).mp hxV)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_closure.preimage continuous_subtype_val)
      (hV_open.isClosed_compl.preimage continuous_subtype_val)
    · refine ((hμ_cont.comp continuous_subtype_val).continuousOn.smul
        (hT_cont.comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨hx, x.2⟩)).congr fun x hx ↦ ?_
      simp [F, show x.1 ∈ closure U from hx]
    · refine (continuousOn_const (c := (0 : X))).congr fun x hx ↦ ?_
      have h0 : μ x.1 = 0 := hμ_eq_zero x.1 hx
      dsimp [F]; split_ifs <;> simp [h0]
  obtain ⟨y, hyK₀, hy_fix⟩ :=
    schauder_fixedPt_of_mapsTo_compact hK hK₀_sub ⟨0, h0K₀⟩ hK₀_cpt hF_cont hF_maps
  have hyK : y ∈ K := hK₀_sub hyK₀
  have hy_clU : y ∈ closure U := by
    by_contra hy_not
    have hy0 : y = 0 := by simpa [F, hy_not] using hy_fix.symm
    exact hy_not (hy0 ▸ subset_closure h0U)
  have hyF : μ y • T y = y := by simpa [F, hy_clU] using hy_fix
  have hyA : y ∈ A := ⟨⟨hy_clU, hyK⟩, μ y, hμ_mem y, hyF.symm⟩
  rw [hμ_eq_one y hyA, one_smul] at hyF
  exact hno_fix y ⟨hy_clU, hyK⟩ hyF

/-- **Nonlinear alternative on closed convex sets**: when $K \subseteq X$ is closed and convex,
$U \subseteq K$ is relatively open in $K$ and bounded with $0 \in U$, and $T : \overline{U} \to K$
is completely continuous on $\overline{U}$, either $T$ has a fixed point in $\overline{U}$ or
there exist $x \in \overline{U} \setminus U$ and $\lambda \in (0, 1)$ with $x = \lambda T(x)$. -/
theorem nonlinear_alternative_closed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K U : Set X} (hK_closed : IsClosed K) (hK : Convex ℝ K) (hUK : U ⊆ K)
    (hU_open : IsOpen ((↑) ⁻¹' U : Set K)) (hU_bdd : Bornology.IsBounded U) (h0U : (0 : X) ∈ U)
    {T : X → X} (hTK : MapsTo T (closure U) K) (hT : IsCompletelyContinuousOn T (closure U)) :
    (∃ x ∈ closure U, T x = x) ∨
      (∃ x ∈ closure U \ U, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, x = lam • T x) := by
  have hcl_inter : closure U ∩ K = closure U :=
    inter_eq_left.mpr (hK_closed.closure_subset_iff.mpr hUK)
  have hcpt : IsCompact (closure (T '' (closure U ∩ K)) ∩ K) := by
    rw [hcl_inter, inter_eq_left.mpr (hK_closed.closure_subset_iff.mpr hTK.image_subset)]
    exact hT.2 (closure U) Subset.rfl hU_bdd.closure
  simpa [hcl_inter] using nonlinear_alternative hK hUK hU_open hU_bdd h0U
    (hcl_inter.symm ▸ hTK) (hcl_inter.symm ▸ hT.1) hcpt

end Papers.arxiv_2512_05055
