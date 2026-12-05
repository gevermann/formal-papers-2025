module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Exposed

/-!
# Generalized Chaos Game, Hausdorff Space, and Optimal Ratio Foundations

Foundational metric-space, iterated-function-system (IFS), and optimal-ratio theory for the
Generalized Chaos Game (GCG) in convex polytopes: Hausdorff distance characterizations, GCG
contractions and attractors, optimal-ratio / non-overlapping predicates, uniqueness of the optimal
ratio, Open Set Condition bridge, and affine/isometry/dilation/translation transport.

## Main declarations

- **Hausdorff distance**: `directedHausdorffDist`, `infDist_attained_of_isCompact_nonempty`,
  `directedHausdorffDist_attained_of_isCompact_nonempty`,
  `hausdorffDist_eq_max_directedHausdorffDist`
- **GCG IFS & attractor**: `gcgStep`, `gcgOrbit`, `gcgIFS`, `continuous_of_contractingWith`,
  `isContractingSimilarity_gcgStep`, `contractingWith_gcgStep`, `continuous_gcgStep`,
  `contractingWith_nonemptyCompacts_map`, `isHyperbolicIFSWith_gcgIFS`, `isHyperbolicIFS_gcgIFS`,
  `contractingWith_hutchinsonOp_gcgIFS`, `gcgAttractor`, `vertex_mem_gcgAttractor`,
  `gcgAttractor_subset_of_convex_isClosed`, `iterate_gcg_antitone`, `gcgAttractor_le_iterate`
- **Optimal ratio & OSC**: `NoInteriorOverlap`, `RegionsTouch`, `IsOptimalRatio`,
  `AdjacentNoInteriorOverlap`, `AdjacentRegionsTouch`, `IsAdjacentOptimalRatio`,
  `not_disjoint_interior_of_nonempty_inter_lt`, `isOptimalRatio_unique`,
  `isAdjacentOptimalRatio_unique`, `satisfiesOSC_of_noInteriorOverlap`,
  `disjoint_interior_gcgAttractor_of_noInteriorOverlap`,
  `disjoint_interior_iterate_of_noInteriorOverlap`
- **Transport**: `noInteriorOverlap_image_affineIsometryEquiv`,
  `isOptimalRatio_image_affineIsometryEquiv`, `noInteriorOverlap_smul_pos`,
  `isOptimalRatio_smul_pos`, `noInteriorOverlap_vadd`, `isOptimalRatio_vadd`

## Source correspondence

Corresponds to `main.tex`, Sections 3–4 (Eq. (1), Defs. 1–6,
Lemmas 1–3, and Hutchinson iterates $W^n(B)$).
-/

public section

namespace Papers.arxiv_2505_18669

/-! ### 1. Metric-space and Hausdorff distance foundations -/

section Hausdorff

open Set Metric TopologicalSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Directed Hausdorff distance from `A` to `B`: $\sup_{x \in A} d(x, B)$. -/
@[expose] noncomputable def directedHausdorffDist (A B : Set X) : ℝ :=
  sSup ((fun x ↦ Metric.infDist x B) '' A)

/-- Definitional unfolding of `directedHausdorffDist`. -/
theorem directedHausdorffDist_def :
    (directedHausdorffDist : Set X → Set X → ℝ) =
      fun A B ↦ sSup ((fun x ↦ Metric.infDist x B) '' A) := rfl

/-- Evaluation form of `directedHausdorffDist`. -/
@[simp, grind =]
theorem directedHausdorffDist_apply (A B : Set X) :
    directedHausdorffDist A B = sSup ((fun x ↦ Metric.infDist x B) '' A) := rfl

/-- For a nonempty compact set `B`, `Metric.infDist x B` is attained at some `y ∈ B`. -/
theorem infDist_attained_of_isCompact_nonempty {B : Set X} (hB : IsCompact B) (hBne : B.Nonempty)
    (x : X) : ∃ y ∈ B, dist x y = Metric.infDist x B := by
  obtain ⟨y, hyB, hyd⟩ := hB.exists_infDist_eq_dist hBne x; exact ⟨y, hyB, hyd.symm⟩

/-- For a nonempty compact set `A` and any `B`, `directedHausdorffDist A B` is attained on `A`. -/
theorem directedHausdorffDist_attained_of_isCompact_nonempty {A : Set X} (hA : IsCompact A)
    (hAne : A.Nonempty) (B : Set X) : ∃ x ∈ A, Metric.infDist x B = directedHausdorffDist A B := by
  obtain ⟨x, hxA, hxmax⟩ := hA.exists_isMaxOn hAne (Metric.continuous_infDist_pt B).continuousOn
  refine ⟨x, hxA, le_antisymm ?_ ?_⟩
  · exact le_csSup (hA.image (Metric.continuous_infDist_pt B)).bddAbove (mem_image_of_mem _ hxA)
  · exact csSup_le (hAne.image _) (by rintro _ ⟨y, hyA, rfl⟩; exact hxmax hyA)

/-- Directed Hausdorff distance from a nonempty compact set `A` is nonnegative. -/
theorem directedHausdorffDist_nonneg_of_isCompact_nonempty {A : Set X} (hA : IsCompact A)
    (hAne : A.Nonempty) (B : Set X) : 0 ≤ directedHausdorffDist A B := by
  obtain ⟨x, -, hx⟩ := directedHausdorffDist_attained_of_isCompact_nonempty hA hAne B
  rw [← hx]; exact Metric.infDist_nonneg

/-- On nonempty compact sets `A, B`, `Metric.hausdorffDist` equals the maximum of the two
directed Hausdorff distances. -/
theorem hausdorffDist_eq_max_directedHausdorffDist (A B : NonemptyCompacts X) :
    Metric.hausdorffDist (A : Set X) (B : Set X) =
      max (directedHausdorffDist (A : Set X) (B : Set X))
        (directedHausdorffDist (B : Set X) (A : Set X)) := by
  have hfin : Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded
  refine le_antisymm (Metric.hausdorffDist_le_of_infDist
    (le_max_of_le_left <|
      directedHausdorffDist_nonneg_of_isCompact_nonempty A.isCompact A.nonempty (B : Set X))
    (fun x hxA ↦ (le_csSup (A.isCompact.image (Metric.continuous_infDist_pt _)).bddAbove
      (mem_image_of_mem _ hxA)).trans (le_max_left _ _))
    (fun y hyB ↦ (le_csSup (B.isCompact.image (Metric.continuous_infDist_pt _)).bddAbove
      (mem_image_of_mem _ hyB)).trans (le_max_right _ _))) (max_le ?_ ?_)
  · obtain ⟨x, hxA, hx⟩ :=
      directedHausdorffDist_attained_of_isCompact_nonempty A.isCompact A.nonempty (B : Set X)
    rw [← hx]; exact Metric.infDist_le_hausdorffDist_of_mem hxA hfin
  · obtain ⟨y, hyB, hy⟩ :=
      directedHausdorffDist_attained_of_isCompact_nonempty B.isCompact B.nonempty (A : Set X)
    rw [← hy, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hyB
      (ne_of_eq_of_ne Metric.hausdorffEDist_comm hfin)

end Hausdorff

/-! ### 2. GCG iteration, contractions, and Hutchinson attractor -/

section GCGContraction

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

section Alg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def gcgAffineMap (r : ℝ) (v : E) : E →ᵃ[ℝ] E where
  toFun x := (1 - r) • x + r • v
  linear := (1 - r) • LinearMap.id
  map_vadd' p w := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]; abel

/-- One step of the Generalized Chaos Game towards `v` with scaling ratio `r`. -/
@[expose] def gcgStep (r : ℝ) (v x : E) : E := (1 - r) • x + r • v

/-- Definitional unfolding of `gcgStep`. -/
theorem gcgStep_def (r : ℝ) (v : E) : gcgStep r v = fun x ↦ (1 - r) • x + r • v := rfl

/-- Pointwise evaluation of `gcgStep`. -/
@[simp, grind =]
theorem gcgStep_apply (r : ℝ) (v x : E) : gcgStep r v x = (1 - r) • x + r • v := rfl

/-- Difference-vector form `gcgStep r v x = x + r • (v - x)`. -/
theorem gcgStep_eq_add_smul_sub (r : ℝ) (v x : E) : gcgStep r v x = x + r • (v - x) := by
  rw [gcgStep_apply]; module

/-- Every target point `v` is fixed by `gcgStep r v`. -/
theorem gcgStep_self (r : ℝ) (v : E) : gcgStep r v v = v := by rw [gcgStep_apply]; module

/-- Difference of two `gcgStep` images at the same target `v`. -/
theorem gcgStep_sub_gcgStep (r : ℝ) (v x y : E) :
    gcgStep r v x - gcgStep r v y = (1 - r) • (x - y) := by
  rw [gcgStep_apply, gcgStep_apply]; module

/-- If `P` is convex, `r ∈ [0, 1]`, and `v ∈ P`, then `gcgStep r v` maps `P` into `P`. -/
theorem gcgStep_mapsTo_of_convex {P : Set E} (hP : Convex ℝ P) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {v : E} (hv : v ∈ P) : MapsTo (gcgStep r v) P P := fun _ hx ↦
  hP hx hv (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)

/-- The image of a convex set under `gcgStep r v` is convex. -/
theorem gcgStep_image_convex {P : Set E} (hP : Convex ℝ P) (r : ℝ) (v : E) :
    Convex ℝ (gcgStep r v '' P) := hP.affine_image (gcgAffineMap r v)

/-- The image of a convex polytope under `gcgStep r v` is a convex polytope. -/
theorem gcgStep_image_isPolytope {P : Set E} (hP : Convex.IsPolytope P) (r : ℝ) (v : E) :
    Convex.IsPolytope (gcgStep r v '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image (gcgStep r v),
    by rw [Finset.coe_image]; exact ((gcgAffineMap r v).image_convexHull (S : Set E)).symm⟩

/-- Deterministic orbit of the Generalized Chaos Game driven by a vertex sequence `vseq`. -/
@[expose] def gcgOrbit (r : ℝ) (vseq : ℕ → E) (x₀ : E) : ℕ → E :=
  Nat.rec x₀ fun n x ↦ gcgStep r (vseq n) x

/-- Definitional unfolding of `gcgOrbit`. -/
theorem gcgOrbit_def (r : ℝ) (vseq : ℕ → E) (x₀ : E) :
    gcgOrbit r vseq x₀ = Nat.rec x₀ (fun n x ↦ gcgStep r (vseq n) x) := rfl

/-- Initial value of `gcgOrbit`. -/
@[simp, grind =]
theorem gcgOrbit_zero (r : ℝ) (vseq : ℕ → E) (x₀ : E) : gcgOrbit r vseq x₀ 0 = x₀ := rfl

/-- Recursive step of `gcgOrbit`. -/
@[simp, grind =]
theorem gcgOrbit_succ (r : ℝ) (vseq : ℕ → E) (x₀ : E) (n : ℕ) :
    gcgOrbit r vseq x₀ (n + 1) = gcgStep r (vseq n) (gcgOrbit r vseq x₀ n) := rfl

/-- A GCG orbit starting inside a convex set `P` driven by points of `P` stays in `P`. -/
theorem gcgOrbit_mem_of_convex {P : Set E} (hP : Convex ℝ P) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {vseq : ℕ → E} (hv : ∀ n : ℕ, vseq n ∈ P) {x₀ : E} (hx₀ : x₀ ∈ P) :
    ∀ n : ℕ, gcgOrbit r vseq x₀ n ∈ P
  | 0 => hx₀
  | n + 1 => gcgStep_mapsTo_of_convex hP hr (hv n) (gcgOrbit_mem_of_convex hP hr hv hx₀ n)

/-- The vertex-indexed iterated function system associated with `r` and vertex finset `V`. -/
@[expose] def gcgIFS (r : ℝ) (V : Finset E) : V → E → E := fun v ↦ gcgStep r v.1

/-- Definitional unfolding of `gcgIFS`. -/
theorem gcgIFS_def (r : ℝ) (V : Finset E) : gcgIFS r V = fun v : V ↦ gcgStep r v.1 := rfl

/-- Pointwise evaluation of `gcgIFS`. -/
@[simp, grind =]
theorem gcgIFS_apply (r : ℝ) (V : Finset E) (v : V) (x : E) : gcgIFS r V v x = gcgStep r v.1 x :=
  rfl

end Alg

/-- Exact distance scaling of `gcgStep r v` on a real seminormed vector space. -/
theorem dist_gcgStep_gcgStep {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v x y : E) : dist (gcgStep r v x) (gcgStep r v y) = |1 - r| * dist x y := by
  rw [dist_eq_norm, gcgStep_sub_gcgStep, norm_smul, Real.norm_eq_abs, dist_eq_norm]

/-- Every contraction mapping on an extended metric space is continuous. -/
theorem continuous_of_contractingWith {X : Type*} [EMetricSpace X] {s : ℝ≥0} {w : X → X}
    (hw : ContractingWith s w) : Continuous w := hw.toLipschitzWith.continuous

/-- A contraction mapping `w` induces a contraction mapping with the same factor on
`TopologicalSpace.NonemptyCompacts X`. -/
theorem contractingWith_nonemptyCompacts_map {X : Type*} [EMetricSpace X]
    {s : ℝ≥0} {w : X → X} (hw : ContractingWith s w) :
    ContractingWith s (NonemptyCompacts.map w (continuous_of_contractingWith hw)) :=
  ⟨hw.1, NonemptyCompacts.lipschitzWith_map hw.2⟩

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private noncomputable def gcgContinuousAffineEquiv [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {r : ℝ} (hr : r ≠ 1) (v : E) : E ≃ᴬ[ℝ] E where
  toFun x := (1 - r) • x + r • v
  invFun y := (1 - r)⁻¹ • (y - r • v)
  left_inv x := by simp [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hr.symm)]
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hr.symm)]
  linear := LinearEquiv.smulOfNeZero ℝ E (1 - r) (sub_ne_zero.mpr hr.symm)
  map_vadd' p w := by
    change (1 - r) • (w + p) + r • v = (1 - r) • w + ((1 - r) • p + r • v); rw [smul_add]; abel
  continuous_toFun := (continuous_id.const_smul (1 - r)).add continuous_const
  continuous_invFun := (continuous_id.sub continuous_const).const_smul (1 - r)⁻¹

/-- Every GCG step `gcgStep r v` is continuous on any topological vector space. -/
@[continuity, fun_prop]
theorem continuous_gcgStep [ContinuousAdd E] [ContinuousSMul ℝ E] (r : ℝ) (v : E) :
    Continuous (gcgStep r v) := (continuous_id.const_smul (1 - r)).add continuous_const

/-- Each branch of `gcgIFS r V` is continuous on any topological vector space. -/
@[continuity, fun_prop]
theorem continuous_gcgIFS [ContinuousAdd E] [ContinuousSMul ℝ E] (r : ℝ) (V : Finset E) (v : V) :
    Continuous (gcgIFS r V v) := continuous_gcgStep r v.1

/-- The image of a compact set under `gcgStep r v` is compact. -/
theorem gcgStep_image_isCompact [ContinuousAdd E] [ContinuousSMul ℝ E] {P : Set E}
    (hP : IsCompact P) (r : ℝ) (v : E) : IsCompact (gcgStep r v '' P) :=
  hP.image (continuous_gcgStep r v)

/-- When `r ≠ 1`, `gcgStep r v` commutes with taking the topological interior. -/
theorem gcgStep_image_interior [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {r : ℝ} (hr : r ≠ 1) (v : E) (P : Set E) :
    interior (gcgStep r v '' P) = gcgStep r v '' interior P :=
  (gcgContinuousAffineEquiv hr v).toHomeomorph.image_interior P |>.symm

/-- When `r ≠ 1`, `gcgStep r v` commutes with taking the intrinsic interior over `ℝ`. -/
theorem gcgStep_image_intrinsicInterior [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {r : ℝ} (hr : r ≠ 1) (v : E) (P : Set E) :
    intrinsicInterior ℝ (gcgStep r v '' P) = gcgStep r v '' intrinsicInterior ℝ P :=
  (gcgContinuousAffineEquiv hr v).intrinsicInterior_image P

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `r ∈ (0, 1)`, each `gcgStep r v` is a contracting similarity with ratio `1 - r`. -/
theorem isContractingSimilarity_gcgStep {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (v : E) :
    Dynamics.IsContractingSimilarity (1 - r) (gcgStep r v) := by
  refine ⟨sub_pos.mpr hr.2, sub_lt_self 1 hr.1, fun x y ↦ ?_⟩
  rw [dist_gcgStep_gcgStep, abs_of_pos (sub_pos.mpr hr.2)]

/-- For `r ∈ (0, 1)`, each `gcgStep r v` is a contraction mapping with factor `1 - r`. -/
theorem contractingWith_gcgStep {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (v : E) :
    ContractingWith ⟨1 - r, sub_nonneg.mpr hr.2.le⟩ (gcgStep r v) := by
  refine ⟨Subtype.mk_lt_mk.mpr (sub_lt_self 1 hr.1), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(isContractingSimilarity_gcgStep hr v).dist_eq x y]; exact le_rfl

/-- For `r ∈ (0, 1)` and any `V : Finset E`, `gcgIFS r V` is hyperbolic with factor `1 - r`. -/
theorem isHyperbolicIFSWith_gcgIFS {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (V : Finset E) :
    Dynamics.IsHyperbolicIFSWith ⟨1 - r, sub_nonneg.mpr hr.2.le⟩ (gcgIFS r V) :=
  ⟨Subtype.mk_lt_mk.mpr (sub_lt_self 1 hr.1), fun v ↦ (contractingWith_gcgStep hr v.1).2⟩

/-- For `r ∈ (0, 1)` and any `V : Finset E`, `gcgIFS r V` is a hyperbolic IFS. -/
theorem isHyperbolicIFS_gcgIFS {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (V : Finset E) :
    Dynamics.IsHyperbolicIFS (gcgIFS r V) := (isHyperbolicIFSWith_gcgIFS hr V).isHyperbolicIFS

/-- For nonempty `V` and `r ∈ (0, 1)`, the Hutchinson operator of `gcgIFS r V` contracts on
`TopologicalSpace.NonemptyCompacts E` with factor `1 - r`. -/
theorem contractingWith_hutchinsonOp_gcgIFS {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {V : Finset E} (hV : V.Nonempty) : ContractingWith ⟨1 - r, sub_nonneg.mpr hr.2.le⟩
      (@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V) (continuous_gcgIFS r V)) := by
  have : Nonempty V := hV.to_subtype
  exact Dynamics.contractingWith_hutchinsonOp (isHyperbolicIFSWith_gcgIFS hr V)

/-- Step monotonicity of Hutchinson iterates starting from a convex nonempty compact set `B₀`
containing `V`: `W^[n + 1] B₀ ≤ W^[n] B₀`. -/
theorem iterate_gcg_succ_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {V : Finset E} (hV : V.Nonempty)
    {B₀ : NonemptyCompacts E} (hconv : Convex ℝ (B₀ : Set E)) (hVB₀ : (V : Set E) ⊆ (B₀ : Set E))
    (n : ℕ) :
    (@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V) (continuous_gcgIFS r V))^[n + 1]
      B₀ ≤
    (@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V) (continuous_gcgIFS r V))^[n]
      B₀ := by
  have : Nonempty V := hV.to_subtype
  have hbase : Dynamics.hutchinsonOp (gcgIFS r V) (continuous_gcgIFS r V) B₀ ≤ B₀ :=
    Dynamics.hutchinsonOp_le_of_mapsTo _ _ fun v ↦
      gcgStep_mapsTo_of_convex hconv ⟨hr.1.le, hr.2.le⟩ (hVB₀ v.2)
  induction n with
  | zero => exact hbase
  | succ n ih => simpa only [Function.iterate_succ_apply'] using Dynamics.hutchinsonOp_mono _ _ ih

/-- The sequence of Hutchinson iterates starting from a convex nonempty compact set containing `V`
is antitone. -/
theorem iterate_gcg_antitone {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {V : Finset E} (hV : V.Nonempty)
    {B₀ : NonemptyCompacts E} (hconv : Convex ℝ (B₀ : Set E)) (hVB₀ : (V : Set E) ⊆ (B₀ : Set E)) :
    Antitone (fun n ↦ (@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V)
      (continuous_gcgIFS r V))^[n] B₀) :=
  antitone_nat_of_succ_le (iterate_gcg_succ_le hr hV hconv hVB₀)

variable [CompleteSpace E] [Nonempty E]

/-- The unique nonempty compact attractor of `gcgIFS r V` for `r ∈ (0, 1)` and nonempty `V`. -/
@[expose] noncomputable def gcgAttractor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {V : Finset E} (hV : V.Nonempty) : NonemptyCompacts E :=
  have : Nonempty V := hV.to_subtype; (isHyperbolicIFS_gcgIFS hr V).attractor

/-- Definitional unfolding of `gcgAttractor`. -/
theorem gcgAttractor_def {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {V : Finset E} (hV : V.Nonempty) :
    gcgAttractor hr hV = @Dynamics.IsHyperbolicIFS.attractor V E _ _ _ _ hV.to_subtype
      (gcgIFS r V) (isHyperbolicIFS_gcgIFS hr V) := rfl

/-- `gcgAttractor hr hV` is a fixed point of the Hutchinson operator for `gcgIFS r V`. -/
@[simp]
theorem hutchinsonOp_gcgAttractor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {V : Finset E} (hV : V.Nonempty) :
    (@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V) (continuous_gcgIFS r V))
      (gcgAttractor hr hV) = gcgAttractor hr hV := by
  have : Nonempty V := hV.to_subtype
  exact Dynamics.hutchinsonOp_attractor (isHyperbolicIFS_gcgIFS hr V)

/-- Self-similarity equation for `gcgAttractor` as a union over `V`. -/
@[simp]
theorem iUnion_image_gcgAttractor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {V : Finset E} (hV : V.Nonempty) :
    (⋃ v : V, gcgStep r v.1 '' (gcgAttractor hr hV : Set E)) = (gcgAttractor hr hV : Set E) := by
  have : Nonempty V := hV.to_subtype
  exact Dynamics.iUnion_image_attractor (isHyperbolicIFS_gcgIFS hr V)

/-- Iterates of the GCG Hutchinson operator converge in Hausdorff distance to `gcgAttractor`. -/
theorem tendsto_iterate_gcgAttractor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {V : Finset E} (hV : V.Nonempty) (B₀ : NonemptyCompacts E) :
    Tendsto (fun n ↦ (@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V)
      (continuous_gcgIFS r V))^[n] B₀) atTop (𝓝 (gcgAttractor hr hV)) := by
  have : Nonempty V := hV.to_subtype
  exact Dynamics.tendsto_iterate_hutchinsonOp (isHyperbolicIFS_gcgIFS hr V) B₀

/-- Every vertex `v ∈ V` belongs to the GCG attractor `gcgAttractor hr hV`. -/
theorem vertex_mem_gcgAttractor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {V : Finset E} (hV : V.Nonempty)
    {v : E} (hv : v ∈ V) : v ∈ (gcgAttractor hr hV : Set E) := by
  have : Nonempty V := hV.to_subtype
  let G := gcgAttractor hr hV; obtain ⟨x₀, hx₀⟩ := G.nonempty
  have hiter : ∀ n : ℕ, (gcgStep r v)^[n] x₀ ∈ (G : Set E) := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Dynamics.image_attractor_subset (isHyperbolicIFS_gcgIFS hr V) ⟨v, hv⟩
        (mem_image_of_mem _ ih)
  have hc := contractingWith_gcgStep hr v
  have hfix : hc.fixedPoint (gcgStep r v) = v := (hc.fixedPoint_unique (gcgStep_self r v)).symm
  have htend := hc.tendsto_iterate_fixedPoint x₀; rw [hfix] at htend
  exact G.isCompact.isClosed.mem_of_tendsto htend (Eventually.of_forall hiter)

/-- If `P` is closed and convex and contains `V`, then `gcgAttractor hr hV` is contained in `P`. -/
theorem gcgAttractor_subset_of_convex_isClosed {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {V : Finset E} (hV : V.Nonempty) {P : Set E} (hP : Convex ℝ P) (hPcl : IsClosed P)
    (hVP : (V : Set E) ⊆ P) : (gcgAttractor hr hV : Set E) ⊆ P := by
  have : Nonempty V := hV.to_subtype
  exact Dynamics.attractor_subset_of_mapsTo (isHyperbolicIFS_gcgIFS hr V) hPcl
    ((Finset.coe_nonempty.mpr hV).mono hVP) fun v ↦
      gcgStep_mapsTo_of_convex hP ⟨hr.1.le, hr.2.le⟩ (hVP v.2)

/-- Every Hutchinson iterate starting from a convex nonempty compact set containing `V` contains
the attractor `gcgAttractor hr hV`. -/
theorem gcgAttractor_le_iterate {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {V : Finset E} (hV : V.Nonempty) {B₀ : NonemptyCompacts E}
    (hconv : Convex ℝ (B₀ : Set E)) (hVB₀ : (V : Set E) ⊆ (B₀ : Set E)) (n : ℕ) :
    gcgAttractor hr hV ≤ (@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V)
      (continuous_gcgIFS r V))^[n] B₀ := by
  have : Nonempty V := hV.to_subtype
  induction n with
  | zero => exact gcgAttractor_subset_of_convex_isClosed hr hV hconv B₀.isCompact.isClosed hVB₀
  | succ n ih =>
    rw [← hutchinsonOp_gcgAttractor hr hV, Function.iterate_succ_apply']
    exact Dynamics.hutchinsonOp_mono _ _ ih

end Normed

end GCGContraction

/-! ### 3. Optimal ratio, non-overlapping predicates, uniqueness, and OSC -/

section OptimalRatio

open Set TopologicalSpace

/-- For a full-dimensional subset `S`, intrinsic interior coincides with topological interior. -/
theorem intrinsicInterior_eq_interior_of_isFullDimensional {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {S : Set E} (hS : Convex.IsFullDimensional S) : intrinsicInterior ℝ S = interior S := by
  let e : affineSpan ℝ S ≃ₜ E :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, (Convex.isFullDimensional_iff.mp hS) ▸ AffineSubspace.mem_top ℝ E x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have himg_int := e.image_interior ((↑) ⁻¹' S : Set (affineSpan ℝ S))
  change (e : affineSpan ℝ S → E) '' interior ((↑) ⁻¹' S) = interior S
  rw [himg_int]; exact congrArg interior (e.image_preimage S)

/-- At least two distinct extreme-point scaled copies of `P` have nonempty intersection. -/
@[expose] def RegionsTouch {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (r : ℝ) : Prop :=
  ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v ∧
    (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty

/-- Definitional unfolding of `RegionsTouch`. -/
theorem regionsTouch_def {E : Type*} [AddCommGroup E] [Module ℝ E] :
    (RegionsTouch : Set E → ℝ → Prop) = fun P r ↦ ∃ u ∈ P.extremePoints ℝ,
      ∃ v ∈ P.extremePoints ℝ, u ≠ v ∧ (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty := rfl

/-- Simp characterization of `RegionsTouch`. -/
@[simp, grind =]
theorem regionsTouch_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {r : ℝ} :
    RegionsTouch P r ↔ ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, u ≠ v ∧
      (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty := Iff.rfl

section EdgeDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- At least one pair of adjacent vertices spanning an edge has intersecting scaled copies. -/
@[expose] def AdjacentRegionsTouch (P : Set E) (r : ℝ) : Prop :=
  ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ,
    Convex.IsEdge P (segment ℝ u v) ∧ (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty

/-- Definitional unfolding of `AdjacentRegionsTouch`. -/
theorem adjacentRegionsTouch_def : (AdjacentRegionsTouch : Set E → ℝ → Prop) = fun P r ↦
    ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ,
      Convex.IsEdge P (segment ℝ u v) ∧ (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty := rfl

/-- Simp characterization of `AdjacentRegionsTouch`. -/
@[simp, grind =]
theorem adjacentRegionsTouch_iff {P : Set E} {r : ℝ} :
    AdjacentRegionsTouch P r ↔ ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ,
      Convex.IsEdge P (segment ℝ u v) ∧ (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty := Iff.rfl

/-- If `segment ℝ u v` is an edge of `P`, then `u ≠ v`. -/
theorem ne_of_isEdge_segment {P : Set E} {u v : E} (h : Convex.IsEdge P (segment ℝ u v)) :
    u ≠ v := by
  rintro rfl; have hdim := h.2.2; rw [segment_same, Convex.affineDim_singleton] at hdim; omega

/-- Adjacent-edge touching implies general touching. -/
theorem AdjacentRegionsTouch.regionsTouch {P : Set E} {r : ℝ} (h : AdjacentRegionsTouch P r) :
    RegionsTouch P r := by
  obtain ⟨u, hu, v, hv, hedge, hinter⟩ := h
  exact ⟨u, hu, v, hv, ne_of_isEdge_segment hedge, hinter⟩

end EdgeDefs

section NormedOptimal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distinct extreme-point scaled copies of `P` have pairwise disjoint intrinsic interiors. -/
@[expose] def NoInteriorOverlap (P : Set E) (r : ℝ) : Prop :=
  ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, u ≠ v →
    Disjoint (intrinsicInterior ℝ (gcgStep r u '' P)) (intrinsicInterior ℝ (gcgStep r v '' P))

/-- Definitional unfolding of `NoInteriorOverlap`. -/
theorem noInteriorOverlap_def : (NoInteriorOverlap : Set E → ℝ → Prop) = fun P r ↦
    ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, u ≠ v →
      Disjoint (intrinsicInterior ℝ (gcgStep r u '' P))
        (intrinsicInterior ℝ (gcgStep r v '' P)) := rfl

/-- Simp characterization of `NoInteriorOverlap`. -/
@[simp, grind =]
theorem noInteriorOverlap_iff {P : Set E} {r : ℝ} :
    NoInteriorOverlap P r ↔ ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, u ≠ v →
      Disjoint (intrinsicInterior ℝ (gcgStep r u '' P))
        (intrinsicInterior ℝ (gcgStep r v '' P)) := Iff.rfl

private lemma gcgStep_intrinsicInterior_eq_interior {P : Set E}
    (hfull : Convex.IsFullDimensional P) {r : ℝ} (hr : r ≠ 1) (w : E) :
    intrinsicInterior ℝ (gcgStep r w '' P) = interior (gcgStep r w '' P) := by
  rw [gcgStep_image_intrinsicInterior hr w P, gcgStep_image_interior hr w P,
    intrinsicInterior_eq_interior_of_isFullDimensional hfull]

/-- Under `Convex.IsFullDimensional P` and `r ≠ 1`, `NoInteriorOverlap` uses `interior`. -/
theorem noInteriorOverlap_iff_interior {P : Set E} (hfull : Convex.IsFullDimensional P)
    {r : ℝ} (hr : r ≠ 1) : NoInteriorOverlap P r ↔ ∀ u ∈ P.extremePoints ℝ,
      ∀ v ∈ P.extremePoints ℝ, u ≠ v →
        Disjoint (interior (gcgStep r u '' P)) (interior (gcgStep r v '' P)) := by
  simp only [noInteriorOverlap_iff, gcgStep_intrinsicInterior_eq_interior hfull hr]

/-- `r` is an optimal ratio for `P` if `r ∈ (0, 1)`, `NoInteriorOverlap P r`, and
`RegionsTouch P r`. -/
@[expose] def IsOptimalRatio (P : Set E) (r : ℝ) : Prop :=
  r ∈ Ioo (0 : ℝ) 1 ∧ NoInteriorOverlap P r ∧ RegionsTouch P r

/-- Definitional unfolding of `IsOptimalRatio`. -/
theorem isOptimalRatio_def : (IsOptimalRatio : Set E → ℝ → Prop) = fun P r ↦
    r ∈ Ioo (0 : ℝ) 1 ∧ NoInteriorOverlap P r ∧ RegionsTouch P r := rfl

/-- Simp characterization of `IsOptimalRatio`. -/
@[simp, grind =]
theorem isOptimalRatio_iff {P : Set E} {r : ℝ} :
    IsOptimalRatio P r ↔ r ∈ Ioo (0 : ℝ) 1 ∧ NoInteriorOverlap P r ∧ RegionsTouch P r := Iff.rfl

/-- Scaled vertex copies along every edge `segment ℝ u v` of `P` have disjoint intrinsic
interiors. -/
@[expose] def AdjacentNoInteriorOverlap (P : Set E) (r : ℝ) : Prop :=
  ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, Convex.IsEdge P (segment ℝ u v) →
    Disjoint (intrinsicInterior ℝ (gcgStep r u '' P)) (intrinsicInterior ℝ (gcgStep r v '' P))

/-- Definitional unfolding of `AdjacentNoInteriorOverlap`. -/
theorem adjacentNoInteriorOverlap_def : (AdjacentNoInteriorOverlap : Set E → ℝ → Prop) =
    fun P r ↦ ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, Convex.IsEdge P (segment ℝ u v) →
      Disjoint (intrinsicInterior ℝ (gcgStep r u '' P))
        (intrinsicInterior ℝ (gcgStep r v '' P)) := rfl

/-- Simp characterization of `AdjacentNoInteriorOverlap`. -/
@[simp, grind =]
theorem adjacentNoInteriorOverlap_iff {P : Set E} {r : ℝ} :
    AdjacentNoInteriorOverlap P r ↔ ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ,
      Convex.IsEdge P (segment ℝ u v) → Disjoint (intrinsicInterior ℝ (gcgStep r u '' P))
        (intrinsicInterior ℝ (gcgStep r v '' P)) := Iff.rfl

/-- Under `Convex.IsFullDimensional P` and `r ≠ 1`, `AdjacentNoInteriorOverlap` uses `interior`. -/
theorem adjacentNoInteriorOverlap_iff_interior {P : Set E} (hfull : Convex.IsFullDimensional P)
    {r : ℝ} (hr : r ≠ 1) : AdjacentNoInteriorOverlap P r ↔ ∀ u ∈ P.extremePoints ℝ,
      ∀ v ∈ P.extremePoints ℝ, Convex.IsEdge P (segment ℝ u v) →
        Disjoint (interior (gcgStep r u '' P)) (interior (gcgStep r v '' P)) := by
  simp only [adjacentNoInteriorOverlap_iff, gcgStep_intrinsicInterior_eq_interior hfull hr]

/-- Optimal ratio predicate restricted to adjacent vertex pairs (edges of `P`). -/
@[expose] def IsAdjacentOptimalRatio (P : Set E) (r : ℝ) : Prop :=
  r ∈ Ioo (0 : ℝ) 1 ∧ AdjacentNoInteriorOverlap P r ∧ AdjacentRegionsTouch P r

/-- Definitional unfolding of `IsAdjacentOptimalRatio`. -/
theorem isAdjacentOptimalRatio_def : (IsAdjacentOptimalRatio : Set E → ℝ → Prop) =
    fun P r ↦ r ∈ Ioo (0 : ℝ) 1 ∧ AdjacentNoInteriorOverlap P r ∧ AdjacentRegionsTouch P r := rfl

/-- Simp characterization of `IsAdjacentOptimalRatio`. -/
@[simp, grind =]
theorem isAdjacentOptimalRatio_iff {P : Set E} {r : ℝ} :
    IsAdjacentOptimalRatio P r ↔
      r ∈ Ioo (0 : ℝ) 1 ∧ AdjacentNoInteriorOverlap P r ∧ AdjacentRegionsTouch P r := Iff.rfl

/-- Global interior non-overlap implies adjacent-edge interior non-overlap. -/
theorem NoInteriorOverlap.adjacent {P : Set E} {r : ℝ} (h : NoInteriorOverlap P r) :
    AdjacentNoInteriorOverlap P r := fun u hu v hv hedge ↦ h u hu v hv (ne_of_isEdge_segment hedge)

/-- Global interior non-overlap with adjacent-edge touching gives `IsOptimalRatio`. -/
theorem isOptimalRatio_of_noInteriorOverlap_of_adjacentRegionsTouch {P : Set E} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hno : NoInteriorOverlap P r)
    (htouch : AdjacentRegionsTouch P r) : IsOptimalRatio P r := ⟨hr, hno, htouch.regionsTouch⟩

/-- Every nonempty convex polytope has at least one extreme point. -/
theorem extremePoints_nonempty_of_isPolytope_nonempty {P : Set E}
    (hP : Convex.IsPolytope P) (hPne : P.Nonempty) : (P.extremePoints ℝ).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hHull := hP.convexHull_extremePoints; rw [hemp, convexHull_empty] at hHull
  exact hPne.ne_empty hHull

/-- If `P` is a full-dimensional polytope, `u, v ∈ P`, and `r₁ < r₂ < 1`, then whenever
`gcgStep r₂ u '' P` meets `gcgStep r₂ v '' P`, the interiors of `gcgStep r₁ u '' P` and
`gcgStep r₁ v '' P` cannot be disjoint. -/
theorem not_disjoint_interior_of_nonempty_inter_lt [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (hfull : Convex.IsFullDimensional P)
    {u v : E} (hu : u ∈ P) (hv : v ∈ P) {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
    (hinter : (gcgStep r₂ u '' P ∩ gcgStep r₂ v '' P).Nonempty) :
    ¬ Disjoint (interior (gcgStep r₁ u '' P)) (interior (gcgStep r₁ v '' P)) := by
  intro hdisj
  have hr₁ : r₁ < 1 := hr₁₂.trans hr₂
  obtain ⟨x₀, hx₀int⟩ := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hfull
  let Su := gcgStep r₁ u '' P; let Sv := gcgStep r₁ v '' P
  have hSu_conv : Convex ℝ Su := gcgStep_image_convex hP.convex r₁ u
  have hSv_conv : Convex ℝ Sv := gcgStep_image_convex hP.convex r₁ v
  have hint_ne : ∀ w : E, (interior (gcgStep r₁ w '' P)).Nonempty := fun w ↦
    ⟨gcgStep r₁ w x₀, (gcgStep_image_interior hr₁.ne w P).symm ▸ mem_image_of_mem _ hx₀int⟩
  obtain ⟨f, c, hfa, hfb⟩ := geometric_hahn_banach_open_open hSu_conv.interior isOpen_interior
    hSv_conv.interior isOpen_interior hdisj
  have hf_le_Su : ∀ a ∈ Su, f a ≤ c := fun a ha ↦
    (isClosed_Iic.preimage f.continuous).closure_subset_iff.mpr (fun x hx ↦ (hfa x hx).le) <| by
      rwa [hSu_conv.closure_interior_eq_closure_of_nonempty_interior (hint_ne u),
        (gcgStep_image_isCompact hP.isCompact r₁ u).isClosed.closure_eq]
  have hc_le_Sv : ∀ b ∈ Sv, c ≤ f b := fun b hb ↦
    (isClosed_Ici.preimage f.continuous).closure_subset_iff.mpr (fun x hx ↦ (hfb x hx).le) <| by
      rwa [hSv_conv.closure_interior_eq_closure_of_nonempty_interior (hint_ne v),
        (gcgStep_image_isCompact hP.isCompact r₁ v).isClosed.closure_eq]
  obtain ⟨z, ⟨p, hpP, hzp⟩, ⟨q, hqP, hzq⟩⟩ := hinter
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁
  let lam : ℝ := (1 - r₂) / (1 - r₁)
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hr₂) h1r₁
  have hlam_lt : lam < 1 := (div_lt_one h1r₁).mpr (by linarith)
  have hz_conv : ∀ (w y : E), y ∈ P → w ∈ P → gcgStep r₂ w y = z →
      lam • gcgStep r₁ w y + (1 - lam) • w = z ∧ gcgStep r₁ w y ∈ gcgStep r₁ w '' P ∧
        w ∈ gcgStep r₁ w '' P := fun w y hyP hwP hzw ↦ by
    refine ⟨?_, mem_image_of_mem _ hyP, ⟨w, hwP, gcgStep_self r₁ w⟩⟩
    rw [← hzw, gcgStep_apply, gcgStep_apply, smul_add, smul_smul, smul_smul, add_assoc,
      ← add_smul, show lam * (1 - r₁) = 1 - r₂ by dsimp [lam]; field_simp,
      show lam * r₁ + (1 - lam) = r₂ by dsimp [lam]; field_simp; ring]
  obtain ⟨hzSu_eq, hgpSu, huSu⟩ := hz_conv u p hpP hu hzp
  obtain ⟨hzSv_eq, hgqSv, hvSv⟩ := hz_conv v q hqP hv hzq
  have hfz : f z = c := le_antisymm
    (hf_le_Su z (hzSu_eq ▸ hSu_conv hgpSu huSu hlam_pos.le (sub_nonneg.mpr hlam_lt.le)
      (add_sub_cancel lam 1)))
    (hc_le_Sv z (hzSv_eq ▸ hSv_conv hgqSv hvSv hlam_pos.le (sub_nonneg.mpr hlam_lt.le)
      (add_sub_cancel lam 1)))
  have hfu : f u = c := by
    nlinarith [hf_le_Su _ hgpSu, hf_le_Su _ huSu, show lam * f (gcgStep r₁ u p) + (1 - lam) * f u =
      c by rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hzSu_eq, hfz]]
  have hfv : f v = c := by
    nlinarith [hc_le_Sv _ hgqSv, hc_le_Sv _ hvSv, show lam * f (gcgStep r₁ v q) + (1 - lam) * f v =
      c by rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hzSv_eq, hfz]]
  have hfx₀_le : f x₀ ≤ c := by
    have hstep := hf_le_Su _ (mem_image_of_mem (gcgStep r₁ u) (interior_subset hx₀int))
    rw [gcgStep_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfu] at hstep
    nlinarith
  have hfx₀_ge : c ≤ f x₀ := by
    have hstep := hc_le_Sv _ (mem_image_of_mem (gcgStep r₁ v) (interior_subset hx₀int))
    rw [gcgStep_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfv] at hstep
    nlinarith
  have hlt := hfa (gcgStep r₁ u x₀) ((gcgStep_image_interior hr₁.ne u P).symm ▸
    mem_image_of_mem _ hx₀int)
  rw [gcgStep_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfu,
    le_antisymm hfx₀_le hfx₀_ge] at hlt
  linarith

/-- Uniqueness of the optimal ratio for a full-dimensional convex polytope. -/
theorem isOptimalRatio_unique [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (hfull : Convex.IsFullDimensional P) {r₁ r₂ : ℝ}
    (h₁ : IsOptimalRatio P r₁) (h₂ : IsOptimalRatio P r₂) : r₁ = r₂ := by
  have aux : ∀ {a b : ℝ}, IsOptimalRatio P a → IsOptimalRatio P b → a < b → False := by
    intro a b ha hb hab; obtain ⟨u, hu, v, hv, huv, hinter⟩ := hb.2.2
    exact not_disjoint_interior_of_nonempty_inter_lt hP hfull (extremePoints_subset hu)
      (extremePoints_subset hv) hab hb.1.2 hinter
      ((noInteriorOverlap_iff_interior hfull ha.1.2.ne).mp ha.2.1 u hu v hv huv)
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  exacts [False.elim (aux h₁ h₂ hlt), rfl, False.elim (aux h₂ h₁ hgt)]

/-- Uniqueness of the adjacent-edge optimal ratio for a full-dimensional convex polytope. -/
theorem isAdjacentOptimalRatio_unique [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (hfull : Convex.IsFullDimensional P) {r₁ r₂ : ℝ}
    (h₁ : IsAdjacentOptimalRatio P r₁) (h₂ : IsAdjacentOptimalRatio P r₂) : r₁ = r₂ := by
  have aux : ∀ {a b : ℝ}, IsAdjacentOptimalRatio P a → IsAdjacentOptimalRatio P b →
      a < b → False := by
    intro a b ha hb hab; obtain ⟨u, hu, v, hv, hedge, hinter⟩ := hb.2.2
    exact not_disjoint_interior_of_nonempty_inter_lt hP hfull (extremePoints_subset hu)
      (extremePoints_subset hv) hab hb.1.2 hinter
      ((adjacentNoInteriorOverlap_iff_interior hfull ha.1.2.ne).mp ha.2.1 u hu v hv hedge)
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  exacts [False.elim (aux h₁ h₂ hlt), rfl, False.elim (aux h₂ h₁ hgt)]

/-- When `P` is a full-dimensional convex polytope with vertex finset `V`, `r ∈ (0, 1)`, and
`NoInteriorOverlap P r` holds, `gcgIFS r V` satisfies the Open Set Condition via `interior P`. -/
theorem satisfiesOSC_of_noInteriorOverlap [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) (hfull : Convex.IsFullDimensional P)
    {V : Finset E} (hV : (V : Set E) = P.extremePoints ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hno : NoInteriorOverlap P r) :
    Dynamics.SatisfiesOSC (gcgIFS r V) := by
  refine ⟨interior P, isOpen_interior, hP.isBounded.subset interior_subset,
    hP.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hfull, ?_, ?_⟩
  · rintro v _ ⟨x, hx, rfl⟩; rw [gcgIFS_apply, gcgStep_apply]
    exact hP.convex.combo_interior_self_mem_interior hx
      (extremePoints_subset (hV ▸ Finset.mem_coe.mpr v.2))
      (sub_pos.mpr hr.2) hr.1.le (sub_add_cancel 1 r)
  · intro u v huv
    have hdisj := (noInteriorOverlap_iff_interior hfull hr.2.ne).mp hno u.1
      (hV ▸ Finset.mem_coe.mpr u.2) v.1 (hV ▸ Finset.mem_coe.mpr v.2)
      (Subtype.coe_ne_coe.mpr huv)
    rwa [gcgStep_image_interior hr.2.ne, gcgStep_image_interior hr.2.ne] at hdisj

/-- Each scaled attractor branch lies inside `gcgStep r v '' P` for closed convex `P ⊇ V`. -/
theorem gcgStep_gcgAttractor_subset_of_convex_isClosed [CompleteSpace E] [Nonempty E]
    {P : Set E} (hP : Convex ℝ P) (hPcl : IsClosed P) {V : Finset E} (hV : V.Nonempty)
    (hVP : (V : Set E) ⊆ P) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (v : E) :
    gcgStep r v '' (gcgAttractor hr hV : Set E) ⊆ gcgStep r v '' P :=
  image_mono (gcgAttractor_subset_of_convex_isClosed hr hV hP hPcl hVP)

/-- Under `NoInteriorOverlap P r`, distinct vertex-scaled copies of `gcgAttractor hr hV` have
disjoint topological interiors. -/
theorem disjoint_interior_gcgAttractor_of_noInteriorOverlap [CompleteSpace E] [Nonempty E]
    {P : Set E} (hP : Convex ℝ P) (hPcl : IsClosed P) {V : Finset E} (hV : V.Nonempty)
    (hVext : (V : Set E) ⊆ P.extremePoints ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hno : NoInteriorOverlap P r) {u v : E} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    Disjoint (interior (gcgStep r u '' (gcgAttractor hr hV : Set E)))
      (interior (gcgStep r v '' (gcgAttractor hr hV : Set E))) := by
  have hsub : (gcgAttractor hr hV : Set E) ⊆ P :=
    gcgAttractor_subset_of_convex_isClosed hr hV hP hPcl (hVext.trans extremePoints_subset)
  exact (hno u (hVext hu) v (hVext hv) huv).mono
    ((interior_mono (image_mono hsub)).trans interior_subset_intrinsicInterior)
    ((interior_mono (image_mono hsub)).trans interior_subset_intrinsicInterior)

/-- Under `NoInteriorOverlap P r`, distinct vertex-scaled copies of every Hutchinson iterate
`W^[n] B₀` (with `(B₀ : Set E) ⊆ P`) have disjoint topological interiors. -/
theorem disjoint_interior_iterate_of_noInteriorOverlap {P : Set E} (hP : Convex ℝ P)
    {V : Finset E} (hV : V.Nonempty) (hVext : (V : Set E) ⊆ P.extremePoints ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hno : NoInteriorOverlap P r)
    {B₀ : NonemptyCompacts E} (hB₀ : (B₀ : Set E) ⊆ P) (n : ℕ)
    {u v : E} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    Disjoint
      (interior (gcgStep r u '' ((@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V)
        (continuous_gcgIFS r V))^[n] B₀ : Set E)))
      (interior (gcgStep r v '' ((@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS r V)
        (continuous_gcgIFS r V))^[n] B₀ : Set E))) := by
  have : Nonempty V := hV.to_subtype
  have hiter :
      ((Dynamics.hutchinsonOp (gcgIFS r V) (continuous_gcgIFS r V))^[n] B₀ : Set E) ⊆ P := by
    induction n with
    | zero => exact hB₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', Dynamics.coe_hutchinsonOp]
      exact iUnion_subset fun w ↦ (image_mono ih).trans
        (gcgStep_mapsTo_of_convex hP ⟨hr.1.le, hr.2.le⟩
          (extremePoints_subset (hVext w.2))).image_subset
  exact (hno u (hVext hu) v (hVext hv) huv).mono
    ((interior_mono (image_mono hiter)).trans interior_subset_intrinsicInterior)
    ((interior_mono (image_mono hiter)).trans interior_subset_intrinsicInterior)

end NormedOptimal

end OptimalRatio

/-! ### 4. Affine, isometry, dilation, and translation transport -/

section AffineTransport

open Set
open scoped Pointwise

section AlgTransport

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Affine maps commute with `gcgStep`. -/
theorem gcgStep_affineMap (f : E →ᵃ[ℝ] F) (r : ℝ) (v x : E) :
    f (gcgStep r v x) = gcgStep r (f v) (f x) := by
  simpa [gcgStep_apply, AffineMap.lineMap_apply_module] using f.apply_lineMap x v r

/-- Image of a scaled set under an affine map. -/
theorem image_gcgStep_affineMap (f : E →ᵃ[ℝ] F) (r : ℝ) (v : E) (P : Set E) :
    f '' (gcgStep r v '' P) = gcgStep r (f v) '' (f '' P) := by
  rw [image_image, image_image]; exact image_congr fun x _ ↦ gcgStep_affineMap f r v x

/-- Affine equivalences commute with taking extreme points over `ℝ`. -/
theorem extremePoints_image_affineEquiv (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    e '' P.extremePoints ℝ = (e '' P).extremePoints ℝ := by
  ext b; obtain ⟨a, rfl⟩ := e.surjective b
  have hseg : ∀ x y : E, e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) := fun x y ↦
    image_openSegment ℝ e.toAffineMap x y
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private lemma inter_gcgStep_image_nonempty_iff (e : E ≃ᵃ[ℝ] F) (P : Set E) (r : ℝ) (u v : E) :
    (gcgStep r (e u) '' (e '' P) ∩ gcgStep r (e v) '' (e '' P)).Nonempty ↔
      (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty := by
  have himg : ∀ w : E, gcgStep r (e w) '' (e '' P) = e '' (gcgStep r w '' P) := fun w ↦
    (image_gcgStep_affineMap e.toAffineMap r w P).symm
  rw [himg u, himg v, ← Set.image_inter e.injective, Set.image_nonempty]

/-- Affine equivalences preserve `RegionsTouch`. -/
theorem regionsTouch_image_affineEquiv (e : E ≃ᵃ[ℝ] F) (P : Set E) (r : ℝ) :
    RegionsTouch (e '' P) r ↔ RegionsTouch P r := by
  rw [regionsTouch_iff, regionsTouch_iff, ← extremePoints_image_affineEquiv e]
  simp only [mem_image, exists_exists_and_eq_and, e.injective.ne_iff,
    inter_gcgStep_image_nonempty_iff]

end AlgTransport

section NormedTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma extremePoints_image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] F) (P : Set E) :
    e '' P.extremePoints ℝ = (e '' P).extremePoints ℝ :=
  extremePoints_image_affineEquiv e.toAffineEquiv P

private lemma disjoint_intrinsicInterior_gcgStep_image_iff (e : E ≃ᴬ[ℝ] F) (P : Set E)
    (r : ℝ) (u v : E) :
    Disjoint (intrinsicInterior ℝ (gcgStep r (e u) '' (e '' P)))
      (intrinsicInterior ℝ (gcgStep r (e v) '' (e '' P))) ↔
    Disjoint (intrinsicInterior ℝ (gcgStep r u '' P))
      (intrinsicInterior ℝ (gcgStep r v '' P)) := by
  have himg : ∀ w : E, gcgStep r (e w) '' (e '' P) = e '' (gcgStep r w '' P) := fun w ↦
    (image_gcgStep_affineMap e.toAffineMap r w P).symm
  rw [himg u, himg v, e.intrinsicInterior_image, e.intrinsicInterior_image,
    Set.disjoint_image_iff e.injective]

private lemma inter_gcgStep_image_continuousAffineEquiv_nonempty_iff (e : E ≃ᴬ[ℝ] F)
    (P : Set E) (r : ℝ) (u v : E) :
    (gcgStep r (e u) '' (e '' P) ∩ gcgStep r (e v) '' (e '' P)).Nonempty ↔
      (gcgStep r u '' P ∩ gcgStep r v '' P).Nonempty :=
  inter_gcgStep_image_nonempty_iff e.toAffineEquiv P r u v

private lemma isEdge_image_continuousAffineEquiv_iff (e : E ≃ᴬ[ℝ] F) (P : Set E) (u v : E) :
    Convex.IsEdge (e '' P) (segment ℝ (e u) (e v)) ↔ Convex.IsEdge P (segment ℝ u v) := by
  have hseg : e '' segment ℝ u v = segment ℝ (e u) (e v) := image_segment ℝ e.toAffineMap u v
  rw [← hseg, Convex.isEdge_iff, Convex.isEdge_iff, Convex.isKFace_iff, Convex.isKFace_iff]
  have hdim : Convex.affineDim (e '' segment ℝ u v) = Convex.affineDim (segment ℝ u v) := by
    rw [Convex.affineDim_def, Convex.affineDim_def]
    have hmap : vectorSpan ℝ (e '' segment ℝ u v) =
        (vectorSpan ℝ (segment ℝ u v)).map e.toAffineEquiv.linear.toLinearMap := by
      simpa [AffineEquiv.coe_toAffineMap, AffineEquiv.linear_toAffineMap] using
        (e.toAffineMap.map_vectorSpan (s := segment ℝ u v)).symm
    rw [hmap, e.toAffineEquiv.linear.finrank_map_eq]
  have hface : Convex.IsFace (e '' P) (e '' segment ℝ u v) ↔ Convex.IsFace P (segment ℝ u v) := by
    rw [Convex.isFace_iff, Convex.isFace_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h.image_continuousAffineEquiv e⟩
    have hb := h.image_continuousAffineEquiv e.symm
    rwa [← image_comp, ← image_comp,
      show (e.symm ∘ e : E → E) = id from funext e.symm_apply_apply, image_id, image_id] at hb
  rw [hface, Set.image_nonempty, hdim]

/-- Continuous affine equivalences preserve `NoInteriorOverlap`. -/
theorem noInteriorOverlap_image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] F) (P : Set E) (r : ℝ) :
    NoInteriorOverlap (e '' P) r ↔ NoInteriorOverlap P r := by
  rw [noInteriorOverlap_iff, noInteriorOverlap_iff, ← extremePoints_image_continuousAffineEquiv e]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    e.injective.ne_iff, disjoint_intrinsicInterior_gcgStep_image_iff]

/-- Continuous affine equivalences preserve `RegionsTouch`. -/
theorem regionsTouch_image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] F) (P : Set E) (r : ℝ) :
    RegionsTouch (e '' P) r ↔ RegionsTouch P r :=
  regionsTouch_image_affineEquiv e.toAffineEquiv P r

/-- Continuous affine equivalences preserve `IsOptimalRatio`. -/
theorem isOptimalRatio_image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] F) (P : Set E) (r : ℝ) :
    IsOptimalRatio (e '' P) r ↔ IsOptimalRatio P r := by
  rw [isOptimalRatio_iff, isOptimalRatio_iff,
    noInteriorOverlap_image_continuousAffineEquiv e P r,
    regionsTouch_image_continuousAffineEquiv e P r]

/-- Continuous affine equivalences preserve `AdjacentNoInteriorOverlap`. -/
theorem adjacentNoInteriorOverlap_image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] F)
    (P : Set E) (r : ℝ) : AdjacentNoInteriorOverlap (e '' P) r ↔ AdjacentNoInteriorOverlap P r := by
  rw [adjacentNoInteriorOverlap_iff, adjacentNoInteriorOverlap_iff,
    ← extremePoints_image_continuousAffineEquiv e]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    isEdge_image_continuousAffineEquiv_iff, disjoint_intrinsicInterior_gcgStep_image_iff]

/-- Continuous affine equivalences preserve `AdjacentRegionsTouch`. -/
theorem adjacentRegionsTouch_image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] F)
    (P : Set E) (r : ℝ) : AdjacentRegionsTouch (e '' P) r ↔ AdjacentRegionsTouch P r := by
  rw [adjacentRegionsTouch_iff, adjacentRegionsTouch_iff,
    ← extremePoints_image_continuousAffineEquiv e]
  simp only [mem_image, exists_exists_and_eq_and, isEdge_image_continuousAffineEquiv_iff,
    inter_gcgStep_image_continuousAffineEquiv_nonempty_iff]

/-- Continuous affine equivalences preserve `IsAdjacentOptimalRatio`. -/
theorem isAdjacentOptimalRatio_image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] F)
    (P : Set E) (r : ℝ) : IsAdjacentOptimalRatio (e '' P) r ↔ IsAdjacentOptimalRatio P r := by
  rw [isAdjacentOptimalRatio_iff, isAdjacentOptimalRatio_iff,
    adjacentNoInteriorOverlap_image_continuousAffineEquiv e P r,
    adjacentRegionsTouch_image_continuousAffineEquiv e P r]

/-- Affine isometry equivalences preserve `NoInteriorOverlap`. -/
theorem noInteriorOverlap_image_affineIsometryEquiv (e : E ≃ᵃⁱ[ℝ] F) (P : Set E) (r : ℝ) :
    NoInteriorOverlap (e '' P) r ↔ NoInteriorOverlap P r := by
  rw [← e.coe_toContinuousAffineEquiv]
  exact noInteriorOverlap_image_continuousAffineEquiv e.toContinuousAffineEquiv P r

/-- Affine isometry equivalences preserve `RegionsTouch`. -/
theorem regionsTouch_image_affineIsometryEquiv (e : E ≃ᵃⁱ[ℝ] F) (P : Set E) (r : ℝ) :
    RegionsTouch (e '' P) r ↔ RegionsTouch P r := by
  rw [← e.coe_toAffineEquiv]; exact regionsTouch_image_affineEquiv e.toAffineEquiv P r

/-- Affine isometry equivalences preserve `IsOptimalRatio`. -/
theorem isOptimalRatio_image_affineIsometryEquiv (e : E ≃ᵃⁱ[ℝ] F) (P : Set E) (r : ℝ) :
    IsOptimalRatio (e '' P) r ↔ IsOptimalRatio P r := by
  rw [← e.coe_toContinuousAffineEquiv]
  exact isOptimalRatio_image_continuousAffineEquiv e.toContinuousAffineEquiv P r

/-- Affine isometry equivalences preserve `IsAdjacentOptimalRatio`. -/
theorem isAdjacentOptimalRatio_image_affineIsometryEquiv (e : E ≃ᵃⁱ[ℝ] F) (P : Set E) (r : ℝ) :
    IsAdjacentOptimalRatio (e '' P) r ↔ IsAdjacentOptimalRatio P r := by
  rw [← e.coe_toContinuousAffineEquiv]
  exact isAdjacentOptimalRatio_image_continuousAffineEquiv e.toContinuousAffineEquiv P r

end NormedTransport

section SmulAndVAdd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def smulContinuousAffineEquiv {c : ℝ} (hc : c ≠ 0) : E ≃ᴬ[ℝ] E :=
  ContinuousLinearEquiv.toContinuousAffineEquiv
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E c hc
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }

private lemma smulContinuousAffineEquiv_image {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    (smulContinuousAffineEquiv hc : E → E) '' P = c • P := by
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

private lemma constVAdd_image (a : E) (P : Set E) :
    (ContinuousAffineEquiv.constVAdd ℝ E a : E → E) '' P = a +ᵥ P := by ext; rfl

/-- Nonzero scalar dilation preserves `NoInteriorOverlap`. -/
theorem noInteriorOverlap_smul {c : ℝ} (hc : c ≠ 0) (P : Set E) (r : ℝ) :
    NoInteriorOverlap (c • P) r ↔ NoInteriorOverlap P r :=
  smulContinuousAffineEquiv_image hc P ▸
    noInteriorOverlap_image_continuousAffineEquiv (smulContinuousAffineEquiv hc) P r

/-- Positive scalar dilation preserves `NoInteriorOverlap`. -/
theorem noInteriorOverlap_smul_pos {c : ℝ} (hc : 0 < c) (P : Set E) (r : ℝ) :
    NoInteriorOverlap (c • P) r ↔ NoInteriorOverlap P r := noInteriorOverlap_smul hc.ne' P r

/-- Positive scalar dilation preserves `RegionsTouch`. -/
theorem regionsTouch_smul_pos {c : ℝ} (hc : 0 < c) (P : Set E) (r : ℝ) :
    RegionsTouch (c • P) r ↔ RegionsTouch P r :=
  smulContinuousAffineEquiv_image hc.ne' P ▸
    regionsTouch_image_continuousAffineEquiv (smulContinuousAffineEquiv hc.ne') P r

/-- Nonzero scalar dilation preserves `IsOptimalRatio`. -/
theorem isOptimalRatio_smul {c : ℝ} (hc : c ≠ 0) (P : Set E) (r : ℝ) :
    IsOptimalRatio (c • P) r ↔ IsOptimalRatio P r :=
  smulContinuousAffineEquiv_image hc P ▸
    isOptimalRatio_image_continuousAffineEquiv (smulContinuousAffineEquiv hc) P r

/-- Positive scalar dilation preserves `IsOptimalRatio`. -/
theorem isOptimalRatio_smul_pos {c : ℝ} (hc : 0 < c) (P : Set E) (r : ℝ) :
    IsOptimalRatio (c • P) r ↔ IsOptimalRatio P r := isOptimalRatio_smul hc.ne' P r

/-- Positive scalar dilation preserves `IsAdjacentOptimalRatio`. -/
theorem isAdjacentOptimalRatio_smul_pos {c : ℝ} (hc : 0 < c) (P : Set E) (r : ℝ) :
    IsAdjacentOptimalRatio (c • P) r ↔ IsAdjacentOptimalRatio P r :=
  smulContinuousAffineEquiv_image hc.ne' P ▸
    isAdjacentOptimalRatio_image_continuousAffineEquiv (smulContinuousAffineEquiv hc.ne') P r

/-- Translation preserves `NoInteriorOverlap`. -/
theorem noInteriorOverlap_vadd (a : E) (P : Set E) (r : ℝ) :
    NoInteriorOverlap (a +ᵥ P) r ↔ NoInteriorOverlap P r :=
  constVAdd_image a P ▸
    noInteriorOverlap_image_continuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ E a) P r

/-- Translation preserves `RegionsTouch`. -/
theorem regionsTouch_vadd (a : E) (P : Set E) (r : ℝ) :
    RegionsTouch (a +ᵥ P) r ↔ RegionsTouch P r :=
  constVAdd_image a P ▸
    regionsTouch_image_continuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ E a) P r

/-- Translation preserves `IsOptimalRatio`. -/
theorem isOptimalRatio_vadd (a : E) (P : Set E) (r : ℝ) :
    IsOptimalRatio (a +ᵥ P) r ↔ IsOptimalRatio P r :=
  constVAdd_image a P ▸
    isOptimalRatio_image_continuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ E a) P r

/-- Translation preserves `IsAdjacentOptimalRatio`. -/
theorem isAdjacentOptimalRatio_vadd (a : E) (P : Set E) (r : ℝ) :
    IsAdjacentOptimalRatio (a +ᵥ P) r ↔ IsAdjacentOptimalRatio P r :=
  constVAdd_image a P ▸
    isAdjacentOptimalRatio_image_continuousAffineEquiv
      (ContinuousAffineEquiv.constVAdd ℝ E a) P r

end SmulAndVAdd

end AffineTransport

end Papers.arxiv_2505_18669
