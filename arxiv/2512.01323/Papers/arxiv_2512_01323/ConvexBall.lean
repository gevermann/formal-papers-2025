module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Mishra, "Foundations of Simplicial
   Complexes:From Geometric Independence to Realizations", arXiv:2512.01323 (v1),
   https://arxiv.org/abs/2512.01323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Analysis.Convex.CoordinateSimplex
public import Papers.arxiv_2512_01323.Simplex
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Topology

/-!
# Homeomorphisms of Simplices and Convex Closures with Unit Balls and Ray Convexity

This module formalizes Section 3 Part 2 of Sanjay Mishra, *"Foundations of
Simplicial Complexes: From Geometric Independence to Realizations"* (`arXiv:2512.01323v1`):
homeomorphisms of geometric `n`-simplices and convex-set closures with Euclidean closed unit balls
carrying boundaries onto unit spheres, rays from a point, and the ray characterization of bounded
open convex sets. All results hold under standard Lean axioms.

## Main declarations

* `simplexHomeomorphCoordinateSimplex`, `simplexHomeomorphClosedBall`,
  `simplexHomeomorphClosedBall_mem_sphere_iff`, `simplexHomeomorphClosedBall_mem_ball_iff`,
  `simplexHomeomorphClosedBall_image_boundary`, and `simplexHomeomorphClosedBall_image_interior`.
* `rayFrom`, `rayFrom_def`, `mem_rayFrom_iff`, `self_mem_rayFrom`, `add_smul_mem_rayFrom`,
  `exampleRayR2_eq`, and `exampleRayR2_sample_points`.
* `rayFrom_inter_frontier_unique_of_convex`,
  `convex_iff_forall_mem_rayFrom_inter_frontier_unique`,
  `convex_iff_forall_mem_rayFrom_inter_frontier_unique_euclidean`, `nonConvexStarDomain`, and
  `counterexample_single_basepoint_rayFrom_not_convex`.
* `exists_homeomorph_closure_closedBall` and `exists_homeomorph_closure_closedBall_euclidean`.

## Source correspondence

Every public declaration corresponds to `SimpliciesAndSimplicialComplex.tex` (`arXiv:2512.01323v1`,
Section 3 `\label{s:Simplices}`, lines 2248–2352):

* Theorem 3.19 (`\label{t:}`, lines 2249–2287): `simplexHomeomorphCoordinateSimplex`,
  `simplexHomeomorphClosedBall`, `simplexHomeomorphClosedBall_mem_sphere_iff`,
  `simplexHomeomorphClosedBall_mem_ball_iff`, `simplexHomeomorphClosedBall_image_boundary`,
  `simplexHomeomorphClosedBall_image_interior`.
* Definition 3.20 and Example (`\label{d:Ray from a Point in Rn}`, lines 2289–2307): `rayFrom`,
  `rayFrom_def`, `mem_rayFrom_iff`, `self_mem_rayFrom`, `add_smul_mem_rayFrom`, `exampleRayR2_eq`,
  `exampleRayR2_sample_points`.
* Lemma 3.21 (`\label{l:Property of Convex Subset of R^n}`, lines 2311–2344):
  `rayFrom_inter_frontier_unique_of_convex`,
  `convex_iff_forall_mem_rayFrom_inter_frontier_unique`,
  `convex_iff_forall_mem_rayFrom_inter_frontier_unique_euclidean`, `nonConvexStarDomain`,
  `counterexample_single_basepoint_rayFrom_not_convex`.
* Lemma 3.22 (`\label{l:Homemorphism between Closure of Convex Set with Unit Ball}`,
  lines 2346–2348): `exists_homeomorph_closure_closedBall`,
  `exists_homeomorph_closure_closedBall_euclidean`.

## Formalization Notes

* In Lemma 3.21 (`\label{l:Property of Convex Subset of R^n}`, `arXiv:2512.01323v1`,
  lines 2311–2342), a single point `w ∈ U` is fixed before stating the converse. Unique boundary
  intersections along nonzero rays from one basepoint `w ∈ U` do not imply convexity
  (`nonConvexStarDomain`, `counterexample_single_basepoint_rayFrom_not_convex`); quantifying over
  all `w ∈ U`, as in the paper's converse proof (lines 2336–2341), gives the exact equivalence
  `convex_iff_forall_mem_rayFrom_inter_frontier_unique`.
-/

public section

namespace Papers.arxiv_2512_01323

open Set Finset

/-! ### Homeomorphism of an `n`-simplex with the closed unit ball -/

section SimplexClosedBall
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private def homeomorphSubtypeOfImageEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (hAB : e '' A = B) : A ≃ₜ B where
  toFun x := ⟨e x.1, hAB ▸ Set.mem_image_of_mem e x.2⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨a, ha, ha_eq⟩ : y.1 ∈ e '' A := hAB ▸ y.2
    rwa [← ha_eq, e.symm_apply_apply]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem homeomorphSubtypeOfImageEq_coe {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (hAB : e '' A = B) (x : A) :
    (homeomorphSubtypeOfImageEq e hAB x : Y) = e x.1 := by rfl

private theorem continuous_sum_univ {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] [Fintype ι] {f : ι → X → M}
    (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i, f i x := by
  classical
  have h : ∀ t : Finset ι, Continuous fun x ↦ ∑ i ∈ t, f i x := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private def coordSimplexWeights (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (1 - ∑ i : Fin n, y i) y

private theorem sum_coordSimplexWeights (y : Fin n → ℝ) :
    ∑ j : Fin (n + 1), coordSimplexWeights y j = 1 := by
  rw [Fin.sum_univ_succ]; simp [coordSimplexWeights]

/-- Homeomorphism between an `n`-simplex `s` and `TauCeti.coordinateSimplex (Fin n)`, eliminating
the `0`-th barycentric weight via `t₀ = 1 - ∑ i : Fin n, t_{i+1}`. -/
noncomputable def simplexHomeomorphCoordinateSimplex (s : Affine.Simplex ℝ E n) :
    ↥(convexHull ℝ (Set.range s.points)) ≃ₜ TauCeti.coordinateSimplex (Fin n) where
  toFun x := ⟨fun i : Fin n ↦ simplexBarycentricCoord s i.succ x,
    (TauCeti.mem_coordinateSimplex (Fin n) _).mpr
      ⟨fun i ↦ simplexBarycentricCoord_nonneg s i.succ x, by
        have hsum := sum_simplexBarycentricCoord s x
        rw [Fin.sum_univ_succ] at hsum; linarith [simplexBarycentricCoord_nonneg s 0 x]⟩⟩
  invFun y := ⟨(1 - ∑ i : Fin n, y.1 i) • s.points 0 + ∑ i : Fin n, y.1 i • s.points i.succ, by
    obtain ⟨hy0, hysum⟩ := (TauCeti.mem_coordinateSimplex (Fin n) y.1).mp y.2
    have hsum_eq : (1 - ∑ i : Fin n, y.1 i) • s.points 0 + ∑ i : Fin n, y.1 i • s.points i.succ =
        ∑ j : Fin (n + 1), coordSimplexWeights y.1 j • s.points j := by rw [Fin.sum_univ_succ]; rfl
    rw [hsum_eq, mem_convexHull_simplex_iff]
    exact ⟨coordSimplexWeights y.1, sum_coordSimplexWeights y.1,
      Fin.cases (sub_nonneg.mpr hysum) hy0, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hsum := sum_simplexBarycentricCoord s x
    have hsmul := sum_simplexBarycentricCoord_smul s x
    rw [Fin.sum_univ_succ] at hsum hsmul
    have h0 : 1 - ∑ i : Fin n, simplexBarycentricCoord s i.succ x =
        simplexBarycentricCoord s 0 x := by linarith
    dsimp only; rwa [h0]
  right_inv y := by
    apply Subtype.ext; ext i; symm
    have hsum_eq : ∑ j : Fin (n + 1), coordSimplexWeights y.1 j • s.points j =
        (1 - ∑ k : Fin n, y.1 k) • s.points 0 + ∑ k : Fin n, y.1 k • s.points k.succ := by
      rw [Fin.sum_univ_succ]; rfl
    exact eq_simplexBarycentricCoord_of_sum_eq_one (sum_coordSimplexWeights y.1) hsum_eq i.succ
  continuous_toFun :=
    (continuous_pi fun i : Fin n ↦ continuous_simplexBarycentricCoord s i.succ).subtype_mk _
  continuous_invFun := by
    have hc : ∀ i : Fin n, Continuous fun y : TauCeti.coordinateSimplex (Fin n) ↦ y.1 i :=
      fun i ↦ (continuous_apply i).comp continuous_subtype_val
    exact (((continuous_const.sub (continuous_sum_univ hc)).smul continuous_const).add
      (continuous_sum_univ fun i ↦ (hc i).smul continuous_const)).subtype_mk _

private theorem simplexHomeomorphCoordinateSimplex_coe_apply (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) (i : Fin n) :
    (simplexHomeomorphCoordinateSimplex s x : Fin n → ℝ) i =
      simplexBarycentricCoord s i.succ x := by rfl

private theorem simplexHomeomorphCoordinateSimplex_mem_frontier_iff (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) :
    (simplexHomeomorphCoordinateSimplex s x : Fin n → ℝ) ∈
        frontier (TauCeti.coordinateSimplex (Fin n)) ↔
      (x : E) ∈ intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points)) := by
  have hmem := (TauCeti.mem_coordinateSimplex (Fin n) _).mp
    (simplexHomeomorphCoordinateSimplex s x).2
  rw [TauCeti.mem_frontier_coordinateSimplex, and_iff_right hmem,
    mem_intrinsicFrontier_simplex_iff, Fin.exists_fin_succ]
  simp_rw [simplexHomeomorphCoordinateSimplex_coe_apply]
  have hsum := sum_simplexBarycentricCoord s x
  rw [Fin.sum_univ_succ] at hsum
  exact (or_congr Iff.rfl ⟨fun h1 ↦ by linarith, fun h0 ↦ by linarith⟩).trans or_comm

/-- Homeomorphism of an `n`-simplex `s` in a real normed space with the Euclidean closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
noncomputable def simplexHomeomorphClosedBall (s : Affine.Simplex ℝ E n) :
    ↥(convexHull ℝ (Set.range s.points)) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (simplexHomeomorphCoordinateSimplex s).trans
    (homeomorphSubtypeOfImageEq
      (Classical.choose (TauCeti.exists_homeomorph_coordinateSimplex (Fin n)))
      (Classical.choose_spec (TauCeti.exists_homeomorph_coordinateSimplex (Fin n))).1)

/-- `simplexHomeomorphClosedBall s` maps `x` into `Metric.sphere 0 1` iff `x` lies in the boundary
(`intrinsicFrontier`) of `s`. -/
theorem simplexHomeomorphClosedBall_mem_sphere_iff (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) :
    (simplexHomeomorphClosedBall s x : EuclideanSpace ℝ (Fin n)) ∈ Metric.sphere 0 1 ↔
      (x : E) ∈ intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points)) := by
  let e := Classical.choose (TauCeti.exists_homeomorph_coordinateSimplex (Fin n))
  have hspec := Classical.choose_spec (TauCeti.exists_homeomorph_coordinateSimplex (Fin n))
  have hval : (simplexHomeomorphClosedBall s x : EuclideanSpace ℝ (Fin n)) =
      e (simplexHomeomorphCoordinateSimplex s x).1 :=
    homeomorphSubtypeOfImageEq_coe e hspec.1 (simplexHomeomorphCoordinateSimplex s x)
  rw [hval, ← hspec.2.2, e.injective.mem_set_image,
    simplexHomeomorphCoordinateSimplex_mem_frontier_iff]

/-- `simplexHomeomorphClosedBall s` maps `x` into `Metric.ball 0 1` iff `x` lies in the interior
(`intrinsicInterior`) of `s`. -/
theorem simplexHomeomorphClosedBall_mem_ball_iff (s : Affine.Simplex ℝ E n)
    (x : convexHull ℝ (Set.range s.points)) :
    (simplexHomeomorphClosedBall s x : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 ↔
      (x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) := by
  rw [← Metric.closedBall_sdiff_sphere, Set.mem_sdiff,
    and_iff_right (simplexHomeomorphClosedBall s x).2, simplexHomeomorphClosedBall_mem_sphere_iff,
    intrinsicInterior_eq_sdiff_intrinsicFrontier, Set.mem_sdiff, and_iff_right x.2]

private theorem image_val_homeomorph_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set Y} (f : X ≃ₜ B) {P : X → Prop} {T : Set Y} (hTB : T ⊆ B)
    (hiff : ∀ x, (f x : Y) ∈ T ↔ P x) : Subtype.val '' (f '' {x | P x}) = T := by
  ext z; simp only [Set.mem_image, mem_ofPred_eq]
  refine ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hiff x).mpr hx, fun hz ↦ ?_⟩
  let z' : B := ⟨z, hTB hz⟩
  exact ⟨z', ⟨f.symm z', (hiff _).mp (by simpa [f.apply_symm_apply] using hz),
    f.apply_symm_apply z'⟩, rfl⟩

/-- `simplexHomeomorphClosedBall s` carries the boundary (`intrinsicFrontier`) of `s` onto
`Metric.sphere 0 1`. -/
theorem simplexHomeomorphClosedBall_image_boundary (s : Affine.Simplex ℝ E n) :
    Subtype.val '' (simplexHomeomorphClosedBall s ''
        {x | (x : E) ∈ intrinsicFrontier ℝ (convexHull ℝ (Set.range s.points))}) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  image_val_homeomorph_eq (simplexHomeomorphClosedBall s) Metric.sphere_subset_closedBall
    (simplexHomeomorphClosedBall_mem_sphere_iff s)

/-- `simplexHomeomorphClosedBall s` carries the interior (`intrinsicInterior`) of `s` onto
`Metric.ball 0 1`. -/
theorem simplexHomeomorphClosedBall_image_interior (s : Affine.Simplex ℝ E n) :
    Subtype.val '' (simplexHomeomorphClosedBall s ''
        {x | (x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))}) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  image_val_homeomorph_eq (simplexHomeomorphClosedBall s) Metric.ball_subset_closedBall
    (simplexHomeomorphClosedBall_mem_ball_iff s)

end SimplexClosedBall

/-! ### Rays emanating from a point and planar example -/

/-- The closed ray emanating from `w` in direction `p`, consisting of all points `w + t • p` with
`0 ≤ t`. -/
def rayFrom {E : Type*} [AddCommGroup E] [Module ℝ E] (w p : E) : Set E :=
  {x : E | ∃ t : ℝ, 0 ≤ t ∧ x = w + t • p}

/-- Unfolded set-builder presentation of `rayFrom w p`. -/
theorem rayFrom_def {E : Type*} [AddCommGroup E] [Module ℝ E] (w p : E) :
    rayFrom w p = {x : E | ∃ t : ℝ, 0 ≤ t ∧ x = w + t • p} := by rfl

/-- Membership in `rayFrom w p` holds iff `x = w + t • p` for some `t ≥ 0`. -/
@[simp] theorem mem_rayFrom_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {w p x : E} :
    x ∈ rayFrom w p ↔ ∃ t : ℝ, 0 ≤ t ∧ x = w + t • p := by rfl

/-- The basepoint `w` belongs to `rayFrom w p` (at `t = 0`). -/
theorem self_mem_rayFrom {E : Type*} [AddCommGroup E] [Module ℝ E] (w p : E) :
    w ∈ rayFrom w p := ⟨0, le_rfl, by simp⟩

/-- Any nonnegative displacement `w + t • p` (`0 ≤ t`) belongs to `rayFrom w p`. -/
theorem add_smul_mem_rayFrom {E : Type*} [AddCommGroup E] [Module ℝ E] (w p : E) {t : ℝ}
    (ht : 0 ≤ t) : w + t • p ∈ rayFrom w p := ⟨t, ht, rfl⟩

/-- Coordinate formula for the ray in `ℝ²` from `w = (1, 2)` in direction `p = (3, 1)`. -/
theorem exampleRayR2_eq :
    rayFrom (WithLp.toLp 2 ![(1 : ℝ), 2]) (WithLp.toLp 2 ![(3 : ℝ), 1]) =
      {x : EuclideanSpace ℝ (Fin 2) |
        ∃ t : ℝ, 0 ≤ t ∧ x = WithLp.toLp 2 ![1 + 3 * t, 2 + t]} := by
  ext x; simp only [mem_rayFrom_iff, mem_ofPred_eq]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hpt : WithLp.toLp 2 ![(1 : ℝ), 2] + t • WithLp.toLp 2 ![(3 : ℝ), 1] =
      WithLp.toLp 2 ![1 + 3 * t, 2 + t] := by ext i; fin_cases i <;> simp [mul_comm]
  rw [hpt]

/-- Sampled points along `rayFrom (1, 2) (3, 1)` at `t = 0, 1, 1/2, 2` yield `(1, 2)`, `(4, 3)`,
`(5/2, 5/2)`, and `(7, 4)`, each belonging to the ray. -/
theorem exampleRayR2_sample_points :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    (w + (0 : ℝ) • p = WithLp.toLp 2 ![1, 2] ∧ WithLp.toLp 2 ![(1 : ℝ), 2] ∈ rayFrom w p) ∧
      (w + (1 : ℝ) • p = WithLp.toLp 2 ![4, 3] ∧ WithLp.toLp 2 ![(4 : ℝ), 3] ∈ rayFrom w p) ∧
      (w + (1 / 2 : ℝ) • p = WithLp.toLp 2 ![5 / 2, 5 / 2] ∧
        WithLp.toLp 2 ![(5 / 2 : ℝ), 5 / 2] ∈ rayFrom w p) ∧
      (w + (2 : ℝ) • p = WithLp.toLp 2 ![7, 4] ∧ WithLp.toLp 2 ![(7 : ℝ), 4] ∈ rayFrom w p) := by
  intro w p
  have hpt (t a b : ℝ) (ha : 1 + t * 3 = a) (hb : 2 + t = b) :
      w + t • p = WithLp.toLp 2 ![a, b] := by
    ext i; fin_cases i <;> simp [w, p, ha, hb]
  exact ⟨⟨hpt 0 1 2 (by norm_num) (by norm_num),
      ⟨0, by norm_num, (hpt 0 1 2 (by norm_num) (by norm_num)).symm⟩⟩,
    ⟨hpt 1 4 3 (by norm_num) (by norm_num),
      ⟨1, by norm_num, (hpt 1 4 3 (by norm_num) (by norm_num)).symm⟩⟩,
    ⟨hpt (1 / 2) (5 / 2) (5 / 2) (by norm_num) (by norm_num),
      ⟨1 / 2, by norm_num, (hpt (1 / 2) (5 / 2) (5 / 2) (by norm_num) (by norm_num)).symm⟩⟩,
    ⟨hpt 2 7 4 (by norm_num) (by norm_num),
      ⟨2, by norm_num, (hpt 2 7 4 (by norm_num) (by norm_num)).symm⟩⟩⟩

/-! ### Ray characterization of bounded open convex sets and single-basepoint counterexample -/

section RayConvexity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private theorem add_csSup_smul_mem_closure {U : Set E} {S : Set ℝ} (hS_ne : S.Nonempty)
    (hS_bdd : BddAbove S) (w p : E) (hSU : ∀ t ∈ S, w + t • p ∈ U) :
    w + sSup S • p ∈ closure U := by
  rw [Metric.mem_closure_iff]; intro ε hε
  have hδ : 0 < ε / (‖p‖ + 1) := div_pos hε (by positivity)
  obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self (sSup S) hδ)
  refine ⟨w + t • p, hSU t htS, ?_⟩
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (le_csSup hS_bdd htS))]
  calc (sSup S - t) * ‖p‖
    _ ≤ (ε / (‖p‖ + 1)) * ‖p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p)
    _ < (ε / (‖p‖ + 1)) * (‖p‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖p‖) hδ
    _ = ε := div_mul_cancel₀ ε (by positivity)

private theorem isOpen_preimage_ray {U : Set E} (hU_open : IsOpen U) (w p : E) :
    IsOpen {t : ℝ | w + t • p ∈ U} :=
  hU_open.preimage (continuous_const.add (continuous_id.smul continuous_const))

private theorem exists_sup_ray_exit {U : Set E} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {w : E} (hw : w ∈ U) {p : E} (hp : p ≠ 0) :
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ w + t • p ∈ U}
    S.Nonempty ∧ BddAbove S ∧ 0 < sSup S ∧ w + sSup S • p ∈ frontier U := by
  intro S
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hw⟩
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall w
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hS_bdd : BddAbove S := ⟨max 0 (R / ‖p‖), fun t ⟨ht0, htU⟩ ↦ by
    have hnorm : ‖(w + t • p) - w‖ ≤ R := by simpa [dist_eq_norm] using hR htU
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hnorm
    exact le_max_of_le_right ((le_div_iff₀ hp_pos).mpr hnorm)⟩
  obtain ⟨δ, hδ, hball0⟩ := Metric.isOpen_iff.mp (isOpen_preimage_ray hU_open w p) 0
    (by simpa using hw)
  have hδ2 : δ / 2 ∈ S := ⟨by positivity, hball0 (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)⟩
  have hT_pos : 0 < sSup S := lt_of_lt_of_le (half_pos hδ) (le_csSup hS_bdd hδ2)
  have hT_not_mem : w + sSup S • p ∉ U := fun hTU ↦ by
    obtain ⟨η, hη, hballT⟩ := Metric.isOpen_iff.mp (isOpen_preimage_ray hU_open w p) (sSup S) hTU
    have hmem : sSup S + η / 2 ∈ S := ⟨by linarith [hT_pos, half_pos hη], hballT (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith)⟩
    linarith [le_csSup hS_bdd hmem]
  rw [hU_open.frontier_eq]
  exact ⟨hS_ne, hS_bdd, hT_pos,
    add_csSup_smul_mem_closure hS_ne hS_bdd w p (fun _ ht ↦ ht.2), hT_not_mem⟩

/-- Every ray in a nonzero direction `p ≠ 0` emanating from an interior point `w ∈ U` of a bounded
open convex subset `U` intersects `frontier U` in a unique point. -/
theorem rayFrom_inter_frontier_unique_of_convex {U : Set E} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) {w : E} (hw : w ∈ U) {p : E}
    (hp : p ≠ 0) : ∃! x : E, x ∈ frontier U ∧ x ∈ rayFrom w p := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ w + t • p ∈ U}
  obtain ⟨hS_ne, _, hT_pos, hT_fr⟩ := exists_sup_ray_exit hU_open hU_bdd hw hp
  refine ⟨w + sSup S • p, ⟨hT_fr, add_smul_mem_rayFrom w p hT_pos.le⟩, ?_⟩
  rintro x ⟨hx_fr, t, ht0, rfl⟩
  have hcomb_eq (r u : ℝ) (hu : u ≠ 0) : (1 - r / u) • w + (r / u) • (w + u • p) = w + r • p := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ r hu]
  rcases lt_trichotomy t (sSup S) with ht_lt | rfl | ht_gt
  · obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup hS_ne ht_lt
    have ht'_pos : 0 < t' := lt_of_le_of_lt ht0 htt'
    exact ((hU_open.frontier_eq ▸ hx_fr).2 (hcomb_eq t t' ht'_pos.ne' ▸ hU_conv hw ht'S.2
      (sub_nonneg.mpr ((div_le_one ht'_pos).mpr htt'.le)) (div_nonneg ht0 ht'_pos.le)
      (sub_add_cancel 1 (t / t')))).elim
  · rfl
  · have ht_pos : 0 < t := hT_pos.trans ht_gt
    have hT_int : w + sSup S • p ∈ interior U := hcomb_eq (sSup S) t ht_pos.ne' ▸
      hU_conv.combo_interior_closure_mem_interior (hU_open.interior_eq.symm ▸ hw)
        (frontier_subset_closure hx_fr) (sub_pos.mpr ((div_lt_one ht_pos).mpr ht_gt))
        (div_nonneg hT_pos.le ht_pos.le) (sub_add_cancel 1 (sSup S / t))
    exact ((hU_open.frontier_eq ▸ hT_fr).2 (interior_subset hT_int)).elim

/-- Ray characterization of bounded open convex sets in a real normed space: a bounded open set `U`
is convex iff for every point `w ∈ U` and every nonzero direction `p ≠ 0`, `rayFrom w p` meets
`frontier U` in a unique point. -/
theorem convex_iff_forall_mem_rayFrom_inter_frontier_unique {U : Set E} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) :
    Convex ℝ U ↔ ∀ w ∈ U, ∀ p : E, p ≠ 0 → ∃! x : E, x ∈ frontier U ∧ x ∈ rayFrom w p := by
  refine ⟨fun hU_conv w hw p hp ↦
    rayFrom_inter_frontier_unique_of_convex hU_open hU_bdd hU_conv hw hp, fun hray ↦ ?_⟩
  rw [convex_iff_openSegment_subset]
  rintro a ha b hb x ⟨α, β, hα, hβ, hαβ, rfl⟩
  by_cases hab : a = b
  · subst hab; rw [← add_smul, hαβ, one_smul]; exact ha
  have hp : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hseg : α • a + β • b = a + β • (b - a) := by
    have hα_eq : α = 1 - β := by linarith
    rw [hα_eq, sub_smul, one_smul, smul_sub]; abel
  rw [hseg]; by_contra hx_not_U
  let p : E := b - a
  let S₁ : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ β ∧ a + t • p ∈ U}
  have hS₁_ne : S₁.Nonempty := ⟨0, le_rfl, hβ.le, by simpa using ha⟩
  have hS₁_bdd : BddAbove S₁ := ⟨β, fun _ ht ↦ ht.2.1⟩
  let t₁ : ℝ := sSup S₁
  have ht₁_nonneg : 0 ≤ t₁ := le_csSup hS₁_bdd ⟨le_rfl, hβ.le, by simpa using ha⟩
  have ht₁_le_β : t₁ ≤ β := csSup_le hS₁_ne fun _ ht ↦ ht.2.1
  have ht₁_not_U : a + t₁ • p ∉ U := by
    rcases ht₁_le_β.eq_or_lt with h_eq | h_lt
    · rwa [h_eq]
    · intro ht₁U
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (isOpen_preimage_ray hU_open a p) t₁ ht₁U
      let δ : ℝ := min (η / 2) (β - t₁)
      have hδ_pos : 0 < δ := lt_min (half_pos hη) (sub_pos.mpr h_lt)
      have hmem : t₁ + δ ∈ S₁ := ⟨by linarith, by linarith [min_le_right (η / 2) (β - t₁)],
        hball (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
          linarith [min_le_left (η / 2) (β - t₁)])⟩
      linarith [le_csSup hS₁_bdd hmem]
  have hx₁_fr : a + t₁ • p ∈ frontier U := hU_open.frontier_eq.symm ▸
    ⟨add_csSup_smul_mem_closure hS₁_ne hS₁_bdd a p fun _ ht ↦ ht.2.2, ht₁_not_U⟩
  obtain ⟨_, _, ht₂_pos, hx₂_fr⟩ := exists_sup_ray_exit hU_open hU_bdd hb hp
  let t₂ : ℝ := sSup {t : ℝ | 0 ≤ t ∧ b + t • p ∈ U}
  have hx₂_eq : b + t₂ • p = a + (1 + t₂) • p := by
    rw [add_smul, one_smul, ← add_assoc, add_sub_cancel]
  obtain ⟨_, _, hz_uniq⟩ := hray a ha p hp
  have hz₁ := hz_uniq (a + t₁ • p) ⟨hx₁_fr, add_smul_mem_rayFrom a p ht₁_nonneg⟩
  have hz₂ := hz_uniq (a + (1 + t₂) • p)
    ⟨hx₂_eq ▸ hx₂_fr, add_smul_mem_rayFrom a p (by linarith)⟩
  have hsub : (t₁ - (1 + t₂)) • p = 0 := by
    rw [sub_smul, sub_eq_zero]; exact add_left_cancel (hz₁.trans hz₂.symm)
  rcases smul_eq_zero.mp hsub with ht_eq | hp0
  · linarith
  · exact hp hp0

/-- Euclidean specialization of `convex_iff_forall_mem_rayFrom_inter_frontier_unique` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem convex_iff_forall_mem_rayFrom_inter_frontier_unique_euclidean
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    Convex ℝ U ↔ ∀ w ∈ U, ∀ p : EuclideanSpace ℝ (Fin n), p ≠ 0 →
      ∃! x : EuclideanSpace ℝ (Fin n), x ∈ frontier U ∧ x ∈ rayFrom w p :=
  convex_iff_forall_mem_rayFrom_inter_frontier_unique hU_open hU_bdd

/-! ### Counterexample to the single-basepoint converse -/

private noncomputable def starGauge (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt |x.ofLp 0| + Real.sqrt |x.ofLp 1|

private theorem continuous_starGauge : Continuous starGauge :=
  (Real.continuous_sqrt.comp
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)).abs)).add
    (Real.continuous_sqrt.comp
      (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)).abs))

/-- Planar astroid-like open star domain `{x ∈ ℝ² | √|x₀| + √|x₁| < 1}` around `0`. -/
def nonConvexStarDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | Real.sqrt |x.ofLp 0| + Real.sqrt |x.ofLp 1| < 1}

private theorem starGauge_smul {t : ℝ} (ht : 0 ≤ t) (p : EuclideanSpace ℝ (Fin 2)) :
    starGauge (t • p) = Real.sqrt t * starGauge p := by
  simp only [starGauge, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
    Real.sqrt_mul ht, mul_add]

private theorem starGauge_pos_of_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    0 < starGauge p := by
  refine lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun h0 ↦ hp ?_
  have h0' : Real.sqrt |p.ofLp 0| + Real.sqrt |p.ofLp 1| = 0 := h0.symm
  have hs0 : Real.sqrt |p.ofLp 0| = 0 :=
    le_antisymm (by linarith [Real.sqrt_nonneg |p.ofLp 1|]) (Real.sqrt_nonneg _)
  have hs1 : Real.sqrt |p.ofLp 1| = 0 :=
    le_antisymm (by linarith [Real.sqrt_nonneg |p.ofLp 0|]) (Real.sqrt_nonneg _)
  ext i; fin_cases i
  · exact abs_eq_zero.mp (le_antisymm (Real.sqrt_eq_zero'.mp hs0) (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm (Real.sqrt_eq_zero'.mp hs1) (abs_nonneg _))

private theorem isOpen_nonConvexStarDomain : IsOpen nonConvexStarDomain :=
  isOpen_lt continuous_starGauge continuous_const

private theorem isBounded_nonConvexStarDomain : Bornology.IsBounded nonConvexStarDomain := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  have hx' : Real.sqrt |x.ofLp 0| + Real.sqrt |x.ofLp 1| < 1 := hx
  have hxi (i : Fin 2) : |x.ofLp i| ≤ 1 := by
    have hle : Real.sqrt |x.ofLp i| ≤ 1 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        linarith [Real.sqrt_nonneg |x.ofLp 0|, Real.sqrt_nonneg |x.ofLp 1|]
    have hsq : (Real.sqrt |x.ofLp i|) ^ 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg |x.ofLp i|]
    rwa [Real.sq_sqrt (abs_nonneg _)] at hsq
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith [hxi 0, hxi 1, abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
  nlinarith [norm_nonneg x]

private theorem frontier_nonConvexStarDomain_eq :
    frontier nonConvexStarDomain = {x | starGauge x = 1} := by
  rw [isOpen_nonConvexStarDomain.frontier_eq]; ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  refine ⟨fun ⟨hx_cl, hx_not⟩ ↦ ?_, fun hx1 ↦ ?_⟩
  · have hcl_sub : closure nonConvexStarDomain ⊆ {y | starGauge y ≤ 1} :=
      closure_minimal (fun y hy ↦ by
        have hy' : starGauge y < 1 := hy
        change starGauge y ≤ 1; exact hy'.le) (isClosed_le continuous_starGauge continuous_const)
    have hnx : ¬ starGauge x < 1 := hx_not
    linarith [show starGauge x ≤ 1 from hcl_sub hx_cl, not_lt.mp hnx]
  · refine ⟨?_, by change ¬ starGauge x < 1; linarith⟩
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp [starGauge] at hx1)
    rw [Metric.mem_closure_iff]; intro ε hε
    let r : ℝ := max 0 (1 - ε / (2 * ‖x‖))
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr1 : r < 1 := max_lt zero_lt_one (sub_lt_self 1 (div_pos hε (by positivity)))
    refine ⟨r • x, ?_, ?_⟩
    · change starGauge (r • x) < 1
      rw [starGauge_smul hr0, hx1, mul_one]; simpa using Real.sqrt_lt_sqrt hr0 hr1
    · have hsub : dist x (r • x) = (1 - r) * ‖x‖ := by
        have h1 : x - r • x = (1 - r) • x := by rw [sub_smul, one_smul]
        rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)]
      rw [hsub]
      have hle : 1 - r ≤ ε / (2 * ‖x‖) := by linarith [le_max_right 0 (1 - ε / (2 * ‖x‖))]
      calc (1 - r) * ‖x‖ ≤ (ε / (2 * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right hle hx_norm.le
        _ = ε / 2 := by field_simp [hx_norm.ne']
        _ < ε := half_lt_self hε

private theorem rayFrom_zero_inter_frontier_unique_nonConvexStarDomain
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ∃! x : EuclideanSpace ℝ (Fin 2), x ∈ frontier nonConvexStarDomain ∧ x ∈ rayFrom 0 p := by
  have hgp : 0 < starGauge p := starGauge_pos_of_ne_zero hp
  let t₀ : ℝ := (starGauge p)⁻¹ ^ 2
  refine ⟨t₀ • p, ⟨?_, ⟨t₀, sq_nonneg _, by simp⟩⟩, ?_⟩
  · rw [frontier_nonConvexStarDomain_eq, mem_ofPred_eq, starGauge_smul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hgp.le), inv_mul_cancel₀ hgp.ne']
  · rintro y ⟨hy_fr, t, ht0, rfl⟩
    rw [zero_add] at hy_fr ⊢
    rw [frontier_nonConvexStarDomain_eq, mem_ofPred_eq, starGauge_smul ht0] at hy_fr
    have ht_eq : t = t₀ := by rw [← Real.sq_sqrt ht0, eq_inv_of_mul_eq_one_left hy_fr]
    rw [ht_eq]

private theorem not_convex_nonConvexStarDomain : ¬ Convex ℝ nonConvexStarDomain := by
  intro hconv
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(9 / 16 : ℝ), 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (9 / 16 : ℝ)]
  have hsqrt916 : Real.sqrt (9 / 16 : ℝ) = 3 / 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have ha : a ∈ nonConvexStarDomain := by
    change Real.sqrt |a.ofLp 0| + Real.sqrt |a.ofLp 1| < 1
    simp [a, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16), hsqrt916]; norm_num
  have hb : b ∈ nonConvexStarDomain := by
    change Real.sqrt |b.ofLp 0| + Real.sqrt |b.ofLp 1| < 1
    simp [b, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16), hsqrt916]; norm_num
  have hm' : Real.sqrt |((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b).ofLp 0| +
      Real.sqrt |((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b).ofLp 1| < 1 :=
    hconv ha hb (by norm_num) (by norm_num) (by norm_num)
  have hc0 : |((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b).ofLp 0| = 9 / 32 := by simp [a, b]; norm_num
  have hc1 : |((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b).ofLp 1| = 9 / 32 := by simp [a, b]; norm_num
  rw [hc0, hc1] at hm'
  nlinarith [Real.sqrt_nonneg (9 / 32 : ℝ),
    show Real.sqrt (9 / 32 : ℝ) ^ 2 = 9 / 32 from Real.sq_sqrt (by norm_num)]

/-- Bundled counterexample witnessing that for a single fixed basepoint `w ∈ U` in a bounded open
set `U ⊆ ℝ²`, uniqueness of boundary intersections along all nonzero rays from `w` does not imply
convexity of `U`. -/
theorem counterexample_single_basepoint_rayFrom_not_convex :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ nonConvexStarDomain ∧
      IsOpen nonConvexStarDomain ∧
      Bornology.IsBounded nonConvexStarDomain ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 →
        ∃! x, x ∈ frontier nonConvexStarDomain ∧ x ∈ rayFrom 0 p) ∧
      ¬ Convex ℝ nonConvexStarDomain :=
  ⟨by simp [nonConvexStarDomain], isOpen_nonConvexStarDomain, isBounded_nonConvexStarDomain,
    fun _ hp ↦ rayFrom_zero_inter_frontier_unique_nonConvexStarDomain hp,
    not_convex_nonConvexStarDomain⟩

end RayConvexity

/-! ### Homeomorphism between the closure of a bounded open convex set and the closed unit ball -/

private theorem image_subtype_val_subset {E : Type*} {A S : Set E} (hSA : S ⊆ A) :
    Subtype.val '' {x : A | (x : E) ∈ S} = S := by
  ext y; simp only [Set.mem_image, mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
    exists_eq_right_right, and_iff_left_iff_imp]
  exact fun hy ↦ hSA hy

/-- For any nonempty bounded open convex subset `U` of a real normed space `E`, there exists a
homeomorphism between `closure U` and `Metric.closedBall (0 : E) 1` carrying `frontier U` onto
`Metric.sphere (0 : E) 1` and `U` onto `Metric.ball (0 : E) 1`. -/
theorem exists_homeomorph_closure_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) :
    ∃ e : ↥(closure U) ≃ₜ Metric.closedBall (0 : E) 1,
      Subtype.val '' (e '' {x : closure U | (x : E) ∈ frontier U}) = Metric.sphere (0 : E) 1 ∧
      Subtype.val '' (e '' {x : closure U | (x : E) ∈ U}) = Metric.ball (0 : E) 1 := by
  obtain ⟨h, hint, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hU_conv (hU_open.interior_eq.symm ▸ hU_ne) hU_bdd
  let e := homeomorphSubtypeOfImageEq h hcl
  have hcomp : (Subtype.val ∘ e : ↥(closure U) → E) = h ∘ Subtype.val :=
    funext fun x ↦ homeomorphSubtypeOfImageEq_coe h hcl x
  exact ⟨e, by rw [← Set.image_comp, hcomp, Set.image_comp,
      image_subtype_val_subset frontier_subset_closure, hfr],
    by rw [← Set.image_comp, hcomp, Set.image_comp, image_subtype_val_subset subset_closure,
      ← hU_open.interior_eq, hint]⟩

/-- Euclidean specialization of `exists_homeomorph_closure_closedBall` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_homeomorph_closure_closedBall_euclidean {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ e : ↥(closure U) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Subtype.val '' (e '' {x : closure U | (x : EuclideanSpace ℝ (Fin n)) ∈ frontier U}) =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      Subtype.val '' (e '' {x : closure U | (x : EuclideanSpace ℝ (Fin n)) ∈ U}) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  exists_homeomorph_closure_closedBall hU_conv hU_bdd hU_open hU_ne

end Papers.arxiv_2512_01323
