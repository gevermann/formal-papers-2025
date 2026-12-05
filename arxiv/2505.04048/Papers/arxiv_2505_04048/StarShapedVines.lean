module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.PHTCounterexample
public import Papers.arxiv_2505_04048.StarShapedMonodromy

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Extremal Vertices, External Edges, and Finite Vine Count Bounds (Section 4.2)

This module formalizes the geometric extremal-vertex and finite-vine-count results of Section 4.2
of Munch–Wang–Wenk (`arXiv:2505.04048`, `main.tex` L840–L879):

- **Extremal vertices & Wang 2024 Lemma 2.5 (`isExtremalVertex_iff_exists_localMin`, L845–L847)**:
  for a finite planar simplicial complex `K`, a vertex `v` lies outside the convex hull of its
  neighbors (`IsExtremalVertex K v`) iff `v` is a strict local minimum for some direction `θ`.
- **External edges & Lemma 4.5 (`extremal_vertex_diag_endpoints`, L848–L871)**:
  supporting half-plane normals `IsExternalEdgeNormal` and external edges `IsExternalEdge` (proved
  to lie in `frontier (convexHull ℝ (insert v.1 (neighborPts K v)))`); for an extremal vertex `v`
  in general position, any diagonal-hitting configuration `(v, v')` at `θ` has `v'` equal to one of
  at most two external edges and `unitVec θ` equal to one of their two supporting normals `ω₁, ω₂`.
- **Finite vine count bound (`card_starShapedFiniteVines_le_extremal`, L876–L877)**:
  every finite star-shaped complex in general position admits a finite vine decomposition with
  single-excursion vines of cardinality `≤ |ext(V)|`.
- **Total-vine vs. finite-vine distinction (`three_leaf_star_total_vines_gt_extremal`, L840 vs.
  L876–L877)**: explicit 3-leaf star complex in general position with `|ext(V)| = 3` and `≥ 3`
  finite vines (hence `≥ 4 = |ext(V)| + 1` total vines including the infinite essential vine).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Extremal Vertices and Wang 2024 Lemma 2.5 (L841–L847) -/

/-- The set of neighbor positions `{w.1 | w ~ v in oneSkeleton K}` of a vertex `v`. -/
def neighborPts (K : Geometry.SimplicialComplex ℝ Plane) (v : K.vertices) : Set Plane :=
  { x : Plane | ∃ w : K.vertices, (oneSkeleton K).Adj w v ∧ w.1 = x }

theorem mem_neighborPts_iff {K : Geometry.SimplicialComplex ℝ Plane} {v : K.vertices} {x : Plane} :
    x ∈ neighborPts K v ↔ ∃ w : K.vertices, (oneSkeleton K).Adj w v ∧ w.1 = x := by
  exact Iff.rfl

/-- A vertex `v` of `K` is **extremal** (`main.tex` L845) if it does not lie in the convex hull of
its neighbors in `oneSkeleton K`. -/
def IsExtremalVertex (K : Geometry.SimplicialComplex ℝ Plane) (v : K.vertices) : Prop :=
  v.1 ∉ convexHull ℝ (neighborPts K v)

theorem isExtremalVertex_iff {K : Geometry.SimplicialComplex ℝ Plane} {v : K.vertices} :
    IsExtremalVertex K v ↔ v.1 ∉ convexHull ℝ (neighborPts K v) := by
  exact Iff.rfl

/-- The finite set `ext(V)` of extremal vertices of a finite simplicial complex `K`
(`main.tex` L846). -/
noncomputable def extremalVertices (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) : Finset K.vertices :=
  let _ := Classical.propDecidable
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  Finset.univ.filter fun v => IsExtremalVertex K v

theorem mem_extremalVertices_iff {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (v : K.vertices) :
    v ∈ extremalVertices K hfin ↔ IsExtremalVertex K v := by
  classical
  unfold extremalVertices
  simp

private theorem plane_basis_decomp (x : Plane) :
    x = x 0 • mkPlane 1 0 + x 1 • mkPlane 0 1 := by
  ext i
  fin_cases i
  · change x 0 = (x 0 • mkPlane 1 0 + x 1 • mkPlane 0 1) 0
    simp [PiLp.add_apply, PiLp.smul_apply, mkPlane_apply_zero]
  · change x 1 = (x 0 • mkPlane 1 0 + x 1 • mkPlane 0 1) 1
    simp [PiLp.add_apply, PiLp.smul_apply, mkPlane_apply_one]

private theorem exists_unitVec_eq_div_norm {a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) :
    ∃ θ : ℝ, Real.cos θ = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
      Real.sin θ = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have ha_le : |a| ≤ r := by
    have h1 : |a| ^ 2 ≤ r ^ 2 := by rw [sq_abs, hr_sq]; linarith [sq_nonneg b]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (abs_nonneg a), Real.sqrt_sq (le_of_lt hr_pos)] at h2
  have hdiv_lo : -1 ≤ a / r := by
    rw [le_div_iff₀ hr_pos]; linarith [(abs_le.mp ha_le).1]
  have hdiv_hi : a / r ≤ 1 := by
    rw [div_le_iff₀ hr_pos]; linarith [(abs_le.mp ha_le).2]
  have h1sub : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hrne]
    linarith [hr_sq]
  let α := Real.arccos (a / r)
  have hcos_α : Real.cos α = a / r := Real.cos_arccos hdiv_lo hdiv_hi
  have hsin_α : Real.sin α = |b / r| := by
    rw [Real.sin_arccos, h1sub, Real.sqrt_sq_eq_abs]
  by_cases hb : 0 ≤ b
  · refine ⟨α, hcos_α, ?_⟩
    rw [hsin_α, abs_of_nonneg (div_nonneg hb (le_of_lt hr_pos))]
  · refine ⟨-α, by rw [Real.cos_neg, hcos_α], ?_⟩
    rw [Real.sin_neg, hsin_α, abs_of_neg (div_neg_of_neg_of_pos (lt_of_not_ge hb) hr_pos), neg_neg]

/-- **Wang 2024 Lemma 2.5 (`main.tex` L845–L847)**: for any finite planar simplicial complex `K`,
a vertex `v` is extremal (`v ∉ conv(N_K(v))`) if and only if there exists a direction `θ` in which
`v` is a strict local minimum of `h_{ω(θ)}` (giving birth to a 0-dimensional class). -/
theorem isExtremalVertex_iff_exists_localMin {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (v : K.vertices) :
    IsExtremalVertex K v ↔ ∃ θ : ℝ, IsLocalMinAt K θ v := by
  classical
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  constructor
  · intro hext
    rw [isExtremalVertex_iff] at hext
    by_cases hne : (neighborPts K v).Nonempty
    · have hfin_nbr : (neighborPts K v).Finite := by
        have hsub : neighborPts K v ⊆ Subtype.val '' (Set.univ : Set K.vertices) := by
          rintro x ⟨w, _, rfl⟩; exact ⟨w, trivial, rfl⟩
        exact (Set.toFinite _).subset hsub
      have hconv : Convex ℝ (convexHull ℝ (neighborPts K v)) := convex_convexHull ℝ _
      have hclosed : IsClosed (convexHull ℝ (neighborPts K v)) :=
        (hfin_nbr.isCompact_convexHull (𝕜 := ℝ)).isClosed
      obtain ⟨f, u, hfv, hf_nbr⟩ := geometric_hahn_banach_point_closed hconv hclosed hext
      let a := f (mkPlane 1 0)
      let b := f (mkPlane 0 1)
      have hf_eq : ∀ x : Plane, f x = x 0 * a + x 1 * b := fun x => by
        conv_lhs => rw [plane_basis_decomp x]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      obtain ⟨x₀, hx₀⟩ := hne
      have hfx₀ : u < f x₀ := hf_nbr x₀ (subset_convexHull ℝ _ hx₀)
      have hpos : 0 < a ^ 2 + b ^ 2 := by
        by_contra hle; push Not at hle
        have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have h1 : f v.1 = 0 := by rw [hf_eq, ha0, hb0]; ring
        have h2 : f x₀ = 0 := by rw [hf_eq, ha0, hb0]; ring
        linarith
      obtain ⟨θ, hcos, hsin⟩ := exists_unitVec_eq_div_norm hpos
      refine ⟨θ, ?_⟩
      rw [isLocalMinAt_iff]
      intro w hadj
      have hfw : u < f w.1 := hf_nbr w.1 (subset_convexHull ℝ _ ⟨w, hadj, rfl⟩)
      have hr_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hpos
      have hh_eq : ∀ x : Plane, heightFn (unitVec θ) x = f x / Real.sqrt (a ^ 2 + b ^ 2) :=
        fun x => by
          rw [heightFn_unitVec, hcos, hsin, hf_eq]
          ring
      rw [hh_eq v.1, hh_eq w.1]
      exact div_lt_div_of_pos_right (hfv.trans hfw) hr_pos
    · refine ⟨0, ?_⟩
      rw [isLocalMinAt_iff]
      intro w hadj
      exact absurd ⟨w.1, w, hadj, rfl⟩ hne
  · rintro ⟨θ, hmin⟩
    rw [isExtremalVertex_iff]
    let nbrFin : Finset Plane :=
      (Finset.univ.filter fun w : K.vertices => (oneSkeleton K).Adj w v).image Subtype.val
    have hnbr_coe : (nbrFin : Set Plane) = neighborPts K v := by
      ext x
      simp only [nbrFin, Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_image, Set.mem_ofPred_eq, mem_neighborPts_iff]
    by_cases hne : nbrFin.Nonempty
    · let m := (nbrFin.image (heightFn (unitVec θ))).min' (hne.image _)
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.mem_image.mp
        (Finset.min'_mem (nbrFin.image (heightFn (unitVec θ))) (hne.image _))
      have hx₀_nbr : x₀ ∈ neighborPts K v := by rw [← hnbr_coe]; exact hx₀_mem
      obtain ⟨w₀, hw₀_adj, rfl⟩ := hx₀_nbr
      have hv_lt_m : heightFn (unitVec θ) v.1 < m := by
        dsimp only [m]; rw [← hx₀_eq]; exact (isLocalMinAt_iff.mp hmin) w₀ hw₀_adj
      let H : Set Plane := { x : Plane | m ≤ heightFn (unitVec θ) x }
      have hH_conv : Convex ℝ H := by
        intro x hx y hy c d hc hd hcd
        change m ≤ heightFn (unitVec θ) (c • x + d • y)
        rw [heightFn_add, heightFn_smul, heightFn_smul]
        have hx' : m ≤ heightFn (unitVec θ) x := hx
        have hy' : m ≤ heightFn (unitVec θ) y := hy
        have h1 : c * m ≤ c * heightFn (unitVec θ) x := mul_le_mul_of_nonneg_left hx' hc
        have h2 : d * m ≤ d * heightFn (unitVec θ) y := mul_le_mul_of_nonneg_left hy' hd
        calc m = c * m + d * m := by linear_combination -m * hcd
          _ ≤ c * heightFn (unitVec θ) x + d * heightFn (unitVec θ) y := add_le_add h1 h2
      have hsub : neighborPts K v ⊆ H := by
        intro x hx
        have hx' : x ∈ nbrFin := by rw [← Finset.mem_coe, hnbr_coe]; exact hx
        exact Finset.min'_le (nbrFin.image (heightFn (unitVec θ))) _
          (Finset.mem_image_of_mem _ hx')
      intro hv_in
      have hv_H : m ≤ heightFn (unitVec θ) v.1 := convexHull_min hsub hH_conv hv_in
      linarith
    · have hempty : neighborPts K v = ∅ := by
        rw [← hnbr_coe, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty]
      rw [hempty, convexHull_empty]
      exact Set.notMem_empty _

/-! ## External Edges and Lemma 4.5 (L848–L871) -/

/-- Direction `unitVec θ` is a **supporting normal** for the incident edge `(v, u)` of `v` if
`(oneSkeleton K).Adj u v`, `h_θ(v) = h_θ(u)`, and `h_θ(v) ≤ h_θ(x)` for every `x` in the closed
neighborhood hull `convexHull ℝ (insert v.1 (neighborPts K v))` (`main.tex` L848, L865–L868). -/
def IsExternalEdgeNormal (K : Geometry.SimplicialComplex ℝ Plane)
    (v u : K.vertices) (θ : ℝ) : Prop :=
  (oneSkeleton K).Adj u v ∧
  heightFn (unitVec θ) v.1 = heightFn (unitVec θ) u.1 ∧
  ∀ x ∈ convexHull ℝ (insert v.1 (neighborPts K v)),
    heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) x

theorem isExternalEdgeNormal_iff {K : Geometry.SimplicialComplex ℝ Plane}
    {v u : K.vertices} {θ : ℝ} :
    IsExternalEdgeNormal K v u θ ↔
      (oneSkeleton K).Adj u v ∧
      heightFn (unitVec θ) v.1 = heightFn (unitVec θ) u.1 ∧
      ∀ x ∈ convexHull ℝ (insert v.1 (neighborPts K v)),
        heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) x := by
  exact Iff.rfl

/-- An incident edge `(v, u)` is an **external edge** of `v` (`main.tex` L848) if it admits a
supporting normal direction `θ` for `convexHull ℝ (insert v.1 (neighborPts K v))`. -/
def IsExternalEdge (K : Geometry.SimplicialComplex ℝ Plane) (v u : K.vertices) : Prop :=
  ∃ θ : ℝ, IsExternalEdgeNormal K v u θ

theorem isExternalEdge_iff {K : Geometry.SimplicialComplex ℝ Plane} {v u : K.vertices} :
    IsExternalEdge K v u ↔ ∃ θ : ℝ, IsExternalEdgeNormal K v u θ := by
  exact Iff.rfl

/-- Every external edge `(v, u)` of `v` lies on the topological boundary `frontier` of the convex
hull formed by `v` and its neighbors (`main.tex` L848, L868). -/
theorem segment_subset_frontier_of_isExternalEdge {K : Geometry.SimplicialComplex ℝ Plane}
    {v u : K.vertices} (hext : IsExternalEdge K v u) :
    segment ℝ v.1 u.1 ⊆ frontier (convexHull ℝ (insert v.1 (neighborPts K v))) := by
  obtain ⟨θ, hadj, heq_vu, hsupp⟩ := hext
  let C := convexHull ℝ (insert v.1 (neighborPts K v))
  intro p hp
  have hp_in : p ∈ C := by
    have hvC : v.1 ∈ C := subset_convexHull ℝ _ (Set.mem_insert _ _)
    have huC : u.1 ∈ C := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨u, hadj, rfl⟩)
    exact (convex_convexHull ℝ _).segment_subset hvC huC hp
  refine ⟨subset_closure hp_in, ?_⟩
  intro hp_int
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
  let q : Plane := p - (ε / 2) • unitVec θ
  have hq_dist : dist q p < ε := by
    have hsub : q - p = -((ε / 2) • unitVec θ) := by simp only [q]; abel
    rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε),
      norm_unitVec, mul_one]
    linarith
  have hq_in : q ∈ C := interior_subset (hball hq_dist)
  have hp_ht : heightFn (unitVec θ) p = heightFn (unitVec θ) v.1 := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hp
    rw [heightFn_add, heightFn_smul, heightFn_smul, ← heq_vu]
    linear_combination hab * heightFn (unitVec θ) v.1
  have hq_ht : heightFn (unitVec θ) q = heightFn (unitVec θ) v.1 - ε / 2 := by
    have hself : heightFn (unitVec θ) (unitVec θ) = 1 := by
      rw [heightFn_unitVec, unitVec_apply_zero, unitVec_apply_one]
      have := Real.cos_sq_add_sin_sq θ
      linarith
    simp only [q]
    rw [heightFn_sub, hp_ht, heightFn_smul, hself, mul_one]
  linarith [hsupp q hq_in]

private theorem heightFn_sin_combo_vines (a c b : ℝ) (z : Plane) :
    Real.sin (b - a) * heightFn (unitVec c) z =
      Real.sin (b - c) * heightFn (unitVec a) z +
        Real.sin (c - a) * heightFn (unitVec b) z := by
  simp only [heightFn_unitVec, Real.sin_sub]
  ring

private theorem heightFn_unitVec_add_pi_vines (θ : ℝ) (z : Plane) :
    heightFn (unitVec (θ + Real.pi)) z = -heightFn (unitVec θ) z := by
  simp only [heightFn_unitVec, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- Every extremal vertex `v` of a finite planar complex in general position has at most two
external edges `(v, u₁), (v, u₂)` and at most two supporting normal directions `ω₁, ω₂`
(`main.tex` L848–L852). -/
theorem exists_le_two_externalEdgeNormals {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (hgp : InGeneralPosition K) {v : K.vertices}
    (hext : IsExtremalVertex K v) :
    ∃ (u₁ u₂ : K.vertices) (ω₁ ω₂ : Plane),
      ∀ (u : K.vertices) (θ : ℝ), IsExternalEdgeNormal K v u θ →
        (u = u₁ ∧ unitVec θ = ω₁) ∨ (u = u₂ ∧ unitVec θ = ω₂) := by
  classical
  obtain ⟨θ₀, hmin⟩ := (isExtremalVertex_iff_exists_localMin hfin v).mp hext
  have hmin' := isLocalMinAt_iff.mp hmin
  have huniq_lt : ∀ {a b : ℝ} {ua ub : K.vertices},
      θ₀ - Real.pi < a → a < b → b < θ₀ →
      IsExternalEdgeNormal K v ua a → IsExternalEdgeNormal K v ub b → False := by
    intro a b ua ub ha1 hab hb2 ha hb
    have h1 : 0 < Real.sin (θ₀ - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin (θ₀ - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h3 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcomb := heightFn_sin_combo_vines a b θ₀ (ub.1 - v.1)
    have hb0 : heightFn (unitVec b) (ub.1 - v.1) = 0 := by rw [heightFn_sub, hb.2.1, sub_self]
    have ha_nn : 0 ≤ heightFn (unitVec a) (ub.1 - v.1) := by
      rw [heightFn_sub]
      linarith [ha.2.2 ub.1 (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨ub, hb.1, rfl⟩))]
    have h0_pos : 0 < heightFn (unitVec θ₀) (ub.1 - v.1) := by
      rw [heightFn_sub]; linarith [hmin' ub hb.1]
    nlinarith
  have huniq_gt : ∀ {a b : ℝ} {ua ub : K.vertices},
      θ₀ < a → a < b → b < θ₀ + Real.pi →
      IsExternalEdgeNormal K v ua a → IsExternalEdgeNormal K v ub b → False := by
    intro a b ua ub ha1 hab hb2 ha hb
    have h1 : 0 < Real.sin (b - θ₀) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h3 : 0 < Real.sin (a - θ₀) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcomb := heightFn_sin_combo_vines θ₀ a b (ua.1 - v.1)
    have ha0 : heightFn (unitVec a) (ua.1 - v.1) = 0 := by rw [heightFn_sub, ha.2.1, sub_self]
    have hb_nn : 0 ≤ heightFn (unitVec b) (ua.1 - v.1) := by
      rw [heightFn_sub]
      linarith [hb.2.2 ua.1 (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨ua, ha.1, rfl⟩))]
    have h0_pos : 0 < heightFn (unitVec θ₀) (ua.1 - v.1) := by
      rw [heightFn_sub]; linarith [hmin' ua ha.1]
    nlinarith
  have huniq_u : ∀ {u u' : K.vertices} {θ : ℝ},
      IsExternalEdgeNormal K v u θ → IsExternalEdgeNormal K v u' θ → u = u' := by
    intro u u' θ hu hu'
    have hne1 : v.1 ≠ u.1 := fun h => hu.1.ne (Subtype.ext h.symm)
    have hne2 : v.1 ≠ u'.1 := fun h => hu'.1.ne (Subtype.ext h.symm)
    have hpair := hgp.eq_pair_of_height_eq v.2 u.2 v.2 u'.2 hne1 hne2 hu.2.1 hu'.2.1
    have hmem : u'.1 ∈ ({v.1, u.1} : Finset Plane) := by
      rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact absurd h1.symm hne2
    · exact Subtype.ext (Finset.mem_singleton.mp h2).symm
  let P1 : Prop := ∃ (u : K.vertices) (θ : ℝ),
    θ₀ - Real.pi < θ ∧ θ < θ₀ ∧ IsExternalEdgeNormal K v u θ
  let P2 : Prop := ∃ (u : K.vertices) (θ : ℝ),
    θ₀ < θ ∧ θ < θ₀ + Real.pi ∧ IsExternalEdgeNormal K v u θ
  let u₁ : K.vertices := if h : P1 then Classical.choose h else v
  let ω₁ : Plane := if h : P1 then unitVec (Classical.choose (Classical.choose_spec h)) else 0
  let u₂ : K.vertices := if h : P2 then Classical.choose h else v
  let ω₂ : Plane := if h : P2 then unitVec (Classical.choose (Classical.choose_spec h)) else 0
  refine ⟨u₁, u₂, ω₁, ω₂, fun u θ hnorm => ?_⟩
  let θ' := wrapFrom (θ₀ - Real.pi) θ
  obtain ⟨k, hk⟩ := wrapFrom_sub_int_mul (θ₀ - Real.pi) θ
  have hu_eq : unitVec θ' = unitVec θ := by
    dsimp only [θ']; rw [hk, unitVec_add_int_mul_two_pi]
  have hnorm' : IsExternalEdgeNormal K v u θ' := by
    rw [isExternalEdgeNormal_iff, hu_eq]; exact isExternalEdgeNormal_iff.mp hnorm
  have hge : θ₀ - Real.pi ≤ θ' := wrapFrom_ge _ _
  have hlt : θ' < θ₀ + Real.pi := by
    have h := wrapFrom_lt (θ₀ - Real.pi) θ; linarith
  have hne_lo : θ' ≠ θ₀ - Real.pi := by
    intro hEq
    have h1 := hmin' u hnorm'.1
    have h2 : heightFn (unitVec (θ₀ - Real.pi)) v.1 = heightFn (unitVec (θ₀ - Real.pi)) u.1 :=
      hEq ▸ hnorm'.2.1
    have hpi : ∀ z : Plane, heightFn (unitVec (θ₀ - Real.pi)) z = -heightFn (unitVec θ₀) z :=
      fun z => by
        have h := heightFn_unitVec_add_pi_vines (θ₀ - Real.pi) z
        rw [sub_add_cancel] at h; linarith
    rw [hpi, hpi] at h2
    linarith
  have hne_mid : θ' ≠ θ₀ := by
    intro hEq
    have h1 := hmin' u hnorm'.1
    have h2 := hnorm'.2.1; rw [hEq] at h2; linarith
  rcases lt_or_gt_of_ne hne_mid with hlt0 | hgt0
  · left
    have h1 : P1 := ⟨u, θ', lt_of_le_of_ne hge (Ne.symm hne_lo), hlt0, hnorm'⟩
    have hsp := Classical.choose_spec (Classical.choose_spec h1)
    set t₁ := Classical.choose (Classical.choose_spec h1)
    have ht_eq : θ' = t₁ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact huniq_lt (lt_of_le_of_ne hge (Ne.symm hne_lo)) hlt' hsp.2.1 hnorm' hsp.2.2
      · exact huniq_lt hsp.1 hgt' hlt0 hsp.2.2 hnorm'
    have hu_eq1 : u = Classical.choose h1 := huniq_u (ht_eq ▸ hnorm') hsp.2.2
    simp only [u₁, ω₁, h1, ↓reduceDIte]
    exact ⟨hu_eq1, by rw [← hu_eq, ht_eq]⟩
  · right
    have h2 : P2 := ⟨u, θ', hgt0, hlt, hnorm'⟩
    have hsp := Classical.choose_spec (Classical.choose_spec h2)
    set t₂ := Classical.choose (Classical.choose_spec h2)
    have ht_eq : θ' = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact huniq_gt hgt0 hlt' hsp.2.1 hnorm' hsp.2.2
      · exact huniq_gt hsp.1 hgt' hlt hsp.2.2 hnorm'
    have hu_eq2 : u = Classical.choose h2 := huniq_u (ht_eq ▸ hnorm') hsp.2.2
    simp only [u₂, ω₂, h2, ↓reduceDIte]
    exact ⟨hu_eq2, by rw [← hu_eq, ht_eq]⟩

/-- **Lemma 4.5 (`main.tex` L856–L871)**: for an extremal vertex `v` of a finite planar complex `K`
in general position, there exist at most two external edges `(v, u₁), (v, u₂)` with supporting
normals `ω₁, ω₂` such that whenever a persistence point `(h_θ(v), h_θ(v'))` with birth vertex `v`
and neighbor `v'` hits the diagonal (`h_θ(v) = h_θ(v')`, with all other neighbors of `v` strictly
higher), `(v, v')` is one of `(v, u₁), (v, u₂)` (an external edge lying on the convex-hull
boundary) and `unitVec θ ∈ {ω₁, ω₂}`. -/
theorem extremal_vertex_diag_endpoints {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (hgp : InGeneralPosition K) {v : K.vertices}
    (hext : IsExtremalVertex K v) :
    ∃ (u₁ u₂ : K.vertices) (ω₁ ω₂ : Plane),
      ∀ (v' : K.vertices) (θ : ℝ),
        (oneSkeleton K).Adj v' v →
        (∀ w : K.vertices, (oneSkeleton K).Adj w v → w ≠ v' →
          heightFn (unitVec θ) v.1 < heightFn (unitVec θ) w.1) →
        heightFn (unitVec θ) v.1 = heightFn (unitVec θ) v'.1 →
        IsExternalEdge K v v' ∧
          ((v' = u₁ ∧ unitVec θ = ω₁) ∨ (v' = u₂ ∧ unitVec θ = ω₂)) := by
  obtain ⟨u₁, u₂, ω₁, ω₂, hall⟩ := exists_le_two_externalEdgeNormals hfin hgp hext
  refine ⟨u₁, u₂, ω₁, ω₂, fun v' θ hadj hother hdiag => ?_⟩
  have hnorm : IsExternalEdgeNormal K v v' θ := by
    refine ⟨hadj, hdiag, ?_⟩
    let H : Set Plane := { x : Plane | heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) x }
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) (a • x + b • y)
      rw [heightFn_add, heightFn_smul, heightFn_smul]
      have hx' : heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) x := hx
      have hy' : heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) y := hy
      have h1 : a * heightFn (unitVec θ) v.1 ≤ a * heightFn (unitVec θ) x :=
        mul_le_mul_of_nonneg_left hx' ha
      have h2 : b * heightFn (unitVec θ) v.1 ≤ b * heightFn (unitVec θ) y :=
        mul_le_mul_of_nonneg_left hy' hb
      calc heightFn (unitVec θ) v.1
          = a * heightFn (unitVec θ) v.1 + b * heightFn (unitVec θ) v.1 := by
            linear_combination -heightFn (unitVec θ) v.1 * hab
        _ ≤ a * heightFn (unitVec θ) x + b * heightFn (unitVec θ) y := add_le_add h1 h2
    refine convexHull_min ?_ hH_conv
    intro x hx
    rcases hx with rfl | ⟨w, hw_adj, rfl⟩
    · exact show heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) v.1 from le_rfl
    · by_cases hwv : w = v'
      · rw [hwv]
        exact show heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) v'.1 from le_of_eq hdiag
      · exact show heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) w.1 from
          le_of_lt (hother w hw_adj hwv)
  exact ⟨⟨θ, hnorm⟩, hall v' θ hnorm⟩

/-! ## Finite Vine Count Bound (`main.tex` L876–L877) -/

/-- **Vine-count upper bound (`main.tex` L876–L877)**: for any finite star-shaped planar simplicial
complex `K` in general position, there exists a finite vine decomposition `Γ` of `pht K hfin`
consisting of single-excursion vines with `Γ.length ≤ |ext(V)|`. -/
theorem card_starShapedFiniteVines_le_extremal {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (hstar : IsStarShaped K) (hgp : InGeneralPosition K) :
    ∃ Γ : List (ℝ → ℝ × ℝ),
      IsFiniteVineDecomposition K hfin Γ ∧
      (∀ γ ∈ Γ, HasSingleExcursion γ) ∧
      Γ.length ≤ (extremalVertices K hfin).card := by
  obtain ⟨Γ, birthVert, hdec, hexc, hinj, hmin⟩ :=
    exists_starShaped_vineDecomposition_with_births hfin hstar hgp
  refine ⟨Γ, hdec, hexc, ?_⟩
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin Γ.length)),
      birthVert i ∈ extremalVertices K hfin := fun i _ =>
    (mem_extremalVertices_iff hfin (birthVert i)).mpr
      ((isExtremalVertex_iff_exists_localMin hfin (birthVert i)).mpr (hmin i))
  have hle := Finset.card_le_card_of_injOn birthVert hmaps
    (fun i _ j _ h => hinj h)
  simpa using hle

/-! ## 3-Leaf Star Witness: Total Vines Can Exceed `|ext(V)|` (L840 vs. L876–L877) -/

/-- Every `starComplex` centered at `0` is star-shaped with center `0`. -/
theorem starComplex_isStarShaped (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) :
    IsStarShaped (starComplex L h0 hray) := by
  rw [isStarShaped_iff]
  have h0_space : (0 : Plane) ∈ (starComplex L h0 hray).space :=
    Set.mem_iUnion₂.mpr ⟨{0}, (starComplex_faces_iff L h0 hray _).mpr (Or.inl rfl),
      subset_convexHull ℝ _ (by simp)⟩
  refine ⟨0, h0_space, fun x hx a b ha hb hab => ?_⟩
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
  rcases (starComplex_faces_iff L h0 hray s).mp hs with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · have hx0 : x = 0 := by simpa [convexHull_singleton] using hxs
    rw [hx0, smul_zero, smul_zero, add_zero]; exact h0_space
  · have hxv : x = v := by simpa [convexHull_singleton] using hxs
    rw [hxv]
    refine Set.mem_iUnion₂.mpr ⟨{0, v},
      (starComplex_faces_iff L h0 hray _).mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩)), ?_⟩
    exact convex_convexHull ℝ (({0, v} : Finset Plane) : Set Plane)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha hb hab
  · refine Set.mem_iUnion₂.mpr ⟨{0, v},
      (starComplex_faces_iff L h0 hray _).mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩)), ?_⟩
    exact convex_convexHull ℝ (({0, v} : Finset Plane) : Set Plane)
      (subset_convexHull ℝ _ (by simp)) hxs ha hb hab

private theorem starComplex_adj_iff (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v)
    (u v : (starComplex L h0 hray).vertices) :
    (oneSkeleton (starComplex L h0 hray)).Adj u v ↔
      (u.1 = 0 ∧ v.1 ∈ L) ∨ (u.1 ∈ L ∧ v.1 = 0) := by
  rw [oneSkeleton_adj_iff, starComplex_faces_iff]
  constructor
  · rintro ⟨hne, h1 | ⟨w, _, h2⟩ | ⟨w, hw, h3⟩⟩
    · have hu0 : u.1 = 0 := Finset.mem_singleton.mp (h1 ▸ Finset.mem_insert_self u.1 {v.1})
      have hv0 : v.1 = 0 := Finset.mem_singleton.mp
        (h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v.1))
      exact absurd (Subtype.ext (hu0.trans hv0.symm)) hne
    · have huw : u.1 = w := Finset.mem_singleton.mp (h2 ▸ Finset.mem_insert_self u.1 {v.1})
      have hvw : v.1 = w := Finset.mem_singleton.mp
        (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v.1))
      exact absurd (Subtype.ext (huw.trans hvw.symm)) hne
    · have hum : u.1 ∈ ({0, w} : Finset Plane) := h3 ▸ Finset.mem_insert_self u.1 {v.1}
      have hvm : v.1 ∈ ({0, w} : Finset Plane) :=
        h3 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v.1)
      rcases Finset.mem_insert.mp hum with hu0 | huw
      · rcases Finset.mem_insert.mp hvm with hv0 | hvw
        · exact absurd (Subtype.ext (hu0.trans hv0.symm)) hne
        · exact Or.inl ⟨hu0, (Finset.mem_singleton.mp hvw) ▸ hw⟩
      · rcases Finset.mem_insert.mp hvm with hv0 | hvw
        · exact Or.inr ⟨(Finset.mem_singleton.mp huw) ▸ hw, hv0⟩
        · exact absurd (Subtype.ext ((Finset.mem_singleton.mp huw).trans
            (Finset.mem_singleton.mp hvw).symm)) hne
  · rintro (⟨hu0, hvL⟩ | ⟨huL, hv0⟩)
    · refine ⟨fun h => h0 (by rw [← congrArg Subtype.val h, hu0] at hvL; exact hvL),
        Or.inr (Or.inr ⟨v.1, hvL, by rw [hu0]⟩)⟩
    · refine ⟨fun h => h0 (by rw [congrArg Subtype.val h, hv0] at huL; exact huL),
        Or.inr (Or.inr ⟨u.1, huL, by rw [hv0, Finset.pair_comm]⟩)⟩

private theorem starComplex_pht_empty_of_le_one_neg (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) (θ : ℝ)
    (hle : ∀ u ∈ L, ∀ v ∈ L, heightFn (unitVec θ) u < 0 → heightFn (unitVec θ) v < 0 → u = v) :
    (pht (starComplex L h0 hray) (starComplex_faces_finite L h0 hray) θ).points = [] := by
  let K := starComplex L h0 hray
  let hfin := starComplex_faces_finite L h0 hray
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let f : K.vertices → ℝ := fun v => heightFn (unitVec θ) v.1
  obtain ⟨ord, hord⟩ := exists_sortedVertexOrder f
  have hperm := dgm0Finite_perm_of_sortedVertexOrder (oneSkeleton K) f hord
  rw [pht_points K hfin θ]
  refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
  have hq' := hperm.mem_iff.mp hq
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq'
  rw [dgm0VertexPairs_eq_filter] at hp_mem
  obtain ⟨hp_all, hp_lt⟩ := List.mem_filter.mp hp_mem
  have hflt : f p.1 < f p.2 := of_decide_eq_true hp_lt
  obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord p).mp hp_all
  obtain ⟨c_b, hcb, ⟨c_old, hcold, hlt_idx⟩, hpeq⟩ :=
    (mem_elderStepPairs_iff (oneSkeleton K) ord m p).mp hm
  have hpd : ord[m] = p.2 := (congrArg Prod.snd hpeq).symm
  have hpb : compBirthVert c_b = p.1 := (congrArg Prod.fst hpeq).symm
  obtain ⟨u₁, hu₁_c, hu₁_adj⟩ := (mem_adjPrevComps_iff (oneSkeleton K) ord m c_b).mp hcb
  obtain ⟨u₂, hu₂_c, hu₂_adj⟩ := (mem_adjPrevComps_iff (oneSkeleton K) ord m c_old).mp hcold
  have hu12_ne : u₁ ≠ u₂ := fun hEq => by
    rw [hEq] at hu₁_c; have := hu₁_c.symm.trans hu₂_c; rw [this] at hlt_idx; omega
  have hp2_zero : p.2.1 = 0 := by
    rw [← hpd]
    rcases (starComplex_adj_iff L h0 hray u₁.1 ord[m]).mp hu₁_adj with ⟨h1, h2⟩ | ⟨_, h2⟩
    · rcases (starComplex_adj_iff L h0 hray u₂.1 ord[m]).mp hu₂_adj with ⟨h3, _⟩ | ⟨_, h4⟩
      · exact absurd (Subtype.ext (Subtype.ext (h1.trans h3.symm))) hu12_ne
      · exact h4
    · exact h2
  have hf2 : f p.2 = 0 := by simp only [f, hp2_zero, heightFn_zero]
  have hf1_neg : f p.1 < 0 := by linarith
  have hvo_le : f (compBirthVert c_old) ≤ f p.1 := by
    rw [← hpb, compBirthVert_eq, compBirthVert_eq]
    obtain ⟨hj1, _, _⟩ := compBirthIdx_spec c_old
    obtain ⟨hj2, _, _⟩ := compBirthIdx_spec c_b
    exact sortedVertexOrder_mono hord (i := ⟨compBirthIdx c_old, hj1⟩)
      (j := ⟨compBirthIdx c_b, hj2⟩) (le_of_lt hlt_idx)
  have hvo_neg : f (compBirthVert c_old) < 0 := lt_of_le_of_lt hvo_le hf1_neg
  have hpb_L : p.1.1 ∈ L := by
    have hv : p.1.1 ∈ insert (0 : Plane) (L : Set Plane) := by
      rw [← starComplex_vertices L h0 hray]; exact p.1.2
    rcases hv with h0' | hL'
    · exfalso; simp only [f, h0', heightFn_zero] at hf1_neg; linarith
    · exact hL'
  have hvo_L : (compBirthVert c_old).1 ∈ L := by
    have hv : (compBirthVert c_old).1 ∈ insert (0 : Plane) (L : Set Plane) := by
      rw [← starComplex_vertices L h0 hray]; exact (compBirthVert c_old).2
    rcases hv with h0' | hL'
    · exfalso; simp only [f, h0', heightFn_zero] at hvo_neg; linarith
    · exact hL'
  have heq_v : p.1 = compBirthVert c_old := Subtype.ext (hle _ hpb_L _ hvo_L hf1_neg hvo_neg)
  have h12 : ord[(⟨compBirthIdx c_b, (compBirthIdx_spec c_b).1⟩ : Fin ord.length)] =
      ord[(⟨compBirthIdx c_old, (compBirthIdx_spec c_old).1⟩ : Fin ord.length)] :=
    (compBirthVert_eq c_b).symm.trans (hpb.trans (heq_v.trans (compBirthVert_eq c_old)))
  have hidx_eq := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hord.nodup) h12)
  dsimp at hidx_eq; omega

private theorem starComplex_pht_nonempty_of_two_neg (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) (θ : ℝ)
    {u v : Plane} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (hhu : heightFn (unitVec θ) u < 0) (hhv : heightFn (unitVec θ) v < 0) :
    (pht (starComplex L h0 hray) (starComplex_faces_finite L h0 hray) θ).points ≠ [] := by
  let K := starComplex L h0 hray
  let hfin := starComplex_faces_finite L h0 hray
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let f : K.vertices → ℝ := fun w => heightFn (unitVec θ) w.1
  obtain ⟨ord, hord⟩ := exists_sortedVertexOrder f
  have hperm := dgm0Finite_perm_of_sortedVertexOrder (oneSkeleton K) f hord
  rw [pht_points K hfin θ]
  have h0_mem : (0 : Plane) ∈ K.vertices := by rw [starComplex_vertices]; exact Set.mem_insert 0 _
  have hu_mem : u ∈ K.vertices := by rw [starComplex_vertices]; exact Set.mem_insert_of_mem 0 hu
  have hv_mem : v ∈ K.vertices := by rw [starComplex_vertices]; exact Set.mem_insert_of_mem 0 hv
  let v0 : K.vertices := ⟨0, h0_mem⟩
  let vu : K.vertices := ⟨u, hu_mem⟩
  let vv : K.vertices := ⟨v, hv_mem⟩
  obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp (hord.complete v0)
  obtain ⟨iu, hiu, hiueq⟩ := List.mem_iff_getElem.mp (hord.complete vu)
  obtain ⟨iv, hiv, hiveq⟩ := List.mem_iff_getElem.mp (hord.complete vv)
  have hiu_lt : iu < m := by
    by_contra hge; push Not at hge
    have hle := sortedVertexOrder_mono hord (i := ⟨m, hm⟩) (j := ⟨iu, hiu⟩) hge
    rw [show ord[(⟨m, hm⟩ : Fin ord.length)] = v0 from hmeq,
      show ord[(⟨iu, hiu⟩ : Fin ord.length)] = vu from hiueq] at hle
    simp only [f, v0, vu, heightFn_zero] at hle; linarith
  have hiv_lt : iv < m := by
    by_contra hge; push Not at hge
    have hle := sortedVertexOrder_mono hord (i := ⟨m, hm⟩) (j := ⟨iv, hiv⟩) hge
    rw [show ord[(⟨m, hm⟩ : Fin ord.length)] = v0 from hmeq,
      show ord[(⟨iv, hiv⟩ : Fin ord.length)] = vv from hiveq] at hle
    simp only [f, v0, vv, heightFn_zero] at hle; linarith
  have hno_edge : ∀ x y : {w : K.vertices // w ∈ prefixVerts ord m},
      ¬(prefixGraph (oneSkeleton K) ord m).Adj x y := by
    intro x y hxy
    have hne0 : ∀ z : {w : K.vertices // w ∈ prefixVerts ord m}, z.1.1 ≠ 0 := by
      intro z hz0
      obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff ord m z.1).mp z.2
      have hz_eq : ord[j] = ord[(⟨m, hm⟩ : Fin ord.length)] :=
        hjeq.trans ((Subtype.ext hz0).trans hmeq.symm)
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hord.nodup) hz_eq)
      dsimp at this; omega
    rw [prefixGraph_adj_iff] at hxy
    rcases (starComplex_adj_iff L h0 hray x.1 y.1).mp hxy with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne0 x h1
    · exact hne0 y h2
  have hcomp_eq : ∀ x y : {w : K.vertices // w ∈ prefixVerts ord m},
      (prefixGraph (oneSkeleton K) ord m).connectedComponentMk x =
        (prefixGraph (oneSkeleton K) ord m).connectedComponentMk y → x = y := by
    intro x y hEq
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hEq
    cases w with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (hno_edge _ _)
  let xu : {w : K.vertices // w ∈ prefixVerts ord m} :=
    ⟨vu, (mem_prefixVerts_iff ord m vu).mpr ⟨⟨iu, hiu⟩, hiu_lt, hiueq⟩⟩
  let xv : {w : K.vertices // w ∈ prefixVerts ord m} :=
    ⟨vv, (mem_prefixVerts_iff ord m vv).mpr ⟨⟨iv, hiv⟩, hiv_lt, hiveq⟩⟩
  let cu := (prefixGraph (oneSkeleton K) ord m).connectedComponentMk xu
  let cv := (prefixGraph (oneSkeleton K) ord m).connectedComponentMk xv
  have hcu_adj : cu ∈ adjPrevComps (oneSkeleton K) ord ⟨m, hm⟩ :=
    (mem_adjPrevComps_iff (oneSkeleton K) ord ⟨m, hm⟩ cu).mpr
      ⟨xu, rfl, (by
        rw [show ord[(⟨m, hm⟩ : Fin ord.length)] = v0 from hmeq]
        exact (starComplex_adj_iff L h0 hray vu v0).mpr (Or.inr ⟨hu, rfl⟩))⟩
  have hcv_adj : cv ∈ adjPrevComps (oneSkeleton K) ord ⟨m, hm⟩ :=
    (mem_adjPrevComps_iff (oneSkeleton K) ord ⟨m, hm⟩ cv).mpr
      ⟨xv, rfl, (by
        rw [show ord[(⟨m, hm⟩ : Fin ord.length)] = v0 from hmeq]
        exact (starComplex_adj_iff L h0 hray vv v0).mpr (Or.inr ⟨hv, rfl⟩))⟩
  have hcu_ne : cu ≠ cv := fun hEq => huv (congrArg (fun z => z.1.1) (hcomp_eq xu xv hEq))
  have hcu_bv : compBirthVert cu = vu := by
    obtain ⟨hj, hjm, hsp⟩ := compBirthIdx_spec cu
    have h1 := hcomp_eq ⟨ord[compBirthIdx cu]'hj, (mem_prefixVerts_iff ord m _).mpr
      ⟨⟨compBirthIdx cu, hj⟩, hjm, rfl⟩⟩ xu hsp
    exact (compBirthVert_eq cu).trans (congrArg Subtype.val h1)
  have hcv_bv : compBirthVert cv = vv := by
    obtain ⟨hj, hjm, hsp⟩ := compBirthIdx_spec cv
    have h1 := hcomp_eq ⟨ord[compBirthIdx cv]'hj, (mem_prefixVerts_iff ord m _).mpr
      ⟨⟨compBirthIdx cv, hj⟩, hjm, rfl⟩⟩ xv hsp
    exact (compBirthVert_eq cv).trans (congrArg Subtype.val h1)
  have hidx_ne : compBirthIdx cu ≠ compBirthIdx cv := fun hEq => hcu_ne (compBirthIdx_injective hEq)
  have hex_pair : ∃ p ∈ dgm0VertexPairs (oneSkeleton K) f ord, True := by
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · refine ⟨(vv, v0), ?_, trivial⟩
      rw [dgm0VertexPairs_eq_filter]
      refine List.mem_filter.mpr ⟨(mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord _).mpr
        ⟨⟨m, hm⟩, (mem_elderStepPairs_iff (oneSkeleton K) ord ⟨m, hm⟩ _).mpr
          ⟨cv, hcv_adj, ⟨cu, hcu_adj, hlt⟩, Prod.ext hcv_bv.symm hmeq.symm⟩⟩, ?_⟩
      simp only [decide_eq_true_eq, f, vv, v0, heightFn_zero]; exact hhv
    · refine ⟨(vu, v0), ?_, trivial⟩
      rw [dgm0VertexPairs_eq_filter]
      refine List.mem_filter.mpr ⟨(mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord _).mpr
        ⟨⟨m, hm⟩, (mem_elderStepPairs_iff (oneSkeleton K) ord ⟨m, hm⟩ _).mpr
          ⟨cu, hcu_adj, ⟨cv, hcv_adj, hgt⟩, Prod.ext hcu_bv.symm hmeq.symm⟩⟩, ?_⟩
      simp only [decide_eq_true_eq, f, vu, v0, heightFn_zero]; exact hhu
  obtain ⟨p, hp, _⟩ := hex_pair
  intro hnil
  have hmem : (f p.1, f p.2) ∈ dgm0Finite (oneSkeleton K) f :=
    hperm.mem_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [hnil] at hmem
  cases hmem

/-- **Finite vs. total vines (`main.tex` L840 vs. L876–L877)**: there exists a finite star-shaped
planar simplicial complex `K` in general position (the 3-leaf star with vertices `(0,0)`, `(1,0)`,
`(-1,2)`, `(-2,-3)`) having `|ext(V)| = 3` extremal vertices, such that every single-excursion
finite vine decomposition `Γ` has `Γ.length ≥ 3` (so `Γ.length = 3` for the minimal decomposition,
and the total number of vines including the infinite essential vine is `Γ.length + 1 ≥ 4 > 3 =
|ext(V)|`). -/
theorem three_leaf_star_total_vines_gt_extremal :
    ∃ (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite),
      IsStarShaped K ∧ InGeneralPosition K ∧
      (extremalVertices K hfin).card = 3 ∧
      ∀ Γ : List (ℝ → ℝ × ℝ),
        IsFiniteVineDecomposition K hfin Γ → (∀ γ ∈ Γ, HasSingleExcursion γ) →
        3 ≤ Γ.length ∧ (extremalVertices K hfin).card < Γ.length + 1 := by
  classical
  let q1 : Plane := mkPlane 1 0
  let q2 : Plane := mkPlane (-1) 2
  let q3 : Plane := mkPlane (-2) (-3)
  let L : Finset Plane := {q1, q2, q3}
  have hne_01 : (0 : Plane) ≠ q1 := fun h => by
    have := congrArg (fun p : Plane => p 0) h; norm_num [q1, mkPlane_apply_zero] at this
  have hne_02 : (0 : Plane) ≠ q2 := fun h => by
    have := congrArg (fun p : Plane => p 0) h; norm_num [q2, mkPlane_apply_zero] at this
  have hne_03 : (0 : Plane) ≠ q3 := fun h => by
    have := congrArg (fun p : Plane => p 0) h; norm_num [q3, mkPlane_apply_zero] at this
  have hne_12 : q1 ≠ q2 := fun h => by
    have := congrArg (fun p : Plane => p 0) h; norm_num [q1, q2, mkPlane_apply_zero] at this
  have hne_13 : q1 ≠ q3 := fun h => by
    have := congrArg (fun p : Plane => p 0) h; norm_num [q1, q3, mkPlane_apply_zero] at this
  have hne_23 : q2 ≠ q3 := fun h => by
    have := congrArg (fun p : Plane => p 0) h; norm_num [q2, q3, mkPlane_apply_zero] at this
  have h0L : (0 : Plane) ∉ L := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hne_01 h
    · exact hne_02 h
    · exact hne_03 h
  have hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v := by
    intro u hu v hv huv t ht htu
    have h0 := congrArg (fun p : Plane => p 0) htu
    have h1 := congrArg (fun p : Plane => p 1) htu
    simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals try exact absurd rfl huv
    all_goals
      simp only [q1, q2, q3, mkPlane_apply_zero, mkPlane_apply_one] at h0 h1
      linarith
  let K := starComplex L h0L hray
  let hfin := starComplex_faces_finite L h0L hray
  have hstar : IsStarShaped K := starComplex_isStarShaped L h0L hray
  have hgp : InGeneralPosition K := by
    let ptZ : Fin 4 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 2), (-2, -3)]
    let ptP : Fin 4 → Plane := fun i => mkPlane (ptZ i).1 (ptZ i).2
    have hptP : ∀ x ∈ K.vertices, ∃ i : Fin 4, x = ptP i := by
      intro x hx
      rw [starComplex_vertices] at hx
      simp only [L, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine ⟨0, ?_⟩
        ext k; fin_cases k <;> simp [ptP, ptZ, mkPlane_apply_zero, mkPlane_apply_one]
      · exact ⟨1, by simp [ptP, ptZ, q1]⟩
      · exact ⟨2, by simp [ptP, ptZ, q2]⟩
      · exact ⟨3, by simp [ptP, ptZ, q3]⟩
    have hdetZ : ∀ i j k l : Fin 4,
        i ≠ j → k ≠ l → ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
        ((ptZ i).1 - (ptZ j).1) * ((ptZ k).2 - (ptZ l).2) ≠
          ((ptZ i).2 - (ptZ j).2) * ((ptZ k).1 - (ptZ l).1) := by decide
    rw [inGeneralPosition_iff]
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hne1 hne2 hpair
    obtain ⟨i, rfl⟩ := hptP u₁ hu₁
    obtain ⟨j, rfl⟩ := hptP v₁ hv₁
    obtain ⟨k, rfl⟩ := hptP u₂ hu₂
    obtain ⟨l, rfl⟩ := hptP v₂ hv₂
    have hij : i ≠ j := fun h => hne1 (congrArg ptP h)
    have hkl : k ≠ l := fun h => hne2 (congrArg ptP h)
    have hnp : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hpair rfl
      · exact hpair (Finset.pair_comm _ _)
    have hneZ := hdetZ i j k l hij hkl hnp
    simp only [ptP, mkPlane_apply_zero, mkPlane_apply_one]
    exact_mod_cast hneZ
  have h0v : (0 : Plane) ∈ K.vertices := by rw [starComplex_vertices]; exact Set.mem_insert 0 _
  have h1v : q1 ∈ K.vertices := by
    rw [starComplex_vertices]; exact Set.mem_insert_of_mem 0 (by simp [L])
  have h2v : q2 ∈ K.vertices := by
    rw [starComplex_vertices]; exact Set.mem_insert_of_mem 0 (by simp [L])
  have h3v : q3 ∈ K.vertices := by
    rw [starComplex_vertices]; exact Set.mem_insert_of_mem 0 (by simp [L])
  have hnot_ext0 : ¬IsExtremalVertex K ⟨0, h0v⟩ := by
    rw [isExtremalVertex_iff, not_not]
    have hq1_n : q1 ∈ neighborPts K ⟨0, h0v⟩ :=
      ⟨⟨q1, h1v⟩, (starComplex_adj_iff L h0L hray _ _).mpr (Or.inr ⟨by simp [L], rfl⟩), rfl⟩
    have hq2_n : q2 ∈ neighborPts K ⟨0, h0v⟩ :=
      ⟨⟨q2, h2v⟩, (starComplex_adj_iff L h0L hray _ _).mpr (Or.inr ⟨by simp [L], rfl⟩), rfl⟩
    have hq3_n : q3 ∈ neighborPts K ⟨0, h0v⟩ :=
      ⟨⟨q3, h3v⟩, (starComplex_adj_iff L h0L hray _ _).mpr (Or.inr ⟨by simp [L], rfl⟩), rfl⟩
    let S : Finset Plane := {q1, q2, q3}
    let w : Plane → ℝ := fun x => if x = q1 then 7 / 12 else if x = q2 then 1 / 4 else 1 / 6
    have hS_sub : (S : Set Plane) ⊆ neighborPts K ⟨0, h0v⟩ := by
      intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hq1_n
      · exact hq2_n
      · exact hq3_n
    have hw_nn : ∀ x ∈ S, 0 ≤ w x := fun x hx => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        (simp only [w, hne_12.symm, hne_13.symm, hne_23.symm, ↓reduceIte]; norm_num)
    have hw_sum : ∑ x ∈ S, w x = 1 := by
      simp only [S, Finset.sum_insert (show q1 ∉ ({q2, q3} : Finset Plane) by
          simp [hne_12, hne_13]),
        Finset.sum_insert (show q2 ∉ ({q3} : Finset Plane) by simp [hne_23]),
        Finset.sum_singleton, w, hne_12.symm, hne_13.symm, hne_23.symm, ↓reduceIte]
      norm_num
    have hw_cm : S.centerMass w id = (0 : Plane) := by
      rw [S.centerMass_eq_of_sum_1 id hw_sum]
      simp only [S, Finset.sum_insert (show q1 ∉ ({q2, q3} : Finset Plane) by
          simp [hne_12, hne_13]),
        Finset.sum_insert (show q2 ∉ ({q3} : Finset Plane) by simp [hne_23]),
        Finset.sum_singleton, id_eq, w, hne_12.symm, hne_13.symm, hne_23.symm, ↓reduceIte]
      ext i; fin_cases i
      · change ((7 / 12 : ℝ) • q1 + ((1 / 4 : ℝ) • q2 + (1 / 6 : ℝ) • q3)) 0 = (0 : Plane) 0
        simp [q1, q2, q3, mkPlane_apply_zero]; norm_num
      · change ((7 / 12 : ℝ) • q1 + ((1 / 4 : ℝ) • q2 + (1 / 6 : ℝ) • q3)) 1 = (0 : Plane) 1
        simp [q1, q2, q3, mkPlane_apply_one]; norm_num
    exact convexHull_mono hS_sub (by rw [Finset.convexHull_eq]; exact ⟨w, hw_nn, hw_sum, hw_cm⟩)
  have hext_leaf : ∀ (v : K.vertices), v.1 ∈ L → IsExtremalVertex K v := by
    intro v hvL
    rw [isExtremalVertex_iff]
    have hnbr_sub : neighborPts K v ⊆ {(0 : Plane)} := by
      rintro x ⟨w, hadj, rfl⟩
      rcases (starComplex_adj_iff L h0L hray w v).mp hadj with ⟨hw0, _⟩ | ⟨_, hv0⟩
      · exact Set.mem_singleton_iff.mpr hw0
      · exact absurd (hv0 ▸ hvL) h0L
    intro hmem
    have hmem0 := convexHull_mono hnbr_sub hmem
    rw [convexHull_singleton] at hmem0
    exact h0L (Set.mem_singleton_iff.mp hmem0 ▸ hvL)
  have hext_eq : extremalVertices K hfin = {⟨q1, h1v⟩, ⟨q2, h2v⟩, ⟨q3, h3v⟩} := by
    ext v
    rw [mem_extremalVertices_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hv : v.1 ∈ insert (0 : Plane) (L : Set Plane) := by
      rw [← starComplex_vertices L h0L hray]; exact v.2
    simp only [L, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hv
    constructor
    · intro he
      rcases hv with h0' | h1' | h2' | h3'
      · have hveq : v = ⟨0, h0v⟩ := Subtype.ext h0'
        exact absurd (hveq ▸ he) hnot_ext0
      · exact Or.inl (Subtype.ext h1')
      · exact Or.inr (Or.inl (Subtype.ext h2'))
      · exact Or.inr (Or.inr (Subtype.ext h3'))
    · rintro (rfl | rfl | rfl) <;> exact hext_leaf _ (by simp [L])
  have hcard3 : (extremalVertices K hfin).card = 3 := by
    rw [hext_eq, Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hne_12, hne_13]),
      Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hne_23]), Finset.card_singleton]
  refine ⟨K, hfin, hstar, hgp, hcard3, fun Γ hdec hexc => ?_⟩
  -- Nonempty at `0, 3π/4, 5π/4`; empty at `π/2, π, 3π/2`.
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcos34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos54 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  have hsin54 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_four]
  have hcos32 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin32 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hne0 : (pht K hfin 0).points ≠ [] :=
    starComplex_pht_nonempty_of_two_neg L h0L hray 0 (by simp [L]) (by simp [L]) hne_23
      (by simp [heightFn_unitVec, q2, mkPlane_apply_zero, mkPlane_apply_one])
      (by simp [heightFn_unitVec, q3, mkPlane_apply_zero, mkPlane_apply_one])
  have hne34 : (pht K hfin (3 * Real.pi / 4)).points ≠ [] :=
    starComplex_pht_nonempty_of_two_neg L h0L hray (3 * Real.pi / 4) (by simp [L]) (by simp [L])
      hne_13
      (by rw [heightFn_unitVec, hcos34, hsin34]
          simp only [q1, mkPlane_apply_zero, mkPlane_apply_one]; linarith)
      (by rw [heightFn_unitVec, hcos34, hsin34]
          simp only [q3, mkPlane_apply_zero, mkPlane_apply_one]; linarith)
  have hne54 : (pht K hfin (5 * Real.pi / 4)).points ≠ [] :=
    starComplex_pht_nonempty_of_two_neg L h0L hray (5 * Real.pi / 4) (by simp [L]) (by simp [L])
      hne_12
      (by rw [heightFn_unitVec, hcos54, hsin54]
          simp only [q1, mkPlane_apply_zero, mkPlane_apply_one]; linarith)
      (by rw [heightFn_unitVec, hcos54, hsin54]
          simp only [q2, mkPlane_apply_zero, mkPlane_apply_one]; linarith)
  have hempty12 : (pht K hfin (Real.pi / 2)).points = [] :=
    starComplex_pht_empty_of_le_one_neg L h0L hray (Real.pi / 2) fun u hu v hv h1 h2 => by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try rfl
      all_goals
        simp only [heightFn_unitVec, Real.cos_pi_div_two, Real.sin_pi_div_two, q1, q2, q3,
          mkPlane_apply_zero, mkPlane_apply_one] at h1 h2
        linarith
  have hempty_pi : (pht K hfin Real.pi).points = [] :=
    starComplex_pht_empty_of_le_one_neg L h0L hray Real.pi fun u hu v hv h1 h2 => by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try rfl
      all_goals
        simp only [heightFn_unitVec, Real.cos_pi, Real.sin_pi, q1, q2, q3,
          mkPlane_apply_zero, mkPlane_apply_one] at h1 h2
        linarith
  have hempty32 : (pht K hfin (3 * Real.pi / 2)).points = [] :=
    starComplex_pht_empty_of_le_one_neg L h0L hray (3 * Real.pi / 2) fun u hu v hv h1 h2 => by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try rfl
      all_goals
        simp only [heightFn_unitVec, hcos32, hsin32, q1, q2, q3,
          mkPlane_apply_zero, mkPlane_apply_one] at h1 h2
        linarith
  have hex_active : ∀ θ : ℝ, (pht K hfin θ).points ≠ [] →
      ∃ i : Fin Γ.length, (Γ[i] θ).1 < (Γ[i] θ).2 := by
    intro θ hne_pts
    have hperm := (isFiniteVineDecomposition_iff.mp hdec).2.2.2 θ
    obtain ⟨pt, hpt⟩ := List.exists_mem_of_ne_nil _ hne_pts
    have hmem := hperm.mem_iff.mpr hpt
    obtain ⟨hmem_map, hlt⟩ := List.mem_filter.mp hmem
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem_map
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hγ
    exact ⟨⟨i, hi⟩, of_decide_eq_true hlt⟩
  have hnot_active : ∀ θ : ℝ, (pht K hfin θ).points = [] →
      ∀ i : Fin Γ.length, ¬((Γ[i] θ).1 < (Γ[i] θ).2) := by
    intro θ heq i hlt
    have hperm := (isFiniteVineDecomposition_iff.mp hdec).2.2.2 θ
    have hmem : Γ[i] θ ∈ ((Γ.map fun γ => γ θ).filter fun q => decide (q.1 < q.2)) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨Γ[i], List.getElem_mem i.2, rfl⟩,
        decide_eq_true hlt⟩
    have hmem' := hperm.mem_iff.mp hmem
    rw [heq] at hmem'; cases hmem'
  have hsep : ∀ {γ : ℝ → ℝ × ℝ}, HasSingleExcursion γ →
      ∀ {t₁ g₁ t₂ g₂ : ℝ},
      t₁ < g₁ → g₁ < t₂ → t₂ < g₂ → g₂ < t₁ + 2 * Real.pi →
      (γ t₁).1 < (γ t₁).2 → (γ t₂).1 < (γ t₂).2 →
      ¬((γ g₁).1 < (γ g₁).2) → ¬((γ g₂).1 < (γ g₂).2) → False := by
    intro γ hexc_γ t₁ g₁ t₂ g₂ h1 h2 h3 h4 ht1 ht2 hg1 hg2
    obtain ⟨a, b, hab, hba, hiff⟩ := hasSingleExcursion_iff.mp hexc_γ
    obtain ⟨k₁, hk1a, hk1b⟩ := (hiff t₁).mp ht1
    obtain ⟨k₂, hk2a, hk2b⟩ := (hiff t₂).mp ht2
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiff_le : k₂ ≤ k₁ + 1 := by
      have : ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by
        push_cast; linarith
      have hlt2 : (k₂ - k₁ : ℤ) < 2 := by
        have : ((k₂ - k₁ : ℤ) : ℝ) < (2 : ℤ) := by push_cast; nlinarith
        exact_mod_cast this
      omega
    have hdiff_ge : k₁ ≤ k₂ := by
      have : -(2 * Real.pi) < ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      have hgt1 : (-1 : ℤ) < k₂ - k₁ := by
        have : ((-1 : ℤ) : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast this
      omega
    have hk_cases : k₂ = k₁ ∨ k₂ = k₁ + 1 := by omega
    rcases hk_cases with hEq | hEq
    · subst hEq
      exact hg1 ((hiff g₁).mpr ⟨k₂, by linarith, by linarith⟩)
    · rw [hEq] at hk2a hk2b
      push_cast at hk2a hk2b
      exact hg2 ((hiff g₂).mpr ⟨k₁ + 1, by push_cast; linarith, by push_cast; linarith⟩)
  obtain ⟨i₁, hi₁⟩ := hex_active 0 hne0
  obtain ⟨i₂, hi₂⟩ := hex_active (3 * Real.pi / 4) hne34
  obtain ⟨i₃, hi₃⟩ := hex_active (5 * Real.pi / 4) hne54
  have hne12 : i₁ ≠ i₂ := fun hEq => by
    subst hEq
    exact hsep (hexc _ (List.getElem_mem i₁.2))
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hi₁ hi₂ (hnot_active _ hempty12 i₁) (hnot_active _ hempty_pi i₁)
  have hne23 : i₂ ≠ i₃ := fun hEq => by
    subst hEq
    exact hsep (hexc _ (List.getElem_mem i₂.2))
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hi₂ hi₃ (hnot_active _ hempty_pi i₂) (hnot_active _ hempty32 i₂)
  have hne13 : i₁ ≠ i₃ := fun hEq => by
    subst hEq
    exact hsep (hexc _ (List.getElem_mem i₁.2))
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hi₁ hi₃ (hnot_active _ hempty12 i₁) (hnot_active _ hempty32 i₁)
  have hcard_fin : 3 ≤ Fintype.card (Fin Γ.length) := by
    have hsub : ({i₁, i₂, i₃} : Finset (Fin Γ.length)) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton,
      Finset.card_univ] at hc
    exact hc
  rw [Fintype.card_fin] at hcard_fin
  exact ⟨hcard_fin, by omega⟩

end Papers.arxiv_2505_04048

end
