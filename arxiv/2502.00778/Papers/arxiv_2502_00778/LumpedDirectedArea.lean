module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa,
"An Efficient Implementation of Edge-Based Discretization without Forming Dual Control Volumes",
arXiv:2502.00778 (v1), https://arxiv.org/abs/2502.00778v1. Original paper copyright (c) 2025
Hiroaki Nishikawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.TetrahedralMesh
public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.TriangularMesh

/-!
# Dual-Free Element, Boundary, and Edge-Loop Assembly of Lumped Directed-Area Vectors

Procedural element-loop, boundary-loop, and deferred edge-scaling formulations for computing median
lumped directed-area vectors on two-dimensional triangular and three-dimensional tetrahedral grids
without constructing median-dual faces or centroids, formalizing Sections 3.1 and 3.2 of Hiroaki
Nishikawa, *An Efficient Implementation of Edge-Based Discretization without Forming Dual Control
Volumes* (`arXiv:2502.00778v1`).

## Main declarations

* **Section 3.2.1 — Two-triangle cancellation and oriented 2D assembly**:
  `twoTriangleSharedEdge2D`, `twoTriangleSharedEdge2D_of_shared_vertices`,
  `boundaryTriangleSubclosure2D`, `boundaryTriangleDualNormal2D_both_orientations`,
  `boundaryTriangleCorrection2D_orientation_indep`, `orientedElemLoop2D`, `orientedBdryLoop2D`,
  `orientedLumpedNormal2D`, `orientedLumpedNormal2D_eq_eff`, `orientedLumpedNormal2D_eq_trad`,
  `unitSquareMesh2D`, `unitSquareMesh2D_nonvacuity`.
* **Section 3.1.2 & Section 3.2.2 — Deferred-scaling 3D loops and reverse-edge sign repair**:
  `two_smul_dualFaceNormal3DL_eq_cross3D`, `two_smul_dualFaceNormal3DR_eq_cross3D`,
  `elemLoopTradUnscaled3D`, `half_smul_elemLoopTradUnscaled3D_eq_trad`, `elemLoopEffUnscaled3D`,
  `bdryLoopCorrUnscaled3D`, `twelfth_smul_effUnscaled3D_add_bdry_eq_eff`,
  `twelfth_smul_effUnscaled3D_add_bdry_eq_trad`, `orientedElemLoopUnscaled3D`,
  `orientedBdryLoopUnscaled3D`, `twelfth_smul_orientedLoop3D_eq_trad`, `rawRevEdgeCross3D`,
  `rawRevEdgeCross3D_eq_neg_two_faceNormal3D`, `rawRevEdgeCross3D_counterexample_unitTetrahedron3D`,
  `repairedRevCross3D`, `repairedRevCross3D_eq_two_faceNormal3D`,
  `repairedRevCross3D_assembly_eq_dualFaceNormal3D`.
* **Section 3.2.3 — Unified $D \in \{2, 3\}$ formulas and node-closure verification**:
  `unifiedInteriorCoeff`, `unifiedBdryEdgeCoeff`, `unifiedBdryNodeCoeff`,
  `lumpedNormalEff_eq_unified2D`, `lumpedNormalEff_eq_unified3D`, `nodeClosureEdgeAccum`,
  `nodeClosureEdgeAccum_eq_sum`, `nodeClosureEdgeAccum_lumpedNormalEff2D_eq_zero_of_interior`,
  `nodeClosureEdgeAccum_lumpedNormalEff2D_add_bdry_eq_zero`,
  `nodeClosureEdgeAccum_lumpedNormalEff3D_eq_zero_of_interior`,
  `nodeClosureEdgeAccum_lumpedNormalEff3D_add_bdry_eq_zero`.

## Source correspondence

* `arXiv:2502.00778v1` (`eb_njk_vj_3.tex`):
  - Section 3.1.2 (`\label{eb_njk_typical_tet}`, lines 428–474):
    `two_smul_dualFaceNormal3DL_eq_cross3D`, `two_smul_dualFaceNormal3DR_eq_cross3D`,
    `elemLoopTradUnscaled3D`, `half_smul_elemLoopTradUnscaled3D_eq_trad`.
  - Section 3.2.1 (`\label{eb_njk_efficient_tria}`, lines 520–586):
    `twoTriangleSharedEdge2D`, `boundaryTriangleSubclosure2D`,
    `boundaryTriangleDualNormal2D_both_orientations`, `orientedElemLoop2D`, `orientedBdryLoop2D`,
    `orientedLumpedNormal2D`, `orientedLumpedNormal2D_eq_eff`, `orientedLumpedNormal2D_eq_trad`.
  - Section 3.2.2 (`\label{eb_njk_efficient_tet}`, lines 625–720):
    `elemLoopEffUnscaled3D`, `bdryLoopCorrUnscaled3D`,
    `twelfth_smul_effUnscaled3D_add_bdry_eq_trad`, `orientedElemLoopUnscaled3D`,
    `orientedBdryLoopUnscaled3D`, `twelfth_smul_orientedLoop3D_eq_trad`,
    `bdryNormal3D_eq_half_cross3D`, `rawRevEdgeCross3D`, `repairedRevCross3D`.
  - Section 3.2.3 (`\label{eb_njk_general}`,
    lines 786–819): `unifiedInteriorCoeff`, `unifiedBdryEdgeCoeff`, `unifiedBdryNodeCoeff`,
    `lumpedNormalEff_eq_unified2D`, `lumpedNormalEff_eq_unified3D`, `nodeClosureEdgeAccum`,
    `nodeClosureEdgeAccum_eq_sum`, `nodeClosureEdgeAccum_lumpedNormalEff2D_eq_zero_of_interior`,
    `nodeClosureEdgeAccum_lumpedNormalEff2D_add_bdry_eq_zero`,
    `nodeClosureEdgeAccum_lumpedNormalEff3D_eq_zero_of_interior`,
    `nodeClosureEdgeAccum_lumpedNormalEff3D_add_bdry_eq_zero`.

## Formalization Notes

* **Section 3.2.2, Eq. (3.27) (`\label{add_contribution_to_nkj_tetra}`, lines 680–691) in
  `arXiv:2502.00778v1`**:
  When a tetrahedral edge $\{j, k\}$ has $j > k$ (oriented from $k$ to $j$), line 678 specifies
  adding $2\mathbf{n}_k^E$ to $\mathbf{n}_{kj}$. Replacing $k$ by $j$ in Eq. (3.26)
  (`\label{add_contribution_to_njk_tetra}`, $\Delta\mathbf{x}_{rk} \times \Delta\mathbf{x}_{\ell k}
  = 2\mathbf{n}_j^E$) without transposing $(r, \ell)$ yields
  $\Delta\mathbf{x}_{rj} \times \Delta\mathbf{x}_{\ell j} = -2\mathbf{n}_k^E$ (inward rather than
  outward across the face opposite $k$). This sign discrepancy is proved in
  `rawRevEdgeCross3D_eq_neg_two_faceNormal3D`, witnessed on `unitTetrahedron3D` in
  `rawRevEdgeCross3D_counterexample_unitTetrahedron3D`, and repaired via
  $\Delta\mathbf{x}_{\ell j} \times \Delta\mathbf{x}_{rj} = 2\mathbf{n}_k^E$ in
  `repairedRevCross3D_eq_two_faceNormal3D` and
  `repairedRevCross3D_assembly_eq_dualFaceNormal3D`.
-/

public section

namespace Papers.arxiv_2502_00778

open scoped RealInnerProductSpace
open NumericalAnalysis.SimplicialDual

/-! ### 1. Combinatorial and Vector Helpers for Oriented Edge Loops -/

section CombinatorialLoopHelpers

private lemma cross3D_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D v u = -cross3D u v := by
  ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.neg_apply,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two] <;> ring

private lemma finset_pair_eq_iff {V : Type*} [DecidableEq V] (a b c d : V) :
    ({a, b} : Finset V) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset V) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset V) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hc : c ∈ ({a, b} : Finset V) := h.symm ▸ Finset.mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Finset V) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm a b

private lemma oriented_branch_split {V α : Type*} [LinearOrder V] [AddCommMonoid α]
    {j k : V} (hjk : j < k) (u w : V) (x y : α) :
    (if u < w then if u = j ∧ w = k then x else 0
     else if w < u then if w = j ∧ u = k then y else 0 else 0) =
      (if u = j ∧ w = k then x else 0) + (if w = j ∧ u = k then y else 0) := by
  by_cases h1 : u = j ∧ w = k
  · have hnot : ¬(w = j ∧ u = k) := fun ⟨hwj, _⟩ ↦ (ne_of_lt hjk) (hwj.symm.trans h1.2)
    rw [ite_eq_left (h1.1.symm ▸ h1.2.symm ▸ hjk), ite_eq_left h1, ite_eq_right hnot, add_zero]
  · by_cases h2 : w = j ∧ u = k
    · have hwu : w < u := h2.1.symm ▸ h2.2.symm ▸ hjk
      rw [ite_eq_right (not_lt_of_gt hwu), ite_eq_left hwu, ite_eq_left h2, ite_eq_right h1,
        zero_add]
    · by_cases huw : u < w
      · rw [ite_eq_left huw, ite_eq_right h1, ite_eq_right h2, add_zero]
      · by_cases hwu : w < u
        · rw [ite_eq_right huw, ite_eq_left hwu, ite_eq_right h2, ite_eq_right h1, add_zero]
        · rw [ite_eq_right huw, ite_eq_right hwu, ite_eq_right h1, ite_eq_right h2, add_zero]

private lemma sum_lt_oriented_dispatch_eq {V α : Type*} [LinearOrder V] [AddCommMonoid α]
    {n : ℕ} (elem : Fin n → V) {j k : V} (hjk : j < k) (f : Fin n → Fin n → α) :
    (∑ a : Fin n, ∑ c : Fin n,
      if a < c then
        (if elem a < elem c then if elem a = j ∧ elem c = k then f a c else 0
         else if elem c < elem a then if elem c = j ∧ elem a = k then f c a else 0 else 0)
      else 0) =
      ∑ a : Fin n, ∑ c : Fin n, if elem a = j ∧ elem c = k ∧ a ≠ c then f a c else 0 := by
  have hsplit : ∀ a c : Fin n,
      (if a < c then
        (if elem a < elem c then if elem a = j ∧ elem c = k then f a c else 0
         else if elem c < elem a then if elem c = j ∧ elem a = k then f c a else 0 else 0)
       else 0) =
        (if a < c then (if elem a = j ∧ elem c = k then f a c else 0) else 0) +
        (if a < c then (if elem c = j ∧ elem a = k then f c a else 0) else 0) := fun a c ↦ by
    by_cases hac : a < c
    · rw [ite_eq_left hac, ite_eq_left hac, ite_eq_left hac]
      exact oriented_branch_split hjk (elem a) (elem c) (f a c) (f c a)
    · rw [ite_eq_right hac, ite_eq_right hac, ite_eq_right hac, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases lt_trichotomy a c with hac | rfl | hca
  · rw [ite_eq_left hac, ite_eq_right (not_lt_of_gt hac), add_zero]
    by_cases heq : elem a = j ∧ elem c = k
    · rw [ite_eq_left heq, ite_eq_left ⟨heq.1, heq.2, ne_of_lt hac⟩]
    · rw [ite_eq_right heq, ite_eq_right fun ⟨h1, h2, _⟩ ↦ heq ⟨h1, h2⟩]
  · rw [ite_eq_right (lt_irrefl a), add_zero, ite_eq_right fun ⟨_, _, hne⟩ ↦ hne rfl]
  · rw [ite_eq_right (not_lt_of_gt hca), ite_eq_left hca, zero_add]
    by_cases heq : elem a = j ∧ elem c = k
    · rw [ite_eq_left heq, ite_eq_left ⟨heq.1, heq.2, ne_of_gt hca⟩]
    · rw [ite_eq_right heq, ite_eq_right fun ⟨h1, h2, _⟩ ↦ heq ⟨h1, h2⟩]

private lemma min_eq_and_max_eq_iff_pair_eq {V : Type*} [LinearOrder V]
    {u w j k : V} (hjk : j < k) :
    (min u w = j ∧ max u w = k) ↔ ({u, w} : Finset V) = {j, k} := by
  constructor
  · rintro ⟨hmin, hmax⟩
    rcases le_total u w with huw | hwu
    · rw [min_eq_left huw] at hmin; rw [max_eq_right huw] at hmax; rw [hmin, hmax]
    · rw [min_eq_right hwu] at hmin; rw [max_eq_left hwu] at hmax
      rw [hmin, hmax, Finset.pair_comm]
  · intro hset
    rcases (finset_pair_eq_iff u w j k).mp hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨min_eq_left (le_of_lt hjk), max_eq_right (le_of_lt hjk)⟩
    · exact ⟨min_eq_right (le_of_lt hjk), max_eq_left (le_of_lt hjk)⟩

end CombinatorialLoopHelpers

/-! ### 2. Two-Triangle Cancellation and Oriented 2D Element/Boundary Loops -/

section TwoDimensionalLocal

/-- **Two-triangle local shared-edge cancellation**: given two triangles `p₁, p₂` in $\mathbb{R}^2$
with pairwise distinct local vertex triples `(j₁, k₁, r₁)` and `(j₂, k₂, ℓ₂)` whose opposite
side-edge outward normals cancel (`faceNormal2D p₁ r₁ + faceNormal2D p₂ ℓ₂ = 0`), the sum of their
median-dual face vectors along `(j₁, k₁)` and `(j₂, k₂)` equals
$\frac{1}{3}(\mathbf{n}_{j_1}^{E_1} + \mathbf{n}_{j_2}^{E_2})$. -/
theorem twoTriangleSharedEdge2D
    (p₁ p₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j₁ k₁ r₁ j₂ k₂ ℓ₂ : Fin 3}
    (hjk₁ : j₁ ≠ k₁) (hjr₁ : j₁ ≠ r₁) (hkr₁ : k₁ ≠ r₁)
    (hjk₂ : j₂ ≠ k₂) (hjℓ₂ : j₂ ≠ ℓ₂) (hkℓ₂ : k₂ ≠ ℓ₂)
    (hcancel : faceNormal2D p₁ r₁ + faceNormal2D p₂ ℓ₂ = 0) :
    dualFaceNormal2D p₁ j₁ k₁ + dualFaceNormal2D p₂ j₂ k₂ =
      ((3 : ℝ)⁻¹) • (faceNormal2D p₁ j₁ + faceNormal2D p₂ j₂) := by
  rw [dualFaceNormal2D_eq_faceNormal2D p₁ hjk₁ hjr₁ hkr₁,
    dualFaceNormal2D_eq_faceNormal2D p₂ hjk₂ hjℓ₂ hkℓ₂]
  ext c; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) hcancel
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc ⊢; linarith

/-- Geometric shared-vertex specialization of `twoTriangleSharedEdge2D`: when two counterclockwise
triangles `p₁, p₂` share vertex coordinates `p₁ j₁ = p₂ j₂` and `p₁ k₁ = p₂ k₂` in opposite cyclic
orders (`k₁ + 1 = j₁` and `j₂ + 1 = k₂`), their side-edge normals opposite `k₁ + 2` and `j₂ + 2`
cancel automatically and the combined median-dual face vector equals
$\frac{1}{3}(\mathbf{n}_{j_1}^{E_1} + \mathbf{n}_{j_2}^{E_2})$. -/
theorem twoTriangleSharedEdge2D_of_shared_vertices
    (p₁ p₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j₁ k₁ j₂ k₂ : Fin 3}
    (hpj : p₁ j₁ = p₂ j₂) (hpk : p₁ k₁ = p₂ k₂) (hcyc₁ : k₁ + 1 = j₁) (hcyc₂ : j₂ + 1 = k₂) :
    dualFaceNormal2D p₁ j₁ k₁ + dualFaceNormal2D p₂ j₂ k₂ =
      ((3 : ℝ)⁻¹) • (faceNormal2D p₁ j₁ + faceNormal2D p₂ j₂) := by
  have hn₁ : faceNormal2D p₁ (k₁ + 2) = edgeNormal2D (p₁ k₁) (p₁ j₁) := by
    subst hcyc₁; fin_cases k₁ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two]
  have hn₂ : faceNormal2D p₂ (j₂ + 2) = edgeNormal2D (p₂ j₂) (p₂ k₂) := by
    subst hcyc₂; fin_cases j₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two]
  have hcancel : faceNormal2D p₁ (k₁ + 2) + faceNormal2D p₂ (j₂ + 2) = 0 := by
    rw [hn₁, hn₂, hpj, hpk, edgeNormal2D_swap, neg_add_cancel]
  have hd₁ : j₁ ≠ k₁ ∧ j₁ ≠ k₁ + 2 ∧ k₁ ≠ k₁ + 2 := by subst hcyc₁; fin_cases k₁ <;> decide
  have hd₂ : j₂ ≠ k₂ ∧ j₂ ≠ j₂ + 2 ∧ k₂ ≠ j₂ + 2 := by subst hcyc₂; fin_cases j₂ <;> decide
  exact twoTriangleSharedEdge2D p₁ p₂ hd₁.1 hd₁.2.1 hd₁.2.2 hd₂.1 hd₂.2.1 hd₂.2.2 hcancel

/-- **Paired sub-triangle face-vector closures on a boundary triangle**: for distinct vertices
`(j, k, r)` of a triangle `p`, the two half-subtriangles $\{m, r, k\}$ and $\{m, r, j\}$ satisfy
$3(-\mathbf{n}_{jk}^E) + \mathbf{n}_j^E + \frac{1}{2}\mathbf{n}_r^E = 0$ and
$3(-\mathbf{n}_{kj}^E) + \mathbf{n}_k^E + \frac{1}{2}\mathbf{n}_r^E = 0$. -/
theorem boundaryTriangleSubclosure2D
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    ((3 : ℝ) • (-dualFaceNormal2D p j k) + faceNormal2D p j +
        ((2 : ℝ)⁻¹) • faceNormal2D p r = 0) ∧
      ((3 : ℝ) • (-dualFaceNormal2D p k j) + faceNormal2D p k +
        ((2 : ℝ)⁻¹) • faceNormal2D p r = 0) :=
  ⟨three_mul_neg_dualFaceNormal2D_add_faceNormal2D p hjk hjr hkr,
   three_mul_neg_dualFaceNormal2D_add_faceNormal2D p hjk.symm hkr hjr⟩

/-- **Single-boundary-triangle local decompositions in both edge orientations**: for distinct
vertices `(j, k, r)` of `p`, both $\mathbf{n}_{jk}^E = \frac{1}{3}(\mathbf{n}_j^E +
\frac{1}{2}\mathbf{n}_r^E)$ and $\mathbf{n}_{kj}^E = \frac{1}{3}(\mathbf{n}_k^E +
\frac{1}{2}\mathbf{n}_r^E)$ hold with the identical $+\frac{1}{6}\mathbf{n}_r^E$ correction. -/
theorem boundaryTriangleDualNormal2D_both_orientations
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    dualFaceNormal2D p j k =
        ((3 : ℝ)⁻¹) • (faceNormal2D p j + ((2 : ℝ)⁻¹) • faceNormal2D p r) ∧
      dualFaceNormal2D p k j =
        ((3 : ℝ)⁻¹) • (faceNormal2D p k + ((2 : ℝ)⁻¹) • faceNormal2D p r) :=
  ⟨dualFaceNormal2D_eq_faceNormal2D p hjk hjr hkr,
   dualFaceNormal2D_eq_faceNormal2D p hjk.symm hkr hjr⟩

/-- **Orientation independence of the 2D boundary-edge correction**: subtracting
$\frac{1}{3}\mathbf{n}_j^E$ from $\mathbf{n}_{jk}^E$ and subtracting $\frac{1}{3}\mathbf{n}_k^E$
from $\mathbf{n}_{kj}^E$ both yield $\frac{1}{6}\mathbf{n}_r^E$. -/
theorem boundaryTriangleCorrection2D_orientation_indep
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    dualFaceNormal2D p j k - ((3 : ℝ)⁻¹) • faceNormal2D p j = ((6 : ℝ)⁻¹) • faceNormal2D p r ∧
      dualFaceNormal2D p k j - ((3 : ℝ)⁻¹) • faceNormal2D p k = ((6 : ℝ)⁻¹) • faceNormal2D p r := by
  rcases boundaryTriangleDualNormal2D_both_orientations p hjk hjr hkr with ⟨h1, h2⟩
  constructor <;> [rw [h1]; rw [h2]] <;>
    (ext c; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring)

end TwoDimensionalLocal

section TwoDimensionalOrientedLoops

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [LinearOrder V]

/-- Proposed 2D element-loop accumulator across the three unordered local edges (`a < c` in
`Fin 3`) of every triangle `e : E`: adds $\frac{1}{3}\mathbf{n}_a^E$ to `(elem e a, elem e c)` when
`elem e a < elem e c`, and adds $\frac{1}{3}\mathbf{n}_c^E$ to `(elem e c, elem e a)` when
`elem e c < elem e a`. -/
noncomputable def orientedElemLoop2D
    (M : TriangularMesh2D V E B) (j k : V) : EuclideanSpace ℝ (Fin 2) :=
  ∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
    if a < c then
      (if M.elem e a < M.elem e c then
        if M.elem e a = j ∧ M.elem e c = k then ((3 : ℝ)⁻¹) • faceNormal2D (M.elemCoords e) a else 0
       else if M.elem e c < M.elem e a then
        if M.elem e c = j ∧ M.elem e a = k then ((3 : ℝ)⁻¹) • faceNormal2D (M.elemCoords e) c else 0
       else 0)
    else 0
theorem orientedElemLoop2D_def (M : TriangularMesh2D V E B) (j k : V) :
    orientedElemLoop2D M j k =
      ∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
        if a < c then
          (if M.elem e a < M.elem e c then
            if M.elem e a = j ∧ M.elem e c = k then
              ((3 : ℝ)⁻¹) • faceNormal2D (M.elemCoords e) a else 0
           else if M.elem e c < M.elem e a then
            if M.elem e c = j ∧ M.elem e a = k then
              ((3 : ℝ)⁻¹) • faceNormal2D (M.elemCoords e) c else 0
           else 0)
        else 0 := by rfl

/-- Boundary-edge loop accumulator in 2D adding $+\frac{1}{6}\mathbf{n}_B$ to the min-to-max
oriented edge `(min (M.bdry b 0) (M.bdry b 1), max (M.bdry b 0) (M.bdry b 1))`, independently of
whether `M.bdry b 0 < M.bdry b 1` or `M.bdry b 1 < M.bdry b 0`. -/
noncomputable def orientedBdryLoop2D
    (M : TriangularMesh2D V E B) (j k : V) : EuclideanSpace ℝ (Fin 2) :=
  ∑ b : B,
    if min (M.bdry b 0) (M.bdry b 1) = j ∧ max (M.bdry b 0) (M.bdry b 1) = k then
      ((6 : ℝ)⁻¹) • M.bdryNormal b else 0
theorem orientedBdryLoop2D_def (M : TriangularMesh2D V E B) (j k : V) :
    orientedBdryLoop2D M j k =
      ∑ b : B,
        if min (M.bdry b 0) (M.bdry b 1) = j ∧ max (M.bdry b 0) (M.bdry b 1) = k then
          ((6 : ℝ)⁻¹) • M.bdryNormal b else 0 := by rfl

/-- Complete oriented 2D dual-free directed-area assembly combining `orientedElemLoop2D` and
`orientedBdryLoop2D`. -/
noncomputable def orientedLumpedNormal2D
    (M : TriangularMesh2D V E B) (j k : V) : EuclideanSpace ℝ (Fin 2) :=
  orientedElemLoop2D M j k + orientedBdryLoop2D M j k
theorem orientedLumpedNormal2D_def (M : TriangularMesh2D V E B) (j k : V) :
    orientedLumpedNormal2D M j k = orientedElemLoop2D M j k + orientedBdryLoop2D M j k := by rfl

/-- Whether `M.bdry b 0 < M.bdry b 1` or `M.bdry b 1 < M.bdry b 0`, boundary edge `b` contributes
the identical $+\frac{1}{6}\mathbf{n}_B$ to its min-to-max oriented endpoint pair. -/
theorem orientedBdryLoop2D_step_both (M : TriangularMesh2D V E B) (b : B) :
    (M.bdry b 0 < M.bdry b 1 →
      (if min (M.bdry b 0) (M.bdry b 1) = M.bdry b 0 ∧
          max (M.bdry b 0) (M.bdry b 1) = M.bdry b 1 then
        ((6 : ℝ)⁻¹) • M.bdryNormal b else 0) = ((6 : ℝ)⁻¹) • M.bdryNormal b) ∧
    (M.bdry b 1 < M.bdry b 0 →
      (if min (M.bdry b 0) (M.bdry b 1) = M.bdry b 1 ∧
          max (M.bdry b 0) (M.bdry b 1) = M.bdry b 0 then
        ((6 : ℝ)⁻¹) • M.bdryNormal b else 0) = ((6 : ℝ)⁻¹) • M.bdryNormal b) :=
  ⟨fun h ↦ by rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), ite_eq_left ⟨rfl, rfl⟩],
   fun h ↦ by rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), ite_eq_left ⟨rfl, rfl⟩]⟩

/-- For every oriented vertex pair `j < k`, `orientedElemLoop2D M j k = M.lumpedNormalInt j k`. -/
theorem orientedElemLoop2D_eq_lumpedNormalInt
    (M : TriangularMesh2D V E B) {j k : V} (hjk : j < k) :
    orientedElemLoop2D M j k = M.lumpedNormalInt j k := by
  rw [orientedElemLoop2D_def, TriangularMesh2D.lumpedNormalInt_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sum_lt_oriented_dispatch_eq (M.elem e) hjk
    (fun a _ ↦ ((3 : ℝ)⁻¹) • faceNormal2D (M.elemCoords e) a), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp only [smul_zero]

/-- For every oriented vertex pair `j < k`, `orientedBdryLoop2D M j k =
M.lumpedNormalBoundary j k`. -/
theorem orientedBdryLoop2D_eq_lumpedNormalBoundary
    (M : TriangularMesh2D V E B) {j k : V} (hjk : j < k) :
    orientedBdryLoop2D M j k = M.lumpedNormalBoundary j k := by
  rw [orientedBdryLoop2D_def, TriangularMesh2D.lumpedNormalBoundary_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [min_eq_and_max_eq_iff_pair_eq hjk]; split_ifs <;> simp only [smul_zero]

/-- **Equivalence of the oriented 2D element+boundary loops with `lumpedNormalEff`**: for every
`j < k` in `V`, `orientedLumpedNormal2D M j k = M.lumpedNormalEff j k`. -/
theorem orientedLumpedNormal2D_eq_eff (M : TriangularMesh2D V E B) {j k : V} (hjk : j < k) :
    orientedLumpedNormal2D M j k = M.lumpedNormalEff j k := by
  rw [orientedLumpedNormal2D_def, TriangularMesh2D.lumpedNormalEff_def,
    orientedElemLoop2D_eq_lumpedNormalInt M hjk, orientedBdryLoop2D_eq_lumpedNormalBoundary M hjk]

/-- **Equivalence of the oriented 2D element+boundary loops with `lumpedNormalTrad`**: for every
`j < k` in `V`, `orientedLumpedNormal2D M j k = M.lumpedNormalTrad j k`. -/
theorem orientedLumpedNormal2D_eq_trad (M : TriangularMesh2D V E B) {j k : V} (hjk : j < k) :
    orientedLumpedNormal2D M j k = M.lumpedNormalTrad j k := by
  rw [orientedLumpedNormal2D_eq_eff M hjk, (M.lumpedNormalTrad_eq_eff (ne_of_lt hjk)).symm]

end TwoDimensionalOrientedLoops

/-- Concrete conforming two-triangle mesh on $[0, 1]^2$ with vertices $(0,0), (1,0), (0,1), (1,1)$,
counterclockwise triangles `[0, 1, 2]` and `[3, 2, 1]` sharing the interior diagonal `{1, 2}`, and
four outward-oriented perimeter boundary edges. -/
noncomputable def unitSquareMesh2D : TriangularMesh2D (Fin 4) (Fin 2) (Fin 4) where
  coord := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
             WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
  elem := ![![0, 1, 2], ![3, 2, 1]]
  elem_injective e := by
    intro a b hab; fin_cases e <;> fin_cases a <;> fin_cases b <;> first | rfl | (simp at hab)
  bdry := ![![0, 1], ![1, 3], ![3, 2], ![2, 0]]
  bdry_ne b := by fin_cases b <;> decide
  conforming u w huw := by
    fin_cases u <;> fin_cases w <;> first
      | exact absurd rfl huw
      | (rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_four]
         simp only [finset_pair_eq_iff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
           Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         ext c; fin_cases c <;>
           norm_num [faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two,
             edgeNormal2D_apply_zero, edgeNormal2D_apply_one])

/-- Non-vacuity witness on `unitSquareMesh2D`: both triangles have area $\frac{1}{2} > 0$, the
shared diagonal `(1, 2)` is an interior edge, and `orientedLumpedNormal2D` agrees with
`lumpedNormalTrad` and `lumpedNormalInt`. -/
theorem unitSquareMesh2D_nonvacuity :
    (∀ e : Fin 2, 0 < unitSquareMesh2D.elemArea e) ∧
      unitSquareMesh2D.IsInteriorEdge 1 2 ∧
      orientedLumpedNormal2D unitSquareMesh2D 1 2 = unitSquareMesh2D.lumpedNormalTrad 1 2 ∧
      unitSquareMesh2D.lumpedNormalTrad 1 2 = unitSquareMesh2D.lumpedNormalInt 1 2 := by
  have hint : unitSquareMesh2D.IsInteriorEdge 1 2 := by
    rw [TriangularMesh2D.isInteriorEdge_iff]; intro b; fin_cases b <;> decide
  refine ⟨fun e ↦ ?_, hint, orientedLumpedNormal2D_eq_trad unitSquareMesh2D (by decide),
    unitSquareMesh2D.lumpedNormalTrad_eq_int_of_interior (by decide) hint⟩
  fin_cases e <;>
    (rw [TriangularMesh2D.elemArea_def, signedArea2D_def]
     simp only [TriangularMesh2D.elemCoords_apply, unitSquareMesh2D, Fin.zero_eta, Fin.mk_one,
       Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)

/-! ### 3. Deferred-Scaling 3D Assembly and Reverse-Edge Cross-Product Sign Repair -/

section ThreeDimensionalDecidableEq

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]

/-- Explicit cross-product formula for $2\mathbf{n}_{jk}^{E,L} = (\mathbf{x}_E - \mathbf{x}_m)
\times (\mathbf{x}_L - \mathbf{x}_m)$ along any distinct local edge `j ≠ k`. -/
theorem two_smul_dualFaceNormal3DL_eq_cross3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    (2 : ℝ) • dualFaceNormal3DL p j k =
      cross3D (centroid3D p - midpoint3D (p j) (p k))
        (faceCentroid3D (p j) (p (oppositeEdgePair j k).1) (p k) - midpoint3D (p j) (p k)) := by
  rw [dualFaceNormal3DL_def, ite_eq_right hjk, triNormal3D_def, smul_smul]; norm_num

/-- Explicit cross-product formula for $2\mathbf{n}_{jk}^{E,R} = (\mathbf{x}_R - \mathbf{x}_m)
\times (\mathbf{x}_E - \mathbf{x}_m)$ along any distinct local edge `j ≠ k`. -/
theorem two_smul_dualFaceNormal3DR_eq_cross3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    (2 : ℝ) • dualFaceNormal3DR p j k =
      cross3D (faceCentroid3D (p j) (p (oppositeEdgePair j k).2) (p k) - midpoint3D (p j) (p k))
        (centroid3D p - midpoint3D (p j) (p k)) := by
  rw [dualFaceNormal3DR_def, ite_eq_right hjk, triNormal3D_def, smul_smul]; norm_num

/-- Unscaled element-loop accumulator for the traditional 3D algorithm, summing
$2\mathbf{n}_{ac}^{E,L} + 2\mathbf{n}_{ac}^{E,R}$ across all tetrahedra before applying the factor
$\frac{1}{2}$ in a subsequent loop over edges. -/
noncomputable def elemLoopTradUnscaled3D
    (M : TetrahedralMesh3D V E B) (j k : V) : EuclideanSpace ℝ (Fin 3) :=
  ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
    if M.elem e a = j ∧ M.elem e c = k then
      (2 : ℝ) • dualFaceNormal3DL (M.elemCoords e) a c +
        (2 : ℝ) • dualFaceNormal3DR (M.elemCoords e) a c else 0
theorem elemLoopTradUnscaled3D_def (M : TetrahedralMesh3D V E B) (j k : V) :
    elemLoopTradUnscaled3D M j k =
      ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
        if M.elem e a = j ∧ M.elem e c = k then
          (2 : ℝ) • dualFaceNormal3DL (M.elemCoords e) a c +
            (2 : ℝ) • dualFaceNormal3DR (M.elemCoords e) a c else 0 := by rfl

/-- Applying the deferred factor $\frac{1}{2}$ to `elemLoopTradUnscaled3D M j k` recovers the
traditional 3D lumped directed-area vector `M.lumpedNormalTrad j k`. -/
theorem half_smul_elemLoopTradUnscaled3D_eq_trad (M : TetrahedralMesh3D V E B) (j k : V) :
    ((2 : ℝ)⁻¹) • elemLoopTradUnscaled3D M j k = M.lumpedNormalTrad j k := by
  rw [elemLoopTradUnscaled3D_def, TetrahedralMesh3D.lumpedNormalTrad_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : M.elem e a = j ∧ M.elem e c = k
  · rw [ite_eq_left h, ite_eq_left h, ← smul_add, smul_smul, dualFaceNormal3D_def]; norm_num
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]

/-- **Orientation independence of the 3D side-face boundary remainder**: in any tetrahedron `p`
with pairwise distinct vertices `(j, k, ℓ, r)`, both $\mathbf{n}_{jk}^E - \frac{1}{6}\mathbf{n}_j^E$
and $\mathbf{n}_{kj}^E - \frac{1}{6}\mathbf{n}_k^E$ equal $\frac{1}{12}(\mathbf{n}_\ell^E +
\mathbf{n}_r^E)$. -/
theorem boundaryTetrahedronCorrection3D_orientation_indep
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k ℓ r : Fin 4}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r) (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    dualFaceNormal3D p j k - ((6 : ℝ)⁻¹) • faceNormal3D p j =
        ((12 : ℝ)⁻¹) • (faceNormal3D p ℓ + faceNormal3D p r) ∧
      dualFaceNormal3D p k j - ((6 : ℝ)⁻¹) • faceNormal3D p k =
        ((12 : ℝ)⁻¹) • (faceNormal3D p ℓ + faceNormal3D p r) := by
  have h1 := dualFaceNormal3D_eq_faceNormal3D p hjk hjℓ hjr hkℓ hkr hℓr
  have h2 := dualFaceNormal3D_eq_faceNormal3D p hjk.symm hkℓ hkr hjℓ hjr hℓr
  constructor <;> [rw [h1]; rw [h2]] <;>
    (ext c; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring)

/-- Explicit cross-product formula $\mathbf{n}_B = \frac{1}{2}(\mathbf{x}_{b_1} - \mathbf{x}_{b_0})
\times (\mathbf{x}_{b_2} - \mathbf{x}_{b_0})$ for boundary triangle `b`. -/
theorem bdryNormal3D_eq_half_cross3D (M : TetrahedralMesh3D V E B) (b : B) :
    M.bdryNormal b =
      ((2 : ℝ)⁻¹) • cross3D (M.coord (M.bdry b 1) - M.coord (M.bdry b 0))
        (M.coord (M.bdry b 2) - M.coord (M.bdry b 0)) := by
  rw [TetrahedralMesh3D.bdryNormal_def, triNormal3D_def]

/-- Unscaled element-loop accumulator for the proposed dual-free 3D algorithm, summing
$2\mathbf{n}_a^E$ opposite local vertex `a` across all tetrahedra containing `(j, k)`
($a \ne c$). -/
noncomputable def elemLoopEffUnscaled3D
    (M : TetrahedralMesh3D V E B) (j k : V) : EuclideanSpace ℝ (Fin 3) :=
  ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
    if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then (2 : ℝ) • faceNormal3D (M.elemCoords e) a else 0
theorem elemLoopEffUnscaled3D_def (M : TetrahedralMesh3D V E B) (j k : V) :
    elemLoopEffUnscaled3D M j k =
      ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
        if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
          (2 : ℝ) • faceNormal3D (M.elemCoords e) a else 0 := by rfl

/-- Unscaled boundary-triangle loop accumulator in 3D, adding $+\mathbf{n}_B$ to every edge
`{j, k}` contained in `M.bdryVerts b` independently of edge orientation. -/
noncomputable def bdryLoopCorrUnscaled3D
    (M : TetrahedralMesh3D V E B) (j k : V) : EuclideanSpace ℝ (Fin 3) :=
  ∑ b : B, if ({j, k} : Finset V) ⊆ M.bdryVerts b then M.bdryNormal b else 0
theorem bdryLoopCorrUnscaled3D_def (M : TetrahedralMesh3D V E B) (j k : V) :
    bdryLoopCorrUnscaled3D M j k =
      ∑ b : B, if ({j, k} : Finset V) ⊆ M.bdryVerts b then M.bdryNormal b else 0 := by rfl

/-- Applying the deferred edge-loop factor $\frac{1}{12}$ to `elemLoopEffUnscaled3D +
bdryLoopCorrUnscaled3D` yields `M.lumpedNormalEff j k`. -/
theorem twelfth_smul_effUnscaled3D_add_bdry_eq_eff (M : TetrahedralMesh3D V E B) (j k : V) :
    ((12 : ℝ)⁻¹) • (elemLoopEffUnscaled3D M j k + bdryLoopCorrUnscaled3D M j k) =
      M.lumpedNormalEff j k := by
  rw [smul_add, elemLoopEffUnscaled3D_def, bdryLoopCorrUnscaled3D_def,
    TetrahedralMesh3D.lumpedNormalEff_def, TetrahedralMesh3D.lumpedNormalInt_def,
    TetrahedralMesh3D.lumpedNormalBoundary_def]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c
  · rw [ite_eq_left h, ite_eq_left h, smul_smul]; norm_num
  · rw [ite_eq_right h, ite_eq_right h, smul_zero, smul_zero]

/-- **Main deferred-$\frac{1}{12}$ 3D assembly theorem**: for every distinct vertex pair `j ≠ k` on
a conforming tetrahedral mesh, scaling `elemLoopEffUnscaled3D M j k + bdryLoopCorrUnscaled3D M j k`
by $\frac{1}{12}$ equals `M.lumpedNormalTrad j k`. -/
theorem twelfth_smul_effUnscaled3D_add_bdry_eq_trad
    (M : TetrahedralMesh3D V E B) {j k : V} (hjk : j ≠ k) :
    ((12 : ℝ)⁻¹) • (elemLoopEffUnscaled3D M j k + bdryLoopCorrUnscaled3D M j k) =
      M.lumpedNormalTrad j k := by
  rw [twelfth_smul_effUnscaled3D_add_bdry_eq_eff, (M.lumpedNormalTrad_eq_eff hjk).symm]

/-- On an interior edge `(j, k)` ($j \ne k$) of a conforming tetrahedral mesh, scaling
`elemLoopEffUnscaled3D M j k` by $\frac{1}{12}$ recovers `M.lumpedNormalTrad j k`. -/
theorem twelfth_smul_effUnscaled3D_eq_trad_of_interior
    (M : TetrahedralMesh3D V E B) {j k : V} (hjk : j ≠ k) (hint : M.IsInteriorEdge j k) :
    ((12 : ℝ)⁻¹) • elemLoopEffUnscaled3D M j k = M.lumpedNormalTrad j k := by
  rw [← twelfth_smul_effUnscaled3D_add_bdry_eq_trad M hjk, bdryLoopCorrUnscaled3D_def,
    Finset.sum_eq_zero fun b _ ↦ ite_eq_right ((M.isInteriorEdge_iff j k).mp hint b), add_zero]

end ThreeDimensionalDecidableEq

section ThreeDimensionalSignRepairAndLoops

/-- Repaired cross product $\Delta\mathbf{x}_{\ell j} \times \Delta\mathbf{x}_{rj}$ for twice the
outward face normal $2\mathbf{n}_k^E$ opposite `k` when `{j, k}` is oriented `k → j`, where
$(\ell, r) = \mathrm{oppositeEdgePair}(j, k)$. -/
noncomputable def repairedRevCross3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  cross3D (p (oppositeEdgePair j k).1 - p j) (p (oppositeEdgePair j k).2 - p j)
theorem repairedRevCross3D_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    repairedRevCross3D p j k =
      cross3D (p (oppositeEdgePair j k).1 - p j) (p (oppositeEdgePair j k).2 - p j) := by rfl

/-- For every tetrahedron `p` and distinct `j ≠ k`, `repairedRevCross3D p j k =
(2 : ℝ) • faceNormal3D p k`. -/
theorem repairedRevCross3D_eq_two_faceNormal3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    repairedRevCross3D p j k = (2 : ℝ) • faceNormal3D p k := by
  rw [repairedRevCross3D_def, ← two_smul_faceNormal3D_snd p hjk]

/-- Literal un-transposed cross product $\Delta\mathbf{x}_{rj} \times \Delta\mathbf{x}_{\ell j}$
written for the reverse-oriented (`j > k`, directed `k → j`) tetrahedral element-loop update, where
$(\ell, r) = \mathrm{oppositeEdgePair}(j, k)$. -/
noncomputable def rawRevEdgeCross3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  cross3D (p (oppositeEdgePair j k).2 - p j) (p (oppositeEdgePair j k).1 - p j)
theorem rawRevEdgeCross3D_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    rawRevEdgeCross3D p j k =
      cross3D (p (oppositeEdgePair j k).2 - p j) (p (oppositeEdgePair j k).1 - p j) := by rfl

/-- **Exact sign relation for `rawRevEdgeCross3D`**: for every tetrahedron `p` and distinct `j ≠ k`,
$\Delta\mathbf{x}_{rj} \times \Delta\mathbf{x}_{\ell j} = -(2 : \mathbb{R}) \bullet \mathbf{n}_k^E$
(twice the inward rather than outward face normal opposite `k`). -/
theorem rawRevEdgeCross3D_eq_neg_two_faceNormal3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    rawRevEdgeCross3D p j k = -(2 : ℝ) • faceNormal3D p k := by
  rw [rawRevEdgeCross3D_def, neg_smul, two_smul_faceNormal3D_snd p hjk, cross3D_anticomm]

/-- **Universal assembly identity for the repaired cross product**: for every tetrahedron `p` and
distinct `j ≠ k`, combining `repairedRevCross3D p j k` with $\mathbf{n}_\ell^E$ and
$\mathbf{n}_r^E$ and scaling by $\frac{1}{12}$ recovers `dualFaceNormal3D p k j` identically. -/
theorem repairedRevCross3D_assembly_eq_dualFaceNormal3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    ((12 : ℝ)⁻¹) • (repairedRevCross3D p j k + faceNormal3D p (oppositeEdgePair j k).1 +
        faceNormal3D p (oppositeEdgePair j k).2) = dualFaceNormal3D p k j := by
  have hd : k ≠ j ∧ k ≠ (oppositeEdgePair j k).1 ∧ k ≠ (oppositeEdgePair j k).2 ∧
      j ≠ (oppositeEdgePair j k).1 ∧ j ≠ (oppositeEdgePair j k).2 ∧
      (oppositeEdgePair j k).1 ≠ (oppositeEdgePair j k).2 := by
    clear p; fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide
  rw [repairedRevCross3D_eq_two_faceNormal3D p hjk,
    dualFaceNormal3D_eq_faceNormal3D p hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2]
  ext c; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- **Standing-assumption-compliant counterexample on `unitTetrahedron3D`**: on `unitTetrahedron3D`
(`signedVolume3D = 1 / 6 > 0`) with `j = 0, k = 1`, `dualFaceNormal3D` points strictly from `0`
toward `1` and the forward cross product equals $2\mathbf{n}_0^E$, whereas
`rawRevEdgeCross3D unitTetrahedron3D 0 1 ≠ 2 • faceNormal3D unitTetrahedron3D 1` and its
$\frac{1}{12}$-scaled boundary-corrected sum fails to equal
`dualFaceNormal3D unitTetrahedron3D 1 0`. -/
theorem rawRevEdgeCross3D_counterexample_unitTetrahedron3D :
    0 < signedVolume3D unitTetrahedron3D ∧
      0 < ⟪unitTetrahedron3D 1 - unitTetrahedron3D 0, dualFaceNormal3D unitTetrahedron3D 0 1⟫ ∧
      cross3D (unitTetrahedron3D (oppositeEdgePair 0 1).2 - unitTetrahedron3D 1)
          (unitTetrahedron3D (oppositeEdgePair 0 1).1 - unitTetrahedron3D 1) =
        (2 : ℝ) • faceNormal3D unitTetrahedron3D 0 ∧
      rawRevEdgeCross3D unitTetrahedron3D 0 1 ≠ (2 : ℝ) • faceNormal3D unitTetrahedron3D 1 ∧
      ((12 : ℝ)⁻¹) • (rawRevEdgeCross3D unitTetrahedron3D 0 1 +
          faceNormal3D unitTetrahedron3D (oppositeEdgePair 0 1).1 +
          faceNormal3D unitTetrahedron3D (oppositeEdgePair 0 1).2) ≠
        dualFaceNormal3D unitTetrahedron3D 1 0 := by
  have hpair : oppositeEdgePair 0 1 = (3, 2) := rfl
  have hfn : faceNormal3D unitTetrahedron3D 0 0 = 1 / 2 ∧
      faceNormal3D unitTetrahedron3D 1 0 = -(1 / 2) ∧
      faceNormal3D unitTetrahedron3D 2 0 = 0 ∧ faceNormal3D unitTetrahedron3D 3 0 = 0 := by
    rw [faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two, faceNormal3D_three,
      triNormal3D_apply_zero, triNormal3D_apply_zero, triNormal3D_apply_zero,
      triNormal3D_apply_zero, unitTetrahedron3D_def]; norm_num
  rcases hfn with ⟨h0, h1, h2, h3⟩
  have hdf : dualFaceNormal3D unitTetrahedron3D 0 1 0 = 1 / 12 := by
    rw [dualFaceNormal3D_eq_faceNormal3D unitTetrahedron3D (j := 0) (k := 1) (ℓ := 3) (r := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h0, h3, h2]; norm_num
  have hdir : 0 < ⟪unitTetrahedron3D 1 - unitTetrahedron3D 0,
      dualFaceNormal3D unitTetrahedron3D 0 1⟫ := by
    have hd : (unitTetrahedron3D 1 - unitTetrahedron3D 0) 0 = 1 ∧
        (unitTetrahedron3D 1 - unitTetrahedron3D 0) 1 = 0 ∧
        (unitTetrahedron3D 1 - unitTetrahedron3D 0) 2 = 0 := by
      simp only [PiLp.sub_apply, unitTetrahedron3D_def]; norm_num
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hd.1, hd.2.1, hd.2.2, hdf]; norm_num
  refine ⟨by rw [signedVolume3D_unitTetrahedron3D]; norm_num, hdir,
    (two_smul_faceNormal3D_fst unitTetrahedron3D (by decide : (0 : Fin 4) ≠ 1)).symm,
    fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    rw [rawRevEdgeCross3D_eq_neg_two_faceNormal3D unitTetrahedron3D (by decide : (0 : Fin 4) ≠ 1)]
      at hc
    simp only [PiLp.smul_apply, neg_smul, PiLp.neg_apply, smul_eq_mul, h1] at hc; linarith
  · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    rw [rawRevEdgeCross3D_eq_neg_two_faceNormal3D unitTetrahedron3D (by decide : (0 : Fin 4) ≠ 1),
      dualFaceNormal3D_rev unitTetrahedron3D 0 1, hpair] at hc
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, neg_smul, smul_eq_mul,
      h1, h3, h2, hdf] at hc; linarith

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [LinearOrder V]

/-- Oriented unscaled 3D element-loop accumulator visiting the six unordered local edges (`a < c` in
`Fin 4`) of each tetrahedron `e : E`, using $\Delta\mathbf{x}_{rc} \times \Delta\mathbf{x}_{\ell c}$
when `elem e a < elem e c` and `repairedRevCross3D` when `elem e c < elem e a`. -/
noncomputable def orientedElemLoopUnscaled3D
    (M : TetrahedralMesh3D V E B) (j k : V) : EuclideanSpace ℝ (Fin 3) :=
  ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
    if a < c then
      let p := M.elemCoords e
      if M.elem e a < M.elem e c then
        if M.elem e a = j ∧ M.elem e c = k then
          cross3D (p (oppositeEdgePair a c).2 - p c) (p (oppositeEdgePair a c).1 - p c) else 0
      else if M.elem e c < M.elem e a then
        if M.elem e c = j ∧ M.elem e a = k then repairedRevCross3D p a c else 0
      else 0
    else 0
theorem orientedElemLoopUnscaled3D_def (M : TetrahedralMesh3D V E B) (j k : V) :
    orientedElemLoopUnscaled3D M j k =
      ∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
        if a < c then
          let p := M.elemCoords e
          if M.elem e a < M.elem e c then
            if M.elem e a = j ∧ M.elem e c = k then
              cross3D (p (oppositeEdgePair a c).2 - p c) (p (oppositeEdgePair a c).1 - p c) else 0
          else if M.elem e c < M.elem e a then
            if M.elem e c = j ∧ M.elem e a = k then repairedRevCross3D p a c else 0
          else 0
        else 0 := by rfl

/-- Procedural 3-edge boundary update for boundary triangle `b`: adds $+\mathbf{n}_B$ to each of
the three min-to-max oriented edges generated by `(b 0, b 1)`, `(b 1, b 2)`, and `(b 2, b 0)`,
independently of edge orientation. -/
noncomputable def orientedBdryLoopUnscaled3D
    (M : TetrahedralMesh3D V E B) (j k : V) : EuclideanSpace ℝ (Fin 3) :=
  ∑ b : B,
    ((if min (M.bdry b 0) (M.bdry b 1) = j ∧ max (M.bdry b 0) (M.bdry b 1) = k then
        M.bdryNormal b else 0) +
     (if min (M.bdry b 1) (M.bdry b 2) = j ∧ max (M.bdry b 1) (M.bdry b 2) = k then
        M.bdryNormal b else 0) +
     (if min (M.bdry b 2) (M.bdry b 0) = j ∧ max (M.bdry b 2) (M.bdry b 0) = k then
        M.bdryNormal b else 0))
theorem orientedBdryLoopUnscaled3D_def (M : TetrahedralMesh3D V E B) (j k : V) :
    orientedBdryLoopUnscaled3D M j k =
      ∑ b : B,
        ((if min (M.bdry b 0) (M.bdry b 1) = j ∧ max (M.bdry b 0) (M.bdry b 1) = k then
            M.bdryNormal b else 0) +
         (if min (M.bdry b 1) (M.bdry b 2) = j ∧ max (M.bdry b 1) (M.bdry b 2) = k then
            M.bdryNormal b else 0) +
         (if min (M.bdry b 2) (M.bdry b 0) = j ∧ max (M.bdry b 2) (M.bdry b 0) = k then
            M.bdryNormal b else 0)) := by rfl

/-- For every `j < k` in `V`, `orientedElemLoopUnscaled3D M j k = elemLoopEffUnscaled3D M j k`. -/
theorem orientedElemLoopUnscaled3D_eq (M : TetrahedralMesh3D V E B) {j k : V} (hjk : j < k) :
    orientedElemLoopUnscaled3D M j k = elemLoopEffUnscaled3D M j k := by
  rw [orientedElemLoopUnscaled3D_def, elemLoopEffUnscaled3D_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← sum_lt_oriented_dispatch_eq (M.elem e) hjk
    (fun a _ ↦ (2 : ℝ) • faceNormal3D (M.elemCoords e) a)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hac : a < c
  · have hne : a ≠ c := ne_of_lt hac
    simp only [hac, ↓reduceIte, ← two_smul_faceNormal3D_fst (M.elemCoords e) hne,
      repairedRevCross3D_eq_two_faceNormal3D (M.elemCoords e) hne]
  · rw [ite_eq_right hac, ite_eq_right hac]

/-- For every `j < k` in `V`, `orientedBdryLoopUnscaled3D M j k = bdryLoopCorrUnscaled3D M j k`. -/
theorem orientedBdryLoopUnscaled3D_eq (M : TetrahedralMesh3D V E B) {j k : V} (hjk : j < k) :
    orientedBdryLoopUnscaled3D M j k = bdryLoopCorrUnscaled3D M j k := by
  rw [orientedBdryLoopUnscaled3D_def, bdryLoopCorrUnscaled3D_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h01 : M.bdry b 0 ≠ M.bdry b 1 := fun h ↦ absurd (M.bdry_injective b h) (by decide)
  have h02 : M.bdry b 0 ≠ M.bdry b 2 := fun h ↦ absurd (M.bdry_injective b h) (by decide)
  have h12 : M.bdry b 1 ≠ M.bdry b 2 := fun h ↦ absurd (M.bdry_injective b h) (by decide)
  have hsub_iff : ({j, k} : Finset V) ⊆ M.bdryVerts b ↔
      (j = M.bdry b 0 ∨ j = M.bdry b 1 ∨ j = M.bdry b 2) ∧
        (k = M.bdry b 0 ∨ k = M.bdry b 1 ∨ k = M.bdry b 2) := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      TetrahedralMesh3D.mem_bdryVerts_iff, TetrahedralMesh3D.mem_bdryVerts_iff]
  simp only [min_eq_and_max_eq_iff_pair_eq hjk, finset_pair_eq_iff, hsub_iff]
  have hne : j ≠ k := ne_of_lt hjk
  split_ifs <;> first
    | (simp only [add_zero, zero_add]; done)
    | (simp only [zero_add]; done)
    | (simp only [add_zero]; done)
    | (exfalso; grind)

/-- **Equivalence of the oriented cross-product 3D element+boundary+edge loops with
`lumpedNormalTrad`**: for every `j < k` in `V`, scaling `orientedElemLoopUnscaled3D +
orientedBdryLoopUnscaled3D` by $\frac{1}{12}$ recovers `M.lumpedNormalTrad j k`. -/
theorem twelfth_smul_orientedLoop3D_eq_trad
    (M : TetrahedralMesh3D V E B) {j k : V} (hjk : j < k) :
    ((12 : ℝ)⁻¹) • (orientedElemLoopUnscaled3D M j k + orientedBdryLoopUnscaled3D M j k) =
      M.lumpedNormalTrad j k := by
  rw [orientedElemLoopUnscaled3D_eq M hjk, orientedBdryLoopUnscaled3D_eq M hjk,
    twelfth_smul_effUnscaled3D_add_bdry_eq_trad M (ne_of_lt hjk)]

end ThreeDimensionalSignRepairAndLoops

/-! ### 4. Unified $D \in \{2, 3\}$ Coefficients and Edge-Loop Node Closure Verification -/

section UnifiedDimensionCoeffs

/-- Unified interior opposite-face scaling coefficient $\frac{2}{D(D + 1)}$ for dimension `D`. -/
noncomputable def unifiedInteriorCoeff (D : ℕ) : ℝ := 2 / ((D : ℝ) * ((D : ℝ) + 1))
theorem unifiedInteriorCoeff_def (D : ℕ) :
    unifiedInteriorCoeff D = 2 / ((D : ℝ) * ((D : ℝ) + 1)) := by rfl

/-- Unified boundary-edge scaling coefficient $\frac{1}{D(D + 1)}$ for dimension `D`. -/
noncomputable def unifiedBdryEdgeCoeff (D : ℕ) : ℝ := 1 / ((D : ℝ) * ((D : ℝ) + 1))
theorem unifiedBdryEdgeCoeff_def (D : ℕ) :
    unifiedBdryEdgeCoeff D = 1 / ((D : ℝ) * ((D : ℝ) + 1)) := by rfl

/-- Unified nodal boundary-closure scaling coefficient $\frac{1}{D}$ for dimension `D`. -/
noncomputable def unifiedBdryNodeCoeff (D : ℕ) : ℝ := 1 / (D : ℝ)
theorem unifiedBdryNodeCoeff_def (D : ℕ) : unifiedBdryNodeCoeff D = 1 / (D : ℝ) := by rfl

/-- In every dimension `D`, `unifiedBdryEdgeCoeff D = unifiedInteriorCoeff D * (1 / 2)`. -/
theorem unifiedBdryEdgeCoeff_eq_half_mul_interior (D : ℕ) :
    unifiedBdryEdgeCoeff D = unifiedInteriorCoeff D * ((2 : ℝ)⁻¹) := by
  rw [unifiedBdryEdgeCoeff_def, unifiedInteriorCoeff_def]; ring

/-- For every positive spatial dimension `0 < D`, all three unified metric coefficients are
strictly positive. -/
theorem unifiedCoeffs_pos {D : ℕ} (hD : 0 < D) :
    0 < unifiedInteriorCoeff D ∧ 0 < unifiedBdryEdgeCoeff D ∧ 0 < unifiedBdryNodeCoeff D := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [unifiedInteriorCoeff_def, unifiedBdryEdgeCoeff_def, unifiedBdryNodeCoeff_def]
  exact ⟨by positivity, by positivity, by positivity⟩

@[simp, grind =] theorem unifiedInteriorCoeff_two : unifiedInteriorCoeff 2 = (3 : ℝ)⁻¹ := by
  rw [unifiedInteriorCoeff_def]; norm_num
@[simp, grind =] theorem unifiedBdryEdgeCoeff_two : unifiedBdryEdgeCoeff 2 = (6 : ℝ)⁻¹ := by
  rw [unifiedBdryEdgeCoeff_def]; norm_num
@[simp, grind =] theorem unifiedBdryNodeCoeff_two : unifiedBdryNodeCoeff 2 = (2 : ℝ)⁻¹ := by
  rw [unifiedBdryNodeCoeff_def]; norm_num
@[simp, grind =] theorem unifiedInteriorCoeff_three : unifiedInteriorCoeff 3 = (6 : ℝ)⁻¹ := by
  rw [unifiedInteriorCoeff_def]; norm_num
@[simp, grind =] theorem unifiedBdryEdgeCoeff_three : unifiedBdryEdgeCoeff 3 = (12 : ℝ)⁻¹ := by
  rw [unifiedBdryEdgeCoeff_def]; norm_num
@[simp, grind =] theorem unifiedBdryNodeCoeff_three : unifiedBdryNodeCoeff 3 = (3 : ℝ)⁻¹ := by
  rw [unifiedBdryNodeCoeff_def]; norm_num

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]

/-- **Unified $D = 2$ representation of `TriangularMesh2D.lumpedNormalEff`** via
`unifiedInteriorCoeff 2` and `unifiedBdryEdgeCoeff 2`. -/
theorem lumpedNormalEff_eq_unified2D (M : TriangularMesh2D V E B) (j k : V) :
    M.lumpedNormalEff j k =
      unifiedInteriorCoeff 2 •
        (∑ e : E, ∑ a : Fin 3, ∑ c : Fin 3,
          if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
            faceNormal2D (M.elemCoords e) a else 0) +
      unifiedBdryEdgeCoeff 2 •
        (∑ b : B,
          if ({M.bdry b 0, M.bdry b 1} : Finset V) = {j, k} then M.bdryNormal b else 0) := by
  rw [TriangularMesh2D.lumpedNormalEff_def, TriangularMesh2D.lumpedNormalInt_def,
    TriangularMesh2D.lumpedNormalBoundary_def, unifiedInteriorCoeff_two, unifiedBdryEdgeCoeff_two]

/-- **Unified $D = 3$ representation of `TetrahedralMesh3D.lumpedNormalEff`** via
`unifiedInteriorCoeff 3` and `unifiedBdryEdgeCoeff 3`. -/
theorem lumpedNormalEff_eq_unified3D (M : TetrahedralMesh3D V E B) (j k : V) :
    M.lumpedNormalEff j k =
      unifiedInteriorCoeff 3 •
        (∑ e : E, ∑ a : Fin 4, ∑ c : Fin 4,
          if M.elem e a = j ∧ M.elem e c = k ∧ a ≠ c then
            faceNormal3D (M.elemCoords e) a else 0) +
      unifiedBdryEdgeCoeff 3 •
        (∑ b : B, if ({j, k} : Finset V) ⊆ M.bdryVerts b then M.bdryNormal b else 0) := by
  rw [TetrahedralMesh3D.lumpedNormalEff_def, TetrahedralMesh3D.lumpedNormalInt_def,
    TetrahedralMesh3D.lumpedNormalBoundary_def, unifiedInteriorCoeff_three,
    unifiedBdryEdgeCoeff_three]

/-- Explicit cross-product formula for the nodal 3D boundary-closure term $\frac{1}{3}\mathbf{n}_B =
\frac{1}{6}(\mathbf{x}_{b_1} - \mathbf{x}_{b_0}) \times (\mathbf{x}_{b_2} - \mathbf{x}_{b_0})$. -/
theorem unifiedBdryNodeCoeff_smul_bdryNormal3D_eq_sixth_cross3D
    (M : TetrahedralMesh3D V E B) (b : B) :
    unifiedBdryNodeCoeff 3 • M.bdryNormal b =
      ((6 : ℝ)⁻¹) • cross3D (M.coord (M.bdry b 1) - M.coord (M.bdry b 0))
        (M.coord (M.bdry b 2) - M.coord (M.bdry b 0)) := by
  rw [unifiedBdryNodeCoeff_three, bdryNormal3D_eq_half_cross3D, smul_smul]; norm_num

end UnifiedDimensionCoeffs

section NodeClosureVerification

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [LinearOrder V]

/-- Edge-loop nodal closure accumulator modeling the code-verification pass over oriented edges
`u < w` ($\mathbf{a}_u \mathrel{+}= \mathbf{n}_{uw}$, $\mathbf{a}_w \mathrel{-}= \mathbf{n}_{uw}$),
evaluated at node `j : V`. -/
noncomputable def nodeClosureEdgeAccum {D : ℕ}
    (nVec : V → V → EuclideanSpace ℝ (Fin D)) (j : V) : EuclideanSpace ℝ (Fin D) :=
  ∑ u : V, ∑ w : V,
    if u < w then (if u = j then nVec u w else 0) - (if w = j then nVec u w else 0) else 0
theorem nodeClosureEdgeAccum_def {D : ℕ}
    (nVec : V → V → EuclideanSpace ℝ (Fin D)) (j : V) :
    nodeClosureEdgeAccum nVec j =
      ∑ u : V, ∑ w : V,
        if u < w then (if u = j then nVec u w else 0) - (if w = j then nVec u w else 0) else 0 :=
  by rfl

/-- For any edge-vector family `nVec` that is antisymmetric on distinct vertex pairs
(`u ≠ w → nVec w u = -nVec u w`), `nodeClosureEdgeAccum nVec j` equals the sum of `nVec j k` over
all neighbor vertices `k ∈ Finset.univ.erase j`. -/
theorem nodeClosureEdgeAccum_eq_sum_erase {D : ℕ}
    (nVec : V → V → EuclideanSpace ℝ (Fin D))
    (hanti : ∀ ⦃u w : V⦄, u ≠ w → nVec w u = -nVec u w) (j : V) :
    nodeClosureEdgeAccum nVec j = ∑ k ∈ Finset.univ.erase j, nVec j k := by
  rw [nodeClosureEdgeAccum_def]
  have hsplit : ∀ u w : V,
      (if u < w then (if u = j then nVec u w else 0) - (if w = j then nVec u w else 0) else 0) =
        (if u = j ∧ u < w then nVec u w else 0) - (if w = j ∧ u < w then nVec u w else 0) :=
    fun u w ↦ by split_ifs <;> first | rfl | exact (sub_zero _).symm | (exfalso; tauto)
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : (∑ u : V, ∑ w : V, if u = j ∧ u < w then nVec u w else 0) =
      ∑ k : V, if j < k then nVec j k else 0 := by
    rw [Finset.sum_eq_single j]
    · simp only [true_and]
    · intro u _ huj; exact Finset.sum_eq_zero fun w _ ↦ by simp [huj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have h2 : (∑ u : V, ∑ w : V, if w = j ∧ u < w then nVec u w else 0) =
      ∑ k : V, if k < j then -nVec j k else 0 := by
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k < j
      · simp only [true_and, hkj, ↓reduceIte, hanti (ne_of_gt hkj)]
      · simp only [true_and, hkj, ↓reduceIte]
    · intro w _ hwj; exact Finset.sum_eq_zero fun u _ ↦ by simp [hwj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [h1, h2, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hself : (if j < j then nVec j j else 0) + -(if j < j then -nVec j j else 0) = 0 := by simp
  rw [hself, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hkj | hjk
  · rw [ite_eq_right (not_lt_of_gt hkj), ite_eq_left hkj, neg_neg, zero_add]
  · rw [ite_eq_left hjk, ite_eq_right (not_lt_of_gt hjk), neg_zero, add_zero]

/-- **Node-closure edge-loop sum identity**: for any globally antisymmetric edge-vector family
`nVec` (`∀ u w, nVec w u = -nVec u w`), `nodeClosureEdgeAccum nVec j` equals `∑ k : V, nVec j k`. -/
theorem nodeClosureEdgeAccum_eq_sum {D : ℕ}
    (nVec : V → V → EuclideanSpace ℝ (Fin D))
    (hanti : ∀ u w : V, nVec w u = -nVec u w) (j : V) :
    nodeClosureEdgeAccum nVec j = ∑ k : V, nVec j k := by
  rw [nodeClosureEdgeAccum_eq_sum_erase nVec (fun u w _ ↦ hanti u w) j]
  have hdiag : nVec j j = 0 := by
    ext c; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v c) (hanti j j)
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hc ⊢; linarith
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hdiag, add_zero]

private lemma nodeClosureEdgeAccum_lumpedNormalEff2D_eq_sum_trad
    (M : TriangularMesh2D V E B) (j : V) :
    nodeClosureEdgeAccum M.lumpedNormalEff j = ∑ k : V, M.lumpedNormalTrad j k := by
  rw [nodeClosureEdgeAccum_eq_sum_erase M.lumpedNormalEff
    (fun u w huw ↦ M.lumpedNormalEff_rev huw) j,
    ← Finset.sum_erase_add _ (f := fun k ↦ M.lumpedNormalTrad j k) (Finset.mem_univ j),
    M.lumpedNormalTrad_self, add_zero]
  exact Finset.sum_congr rfl fun k hk ↦
    (M.lumpedNormalTrad_eq_eff (Finset.mem_erase.mp hk).1.symm).symm

private lemma nodeClosureEdgeAccum_lumpedNormalEff3D_eq_sum_trad
    (M : TetrahedralMesh3D V E B) (j : V) :
    nodeClosureEdgeAccum M.lumpedNormalEff j = ∑ k : V, M.lumpedNormalTrad j k := by
  rw [nodeClosureEdgeAccum_eq_sum_erase M.lumpedNormalEff
    (fun u w huw ↦ M.lumpedNormalEff_rev huw) j,
    ← Finset.sum_erase_add _ (f := fun k ↦ M.lumpedNormalTrad j k) (Finset.mem_univ j),
    M.lumpedNormalTrad_self, add_zero]
  exact Finset.sum_congr rfl fun k hk ↦
    (M.lumpedNormalTrad_eq_eff (Finset.mem_erase.mp hk).1.symm).symm

/-- **2D interior node-closure verification**: at every interior node `j` of a conforming 2D
triangular mesh, accumulating the dual-free `M.lumpedNormalEff` over oriented edges yields `0`. -/
theorem nodeClosureEdgeAccum_lumpedNormalEff2D_eq_zero_of_interior
    (M : TriangularMesh2D V E B) {j : V} (hint : M.IsInteriorNode j) :
    nodeClosureEdgeAccum M.lumpedNormalEff j = 0 := by
  rw [nodeClosureEdgeAccum_lumpedNormalEff2D_eq_sum_trad,
    M.sum_lumpedNormal_eq_zero_of_interior hint]

/-- **2D global boundary-closed node-closure verification**: at every node `j` (interior or
boundary) of a conforming 2D triangular mesh, adding the `unifiedBdryNodeCoeff 2` ($\frac{1}{2}$)
outward boundary-edge contribution to `nodeClosureEdgeAccum M.lumpedNormalEff j` yields `0`. -/
theorem nodeClosureEdgeAccum_lumpedNormalEff2D_add_bdry_eq_zero
    (M : TriangularMesh2D V E B) (j : V) :
    nodeClosureEdgeAccum M.lumpedNormalEff j +
      unifiedBdryNodeCoeff 2 •
        (∑ b : B, if j = M.bdry b 0 ∨ j = M.bdry b 1 then M.bdryNormal b else 0) = 0 := by
  rw [nodeClosureEdgeAccum_lumpedNormalEff2D_eq_sum_trad, unifiedBdryNodeCoeff_two,
    M.sum_lumpedNormal_add_boundary_eq_zero]

/-- **3D interior node-closure verification**: at every interior node `j` of a conforming 3D
tetrahedral mesh, accumulating the dual-free `M.lumpedNormalEff` over oriented edges yields `0`. -/
theorem nodeClosureEdgeAccum_lumpedNormalEff3D_eq_zero_of_interior
    (M : TetrahedralMesh3D V E B) {j : V} (hint : M.IsInteriorNode j) :
    nodeClosureEdgeAccum M.lumpedNormalEff j = 0 := by
  rw [nodeClosureEdgeAccum_lumpedNormalEff3D_eq_sum_trad,
    M.sum_lumpedNormal_eq_zero_of_interior hint]

/-- **3D global boundary-closed node-closure verification**: at every node `j` (interior or
boundary) of a conforming 3D tetrahedral mesh, adding the `unifiedBdryNodeCoeff 3` ($\frac{1}{3}$)
outward boundary-triangle contribution to `nodeClosureEdgeAccum M.lumpedNormalEff j` yields `0`. -/
theorem nodeClosureEdgeAccum_lumpedNormalEff3D_add_bdry_eq_zero
    (M : TetrahedralMesh3D V E B) (j : V) :
    nodeClosureEdgeAccum M.lumpedNormalEff j +
      unifiedBdryNodeCoeff 3 •
        (∑ b : B, if j ∈ M.bdryVerts b then M.bdryNormal b else 0) = 0 := by
  rw [nodeClosureEdgeAccum_lumpedNormalEff3D_eq_sum_trad, unifiedBdryNodeCoeff_three,
    M.sum_lumpedNormal_add_boundary_eq_zero]

end NodeClosureVerification

end Papers.arxiv_2502_00778
