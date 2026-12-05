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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2505_18669.OptimalRatio
public import Papers.arxiv_2505_18669.SporadicPolytopes.Icosahedron

import Papers.arxiv_2505_18669.SporadicPolytopes.Helpers

/-!
# Regular Dodecahedron in `ℝ³` and Section 6 Sun et al. (2020) Verification

Complete, axiom-free formalization under standard Lean axioms of the regular dodecahedron in
`EuclideanSpace ℝ (Fin 3)` (Tarmet, Section 5, Table 2) and the Section 6 application to
Sun et al. (2020): polar regularity from `icosahedron`, vertex inner-product dichotomy,
edge classification, edge length `2 * φ⁻¹`, parallel diameter `2 * φ = (φ + 1) * ℓ`,
unique optimal ratio `(φ + 1) / (φ + 2)`, and verification/disambiguation of the Section 6
Sun et al. (2020) ratio.

## Main declarations

- **Polytope, regularity, and edges**: `dodecahedron`, `dodecahedron_def`,
  `isPolytope_dodecahedron`, `dodecahedron_subset_closedBall`, `extremePoints_dodecahedron`,
  `isFullDimensional_dodecahedron`, `isRegularPolytope_dodecahedron`, `dodeca_inner_dichotomy`,
  `isEdge_dodecahedron_of_inner_eq`, `isEdge_dodecahedron_base`.
- **Table 2 invariants and optimal ratio**: `edgeLength_dodecahedron`,
  `deltaParallel_dodecahedron`, `deltaParallel_dodecahedron_eq_mul_edgeLength`,
  `optimalRatioFormula_dodecahedron`, `isOptimalRatio_dodecahedron`.
- **Section 6 Sun et al. (2020)**: `sun_literal_lt_optimalRatio_dodecahedron`,
  `not_noInteriorOverlap_dodecahedron_sun_literal`, `sun_intended_eq_one_sub_sun_literal`,
  `optimalRatio_dodecahedron_lt_sun_intended`, `disjoint_gcgStep_dodecahedron_sun_intended`,
  `noInteriorOverlap_dodecahedron_sun_intended`, `not_regionsTouch_dodecahedron_sun_intended`.

## Source correspondence

Corresponds to `main.tex`:
- Section 5 (Table 2, line 485): regular dodecahedron invariants
  $\delta_\parallel = (\phi + 1)\ell$ and $r_{\mathrm{opt}} = (\phi + 1)/(\phi + 2)$.
- Section 6 (line 545): Sun et al. (2020) non-overlapping ratio for the regular dodecahedron.
  See `README.md#formalization-notes` for the Section 6 ratio disambiguation note.
-/

@[expose] public section

open Set TopologicalSpace Metric
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2505_18669

private noncomputable abbrev φ : ℝ := Real.goldenRatio

private lemma phi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
private lemma phi_pos : 0 < φ := Real.goldenRatio_pos
private lemma one_lt_phi : 1 < φ := Real.one_lt_goldenRatio
private lemma phi_lt_two : φ < 2 := Real.goldenRatio_lt_two
private lemma phi_inv_eq : φ⁻¹ = φ - 1 := by
  have h := Real.inv_goldenRatio; have h2 := Real.goldenRatio_add_goldenConj; linarith
private lemma phi_inv_sq : φ⁻¹ ^ 2 = 2 - φ := by rw [phi_inv_eq]; nlinarith [phi_sq]

private lemma sqrt5_eq : √5 = 2 * φ - 1 := by
  change √5 = 2 * ((1 + √5) / 2) - 1; ring

private lemma one_lt_sqrt5 : (1 : ℝ) < √5 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt5_lt_three : √5 < 3 :=
  (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)

private lemma sqrt3_lt_phi_add_one : √3 < φ + 1 :=
  (Real.sqrt_lt' (by linarith [phi_pos])).mpr (by nlinarith [phi_sq, one_lt_phi])

/-! ### 1. Regular dodecahedron: carrier, extreme points, full-dimensionality, and regularity -/

/-- The regular dodecahedron in `EuclideanSpace ℝ (Fin 3)` as the convex hull of its 20 vertices
`dodecaVerts`. -/
noncomputable def dodecahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (dodecaVerts : Set _)

/-- Definitional unfolding of `dodecahedron`. -/
theorem dodecahedron_def : dodecahedron = convexHull ℝ (dodecaVerts : Set _) := rfl

/-- `dodecahedron` is a convex polytope. -/
theorem isPolytope_dodecahedron : Convex.IsPolytope dodecahedron := ⟨dodecaVerts, rfl⟩

/-- `dodecahedron` is contained in the closed ball around `0` of radius `√3`. -/
theorem dodecahedron_subset_closedBall :
    dodecahedron ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) √3 :=
  convexHull_min
    (fun u hu ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, norm_mem_dodecaVerts (Finset.mem_coe.mp hu)])
    (convex_closedBall 0 √3)

/-- The extreme points of `dodecahedron` are precisely `dodecaVerts`. -/
theorem extremePoints_dodecahedron : dodecahedron.extremePoints ℝ = (dodecaVerts : Set _) :=
  spExtremePoints_convexHull_of_norm_eq (Real.sqrt_pos.mpr (by norm_num))
    fun _ ↦ norm_mem_dodecaVerts

private lemma zero_mem_dodecahedron : (0 : EuclideanSpace ℝ (Fin 3)) ∈ dodecahedron :=
  spZero_mem_convexHull_of_neg_mem
    ⟨spVec3 1 1 1, mem_dodecaVerts_iff.mpr (Or.inl ⟨true, true, true, rfl⟩)⟩
    fun _ ↦ dodecaVerts_neg

private lemma basis_mem_dodecahedron (i : Fin 3) :
    (1 : ℝ) • EuclideanSpace.single i 1 ∈ dodecahedron := by
  have hmid (b₀ b₁ b₂ c₀ c₁ c₂ : Bool)
      (h : (1 : ℝ) • EuclideanSpace.single i 1 =
        (1 / 2 : ℝ) • spVec3 (spSgn b₀) (spSgn b₁) (spSgn b₂) +
          (1 / 2 : ℝ) • spVec3 (spSgn c₀) (spSgn c₁) (spSgn c₂)) :
      (1 : ℝ) • EuclideanSpace.single i 1 ∈ dodecahedron :=
    h ▸ (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (mem_dodecaVerts_iff.mpr (Or.inl ⟨b₀, b₁, b₂, rfl⟩)))
      (subset_convexHull ℝ _ (mem_dodecaVerts_iff.mpr (Or.inl ⟨c₀, c₁, c₂, rfl⟩)))
      (by norm_num) (by norm_num) (by norm_num)
  fin_cases i
  · exact hmid true true true true false false (by ext j; fin_cases j <;> simp; norm_num)
  · exact hmid true true true false true false (by ext j; fin_cases j <;> simp; norm_num)
  · exact hmid true true true false false true (by ext j; fin_cases j <;> simp; norm_num)

/-- `dodecahedron` is full-dimensional in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFullDimensional_dodecahedron : Convex.IsFullDimensional dodecahedron :=
  spIsFullDimensional_of_basis_mem zero_mem_dodecahedron one_ne_zero basis_mem_dodecahedron

/-- The regular dodecahedron is a regular polytope (`Convex.IsRegularPolytope dodecahedron`),
obtained via polar duality from the regular icosahedron. -/
theorem isRegularPolytope_dodecahedron : Convex.IsRegularPolytope dodecahedron := by
  rw [dodecahedron_def, icosahedron_polar_dodecaVerts.2]
  exact spIsRegularPolytope_smul_of_pos (by linarith [phi_pos])
    (Convex.polarDual_isRegularPolytope_and_bidual_combinatoriallyEquivalent icosahedron
      isRegularPolytope_icosahedron isFullDimensional_icosahedron
      hasCentroidAtOrigin_icosahedron).1

/-! ### 2. Vertex inner-product dichotomy, triangle-freeness, and edges -/

private lemma cycle3_symm_mem_dodecaVerts {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ dodecaVerts) : spCoordPerm spCycle3.symm u ∈ dodecaVerts := by
  have h2 : spCoordPerm spCycle3.symm u = spCoordPerm spCycle3 (spCoordPerm spCycle3 u) := by
    ext i; fin_cases i <;> rfl
  rw [h2]
  exact cycle3_mem_dodecaVerts (cycle3_mem_dodecaVerts hu)

private lemma dodeca_symm_to_base {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ dodecaVerts) :
    ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ w ∈ dodecaVerts, g w ∈ dodecaVerts) ∧
        (g u = spVec3 1 1 1 ∨ g u = dodecaTypeB 0 true true) := by
  rcases mem_dodecaVerts_iff.mp hu with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
  · refine ⟨spSignFlip ![b₀, b₁, b₂], fun _ ↦ signFlip_mem_dodecaVerts _, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [spSgn_mul_spSgn]
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · refine ⟨spSignFlip ![true, b₁, b₂], fun _ ↦ signFlip_mem_dodecaVerts _, Or.inr ?_⟩
      ext i; fin_cases i <;> simp [dodecaTypeB_zero, ← mul_assoc, spSgn_mul_spSgn]
    · refine ⟨(spCoordPerm spCycle3).trans (spSignFlip ![true, b₁, b₂]),
        fun _ hw ↦ signFlip_mem_dodecaVerts _ (cycle3_mem_dodecaVerts hw), Or.inr ?_⟩
      ext i; fin_cases i <;> simp [dodecaTypeB_one, dodecaTypeB_zero, ← mul_assoc, spSgn_mul_spSgn]
    · refine ⟨(spCoordPerm spCycle3.symm).trans (spSignFlip ![true, b₁, b₂]),
        fun _ hw ↦ signFlip_mem_dodecaVerts _ (cycle3_symm_mem_dodecaVerts hw), Or.inr ?_⟩
      ext i; fin_cases i <;> simp [dodecaTypeB_two, dodecaTypeB_zero, ← mul_assoc, spSgn_mul_spSgn]

private lemma dodeca_inner_dichotomy_base_cube {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ dodecaVerts) (hne : spVec3 1 1 1 ≠ v) :
    ⟪spVec3 1 1 1, v⟫ = 2 * φ - 1 ∨ ⟪spVec3 1 1 1, v⟫ ≤ 1 := by
  rcases mem_dodecaVerts_iff.mp hv with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
  · rw [spE3Inner]
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at hne ⊢; norm_num
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      · rw [spE3Inner]
        cases b₁ <;> cases b₂ <;>
          simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_0, spVec3_1,
            spVec3_2, spSgn_true, spSgn_false, one_mul, neg_mul, mul_zero, add_zero, zero_add,
            phi_inv_eq] <;>
          first | (left; linarith) | (right; linarith [phi_pos])

private lemma dodeca_inner_dichotomy_base_typeB {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ dodecaVerts) (hne : dodecaTypeB 0 true true ≠ v) :
    ⟪dodecaTypeB 0 true true, v⟫ = 2 * φ - 1 ∨ ⟪dodecaTypeB 0 true true, v⟫ ≤ 1 := by
  have hmul : φ⁻¹ * φ = 1 := inv_mul_cancel₀ phi_pos.ne'
  have hmul' : φ * φ⁻¹ = 1 := mul_inv_cancel₀ phi_pos.ne'
  have hinv2 : φ⁻¹ * φ⁻¹ = 2 - φ := by rw [← sq, phi_inv_sq]
  have hphi2 : φ * φ = φ + 1 := by rw [← sq, phi_sq]
  rcases mem_dodecaVerts_iff.mp hv with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
  · rw [spE3Inner]
    cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
        one_mul, mul_one, mul_neg, zero_add, phi_inv_eq] <;>
      first | (left; linarith) | (right; linarith [phi_pos])
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · cases b₁ <;> cases b₂
      · rw [spE3Inner]
        simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
          one_mul, neg_mul, mul_neg, zero_mul, zero_add, hinv2, hphi2]
        right; linarith
      · rw [spE3Inner]
        simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
          one_mul, neg_mul, mul_neg, zero_mul, zero_add, hinv2, hphi2]
        left; linarith
      · rw [spE3Inner]
        simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
          one_mul, neg_mul, mul_neg, zero_mul, zero_add, hinv2, hphi2]
        right; linarith [phi_pos]
      · exact absurd rfl hne
    · rw [spE3Inner]
      cases b₁ <;> cases b₂ <;>
        simp only [dodecaTypeB_zero, dodecaTypeB_one, spVec3_0, spVec3_1, spVec3_2,
          spSgn_true, spSgn_false, one_mul, neg_mul, mul_neg, zero_mul, mul_zero, zero_add,
          add_zero, hmul'] <;>
        right <;> norm_num
    · rw [spE3Inner]
      cases b₁ <;> cases b₂ <;>
        simp only [dodecaTypeB_zero, dodecaTypeB_two, spVec3_0, spVec3_1, spVec3_2,
          spSgn_true, spSgn_false, one_mul, neg_mul, mul_neg, zero_mul, mul_zero, zero_add,
          add_zero, hmul] <;>
        right <;> norm_num

/-- Inner-product dichotomy for distinct vertices of `dodecahedron`: either `⟪u, v⟫ = 2 * φ - 1`
(adjacent vertices forming an edge) or `⟪u, v⟫ ≤ 1` (non-adjacent vertices). -/
theorem dodeca_inner_dichotomy {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ dodecaVerts) (hv : v ∈ dodecaVerts) (huv : u ≠ v) :
    ⟪u, v⟫ = 2 * Real.goldenRatio - 1 ∨ ⟪u, v⟫ ≤ 1 := by
  obtain ⟨g, hgV, hgu⟩ := dodeca_symm_to_base hu
  have hgv : g v ∈ dodecaVerts := hgV v hv
  have hgne : g u ≠ g v := g.injective.ne huv
  rw [← g.inner_map_map u v]
  rcases hgu with hcu | htb
  · rw [hcu] at hgne ⊢; exact dodeca_inner_dichotomy_base_cube hgv hgne
  · rw [htb] at hgne ⊢; exact dodeca_inner_dichotomy_base_typeB hgv hgne

private lemma inner_base_cube_eq_iff {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ dodecaVerts) :
    ⟪spVec3 1 1 1, v⟫ = 2 * φ - 1 ↔
      v = dodecaTypeB 0 true true ∨ v = dodecaTypeB 1 true true ∨
        v = dodecaTypeB 2 true true := by
  constructor
  · intro h
    rcases mem_dodecaVerts_iff.mp hv with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
    · rw [spE3Inner] at h
      cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at h <;> linarith [one_lt_phi, phi_lt_two]
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        · rw [spE3Inner] at h
          cases b₁ <;> cases b₂ <;>
            simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_0, spVec3_1,
              spVec3_2, spSgn_true, spSgn_false, one_mul, neg_mul, mul_zero, add_zero, zero_add,
              phi_inv_eq] at h <;>
            first | (left; rfl) | (right; left; rfl) | (right; right; rfl) |
              linarith [one_lt_phi, phi_pos]
  · rintro (rfl | rfl | rfl) <;>
      · rw [spE3Inner]
        simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_0, spVec3_1,
          spVec3_2, spSgn_true, one_mul, mul_zero, zero_add, add_zero, phi_inv_eq]
        ring

private lemma inner_base_typeB_eq_iff {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ dodecaVerts) :
    ⟪dodecaTypeB 0 true true, v⟫ = 2 * φ - 1 ↔
      v = spVec3 1 1 1 ∨ v = spVec3 (-1) 1 1 ∨ v = dodecaTypeB 0 false true := by
  have hmul : φ⁻¹ * φ = 1 := inv_mul_cancel₀ phi_pos.ne'
  have hmul' : φ * φ⁻¹ = 1 := mul_inv_cancel₀ phi_pos.ne'
  have hinv2 : φ⁻¹ * φ⁻¹ = 2 - φ := by rw [← sq, phi_inv_sq]
  have hphi2 : φ * φ = φ + 1 := by rw [← sq, phi_sq]
  constructor
  · intro h
    rcases mem_dodecaVerts_iff.mp hv with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
    · rw [spE3Inner] at h
      cases b₀ <;> cases b₁ <;> cases b₂ <;>
        simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
          one_mul, mul_one, mul_neg, zero_add, phi_inv_eq] at h <;>
        first | (left; rfl) | (right; left; rfl) | linarith [one_lt_phi, phi_pos]
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [spE3Inner] at h
        cases b₁ <;> cases b₂ <;>
          simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
            one_mul, neg_mul, mul_neg, zero_mul, zero_add, hinv2, hphi2] at h <;>
          first | (right; right; rfl) | linarith [one_lt_phi, phi_lt_two, phi_pos]
      · rw [spE3Inner] at h
        cases b₁ <;> cases b₂ <;>
          simp only [dodecaTypeB_zero, dodecaTypeB_one, spVec3_0, spVec3_1, spVec3_2,
            spSgn_true, spSgn_false, one_mul, neg_mul, mul_neg, zero_mul, mul_zero, zero_add,
            add_zero, hmul'] at h <;> linarith [one_lt_phi]
      · rw [spE3Inner] at h
        cases b₁ <;> cases b₂ <;>
          simp only [dodecaTypeB_zero, dodecaTypeB_two, spVec3_0, spVec3_1, spVec3_2,
            spSgn_true, spSgn_false, one_mul, neg_mul, mul_neg, zero_mul, mul_zero, zero_add,
            add_zero, hmul] at h <;> linarith [one_lt_phi]
  · rintro (rfl | rfl | rfl)
    · rw [spE3Inner]
      simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true,
        one_mul, mul_one, zero_add, phi_inv_eq]
      ring
    · rw [spE3Inner]
      simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true,
        one_mul, mul_one, zero_mul, zero_add, phi_inv_eq]
      ring
    · rw [spE3Inner]
      simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
        one_mul, mul_neg, neg_mul, hinv2, hphi2]
      ring

private lemma dodeca_no_triangle {u v w : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ dodecaVerts) (hv : v ∈ dodecaVerts) (hw : w ∈ dodecaVerts)
    (huv : ⟪u, v⟫ = 2 * φ - 1) (huw : ⟪u, w⟫ = 2 * φ - 1) (hvw : ⟪v, w⟫ = 2 * φ - 1) :
    False := by
  obtain ⟨g, hgV, hgu⟩ := dodeca_symm_to_base hu
  have hgv := hgV v hv
  have hgw := hgV w hw
  have hgv' : ⟪g u, g v⟫ = 2 * φ - 1 := by rw [g.inner_map_map]; exact huv
  have hgw' : ⟪g u, g w⟫ = 2 * φ - 1 := by rw [g.inner_map_map]; exact huw
  have hvw' : ⟪g v, g w⟫ = 2 * φ - 1 := by rw [g.inner_map_map]; exact hvw
  have hmul : φ⁻¹ * φ = 1 := inv_mul_cancel₀ phi_pos.ne'
  have hmul' : φ * φ⁻¹ = 1 := mul_inv_cancel₀ phi_pos.ne'
  have hinv2 : φ⁻¹ * φ⁻¹ = 2 - φ := by rw [← sq, phi_inv_sq]
  have hphi2 : φ * φ = φ + 1 := by rw [← sq, phi_sq]
  rcases hgu with hcu | htb
  · rw [hcu] at hgv' hgw'
    rcases (inner_base_cube_eq_iff hgv).mp hgv' with hv0 | hv0 | hv0 <;>
      rcases (inner_base_cube_eq_iff hgw).mp hgw' with hw0 | hw0 | hw0 <;>
      · rw [hv0, hw0] at hvw'
        rw [spE3Inner] at hvw'
        simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_0, spVec3_1,
          spVec3_2, spSgn_true, one_mul, mul_zero, zero_mul, zero_add, add_zero,
          hinv2, hphi2, hmul, hmul'] at hvw'
        linarith [one_lt_phi, phi_lt_two]
  · rw [htb] at hgv' hgw'
    rcases (inner_base_typeB_eq_iff hgv).mp hgv' with hv0 | hv0 | hv0 <;>
      rcases (inner_base_typeB_eq_iff hgw).mp hgw' with hw0 | hw0 | hw0 <;>
      · rw [hv0, hw0] at hvw'
        rw [spE3Inner] at hvw'
        simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false,
          one_mul, mul_one, neg_mul, mul_neg, zero_mul, zero_add,
          phi_inv_eq, hphi2] at hvw'
        linarith [one_lt_phi, phi_lt_two]

/-- Two distinct vertices of `dodecaVerts` with inner product `2 * Real.goldenRatio - 1` span an
edge of `dodecahedron`. -/
theorem isEdge_dodecahedron_of_inner_eq {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ dodecaVerts) (hv : v ∈ dodecaVerts) (huv : u ≠ v)
    (hinner : ⟪u, v⟫ = 2 * Real.goldenRatio - 1) :
    Convex.IsEdge dodecahedron (segment ℝ u v) := by
  refine spIsEdge_of_tight_two dodecahedron_def hu hv huv (innerSL ℝ (u + v)) (2 * φ + 2) ?_ ?_ ?_
  · simp only [innerSL_apply_apply, inner_add_left, real_inner_self_eq_norm_sq,
      norm_mem_dodecaVerts hu]
    rw [Real.sq_sqrt (by norm_num), real_inner_comm, hinner]; ring
  · simp only [innerSL_apply_apply, inner_add_left, real_inner_self_eq_norm_sq,
      norm_mem_dodecaVerts hv]
    rw [Real.sq_sqrt (by norm_num), hinner]; ring
  · intro w hw hwu hwv
    simp only [innerSL_apply_apply, inner_add_left]
    rcases dodeca_inner_dichotomy hu hw hwu.symm with huw | huw <;>
      rcases dodeca_inner_dichotomy hv hw hwv.symm with hvw | hvw
    · exact False.elim (dodeca_no_triangle hu hv hw hinner huw hvw)
    · linarith [phi_pos]
    · linarith [phi_pos]
    · linarith [phi_pos]

/-- The segment joining `(0, -φ⁻¹, φ)` and `(0, φ⁻¹, φ)` (along the second coordinate axis) is
an edge of `dodecahedron`. -/
theorem isEdge_dodecahedron_base :
    Convex.IsEdge dodecahedron
      (segment ℝ (dodecaTypeB 0 false true) (dodecaTypeB 0 true true)) := by
  refine isEdge_dodecahedron_of_inner_eq
    (mem_dodecaVerts_iff.mpr (Or.inr ⟨0, false, true, rfl⟩))
    (mem_dodecaVerts_iff.mpr (Or.inr ⟨0, true, true, rfl⟩))
    (fun h ↦ by
      have h1 := congrArg (· 1) h
      simp only [dodecaTypeB_zero, spVec3_1, spSgn_false, spSgn_true, one_mul, neg_one_mul] at h1
      linarith [inv_pos.mpr phi_pos])
    ?_
  rw [spE3Inner]
  simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, spSgn_false, spSgn_true,
    one_mul, neg_mul, ← sq, phi_inv_sq, phi_sq]
  ring

/-! ### 3. Table 2 invariants and optimal ratio -/

/-- The edge length of the regular dodecahedron is `2 * Real.goldenRatio⁻¹`. -/
theorem edgeLength_dodecahedron : edgeLength dodecahedron = 2 * Real.goldenRatio⁻¹ := by
  let u := dodecaTypeB 0 false true
  let v := dodecaTypeB 0 true true
  have hu : u ∈ dodecahedron.extremePoints ℝ := by
    rw [extremePoints_dodecahedron]; exact mem_dodecaVerts_iff.mpr (Or.inr ⟨0, false, true, rfl⟩)
  have hv : v ∈ dodecahedron.extremePoints ℝ := by
    rw [extremePoints_dodecahedron]; exact mem_dodecaVerts_iff.mpr (Or.inr ⟨0, true, true, rfl⟩)
  have hdist : dist u v = 2 * φ⁻¹ := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity [phi_pos]), spE3NormSq]
    simp [u, v, dodecaTypeB_zero]; ring
  rw [← hdist]
  exact (dist_eq_edgeLength_of_isRegularPolytope isRegularPolytope_dodecahedron
    isFullDimensional_dodecahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    hu hv isEdge_dodecahedron_base).symm

/-- The parallel diameter of the regular dodecahedron is `2 * Real.goldenRatio`. -/
theorem deltaParallel_dodecahedron : deltaParallel dodecahedron = 2 * Real.goldenRatio := by
  let u := dodecaTypeB 0 false true
  let v := dodecaTypeB 0 true true
  have hu : u ∈ dodecahedron.extremePoints ℝ := by
    rw [extremePoints_dodecahedron]; exact mem_dodecaVerts_iff.mpr (Or.inr ⟨0, false, true, rfl⟩)
  have hv : v ∈ dodecahedron.extremePoints ℝ := by
    rw [extremePoints_dodecahedron]; exact mem_dodecaVerts_iff.mpr (Or.inr ⟨0, true, true, rfl⟩)
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope isRegularPolytope_dodecahedron
    isFullDimensional_dodecahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    hu hv isEdge_dodecahedron_base,
    directionalWidth_eq_extremePoints isPolytope_dodecahedron,
    extremePoints_dodecahedron, directionalWidth_def]
  have hvu : v - u = spVec3 0 (2 * φ⁻¹) 0 := by
    ext i; fin_cases i <;> simp [u, v, dodecaTypeB_zero]; ring
  have hnorm : ‖v - u‖ = 2 * φ⁻¹ := by
    rw [hvu, ← sq_eq_sq₀ (norm_nonneg _) (by positivity [phi_pos]), spE3NormSq]; simp
  have h2inv_ne : (2 * φ⁻¹ : ℝ) ≠ 0 := by positivity [phi_pos]
  have hdir : ‖v - u‖⁻¹ • (v - u) = spVec3 0 1 0 := by
    rw [hnorm, hvu]
    ext i; fin_cases i
    · simp
    · simp only [PiLp.smul_apply, smul_eq_mul, spVec3_fin1]
      exact inv_mul_cancel₀ h2inv_ne
    · simp
  rw [hdir]
  have hinv_le : φ⁻¹ ≤ φ := by linarith [phi_inv_eq]
  have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr phi_pos
  have hsup : sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, spVec3 0 1 0⟫) '' dodecaVerts) =
      φ := by
    have hmem : dodecaTypeB 2 true true ∈ dodecaVerts :=
      mem_dodecaVerts_iff.mpr (Or.inr ⟨2, true, true, rfl⟩)
    have hval : ⟪dodecaTypeB 2 true true, spVec3 0 1 0⟫ = φ := by
      simp [spE3Inner, dodecaTypeB_two]
    refine le_antisymm (csSup_le ⟨φ, dodecaTypeB 2 true true, hmem, hval⟩ ?_)
      (le_csSup ((dodecaVerts.finite_toSet.image _).bddAbove) ⟨dodecaTypeB 2 true true, hmem, hval⟩)
    rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [spE3Inner]
    simp only [spVec3_0, spVec3_1, spVec3_2, mul_zero, mul_one, zero_add, add_zero]
    rcases mem_dodecaVerts_iff.mp hw with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
    · cases b₁ <;> simp <;> linarith [one_lt_phi]
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;> cases b₁ <;> cases b₂ <;>
        simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_1,
          spSgn_true, spSgn_false, one_mul, neg_one_mul] <;>
        linarith [phi_pos, hinv_pos, hinv_le]
  have hinf : sInf ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, spVec3 0 1 0⟫) '' dodecaVerts) =
      -φ := by
    have hmem : dodecaTypeB 2 true false ∈ dodecaVerts :=
      mem_dodecaVerts_iff.mpr (Or.inr ⟨2, true, false, rfl⟩)
    have hval : ⟪dodecaTypeB 2 true false, spVec3 0 1 0⟫ = -φ := by
      simp [spE3Inner, dodecaTypeB_two]
    refine le_antisymm
      (csInf_le ((dodecaVerts.finite_toSet.image _).bddBelow)
        ⟨dodecaTypeB 2 true false, hmem, hval⟩)
      (le_csInf ⟨-φ, dodecaTypeB 2 true false, hmem, hval⟩ ?_)
    rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [spE3Inner]
    simp only [spVec3_0, spVec3_1, spVec3_2, mul_zero, mul_one, zero_add, add_zero]
    rcases mem_dodecaVerts_iff.mp hw with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
    · cases b₁ <;> simp <;> linarith [one_lt_phi]
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;> cases b₁ <;> cases b₂ <;>
        simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_1,
          spSgn_true, spSgn_false, one_mul, neg_one_mul] <;>
        linarith [phi_pos, hinv_pos, hinv_le]
  rw [hsup, hinf]; ring

/-- Relation `deltaParallel dodecahedron = (Real.goldenRatio + 1) * edgeLength dodecahedron`
from Table 2. -/
theorem deltaParallel_dodecahedron_eq_mul_edgeLength :
    deltaParallel dodecahedron = (Real.goldenRatio + 1) * edgeLength dodecahedron := by
  rw [deltaParallel_dodecahedron, edgeLength_dodecahedron, ← phi_sq]
  field_simp [phi_pos.ne']

/-- The optimal ratio formula for `dodecahedron` equals
`(Real.goldenRatio + 1) / (Real.goldenRatio + 2)`. -/
theorem optimalRatioFormula_dodecahedron :
    optimalRatioFormula dodecahedron = (Real.goldenRatio + 1) / (Real.goldenRatio + 2) := by
  rw [optimalRatioFormula_def, deltaParallel_dodecahedron_eq_mul_edgeLength,
    edgeLength_dodecahedron]
  have h2inv_ne : (2 * φ⁻¹ : ℝ) ≠ 0 := by positivity [phi_pos]
  calc (φ + 1) * (2 * φ⁻¹) / ((φ + 1) * (2 * φ⁻¹) + 2 * φ⁻¹)
      = ((φ + 1) * (2 * φ⁻¹)) / ((φ + 2) * (2 * φ⁻¹)) := by ring_nf
    _ = (φ + 1) / (φ + 2) := mul_div_mul_right _ _ h2inv_ne

/-- Table 2 verification for the regular dodecahedron:
`deltaParallel dodecahedron = (φ + 1) * edgeLength dodecahedron`,
`optimalRatioFormula dodecahedron = (φ + 1) / (φ + 2)`,
`IsOptimalRatio dodecahedron ((φ + 1) / (φ + 2))`, and `(φ + 1) / (φ + 2)` is the unique
optimal GCG ratio of `dodecahedron`. -/
theorem isOptimalRatio_dodecahedron :
    deltaParallel dodecahedron = (Real.goldenRatio + 1) * edgeLength dodecahedron ∧
      optimalRatioFormula dodecahedron = (Real.goldenRatio + 1) / (Real.goldenRatio + 2) ∧
      IsOptimalRatio dodecahedron ((Real.goldenRatio + 1) / (Real.goldenRatio + 2)) ∧
      ∀ r : ℝ, IsOptimalRatio dodecahedron r ↔
        r = (Real.goldenRatio + 1) / (Real.goldenRatio + 2) := by
  have hsep : ∀ u ∈ dodecahedron.extremePoints ℝ, ∀ v ∈ dodecahedron.extremePoints ℝ,
      u ≠ v → ¬ Convex.IsEdge dodecahedron (segment ℝ u v) →
      2 * √3 ≤ (deltaParallel dodecahedron / edgeLength dodecahedron) * dist u v := by
    intro u hu v hv huv hnot
    rw [extremePoints_dodecahedron] at hu hv
    have hle : ⟪u, v⟫ ≤ 1 := (dodeca_inner_dichotomy hu hv huv).resolve_left fun heq ↦
      hnot (isEdge_dodecahedron_of_inner_eq hu hv huv heq)
    have hdist_sq : (2 : ℝ) ^ 2 ≤ dist u v ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_mem_dodecaVerts hu, norm_mem_dodecaVerts hv,
        Real.sq_sqrt (by norm_num)]
      linarith
    have hdist : 2 ≤ dist u v := (sq_le_sq₀ (by norm_num) dist_nonneg).mp hdist_sq
    have hratio : deltaParallel dodecahedron / edgeLength dodecahedron = φ + 1 := by
      rw [deltaParallel_dodecahedron_eq_mul_edgeLength, edgeLength_dodecahedron]
      exact mul_div_cancel_right₀ _ (by positivity [phi_pos])
    rw [hratio]
    calc 2 * √3 ≤ 2 * (φ + 1) := by linarith [sqrt3_lt_phi_add_one]
      _ = (φ + 1) * 2 := by ring
      _ ≤ (φ + 1) * dist u v := mul_le_mul_of_nonneg_left hdist (by linarith [phi_pos])
  have hopt := isOptimalRatio_optimalRatioFormula_of_ball_separation isRegularPolytope_dodecahedron
    isFullDimensional_dodecahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    dodecahedron_subset_closedBall hsep
  have hiff := isOptimalRatio_iff_eq_of_ball_separation isRegularPolytope_dodecahedron
    isFullDimensional_dodecahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    dodecahedron_subset_closedBall hsep
  rw [optimalRatioFormula_dodecahedron] at hopt hiff
  exact ⟨deltaParallel_dodecahedron_eq_mul_edgeLength, optimalRatioFormula_dodecahedron,
    hopt, hiff⟩

/-! ### 4. Section 6 Sun et al. (2020) verification and source discrepancy -/

/-- Section 6, Sun et al. (2020): the ratio `(√5 - 1) / (√5 + 2√3 - 1)` literally written in
the source text lies strictly below the optimal ratio `(φ + 1) / (φ + 2)` (in fact below
`1 / 2`). -/
theorem sun_literal_lt_optimalRatio_dodecahedron :
    (Real.sqrt 5 - 1) / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1) <
      (Real.goldenRatio + 1) / (Real.goldenRatio + 2) := by
  have hsqrt3_gt : (3 : ℝ) < 2 * √3 :=
    (sq_lt_sq₀ (by norm_num) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hden : 0 < √5 + 2 * √3 - 1 := by linarith [one_lt_sqrt5, hsqrt3_gt]
  have h1 : (√5 - 1) / (√5 + 2 * √3 - 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]
    linarith [sqrt5_lt_three, hsqrt3_gt]
  have h2 : (1 / 2 : ℝ) < (φ + 1) / (φ + 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith [phi_pos])]
    linarith [phi_pos]
  exact h1.trans h2

/-- Section 6, Sun et al. (2020): playing the GCG on `dodecahedron` with the literally written
ratio `(√5 - 1) / (√5 + 2√3 - 1)` causes scaled copies to have overlapping interiors
(`¬ NoInteriorOverlap`). -/
theorem not_noInteriorOverlap_dodecahedron_sun_literal :
    ¬ NoInteriorOverlap dodecahedron
      ((Real.sqrt 5 - 1) / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1)) := by
  intro hno
  have hsqrt3_gt : (3 : ℝ) < 2 * √3 :=
    (sq_lt_sq₀ (by norm_num) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hden : 0 < √5 + 2 * √3 - 1 := by linarith [one_lt_sqrt5, hsqrt3_gt]
  have hr_pos : 0 < (√5 - 1) / (√5 + 2 * √3 - 1) := div_pos (by linarith [one_lt_sqrt5]) hden
  have hopt_lt : (φ + 1) / (φ + 2) < 1 := by
    rw [div_lt_one (by linarith [phi_pos])]; norm_num
  have hr_lt1 : (√5 - 1) / (√5 + 2 * √3 - 1) < 1 :=
    sun_literal_lt_optimalRatio_dodecahedron.trans hopt_lt
  have hle := (adjacentNoInteriorOverlap_iff_ge isRegularPolytope_dodecahedron
    isFullDimensional_dodecahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    ⟨hr_pos, hr_lt1⟩).mp hno.adjacent
  rw [optimalRatioFormula_dodecahedron] at hle
  linarith [sun_literal_lt_optimalRatio_dodecahedron]

/-- Algebraic complement identity linking the intended Sun et al. (2020) ratio (`≈ 0.7370`) to
the literal expression in the source (`≈ 0.2630`). -/
theorem sun_intended_eq_one_sub_sun_literal :
    2 * Real.sqrt 3 / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1) =
      1 - (Real.sqrt 5 - 1) / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1) := by
  have hden : √5 + 2 * √3 - 1 ≠ 0 := by
    have : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
    have : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith [one_lt_sqrt5]
  field_simp [hden]; ring

/-- Section 6, Sun et al. (2020): the optimal ratio `(φ + 1) / (φ + 2)` lies strictly below the
intended Sun et al. (2020) ratio `2√3 / (√5 + 2√3 - 1)`. -/
theorem optimalRatio_dodecahedron_lt_sun_intended :
    (Real.goldenRatio + 1) / (Real.goldenRatio + 2) <
      2 * Real.sqrt 3 / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1) := by
  have hsqrt3_gt : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < √5 + 2 * √3 - 1 := by linarith [one_lt_sqrt5, hsqrt3_gt]
  rw [div_lt_div_iff₀ (by linarith [phi_pos]) hden]
  have hprod : (φ + 1) * (√5 - 1) = √5 + 1 := by
    rw [sqrt5_eq]
    linear_combination 2 * phi_sq
  have hlt : √5 + 1 < 2 * √3 := by
    refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [sqrt5_lt_three]
  nlinarith

/-- Section 6, Sun et al. (2020): at the intended ratio `r = 2√3 / (√5 + 2√3 - 1)`, all
distinct vertex-scaled copies of `dodecahedron` are pairwise disjoint. -/
theorem disjoint_gcgStep_dodecahedron_sun_intended {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ dodecahedron.extremePoints ℝ) (hv : v ∈ dodecahedron.extremePoints ℝ)
    (huv : u ≠ v) :
    Disjoint
      (gcgStep (2 * Real.sqrt 3 / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1)) u '' dodecahedron)
      (gcgStep (2 * Real.sqrt 3 / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1)) v '' dodecahedron) := by
  let r : ℝ := 2 * √3 / (√5 + 2 * √3 - 1)
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < √5 + 2 * √3 - 1 := by linarith [one_lt_sqrt5, hsqrt3_pos]
  have hr_pos : 0 < r := div_pos (by positivity) hden_pos
  have h1r_eq : 1 - r = (√5 - 1) / (√5 + 2 * √3 - 1) := by
    dsimp [r]; field_simp [hden_pos.ne']; ring
  have hr_lt1 : r < 1 := sub_pos.mp (h1r_eq ▸ div_pos (by linarith [one_lt_sqrt5]) hden_pos)
  have hr_gt_opt : optimalRatioFormula dodecahedron < r := by
    rw [optimalRatioFormula_dodecahedron]; exact optimalRatio_dodecahedron_lt_sun_intended
  by_cases hedge : Convex.IsEdge dodecahedron (segment ℝ u v)
  · exact disjoint_gcgStep_of_isEdge_gt isRegularPolytope_dodecahedron
      isFullDimensional_dodecahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
      hu hv hedge ⟨hr_gt_opt, hr_lt1⟩
  · refine disjoint_gcgStep_of_subset_closedBall_of_lt dodecahedron_subset_closedBall
      ⟨hr_pos, hr_lt1⟩ ?_
    rw [extremePoints_dodecahedron] at hu hv
    have hle : ⟪u, v⟫ ≤ 1 := (dodeca_inner_dichotomy hu hv huv).resolve_left fun heq ↦
      hedge (isEdge_dodecahedron_of_inner_eq hu hv huv heq)
    have hdist_sq : (2 : ℝ) ^ 2 ≤ dist u v ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_mem_dodecaVerts hu, norm_mem_dodecaVerts hv,
        Real.sq_sqrt (by norm_num)]
      linarith
    have hdist : 2 ≤ dist u v := (sq_le_sq₀ (by norm_num) dist_nonneg).mp hdist_sq
    have hlhs : (1 - r) * (2 * √3) = r * (√5 - 1) := by
      rw [h1r_eq]; dsimp [r]; ring
    have hlt2 : r * (√5 - 1) < r * 2 :=
      mul_lt_mul_of_pos_left (by linarith [sqrt5_lt_three]) hr_pos
    have hle_dist : r * 2 ≤ r * dist u v := mul_le_mul_of_nonneg_left hdist hr_pos.le
    linarith

/-- Section 6, Sun et al. (2020): the intended ratio satisfies `NoInteriorOverlap` on
`dodecahedron`. -/
theorem noInteriorOverlap_dodecahedron_sun_intended :
    NoInteriorOverlap dodecahedron (2 * Real.sqrt 3 / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1)) := by
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < √5 + 2 * √3 - 1 := by linarith [one_lt_sqrt5, hsqrt3_pos]
  have hr_ne1 : 2 * √3 / (√5 + 2 * √3 - 1) ≠ 1 := fun h ↦ by
    have h1 : 2 * √3 = √5 + 2 * √3 - 1 := (div_eq_one_iff_eq hden_pos.ne').mp h
    linarith [one_lt_sqrt5]
  rw [noInteriorOverlap_iff_interior isFullDimensional_dodecahedron hr_ne1]
  intro u hu v hv huv
  exact (disjoint_gcgStep_dodecahedron_sun_intended hu hv huv).mono
    interior_subset interior_subset

/-- Section 6, Sun et al. (2020): at the intended ratio, scaled copies of `dodecahedron` fail to
touch (`¬ RegionsTouch`). -/
theorem not_regionsTouch_dodecahedron_sun_intended :
    ¬ RegionsTouch dodecahedron (2 * Real.sqrt 3 / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1)) := by
  rw [regionsTouch_iff]
  rintro ⟨u, hu, v, hv, huv, hinter⟩
  exact Set.not_disjoint_iff_nonempty_inter.mpr hinter
    (disjoint_gcgStep_dodecahedron_sun_intended hu hv huv)

end Papers.arxiv_2505_18669
