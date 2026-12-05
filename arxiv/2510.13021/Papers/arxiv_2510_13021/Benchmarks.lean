module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13021.PrimalDual
public import Papers.arxiv_2510_13021.StressReconstructionWellPosedness

/-!
# End-to-End Stress Reconstruction Pipeline, Verification Benchmarks, and Discussion

This module formalizes in Lean with standard axioms the end-to-end packing-to-stress computation
pipeline, constant symmetric stress consistency benchmarks, homogeneous compression force-chain
non-uniqueness, and brick-wall shear torque asymmetry from Sections 3.1, 4.3–4.5, and 5 of
Frédéric Marazzato and Shankar Venkataramani, *Computation of stresses in jammed packings modeled
with Tresca friction* (`arXiv:2510.13021`):

1. **End-to-end jammed packing stress reconstruction**: normal/midpoint bridges, cell boundary
   traction assembly `PolygonalPackingMesh.cellBoundaryTraction`, cellwise force equilibrium, and
   end-to-end existence, complementarity, and cellwise $\mathbb{RT}_0 \times \mathbb{P}^0$
   well-posedness (`exists_packing_stress_reconstruction_pipeline`,
   `exists_packing_stress_reconstruction_of_odd_or_four`).
2. **Constant symmetric stress consistency and verification tests**: mesh-independent recovery of
   constant symmetric compressive stresses (`edgeForceOfStress`, `constant_symm_stress_recovery`),
   and verification on `twoCellSquareMesh` and `fourCellSquareMesh` for
   $S = -\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ with $s_T = 10$.
3. **Homogeneous compression and sparse force-chain equilibria**: on `fourCellSquareMesh` under
   $-\mathbf{n}$ with $s_T = 1$, coexistence of the isotropic stress $-I_2$ and a distinct
   reconstructed stress family induced by a sparse force-chain dual state.
4. **Brick-wall shear test and rotational torque asymmetry**: exact Gauss–Green identity linking
   boundary midpoint torque to $-b(\sigma_c, 1)$ for divergence-free $\mathbb{RT}_0$ fields,
   proving forced stress asymmetry $\sigma_{12} \neq \sigma_{21}$ (or nonzero divergence residual
   for weakly symmetric mixed solutions) under `shearBoundaryLoad`.

## Main declarations

* `Papers.arxiv_2510_13021.cellSideOutwardNormal_eq_polygonOutwardNormal`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh.cellBoundaryTraction`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh.sum_edgeLength_smul_cellBoundaryTraction`,
  `Papers.arxiv_2510_13021.exists_packing_stress_reconstruction_pipeline`,
  `Papers.arxiv_2510_13021.exists_packing_stress_reconstruction_of_odd_or_four`.
* `Papers.arxiv_2510_13021.PolygonalPackingMesh.edgeForceOfStress`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh.constant_symm_stress_recovery`,
  `Papers.arxiv_2510_13021.verificationStressMatrix`,
  `Papers.arxiv_2510_13021.verificationBoundaryLoad`,
  `Papers.arxiv_2510_13021.verification_test_twoCellSquareMesh`,
  `Papers.arxiv_2510_13021.verification_test_fourCellSquareMesh`.
* `Papers.arxiv_2510_13021.homogeneousUniformForce`,
  `Papers.arxiv_2510_13021.homogeneousSparseForce`,
  `Papers.arxiv_2510_13021.fourCell_homogeneousCompression_nonunique_reconstructed_stress`.
* `Papers.arxiv_2510_13021.shearBoundaryLoad`,
  `Papers.arxiv_2510_13021.PolygonalPackingMesh.totalBoundaryTorque`,
  `Papers.arxiv_2510_13021.sum_planarTorque_eq_neg_reconFormB_of_divCellRT0_eq_zero`,
  `Papers.arxiv_2510_13021.shear_test_twoCell_obstruction_and_asymmetry`,
  `Papers.arxiv_2510_13021.shearHorizontalForce`,
  `Papers.arxiv_2510_13021.shear_test_fourCell_obstruction_and_asymmetry`.

## Source correspondence

* Sections 3.1–3.2, 4.3–4.5, and 5 of
  `arxiv.tex` (lines 536–585 and 692–882).

## Formalization Notes

None in the numerical benchmarks and mechanical discussion; see `README.md#formalization-notes`.
-/

@[expose] public section

open EuclideanGeometry FiniteElement Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal EuclideanGeometry InnerProductSpace Matrix
open scoped Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2510_13021

open PolygonalPackingMesh (unitSquareOutwardNormal unitSquareOutwardNormal_def)

noncomputable section

/-! ### 1. End-to-End Packing-to-Cellwise-$\mathbb{RT}_0$ Stress Reconstruction Pipeline -/

/-- Outward side normal `cellSideOutwardNormal` coincides definitionally with
`polygonOutwardNormal`. -/
@[grind =]
theorem cellSideOutwardNormal_eq_polygonOutwardNormal {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    cellSideOutwardNormal poly i = polygonOutwardNormal poly i := rfl

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] (M : PolygonalPackingMesh Cell Edge)

/-- Local side midpoint `cellSideMidpoint (M.cellPolygon c) i` equals
`M.edgeMidpoint (M.cellEdge c i)`. -/
@[simp, grind =]
theorem cellSideMidpoint_cellPolygon (c : Cell) (i : Fin (M.numVertices c)) :
    cellSideMidpoint (M.cellPolygon c) i = M.edgeMidpoint (M.cellEdge c i) := by
  let a := M.edgeStart (M.cellEdge c i); let b := M.edgeEnd (M.cellEdge c i)
  let p := (M.cellPolygon c) i; let q := (M.cellPolygon c) (finRotate (M.numVertices c) i)
  have hseg : segment ℝ a b = segment ℝ p q := by
    have h := M.edgeSegment_cellEdge c i; rwa [Polygon.edgeSet, affineSegment_eq_segment] at h
  have ha : a ∈ segment ℝ p q := hseg ▸ left_mem_segment ℝ a b
  have hb : b ∈ segment ℝ p q := hseg ▸ right_mem_segment ℝ a b
  have hp : p ∈ segment ℝ a b := hseg.symm ▸ left_mem_segment ℝ p q
  have hq : q ∈ segment ℝ a b := hseg.symm ▸ right_mem_segment ℝ p q
  rw [segment_eq_image] at ha hb hp hq
  obtain ⟨s, ⟨hs0, hs1⟩, has⟩ := ha; obtain ⟨t, ⟨ht0, ht1⟩, hbt⟩ := hb
  obtain ⟨u, ⟨hu0, hu1⟩, hpu⟩ := hp; obtain ⟨v, ⟨hv0, hv1⟩, hqv⟩ := hq
  have hba : b - a = ((t - s) * (v - u)) • (b - a) := by
    have h1 : b - a = (t - s) • (q - p) := by rw [← has, ← hbt]; module
    have h2 : q - p = (v - u) • (b - a) := by rw [← hpu, ← hqv]; module
    calc b - a = (t - s) • (q - p) := h1
      _ = (t - s) • ((v - u) • (b - a)) := by rw [h2]
      _ = ((t - s) * (v - u)) • (b - a) := smul_smul _ _ _
  have hpos : 0 < ‖b - a‖ := norm_sub_pos_iff.mpr (M.edge_ne (M.cellEdge c i)).symm
  have hprod : |t - s| * |v - u| = 1 := by
    have hn := congrArg norm hba; rw [norm_smul, Real.norm_eq_abs, abs_mul] at hn; nlinarith
  have hvu_le : |v - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hts_ge : 1 ≤ |t - s| := by nlinarith [mul_le_of_le_one_right (abs_nonneg (t - s)) hvu_le]
  have hst_sum : s + t = 1 := by
    rcases le_or_gt 0 (t - s) with hts | hts
    · rw [abs_of_nonneg hts] at hts_ge; linarith
    · rw [abs_of_neg hts] at hts_ge; linarith
  have hab_eq : p + q = a + b := by
    rw [← has, ← hbt]
    calc p + q = (2 - (s + t)) • p + (s + t) • q := by rw [hst_sum]; module
      _ = ((1 - s) • p + s • q) + ((1 - t) • p + t • q) := by module
  rw [cellSideMidpoint_def, edgeMidpoint_def, midpoint_eq_smul_add, midpoint_eq_smul_add]
  exact congrArg _ hab_eq

/-- Cell boundary traction datum on side `i` of cell `c`, prescribing `interfaceNormalStress` on
internal edges $e \in \mathcal{E}^i$ and `edgeAvgLoad` on boundary edges
$e \in \mathcal{E}^\partial$. -/
def cellBoundaryTraction [DecidableEq Edge]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce)
    (c : Cell) (i : Fin (M.numVertices c)) : EuclideanSpace ℝ (Fin 2) :=
  if he : M.cellEdge c i ∈ M.interiorEdges then
    M.interfaceNormalStress f c ⟨M.cellEdge c i, he⟩
  else M.edgeAvgLoad g (M.cellEdge c i)

/-- Definitional unfolding of `cellBoundaryTraction`. -/
theorem cellBoundaryTraction_def [DecidableEq Edge]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce)
    (c : Cell) (i : Fin (M.numVertices c)) :
    M.cellBoundaryTraction g f c i =
      if he : M.cellEdge c i ∈ M.interiorEdges then
        M.interfaceNormalStress f c ⟨M.cellEdge c i, he⟩
      else M.edgeAvgLoad g (M.cellEdge c i) := rfl

/-- Evaluation of `cellBoundaryTraction` on an internal edge. -/
@[grind =]
theorem cellBoundaryTraction_of_mem_interiorEdges [DecidableEq Edge]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce)
    (c : Cell) (i : Fin (M.numVertices c)) (he : M.cellEdge c i ∈ M.interiorEdges) :
    M.cellBoundaryTraction g f c i = M.interfaceNormalStress f c ⟨M.cellEdge c i, he⟩ := by
  rw [cellBoundaryTraction_def]; split_ifs; rfl

/-- Evaluation of `cellBoundaryTraction` on an external boundary edge. -/
@[grind =]
theorem cellBoundaryTraction_of_mem_boundaryEdges [DecidableEq Edge]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce)
    (c : Cell) (i : Fin (M.numVertices c)) (he : M.cellEdge c i ∈ M.boundaryEdges) :
    M.cellBoundaryTraction g f c i = M.edgeAvgLoad g (M.cellEdge c i) := by
  have hnot : M.cellEdge c i ∉ M.interiorEdges := M.mem_boundaryEdges_iff.mp he
  rw [cellBoundaryTraction_def]; exact dite_eq_right_iff.mpr fun h ↦ (hnot h).elim

private lemma sum_cellSide_split [DecidableEq Edge] [DecidableEq Cell]
    {α : Type*} [AddCommMonoid α] (c : Cell) (F_int : M.interiorEdges → α) (F_bdry : Edge → α)
    (hF_zero : ∀ e : M.interiorEdges, (¬ ∃ i, M.cellEdge c i = e.1) → F_int e = 0) :
    (∑ i : Fin (M.numVertices c),
      if he : M.cellEdge c i ∈ M.interiorEdges then F_int ⟨M.cellEdge c i, he⟩
      else F_bdry (M.cellEdge c i)) =
    (∑ e : M.interiorEdges, F_int e) +
      ∑ e ∈ M.boundaryEdges, if M.bdryCell e = c then F_bdry e else 0 := by
  have hsplit : ∀ i : Fin (M.numVertices c),
      (if he : M.cellEdge c i ∈ M.interiorEdges then F_int ⟨M.cellEdge c i, he⟩
       else F_bdry (M.cellEdge c i)) =
      (if he : M.cellEdge c i ∈ M.interiorEdges then F_int ⟨M.cellEdge c i, he⟩ else 0) +
      (if M.cellEdge c i ∈ M.interiorEdges then 0 else F_bdry (M.cellEdge c i)) := fun i ↦ by
    by_cases he : M.cellEdge c i ∈ M.interiorEdges <;> simp [he]
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
  · have hterm : ∀ e : M.interiorEdges, F_int e =
        ∑ i : Fin (M.numVertices c), if M.cellEdge c i = e.1 then F_int e else 0 := fun e ↦ by
      by_cases hex : ∃ i : Fin (M.numVertices c), M.cellEdge c i = e.1
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀
          (fun i _ hne ↦ ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e.1) ↦
            (hne (M.cellEdge_injective c (h.trans hi₀.symm))).elim)
          (fun hm ↦ (hm (Finset.mem_univ i₀)).elim), ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim]
      · rw [hF_zero e hex, Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e.1) ↦ (hex ⟨i, h⟩).elim]
    conv_rhs => rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with he
    · rw [Finset.sum_eq_single ⟨M.cellEdge c i, he⟩
        (fun e _ hne ↦ ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e.1) ↦
          (hne (Subtype.ext h.symm)).elim)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp
    · exact (Finset.sum_eq_zero fun e _ ↦
        ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e.1) ↦ (he (h ▸ e.2)).elim).symm
  · have hterm : ∀ e ∈ M.boundaryEdges,
        (if M.bdryCell e = c then F_bdry e else 0) =
          ∑ i : Fin (M.numVertices c), if M.cellEdge c i = e then F_bdry e else 0 := fun e he ↦ by
      have hnot : e ∉ M.interiorEdges := M.mem_boundaryEdges_iff.mp he
      by_cases hbc : M.bdryCell e = c
      · obtain ⟨i₀, hi₀⟩ := (M.mem_cellEdge_bdry_iff hnot c).mpr hbc.symm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hbc).elim, Finset.sum_eq_single i₀
          (fun i _ hne ↦ ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e) ↦
            (hne (M.cellEdge_injective c (h.trans hi₀.symm))).elim)
          (fun hm ↦ (hm (Finset.mem_univ i₀)).elim), ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hbc h).elim]
        exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e) ↦
          (hbc ((M.mem_cellEdge_bdry_iff hnot c).mp ⟨i, h⟩).symm).elim).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with he
    · exact (Finset.sum_eq_zero fun e he_b ↦ ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e) ↦
        ((M.mem_boundaryEdges_iff.mp he_b) (h ▸ he)).elim).symm
    · have hb : M.cellEdge c i ∈ M.boundaryEdges := M.mem_boundaryEdges_iff.mpr he
      rw [Finset.sum_eq_single (M.cellEdge c i)
        (fun e _ hne ↦ ite_eq_right_iff.mpr fun (h : M.cellEdge c i = e) ↦ (hne h.symm).elim)
        (fun hm ↦ (hm hb).elim)]; simp

/-- **Cellwise Force Equilibrium of Reconstructed Boundary Data**: summing length-weighted boundary
tractions around cell `c` yields `internalEquilibriumMap M f c + M.bdryCellForce g c`. -/
theorem sum_edgeLength_smul_cellBoundaryTraction [DecidableEq Edge] [DecidableEq Cell]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce) (c : Cell) :
    ∑ i : Fin (M.numVertices c),
      (M.cellPolygon c).edgeLength i • M.cellBoundaryTraction g f c i =
    internalEquilibriumMap M f c + M.bdryCellForce g c := by
  have hlhs : ∀ i : Fin (M.numVertices c),
      (M.cellPolygon c).edgeLength i • M.cellBoundaryTraction g f c i =
      if he : M.cellEdge c i ∈ M.interiorEdges then
        M.edgeLen (M.cellEdge c i) • M.interfaceNormalStress f c ⟨M.cellEdge c i, he⟩
      else M.edgeLen (M.cellEdge c i) • M.edgeAvgLoad g (M.cellEdge c i) := fun i ↦ by
    rw [← M.edgeLen_cellEdge c i, cellBoundaryTraction_def]; split_ifs <;> rfl
  simp_rw [hlhs]
  rw [M.sum_cellSide_split c (fun e ↦ M.edgeLen e.1 • M.interfaceNormalStress f c e)
    (fun e ↦ M.edgeLen e • M.edgeAvgLoad g e) (fun e hex ↦ by
      rw [interfaceNormalStress_def, cellOutwardNormal_def,
        dite_eq_right_iff.mpr fun h ↦ (hex h).elim, inner_zero_left, zero_smul, smul_zero,
        smul_zero]),
    M.sum_edgeLen_smul_interfaceNormalStress f c, bdryCellForce_def]

/-- Whenever `(f, 0)` is Lagrangian dual feasible, length-weighted reconstructed boundary tractions
sum to zero on every cell $c \in \mathcal{M}$. -/
theorem sum_edgeLength_smul_cellBoundaryTraction_eq_zero_of_dualFeasible
    [DecidableEq Edge] [DecidableEq Cell] {s_T : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {f : M.EdgeForce}
    (hdual : M.IsLagrangianDualFeasible s_T g f 0) (c : Cell) :
    ∑ i : Fin (M.numVertices c),
      (M.cellPolygon c).edgeLength i • M.cellBoundaryTraction g f c i = 0 := by
  rw [M.sum_edgeLength_smul_cellBoundaryTraction g f c]
  have hc := hdual.2.2 c; rwa [add_zero] at hc

end PolygonalPackingMesh

/-- **End-to-End Jammed Packing Stress Computation Pipeline**: under nonnegative Tresca threshold,
zero net boundary load, primal coercivity, and cellwise discrete inf-sup nondegeneracy, there exist
a primal minimizer `u*` (solving both the extended convex problem and the primal LP) and a
dual-feasible interface force field `f*` (`μ = 0`) satisfying contact/Tresca complementarity and
action-reaction symmetry, such that every cell `c` admits a unique mixed
$\mathbb{RT}_0 \times \mathbb{P}^0$ stress-multiplier pair `(σ_c, p_c)` in $H(\mathrm{div}; c)^2$.
-/
theorem exists_packing_stress_reconstruction_pipeline
    {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] [Nonempty Cell]
    [DecidableEq Edge] [DecidableEq Cell] (M : PolygonalPackingMesh Cell Edge) {s_T : ℝ}
    (hs : 0 ≤ s_T) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hnet : ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e = 0)
    (hcoerc : Tendsto (fun u : {v : M.CellDisp // M.IsPrimalFeasible v} ↦ M.primalEnergy s_T g u.1)
      (Bornology.cobounded _) atTop)
    (hinfsup : ∀ c : Cell,
      IsInfSupNondegenerate (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)) :
    ∃ (u_star : M.CellDisp) (f_star : M.EdgeForce),
      M.IsPrimalMinimizer s_T g u_star ∧
      (∀ v : M.CellDisp, M.extendedPrimalEnergy s_T g u_star ≤ M.extendedPrimalEnergy s_T g v) ∧
      M.IsLPPrimalOptimal s_T g u_star (M.absTangentLift u_star) ∧
      M.IsLagrangianDualFeasible s_T g f_star 0 ∧
      (∀ e : M.interiorEdges,
        IsKinematicContact (-⟪M.edgeJump e.1 u_star, M.edgeNormal e.1⟫_ℝ) ((f_star e).1) ∧
        SatisfiesTrescaCriterion (s_T * M.edgeLen e.1)
          (-tangentialVec (M.edgeNormal e.1) (M.edgeJump e.1 u_star))
          ((f_star e).2 • M.edgeTangent e.1)) ∧
      (∀ e : M.interiorEdges, M.interfaceNormalStress f_star (M.plusCell e.1) e =
        -M.interfaceNormalStress f_star (M.minusCell e.1) e) ∧
      (∀ c : Cell,
        (∃! sp : BrokenCellRT0 (M.numVertices c) × CellP0Space (M.numVertices c),
          IsReconstructionSolution (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
            (M.cellBoundaryTraction g f_star c) sp.1 sp.2) ∧
        ∀ (σ_c : BrokenCellRT0 (M.numVertices c)) (p_c : CellP0Space (M.numVertices c)),
          IsReconstructionSolution (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
            (M.cellBoundaryTraction g f_star c) σ_c p_c →
          MemHDivCell (M.cellPolygon c)
            (evalCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) σ_c)) := by
  obtain ⟨u_star, hu_star⟩ := M.exists_isPrimalMinimizer_of_tendsto_feasible s_T g hcoerc
  have hbdd : BddBelow (M.primalEnergy s_T g '' {v : M.CellDisp | M.IsPrimalFeasible v}) :=
    ⟨M.primalEnergy s_T g u_star, fun _ ⟨v, hv, heq⟩ ↦ heq ▸ hu_star.2 v hv⟩
  obtain ⟨f_star, μ_star, hdual_mu⟩ :=
    (M.bddBelow_primalEnergy_iff_exists_isLagrangianDualFeasible hs g).mp hbdd
  have hmu0 : μ_star = 0 :=
    PolygonalPackingMesh.IsLagrangianDualFeasible.mu_eq_zero_of_netLoad_zero M hnet hdual_mu
  have hdual : M.IsLagrangianDualFeasible s_T g f_star 0 := hmu0 ▸ hdual_mu
  have henergy0 : M.primalEnergy s_T g u_star = 0 :=
    le_antisymm ((hu_star.2 0 M.isPrimalFeasible_zero).trans_eq (M.primalEnergy_zero s_T g))
      (M.weak_duality_primalEnergy hdual hu_star.1)
  refine ⟨u_star, f_star, hu_star,
    PolygonalPackingMesh.IsPrimalMinimizer.minimizes_extendedPrimalEnergy_of_netLoad_zero M
      hnet hu_star,
    (M.isPrimalMinimizer_iff_isLPPrimalOptimal hs g u_star).mp hu_star, hdual,
    (M.primalEnergy_eq_zero_iff_complementarity hs hdual hu_star.1).mp henergy0,
    M.interfaceNormalStress_plusCell_eq_neg_minusCell f_star, fun c ↦
      ⟨(existsUnique_isReconstructionSolution_iff
          (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)).mp (hinfsup c)
          (M.cellBoundaryTraction g f_star c),
       fun σ_c _ hsol ↦ ⟨divCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) σ_c,
         hasWeakRowDivOnCell_of_mem_cellRT0Space
           (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) hsol.1.1⟩⟩⟩

/-- **Unconditional End-to-End Packing Stress Reconstruction on Odd-Sided and Quadrilateral Cells**:
specialization of `exists_packing_stress_reconstruction_pipeline` requiring no discrete inf-sup
hypothesis whenever every cell has an odd number of sides or $4$ sides. -/
theorem exists_packing_stress_reconstruction_of_odd_or_four
    {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] [Nonempty Cell]
    [DecidableEq Edge] [DecidableEq Cell] (M : PolygonalPackingMesh Cell Edge) {s_T : ℝ}
    (hs : 0 ≤ s_T) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hnet : ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e = 0)
    (hcoerc : Tendsto (fun u : {v : M.CellDisp // M.IsPrimalFeasible v} ↦ M.primalEnergy s_T g u.1)
      (Bornology.cobounded _) atTop)
    (hcells : ∀ c : Cell, Odd (M.numVertices c) ∨ M.numVertices c = 4) :
    ∃ (u_star : M.CellDisp) (f_star : M.EdgeForce),
      M.IsPrimalMinimizer s_T g u_star ∧
      (∀ v : M.CellDisp, M.extendedPrimalEnergy s_T g u_star ≤ M.extendedPrimalEnergy s_T g v) ∧
      M.IsLPPrimalOptimal s_T g u_star (M.absTangentLift u_star) ∧
      M.IsLagrangianDualFeasible s_T g f_star 0 ∧
      (∀ e : M.interiorEdges,
        IsKinematicContact (-⟪M.edgeJump e.1 u_star, M.edgeNormal e.1⟫_ℝ) ((f_star e).1) ∧
        SatisfiesTrescaCriterion (s_T * M.edgeLen e.1)
          (-tangentialVec (M.edgeNormal e.1) (M.edgeJump e.1 u_star))
          ((f_star e).2 • M.edgeTangent e.1)) ∧
      (∀ e : M.interiorEdges, M.interfaceNormalStress f_star (M.plusCell e.1) e =
        -M.interfaceNormalStress f_star (M.minusCell e.1) e) ∧
      (∀ c : Cell,
        (∃! sp : BrokenCellRT0 (M.numVertices c) × CellP0Space (M.numVertices c),
          IsReconstructionSolution (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
            (M.cellBoundaryTraction g f_star c) sp.1 sp.2) ∧
        ∀ (σ_c : BrokenCellRT0 (M.numVertices c)) (p_c : CellP0Space (M.numVertices c)),
          IsReconstructionSolution (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
            (M.cellBoundaryTraction g f_star c) σ_c p_c →
          MemHDivCell (M.cellPolygon c)
            (evalCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) σ_c)) :=
  exists_packing_stress_reconstruction_pipeline M hs g hnet hcoerc fun c ↦
    isInfSupNondegenerate_of_odd_or_four
      (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (hcells c)

/-! ### 2. Constant Symmetric Stress Consistency and Verification Tests 1 & 2 -/

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] (M : PolygonalPackingMesh Cell Edge)

/-- Internal edge force field $(f_e^n, f_e^t) =
(|e|\langle S\mathbf{n}_e, \mathbf{n}_e\rangle, |e|\langle S\mathbf{n}_e, \mathbf{t}_e\rangle)$
induced by a constant $2 \times 2$ Cauchy stress matrix $S$. -/
def edgeForceOfStress (S : Matrix (Fin 2) (Fin 2) ℝ) : M.EdgeForce := fun e ↦
  (M.edgeLen e.1 * ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeNormal e.1⟫_ℝ,
   M.edgeLen e.1 * ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeTangent e.1⟫_ℝ)

/-- Definitional unfolding of `edgeForceOfStress`. -/
theorem edgeForceOfStress_def (S : Matrix (Fin 2) (Fin 2) ℝ) :
    M.edgeForceOfStress S = fun e ↦
      (M.edgeLen e.1 * ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeNormal e.1⟫_ℝ,
       M.edgeLen e.1 *
         ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeTangent e.1⟫_ℝ) := rfl

/-- Pointwise evaluation of `edgeForceOfStress`. -/
@[simp, grind =]
theorem edgeForceOfStress_apply (S : Matrix (Fin 2) (Fin 2) ℝ) (e : M.interiorEdges) :
    M.edgeForceOfStress S e =
      (M.edgeLen e.1 * ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeNormal e.1⟫_ℝ,
       M.edgeLen e.1 *
         ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeTangent e.1⟫_ℝ) := rfl

private lemma edgeForceOfStress_vec_eq (S : Matrix (Fin 2) (Fin 2) ℝ) (e : M.interiorEdges) :
    (M.edgeForceOfStress S e).1 • M.edgeNormal e.1 +
      (M.edgeForceOfStress S e).2 • M.edgeTangent e.1 =
    M.edgeLen e.1 • WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp) := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp)
  have horth : ⟪w, M.edgeNormal e.1⟫_ℝ • M.edgeNormal e.1 +
      ⟪w, M.edgeTangent e.1⟫_ℝ • M.edgeTangent e.1 = w := by
    have h := eq_normalComp_add_tangentialVec (M.edgeNormal e.1) w
    rwa [normalComp_def, tangentialVec_eq_inner_quarterTurn_smul (M.norm_edgeNormal e.1),
      ← edgeTangent_def, eq_comm] at h
  dsimp only [edgeForceOfStress_apply]; rw [mul_smul, mul_smul, ← smul_add, horth]

/-- Whenever boundary load averages match $S\mathbf{n}_e$ on $\mathcal{E}^\partial$,
`cellBoundaryTraction` for `edgeForceOfStress S` equals $S\mathbf{n}_{c,i}$ on every cell side. -/
theorem cellBoundaryTraction_edgeForceOfStress [DecidableEq Edge] (S : Matrix (Fin 2) (Fin 2) ℝ)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ e ∈ M.boundaryEdges,
      M.edgeAvgLoad g e = WithLp.toLp 2 (S.mulVec (M.edgeNormal e).ofLp))
    (c : Cell) (i : Fin (M.numVertices c)) :
    M.cellBoundaryTraction g (M.edgeForceOfStress S) c i =
      WithLp.toLp 2 (S.mulVec (cellSideOutwardNormal (M.cellPolygon c) i).ofLp) := by
  rw [cellBoundaryTraction_def]
  split_ifs with he
  · rw [interfaceNormalStress_def, M.edgeForceOfStress_vec_eq S ⟨M.cellEdge c i, he⟩,
      smul_comm _ (M.edgeLen _), smul_smul, inv_mul_cancel₀ (M.edgeLen_pos _).ne', one_smul]
    rcases (M.mem_cellEdge_interior_iff he c).mp ⟨i, rfl⟩ with hc | hc
    · have hn : M.cellOutwardNormal c (M.cellEdge c i) = M.edgeNormal (M.cellEdge c i) := by
        nth_rw 1 [hc]; exact M.cellOutwardNormal_minusCell he
      have hpoly_n : polygonOutwardNormal (M.cellPolygon c) i = M.edgeNormal (M.cellEdge c i) := by
        rw [← M.cellOutwardNormal_cellEdge c i, hn]
      rw [hn, real_inner_self_eq_norm_sq, M.norm_edgeNormal, one_pow, one_smul,
        cellSideOutwardNormal_eq_polygonOutwardNormal, hpoly_n]
    · have hn : M.cellOutwardNormal c (M.cellEdge c i) = -M.edgeNormal (M.cellEdge c i) := by
        nth_rw 1 [hc]; exact M.cellOutwardNormal_plusCell he
      have hpoly_n : polygonOutwardNormal (M.cellPolygon c) i = -M.edgeNormal (M.cellEdge c i) := by
        rw [← M.cellOutwardNormal_cellEdge c i, hn]
      rw [hn, inner_neg_left, real_inner_self_eq_norm_sq, M.norm_edgeNormal, one_pow,
        neg_one_smul, cellSideOutwardNormal_eq_polygonOutwardNormal, hpoly_n,
        WithLp.ofLp_neg, Matrix.mulVec_neg, WithLp.toLp_neg]
  · have hb : M.cellEdge c i ∈ M.boundaryEdges := M.mem_boundaryEdges_iff.mpr he
    have hc : c = M.bdryCell (M.cellEdge c i) := (M.mem_cellEdge_bdry_iff he c).mp ⟨i, rfl⟩
    have hnorm : polygonOutwardNormal (M.cellPolygon c) i = M.edgeNormal (M.cellEdge c i) := by
      rw [← M.cellOutwardNormal_cellEdge c i]; nth_rw 1 [hc]; exact M.cellOutwardNormal_bdryCell hb
    rw [hg (M.cellEdge c i) hb, cellSideOutwardNormal_eq_polygonOutwardNormal, hnorm]

/-- For any constant matrix $S$ with compressive normal and Tresca-admissible tangential internal
tractions, `(M.edgeForceOfStress S, 0)` is Lagrangian dual feasible. -/
theorem isLagrangianDualFeasible_edgeForceOfStress [DecidableEq Edge] [DecidableEq Cell]
    {s_T : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ e ∈ M.boundaryEdges,
      M.edgeAvgLoad g e = WithLp.toLp 2 (S.mulVec (M.edgeNormal e).ofLp))
    (hn : ∀ e : M.interiorEdges,
      ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeNormal e.1⟫_ℝ ≤ 0)
    (ht : ∀ e : M.interiorEdges,
      |⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeTangent e.1⟫_ℝ| ≤ s_T) :
    M.IsLagrangianDualFeasible s_T g (M.edgeForceOfStress S) 0 := by
  refine ⟨fun e ↦ mul_nonpos_of_nonneg_of_nonpos (M.edgeLen_pos e.1).le (hn e), fun e ↦ ?_,
    fun c ↦ ?_⟩
  · rw [edgeForceOfStress_apply, abs_mul, abs_of_pos (M.edgeLen_pos e.1), mul_comm s_T]
    exact mul_le_mul_of_nonneg_left (ht e) (M.edgeLen_pos e.1).le
  · rw [add_zero, ← M.sum_edgeLength_smul_cellBoundaryTraction g (M.edgeForceOfStress S) c]
    simp_rw [M.cellBoundaryTraction_edgeForceOfStress S hg c,
      cellSideOutwardNormal_eq_polygonOutwardNormal]
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
        (S.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap)
    change ∑ i : Fin (M.numVertices c),
      (M.cellPolygon c).edgeLength i • L (polygonOutwardNormal (M.cellPolygon c) i) = 0
    simp_rw [← L.map_smul, ← map_sum, sum_edgeLength_smul_polygonOutwardNormal, map_zero]

/-- Under admissible constant stress boundary and interface conditions, `u = 0` is a global primal
minimizer on `M`. -/
theorem isPrimalMinimizer_zero_of_constantStress [DecidableEq Edge]
    {s_T : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ e ∈ M.boundaryEdges,
      M.edgeAvgLoad g e = WithLp.toLp 2 (S.mulVec (M.edgeNormal e).ofLp))
    (hn : ∀ e : M.interiorEdges,
      ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeNormal e.1⟫_ℝ ≤ 0)
    (ht : ∀ e : M.interiorEdges,
      |⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeTangent e.1⟫_ℝ| ≤ s_T) :
    M.IsPrimalMinimizer s_T g 0 := by
  classical
  exact ⟨M.isPrimalFeasible_zero, fun v hv ↦ by
    rw [M.primalEnergy_zero]
    exact M.weak_duality_primalEnergy (M.isLagrangianDualFeasible_edgeForceOfStress hg hn ht) hv⟩

/-- **Mesh-Independent Constant Symmetric Stress Recovery**: for any conforming polygonal packing
mesh `M`, $0 \le s_T$, and any symmetric $2 \times 2$ matrix `S` satisfying compressive normal and
Tresca tangential bounds on internal edges with boundary averages $S\mathbf{n}_e$:
`(M.edgeForceOfStress S, 0)` is dual feasible, `u = 0` is primal and LP optimal, cell boundary
tractions equal $S\mathbf{n}_{c,i}$, and `(constBrokenRT0 (M.numVertices c) S, 0)` is a
divergence-free `IsReconstructionSolution` with unconditionally unique stress component on each
cell. -/
theorem constant_symm_stress_recovery [DecidableEq Edge] [DecidableEq Cell]
    {s_T : ℝ} (hs : 0 ≤ s_T) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ e ∈ M.boundaryEdges,
      M.edgeAvgLoad g e = WithLp.toLp 2 (S.mulVec (M.edgeNormal e).ofLp))
    (hn : ∀ e : M.interiorEdges,
      ⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeNormal e.1⟫_ℝ ≤ 0)
    (ht : ∀ e : M.interiorEdges,
      |⟪WithLp.toLp 2 (S.mulVec (M.edgeNormal e.1).ofLp), M.edgeTangent e.1⟫_ℝ| ≤ s_T) :
    M.IsLagrangianDualFeasible s_T g (M.edgeForceOfStress S) 0 ∧
      M.IsPrimalMinimizer s_T g 0 ∧ M.IsLPPrimalOptimal s_T g 0 (M.absTangentLift 0) ∧
      (∀ (c : Cell) (i : Fin (M.numVertices c)),
        M.cellBoundaryTraction g (M.edgeForceOfStress S) c i =
          WithLp.toLp 2 (S.mulVec (cellSideOutwardNormal (M.cellPolygon c) i).ofLp)) ∧
      (∀ c : Cell,
        IsReconstructionSolution (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
          (M.cellBoundaryTraction g (M.edgeForceOfStress S) c)
          (constBrokenRT0 (M.numVertices c) S) 0 ∧
        divCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
          (constBrokenRT0 (M.numVertices c) S) = 0 ∧
        ∀ (σ : BrokenCellRT0 (M.numVertices c)) (p : CellP0Space (M.numVertices c)),
          IsReconstructionSolution (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
            (M.cellBoundaryTraction g (M.edgeForceOfStress S) c) σ p →
          σ = constBrokenRT0 (M.numVertices c) S) := by
  have hpmin := M.isPrimalMinimizer_zero_of_constantStress hg hn ht
  have htr : ∀ c : Cell, M.cellBoundaryTraction g (M.edgeForceOfStress S) c =
      fun i ↦ WithLp.toLp 2 (S.mulVec (cellSideOutwardNormal (M.cellPolygon c) i).ofLp) :=
    fun c ↦ funext (M.cellBoundaryTraction_edgeForceOfStress S hg c)
  refine ⟨M.isLagrangianDualFeasible_edgeForceOfStress hg hn ht, hpmin,
    (M.isPrimalMinimizer_iff_isLPPrimalOptimal hs g 0).mp hpmin,
    M.cellBoundaryTraction_edgeForceOfStress S hg, fun c ↦ ?_⟩
  rw [htr c]
  exact ⟨isReconstructionSolution_constSymm
      (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) hS,
    divCellRT0_constBrokenRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) S,
    fun σ p hsol ↦ eq_constBrokenRT0_of_isReconstructionSolution
      (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) hS hsol⟩

end PolygonalPackingMesh

/-- Constant symmetric compressive benchmark stress matrix
$S = -\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$. -/
def verificationStressMatrix : Matrix (Fin 2) (Fin 2) ℝ := -!![(1 : ℝ), 1; 1, 1]

/-- Definitional unfolding of `verificationStressMatrix`. -/
theorem verificationStressMatrix_def : verificationStressMatrix = -!![(1 : ℝ), 1; 1, 1] := rfl

/-- Every entry of `verificationStressMatrix` equals `-1`. -/
@[simp, grind =]
theorem verificationStressMatrix_apply (r col : Fin 2) :
    verificationStressMatrix r col = -1 := by fin_cases r <;> fin_cases col <;> rfl

/-- Symmetry of `verificationStressMatrix`. -/
theorem isSymm_verificationStressMatrix : verificationStressMatrix.IsSymm := by ext r col; simp

/-- `verificationStressMatrix` is negative semidefinite:
$\langle S\mathbf{v}, \mathbf{v}\rangle = -(v_0 + v_1)^2 \le 0$. -/
theorem inner_verificationStressMatrix_self_nonpos (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 (verificationStressMatrix.mulVec v.ofLp), v⟫_ℝ ≤ 0 := by
  have heq : ⟪WithLp.toLp 2 (verificationStressMatrix.mulVec v.ofLp), v⟫_ℝ = -(v 0 + v 1) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct, RCLike.inner_apply,
      conj_trivial, verificationStressMatrix_apply]; ring
  rw [heq]; nlinarith [sq_nonneg (v 0 + v 1)]

/-- For any unit vectors `n` and `t`, $|\langle S\mathbf{n}, \mathbf{t}\rangle| \le 2$. -/
theorem abs_inner_verificationStressMatrix_le_two {n t : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (ht : ‖t‖ = 1) :
    |⟪WithLp.toLp 2 (verificationStressMatrix.mulVec n.ofLp), t⟫_ℝ| ≤ 2 := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, one_pow] at h; simpa using h
  have ht_sq : t 0 ^ 2 + t 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ht
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, one_pow] at h; simpa using h
  have heq : ⟪WithLp.toLp 2 (verificationStressMatrix.mulVec n.ofLp), t⟫_ℝ =
      -(n 0 + n 1) * (t 0 + t 1) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct, RCLike.inner_apply,
      conj_trivial, verificationStressMatrix_apply]; ring
  have hsq : ⟪WithLp.toLp 2 (verificationStressMatrix.mulVec n.ofLp), t⟫_ℝ ^ 2 ≤ 2 ^ 2 := by
    rw [heq]
    have h1 : (n 0 + n 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (n 0 - n 1)]
    have h2 : (t 0 + t 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (t 0 - t 1)]
    nlinarith [sq_nonneg (n 0 + n 1), sq_nonneg (t 0 + t 1)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_two)

/-- Boundary traction load $\mathbf{g}(x) = S\mathbf{n}(x)$ on $\partial (0, 1)^2$ induced by
`verificationStressMatrix`. -/
def verificationBoundaryLoad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (verificationStressMatrix.mulVec (unitSquareOutwardNormal x).ofLp)

/-- Definitional unfolding of `verificationBoundaryLoad`. -/
theorem verificationBoundaryLoad_def (x : EuclideanSpace ℝ (Fin 2)) :
    verificationBoundaryLoad x =
      WithLp.toLp 2 (verificationStressMatrix.mulVec (unitSquareOutwardNormal x).ofLp) := rfl

private lemma twoCell_edges :
    twoCellSquareMesh.edgeStart =
      ![!₂[2⁻¹, 0], !₂[0, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[2⁻¹, 0], !₂[1, 0], !₂[1, 1]] ∧
    twoCellSquareMesh.edgeEnd =
      ![!₂[2⁻¹, 1], !₂[2⁻¹, 0], !₂[0, 1], !₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[2⁻¹, 1]] ∧
    twoCellSquareMesh.edgeNormal =
      ![!₂[1, 0], !₂[0, -1], !₂[0, 1], !₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1]] :=
  ⟨rfl, rfl, rfl⟩

private lemma fourCell_edges :
    fourCellSquareMesh.edgeStart =
      ![!₂[2⁻¹, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2⁻¹], !₂[2⁻¹, 2⁻¹], !₂[0, 0], !₂[0, 2⁻¹],
        !₂[2⁻¹, 0], !₂[1, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[1, 2⁻¹], !₂[1, 1]] ∧
    fourCellSquareMesh.edgeEnd =
      ![!₂[2⁻¹, 2⁻¹], !₂[2⁻¹, 1], !₂[2⁻¹, 2⁻¹], !₂[1, 2⁻¹], !₂[2⁻¹, 0], !₂[0, 0],
        !₂[1, 0], !₂[1, 2⁻¹], !₂[0, 1], !₂[0, 2⁻¹], !₂[1, 1], !₂[2⁻¹, 1]] ∧
    fourCellSquareMesh.edgeNormal =
      ![!₂[1, 0], !₂[1, 0], !₂[0, 1], !₂[0, 1], !₂[0, -1], !₂[-1, 0],
        !₂[0, -1], !₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[1, 0], !₂[0, 1]] :=
  ⟨rfl, rfl, rfl⟩

/-- On `twoCellSquareMesh`, `verificationBoundaryLoad` averages to $S\mathbf{n}_e$ on every
boundary edge. -/
theorem edgeAvgLoad_verificationBoundaryLoad_twoCell :
    ∀ e ∈ twoCellSquareMesh.boundaryEdges,
      twoCellSquareMesh.edgeAvgLoad verificationBoundaryLoad e =
        WithLp.toLp 2 (verificationStressMatrix.mulVec (twoCellSquareMesh.edgeNormal e).ofLp) := by
  intro e he
  refine twoCellSquareMesh.edgeAvgLoad_eq_of_eqOn_openSegment fun x hx ↦ ?_
  have hnorm : unitSquareOutwardNormal x = twoCellSquareMesh.edgeNormal e := by
    rw [openSegment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    obtain ⟨hs, he_end, hn⟩ := twoCell_edges
    rw [hs, he_end, hn, unitSquareOutwardNormal_def]
    fin_cases e
    · exact False.elim ((twoCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    all_goals
      split_ifs <;> first | rfl | (exfalso; simp at *; done) | (exfalso; simp at *; linarith)
  rw [verificationBoundaryLoad_def, hnorm]

/-- On `fourCellSquareMesh`, `verificationBoundaryLoad` averages to $S\mathbf{n}_e$ on every
boundary edge. -/
theorem edgeAvgLoad_verificationBoundaryLoad_fourCell :
    ∀ e ∈ fourCellSquareMesh.boundaryEdges,
      fourCellSquareMesh.edgeAvgLoad verificationBoundaryLoad e =
        WithLp.toLp 2 (verificationStressMatrix.mulVec (fourCellSquareMesh.edgeNormal e).ofLp) := by
  intro e he
  refine fourCellSquareMesh.edgeAvgLoad_eq_of_eqOn_openSegment fun x hx ↦ ?_
  have hnorm : unitSquareOutwardNormal x = fourCellSquareMesh.edgeNormal e := by
    rw [openSegment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    obtain ⟨hs, he_end, hn⟩ := fourCell_edges
    rw [hs, he_end, hn, unitSquareOutwardNormal_def]
    fin_cases e
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    all_goals
      split_ifs <;> first | rfl | (exfalso; simp at *; done) | (exfalso; simp at *; linarith)
  rw [verificationBoundaryLoad_def, hnorm]

/-- **Verification Benchmark on `twoCellSquareMesh`** ($s_T = 10$): `u = 0` is primal optimal,
`edgeForceOfStress verificationStressMatrix` is dual feasible with $\mu = 0$, and on every cell
`(constBrokenRT0 4 verificationStressMatrix, 0)` is the unique reconstructed
$\mathbb{RT}_0 \times \mathbb{P}^0$ solution, recovering $\sigma_{11} = \sigma_{12} = \sigma_{21} =
\sigma_{22} = -1$. -/
theorem verification_test_twoCellSquareMesh :
    twoCellSquareMesh.IsPrimalMinimizer 10 verificationBoundaryLoad 0 ∧
      twoCellSquareMesh.IsLagrangianDualFeasible 10 verificationBoundaryLoad
        (twoCellSquareMesh.edgeForceOfStress verificationStressMatrix) 0 ∧
      (∀ c : Fin 2,
        IsReconstructionSolution (twoCellSquareMesh.cell_strictlyPosConvex c)
          (twoCellSquareMesh.cellCenter_mem_interior c)
          (twoCellSquareMesh.cellBoundaryTraction verificationBoundaryLoad
            (twoCellSquareMesh.edgeForceOfStress verificationStressMatrix) c)
          (constBrokenRT0 4 verificationStressMatrix) 0 ∧
        (∀ sp : BrokenCellRT0 4 × CellP0Space 4,
          IsReconstructionSolution (twoCellSquareMesh.cell_strictlyPosConvex c)
            (twoCellSquareMesh.cellCenter_mem_interior c)
            (twoCellSquareMesh.cellBoundaryTraction verificationBoundaryLoad
              (twoCellSquareMesh.edgeForceOfStress verificationStressMatrix) c) sp.1 sp.2 →
          sp = (constBrokenRT0 4 verificationStressMatrix, 0)) ∧
        ∀ (i : Fin 4) (r col : Fin 2),
          (constBrokenRT0 4 verificationStressMatrix i).constPart r col = -1) := by
  have hrec := twoCellSquareMesh.constant_symm_stress_recovery (s_T := 10) (by norm_num)
    isSymm_verificationStressMatrix edgeAvgLoad_verificationBoundaryLoad_twoCell
    (fun _ ↦ inner_verificationStressMatrix_self_nonpos _)
    (fun e ↦ (abs_inner_verificationStressMatrix_le_two (twoCellSquareMesh.norm_edgeNormal e.1)
      (twoCellSquareMesh.norm_edgeTangent e.1)).trans (by norm_num))
  refine ⟨hrec.2.1, hrec.1, fun c ↦ ⟨(hrec.2.2.2.2 c).1, ?_, fun _ _ _ ↦ by simp⟩⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isReconstructionSolution_of_odd_or_four
    (twoCellSquareMesh.cell_strictlyPosConvex c) (twoCellSquareMesh.cellCenter_mem_interior c)
    (Or.inr rfl) _
  exact fun sp hsp ↦ (huniq sp hsp).trans (huniq _ (hrec.2.2.2.2 c).1).symm

/-- **Verification Benchmark on `fourCellSquareMesh`** ($s_T = 10$): `u = 0` is primal optimal,
`edgeForceOfStress verificationStressMatrix` is dual feasible with $\mu = 0$, and on every cell
`(constBrokenRT0 4 verificationStressMatrix, 0)` is the unique reconstructed
$\mathbb{RT}_0 \times \mathbb{P}^0$ solution, recovering $\sigma_{11} = \sigma_{12} = \sigma_{21} =
\sigma_{22} = -1$. -/
theorem verification_test_fourCellSquareMesh :
    fourCellSquareMesh.IsPrimalMinimizer 10 verificationBoundaryLoad 0 ∧
      fourCellSquareMesh.IsLagrangianDualFeasible 10 verificationBoundaryLoad
        (fourCellSquareMesh.edgeForceOfStress verificationStressMatrix) 0 ∧
      (∀ c : Fin 4,
        IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex c)
          (fourCellSquareMesh.cellCenter_mem_interior c)
          (fourCellSquareMesh.cellBoundaryTraction verificationBoundaryLoad
            (fourCellSquareMesh.edgeForceOfStress verificationStressMatrix) c)
          (constBrokenRT0 4 verificationStressMatrix) 0 ∧
        (∀ sp : BrokenCellRT0 4 × CellP0Space 4,
          IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex c)
            (fourCellSquareMesh.cellCenter_mem_interior c)
            (fourCellSquareMesh.cellBoundaryTraction verificationBoundaryLoad
              (fourCellSquareMesh.edgeForceOfStress verificationStressMatrix) c) sp.1 sp.2 →
          sp = (constBrokenRT0 4 verificationStressMatrix, 0)) ∧
        ∀ (i : Fin 4) (r col : Fin 2),
          (constBrokenRT0 4 verificationStressMatrix i).constPart r col = -1) := by
  have hrec := fourCellSquareMesh.constant_symm_stress_recovery (s_T := 10) (by norm_num)
    isSymm_verificationStressMatrix edgeAvgLoad_verificationBoundaryLoad_fourCell
    (fun _ ↦ inner_verificationStressMatrix_self_nonpos _)
    (fun e ↦ (abs_inner_verificationStressMatrix_le_two (fourCellSquareMesh.norm_edgeNormal e.1)
      (fourCellSquareMesh.norm_edgeTangent e.1)).trans (by norm_num))
  refine ⟨hrec.2.1, hrec.1, fun c ↦ ⟨(hrec.2.2.2.2 c).1, ?_, fun _ _ _ ↦ by simp⟩⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isReconstructionSolution_of_odd_or_four
    (fourCellSquareMesh.cell_strictlyPosConvex c) (fourCellSquareMesh.cellCenter_mem_interior c)
    (Or.inr rfl) _
  exact fun sp hsp ↦ (huniq sp hsp).trans (huniq _ (hrec.2.2.2.2 c).1).symm

/-! ### 3. Homogeneous Compression and Non-Homogeneous Force-Chain Equilibria -/

private lemma edgeLen_fourCell_all (e : Fin 12) : fourCellSquareMesh.edgeLen e = 2⁻¹ := by
  obtain ⟨hs, he, _⟩ := fourCell_edges
  rw [PolygonalPackingMesh.edgeLen_def]; refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sq_sqrt (by positivity), hs, he]
  fin_cases e <;> norm_num

/-- Homogeneous isotropic compression dual force field $f_e = (-1/2, 0)$ on `fourCellSquareMesh`. -/
def homogeneousUniformForce : fourCellSquareMesh.EdgeForce := fun _ ↦ (-2⁻¹, 0)

/-- Definitional unfolding of `homogeneousUniformForce`. -/
theorem homogeneousUniformForce_def :
    homogeneousUniformForce = (fun _ ↦ (-2⁻¹, 0) : fourCellSquareMesh.EdgeForce) := rfl

/-- Sparse force-chain dual equilibrium on `fourCellSquareMesh` under homogeneous compression,
carrying zero contact force across internal edge `0` and mobilizing $\pm 1/2$ on edges `2, 3`. -/
def homogeneousSparseForce : fourCellSquareMesh.EdgeForce := fun e ↦
  match e.1 with | 0 => (0, 0) | 1 => (-1, 0) | 2 => (-2⁻¹, 2⁻¹) | 3 => (-2⁻¹, -2⁻¹) | _ => (0, 0)

/-- Definitional unfolding of `homogeneousSparseForce`. -/
theorem homogeneousSparseForce_def :
    homogeneousSparseForce = (fun e ↦ match e.1 with
      | 0 => (0, 0) | 1 => (-1, 0) | 2 => (-2⁻¹, 2⁻¹) | 3 => (-2⁻¹, -2⁻¹)
      | _ => (0, 0) : fourCellSquareMesh.EdgeForce) := rfl

private lemma neg_one_mulVec_euclid (v : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ((-1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v.ofLp) = -v := by
  ext k; simp [Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma homogeneousUniformForce_eq_edgeForceOfStress :
    homogeneousUniformForce =
      fourCellSquareMesh.edgeForceOfStress (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  funext ⟨e, _⟩
  rw [homogeneousUniformForce_def, PolygonalPackingMesh.edgeForceOfStress_apply,
    edgeLen_fourCell_all e, neg_one_mulVec_euclid, inner_neg_left, inner_neg_left,
    real_inner_self_eq_norm_sq, fourCellSquareMesh.norm_edgeNormal,
    fourCellSquareMesh.inner_edgeNormal_edgeTangent]
  ext <;> norm_num

/-- **Homogeneous Compression Force-Chain Non-Uniqueness**: on `fourCellSquareMesh` under
`-unitSquareOutwardNormal` with $s_T = 1$, primal coercivity and zero net load hold, `u = 0` is
primal optimal, and both `homogeneousUniformForce` and `homogeneousSparseForce` are dual feasible
(`μ = 0`), yet `homogeneousUniformForce` reconstructs `-I_2` on all $4$ cells while
`homogeneousSparseForce` induces a unique reconstructed stress family `σ_sparse` with
`σ_sparse 0 ≠ constBrokenRT0 4 (-1)` (zero traction on side `1` versus `(-1, 0)` under `-I_2`). -/
theorem fourCell_homogeneousCompression_nonunique_reconstructed_stress :
    Tendsto (fun u : {v : fourCellSquareMesh.CellDisp // fourCellSquareMesh.IsPrimalFeasible v} ↦
        fourCellSquareMesh.primalEnergy 1 (-unitSquareOutwardNormal) u.1)
      (Bornology.cobounded _) atTop ∧
    (∑ e ∈ fourCellSquareMesh.boundaryEdges, fourCellSquareMesh.edgeLen e •
        fourCellSquareMesh.edgeAvgLoad (-unitSquareOutwardNormal) e = 0) ∧
    fourCellSquareMesh.IsPrimalMinimizer 1 (-unitSquareOutwardNormal) 0 ∧
    fourCellSquareMesh.IsLagrangianDualFeasible 1 (-unitSquareOutwardNormal)
      homogeneousUniformForce 0 ∧
    fourCellSquareMesh.IsLagrangianDualFeasible 1 (-unitSquareOutwardNormal)
      homogeneousSparseForce 0 ∧
    (∀ c : Fin 4, IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex c)
      (fourCellSquareMesh.cellCenter_mem_interior c)
      (fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
        homogeneousUniformForce c) (constBrokenRT0 4 (-1)) 0) ∧
    ∃ (σ_sparse : Fin 4 → BrokenCellRT0 4) (p_sparse : Fin 4 → CellP0Space 4),
      (∀ c : Fin 4,
        IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex c)
          (fourCellSquareMesh.cellCenter_mem_interior c)
          (fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
            homogeneousSparseForce c) (σ_sparse c) (p_sparse c) ∧
        ∀ sp : BrokenCellRT0 4 × CellP0Space 4,
          IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex c)
            (fourCellSquareMesh.cellCenter_mem_interior c)
            (fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
              homogeneousSparseForce c) sp.1 sp.2 →
          sp = (σ_sparse c, p_sparse c)) ∧
      fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
        homogeneousSparseForce 0 (1 : Fin 4) = 0 ∧
      fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
        homogeneousUniformForce 0 (1 : Fin 4) = !₂[-1, 0] ∧
      σ_sparse 0 ≠ constBrokenRT0 4 (-1) ∧ σ_sparse ≠ fun _ ↦ constBrokenRT0 4 (-1) := by
  obtain ⟨_, _, hd_unif, hd_sparse⟩ :=
    PolygonalPackingMesh.exists_distinct_dual_fourCell_homogeneousCompression
  have hsymm_neg1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    ext r col; fin_cases r <;> fin_cases col <;> simp
  have hbdry_neg1 : ∀ e ∈ fourCellSquareMesh.boundaryEdges,
      fourCellSquareMesh.edgeAvgLoad (-unitSquareOutwardNormal) e =
        WithLp.toLp 2 ((-1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec
          (fourCellSquareMesh.edgeNormal e).ofLp) := fun e he ↦ by
    rw [PolygonalPackingMesh.edgeAvgLoad_neg_unitSquareOutwardNormal_fourCell e he,
      neg_one_mulVec_euclid]
  have hrec_unif := fourCellSquareMesh.constant_symm_stress_recovery (s_T := 1) zero_le_one
    hsymm_neg1 hbdry_neg1
    (fun e ↦ by
      rw [neg_one_mulVec_euclid, inner_neg_left, real_inner_self_eq_norm_sq,
        fourCellSquareMesh.norm_edgeNormal]; norm_num)
    (fun e ↦ by
      rw [neg_one_mulVec_euclid, inner_neg_left, fourCellSquareMesh.inner_edgeNormal_edgeTangent]
      norm_num)
  have hex_sparse : ∀ c : Fin 4, ∃! sp : BrokenCellRT0 4 × CellP0Space 4,
      IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex c)
        (fourCellSquareMesh.cellCenter_mem_interior c)
        (fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
          homogeneousSparseForce c) sp.1 sp.2 :=
    fun c ↦ existsUnique_isReconstructionSolution_of_odd_or_four
      (fourCellSquareMesh.cell_strictlyPosConvex c) (fourCellSquareMesh.cellCenter_mem_interior c)
      (Or.inr rfl) _
  let σ_sparse : Fin 4 → BrokenCellRT0 4 := fun c ↦ (hex_sparse c).choose.1
  let p_sparse : Fin 4 → CellP0Space 4 := fun c ↦ (hex_sparse c).choose.2
  let i₁ : Fin (fourCellSquareMesh.numVertices 0) := (1 : Fin 4)
  have htr_sp0 : fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
      homogeneousSparseForce 0 i₁ = 0 := by
    have he0 : fourCellSquareMesh.cellEdge 0 i₁ ∈ fourCellSquareMesh.interiorEdges := by decide
    rw [fourCellSquareMesh.cellBoundaryTraction_of_mem_interiorEdges _ _ 0 i₁ he0,
      PolygonalPackingMesh.interfaceNormalStress_def]
    have hval : homogeneousSparseForce ⟨fourCellSquareMesh.cellEdge 0 i₁, he0⟩ = (0, 0) := rfl
    rw [hval]; simp
  have htr_un0 : fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
      homogeneousUniformForce 0 i₁ = !₂[-1, 0] := by
    have hn01 : polygonOutwardNormal (fourCellSquareMesh.cellPolygon 0) i₁ = !₂[1, 0] :=
      fourCellSquareMesh.outwardNormal_minusCell (e := 0) (by decide) i₁ rfl
    rw [homogeneousUniformForce_eq_edgeForceOfStress,
      fourCellSquareMesh.cellBoundaryTraction_edgeForceOfStress (-1) hbdry_neg1 0 i₁,
      cellSideOutwardNormal_eq_polygonOutwardNormal, neg_one_mulVec_euclid, hn01]
    ext k; fin_cases k <;> simp
  have hne0 : σ_sparse 0 ≠ constBrokenRT0 4 (-1) := fun heq ↦ by
    have hsol_un : IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex 0)
        (fourCellSquareMesh.cellCenter_mem_interior 0)
        (fourCellSquareMesh.cellBoundaryTraction (-unitSquareOutwardNormal)
          homogeneousUniformForce 0) (constBrokenRT0 4 (-1)) 0 := by
      rw [homogeneousUniformForce_eq_edgeForceOfStress]; exact (hrec_unif.2.2.2.2 0).1
    have h1 : (σ_sparse 0 i₁).normalTrace _ _ _ = _ :=
      ((mem_cellRT0DirichletSet_iff _ _ _ _).mp (hex_sparse 0).choose_spec.1.1).2 i₁
    have h2 := ((mem_cellRT0DirichletSet_iff _ _ _ _).mp hsol_un.1).2 i₁
    rw [heq, h2, htr_sp0, htr_un0] at h1
    have h10 := congrFun h1 0; simp at h10
  refine ⟨PolygonalPackingMesh.tendsto_primalEnergy_fourCell_homogeneousCompression zero_lt_one,
    PolygonalPackingMesh.sum_bdryLoad_neg_unitSquareOutwardNormal_fourCell, hrec_unif.2.1,
    hd_unif, hd_sparse, fun c ↦ ?_, σ_sparse, p_sparse,
    fun c ↦ ⟨(hex_sparse c).choose_spec.1, (hex_sparse c).choose_spec.2⟩,
    htr_sp0, htr_un0, hne0, fun hfun ↦ hne0 (congrFun hfun 0)⟩
  rw [homogeneousUniformForce_eq_edgeForceOfStress]; exact (hrec_unif.2.2.2.2 c).1

/-! ### 4. Brick-Wall Shear Test and Rotational Torque Asymmetry -/

/-- Brick-wall shear boundary traction on $\partial (0, 1)^2$: $+\mathbf{e}_1$ along $x_2 = 1$,
$-\mathbf{e}_1$ along $x_2 = 0$, and $0$ elsewhere. -/
def shearBoundaryLoad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 1 = 1 then !₂[1, 0] else if x 1 = 0 then !₂[-1, 0] else 0

/-- Definitional unfolding of `shearBoundaryLoad`. -/
theorem shearBoundaryLoad_def (x : EuclideanSpace ℝ (Fin 2)) :
    shearBoundaryLoad x = if x 1 = 1 then !₂[1, 0] else if x 1 = 0 then !₂[-1, 0] else 0 := rfl

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] (M : PolygonalPackingMesh Cell Edge)

/-- Total external boundary midpoint torque around $\mathbf{x}_0$:
$\sum_{e \in \mathcal{E}^\partial} \mathrm{planarTorque}(\mathbf{x}_e - \mathbf{x}_0,
|e|\,\mathbf{g}_e)$. -/
def totalBoundaryTorque [DecidableEq Edge] (x₀ : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ e ∈ M.boundaryEdges, planarTorque (M.edgeMidpoint e - x₀) (M.edgeLen e • M.edgeAvgLoad g e)

/-- Definitional unfolding of `totalBoundaryTorque`. -/
theorem totalBoundaryTorque_def [DecidableEq Edge] (x₀ : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    M.totalBoundaryTorque x₀ g = ∑ e ∈ M.boundaryEdges,
      planarTorque (M.edgeMidpoint e - x₀) (M.edgeLen e • M.edgeAvgLoad g e) := rfl

end PolygonalPackingMesh

private lemma edgeAvgLoad_shearBoundaryLoad_twoCell (e : Fin 7)
    (he : e ∈ twoCellSquareMesh.boundaryEdges) :
    twoCellSquareMesh.edgeAvgLoad shearBoundaryLoad e =
      match e with | 1 | 4 => !₂[-1, 0] | 2 | 6 => !₂[1, 0] | _ => 0 := by
  refine twoCellSquareMesh.edgeAvgLoad_eq_of_eqOn_openSegment fun x hx ↦ ?_
  rw [openSegment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  obtain ⟨hs, he_end, _⟩ := twoCell_edges; rw [hs, he_end, shearBoundaryLoad_def]
  fin_cases e
  · exact False.elim ((twoCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  all_goals
    split_ifs <;> first | rfl | (exfalso; simp at *; done) | (exfalso; simp at *; linarith)

private lemma edgeAvgLoad_shearBoundaryLoad_fourCell (e : Fin 12)
    (he : e ∈ fourCellSquareMesh.boundaryEdges) :
    fourCellSquareMesh.edgeAvgLoad shearBoundaryLoad e =
      match e with | 4 | 6 => !₂[-1, 0] | 8 | 11 => !₂[1, 0] | _ => 0 := by
  refine fourCellSquareMesh.edgeAvgLoad_eq_of_eqOn_openSegment fun x hx ↦ ?_
  rw [openSegment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  obtain ⟨hs, he_end, _⟩ := fourCell_edges; rw [hs, he_end, shearBoundaryLoad_def]
  fin_cases e
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  all_goals
    split_ifs <;> first | rfl | (exfalso; simp at *; done) | (exfalso; simp at *; linarith)

private lemma edgeLen_twoCell_all (e : Fin 7) :
    twoCellSquareMesh.edgeLen e = match e with | 0 | 3 | 5 => 1 | _ => 2⁻¹ := by
  obtain ⟨hs, he, _⟩ := twoCell_edges; rw [PolygonalPackingMesh.edgeLen_def]
  have hpos : (0 : ℝ) ≤ match e with | 0 | 3 | 5 => 1 | _ => 2⁻¹ := by fin_cases e <;> norm_num
  refine (sq_eq_sq₀ dist_nonneg hpos).mp ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sq_sqrt (by positivity), hs, he]
  fin_cases e <;> norm_num

/-- On `twoCellSquareMesh`, `shearBoundaryLoad` exerts zero net external force. -/
theorem sum_bdryLoad_shearBoundaryLoad_twoCell :
    ∑ e ∈ twoCellSquareMesh.boundaryEdges,
      twoCellSquareMesh.edgeLen e • twoCellSquareMesh.edgeAvgLoad shearBoundaryLoad e = 0 := by
  have hb : twoCellSquareMesh.boundaryEdges = {1, 2, 3, 4, 5, 6} := by decide
  have ha := edgeAvgLoad_shearBoundaryLoad_twoCell
  rw [hb, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), ha 6 (by decide)]
  simp_rw [edgeLen_twoCell_all]; ext k; fin_cases k <;> simp

/-- On `fourCellSquareMesh`, `shearBoundaryLoad` exerts zero net external force. -/
theorem sum_bdryLoad_shearBoundaryLoad_fourCell :
    ∑ e ∈ fourCellSquareMesh.boundaryEdges,
      fourCellSquareMesh.edgeLen e • fourCellSquareMesh.edgeAvgLoad shearBoundaryLoad e = 0 := by
  have hb : fourCellSquareMesh.boundaryEdges = {4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have ha := edgeAvgLoad_shearBoundaryLoad_fourCell
  rw [hb, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ha 4 (by decide), ha 5 (by decide), ha 6 (by decide), ha 7 (by decide), ha 8 (by decide),
    ha 9 (by decide), ha 10 (by decide), ha 11 (by decide)]
  simp_rw [edgeLen_fourCell_all]; ext k; fin_cases k <;> simp

/-- On `twoCellSquareMesh`, `shearBoundaryLoad` produces net clockwise boundary torque `-1` around
`(1/2, 1/2)`. -/
theorem totalBoundaryTorque_shearBoundaryLoad_twoCell :
    twoCellSquareMesh.totalBoundaryTorque !₂[2⁻¹, 2⁻¹] shearBoundaryLoad = -1 := by
  have hb : twoCellSquareMesh.boundaryEdges = {1, 2, 3, 4, 5, 6} := by decide
  have ha := edgeAvgLoad_shearBoundaryLoad_twoCell; obtain ⟨hs, he, _⟩ := twoCell_edges
  rw [PolygonalPackingMesh.totalBoundaryTorque_def, hb, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ha 1 (by decide), ha 2 (by decide),
    ha 3 (by decide), ha 4 (by decide), ha 5 (by decide), ha 6 (by decide)]
  simp_rw [edgeLen_twoCell_all]
  simp [PolygonalPackingMesh.edgeMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, hs, he]; norm_num

/-- On `fourCellSquareMesh`, `shearBoundaryLoad` produces net clockwise boundary torque `-1` around
`(1/2, 1/2)`. -/
theorem totalBoundaryTorque_shearBoundaryLoad_fourCell :
    fourCellSquareMesh.totalBoundaryTorque !₂[2⁻¹, 2⁻¹] shearBoundaryLoad = -1 := by
  have hb : fourCellSquareMesh.boundaryEdges = {4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have ha := edgeAvgLoad_shearBoundaryLoad_fourCell; obtain ⟨hs, he, _⟩ := fourCell_edges
  rw [PolygonalPackingMesh.totalBoundaryTorque_def, hb, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ha 4 (by decide), ha 5 (by decide), ha 6 (by decide), ha 7 (by decide),
    ha 8 (by decide), ha 9 (by decide), ha 10 (by decide), ha 11 (by decide)]
  simp_rw [edgeLen_fourCell_all]
  simp [PolygonalPackingMesh.edgeMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, hs, he]; norm_num

/-- **Cell-Level Divergence-Free Rotational Moment Identity**: for any strictly positively convex
polygon `poly` with interior center `xc` and any divergence-free conforming $\mathbb{RT}_0$ stress
`σ ∈ cellRT0DirichletSet hpoly hxc bdryData` (`divCellRT0 hpoly hxc σ = 0`), the net boundary
midpoint torque around `xc` equals `-reconFormB hpoly hxc σ (fun _ ↦ 1)`. -/
theorem sum_planarTorque_eq_neg_reconFormB_of_divCellRT0_eq_zero {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {bdryData : Fin n → EuclideanSpace ℝ (Fin 2)} {σ : BrokenCellRT0 n}
    (hσ : σ ∈ cellRT0DirichletSet hpoly hxc bdryData) (hdiv : divCellRT0 hpoly hxc σ = 0) :
    ∑ i : Fin n, planarTorque (cellSideMidpoint poly i - xc) (poly.edgeLength i • bdryData i) =
      -reconFormB hpoly hxc σ (fun _ ↦ 1) := by
  have ha0 : reconFormA hpoly hxc σ σ = 0 := by rw [reconFormA_def, hdiv]; simp
  have hrow0 : ∀ i : Fin n, (σ i).rowDiv = 0 := fun i ↦ by
    rw [reconFormA_eq_sum] at ha0
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc j).le
        real_inner_self_nonneg).mp ha0 i (Finset.mem_univ i)
    exact congrArg WithLp.ofLp (inner_self_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left
      (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc i).ne'))
  have hσ_mem := (mem_cellRT0DirichletSet_iff hpoly hxc bdryData σ).mp hσ
  let Φ : Fin n → EuclideanSpace ℝ (Fin 2) := (cellRT0EdgeFluxEquiv hpoly hxc ⟨σ, hσ_mem.1⟩).2
  have hbd_eq : (cellRT0EdgeFluxEquiv hpoly hxc ⟨σ, hσ_mem.1⟩).1 = bdryData := by
    ext i k; exact congrFun (hσ_mem.2 i) k
  have hσ_symm : (⟨σ, hσ_mem.1⟩ : CellRT0Space hpoly hxc) =
      (cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, Φ) := by
    have hp : cellRT0EdgeFluxEquiv hpoly hxc ⟨σ, hσ_mem.1⟩ = (bdryData, Φ) := Prod.ext hbd_eq rfl
    rw [← hp, LinearEquiv.symm_apply_apply]
  have hσ_decomp : σ = ((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1 +
      ((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 := by
    have hpair : (bdryData, Φ) = (bdryData, (0 : Fin n → EuclideanSpace ℝ (Fin 2))) + (0, Φ) := by
      ext <;> simp
    exact congrArg Subtype.val (hσ_symm.trans (by rw [hpair, map_add]))
  have hbal : ∀ i : Fin n, poly.edgeLength i • bdryData i = Φ i - Φ (finRotate n i) := fun i ↦ by
    have hσi : σ i = fanTriangleRT0OfFluxes hpoly hxc i (bdryData i) (Φ i) (Φ (finRotate n i)) :=
      congrArg (fun z : CellRT0Space hpoly hxc ↦ z.1 i) hσ_symm
    have hd := hrow0 i; rw [hσi, rowDiv_fanTriangleRT0OfFluxes] at hd; ext k
    have hk := congrFun hd k
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hk
    have hlin := (mul_eq_zero.mp hk).resolve_left
      (inv_ne_zero (fanCellTriangle_volume_pos hpoly hxc i).ne')
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; linarith
  let r : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ poly i - xc
  let S_bdry : ℝ := ∑ i : Fin n,
    poly.edgeLength i * stdPlaneOrientation.areaForm (bdryData i) (r i + r (finRotate n i))
  have htorque_eq : (∑ i : Fin n,
      planarTorque (cellSideMidpoint poly i - xc) (poly.edgeLength i • bdryData i)) =
      -(2⁻¹ * S_bdry) := by
    dsimp only [S_bdry]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmid : cellSideMidpoint poly i - xc = (2⁻¹ : ℝ) • (r i + r (finRotate n i)) := by
      rw [cellSideMidpoint_def, midpoint_eq_smul_add]; simp only [r, invOf_eq_inv]; module
    rw [planarTorque_def, hmid, map_smul, map_smul, LinearMap.smul_apply,
      stdPlaneOrientation.areaForm_swap]
    simp only [smul_eq_mul]; ring
  have hS_flux : S_bdry = ∑ i : Fin n,
      stdPlaneOrientation.areaForm (Φ i) (r (finRotate n i) - r ((finRotate n).symm i)) := by
    have hterm : ∀ i : Fin n,
        poly.edgeLength i * stdPlaneOrientation.areaForm (bdryData i) (r i + r (finRotate n i)) =
          (stdPlaneOrientation.areaForm (Φ i) (r i) -
              stdPlaneOrientation.areaForm (Φ (finRotate n i)) (r (finRotate n i))) +
            stdPlaneOrientation.areaForm (Φ i) (r (finRotate n i)) -
            stdPlaneOrientation.areaForm (Φ (finRotate n i)) (r i) := fun i ↦ by
      have h1 : poly.edgeLength i *
          stdPlaneOrientation.areaForm (bdryData i) (r i + r (finRotate n i)) =
          stdPlaneOrientation.areaForm (poly.edgeLength i • bdryData i)
            (r i + r (finRotate n i)) := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [h1, hbal i, map_sub, LinearMap.sub_apply, map_add, map_add]; ring
    dsimp only [S_bdry]; simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hrot1 := Equiv.sum_comp (finRotate n) (fun j ↦ stdPlaneOrientation.areaForm (Φ j) (r j))
    have hrot2 : (∑ i : Fin n, stdPlaneOrientation.areaForm (Φ (finRotate n i)) (r i)) =
        ∑ j : Fin n, stdPlaneOrientation.areaForm (Φ j) (r ((finRotate n).symm j)) := by
      rw [← Equiv.sum_comp (finRotate n)
        (fun j ↦ stdPlaneOrientation.areaForm (Φ j) (r ((finRotate n).symm j)))]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.symm_apply_apply]
    rw [hrot1, sub_self, zero_add, hrot2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_sub _ _ _).symm
  have hB_add : reconFormB hpoly hxc σ (fun _ ↦ 1) =
      reconFormB hpoly hxc ((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1 (fun _ ↦ 1) +
        reconFormB hpoly hxc ((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 (fun _ ↦ 1) := by
    rw [hσ_decomp, reconFormB_eq_sum, reconFormB_eq_sum, reconFormB_eq_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Pi.add_apply, LocalMatrixRT0.add_constPart, Matrix.add_apply]; ring
  have hB1 : reconFormB hpoly hxc ((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1
      (fun _ ↦ 1) = 6⁻¹ * S_bdry := by
    rw [reconFormB_dirichletLift_eq]; dsimp only [S_bdry, r]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB2 : reconFormB hpoly hxc ((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 (fun _ ↦ 1) =
      3⁻¹ * S_bdry := by
    rw [reconFormB_zeroFlux_eq, hS_flux]
    have hz : ∀ i : Fin n, zeroFluxSkewVec poly xc (fun _ ↦ 1) i =
        (2 : ℝ) • (r (finRotate n i) - r ((finRotate n).symm i)) := fun i ↦ by
      rw [zeroFluxSkewVec_def]; dsimp only [r]; module
    simp_rw [hz, map_smul, smul_eq_mul, ← Finset.mul_sum]; ring
  rw [htorque_eq, hB_add, hB1, hB2]; ring

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge] (M : PolygonalPackingMesh Cell Edge)

private lemma sum_cell_planarTorque_eq_totalBoundaryTorque [DecidableEq Edge] [DecidableEq Cell]
    {s_T : ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {f : M.EdgeForce}
    (hdual : M.IsLagrangianDualFeasible s_T g f 0) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∑ c : Cell, ∑ i : Fin (M.numVertices c),
      planarTorque (cellSideMidpoint (M.cellPolygon c) i - M.cellCenter c)
        ((M.cellPolygon c).edgeLength i • M.cellBoundaryTraction g f c i)) =
      M.totalBoundaryTorque x₀ g := by
  have hcell : ∀ c : Cell,
      (∑ i : Fin (M.numVertices c),
        planarTorque (cellSideMidpoint (M.cellPolygon c) i - M.cellCenter c)
          ((M.cellPolygon c).edgeLength i • M.cellBoundaryTraction g f c i)) =
      (∑ e : M.interiorEdges, planarTorque (M.edgeMidpoint e.1 - x₀)
        (M.edgeLen e.1 • M.interfaceNormalStress f c e)) +
      ∑ e ∈ M.boundaryEdges, if M.bdryCell e = c then
        planarTorque (M.edgeMidpoint e - x₀) (M.edgeLen e • M.edgeAvgLoad g e) else 0 := fun c ↦ by
    have hbal := M.sum_edgeLength_smul_cellBoundaryTraction_eq_zero_of_dualFeasible hdual c
    have hdiff : ∀ i : Fin (M.numVertices c),
        planarTorque (cellSideMidpoint (M.cellPolygon c) i - M.cellCenter c)
          ((M.cellPolygon c).edgeLength i • M.cellBoundaryTraction g f c i) =
        planarTorque (M.edgeMidpoint (M.cellEdge c i) - x₀)
          (M.edgeLen (M.cellEdge c i) • M.cellBoundaryTraction g f c i) -
        planarTorque (M.cellCenter c - x₀)
          ((M.cellPolygon c).edgeLength i • M.cellBoundaryTraction g f c i) := fun i ↦ by
      rw [M.cellSideMidpoint_cellPolygon c i, M.edgeLen_cellEdge c i,
        planarTorque_def, planarTorque_def, planarTorque_def]
      have hsub : M.edgeMidpoint (M.cellEdge c i) - M.cellCenter c =
          (M.edgeMidpoint (M.cellEdge c i) - x₀) - (M.cellCenter c - x₀) := by abel
      rw [hsub, map_sub, LinearMap.sub_apply]
    simp_rw [hdiff, Finset.sum_sub_distrib, planarTorque_def, ← map_sum, hbal, map_zero, sub_zero,
      ← planarTorque_def]
    have hlhs : ∀ i : Fin (M.numVertices c),
        planarTorque (M.edgeMidpoint (M.cellEdge c i) - x₀)
          (M.edgeLen (M.cellEdge c i) • M.cellBoundaryTraction g f c i) =
        if he : M.cellEdge c i ∈ M.interiorEdges then
          planarTorque (M.edgeMidpoint (M.cellEdge c i) - x₀)
            (M.edgeLen (M.cellEdge c i) • M.interfaceNormalStress f c ⟨M.cellEdge c i, he⟩)
        else planarTorque (M.edgeMidpoint (M.cellEdge c i) - x₀)
          (M.edgeLen (M.cellEdge c i) • M.edgeAvgLoad g (M.cellEdge c i)) := fun i ↦ by
      rw [cellBoundaryTraction_def]; split_ifs <;> rfl
    simp_rw [hlhs]
    exact M.sum_cellSide_split c
      (fun e ↦ planarTorque (M.edgeMidpoint e.1 - x₀)
        (M.edgeLen e.1 • M.interfaceNormalStress f c e))
      (fun e ↦ planarTorque (M.edgeMidpoint e - x₀) (M.edgeLen e • M.edgeAvgLoad g e))
      fun e hex ↦ by
        rw [interfaceNormalStress_def, cellOutwardNormal_def,
          dite_eq_right_iff.mpr fun h ↦ (hex h).elim, inner_zero_left, zero_smul, smul_zero,
          smul_zero, planarTorque_def, map_zero]
  simp_rw [hcell, Finset.sum_add_distrib]
  have hint0 : (∑ c : Cell, ∑ e : M.interiorEdges,
      planarTorque (M.edgeMidpoint e.1 - x₀)
        (M.edgeLen e.1 • M.interfaceNormalStress f c e)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    simp_rw [planarTorque_def, ← map_sum, ← Finset.smul_sum]
    have hsum0 : ∑ c : Cell, M.interfaceNormalStress f c e = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (M.minusCell e.1)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨(M.minusCell_ne_plusCell e.1 e.2).symm, Finset.mem_univ _⟩),
        Finset.sum_eq_zero (fun c hc ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
          have hnot : ¬ ∃ i, M.cellEdge c i = e.1 := by
            rw [M.mem_cellEdge_interior_iff e.2]; exact not_or.mpr ⟨hc.2, hc.1⟩
          rw [interfaceNormalStress_def, cellOutwardNormal_def,
            dite_eq_right_iff.mpr fun h ↦ (hnot h).elim, inner_zero_left, zero_smul, smul_zero]),
        add_zero, add_comm, M.interfaceNormalStress_plusCell_add_minusCell f e]
    rw [hsum0, smul_zero, map_zero]
  rw [hint0, zero_add, Finset.sum_comm, totalBoundaryTorque_def]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

/-- **Global Torque-to-Skew-Symmetry Balance Identity**: for any dual-feasible `(f, 0)` and any
cellwise divergence-free conforming $\mathbb{RT}_0$ stresses `σ c` matching
`M.cellBoundaryTraction g f c`, `M.totalBoundaryTorque x₀ g = -∑ c, reconFormB ... (σ c) 1`. -/
theorem totalBoundaryTorque_eq_neg_sum_reconFormB_of_div_zero [DecidableEq Edge] [DecidableEq Cell]
    {s_T : ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {f : M.EdgeForce}
    (hdual : M.IsLagrangianDualFeasible s_T g f 0) (x₀ : EuclideanSpace ℝ (Fin 2))
    {σ : ∀ c : Cell, BrokenCellRT0 (M.numVertices c)}
    (hdir : ∀ c : Cell, σ c ∈ cellRT0DirichletSet
      (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (M.cellBoundaryTraction g f c))
    (hdiv : ∀ c : Cell,
      divCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (σ c) = 0) :
    M.totalBoundaryTorque x₀ g =
      -∑ c : Cell, reconFormB (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
        (σ c) (fun _ ↦ 1) := by
  rw [← M.sum_cell_planarTorque_eq_totalBoundaryTorque hdual x₀, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ sum_planarTorque_eq_neg_reconFormB_of_divCellRT0_eq_zero
    (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (hdir c) (hdiv c)

/-- **Obstruction to Simultaneously Divergence-Free and Weakly Symmetric Reconstructed Stress**:
whenever `M.totalBoundaryTorque x₀ g ≠ 0`, no dual-feasible `(f, 0)` admits cellwise conforming
$\mathbb{RT}_0$ stresses that are both divergence-free and weakly symmetric on all cells. -/
theorem not_forall_div_zero_and_reconFormB_zero_of_torque_ne_zero
    [DecidableEq Edge] [DecidableEq Cell] {s_T : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (htorque : M.totalBoundaryTorque x₀ g ≠ 0) {f : M.EdgeForce}
    (hdual : M.IsLagrangianDualFeasible s_T g f 0)
    {σ : ∀ c : Cell, BrokenCellRT0 (M.numVertices c)}
    (hdir : ∀ c : Cell, σ c ∈ cellRT0DirichletSet
      (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (M.cellBoundaryTraction g f c)) :
    ¬ ((∀ c : Cell,
          divCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (σ c) = 0) ∧
        (∀ c : Cell, reconFormB (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c)
          (σ c) (fun _ ↦ 1) = 0)) := by
  rintro ⟨hdiv, hsymm⟩; apply htorque
  rw [M.totalBoundaryTorque_eq_neg_sum_reconFormB_of_div_zero hdual x₀ hdir hdiv,
    Finset.sum_eq_zero fun c _ ↦ hsymm c, neg_zero]

/-- **Forced Skew-Symmetry ($\sigma_{12} \neq \sigma_{21}$) of Divergence-Free Stresses under
Nonzero Boundary Torque**: whenever `M.totalBoundaryTorque x₀ g ≠ 0`, every cellwise divergence-free
conforming $\mathbb{RT}_0$ stress family matching a dual-feasible `(f, 0)` satisfies
`(σ c i).constPart 0 1 ≠ (σ c i).constPart 1 0` on some cell and fan triangle. -/
theorem exists_stress_asymmetry_of_div_zero_of_torque_ne_zero
    [DecidableEq Edge] [DecidableEq Cell] {s_T : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (htorque : M.totalBoundaryTorque x₀ g ≠ 0) {f : M.EdgeForce}
    (hdual : M.IsLagrangianDualFeasible s_T g f 0)
    {σ : ∀ c : Cell, BrokenCellRT0 (M.numVertices c)}
    (hdir : ∀ c : Cell, σ c ∈ cellRT0DirichletSet
      (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (M.cellBoundaryTraction g f c))
    (hdiv : ∀ c : Cell,
      divCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (σ c) = 0) :
    ∃ (c : Cell) (i : Fin (M.numVertices c)),
      (σ c i).constPart 0 1 ≠ (σ c i).constPart 1 0 := by
  by_contra hall; push Not at hall
  refine M.not_forall_div_zero_and_reconFormB_zero_of_torque_ne_zero htorque hdual hdir ⟨hdiv, ?_⟩
  intro c; rw [reconFormB_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hall c i, sub_self, mul_zero]

/-- **Forced Nonzero Divergence Residual of Weakly Symmetric Mixed Solutions under Nonzero Boundary
Torque**: whenever `M.totalBoundaryTorque x₀ g ≠ 0` and `(σ c, p c)` solves
`IsReconstructionSolution` on every cell for a dual-feasible `(f, 0)`, some cell has
`divCellRT0 ... (σ c) ≠ 0`. -/
theorem exists_divCellRT0_ne_zero_of_isReconstructionSolution_of_torque_ne_zero
    [DecidableEq Edge] [DecidableEq Cell] {s_T : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (htorque : M.totalBoundaryTorque x₀ g ≠ 0) {f : M.EdgeForce}
    (hdual : M.IsLagrangianDualFeasible s_T g f 0)
    {σ : ∀ c : Cell, BrokenCellRT0 (M.numVertices c)}
    {p : ∀ c : Cell, CellP0Space (M.numVertices c)}
    (hsol : ∀ c : Cell, IsReconstructionSolution (M.cell_strictlyPosConvex c)
      (M.cellCenter_mem_interior c) (M.cellBoundaryTraction g f c) (σ c) (p c)) :
    ∃ c : Cell,
      divCellRT0 (M.cell_strictlyPosConvex c) (M.cellCenter_mem_interior c) (σ c) ≠ 0 := by
  by_contra hdiv_all; push Not at hdiv_all
  exact M.not_forall_div_zero_and_reconFormB_zero_of_torque_ne_zero htorque hdual
    (fun c ↦ (hsol c).1) ⟨hdiv_all, fun c ↦ (hsol c).2.2 (fun _ ↦ 1)⟩

end PolygonalPackingMesh

private lemma mulVec_shearAsymmMatrix (v : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ((!![(0 : ℝ), 1; 0, 0]).mulVec v.ofLp) = !₂[v 1, 0] := by
  ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Shear Test Torque Asymmetry on `twoCellSquareMesh`**: `shearBoundaryLoad` has zero net force
and boundary torque `-1`, admits the dual-feasible equilibrium `f = 0` for all $0 \le s_T$
(realized by the divergence-free asymmetric stress `constBrokenRT0 4 !![0, 1; 0, 0]`), and for
every dual-feasible `(f, 0)`, every cellwise divergence-free conforming stress has $\sigma_{12}
\neq \sigma_{21}$ while every cellwise `IsReconstructionSolution` has nonzero divergence on some
cell. -/
theorem shear_test_twoCell_obstruction_and_asymmetry {s_T : ℝ} (hs : 0 ≤ s_T) :
    twoCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad 0 0 ∧
    (∀ c : Fin 2, constBrokenRT0 4 !![(0 : ℝ), 1; 0, 0] ∈ cellRT0DirichletSet
      (twoCellSquareMesh.cell_strictlyPosConvex c) (twoCellSquareMesh.cellCenter_mem_interior c)
      (twoCellSquareMesh.cellBoundaryTraction shearBoundaryLoad 0 c)) ∧
    (∀ {f : twoCellSquareMesh.EdgeForce},
      twoCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad f 0 →
      ∀ {σ : Fin 2 → BrokenCellRT0 4},
        (∀ c : Fin 2, σ c ∈ cellRT0DirichletSet (twoCellSquareMesh.cell_strictlyPosConvex c)
          (twoCellSquareMesh.cellCenter_mem_interior c)
          (twoCellSquareMesh.cellBoundaryTraction shearBoundaryLoad f c)) →
        (∀ c : Fin 2, divCellRT0 (twoCellSquareMesh.cell_strictlyPosConvex c)
          (twoCellSquareMesh.cellCenter_mem_interior c) (σ c) = 0) →
        ∃ (c : Fin 2) (i : Fin 4), (σ c i).constPart 0 1 ≠ (σ c i).constPart 1 0) ∧
    (∀ {f : twoCellSquareMesh.EdgeForce},
      twoCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad f 0 →
      ∀ {σ : Fin 2 → BrokenCellRT0 4} {p : Fin 2 → CellP0Space 4},
        (∀ c : Fin 2, IsReconstructionSolution (twoCellSquareMesh.cell_strictlyPosConvex c)
          (twoCellSquareMesh.cellCenter_mem_interior c)
          (twoCellSquareMesh.cellBoundaryTraction shearBoundaryLoad f c) (σ c) (p c)) →
        ∃ c : Fin 2, divCellRT0 (twoCellSquareMesh.cell_strictlyPosConvex c)
          (twoCellSquareMesh.cellCenter_mem_interior c) (σ c) ≠ 0) := by
  have htorque_ne : twoCellSquareMesh.totalBoundaryTorque !₂[2⁻¹, 2⁻¹] shearBoundaryLoad ≠ 0 := by
    rw [totalBoundaryTorque_shearBoundaryLoad_twoCell]; norm_num
  obtain ⟨_, _, hn⟩ := twoCell_edges
  have h0_eq : (0 : twoCellSquareMesh.EdgeForce) =
      twoCellSquareMesh.edgeForceOfStress !![(0 : ℝ), 1; 0, 0] := by
    funext ⟨e, he⟩; obtain rfl : e = 0 := Finset.mem_singleton.mp he
    rw [PolygonalPackingMesh.edgeForceOfStress_apply, mulVec_shearAsymmMatrix, hn]
    ext <;> simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hbdry_S : ∀ e ∈ twoCellSquareMesh.boundaryEdges,
      twoCellSquareMesh.edgeAvgLoad shearBoundaryLoad e =
        WithLp.toLp 2 ((!![(0 : ℝ), 1; 0, 0]).mulVec (twoCellSquareMesh.edgeNormal e).ofLp) := by
    intro e he; rw [edgeAvgLoad_shearBoundaryLoad_twoCell e he, mulVec_shearAsymmMatrix, hn]
    fin_cases e
    · exact False.elim ((twoCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    all_goals ext k; fin_cases k <;> simp
  have hdual0 : twoCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad 0 0 := by
    rw [h0_eq]; exact twoCellSquareMesh.isLagrangianDualFeasible_edgeForceOfStress hbdry_S
      (fun ⟨e, he⟩ ↦ by
        obtain rfl : e = 0 := Finset.mem_singleton.mp he
        rw [mulVec_shearAsymmMatrix, hn]; simp [PiLp.inner_apply, Fin.sum_univ_two])
      (fun ⟨e, he⟩ ↦ by
        obtain rfl : e = 0 := Finset.mem_singleton.mp he
        rw [mulVec_shearAsymmMatrix, hn]; simpa [PiLp.inner_apply, Fin.sum_univ_two] using hs)
  refine ⟨hdual0, fun c ↦ ?_,
    fun hdual _ hdir hdiv ↦ twoCellSquareMesh.exists_stress_asymmetry_of_div_zero_of_torque_ne_zero
      htorque_ne hdual hdir hdiv,
    fun hdual _ _ hsol ↦
      twoCellSquareMesh.exists_divCellRT0_ne_zero_of_isReconstructionSolution_of_torque_ne_zero
        htorque_ne hdual hsol⟩
  have htr : twoCellSquareMesh.cellBoundaryTraction shearBoundaryLoad 0 c = fun i ↦ WithLp.toLp 2
      ((!![(0 : ℝ), 1; 0, 0]).mulVec
        (cellSideOutwardNormal (twoCellSquareMesh.cellPolygon c) i).ofLp) := by
    rw [h0_eq]; exact funext (twoCellSquareMesh.cellBoundaryTraction_edgeForceOfStress _ hbdry_S c)
  rw [htr]; exact constBrokenRT0_mem_cellRT0DirichletSet
    (twoCellSquareMesh.cell_strictlyPosConvex c) (twoCellSquareMesh.cellCenter_mem_interior c) _

/-- Horizontal bed-joint shear force field on `fourCellSquareMesh` mobilizing tangential friction
$-1/2$ across horizontal internal edges `2` and `3`. -/
def shearHorizontalForce : fourCellSquareMesh.EdgeForce :=
  fun e ↦ match e.1 with | 2 | 3 => (0, -2⁻¹) | _ => (0, 0)

/-- Definitional unfolding of `shearHorizontalForce`. -/
theorem shearHorizontalForce_def :
    shearHorizontalForce =
      (fun e ↦ match e.1 with | 2 | 3 => (0, -2⁻¹) | _ => (0, 0) : fourCellSquareMesh.EdgeForce) :=
  rfl

/-- **Shear Test Torque Asymmetry on `fourCellSquareMesh`**: `shearBoundaryLoad` has zero net force
and boundary torque `-1`, admits the dual-feasible bed-joint shear equilibrium
`shearHorizontalForce` whenever $1 \le s_T$ (realized by the divergence-free asymmetric stress
`constBrokenRT0 4 !![0, 1; 0, 0]`), and for every dual-feasible `(f, 0)`, every cellwise
divergence-free conforming stress has $\sigma_{12} \neq \sigma_{21}$ while every cellwise
`IsReconstructionSolution` has nonzero divergence on some cell. -/
theorem shear_test_fourCell_obstruction_and_asymmetry {s_T : ℝ} (hs : 1 ≤ s_T) :
    fourCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad shearHorizontalForce 0 ∧
    (∀ c : Fin 4, constBrokenRT0 4 !![(0 : ℝ), 1; 0, 0] ∈ cellRT0DirichletSet
      (fourCellSquareMesh.cell_strictlyPosConvex c) (fourCellSquareMesh.cellCenter_mem_interior c)
      (fourCellSquareMesh.cellBoundaryTraction shearBoundaryLoad shearHorizontalForce c)) ∧
    (∀ {f : fourCellSquareMesh.EdgeForce},
      fourCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad f 0 →
      ∀ {σ : Fin 4 → BrokenCellRT0 4},
        (∀ c : Fin 4, σ c ∈ cellRT0DirichletSet (fourCellSquareMesh.cell_strictlyPosConvex c)
          (fourCellSquareMesh.cellCenter_mem_interior c)
          (fourCellSquareMesh.cellBoundaryTraction shearBoundaryLoad f c)) →
        (∀ c : Fin 4, divCellRT0 (fourCellSquareMesh.cell_strictlyPosConvex c)
          (fourCellSquareMesh.cellCenter_mem_interior c) (σ c) = 0) →
        ∃ (c : Fin 4) (i : Fin 4), (σ c i).constPart 0 1 ≠ (σ c i).constPart 1 0) ∧
    (∀ {f : fourCellSquareMesh.EdgeForce},
      fourCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad f 0 →
      ∀ {σ : Fin 4 → BrokenCellRT0 4} {p : Fin 4 → CellP0Space 4},
        (∀ c : Fin 4, IsReconstructionSolution (fourCellSquareMesh.cell_strictlyPosConvex c)
          (fourCellSquareMesh.cellCenter_mem_interior c)
          (fourCellSquareMesh.cellBoundaryTraction shearBoundaryLoad f c) (σ c) (p c)) →
        ∃ c : Fin 4, divCellRT0 (fourCellSquareMesh.cell_strictlyPosConvex c)
          (fourCellSquareMesh.cellCenter_mem_interior c) (σ c) ≠ 0) := by
  have htorque_ne : fourCellSquareMesh.totalBoundaryTorque !₂[2⁻¹, 2⁻¹] shearBoundaryLoad ≠ 0 := by
    rw [totalBoundaryTorque_shearBoundaryLoad_fourCell]; norm_num
  obtain ⟨_, _, hn⟩ := fourCell_edges
  have hsh_eq : shearHorizontalForce =
      fourCellSquareMesh.edgeForceOfStress !![(0 : ℝ), 1; 0, 0] := by
    funext ⟨e, he⟩
    rw [shearHorizontalForce_def, PolygonalPackingMesh.edgeForceOfStress_apply,
      edgeLen_fourCell_all e, mulVec_shearAsymmMatrix, PolygonalPackingMesh.edgeTangent_def, hn]
    fin_cases e <;> first
      | { ext <;> simp [quarterTurn_eq, PiLp.inner_apply, Fin.sum_univ_two] }
      | exact False.elim ((by revert he; decide) : False)
  have hbdry_S : ∀ e ∈ fourCellSquareMesh.boundaryEdges,
      fourCellSquareMesh.edgeAvgLoad shearBoundaryLoad e =
        WithLp.toLp 2 ((!![(0 : ℝ), 1; 0, 0]).mulVec (fourCellSquareMesh.edgeNormal e).ofLp) := by
    intro e he; rw [edgeAvgLoad_shearBoundaryLoad_fourCell e he, mulVec_shearAsymmMatrix, hn]
    fin_cases e
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
    all_goals ext k; fin_cases k <;> simp
  have hdual_sh : fourCellSquareMesh.IsLagrangianDualFeasible s_T shearBoundaryLoad
      shearHorizontalForce 0 := by
    rw [hsh_eq]; exact fourCellSquareMesh.isLagrangianDualFeasible_edgeForceOfStress hbdry_S
      (fun ⟨e, _⟩ ↦ by
        rw [mulVec_shearAsymmMatrix, hn]
        fin_cases e <;> simp [PiLp.inner_apply, Fin.sum_univ_two])
      (fun ⟨e, _⟩ ↦ by
        rw [mulVec_shearAsymmMatrix, PolygonalPackingMesh.edgeTangent_def, hn]
        fin_cases e <;> { simp [quarterTurn_eq, PiLp.inner_apply, Fin.sum_univ_two]; linarith })
  refine ⟨hdual_sh, fun c ↦ ?_,
    fun hdual _ hdir hdiv ↦ fourCellSquareMesh.exists_stress_asymmetry_of_div_zero_of_torque_ne_zero
      htorque_ne hdual hdir hdiv,
    fun hdual _ _ hsol ↦
      fourCellSquareMesh.exists_divCellRT0_ne_zero_of_isReconstructionSolution_of_torque_ne_zero
        htorque_ne hdual hsol⟩
  have htr : fourCellSquareMesh.cellBoundaryTraction shearBoundaryLoad shearHorizontalForce c =
      fun i ↦ WithLp.toLp 2 ((!![(0 : ℝ), 1; 0, 0]).mulVec
        (cellSideOutwardNormal (fourCellSquareMesh.cellPolygon c) i).ofLp) := by
    rw [hsh_eq]
    exact funext (fourCellSquareMesh.cellBoundaryTraction_edgeForceOfStress _ hbdry_S c)
  rw [htr]; exact constBrokenRT0_mem_cellRT0DirichletSet
    (fourCellSquareMesh.cell_strictlyPosConvex c) (fourCellSquareMesh.cellCenter_mem_interior c) _

end

end Papers.arxiv_2510_13021
