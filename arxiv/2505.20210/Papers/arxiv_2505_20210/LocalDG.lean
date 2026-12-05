module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20210.BrokenMesh

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local Discontinuous Galerkin Method, Discrete Gradients, and Primal Equivalence

Formalization under standard Lean axioms of the Local Discontinuous Galerkin (LDG) diffusion
discretization, alternating numerical fluxes, discrete gradient equivalence, and primal bilinear
equivalence from Kun Huang, Irene M. Gamba, and Chi-Wang Shu, *"A structure-preserving multiscale
solver for particle-wave interaction in non-uniform magnetized plasmas"*, `arXiv:2505.20210v1`.

## Main declarations

* `Papers.arxiv_2505_20210.altFluxZ`, `Papers.arxiv_2505_20210.altFluxF`,
  `Papers.arxiv_2505_20210.discreteGradU`, `Papers.arxiv_2505_20210.discreteGradD`:
  alternating numerical fluxes and Riesz-characterized discrete gradient operators
  $(\nabla\varphi)_u$ and $(\nabla\varphi)_d$.
* `Papers.arxiv_2505_20210.discreteGradU_eq_discreteGradD`,
  `Papers.arxiv_2505_20210.exists_discreteGradU_ne_discreteGradD_of_u_zero`: equality
  $(\nabla\varphi)_u = (\nabla\varphi)_d$ for every non-characteristic reference vector
  $\mathbf{u}$ (`∀ k, u k ≠ 0`), together with a two-cell counterexample at $\mathbf{u} = 0$.
* `Papers.arxiv_2505_20210.LDGWeakForm`,
  `Papers.arxiv_2505_20210.ldgWeakForm_iff_primalBilinearForm`,
  `Papers.arxiv_2505_20210.exists_aux_ldgWeakForm_iff_primalBilinearForm`: equivalence between
  the three-equation LDG weak formulation with homogeneous Neumann boundary conditions and the
  symmetric primal bilinear form $(\partial_t f, \varphi)_\Omega +
  ((\nabla f)_d, D \cdot (\nabla\varphi)_d)_\Omega = 0$.

## Source correspondence

* `arXiv:2505.20210v1`, Section 5.1, Eq. (`weakform-ldg`), lines 542–551: `LDGWeakForm`.
* `arXiv:2505.20210v1`, Section 5.1, Eqs. (`Zflux`)–(`fflux`), lines 554–566: `altFluxZ`,
  `altFluxF`.
* `arXiv:2505.20210v1`, Section 5.1, Definition 4 (`discretegrad`), lines 568–580: `discreteGradU`,
  `discreteGradD`.
* `arXiv:2505.20210v1`, Section 5.1, Proposition 2 (`u_equiv_d`), lines 583–607:
  `discreteGradU_eq_discreteGradD`, `exists_discreteGradU_ne_discreteGradD_of_u_zero`.
* `arXiv:2505.20210v1`, Section 5.1, Theorem 4, lines 611–638:
  `ldgWeakForm_iff_primalBilinearForm`, `exists_aux_ldgWeakForm_iff_primalBilinearForm`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_2505_20210

/-! ### 4. Interior/boundary faces, alternating fluxes, and discrete gradient operators -/

/-- Predicate asserting that `(idx, k, side)` lies in the interior $\partial R \setminus \Gamma$
of $\Omega$. -/
def isInteriorFace {d : ℕ} (M : RectMesh d) (idx : CellIdx M) (k : Fin d) : FaceSide → Prop
  | .lower => 0 < (idx k).val
  | .upper => (idx k).val + 1 < M.N k

instance {d : ℕ} (M : RectMesh d) (idx : CellIdx M) (k : Fin d) (side : FaceSide) :
    Decidable (isInteriorFace M idx k side) := by
  cases side <;> dsimp [isInteriorFace] <;> infer_instance

/-- Neighboring cell index across `(idx, k, side)` (equal to `idx` on exterior boundary faces). -/
def neighborCellIdx {d : ℕ} (M : RectMesh d) (idx : CellIdx M) (k : Fin d) :
    FaceSide → CellIdx M
  | .lower =>
      if _h : 0 < (idx k).val then
        Function.update idx k ⟨(idx k).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (idx k).isLt⟩
      else idx
  | .upper =>
      if h : (idx k).val + 1 < M.N k then
        Function.update idx k ⟨(idx k).val + 1, h⟩
      else idx

@[simp, grind =] theorem neighborCellIdx_lower_of_pos {d : ℕ} (M : RectMesh d) (idx : CellIdx M)
    (k : Fin d) (h : 0 < (idx k).val) :
    neighborCellIdx M idx k .lower =
      Function.update idx k ⟨(idx k).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (idx k).isLt⟩ :=
  dite_eq_left h

@[simp, grind =] theorem neighborCellIdx_upper_of_lt {d : ℕ} (M : RectMesh d) (idx : CellIdx M)
    (k : Fin d) (h : (idx k).val + 1 < M.N k) :
    neighborCellIdx M idx k .upper = Function.update idx k ⟨(idx k).val + 1, h⟩ :=
  dite_eq_left h

/-- Alternating vector numerical flux $\widehat{Z}$: interior trace $Z^-$ when
$\mathbf{n}^- \cdot \mathbf{u} > 0$, exterior trace $Z^+$ otherwise. -/
noncomputable def altFluxZ {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (Z : BrokenVecQSpace M deg)
    (idx : CellIdx M) (k : Fin d) (side : FaceSide)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  if 0 < RectMesh.faceSign side * u k then
    (Z j).evalCell idx x
  else
    (Z j).evalCell (neighborCellIdx M idx k side) x

theorem altFluxZ_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (Z : BrokenVecQSpace M deg)
    (idx : CellIdx M) (k : Fin d) (side : FaceSide)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    altFluxZ M u Z idx k side x j =
      if 0 < RectMesh.faceSign side * u k then (Z j).evalCell idx x
      else (Z j).evalCell (neighborCellIdx M idx k side) x := rfl

/-- Alternating scalar numerical flux $\widehat{f}$: interior trace $f^-$ when
$\mathbf{n}^- \cdot \mathbf{u} < 0$ or on $\partial\Omega$, exterior trace $f^+$ otherwise. -/
noncomputable def altFluxF {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (f : BrokenQSpace M deg)
    (idx : CellIdx M) (k : Fin d) (side : FaceSide)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if RectMesh.faceSign side * u k < 0 ∨ ¬ isInteriorFace M idx k side then
    f.evalCell idx x
  else
    f.evalCell (neighborCellIdx M idx k side) x

theorem altFluxF_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (f : BrokenQSpace M deg)
    (idx : CellIdx M) (k : Fin d) (side : FaceSide)
    (x : EuclideanSpace ℝ (Fin d)) :
    altFluxF M u f idx k side x =
      if RectMesh.faceSign side * u k < 0 ∨ ¬ isInteriorFace M idx k side then
        f.evalCell idx x
      else
        f.evalCell (neighborCellIdx M idx k side) x := rfl

@[simp] theorem altFluxF_of_boundary {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (f : BrokenQSpace M deg)
    {idx : CellIdx M} {k : Fin d} {side : FaceSide} (hb : ¬ isInteriorFace M idx k side)
    (x : EuclideanSpace ℝ (Fin d)) :
    altFluxF M u f idx k side x = f.evalCell idx x := by
  simp [altFluxF_def, hb]

/-- Broken volume gradient pairing $\sum_R (\nabla\varphi, V)_R$. -/
noncomputable def brokenGradPairing {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∫ x in M.cell idx, ∑ k : Fin d, φ.gradCell idx k x * (V k).evalCell idx x

/-- Broken volume divergence pairing $\sum_R (\varphi, \nabla \cdot V)_R$. -/
noncomputable def brokenDivPairing {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∫ x in M.cell idx, φ.evalCell idx x * divCell V idx x

theorem brokenDivPairing_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    brokenDivPairing M φ V =
      ∑ idx : CellIdx M, ∫ x in M.cell idx, φ.evalCell idx x * divCell V idx x := rfl

/-- Interior face pairing
$\sum_R \langle \varphi^- \mathbf{n}^-, \widehat{V} \rangle_{\partial R \setminus \Gamma}$. -/
noncomputable def interiorFluxPairingZ {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∑ k : Fin d, ∑ side : FaceSide,
    if isInteriorFace M idx k side then
      RectMesh.faceSign side *
        ∫ y in M.faceDomain idx k,
          φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            altFluxZ M u V idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) k
    else 0

/-- Element boundary pairing
$\sum_R \langle \widehat{\varphi}, V^- \cdot \mathbf{n}^- \rangle_{\partial R}$. -/
noncomputable def boundaryFluxPairingF {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∑ k : Fin d, ∑ side : FaceSide,
    RectMesh.faceSign side *
      ∫ y in M.faceDomain idx k,
        altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
          (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)

theorem boundaryFluxPairingF_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    boundaryFluxPairingF M u φ V =
      ∑ idx : CellIdx M, ∑ k : Fin d, ∑ side : FaceSide,
        RectMesh.faceSign side *
          ∫ y in M.faceDomain idx k,
            altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) := rfl

lemma continuous_slice_evalCell {d : ℕ} {deg : Fin d → ℕ} {M : RectMesh d}
    (φ : BrokenQSpace M deg) (idx : CellIdx M) (k : Fin d) (c : ℝ) :
    Continuous (fun y : {j : Fin d // j ≠ k} → ℝ ↦
      φ.evalCell idx (RectMesh.slicePoint k c y)) := by
  refine (continuous_mvPoly_eval_eucl _).comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_))
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceDIte]; exact continuous_const
  · simp only [hjk, ↓reduceDIte]
    exact continuous_apply (⟨j, hjk⟩ : {j : Fin d // j ≠ k})

lemma continuous_slice_altFluxZ {d : ℕ} {deg : Fin d → ℕ} {M : RectMesh d}
    (u : EuclideanSpace ℝ (Fin d)) (V : BrokenVecQSpace M deg)
    (idx : CellIdx M) (k : Fin d) (side : FaceSide) (c : ℝ) :
    Continuous (fun y : {j : Fin d // j ≠ k} → ℝ ↦
      altFluxZ M u V idx k side (RectMesh.slicePoint k c y) k) := by
  by_cases h : 0 < RectMesh.faceSign side * u k
  · simp_rw [altFluxZ_def, ite_eq_left h]; exact continuous_slice_evalCell (V k) idx k c
  · simp_rw [altFluxZ_def, ite_eq_right h]; exact continuous_slice_evalCell (V k) _ k c

lemma continuous_slice_altFluxF {d : ℕ} {deg : Fin d → ℕ} {M : RectMesh d}
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg)
    (idx : CellIdx M) (k : Fin d) (side : FaceSide) (c : ℝ) :
    Continuous (fun y : {j : Fin d // j ≠ k} → ℝ ↦
      altFluxF M u φ idx k side (RectMesh.slicePoint k c y)) := by
  by_cases h : RectMesh.faceSign side * u k < 0 ∨ ¬ isInteriorFace M idx k side
  · simp_rw [altFluxF_def, ite_eq_left h]; exact continuous_slice_evalCell φ idx k c
  · simp_rw [altFluxF_def, ite_eq_right h]; exact continuous_slice_evalCell φ _ k c

/-- Linear functional defining $(\nabla\varphi)_u$. -/
noncomputable def discreteGradURhs {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) :
    Module.Dual ℝ (BrokenVecQSpace M deg) where
  toFun V := brokenGradPairing M φ V - interiorFluxPairingZ M u φ V
  map_add' V₁ V₂ := by
    have hgrad : brokenGradPairing M φ (V₁ + V₂) =
        brokenGradPairing M φ V₁ + brokenGradPairing M φ V₂ := by
      simp only [brokenGradPairing, Pi.add_apply, BrokenQSpace.evalCell_add, mul_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hpt : (fun x ↦ ∑ k : Fin d,
            (φ.gradCell idx k x * (V₁ k).evalCell idx x +
              φ.gradCell idx k x * (V₂ k).evalCell idx x)) =
          fun x ↦ (∑ k : Fin d, φ.gradCell idx k x * (V₁ k).evalCell idx x) +
            (∑ k : Fin d, φ.gradCell idx k x * (V₂ k).evalCell idx x) :=
        funext fun _ ↦ Finset.sum_add_distrib
      rw [hpt]
      exact integral_add
        (integrableOn_cell_of_continuous M idx (continuous_finsetSum _ fun k _ ↦
          (continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)))
        (integrableOn_cell_of_continuous M idx (continuous_finsetSum _ fun k _ ↦
          (continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)))
    have hflux : interiorFluxPairingZ M u φ (V₁ + V₂) =
        interiorFluxPairingZ M u φ V₁ + interiorFluxPairingZ M u φ V₂ := by
      simp only [interiorFluxPairingZ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun side _ ↦ ?_
      split_ifs with hi
      · have hpt : ∀ y, altFluxZ M u (V₁ + V₂) idx k side
            (RectMesh.slicePoint k (M.faceCoord idx k side) y) k =
            altFluxZ M u V₁ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) k +
              altFluxZ M u V₂ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) k := by
          intro y
          simp only [altFluxZ_def, Pi.add_apply, BrokenQSpace.evalCell_add]
          split_ifs <;> rfl
        have hint : (∫ y in M.faceDomain idx k,
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                altFluxZ M u (V₁ + V₂) idx k side
                  (RectMesh.slicePoint k (M.faceCoord idx k side) y) k) =
            (∫ y in M.faceDomain idx k,
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                altFluxZ M u V₁ idx k side
                  (RectMesh.slicePoint k (M.faceCoord idx k side) y) k) +
            (∫ y in M.faceDomain idx k,
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                altFluxZ M u V₂ idx k side
                  (RectMesh.slicePoint k (M.faceCoord idx k side) y) k) := by
          simp_rw [hpt, mul_add]
          exact integral_add
            (integrableOn_faceDomain_of_continuous M idx k
              ((continuous_slice_evalCell φ idx k _).mul
                (continuous_slice_altFluxZ u V₁ idx k side _)))
            (integrableOn_faceDomain_of_continuous M idx k
              ((continuous_slice_evalCell φ idx k _).mul
                (continuous_slice_altFluxZ u V₂ idx k side _)))
        rw [hint, mul_add]
      · ring
    rw [hgrad, hflux]
    ring
  map_smul' c V := by
    have hgrad : brokenGradPairing M φ (c • V) = c * brokenGradPairing M φ V := by
      simp only [brokenGradPairing, Pi.smul_apply, BrokenQSpace.evalCell_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hpt : (fun x ↦ ∑ k : Fin d, φ.gradCell idx k x * (c * (V k).evalCell idx x)) =
          fun x ↦ c * ∑ k : Fin d, φ.gradCell idx k x * (V k).evalCell idx x := by
        ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpt, integral_const_mul]
    have hflux : interiorFluxPairingZ M u φ (c • V) = c * interiorFluxPairingZ M u φ V := by
      simp only [interiorFluxPairingZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun side _ ↦ ?_
      split_ifs with hi
      · have hpt : ∀ y, φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            altFluxZ M u (c • V) idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) k =
            c * (φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              altFluxZ M u V idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) k) := by
          intro y; simp only [altFluxZ_def, Pi.smul_apply, BrokenQSpace.evalCell_smul]
          split_ifs <;> ring
        simp_rw [hpt, integral_const_mul]
        ring
      · ring
    simp only [RingHom.id_apply, smul_eq_mul, hgrad, hflux]
    ring

/-- Linear functional defining $(\nabla\varphi)_d$. -/
noncomputable def discreteGradDRhs {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) :
    Module.Dual ℝ (BrokenVecQSpace M deg) where
  toFun V := -brokenDivPairing M φ V + boundaryFluxPairingF M u φ V
  map_add' V₁ V₂ := by
    have hdiv : brokenDivPairing M φ (V₁ + V₂) =
        brokenDivPairing M φ V₁ + brokenDivPairing M φ V₂ := by
      simp only [brokenDivPairing, divCell_add, mul_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ integral_add ?_ ?_
      · exact integrableOn_cell_of_continuous M idx ((continuous_mvPoly_eval_eucl _).mul
          (continuous_finsetSum _ fun k _ ↦ continuous_mvPoly_eval_eucl _))
      · exact integrableOn_cell_of_continuous M idx ((continuous_mvPoly_eval_eucl _).mul
          (continuous_finsetSum _ fun k _ ↦ continuous_mvPoly_eval_eucl _))
    have hflux : boundaryFluxPairingF M u φ (V₁ + V₂) =
        boundaryFluxPairingF M u φ V₁ + boundaryFluxPairingF M u φ V₂ := by
      simp only [boundaryFluxPairingF, Pi.add_apply, BrokenQSpace.evalCell_add, mul_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun side _ ↦ ?_
      have hint : (∫ y in M.faceDomain idx k,
            (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                (V₁ k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) +
              altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                (V₂ k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y))) =
          (∫ y in M.faceDomain idx k,
            altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              (V₁ k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) +
          (∫ y in M.faceDomain idx k,
            altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              (V₂ k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) :=
        integral_add
          (integrableOn_faceDomain_of_continuous M idx k
            ((continuous_slice_altFluxF u φ idx k side _).mul
              (continuous_slice_evalCell (V₁ k) idx k _)))
          (integrableOn_faceDomain_of_continuous M idx k
            ((continuous_slice_altFluxF u φ idx k side _).mul
              (continuous_slice_evalCell (V₂ k) idx k _)))
      rw [hint, mul_add]
    rw [hdiv, hflux]
    ring
  map_smul' c V := by
    have hdiv : brokenDivPairing M φ (c • V) = c * brokenDivPairing M φ V := by
      simp only [brokenDivPairing, divCell_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hpt : (fun x ↦ φ.evalCell idx x * (c * divCell V idx x)) =
          fun x ↦ c * (φ.evalCell idx x * divCell V idx x) := funext fun _ ↦ by ring
      rw [hpt, integral_const_mul]
    have hflux : boundaryFluxPairingF M u φ (c • V) = c * boundaryFluxPairingF M u φ V := by
      simp only [boundaryFluxPairingF, Pi.smul_apply, BrokenQSpace.evalCell_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun side _ ↦ ?_
      have hpt : (fun y ↦ altFluxF M u φ idx k side
            (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
          (c * (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y))) =
          fun y ↦ c * (altFluxF M u φ idx k side
            (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) :=
        funext fun _ ↦ by ring
      rw [hpt, integral_const_mul]
      ring
    simp only [RingHom.id_apply, smul_eq_mul, hdiv, hflux]
    ring

/-- Primal-form discrete gradient operator $(\nabla\varphi)_u \in \mathcal{V}$. -/
noncomputable def discreteGradU {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) : BrokenVecQSpace M deg :=
  (brokenVecRieszEquiv M deg).symm (discreteGradURhs M deg u φ)

/-- Dual-form discrete gradient operator $(\nabla\varphi)_d \in \mathcal{V}$. -/
noncomputable def discreteGradD {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) : BrokenVecQSpace M deg :=
  (brokenVecRieszEquiv M deg).symm (discreteGradDRhs M deg u φ)

theorem discreteGradU_spec {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    -brokenVecL2Inner M (discreteGradU M deg u φ) V =
      -brokenGradPairing M φ V + interiorFluxPairingZ M u φ V := by
  have h := brokenVecL2Inner_riesz_symm M deg (discreteGradURhs M deg u φ) V
  change brokenVecL2Inner M (discreteGradU M deg u φ) V =
    brokenGradPairing M φ V - interiorFluxPairingZ M u φ V at h
  linarith

theorem discreteGradD_spec {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    brokenVecL2Inner M (discreteGradD M deg u φ) V =
      -brokenDivPairing M φ V + boundaryFluxPairingF M u φ V :=
  brokenVecL2Inner_riesz_symm M deg (discreteGradDRhs M deg u φ) V

theorem eq_discreteGradU_iff {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (G : BrokenVecQSpace M deg) :
    G = discreteGradU M deg u φ ↔
      ∀ V : BrokenVecQSpace M deg,
        -brokenVecL2Inner M G V = -brokenGradPairing M φ V + interiorFluxPairingZ M u φ V := by
  rw [discreteGradU, eq_brokenVecRiesz_symm_iff]
  refine forall_congr' fun V ↦ ?_
  change brokenVecL2Inner M G V = brokenGradPairing M φ V - interiorFluxPairingZ M u φ V ↔ _
  constructor <;> intro h <;> linarith

theorem eq_discreteGradD_iff {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (G : BrokenVecQSpace M deg) :
    G = discreteGradD M deg u φ ↔
      ∀ V : BrokenVecQSpace M deg,
        brokenVecL2Inner M G V = -brokenDivPairing M φ V + boundaryFluxPairingF M u φ V :=
  eq_brokenVecRiesz_symm_iff M deg G (discreteGradDRhs M deg u φ)

@[simp] theorem discreteGradD_const {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    discreteGradD M deg u (BrokenQSpace.const M deg c) = 0 := by
  symm
  rw [eq_discreteGradD_iff]
  intro V
  have h0 : brokenVecL2Inner M (0 : BrokenVecQSpace M deg) V = 0 := by
    simp [brokenVecL2Inner_def]
  rw [h0]
  have hibp : ∑ idx : CellIdx M,
      (-(∫ x in M.cell idx,
          (BrokenQSpace.const M deg c).evalCell idx x * divCell V idx x) +
        cellTracePairing M (BrokenQSpace.const M deg c) V idx) = 0 := by
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [cell_divergence_ibp]
    simp [BrokenQSpace.gradCell_const]
  have hflux : boundaryFluxPairingF M u (BrokenQSpace.const M deg c) V =
      ∑ idx : CellIdx M, cellTracePairing M (BrokenQSpace.const M deg c) V idx := by
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun side _ ↦ ?_
    congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ ?_
    simp [altFluxF_def]
  rw [brokenDivPairing, hflux, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib] at *
  linarith

/-! ### 5. Equivalence $(\nabla\varphi)_u = (\nabla\varphi)_d$ and $\mathbf{u} = 0$
counterexample -/

theorem discreteGradDRhs_eq_grad_add_interior_jump {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    -brokenDivPairing M φ V + boundaryFluxPairingF M u φ V =
      brokenGradPairing M φ V +
        ∑ idx : CellIdx M, ∑ k : Fin d, ∑ side : FaceSide,
          if isInteriorFace M idx k side then
            RectMesh.faceSign side *
              ∫ y in M.faceDomain idx k,
                (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
                  φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) *
                  (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)
          else 0 := by
  have hibp : -brokenDivPairing M φ V + ∑ idx : CellIdx M, cellTracePairing M φ V idx =
      brokenGradPairing M φ V := by
    rw [brokenDivPairing, brokenGradPairing, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun idx _ ↦ cell_divergence_ibp M φ V idx
  have hdiff : boundaryFluxPairingF M u φ V - ∑ idx : CellIdx M, cellTracePairing M φ V idx =
      ∑ idx : CellIdx M, ∑ k : Fin d, ∑ side : FaceSide,
        if isInteriorFace M idx k side then
          RectMesh.faceSign side *
            ∫ y in M.faceDomain idx k,
              (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
                φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) *
                (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)
        else 0 := by
    simp only [boundaryFluxPairingF, cellTracePairing_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun side _ ↦ ?_
    by_cases hi : isInteriorFace M idx k side
    · rw [ite_eq_left hi]
      have hint := integral_sub
        (integrableOn_faceDomain_of_continuous M idx k
          ((continuous_slice_altFluxF u φ idx k side (M.faceCoord idx k side)).mul
            (continuous_slice_evalCell (V k) idx k (M.faceCoord idx k side))))
        (integrableOn_faceDomain_of_continuous M idx k
          ((continuous_slice_evalCell φ idx k (M.faceCoord idx k side)).mul
            (continuous_slice_evalCell (V k) idx k (M.faceCoord idx k side))))
      have hcongr : (∫ y in M.faceDomain idx k,
            (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y))) =
          ∫ y in M.faceDomain idx k,
            (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) *
              (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
          fun y _ ↦ by ring
      have hsub : (∫ y in M.faceDomain idx k,
            altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) -
          (∫ y in M.faceDomain idx k,
            φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) =
          ∫ y in M.faceDomain idx k,
            (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) *
              (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) :=
        (Eq.trans (Eq.symm hint) hcongr)
      rw [← mul_sub, hsub]
    · rw [ite_eq_right hi]
      simp_rw [altFluxF_of_boundary M u φ hi]
      ring
  linarith

theorem interior_alternating_flux_conservation {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ k : Fin d, u k ≠ 0)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    (∑ idx : CellIdx M, ∑ k : Fin d, ∑ side : FaceSide,
        if isInteriorFace M idx k side then
          RectMesh.faceSign side *
            ∫ y in M.faceDomain idx k,
              (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
                φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) *
                (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)
        else 0) +
      interiorFluxPairingZ M u φ V = 0 := by
  classical
  simp only [interiorFluxPairingZ, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  let term : CellIdx M → FaceSide → ℝ := fun idx side ↦
    if isInteriorFace M idx k side then
      RectMesh.faceSign side *
        ∫ y in M.faceDomain idx k,
          ((altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) *
            (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) +
          φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            altFluxZ M u V idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) k)
    else 0
  have hcombine : ∀ idx : CellIdx M, ∀ side : FaceSide,
      (if isInteriorFace M idx k side then
          RectMesh.faceSign side *
            ∫ y in M.faceDomain idx k,
              (altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) -
                φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) *
                (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)
        else 0) +
      (if isInteriorFace M idx k side then
          RectMesh.faceSign side *
            ∫ y in M.faceDomain idx k,
              φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
                altFluxZ M u V idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) k
        else 0) = term idx side := by
    intro idx side
    by_cases hi : isInteriorFace M idx k side
    · rw [ite_eq_left hi, ite_eq_left hi]
      dsimp only [term]
      rw [ite_eq_left hi, ← mul_add]
      congr 1
      have hadd := integral_add
        (integrableOn_faceDomain_of_continuous M idx k
          (((continuous_slice_altFluxF u φ idx k side (M.faceCoord idx k side)).sub
            (continuous_slice_evalCell φ idx k (M.faceCoord idx k side))).mul
              (continuous_slice_evalCell (V k) idx k (M.faceCoord idx k side))))
        (integrableOn_faceDomain_of_continuous M idx k
          ((continuous_slice_evalCell φ idx k (M.faceCoord idx k side)).mul
            (continuous_slice_altFluxZ u V idx k side (M.faceCoord idx k side))))
      exact hadd.symm
    · simp only [term, ite_eq_right hi, add_zero]
  simp_rw [hcombine]
  have hpair_sides : ∀ idx : CellIdx M, (∑ side : FaceSide, term idx side) =
      term idx .upper + term idx .lower := by
    intro idx
    have huniv : (Finset.univ : Finset FaceSide) = {.upper, .lower} := by
      ext s; cases s <;> simp
    rw [huniv, Finset.sum_pair (by decide)]
  simp_rw [hpair_sides, Finset.sum_add_distrib]
  let upperSet : Finset (CellIdx M) := Finset.univ.filter fun idx ↦ (idx k).val + 1 < M.N k
  let lowerSet : Finset (CellIdx M) := Finset.univ.filter fun idx ↦ 0 < (idx k).val
  have hup_sum : (∑ idx : CellIdx M, term idx .upper) = ∑ idx ∈ upperSet, term idx .upper := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    have hni : ¬ isInteriorFace M idx k .upper := fun hi ↦ hnot ⟨Finset.mem_univ _, hi⟩
    simp [term, ite_eq_right hni]
  have hlo_sum : (∑ idx : CellIdx M, term idx .lower) = ∑ idx ∈ lowerSet, term idx .lower := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    have hni : ¬ isInteriorFace M idx k .lower := fun hi ↦ hnot ⟨Finset.mem_univ _, hi⟩
    simp [term, ite_eq_right hni]
  rw [hup_sum, hlo_sum]
  let stepUp : ∀ idx ∈ upperSet, CellIdx M := fun idx hidx ↦
    Function.update idx k ⟨(idx k).val + 1, (Finset.mem_filter.mp hidx).2⟩
  let stepDown : ∀ idxR ∈ lowerSet, CellIdx M := fun idxR _ ↦
    Function.update idxR k ⟨(idxR k).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (idxR k).isLt⟩
  have hbij : ∑ idx ∈ upperSet, term idx .upper = ∑ idxR ∈ lowerSet, (-term idxR .lower) := by
    refine Finset.sum_bij' stepUp stepDown ?_ ?_ ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [stepUp]⟩
    · intro idxR hidxR
      have h0 : 0 < (idxR k).val := (Finset.mem_filter.mp hidxR).2
      have hlt : (idxR k).val < M.N k := (idxR k).isLt
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [stepDown, Function.update_self, Fin.val_mk]
      omega
    · intro idx hidx
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [stepUp, stepDown]
      · simp [stepUp, stepDown, hjk]
    · intro idxR hidxR
      have h0 : 0 < (idxR k).val := (Finset.mem_filter.mp hidxR).2
      ext j
      by_cases hjk : j = k
      · rw [hjk]
        simp only [stepUp, stepDown, Function.update_self]
        omega
      · simp [stepUp, stepDown, hjk]
    · intro idx hidx
      have hiL : isInteriorFace M idx k .upper := (Finset.mem_filter.mp hidx).2
      have hiR : isInteriorFace M (stepUp idx hidx) k .lower := by simp [isInteriorFace, stepUp]
      have hcoord : M.faceCoord (stepUp idx hidx) k .lower = M.faceCoord idx k .upper := by
        rw [RectMesh.faceCoord_lower, RectMesh.faceCoord_upper,
          Grid1D.lower_apply, Grid1D.upper_apply]
        simp only [stepUp, Function.update_self]
        rfl
      have hdom : M.faceDomain (stepUp idx hidx) k = M.faceDomain idx k := by
        dsimp [stepUp]; rw [RectMesh.faceDomain_update]
      have hnbrL : neighborCellIdx M idx k .upper = stepUp idx hidx :=
        neighborCellIdx_upper_of_lt M idx k hiL
      have hnbrR : neighborCellIdx M (stepUp idx hidx) k .lower = idx := by
        have hposR : 0 < ((stepUp idx hidx) k).val := by simp [stepUp]
        rw [neighborCellIdx_lower_of_pos M (stepUp idx hidx) k hposR]
        ext j
        by_cases hjk : j = k
        · rw [hjk]
          simp only [stepUp, Function.update_self]
          omega
        · simp [stepUp, hjk]
      dsimp only [term]
      rw [ite_eq_left hiL, ite_eq_left hiR, hdom, hcoord]
      rw [RectMesh.faceSign_upper, RectMesh.faceSign_lower, one_mul, neg_one_mul, neg_neg]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ ?_
      set p := RectMesh.slicePoint k (M.faceCoord idx k .upper) y
      rcases lt_or_gt_of_ne (hu k) with huk | huk
      · have hF_L : altFluxF M u φ idx k .upper p = φ.evalCell idx p := by
          rw [altFluxF_def]
          exact ite_eq_left (Or.inl (by rw [RectMesh.faceSign_upper, one_mul]; exact huk))
        have hZ_L : altFluxZ M u V idx k .upper p k = (V k).evalCell (stepUp idx hidx) p := by
          have hnot : ¬ (0 < RectMesh.faceSign .upper * u k) := by
            rw [RectMesh.faceSign_upper, one_mul]; linarith
          rw [altFluxZ_def, ite_eq_right hnot, hnbrL]
        have hF_R : altFluxF M u φ (stepUp idx hidx) k .lower p = φ.evalCell idx p := by
          have hnot : ¬ (RectMesh.faceSign .lower * u k < 0 ∨
              ¬ isInteriorFace M (stepUp idx hidx) k .lower) := by
            push Not; exact ⟨by rw [RectMesh.faceSign_lower]; linarith, hiR⟩
          rw [altFluxF_def, ite_eq_right hnot, hnbrR]
        have hZ_R : altFluxZ M u V (stepUp idx hidx) k .lower p k =
            (V k).evalCell (stepUp idx hidx) p := by
          have hpos : 0 < RectMesh.faceSign .lower * u k := by
            rw [RectMesh.faceSign_lower]; linarith
          rw [altFluxZ_def, ite_eq_left hpos]
        rw [hF_L, hZ_L, hF_R, hZ_R]
        ring
      · have hF_L : altFluxF M u φ idx k .upper p = φ.evalCell (stepUp idx hidx) p := by
          have hnot : ¬ (RectMesh.faceSign .upper * u k < 0 ∨
              ¬ isInteriorFace M idx k .upper) := by
            push Not; exact ⟨by rw [RectMesh.faceSign_upper]; linarith, hiL⟩
          rw [altFluxF_def, ite_eq_right hnot, hnbrL]
        have hZ_L : altFluxZ M u V idx k .upper p k = (V k).evalCell idx p := by
          have hpos : 0 < RectMesh.faceSign .upper * u k := by
            rw [RectMesh.faceSign_upper]; linarith
          rw [altFluxZ_def, ite_eq_left hpos]
        have hF_R : altFluxF M u φ (stepUp idx hidx) k .lower p =
            φ.evalCell (stepUp idx hidx) p := by
          rw [altFluxF_def]
          exact ite_eq_left (Or.inl (by rw [RectMesh.faceSign_lower]; linarith))
        have hZ_R : altFluxZ M u V (stepUp idx hidx) k .lower p k = (V k).evalCell idx p := by
          have hnot : ¬ (0 < RectMesh.faceSign .lower * u k) := by
            rw [RectMesh.faceSign_lower]; linarith
          rw [altFluxZ_def, ite_eq_right hnot, hnbrR]
        rw [hF_L, hZ_L, hF_R, hZ_R]
        ring
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- Proposition 2 (`u_equiv_d`): for every non-characteristic reference vector `u`
(`∀ k, u k ≠ 0`), $(\nabla\varphi)_u = (\nabla\varphi)_d$. -/
theorem discreteGradU_eq_discreteGradD {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ k : Fin d, u k ≠ 0)
    (φ : BrokenQSpace M deg) :
    discreteGradU M deg u φ = discreteGradD M deg u φ := by
  symm
  rw [eq_discreteGradU_iff]
  intro V
  rw [discreteGradD_spec, discreteGradDRhs_eq_grad_add_interior_jump]
  have hcons := interior_alternating_flux_conservation M hu φ V
  linarith

theorem discreteGradU_const {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ k : Fin d, u k ≠ 0) (c : ℝ) :
    discreteGradU M deg u (BrokenQSpace.const M deg c) = 0 := by
  rw [discreteGradU_eq_discreteGradD M deg hu, discreteGradD_const]

/-- Sharpness of the non-characteristic condition on `u`: on a two-cell 1D mesh with `deg = 0`
and characteristic reference vector `u = 0`, $(\nabla\varphi)_u \neq (\nabla\varphi)_d$. -/
theorem exists_discreteGradU_ne_discreteGradD_of_u_zero :
    ∃ (M : RectMesh 1) (φ : BrokenQSpace M 0),
      discreteGradU M 0 0 φ ≠ discreteGradD M 0 0 φ := by
  let G : Grid1D 2 := uniformGrid1D 2 (by decide) 0 2 (by norm_num)
  let M : RectMesh 1 := ⟨fun _ ↦ 2, fun _ ↦ G⟩
  let φ : BrokenQSpace M 0 :=
    BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx 0 = 0 then 1 else 0)
  let V : BrokenVecQSpace M 0 := fun _ ↦ BrokenQSpace.const M 0 1
  refine ⟨M, φ, fun heq ↦ ?_⟩
  have hu_spec := discreteGradU_spec M 0 0 φ V
  have hd_spec := discreteGradD_spec M 0 0 φ V
  rw [heq] at hu_spec
  have hgrad0 : brokenGradPairing M φ V = 0 := by
    simp [brokenGradPairing, φ, BrokenQSpace.gradCell_ofCellConst]
  have hdiv0 : brokenDivPairing M φ V = 0 := by
    simp [brokenDivPairing, divCell_apply, V, BrokenQSpace.gradCell_const]
  have hface_one : ∀ idx : CellIdx M, volume.real (M.faceDomain idx 0) = 1 := by
    intro idx
    rw [RectMesh.volume_real_faceDomain]
    simp [Finset.prod_eq_one]
  have hint_eval : ∀ (idx : CellIdx M) (c : ℝ),
      (∫ y in M.faceDomain idx 0, c) = c := by
    intro idx c
    rw [setIntegral_const, smul_eq_mul, hface_one idx, one_mul]
  let idx₀ : CellIdx M := fun _ ↦ 0
  let idx₁ : CellIdx M := fun _ ↦ 1
  have huniv_cell : (Finset.univ : Finset (CellIdx M)) = {idx₀, idx₁} := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : idx 0 = 0
    · left; ext k; rw [Fin.eq_zero k]; exact congrArg Fin.val h
    · right; ext k; rw [Fin.eq_zero k]
      have hlt : (idx 0).val < 2 := (idx 0).isLt
      have hne : (idx 0).val ≠ 0 := fun hv ↦ h (Fin.ext hv)
      change (idx 0).val = 1
      omega
  have hne01 : idx₀ ≠ idx₁ := by
    intro h; have := congrFun h 0; simp [idx₀, idx₁] at this
  have hZ : interiorFluxPairingZ M 0 φ V = 1 := by
    have hpt : ∀ (idx : CellIdx M) (side : FaceSide),
        (if isInteriorFace M idx 0 side then
            RectMesh.faceSign side *
              ∫ y in M.faceDomain idx 0,
                φ.evalCell idx (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) *
                  altFluxZ M 0 V idx 0 side (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) 0
          else 0) =
        if isInteriorFace M idx 0 side then
          RectMesh.faceSign side * (if idx 0 = 0 then 1 else 0)
        else 0 := by
      intro idx side
      by_cases hi : isInteriorFace M idx 0 side
      · rw [ite_eq_left hi, ite_eq_left hi]
        have hconst : ∀ y,
            φ.evalCell idx (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) *
              altFluxZ M 0 V idx 0 side (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) 0 =
            (if idx 0 = 0 then 1 else 0) := by
          intro y; simp [φ, V, altFluxZ_def]
        simp_rw [hconst, hint_eval]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hfin1 : ∀ f : Fin 1 → ℝ, (∑ k : Fin 1, f k) = f 0 := fun f ↦
      Finset.sum_eq_single 0 (fun b _ hb ↦ False.elim (hb (Fin.eq_zero b)))
        (fun h0 ↦ False.elim (h0 (Finset.mem_univ _)))
    have hsum_face : ∀ f : FaceSide → ℝ, (∑ side : FaceSide, f side) = f .lower + f .upper := by
      intro f
      have hf : (Finset.univ : Finset FaceSide) = {.lower, .upper} := by
        ext s; cases s <;> simp
      rw [hf, Finset.sum_pair (by decide)]
    simp only [interiorFluxPairingZ, hfin1]
    simp_rw [hpt]
    rw [huniv_cell, Finset.sum_pair hne01, hsum_face, hsum_face]
    have hN : M.N 0 = 2 := rfl
    have h0lo : ¬ isInteriorFace M idx₀ 0 .lower := by simp [isInteriorFace, idx₀]
    have h0up : isInteriorFace M idx₀ 0 .upper := by simp [isInteriorFace, idx₀, hN]
    have h1lo : isInteriorFace M idx₁ 0 .lower := by simp [isInteriorFace, idx₁, hN]
    have h1up : ¬ isInteriorFace M idx₁ 0 .upper := by simp [isInteriorFace, idx₁, hN]
    rw [ite_eq_right h0lo, ite_eq_left h0up, ite_eq_left h1lo, ite_eq_right h1up]
    have h0eq : idx₀ 0 = 0 := rfl
    have h1ne : idx₁ 0 ≠ 0 := by intro h; have : (1 : ℕ) % 2 = 0 := congrArg Fin.val h; omega
    simp only [h0eq, ↓reduceIte, h1ne, RectMesh.faceSign_lower, RectMesh.faceSign_upper]
    norm_num
  have hF : boundaryFluxPairingF M 0 φ V = -2 := by
    have hpt : ∀ (idx : CellIdx M) (side : FaceSide),
        RectMesh.faceSign side *
          ∫ y in M.faceDomain idx 0,
            altFluxF M 0 φ idx 0 side (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) *
              (V 0).evalCell idx (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) =
        RectMesh.faceSign side *
          (if isInteriorFace M idx 0 side then
            (if (neighborCellIdx M idx 0 side) 0 = 0 then 1 else 0)
           else (if idx 0 = 0 then 1 else 0)) := by
      intro idx side
      have hconst : ∀ y,
          altFluxF M 0 φ idx 0 side (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) *
            (V 0).evalCell idx (RectMesh.slicePoint 0 (M.faceCoord idx 0 side) y) =
          (if isInteriorFace M idx 0 side then
            (if (neighborCellIdx M idx 0 side) 0 = 0 then 1 else 0)
           else (if idx 0 = 0 then 1 else 0)) := by
        intro y
        simp only [V, BrokenQSpace.evalCell_const, mul_one, altFluxF_def, PiLp.zero_apply,
          mul_zero, lt_self_iff_false, false_or, φ, BrokenQSpace.evalCell_ofCellConst]
        split_ifs <;> simp_all
      simp_rw [hconst, hint_eval]
    have hfin1 : ∀ f : Fin 1 → ℝ, (∑ k : Fin 1, f k) = f 0 := fun f ↦
      Finset.sum_eq_single 0 (fun b _ hb ↦ False.elim (hb (Fin.eq_zero b)))
        (fun h0 ↦ False.elim (h0 (Finset.mem_univ _)))
    have hsum_face : ∀ f : FaceSide → ℝ, (∑ side : FaceSide, f side) = f .lower + f .upper := by
      intro f
      have hf : (Finset.univ : Finset FaceSide) = {.lower, .upper} := by
        ext s; cases s <;> simp
      rw [hf, Finset.sum_pair (by decide)]
    simp only [boundaryFluxPairingF, hfin1]
    simp_rw [hpt]
    rw [huniv_cell, Finset.sum_pair hne01, hsum_face, hsum_face]
    have hN : M.N 0 = 2 := rfl
    have h0lo : ¬ isInteriorFace M idx₀ 0 .lower := by simp [isInteriorFace, idx₀]
    have h0up : isInteriorFace M idx₀ 0 .upper := by simp [isInteriorFace, idx₀, hN]
    have h1lo : isInteriorFace M idx₁ 0 .lower := by simp [isInteriorFace, idx₁, hN]
    have h1up : ¬ isInteriorFace M idx₁ 0 .upper := by simp [isInteriorFace, idx₁, hN]
    have hn0up : (neighborCellIdx M idx₀ 0 .upper) 0 ≠ 0 := by
      have hlt0 : (idx₀ 0).val + 1 < M.N 0 := h0up
      simp only [neighborCellIdx, hlt0, ↓reduceDIte, Function.update_self]
      intro h; have : (idx₀ 0).val + 1 = 0 := congrArg Fin.val h; omega
    have hn1lo : (neighborCellIdx M idx₁ 0 .lower) 0 = 0 := by
      have hpos1 : 0 < (idx₁ 0).val := by change 0 < 1 % M.N 0; simp [hN]
      simp only [neighborCellIdx, hpos1, ↓reduceDIte, Function.update_self]
      exact Fin.ext (by change (1 % M.N 0) - 1 = 0; simp [hN])
    have h0eq : idx₀ 0 = 0 := rfl
    have h1ne : idx₁ 0 ≠ 0 := by intro h; have : (1 : ℕ) % 2 = 0 := congrArg Fin.val h; omega
    rw [ite_eq_right h0lo, ite_eq_left h0up, ite_eq_left h1lo, ite_eq_right h1up]
    simp only [hn0up, hn1lo, h0eq, ↓reduceIte, h1ne, RectMesh.faceSign_lower,
      RectMesh.faceSign_upper]
    norm_num
  linarith

/-! ### 6. Equivalence of the 3-equation LDG weak form and the primal bilinear form -/

/-- Symmetric diffusion-weighted broken vector bilinear form $(W, D \cdot V)_\Omega$. -/
noncomputable def brokenVecDInner {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W V : BrokenVecQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∫ x in M.cell idx,
    ∑ j : Fin d, ∑ l : Fin d, D x j l * (W l).evalCell idx x * (V j).evalCell idx x

theorem brokenVecDInner_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W V : BrokenVecQSpace M deg) :
    brokenVecDInner M D W V =
      ∑ idx : CellIdx M, ∫ x in M.cell idx,
        ∑ j : Fin d, ∑ l : Fin d, D x j l * (W l).evalCell idx x * (V j).evalCell idx x := rfl

theorem brokenVecDInner_comm {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    {D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD_symm : ∀ x, (D x).IsSymm) (W V : BrokenVecQSpace M deg) :
    brokenVecDInner M D W V = brokenVecDInner M D V W := by
  simp only [brokenVecDInner_def]
  refine Finset.sum_congr rfl fun idx _ ↦ setIntegral_congr_fun (M.measurableSet_cell idx)
    fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : D x j l = D x l j := congrFun (congrFun (hD_symm x) l) j
  rw [hs]
  ring

private lemma integrableOn_D_mul_poly {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    {D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD_int : ∀ (idx : CellIdx M) (j l : Fin d),
      IntegrableOn (fun x ↦ D x j l) (M.cell idx) volume)
    (idx : CellIdx M) (j l : Fin d) (p q : BrokenQSpace M deg) :
    IntegrableOn (fun x ↦ D x j l * p.evalCell idx x * q.evalCell idx x)
      (M.cell idx) volume := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      p.evalCell idx x * q.evalCell idx x) :=
    (continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)
  obtain ⟨C, hC⟩ := (M.isCompact_closedCell idx).exists_bound_of_continuousOn hcont.continuousOn
  have heq : (fun x ↦ D x j l * p.evalCell idx x * q.evalCell idx x) =
      fun x ↦ (p.evalCell idx x * q.evalCell idx x) * D x j l :=
    funext fun _ ↦ by ring
  rw [heq, IntegrableOn]
  refine Integrable.bdd_mul (hD_int idx j l) hcont.aestronglyMeasurable (ae_restrict_of_forall_mem
    (M.measurableSet_cell idx) fun x hx ↦ hC x (M.cell_subset_closedCell idx hx))

/-- Broken-$L^2$ projection of $D \cdot \widetilde{Z}$ onto `BrokenVecQSpace M deg`. -/
noncomputable def brokenVecProjectD {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hD_int : ∀ (idx : CellIdx M) (j l : Fin d),
      IntegrableOn (fun x ↦ D x j l) (M.cell idx) volume)
    (Ztilde : BrokenVecQSpace M deg) : BrokenVecQSpace M deg :=
  (brokenVecRieszEquiv M deg).symm
    { toFun := fun Vtilde ↦ brokenVecDInner M D Ztilde Vtilde
      map_add' := fun V₁ V₂ ↦ by
        simp only [brokenVecDInner_def, Pi.add_apply, BrokenQSpace.evalCell_add, mul_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hint : (∫ x in M.cell idx,
              ((∑ j : Fin d, ∑ l : Fin d,
                  D x j l * (Ztilde l).evalCell idx x * (V₁ j).evalCell idx x) +
                (∑ j : Fin d, ∑ l : Fin d,
                  D x j l * (Ztilde l).evalCell idx x * (V₂ j).evalCell idx x))) =
            (∫ x in M.cell idx,
              ∑ j : Fin d, ∑ l : Fin d,
                D x j l * (Ztilde l).evalCell idx x * (V₁ j).evalCell idx x) +
            (∫ x in M.cell idx,
              ∑ j : Fin d, ∑ l : Fin d,
                D x j l * (Ztilde l).evalCell idx x * (V₂ j).evalCell idx x) :=
          integral_add
            (integrable_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
              integrable_finsetSum (Finset.univ : Finset (Fin d)) fun l _ ↦
                integrableOn_D_mul_poly M hD_int idx j l (Ztilde l) (V₁ j))
            (integrable_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
              integrable_finsetSum (Finset.univ : Finset (Fin d)) fun l _ ↦
                integrableOn_D_mul_poly M hD_int idx j l (Ztilde l) (V₂ j))
        have hcongr : (∫ x in M.cell idx,
              ∑ j : Fin d, ∑ l : Fin d,
                (D x j l * (Ztilde l).evalCell idx x * (V₁ j).evalCell idx x +
                  D x j l * (Ztilde l).evalCell idx x * (V₂ j).evalCell idx x)) =
            ∫ x in M.cell idx,
              ((∑ j : Fin d, ∑ l : Fin d,
                  D x j l * (Ztilde l).evalCell idx x * (V₁ j).evalCell idx x) +
                (∑ j : Fin d, ∑ l : Fin d,
                  D x j l * (Ztilde l).evalCell idx x * (V₂ j).evalCell idx x)) := by
          refine setIntegral_congr_fun (M.measurableSet_cell idx) fun x _ ↦ ?_
          have h2 : ∀ j : Fin d, (∑ l : Fin d,
                (D x j l * (Ztilde l).evalCell idx x * (V₁ j).evalCell idx x +
                  D x j l * (Ztilde l).evalCell idx x * (V₂ j).evalCell idx x)) =
              (∑ l : Fin d, D x j l * (Ztilde l).evalCell idx x * (V₁ j).evalCell idx x) +
                (∑ l : Fin d, D x j l * (Ztilde l).evalCell idx x * (V₂ j).evalCell idx x) :=
            fun j ↦ Finset.sum_add_distrib
          simp_rw [h2, Finset.sum_add_distrib]
        exact hcongr.trans hint
      map_smul' := fun c V ↦ by
        simp only [brokenVecDInner_def, RingHom.id_apply, smul_eq_mul, Pi.smul_apply,
          BrokenQSpace.evalCell_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hpt : (fun x ↦ ∑ j : Fin d, ∑ l : Fin d,
              D x j l * (Ztilde l).evalCell idx x * (c * (V j).evalCell idx x)) =
            fun x ↦ c * ∑ j : Fin d, ∑ l : Fin d,
              D x j l * (Ztilde l).evalCell idx x * (V j).evalCell idx x := by
          ext x
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpt, integral_const_mul] }

/-- Three-equation Local Discontinuous Galerkin weak formulation for
$\partial_t f = \nabla \cdot (D \cdot \nabla f)$ with homogeneous Neumann boundary condition. -/
def LDGWeakForm {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d))
    (df_dt f : BrokenQSpace M deg) (Z Ztilde : BrokenVecQSpace M deg) : Prop :=
  (∀ φ : BrokenQSpace M deg,
      brokenL2Inner M df_dt φ = -brokenGradPairing M φ Z + interiorFluxPairingZ M u φ Z) ∧
  (∀ Vtilde : BrokenVecQSpace M deg,
      brokenVecL2Inner M Z Vtilde = brokenVecDInner M D Ztilde Vtilde) ∧
  (∀ V : BrokenVecQSpace M deg,
      brokenVecL2Inner M Ztilde V = -brokenDivPairing M f V + boundaryFluxPairingF M u f V)

/-- Theorem 4: full equivalence between the 3-equation LDG weak form and the primal bilinear form
$(\partial_t f, \varphi)_\Omega + ((\nabla f)_d, D \cdot (\nabla\varphi)_d)_\Omega = 0$. -/
theorem ldgWeakForm_iff_primalBilinearForm {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    {D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD_symm : ∀ x, (D x).IsSymm)
    (hD_int : ∀ (idx : CellIdx M) (j l : Fin d),
      IntegrableOn (fun x ↦ D x j l) (M.cell idx) volume)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ k : Fin d, u k ≠ 0)
    (df_dt f : BrokenQSpace M deg) (Z Ztilde : BrokenVecQSpace M deg) :
    LDGWeakForm M deg D u df_dt f Z Ztilde ↔
      Ztilde = discreteGradD M deg u f ∧
      Z = brokenVecProjectD M deg D hD_int Ztilde ∧
      ∀ φ : BrokenQSpace M deg,
        brokenL2Inner M df_dt φ +
          brokenVecDInner M D (discreteGradD M deg u f) (discreteGradD M deg u φ) = 0 := by
  constructor
  · rintro ⟨heq1, heq2, heq3⟩
    have hZt : Ztilde = discreteGradD M deg u f := (eq_discreteGradD_iff M deg u f Ztilde).mpr heq3
    have hZ : Z = brokenVecProjectD M deg D hD_int Ztilde :=
      (eq_brokenVecRiesz_symm_iff M deg Z _).mpr heq2
    refine ⟨hZt, hZ, fun φ ↦ ?_⟩
    have h1 := heq1 φ
    rw [← discreteGradU_spec M deg u φ Z, brokenVecL2Inner_comm M _ Z, heq2,
      hZt, brokenVecDInner_comm M hD_symm, discreteGradU_eq_discreteGradD M deg hu φ] at h1
    have hcomm := brokenVecDInner_comm M hD_symm (discreteGradD M deg u φ) (discreteGradD M deg u f)
    linarith
  · rintro ⟨rfl, rfl, hprimal⟩
    have heq2 : ∀ Vtilde : BrokenVecQSpace M deg,
        brokenVecL2Inner M (brokenVecProjectD M deg D hD_int (discreteGradD M deg u f)) Vtilde =
          brokenVecDInner M D (discreteGradD M deg u f) Vtilde :=
      brokenVecL2Inner_riesz_symm M deg _
    have heq3 : ∀ V : BrokenVecQSpace M deg,
        brokenVecL2Inner M (discreteGradD M deg u f) V =
          -brokenDivPairing M f V + boundaryFluxPairingF M u f V :=
      discreteGradD_spec M deg u f
    refine ⟨fun φ ↦ ?_, heq2, heq3⟩
    rw [← discreteGradU_spec M deg u φ, brokenVecL2Inner_comm,
      heq2, brokenVecDInner_comm M hD_symm, discreteGradU_eq_discreteGradD M deg hu φ]
    have hcomm := brokenVecDInner_comm M hD_symm (discreteGradD M deg u φ) (discreteGradD M deg u f)
    linarith [hprimal φ]

theorem exists_aux_ldgWeakForm_iff_primalBilinearForm {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    {D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hD_symm : ∀ x, (D x).IsSymm)
    (hD_int : ∀ (idx : CellIdx M) (j l : Fin d),
      IntegrableOn (fun x ↦ D x j l) (M.cell idx) volume)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ k : Fin d, u k ≠ 0)
    (df_dt f : BrokenQSpace M deg) :
    (∃ Z Ztilde : BrokenVecQSpace M deg, LDGWeakForm M deg D u df_dt f Z Ztilde) ↔
      ∀ φ : BrokenQSpace M deg,
        brokenL2Inner M df_dt φ +
          brokenVecDInner M D (discreteGradD M deg u f) (discreteGradD M deg u φ) = 0 := by
  constructor
  · rintro ⟨Z, Ztilde, h⟩
    exact ((ldgWeakForm_iff_primalBilinearForm M deg hD_symm hD_int hu df_dt f Z Ztilde).mp h).2.2
  · intro hprimal
    refine ⟨brokenVecProjectD M deg D hD_int (discreteGradD M deg u f),
      discreteGradD M deg u f, ?_⟩
    exact (ldgWeakForm_iff_primalBilinearForm M deg hD_symm hD_int hu df_dt f _ _).mpr
      ⟨rfl, rfl, hprimal⟩

end Papers.arxiv_2505_20210
