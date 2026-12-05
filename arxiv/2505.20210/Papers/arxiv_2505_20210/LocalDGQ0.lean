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

public import Papers.arxiv_2505_20210.LocalDG

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Piecewise-Constant ($Q^0$) Cartesian and Axisymmetric Cylindrical Discrete Gradients

Closed-form $Q^0$ discrete parallel and perpendicular gradients in 2D Cartesian and $2\pi
p_\perp$-weighted axisymmetric cylindrical momentum coordinates for Kun Huang, Irene M. Gamba,
and Chi-Wang Shu, *"A structure-preserving multiscale solver for particle-wave interaction in
non-uniform magnetized plasmas"*, `arXiv:2505.20210v1`.

## Main declarations

* `Papers.arxiv_2505_20210.q0BoundaryExt`, `Papers.arxiv_2505_20210.cellIdx2D`,
  `Papers.arxiv_2505_20210.piecewiseConst2D`: 2D piecewise-constant ($Q^0$) fields and
  upper-right boundary extension $g^{\mathrm{ext}}_{i, j}$.
* `Papers.arxiv_2505_20210.discreteGradD_q0_parallel`,
  `Papers.arxiv_2505_20210.discreteGradD_q0_perp_cartesian`: closed-form Cartesian $Q^0$
  discrete parallel and perpendicular gradients for $u_0, u_1 > 0$.
* `Papers.arxiv_2505_20210.cylindricalBrokenL2Inner`,
  `Papers.arxiv_2505_20210.cylindricalDiscreteGradD`,
  `Papers.arxiv_2505_20210.cylindricalDiscreteGradD_q0_parallel`,
  `Papers.arxiv_2505_20210.cylindricalDiscreteGradD_q0_perp`: $2\pi p_\perp$-weighted
  cylindrical broken $L^2$ inner product, discrete gradient operator, and exact $Q^0$ closed-form
  formulas including the $(p_\perp^{i, j+1/2} / p_\perp^{i+1/2, j})$ Jacobian factor.

## Source correspondence

* `arXiv:2505.20210v1`, Section 6.3, Eq. (`p0grad`), lines 880–896: `q0BoundaryExt`,
  `discreteGradD_q0_parallel`, `discreteGradD_q0_perp_cartesian`,
  `cylindricalDiscreteGradD_q0_parallel`, `cylindricalDiscreteGradD_q0_perp`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_2505_20210

/-- Upper-right boundary extension $g^{\mathrm{ext}}_{i, j}$ extending $g_{I, j} := g_{I-1, j}$
and $g_{i, J} := g_{i, J-1}$ at the upper-right boundary. -/
def q0BoundaryExt (M : RectMesh 2) (g : Fin (M.N 0) → Fin (M.N 1) → ℝ) (i j : ℕ) : ℝ :=
  let i' : Fin (M.N 0) :=
    if hi : i < M.N 0 then ⟨i, hi⟩ else ⟨M.N 0 - 1, Nat.sub_lt (M.pos 0) (by decide)⟩
  let j' : Fin (M.N 1) :=
    if hj : j < M.N 1 then ⟨j, hj⟩ else ⟨M.N 1 - 1, Nat.sub_lt (M.pos 1) (by decide)⟩
  g i' j'

@[simp] theorem q0BoundaryExt_of_lt (M : RectMesh 2) (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    {i j : ℕ} (hi : i < M.N 0) (hj : j < M.N 1) :
    q0BoundaryExt M g i j = g ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [q0BoundaryExt, hi, hj]

theorem q0BoundaryExt_right_boundary (M : RectMesh 2) (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    (j : Fin (M.N 1)) :
    q0BoundaryExt M g (M.N 0) j.val =
      g ⟨M.N 0 - 1, Nat.sub_lt (M.pos 0) (by decide)⟩ j := by
  simp [q0BoundaryExt, j.isLt]

theorem q0BoundaryExt_top_boundary (M : RectMesh 2) (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    (i : Fin (M.N 0)) :
    q0BoundaryExt M g i.val (M.N 1) =
      g i ⟨M.N 1 - 1, Nat.sub_lt (M.pos 1) (by decide)⟩ := by
  simp [q0BoundaryExt, i.isLt]

/-- Cell index constructor `(i, j)` on a 2D rectangular mesh `M : RectMesh 2`. -/
def cellIdx2D (M : RectMesh 2) (i : Fin (M.N 0)) (j : Fin (M.N 1)) : CellIdx M
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

@[simp] theorem cellIdx2D_zero (M : RectMesh 2) (i : Fin (M.N 0)) (j : Fin (M.N 1)) :
    cellIdx2D M i j 0 = i := rfl

@[simp] theorem cellIdx2D_one (M : RectMesh 2) (i : Fin (M.N 0)) (j : Fin (M.N 1)) :
    cellIdx2D M i j 1 = j := rfl

/-- Piecewise-constant function in `BrokenQSpace M 0` built from 2D cell values `g i j`. -/
noncomputable def piecewiseConst2D (M : RectMesh 2) (g : Fin (M.N 0) → Fin (M.N 1) → ℝ) :
    BrokenQSpace M 0 :=
  BrokenQSpace.ofCellConst M 0 (fun idx ↦ g (idx 0) (idx 1))

@[simp] theorem evalCell_piecewiseConst2D (M : RectMesh 2)
    (g : Fin (M.N 0) → Fin (M.N 1) → ℝ) (i : Fin (M.N 0)) (j : Fin (M.N 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (piecewiseConst2D M g).evalCell (cellIdx2D M i j) x = g i j := by
  simp [piecewiseConst2D]

private lemma altFluxF_piecewiseConst2D_eval_eq (M : RectMesh 2)
    (u : EuclideanSpace ℝ (Fin 2)) (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    (idx : CellIdx M) (k : Fin 2) (side : FaceSide) (x y : EuclideanSpace ℝ (Fin 2)) :
    altFluxF M u (piecewiseConst2D M g) idx k side x =
      altFluxF M u (piecewiseConst2D M g) idx k side y := by
  simp only [altFluxF_def, piecewiseConst2D, BrokenQSpace.evalCell_ofCellConst]

private lemma indicator_cell_q0_test (M : RectMesh 2) (k₀ : Fin 2)
    (i : Fin (M.N 0)) (j : Fin (M.N 1)) :
    let V : BrokenVecQSpace M 0 := fun k ↦
      if k = k₀ then
        BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
      else 0
    ∀ G : BrokenVecQSpace M 0,
      brokenVecL2Inner M G V =
        (G k₀).evalCell (cellIdx2D M i j) (WithLp.toLp 2 0) * M.cellVolume (cellIdx2D M i j) := by
  intro V G
  rw [brokenVecL2Inner_def, Finset.sum_eq_single k₀]
  · rw [brokenL2Inner_def, Finset.sum_eq_single (cellIdx2D M i j)]
    · have hpt : ∀ x,
          (G k₀).evalCell (cellIdx2D M i j) x * (V k₀).evalCell (cellIdx2D M i j) x =
            (G k₀).evalCell (cellIdx2D M i j) (WithLp.toLp 2 0) := by
        intro x
        rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero (G k₀) (cellIdx2D M i j) x,
          BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero (G k₀) (cellIdx2D M i j)
            (WithLp.toLp 2 0)]
        simp [V]
      simp_rw [hpt, setIntegral_const, smul_eq_mul, M.volume_real_cell, mul_comm]
    · intro idx _ hne
      simp [V, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro k _ hne
    simp [V, hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma fluxPairing_q0_coord_pos (M : RectMesh 2)
    {u : EuclideanSpace ℝ (Fin 2)} (k₀ : Fin 2) (_huk : 0 < u k₀)
    (g : Fin (M.N 0) → Fin (M.N 1) → ℝ) (i : Fin (M.N 0)) (j : Fin (M.N 1)) :
    let V : BrokenVecQSpace M 0 := fun k ↦
      if k = k₀ then
        BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
      else 0
    boundaryFluxPairingF M u (piecewiseConst2D M g) V =
      volume.real (M.faceDomain (cellIdx2D M i j) k₀) *
        (altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) k₀ .upper (WithLp.toLp 2 0) -
         altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) k₀ .lower (WithLp.toLp 2 0)) := by
  intro V
  rw [boundaryFluxPairingF_def, Finset.sum_eq_single (cellIdx2D M i j)]
  · rw [Finset.sum_eq_single k₀]
    · have hf : (Finset.univ : Finset FaceSide) = {.upper, .lower} := by
        ext s; cases s <;> simp
      rw [hf, Finset.sum_pair (by decide)]
      have hpt : ∀ side : FaceSide, ∀ y,
          altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) k₀ side
            (RectMesh.slicePoint k₀ (M.faceCoord (cellIdx2D M i j) k₀ side) y) *
            (V k₀).evalCell (cellIdx2D M i j)
              (RectMesh.slicePoint k₀ (M.faceCoord (cellIdx2D M i j) k₀ side) y) =
          altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) k₀ side (WithLp.toLp 2 0) := by
        intro side y
        simp only [V, ↓reduceIte, BrokenQSpace.evalCell_ofCellConst, mul_one]
        exact altFluxF_piecewiseConst2D_eval_eq M u g (cellIdx2D M i j) k₀ side _ _
      simp_rw [hpt, setIntegral_const, smul_eq_mul, RectMesh.faceSign_upper,
        RectMesh.faceSign_lower]
      ring
    · intro k _ hne; simp [V, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro idx _ hne
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun side _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk; simp [V, hne]
    · simp [V, hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Closed-form Cartesian $Q^0$ discrete parallel gradient on cell `(i, j)` for $u_0 > 0$:
$(\partial_{\parallel, h} g)_{i, j} =
(g^{\mathrm{ext}}_{i+1, j} - g_{i, j}) / \Delta p_\parallel^i$. -/
theorem discreteGradD_q0_parallel (M : RectMesh 2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu₀ : 0 < u 0)
    (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    (i : Fin (M.N 0)) (j : Fin (M.N 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    (discreteGradD M 0 u (piecewiseConst2D M g) 0).evalCell (cellIdx2D M i j) x =
      (q0BoundaryExt M g (i.val + 1) j.val - g i j) / (M.grid 0).width i := by
  let V : BrokenVecQSpace M 0 := fun k ↦
    if k = 0 then
      BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
    else 0
  have hspec := discreteGradD_spec M 0 u (piecewiseConst2D M g) V
  have hlhs := indicator_cell_q0_test M 0 i j (discreteGradD M 0 u (piecewiseConst2D M g))
  have hdiv0 : brokenDivPairing M (piecewiseConst2D M g) V = 0 := by
    simp only [brokenDivPairing_def, divCell_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have h0 : ∀ y, (piecewiseConst2D M g).evalCell idx y *
        ∑ k : Fin 2, (V k).gradCell idx k y = 0 := by
      intro y
      have hV0 : ∀ k : Fin 2, (V k).gradCell idx k y = 0 := fun k ↦
        BrokenQSpace.gradCell_eq_zero_of_deg_zero (V k) idx k y
      simp [hV0]
    simp_rw [h0]
    simp
  have hrhs := fluxPairing_q0_coord_pos M 0 hu₀ g i j
  dsimp only at hlhs hrhs
  rw [hspec, hdiv0, neg_zero, zero_add, hrhs] at hlhs
  have hconst : (discreteGradD M 0 u (piecewiseConst2D M g) 0).evalCell (cellIdx2D M i j) x =
      (discreteGradD M 0 u (piecewiseConst2D M g) 0).evalCell (cellIdx2D M i j)
        (WithLp.toLp 2 0) := by
    rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ x,
      BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ (WithLp.toLp 2 0)]
  have hlo : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .lower (WithLp.toLp 2 0) =
      g i j := by
    by_cases hi : isInteriorFace M (cellIdx2D M i j) 0 .lower
    · have hlt : RectMesh.faceSign .lower * u 0 < 0 := by
        rw [RectMesh.faceSign_lower]; linarith
      rw [altFluxF_def, ite_eq_left (Or.inl hlt), evalCell_piecewiseConst2D]
    · simp [altFluxF_of_boundary M u _ hi, piecewiseConst2D]
  have hup : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .upper (WithLp.toLp 2 0) =
      q0BoundaryExt M g (i.val + 1) j.val := by
    by_cases hi : i.val + 1 < M.N 0
    · have hint : isInteriorFace M (cellIdx2D M i j) 0 .upper := hi
      have hnot : ¬ (RectMesh.faceSign .upper * u 0 < 0 ∨
          ¬ isInteriorFace M (cellIdx2D M i j) 0 .upper) := by
        push Not; exact ⟨by rw [RectMesh.faceSign_upper]; linarith, hint⟩
      rw [altFluxF_def, ite_eq_right hnot]
      have hnbr : neighborCellIdx M (cellIdx2D M i j) 0 .upper =
          cellIdx2D M ⟨i.val + 1, hi⟩ j := by
        rw [neighborCellIdx_upper_of_lt M (cellIdx2D M i j) 0 hi]
        ext k; fin_cases k <;> simp
      rw [hnbr, evalCell_piecewiseConst2D, q0BoundaryExt_of_lt M g hi j.isLt]
    · have hb : ¬ isInteriorFace M (cellIdx2D M i j) 0 .upper := hi
      rw [altFluxF_of_boundary M u _ hb, evalCell_piecewiseConst2D]
      have hnot : ¬ (i.val + 1 < M.N 0) := hi
      have heq : (⟨M.N 0 - 1, Nat.sub_lt (M.pos 0) (by decide)⟩ : Fin (M.N 0)) = i :=
        Fin.ext (by dsimp only; have := i.isLt; omega)
      simp only [q0BoundaryExt, dite_eq_right hnot, dite_eq_left j.isLt, heq]
  rw [hconst]
  have hface_pos : 0 < volume.real (M.faceDomain (cellIdx2D M i j) 0) := by
    rw [M.volume_real_faceDomain]
    exact Finset.prod_pos fun q _ ↦ (M.grid q.1).width_pos _
  have hw_pos : 0 < (M.grid 0).width i := (M.grid 0).width_pos i
  rw [hup, hlo, M.cellVolume_eq_width_mul_face (cellIdx2D M i j) 0, cellIdx2D_zero] at hlhs
  have hlhs' : (discreteGradD M 0 u (piecewiseConst2D M g) 0).evalCell (cellIdx2D M i j)
      (WithLp.toLp 2 0) * ((M.grid 0).width i * volume.real (M.faceDomain (cellIdx2D M i j) 0)) =
      volume.real (M.faceDomain (cellIdx2D M i j) 0) *
        (q0BoundaryExt M g (i.val + 1) j.val - g i j) :=
    hlhs.symm
  have hcancel : (discreteGradD M 0 u (piecewiseConst2D M g) 0).evalCell (cellIdx2D M i j)
      (WithLp.toLp 2 0) * (M.grid 0).width i =
      q0BoundaryExt M g (i.val + 1) j.val - g i j :=
    mul_right_cancel₀ hface_pos.ne' (by linear_combination hlhs')
  exact (eq_div_iff hw_pos.ne').mpr hcancel

/-- Closed-form Cartesian $Q^0$ discrete perpendicular gradient on cell `(i, j)` for $u_1 > 0$:
$(\partial_{\perp, h}^{\mathrm{Cart}} g)_{i, j} =
(g^{\mathrm{ext}}_{i, j+1} - g_{i, j}) / \Delta p_\perp^j$. -/
theorem discreteGradD_q0_perp_cartesian (M : RectMesh 2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu₁ : 0 < u 1)
    (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    (i : Fin (M.N 0)) (j : Fin (M.N 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    (discreteGradD M 0 u (piecewiseConst2D M g) 1).evalCell (cellIdx2D M i j) x =
      (q0BoundaryExt M g i.val (j.val + 1) - g i j) / (M.grid 1).width j := by
  let V : BrokenVecQSpace M 0 := fun k ↦
    if k = 1 then
      BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
    else 0
  have hspec := discreteGradD_spec M 0 u (piecewiseConst2D M g) V
  have hlhs := indicator_cell_q0_test M 1 i j (discreteGradD M 0 u (piecewiseConst2D M g))
  have hdiv0 : brokenDivPairing M (piecewiseConst2D M g) V = 0 := by
    simp only [brokenDivPairing_def, divCell_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have h0 : ∀ y, (piecewiseConst2D M g).evalCell idx y *
        ∑ k : Fin 2, (V k).gradCell idx k y = 0 := by
      intro y
      have hV0 : ∀ k : Fin 2, (V k).gradCell idx k y = 0 := fun k ↦
        BrokenQSpace.gradCell_eq_zero_of_deg_zero (V k) idx k y
      simp [hV0]
    simp_rw [h0]
    simp
  have hrhs := fluxPairing_q0_coord_pos M 1 hu₁ g i j
  dsimp only at hlhs hrhs
  rw [hspec, hdiv0, neg_zero, zero_add, hrhs] at hlhs
  have hconst : (discreteGradD M 0 u (piecewiseConst2D M g) 1).evalCell (cellIdx2D M i j) x =
      (discreteGradD M 0 u (piecewiseConst2D M g) 1).evalCell (cellIdx2D M i j)
        (WithLp.toLp 2 0) := by
    rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ x,
      BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ (WithLp.toLp 2 0)]
  have hlo : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 1 .lower (WithLp.toLp 2 0) =
      g i j := by
    by_cases hi : isInteriorFace M (cellIdx2D M i j) 1 .lower
    · have hlt : RectMesh.faceSign .lower * u 1 < 0 := by
        rw [RectMesh.faceSign_lower]; linarith
      rw [altFluxF_def, ite_eq_left (Or.inl hlt), evalCell_piecewiseConst2D]
    · simp [altFluxF_of_boundary M u _ hi, piecewiseConst2D]
  have hup : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 1 .upper (WithLp.toLp 2 0) =
      q0BoundaryExt M g i.val (j.val + 1) := by
    by_cases hj : j.val + 1 < M.N 1
    · have hint : isInteriorFace M (cellIdx2D M i j) 1 .upper := hj
      have hnot : ¬ (RectMesh.faceSign .upper * u 1 < 0 ∨
          ¬ isInteriorFace M (cellIdx2D M i j) 1 .upper) := by
        push Not; exact ⟨by rw [RectMesh.faceSign_upper]; linarith, hint⟩
      rw [altFluxF_def, ite_eq_right hnot]
      have hnbr : neighborCellIdx M (cellIdx2D M i j) 1 .upper =
          cellIdx2D M i ⟨j.val + 1, hj⟩ := by
        rw [neighborCellIdx_upper_of_lt M (cellIdx2D M i j) 1 hj]
        ext k; fin_cases k <;> simp
      rw [hnbr, evalCell_piecewiseConst2D, q0BoundaryExt_of_lt M g i.isLt hj]
    · have hb : ¬ isInteriorFace M (cellIdx2D M i j) 1 .upper := hj
      rw [altFluxF_of_boundary M u _ hb, evalCell_piecewiseConst2D]
      have hnot : ¬ (j.val + 1 < M.N 1) := hj
      have heq : (⟨M.N 1 - 1, Nat.sub_lt (M.pos 1) (by decide)⟩ : Fin (M.N 1)) = j :=
        Fin.ext (by dsimp only; have := j.isLt; omega)
      simp only [q0BoundaryExt, dite_eq_left i.isLt, dite_eq_right hnot, heq]
  rw [hconst]
  have hface_pos : 0 < volume.real (M.faceDomain (cellIdx2D M i j) 1) := by
    rw [M.volume_real_faceDomain]
    exact Finset.prod_pos fun q _ ↦ (M.grid q.1).width_pos _
  have hw_pos : 0 < (M.grid 1).width j := (M.grid 1).width_pos j
  rw [hup, hlo, M.cellVolume_eq_width_mul_face (cellIdx2D M i j) 1, cellIdx2D_one] at hlhs
  have hlhs' : (discreteGradD M 0 u (piecewiseConst2D M g) 1).evalCell (cellIdx2D M i j)
      (WithLp.toLp 2 0) * ((M.grid 1).width j * volume.real (M.faceDomain (cellIdx2D M i j) 1)) =
      volume.real (M.faceDomain (cellIdx2D M i j) 1) *
        (q0BoundaryExt M g i.val (j.val + 1) - g i j) :=
    hlhs.symm
  have hcancel : (discreteGradD M 0 u (piecewiseConst2D M g) 1).evalCell (cellIdx2D M i j)
      (WithLp.toLp 2 0) * (M.grid 1).width j =
      q0BoundaryExt M g i.val (j.val + 1) - g i j :=
    mul_right_cancel₀ hface_pos.ne' (by linear_combination hlhs')
  exact (eq_div_iff hw_pos.ne').mpr hcancel

/-- Radial cell midpoint $p_\perp^{i+1/2, j} = (p_\perp^{j-1/2} + p_\perp^{j+1/2}) / 2$ along
axis `1`. -/
noncomputable def pPerpMid (M : RectMesh 2) (j : Fin (M.N 1)) : ℝ :=
  (M.grid 1).midpoint j

/-- Radial cell upper face coordinate $p_\perp^{i, j+1/2} = p_\perp^{j+1/2}$ along axis `1`. -/
def pPerpUpper (M : RectMesh 2) (j : Fin (M.N 1)) : ℝ :=
  (M.grid 1).upper j

theorem pPerpMid_pos (M : RectMesh 2) (hp₀ : 0 ≤ (M.grid 1).nodes 0) (j : Fin (M.N 1)) :
    0 < pPerpMid M j := by
  have hlo : 0 ≤ (M.grid 1).lower j :=
    hp₀.trans ((M.grid 1).strictMono.monotone (Fin.zero_le _))
  have hlt := (M.grid 1).lower_lt_upper j
  change 0 < ((M.grid 1).lower j + (M.grid 1).upper j) / 2
  linarith

/-- Axisymmetric cylindrical $2\pi p_\perp$-weighted broken $L^2$ scalar inner product. -/
noncomputable def cylindricalBrokenL2Inner {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (φ ψ : BrokenQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∫ x in M.cell idx,
    (2 * Real.pi * x 1) * φ.evalCell idx x * ψ.evalCell idx x

/-- Axisymmetric cylindrical $2\pi p_\perp$-weighted broken vector $L^2$ inner product. -/
noncomputable def cylindricalBrokenVecL2Inner {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (V W : BrokenVecQSpace M deg) : ℝ :=
  ∑ k : Fin 2, cylindricalBrokenL2Inner M (V k) (W k)

/-- Axisymmetric cylindrical $2\pi p_\perp$-weighted volume divergence pairing. -/
noncomputable def cylindricalDivPairing {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∫ x in M.cell idx,
    2 * Real.pi * φ.evalCell idx x *
      (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x + x 1 * (V 1).gradCell idx 1 x)

/-- Axisymmetric cylindrical $2\pi p_\perp$-weighted boundary flux pairing. -/
noncomputable def cylindricalFluxPairingF {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (u : EuclideanSpace ℝ (Fin 2)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∑ k : Fin 2, ∑ side : FaceSide,
    RectMesh.faceSign side *
      ∫ y in M.faceDomain idx k,
        (2 * Real.pi * (RectMesh.slicePoint k (M.faceCoord idx k side) y 1)) *
          altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
          (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)

theorem cylindricalBrokenL2Inner_comm {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (φ ψ : BrokenQSpace M deg) :
    cylindricalBrokenL2Inner M φ ψ = cylindricalBrokenL2Inner M ψ φ := by
  simp only [cylindricalBrokenL2Inner]
  refine Finset.sum_congr rfl fun idx _ ↦ setIntegral_congr_fun (M.measurableSet_cell idx)
    fun x _ ↦ by ring

theorem cylindricalBrokenL2Inner_self_nonneg {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (hp₀ : 0 ≤ (M.grid 1).nodes 0) (φ : BrokenQSpace M deg) :
    0 ≤ cylindricalBrokenL2Inner M φ φ := by
  refine Finset.sum_nonneg fun idx _ ↦ setIntegral_nonneg (M.measurableSet_cell idx) fun x hx ↦ ?_
  have hx1_pos : 0 < x 1 := by
    have hlo : 0 ≤ (M.grid 1).lower (idx 1) :=
      hp₀.trans ((M.grid 1).strictMono.monotone (Fin.zero_le _))
    exact lt_of_le_of_lt hlo (hx 1).1
  have hpi : 0 ≤ 2 * Real.pi * x 1 := by positivity
  rw [mul_assoc]
  exact mul_nonneg hpi (mul_self_nonneg (φ.evalCell idx x))

theorem cylindricalBrokenVecL2Inner_self_eq_zero_iff {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (hp₀ : 0 ≤ (M.grid 1).nodes 0) (V : BrokenVecQSpace M deg) :
    cylindricalBrokenVecL2Inner M V V = 0 ↔ V = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h; simp [cylindricalBrokenVecL2Inner, cylindricalBrokenL2Inner]⟩
  rw [cylindricalBrokenVecL2Inner, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ cylindricalBrokenL2Inner_self_nonneg M hp₀ (V k))] at h
  ext k idx
  have hk := h k (Finset.mem_univ k)
  rw [cylindricalBrokenL2Inner, Finset.sum_eq_zero_iff_of_nonneg] at hk
  · have hcell := hk idx (Finset.mem_univ idx)
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (2 * Real.pi * x 1) * (V k).evalCell idx x * (V k).evalCell idx x
    have hcont : Continuous F :=
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
        (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _)
    have hint : IntegrableOn F (M.cell idx) volume := integrableOn_cell_of_continuous M idx hcont
    have hnonneg : 0 ≤ᵐ[volume.restrict (M.cell idx)] F := by
      refine ae_restrict_of_forall_mem (M.measurableSet_cell idx) fun x hx ↦ ?_
      have hx1_pos : 0 < x 1 :=
        lt_of_le_of_lt (hp₀.trans ((M.grid 1).strictMono.monotone (Fin.zero_le _))) (hx 1).1
      dsimp [F]
      rw [mul_assoc]
      exact mul_nonneg (by positivity) (mul_self_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hcell
    have heqOn := Measure.eqOn_open_of_ae_eq hae (M.isOpen_cell idx)
      hcont.continuousOn continuousOn_const
    have hp_zero : ((V k).cellPoly idx).1 = 0 := by
      refine MvPolynomial.funext_set (fun m : Fin 2 ↦ (M.grid m).cell (idx m))
        (fun m ↦ Set.Ioo_infinite ((M.grid m).lower_lt_upper (idx m))) fun y hy ↦ ?_
      have hx : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 2)) ∈ M.cell idx :=
        fun m ↦ hy m (Set.mem_univ m)
      have hx1_pos : 0 < y 1 :=
        lt_of_le_of_lt (hp₀.trans ((M.grid 1).strictMono.monotone (Fin.zero_le _))) (hx 1).1
      have hF0 : F (WithLp.toLp 2 y) = 0 := heqOn hx
      have hnz : 2 * Real.pi * y 1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne')
        hx1_pos.ne'
      dsimp [F] at hF0
      rw [mul_assoc] at hF0
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hF0).resolve_left hnz)
    have hsub : (V k).cellPoly idx = 0 := Subtype.ext hp_zero
    simp [hsub]
  · intro idx _
    refine setIntegral_nonneg (M.measurableSet_cell idx) fun x hx ↦ ?_
    have hx1_pos : 0 < x 1 :=
      lt_of_le_of_lt (hp₀.trans ((M.grid 1).strictMono.monotone (Fin.zero_le _))) (hx 1).1
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)

/-- Axisymmetric cylindrical $2\pi p_\perp$-weighted Riesz equivalence onto the dual space. -/
noncomputable def cylindricalVecRieszEquiv (M : RectMesh 2) (hp₀ : 0 ≤ (M.grid 1).nodes 0)
    (deg : Fin 2 → ℕ) :
    BrokenVecQSpace M deg ≃ₗ[ℝ] Module.Dual ℝ (BrokenVecQSpace M deg) :=
  rieszEquivOfPosDef
    { toFun := fun V ↦
        { toFun := fun W ↦ cylindricalBrokenVecL2Inner M V W
          map_add' := fun W₁ W₂ ↦ by
            simp only [cylindricalBrokenVecL2Inner, cylindricalBrokenL2Inner, Pi.add_apply,
              BrokenQSpace.evalCell_add, mul_add, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun idx _ ↦
              integral_add ?_ ?_
            · exact integrableOn_cell_of_continuous M idx
                (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
                  (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _))
            · exact integrableOn_cell_of_continuous M idx
                (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
                  (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _))
          map_smul' := fun c W ↦ by
            simp only [cylindricalBrokenVecL2Inner, cylindricalBrokenL2Inner, Pi.smul_apply,
              BrokenQSpace.evalCell_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
            have hpt : (fun x ↦ 2 * Real.pi * x 1 * (V k).evalCell idx x *
                  (c * (W k).evalCell idx x)) =
                fun x ↦ c * (2 * Real.pi * x 1 * (V k).evalCell idx x *
                  (W k).evalCell idx x) := funext fun _ ↦ by ring
            rw [hpt, integral_const_mul] }
      map_add' := fun V₁ V₂ ↦ LinearMap.ext fun W ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          cylindricalBrokenVecL2Inner, cylindricalBrokenL2Inner, Pi.add_apply,
          BrokenQSpace.evalCell_add, mul_add, add_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hint : (∫ x in M.cell idx,
              ((2 * Real.pi * x 1 * (V₁ k).evalCell idx x * (W k).evalCell idx x) +
                (2 * Real.pi * x 1 * (V₂ k).evalCell idx x * (W k).evalCell idx x))) =
            (∫ x in M.cell idx, 2 * Real.pi * x 1 * (V₁ k).evalCell idx x * (W k).evalCell idx x) +
            (∫ x in M.cell idx, 2 * Real.pi * x 1 * (V₂ k).evalCell idx x * (W k).evalCell idx x) :=
          integral_add
            (integrableOn_cell_of_continuous M idx
              (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
                (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _)))
            (integrableOn_cell_of_continuous M idx
              (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
                (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _)))
        have hcongr : (∫ x in M.cell idx,
              (2 * Real.pi * x 1 * (V₁ k).evalCell idx x +
                2 * Real.pi * x 1 * (V₂ k).evalCell idx x) * (W k).evalCell idx x) =
            ∫ x in M.cell idx,
              ((2 * Real.pi * x 1 * (V₁ k).evalCell idx x * (W k).evalCell idx x) +
                (2 * Real.pi * x 1 * (V₂ k).evalCell idx x * (W k).evalCell idx x)) :=
          setIntegral_congr_fun (M.measurableSet_cell idx) fun x _ ↦ by ring
        rw [← hint]
      map_smul' := fun c V ↦ LinearMap.ext fun W ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          cylindricalBrokenVecL2Inner, cylindricalBrokenL2Inner, Pi.smul_apply,
          BrokenQSpace.evalCell_smul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
        have hpt : (fun x ↦ 2 * Real.pi * x 1 * (c * (V k).evalCell idx x) *
              (W k).evalCell idx x) =
            fun x ↦ c * (2 * Real.pi * x 1 * (V k).evalCell idx x *
              (W k).evalCell idx x) := funext fun _ ↦ by ring
        rw [hpt, integral_const_mul] }
    (fun V hV ↦ (cylindricalBrokenVecL2Inner_self_eq_zero_iff M hp₀ V).mp hV)

/-- Linear functional defining the cylindrical discrete gradient. -/
noncomputable def cylindricalDiscreteGradDRhs (M : RectMesh 2) (deg : Fin 2 → ℕ)
    (u : EuclideanSpace ℝ (Fin 2)) (φ : BrokenQSpace M deg) :
    Module.Dual ℝ (BrokenVecQSpace M deg) where
  toFun V := -cylindricalDivPairing M φ V + cylindricalFluxPairingF M u φ V
  map_add' V₁ V₂ := by
    have hdiv : cylindricalDivPairing M φ (V₁ + V₂) =
        cylindricalDivPairing M φ V₁ + cylindricalDivPairing M φ V₂ := by
      simp only [cylindricalDivPairing, Pi.add_apply, BrokenQSpace.evalCell_add,
        BrokenQSpace.gradCell_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hpt : (fun x ↦ 2 * Real.pi * φ.evalCell idx x *
            (x 1 * ((V₁ 0).gradCell idx 0 x + (V₂ 0).gradCell idx 0 x) +
              ((V₁ 1).evalCell idx x + (V₂ 1).evalCell idx x) +
              x 1 * ((V₁ 1).gradCell idx 1 x + (V₂ 1).gradCell idx 1 x))) =
          fun x ↦
            2 * Real.pi * φ.evalCell idx x *
              (x 1 * (V₁ 0).gradCell idx 0 x + (V₁ 1).evalCell idx x +
                x 1 * (V₁ 1).gradCell idx 1 x) +
            2 * Real.pi * φ.evalCell idx x *
              (x 1 * (V₂ 0).gradCell idx 0 x + (V₂ 1).evalCell idx x +
                x 1 * (V₂ 1).gradCell idx 1 x) := funext fun _ ↦ by ring
      rw [hpt]
      exact integral_add
        (integrableOn_cell_of_continuous M idx ((continuous_const.mul
          (continuous_mvPoly_eval_eucl _)).mul
            ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul
              (continuous_mvPoly_eval_eucl _)).add (continuous_mvPoly_eval_eucl _)).add
              ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul
                (continuous_mvPoly_eval_eucl _)))))
        (integrableOn_cell_of_continuous M idx ((continuous_const.mul
          (continuous_mvPoly_eval_eucl _)).mul
            ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul
              (continuous_mvPoly_eval_eucl _)).add (continuous_mvPoly_eval_eucl _)).add
              ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul
                (continuous_mvPoly_eval_eucl _)))))
    have hflux : cylindricalFluxPairingF M u φ (V₁ + V₂) =
        cylindricalFluxPairingF M u φ V₁ + cylindricalFluxPairingF M u φ V₂ := by
      simp only [cylindricalFluxPairingF, Pi.add_apply, BrokenQSpace.evalCell_add, mul_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun side _ ↦ ?_
      have hcont_s : Continuous (fun y : {j : Fin 2 // j ≠ k} → ℝ ↦
          2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1) := by
        refine continuous_const.mul ?_
        by_cases hk1 : (1 : Fin 2) = k
        · subst hk1; simp only [RectMesh.slicePoint_apply_self]; exact continuous_const
        · simp_rw [RectMesh.slicePoint_apply_ne k _ _ hk1]
          exact continuous_apply (⟨1, hk1⟩ : {j : Fin 2 // j ≠ k})
      have hint := integral_add
        (integrableOn_faceDomain_of_continuous M idx k
          ((hcont_s.mul (continuous_slice_altFluxF u φ idx k side (M.faceCoord idx k side))).mul
            (continuous_slice_evalCell (V₁ k) idx k (M.faceCoord idx k side))))
        (integrableOn_faceDomain_of_continuous M idx k
          ((hcont_s.mul (continuous_slice_altFluxF u φ idx k side (M.faceCoord idx k side))).mul
            (continuous_slice_evalCell (V₂ k) idx k (M.faceCoord idx k side))))
      rw [← mul_add]
      exact congrArg (RectMesh.faceSign side * ·) hint
    rw [hdiv, hflux]
    ring
  map_smul' c V := by
    have hdiv : cylindricalDivPairing M φ (c • V) = c * cylindricalDivPairing M φ V := by
      simp only [cylindricalDivPairing, Pi.smul_apply, BrokenQSpace.evalCell_smul,
        BrokenQSpace.gradCell_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hpt : (fun x ↦ 2 * Real.pi * φ.evalCell idx x *
            (x 1 * (c * (V 0).gradCell idx 0 x) + c * (V 1).evalCell idx x +
              x 1 * (c * (V 1).gradCell idx 1 x))) =
          fun x ↦ c * (2 * Real.pi * φ.evalCell idx x *
            (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
              x 1 * (V 1).gradCell idx 1 x)) := funext fun _ ↦ by ring
      rw [hpt, integral_const_mul]
    have hflux : cylindricalFluxPairingF M u φ (c • V) =
        c * cylindricalFluxPairingF M u φ V := by
      simp only [cylindricalFluxPairingF, Pi.smul_apply, BrokenQSpace.evalCell_smul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun side _ ↦ ?_
      have hpt : (fun y ↦ 2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
            altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            (c * (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y))) =
          fun y ↦ c * (2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
            altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) :=
        funext fun _ ↦ by ring
      rw [hpt, integral_const_mul]
      ring
    simp only [RingHom.id_apply, smul_eq_mul, hdiv, hflux]
    ring

/-- Axisymmetric cylindrical $2\pi p_\perp$-weighted discrete gradient operator
$\nabla_{\mathbf{p}, h} \varphi \in \mathcal{V}$. -/
noncomputable def cylindricalDiscreteGradD (M : RectMesh 2) (hp₀ : 0 ≤ (M.grid 1).nodes 0)
    (deg : Fin 2 → ℕ) (u : EuclideanSpace ℝ (Fin 2)) (φ : BrokenQSpace M deg) :
    BrokenVecQSpace M deg :=
  (cylindricalVecRieszEquiv M hp₀ deg).symm (cylindricalDiscreteGradDRhs M deg u φ)

theorem cylindricalDiscreteGradD_spec (M : RectMesh 2) (hp₀ : 0 ≤ (M.grid 1).nodes 0)
    (deg : Fin 2 → ℕ) (u : EuclideanSpace ℝ (Fin 2)) (φ : BrokenQSpace M deg)
    (V : BrokenVecQSpace M deg) :
    cylindricalBrokenVecL2Inner M (cylindricalDiscreteGradD M hp₀ deg u φ) V =
      -cylindricalDivPairing M φ V + cylindricalFluxPairingF M u φ V := by
  have h := congrArg (fun f : Module.Dual ℝ (BrokenVecQSpace M deg) ↦ f V)
    ((cylindricalVecRieszEquiv M hp₀ deg).apply_symm_apply
      (cylindricalDiscreteGradDRhs M deg u φ))
  change (cylindricalVecRieszEquiv M hp₀ deg
      (cylindricalDiscreteGradD M hp₀ deg u φ)) V =
    (cylindricalDiscreteGradDRhs M deg u φ) V at h
  dsimp only [cylindricalVecRieszEquiv, cylindricalDiscreteGradDRhs, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk] at h
  exact h

private lemma setIntegral_cell2D_pPerp (M : RectMesh 2) (i : Fin (M.N 0)) (j : Fin (M.N 1)) :
    (∫ x in M.cell (cellIdx2D M i j), (2 * Real.pi * x 1)) =
      2 * Real.pi * pPerpMid M j * M.cellVolume (cellIdx2D M i j) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 1) :=
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
  rw [setIntegral_cell_eq_face_iterated M (cellIdx2D M i j) 1 hcont]
  have hint_t : (∫ t in ((M.grid 1).lower j)..((M.grid 1).upper j), 2 * Real.pi * t) =
      2 * Real.pi * pPerpMid M j * (M.grid 1).width j := by
    have hpow : (∫ t in ((M.grid 1).lower j)..((M.grid 1).upper j), t) =
        ((M.grid 1).upper j ^ 2 / 2) - ((M.grid 1).lower j ^ 2 / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t ^ 2 / 2)
        (fun t _ ↦ ?_) (continuous_id.intervalIntegrable _ _)
      have hd : HasDerivAt (fun s : ℝ ↦ s * s / 2) ((1 * t + t * 1) / 2) t :=
        ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
      have hfn : (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ s * s / 2 := funext fun s ↦ by ring
      rw [hfn]
      simpa [show (1 * t + t * 1) / 2 = t by ring] using hd
    rw [intervalIntegral.integral_const_mul, hpow]
    simp only [pPerpMid, Grid1D.midpoint_apply, Grid1D.width_apply]
    ring
  have hpt : ∀ y : {k : Fin 2 // k ≠ 1} → ℝ,
      (∫ t in ((M.grid 1).lower (cellIdx2D M i j 1))..((M.grid 1).upper (cellIdx2D M i j 1)),
        2 * Real.pi * (RectMesh.slicePoint 1 t y) 1) =
      2 * Real.pi * pPerpMid M j * (M.grid 1).width j := by
    intro y
    simpa [RectMesh.slicePoint_apply_self, cellIdx2D_one] using hint_t
  simp_rw [hpt, setIntegral_const, smul_eq_mul, M.cellVolume_eq_width_mul_face (cellIdx2D M i j) 1,
    cellIdx2D_one]
  ring

private lemma setIntegral_face0_pPerp (M : RectMesh 2) (i : Fin (M.N 0)) (j : Fin (M.N 1)) :
    (∫ y in M.faceDomain (cellIdx2D M i j) 0,
        2 * Real.pi * (RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 .upper) y 1)) =
      2 * Real.pi * pPerpMid M j * volume.real (M.faceDomain (cellIdx2D M i j) 0) ∧
    (∫ y in M.faceDomain (cellIdx2D M i j) 0,
        2 * Real.pi * (RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 .lower) y 1)) =
      2 * Real.pi * pPerpMid M j * volume.real (M.faceDomain (cellIdx2D M i j) 0) := by
  have heq : ∀ side : FaceSide,
      (∫ y in M.faceDomain (cellIdx2D M i j) 0,
          2 * Real.pi * (RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 side) y 1)) =
        2 * Real.pi * pPerpMid M j * volume.real (M.faceDomain (cellIdx2D M i j) 0) := by
    intro side
    let instU : Unique {k : Fin 2 // k ≠ 0} :=
      { default := ⟨1, by decide⟩
        uniq := fun ⟨k, hk⟩ ↦ Subtype.ext (by
          fin_cases k
          · exact False.elim (hk rfl)
          · rfl) }
    let e0 : ({k : Fin 2 // k ≠ 0} → ℝ) ≃ᵐ ℝ :=
      @MeasurableEquiv.funUnique {k : Fin 2 // k ≠ 0} ℝ instU _
    have hmp : MeasurePreserving e0 volume volume :=
      @volume_preserving_funUnique {k : Fin 2 // k ≠ 0} ℝ instU _
    have he_apply : ∀ y : {k : Fin 2 // k ≠ 0} → ℝ, e0 y = y ⟨1, by decide⟩ := fun _ ↦ rfl
    have hpre : e0 ⁻¹' ((M.grid 1).cell j) = M.faceDomain (cellIdx2D M i j) 0 := by
      ext y
      simp only [Set.mem_preimage, he_apply, RectMesh.faceDomain_def, Set.mem_pi, Set.mem_univ,
        forall_const]
      constructor
      · intro hy k
        have hk : k = ⟨1, by decide⟩ := Subtype.ext (by
          rcases k with ⟨kv, hkv⟩
          fin_cases kv
          · exact False.elim (hkv rfl)
          · rfl)
        rw [hk]
        exact hy
      · intro hy
        exact hy ⟨1, by decide⟩
    have hpt : ∀ y : {k : Fin 2 // k ≠ 0} → ℝ,
        2 * Real.pi * (RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 side) y 1) =
        2 * Real.pi * e0 y := by
      intro y
      rw [RectMesh.slicePoint_apply_ne 0 _ y (by decide), he_apply]
    simp_rw [hpt]
    have hpow : (∫ t in ((M.grid 1).lower j)..((M.grid 1).upper j), t) =
        ((M.grid 1).upper j ^ 2 / 2) - ((M.grid 1).lower j ^ 2 / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t ^ 2 / 2)
        (fun t _ ↦ ?_) (continuous_id.intervalIntegrable _ _)
      have hd : HasDerivAt (fun s : ℝ ↦ s * s / 2) ((1 * t + t * 1) / 2) t :=
        ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
      have hfn : (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ s * s / 2 := funext fun s ↦ by ring
      rw [hfn]
      simpa [show (1 * t + t * 1) / 2 = t by ring] using hd
    have hface_vol : volume.real (M.faceDomain (cellIdx2D M i j) 0) = (M.grid 1).width j := by
      rw [M.volume_real_faceDomain]
      rw [Finset.prod_eq_single ⟨1, by decide⟩]
      · rfl
      · intro k _ hk; exfalso; apply hk
        exact Subtype.ext (by
          rcases k with ⟨kv, hkv⟩
          fin_cases kv
          · exact False.elim (hkv rfl)
          · rfl)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← hpre, hmp.setIntegral_preimage_emb e0.measurableEmbedding (fun t ↦ 2 * Real.pi * t)
        ((M.grid 1).cell j),
      Grid1D.cell_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ((M.grid 1).lower_le_upper j),
      intervalIntegral.integral_const_mul, hpow, ← Grid1D.cell_def, hpre, hface_vol]
    simp only [pPerpMid, Grid1D.midpoint_apply, Grid1D.width_apply]
    ring
  exact ⟨heq .upper, heq .lower⟩

/-- Closed-form axisymmetric cylindrical $Q^0$ discrete parallel gradient on cell `(i, j)`:
$(\partial_{\parallel, h} g)_{i, j} =
(g^{\mathrm{ext}}_{i+1, j} - g_{i, j}) / \Delta p_\parallel^i$. -/
theorem cylindricalDiscreteGradD_q0_parallel (M : RectMesh 2) (hp₀ : 0 ≤ (M.grid 1).nodes 0)
    {u : EuclideanSpace ℝ (Fin 2)} (hu₀ : 0 < u 0)
    (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    (i : Fin (M.N 0)) (j : Fin (M.N 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 0).evalCell
        (cellIdx2D M i j) x =
      (q0BoundaryExt M g (i.val + 1) j.val - g i j) / (M.grid 0).width i := by
  let V : BrokenVecQSpace M 0 := fun k ↦
    if k = 0 then
      BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
    else 0
  have hspec := cylindricalDiscreteGradD_spec M hp₀ 0 u (piecewiseConst2D M g) V
  have hconst : (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 0).evalCell
        (cellIdx2D M i j) x =
      (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 0).evalCell
        (cellIdx2D M i j) (WithLp.toLp 2 0) := by
    rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ x,
      BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ (WithLp.toLp 2 0)]
  set G₀ : ℝ := (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 0).evalCell
    (cellIdx2D M i j) (WithLp.toLp 2 0)
  have hlhs : cylindricalBrokenVecL2Inner M
      (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g)) V =
      G₀ * (2 * Real.pi * pPerpMid M j * M.cellVolume (cellIdx2D M i j)) := by
    rw [cylindricalBrokenVecL2Inner, Finset.sum_eq_single 0]
    · rw [cylindricalBrokenL2Inner, Finset.sum_eq_single (cellIdx2D M i j)]
      · have hpt : ∀ y,
            2 * Real.pi * y 1 *
                (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 0).evalCell
                  (cellIdx2D M i j) y *
                (V 0).evalCell (cellIdx2D M i j) y =
              G₀ * (2 * Real.pi * y 1) := by
          intro y
          have hev : (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 0).evalCell
                (cellIdx2D M i j) y = G₀ := by
            rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ y]
            exact (BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ (WithLp.toLp 2 0)).symm
          rw [hev]
          have hV1 : (V 0).evalCell (cellIdx2D M i j) y = 1 := by
            change (if (0 : Fin 2) = 0 then
              BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
              else 0).evalCell (cellIdx2D M i j) y = 1
            rw [ite_eq_left rfl, BrokenQSpace.evalCell_ofCellConst, ite_eq_left rfl]
          rw [hV1]
          ring
        simp_rw [hpt]
        rw [integral_const_mul, setIntegral_cell2D_pPerp]
      · intro idx _ hne
        have h0 : ∀ y, (V 0).evalCell idx y = 0 := fun y ↦ by simp [V, hne]
        simp_rw [h0, mul_zero, integral_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hne; simp [V, hne, cylindricalBrokenL2Inner]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hdiv0 : cylindricalDivPairing M (piecewiseConst2D M g) V = 0 := by
    simp only [cylindricalDivPairing]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have hpt : ∀ y, 2 * Real.pi * (piecewiseConst2D M g).evalCell idx y *
        (y 1 * (V 0).gradCell idx 0 y + (V 1).evalCell idx y + y 1 * (V 1).gradCell idx 1 y) =
        0 := by
      intro y
      have h0 : (V 0).gradCell idx 0 y = 0 :=
        BrokenQSpace.gradCell_eq_zero_of_deg_zero (V 0) idx 0 y
      have h1 : (V 1).gradCell idx 1 y = 0 :=
        BrokenQSpace.gradCell_eq_zero_of_deg_zero (V 1) idx 1 y
      have h1e : (V 1).evalCell idx y = 0 := by simp [V]
      rw [h0, h1, h1e]
      ring
    simp_rw [hpt]
    simp
  have hlo : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .lower (WithLp.toLp 2 0) =
      g i j := by
    by_cases hi : isInteriorFace M (cellIdx2D M i j) 0 .lower
    · have hlt : RectMesh.faceSign .lower * u 0 < 0 := by
        rw [RectMesh.faceSign_lower]; linarith
      rw [altFluxF_def, ite_eq_left (Or.inl hlt), evalCell_piecewiseConst2D]
    · simp [altFluxF_of_boundary M u _ hi, piecewiseConst2D]
  have hup : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .upper (WithLp.toLp 2 0) =
      q0BoundaryExt M g (i.val + 1) j.val := by
    by_cases hi : i.val + 1 < M.N 0
    · have hint : isInteriorFace M (cellIdx2D M i j) 0 .upper := hi
      have hnot : ¬ (RectMesh.faceSign .upper * u 0 < 0 ∨
          ¬ isInteriorFace M (cellIdx2D M i j) 0 .upper) := by
        push Not; exact ⟨by rw [RectMesh.faceSign_upper]; linarith, hint⟩
      rw [altFluxF_def, ite_eq_right hnot]
      have hnbr : neighborCellIdx M (cellIdx2D M i j) 0 .upper =
          cellIdx2D M ⟨i.val + 1, hi⟩ j := by
        rw [neighborCellIdx_upper_of_lt M (cellIdx2D M i j) 0 hi]
        ext k; fin_cases k <;> simp
      rw [hnbr, evalCell_piecewiseConst2D, q0BoundaryExt_of_lt M g hi j.isLt]
    · have hb : ¬ isInteriorFace M (cellIdx2D M i j) 0 .upper := hi
      rw [altFluxF_of_boundary M u _ hb, evalCell_piecewiseConst2D]
      have hnot : ¬ (i.val + 1 < M.N 0) := hi
      have heq : (⟨M.N 0 - 1, Nat.sub_lt (M.pos 0) (by decide)⟩ : Fin (M.N 0)) = i :=
        Fin.ext (by dsimp only; have := i.isLt; omega)
      simp only [q0BoundaryExt, dite_eq_right hnot, dite_eq_left j.isLt, heq]
  have hrhs : cylindricalFluxPairingF M u (piecewiseConst2D M g) V =
      2 * Real.pi * pPerpMid M j * volume.real (M.faceDomain (cellIdx2D M i j) 0) *
        (q0BoundaryExt M g (i.val + 1) j.val - g i j) := by
    rw [cylindricalFluxPairingF, Finset.sum_eq_single (cellIdx2D M i j)]
    · rw [Finset.sum_eq_single 0]
      · have hf : (Finset.univ : Finset FaceSide) = {.upper, .lower} := by
          ext s; cases s <;> simp
        rw [hf, Finset.sum_pair (by decide)]
        have hpt : ∀ side : FaceSide, ∀ y,
            2 * Real.pi * RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 side) y 1 *
              altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 side
                (RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 side) y) *
              (V 0).evalCell (cellIdx2D M i j)
                (RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 side) y) =
            altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 side (WithLp.toLp 2 0) *
              (2 * Real.pi * RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 side) y 1) := by
          intro side y
          have hfx := altFluxF_piecewiseConst2D_eval_eq M u g (cellIdx2D M i j) 0 side
            (RectMesh.slicePoint 0 (M.faceCoord (cellIdx2D M i j) 0 side) y)
            (WithLp.toLp 2 0)
          simp only [V, ↓reduceIte, BrokenQSpace.evalCell_ofCellConst, mul_one, hfx]
          ring
        simp_rw [hpt]
        have hmul_up : (∫ y in M.faceDomain (cellIdx2D M i j) 0,
              altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .upper
                (WithLp.toLp 2 0) *
                (2 * Real.pi * RectMesh.slicePoint 0
                  (M.faceCoord (cellIdx2D M i j) 0 .upper) y 1)) =
            altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .upper (WithLp.toLp 2 0) *
              (2 * Real.pi * pPerpMid M j * volume.real (M.faceDomain (cellIdx2D M i j) 0)) := by
          rw [integral_const_mul, (setIntegral_face0_pPerp M i j).1]
        have hmul_lo : (∫ y in M.faceDomain (cellIdx2D M i j) 0,
              altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .lower
                (WithLp.toLp 2 0) *
                (2 * Real.pi * RectMesh.slicePoint 0
                  (M.faceCoord (cellIdx2D M i j) 0 .lower) y 1)) =
            altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 0 .lower (WithLp.toLp 2 0) *
              (2 * Real.pi * pPerpMid M j * volume.real (M.faceDomain (cellIdx2D M i j) 0)) := by
          rw [integral_const_mul, (setIntegral_face0_pPerp M i j).2]
        rw [hmul_up, hmul_lo, RectMesh.faceSign_upper, RectMesh.faceSign_lower, hup, hlo]
        ring
      · intro k _ hne; simp [V, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro idx _ hne
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun side _ ↦ ?_
      by_cases hk : k = 0
      · subst hk; simp [V, hne]
      · simp [V, hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hlhs, hdiv0, neg_zero, zero_add, hrhs, M.cellVolume_eq_width_mul_face (cellIdx2D M i j) 0,
    cellIdx2D_zero] at hspec
  have hmid_pos : 0 < pPerpMid M j := pPerpMid_pos M hp₀ j
  have hface_pos : 0 < volume.real (M.faceDomain (cellIdx2D M i j) 0) := by
    rw [M.volume_real_faceDomain]
    exact Finset.prod_pos fun q _ ↦ (M.grid q.1).width_pos _
  have hw_pos : 0 < (M.grid 0).width i := (M.grid 0).width_pos i
  have hcoeff_nz : 2 * Real.pi * pPerpMid M j *
      volume.real (M.faceDomain (cellIdx2D M i j) 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hmid_pos.ne')
      hface_pos.ne'
  have hcancel : G₀ * (M.grid 0).width i = q0BoundaryExt M g (i.val + 1) j.val - g i j :=
    mul_left_cancel₀ hcoeff_nz (by linear_combination hspec)
  rw [hconst]
  exact (eq_div_iff hw_pos.ne').mpr hcancel

/-- Closed-form axisymmetric cylindrical $Q^0$ discrete perpendicular gradient on cell `(i, j)`:
$(\partial_{\perp, h} g)_{i, j} =
(p_\perp^{i, j+1/2} / p_\perp^{i+1/2, j}) \cdot
((g^{\mathrm{ext}}_{i, j+1} - g_{i, j}) / \Delta p_\perp^j)$. -/
theorem cylindricalDiscreteGradD_q0_perp (M : RectMesh 2) (hp₀ : 0 ≤ (M.grid 1).nodes 0)
    {u : EuclideanSpace ℝ (Fin 2)} (hu₁ : 0 < u 1)
    (g : Fin (M.N 0) → Fin (M.N 1) → ℝ)
    (i : Fin (M.N 0)) (j : Fin (M.N 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 1).evalCell
        (cellIdx2D M i j) x =
      (pPerpUpper M j / pPerpMid M j) *
        ((q0BoundaryExt M g i.val (j.val + 1) - g i j) / (M.grid 1).width j) := by
  let V : BrokenVecQSpace M 0 := fun k ↦
    if k = 1 then
      BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
    else 0
  have hspec := cylindricalDiscreteGradD_spec M hp₀ 0 u (piecewiseConst2D M g) V
  have hconst : (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 1).evalCell
        (cellIdx2D M i j) x =
      (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 1).evalCell
        (cellIdx2D M i j) (WithLp.toLp 2 0) := by
    rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ x,
      BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ (WithLp.toLp 2 0)]
  set G₁ : ℝ := (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 1).evalCell
    (cellIdx2D M i j) (WithLp.toLp 2 0)
  have hlhs : cylindricalBrokenVecL2Inner M
      (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g)) V =
      G₁ * (2 * Real.pi * pPerpMid M j * M.cellVolume (cellIdx2D M i j)) := by
    rw [cylindricalBrokenVecL2Inner, Finset.sum_eq_single 1]
    · rw [cylindricalBrokenL2Inner, Finset.sum_eq_single (cellIdx2D M i j)]
      · have hpt : ∀ y,
            2 * Real.pi * y 1 *
                (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 1).evalCell
                  (cellIdx2D M i j) y *
                (V 1).evalCell (cellIdx2D M i j) y =
              G₁ * (2 * Real.pi * y 1) := by
          intro y
          have hev : (cylindricalDiscreteGradD M hp₀ 0 u (piecewiseConst2D M g) 1).evalCell
                (cellIdx2D M i j) y = G₁ := by
            rw [BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ y]
            exact (BrokenQSpace.evalCell_eq_coeff_zero_of_deg_zero _ _ (WithLp.toLp 2 0)).symm
          rw [hev]
          have hV1 : (V 1).evalCell (cellIdx2D M i j) y = 1 := by
            change (if (1 : Fin 2) = 1 then
              BrokenQSpace.ofCellConst M 0 (fun idx ↦ if idx = cellIdx2D M i j then 1 else 0)
              else 0).evalCell (cellIdx2D M i j) y = 1
            rw [ite_eq_left rfl, BrokenQSpace.evalCell_ofCellConst, ite_eq_left rfl]
          rw [hV1]
          ring
        simp_rw [hpt]
        rw [integral_const_mul, setIntegral_cell2D_pPerp]
      · intro idx _ hne
        have h0 : ∀ y, (V 1).evalCell idx y = 0 := fun y ↦ by simp [V, hne]
        simp_rw [h0, mul_zero, integral_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hne; simp [V, hne, cylindricalBrokenL2Inner]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hdiv : cylindricalDivPairing M (piecewiseConst2D M g) V =
      2 * Real.pi * g i j * M.cellVolume (cellIdx2D M i j) := by
    rw [cylindricalDivPairing, Finset.sum_eq_single (cellIdx2D M i j)]
    · have hpt : ∀ y, 2 * Real.pi * (piecewiseConst2D M g).evalCell (cellIdx2D M i j) y *
          (y 1 * (V 0).gradCell (cellIdx2D M i j) 0 y +
            (V 1).evalCell (cellIdx2D M i j) y +
            y 1 * (V 1).gradCell (cellIdx2D M i j) 1 y) =
          2 * Real.pi * g i j := by
        intro y
        have h0 : (V 0).gradCell (cellIdx2D M i j) 0 y = 0 :=
          BrokenQSpace.gradCell_eq_zero_of_deg_zero (V 0) (cellIdx2D M i j) 0 y
        have h1 : (V 1).gradCell (cellIdx2D M i j) 1 y = 0 :=
          BrokenQSpace.gradCell_eq_zero_of_deg_zero (V 1) (cellIdx2D M i j) 1 y
        rw [h0, h1]
        simp [V, piecewiseConst2D]
      simp_rw [hpt, setIntegral_const, smul_eq_mul, M.volume_real_cell]
      ring
    · intro idx _ hne
      have hpt : ∀ y, 2 * Real.pi * (piecewiseConst2D M g).evalCell idx y *
          (y 1 * (V 0).gradCell idx 0 y + (V 1).evalCell idx y + y 1 * (V 1).gradCell idx 1 y) =
          0 := by
        intro y
        have h0 : (V 0).gradCell idx 0 y = 0 :=
          BrokenQSpace.gradCell_eq_zero_of_deg_zero (V 0) idx 0 y
        have h1 : (V 1).gradCell idx 1 y = 0 :=
          BrokenQSpace.gradCell_eq_zero_of_deg_zero (V 1) idx 1 y
        rw [h0, h1]
        simp [V, hne]
      simp_rw [hpt]
      simp
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hlo : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 1 .lower (WithLp.toLp 2 0) =
      g i j := by
    by_cases hi : isInteriorFace M (cellIdx2D M i j) 1 .lower
    · have hlt : RectMesh.faceSign .lower * u 1 < 0 := by
        rw [RectMesh.faceSign_lower]; linarith
      rw [altFluxF_def, ite_eq_left (Or.inl hlt), evalCell_piecewiseConst2D]
    · simp [altFluxF_of_boundary M u _ hi, piecewiseConst2D]
  have hup : altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 1 .upper (WithLp.toLp 2 0) =
      q0BoundaryExt M g i.val (j.val + 1) := by
    by_cases hj : j.val + 1 < M.N 1
    · have hint : isInteriorFace M (cellIdx2D M i j) 1 .upper := hj
      have hnot : ¬ (RectMesh.faceSign .upper * u 1 < 0 ∨
          ¬ isInteriorFace M (cellIdx2D M i j) 1 .upper) := by
        push Not; exact ⟨by rw [RectMesh.faceSign_upper]; linarith, hint⟩
      rw [altFluxF_def, ite_eq_right hnot]
      have hnbr : neighborCellIdx M (cellIdx2D M i j) 1 .upper =
          cellIdx2D M i ⟨j.val + 1, hj⟩ := by
        rw [neighborCellIdx_upper_of_lt M (cellIdx2D M i j) 1 hj]
        ext k; fin_cases k <;> simp
      rw [hnbr, evalCell_piecewiseConst2D, q0BoundaryExt_of_lt M g i.isLt hj]
    · have hb : ¬ isInteriorFace M (cellIdx2D M i j) 1 .upper := hj
      rw [altFluxF_of_boundary M u _ hb, evalCell_piecewiseConst2D]
      have hnot : ¬ (j.val + 1 < M.N 1) := hj
      have heq : (⟨M.N 1 - 1, Nat.sub_lt (M.pos 1) (by decide)⟩ : Fin (M.N 1)) = j :=
        Fin.ext (by dsimp only; have := j.isLt; omega)
      simp only [q0BoundaryExt, dite_eq_left i.isLt, dite_eq_right hnot, heq]
  have hrhs : cylindricalFluxPairingF M u (piecewiseConst2D M g) V =
      2 * Real.pi * volume.real (M.faceDomain (cellIdx2D M i j) 1) *
        ((M.grid 1).upper j * q0BoundaryExt M g i.val (j.val + 1) -
          (M.grid 1).lower j * g i j) := by
    rw [cylindricalFluxPairingF, Finset.sum_eq_single (cellIdx2D M i j)]
    · rw [Finset.sum_eq_single 1]
      · have hf : (Finset.univ : Finset FaceSide) = {.upper, .lower} := by
          ext s; cases s <;> simp
        rw [hf, Finset.sum_pair (by decide)]
        have hpt : ∀ side : FaceSide, ∀ y,
            2 * Real.pi * RectMesh.slicePoint 1 (M.faceCoord (cellIdx2D M i j) 1 side) y 1 *
              altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 1 side
                (RectMesh.slicePoint 1 (M.faceCoord (cellIdx2D M i j) 1 side) y) *
              (V 1).evalCell (cellIdx2D M i j)
                (RectMesh.slicePoint 1 (M.faceCoord (cellIdx2D M i j) 1 side) y) =
            2 * Real.pi * M.faceCoord (cellIdx2D M i j) 1 side *
              altFluxF M u (piecewiseConst2D M g) (cellIdx2D M i j) 1 side (WithLp.toLp 2 0) := by
          intro side y
          have hfx := altFluxF_piecewiseConst2D_eval_eq M u g (cellIdx2D M i j) 1 side
            (RectMesh.slicePoint 1 (M.faceCoord (cellIdx2D M i j) 1 side) y)
            (WithLp.toLp 2 0)
          simp only [V, ↓reduceIte, BrokenQSpace.evalCell_ofCellConst, mul_one,
            RectMesh.slicePoint_apply_self, hfx]
        simp_rw [hpt, setIntegral_const, smul_eq_mul]
        rw [RectMesh.faceSign_upper, RectMesh.faceSign_lower,
          RectMesh.faceCoord_upper, RectMesh.faceCoord_lower, cellIdx2D_one, hup, hlo]
        ring
      · intro k _ hne; simp [V, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro idx _ hne
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun side _ ↦ ?_
      by_cases hk : k = 1
      · subst hk; simp [V, hne]
      · simp [V, hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hlhs, hdiv, hrhs, M.cellVolume_eq_width_mul_face (cellIdx2D M i j) 1, cellIdx2D_one]
    at hspec
  have hspec' : G₁ * (2 * Real.pi * pPerpMid M j *
      ((M.grid 1).width j * volume.real (M.faceDomain (cellIdx2D M i j) 1))) =
      -(2 * Real.pi * g i j * ((M.grid 1).width j *
          volume.real (M.faceDomain (cellIdx2D M i j) 1))) +
        2 * Real.pi * volume.real (M.faceDomain (cellIdx2D M i j) 1) *
          ((M.grid 1).upper j * q0BoundaryExt M g i.val (j.val + 1) -
            (M.grid 1).lower j * g i j) := hspec
  have hcancel : G₁ * pPerpMid M j * (M.grid 1).width j =
      (M.grid 1).upper j * (q0BoundaryExt M g i.val (j.val + 1) - g i j) := by
    have hfactor : (2 * Real.pi * volume.real (M.faceDomain (cellIdx2D M i j) 1)) *
        (G₁ * pPerpMid M j * (M.grid 1).width j) =
        (2 * Real.pi * volume.real (M.faceDomain (cellIdx2D M i j) 1)) *
          ((M.grid 1).upper j * (q0BoundaryExt M g i.val (j.val + 1) - g i j)) := by
      have hw : (M.grid 1).width j = (M.grid 1).upper j - (M.grid 1).lower j := rfl
      rw [hw]
      have hspec'' : G₁ * (2 * Real.pi * pPerpMid M j *
          (((M.grid 1).upper j - (M.grid 1).lower j) *
            volume.real (M.faceDomain (cellIdx2D M i j) 1))) =
          -(2 * Real.pi * g i j * (((M.grid 1).upper j - (M.grid 1).lower j) *
              volume.real (M.faceDomain (cellIdx2D M i j) 1))) +
            2 * Real.pi * volume.real (M.faceDomain (cellIdx2D M i j) 1) *
              ((M.grid 1).upper j * q0BoundaryExt M g i.val (j.val + 1) -
                (M.grid 1).lower j * g i j) := by
        simpa [hw] using hspec'
      linarith
    have hface_pos : 0 < volume.real (M.faceDomain (cellIdx2D M i j) 1) := by
      rw [M.volume_real_faceDomain]
      exact Finset.prod_pos fun q _ ↦ (M.grid q.1).width_pos _
    have hnz : 2 * Real.pi * volume.real (M.faceDomain (cellIdx2D M i j) 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hface_pos.ne'
    exact mul_left_cancel₀ hnz hfactor
  have hmid_pos : 0 < pPerpMid M j := pPerpMid_pos M hp₀ j
  have hw_pos : 0 < (M.grid 1).width j := (M.grid 1).width_pos j
  rw [hconst, show pPerpUpper M j = (M.grid 1).upper j from rfl, div_mul_div_comm,
    eq_div_iff (mul_ne_zero hmid_pos.ne' hw_pos.ne')]
  linear_combination hcancel

end Papers.arxiv_2505_20210
