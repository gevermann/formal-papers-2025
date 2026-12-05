/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2507_16678.FractionModel
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Complete Electrode Model, Galerkin Discretization, and Frequency-Difference Forward Map

Formalization of Sections 2.2–2.3 of Alberti, Lazzaro, Morigi, Ratti, and Santacesaria,
*Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance Tomography*
(`arXiv:2507.16678`, `arxiv_submission.tex`, lines 241–339) under
standard Lean axioms.

## Main declarations

* `zeroMeanSpace`, `zeroMeanSpaceEquiv`, `zeroMeanSpaceCLE`, `finrank_zeroMeanSpace`, `CEMSpace`:
  zero-mean electrode space $\mathcal{E}_P$ and coupled space $H^1(\Omega) \times \mathcal{E}_P$.
* `ElectrodeFamily`, `ElectrodeFamily.set`, `euclideanSurfaceMeasure_inter_open_pos`,
  `ElectrodeFamily.surfaceMeasure_pos`: disjoint open boundary electrodes and positivity of surface
  measure.
* `conductivityForm`, `cemBilinForm`, `cemBilinForm_symm`, `isCoercive_cemBilinForm`,
  `cemCurrentDual`, `cemWeakSolution`, `cemWeakSolution_electrode_current_eq`: CEM weak formulation
  (`\eqref{eq:CEM}`), coercivity, well-posedness, and exact electrode current recovery.
* `cemGalerkinSubspace`, `cemGalerkinForm`, `cemGalerkinSolution`, `cemGalerkinVoltage`,
  `cemGalerkinSolution_electrode_current_eq`, `cemPiecewiseOp`, `cemPiecewiseOp_eq_affine`,
  `isInvertible_cemPiecewiseOp`, `cemForwardMap`, `cemForwardMapFlat`, `contDiffAt_cemForwardMap`,
  `hasFDerivAt_cemForwardMap`: FEM/Galerkin CEM (`\eqref{eq:CEM}-FE`, `\eqref{eq:fwdprob}`), affine
  stiffness decomposition, $C^\infty$ smoothness, and Fréchet derivative of $v(\sigma)$.
* `cemDiffForwardMap`, `cemResidual`, `posConductivityCone`, `hasFDerivAt_cemDiffForwardMap`,
  `cemDiffBlockJacobian`, `hasFDerivAt_cemDiffForwardMap_block`, `forwardJacobianMatrix`,
  `cemDiffBlockJacobianMatrix`, `cemDiffBlockJacobianMatrix_eq`: frequency-difference map $\Phi(F)$
  (`\eqref{eq:Ftov}`, Section 2.3), residual, and block Jacobian chain rule.
* `diskElectrodes2`, `diskFEM2`, `diskConductivity0`, `diskCurrent0`, `diskVoltage0_ne_zero`,
  `diskSolution0_electrode_current_eq`, `diskForwardMap_contDiffAt`,
  `diskDiffForwardMap_contDiffAt`: 2D unit-disk witness.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678`),
Sections 2.2 (`\eqref{eq:CEM}`, `\eqref{eq:CEM}-FE`, `\eqref{eq:fwdprob}`, `\eqref{eq:Ftov}`) and
2.3 (`\eqref{eq:LS}`, `\eqref{eq:gamma}`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2507_16678

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix

/-! ### 1. Zero-Mean Electrode Space and CEM Hilbert Product Space -/
section ZeroMeanSpace
/-- Continuous linear sum functional `v ↦ ∑ p, v p` on `EuclideanSpace ℝ (Fin P)`. -/
def electrodeSumL (P : ℕ) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ :=
  ∑ p : Fin P, (EuclideanSpace.proj (𝕜 := ℝ) p : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)
@[simp, grind =] lemma electrodeSumL_apply (P : ℕ) (v : EuclideanSpace ℝ (Fin P)) :
    electrodeSumL P v = ∑ p : Fin P, v p := by simp [electrodeSumL]
/-- The zero-mean electrode subspace `ℰ_P = {v ∈ ℝ^P : ∑ p, v p = 0}`. -/
def zeroMeanSpace (P : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin P)) := (electrodeSumL P).ker
lemma zeroMeanSpace_def (P : ℕ) : zeroMeanSpace P = (electrodeSumL P).ker := rfl
@[simp, grind =] lemma mem_zeroMeanSpace_iff {P : ℕ} {v : EuclideanSpace ℝ (Fin P)} :
    v ∈ zeroMeanSpace P ↔ ∑ p : Fin P, v p = 0 := by simp [zeroMeanSpace_def, LinearMap.mem_ker]
theorem isClosed_zeroMeanSpace (P : ℕ) :
    IsClosed (zeroMeanSpace P : Set (EuclideanSpace ℝ (Fin P))) := (electrodeSumL P).isClosed_ker
instance completeSpace_zeroMeanSpace (P : ℕ) : CompleteSpace (zeroMeanSpace P) :=
  (isClosed_zeroMeanSpace P).completeSpace_coe

/-- Explicit linear equivalence `zeroMeanSpace P ≃ₗ[ℝ] (Fin (P - 1) → ℝ)` for `1 ≤ P`. -/
def zeroMeanSpaceEquiv (P : ℕ) (hP : 1 ≤ P) : zeroMeanSpace P ≃ₗ[ℝ] (Fin (P - 1) → ℝ) where
  toFun v i := v.1 ⟨i.1, by omega⟩
  invFun w := ⟨WithLp.toLp 2 fun p : Fin P ↦
      if hp : p.1 < P - 1 then w ⟨p.1, hp⟩ else -∑ i : Fin (P - 1), w i, by
    rw [mem_zeroMeanSpace_iff]
    have hsum : (∑ p : Fin P, (WithLp.toLp 2 fun q : Fin P ↦
          if hq : q.1 < P - 1 then w ⟨q.1, hq⟩ else -∑ i : Fin (P - 1), w i) p) =
        ∑ q : Fin ((P - 1) + 1),
          if hq : q.1 < P - 1 then w ⟨q.1, hq⟩ else -∑ i : Fin (P - 1), w i :=
      Fintype.sum_equiv (finCongr (by omega : P = (P - 1) + 1)) _ _ fun p ↦ by simp
    have hinit : (∑ i : Fin (P - 1), if hi : (Fin.castSucc i).1 < P - 1
        then w ⟨(Fin.castSucc i).1, hi⟩ else -∑ j : Fin (P - 1), w j) =
        ∑ i : Fin (P - 1), w i := Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
    rw [hsum, Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte] at *
    rw [hinit]; simp [add_neg_cancel]⟩
  left_inv v := by
    ext p; by_cases hp : p.1 < P - 1
    · simp [hp]
    · simp only [hp, ↓reduceDIte]
      have hsum1 : ∑ q : Fin ((P - 1) + 1), v.1 ⟨q.1, by omega⟩ = 0 := by
        rw [← mem_zeroMeanSpace_iff.mp v.2]
        exact Fintype.sum_equiv (finCongr (by omega : P = (P - 1) + 1)).symm _ _ fun q ↦
          congrArg v.1 (Fin.ext (by simp))
      have hvlast : v.1 ⟨(Fin.last (P - 1)).1, by omega⟩ = v.1 p :=
        congrArg v.1 (Fin.ext (by simp [Fin.val_last]; omega))
      rw [Fin.sum_univ_castSucc, hvlast] at hsum1
      change (∑ i : Fin (P - 1), v.1 ⟨i.1, by omega⟩) + v.1 p = 0 at hsum1; linarith
  right_inv w := by ext i; simp [i.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma zeroMeanSpaceEquiv_apply (P : ℕ) (hP : 1 ≤ P)
    (v : zeroMeanSpace P) (i : Fin (P - 1)) :
    zeroMeanSpaceEquiv P hP v i = v.1 ⟨i.1, by omega⟩ := rfl
@[simp, grind =] lemma zeroMeanSpaceEquiv_symm_apply (P : ℕ) (hP : 1 ≤ P)
    (w : Fin (P - 1) → ℝ) (p : Fin P) : ((zeroMeanSpaceEquiv P hP).symm w).1 p =
      if hp : p.1 < P - 1 then w ⟨p.1, hp⟩ else -∑ i : Fin (P - 1), w i := rfl

/-- Continuous linear upgrade of `zeroMeanSpaceEquiv P hP` for `1 ≤ P`. -/
def zeroMeanSpaceCLE (P : ℕ) (hP : 1 ≤ P) : zeroMeanSpace P ≃L[ℝ] (Fin (P - 1) → ℝ) :=
  (zeroMeanSpaceEquiv P hP).toContinuousLinearEquivOfBounds 1 ((P : ℝ) ^ 2)
    (fun v ↦ by rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦
      (PiLp.norm_apply_le v.1 ⟨i.1, by omega⟩).trans_eq (Submodule.norm_coe v))
    (fun w ↦ by
      change ‖((zeroMeanSpaceEquiv P hP).symm w).1‖ ≤ (P : ℝ) ^ 2 * ‖w‖
      refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (norm_nonneg w))
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ p : Fin P,
          ‖((zeroMeanSpaceEquiv P hP).symm w).1 p‖ ≤ (P : ℝ) * ‖w‖ := fun p ↦ by
        rw [zeroMeanSpaceEquiv_symm_apply]; split_ifs with hp
        · exact (norm_le_pi_norm w ⟨p.1, hp⟩).trans
            (le_mul_of_one_le_left (norm_nonneg w) (by exact_mod_cast hP))
        · rw [Real.norm_eq_abs, abs_neg]
          calc |∑ i : Fin (P - 1), w i| ≤ ∑ i : Fin (P - 1), |w i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin (P - 1), ‖w‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm w i
            _ = ((P - 1 : ℕ) : ℝ) * ‖w‖ := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (P : ℝ) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le P 1) (norm_nonneg _)
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      calc ∑ p : Fin P, ‖((zeroMeanSpaceEquiv P hP).symm w).1 p‖ ^ 2
          ≤ ∑ _p : Fin P, ((P : ℝ) * ‖w‖) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord p) 2
        _ = (P : ℝ) * ((P : ℝ) * ‖w‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P : ℝ) ^ 2 * ((P : ℝ) * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = ((P : ℝ) ^ 2 * ‖w‖) ^ 2 := by ring)
@[simp, grind =] lemma zeroMeanSpaceCLE_apply (P : ℕ) (hP : 1 ≤ P)
    (v : zeroMeanSpace P) (i : Fin (P - 1)) : zeroMeanSpaceCLE P hP v i = v.1 ⟨i.1, by omega⟩ := rfl
/-- Dimension of `zeroMeanSpace P`: `finrank ℝ (zeroMeanSpace P) = P - 1` for `1 ≤ P`. -/
theorem finrank_zeroMeanSpace (P : ℕ) (hP : 1 ≤ P) :
    Module.finrank ℝ (zeroMeanSpace P) = P - 1 := by
  rw [(zeroMeanSpaceEquiv P hP).finrank_eq, Module.finrank_fin_fun]
/-- Coupled Hilbert space `H¹(Ω) × ℰ_P` for the Complete Electrode Model. -/
abbrev CEMSpace (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (P : ℕ) :=
  WithLp 2 (W1p volume Ω 2 × zeroMeanSpace P)
end ZeroMeanSpace

/-! ### 2. Open Boundary Electrodes and Positive Surface Measure -/
section Electrodes
/-- Family of `P` open, nonempty, pairwise disjoint boundary electrodes `E_p = ambOpen p ∩ ∂Ω`. -/
@[ext]
structure ElectrodeFamily {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (P : ℕ) where
  /-- Ambient open sets in `ℝ^d` carving out each electrode patch on `∂Ω`. -/
  ambOpen : Fin P → Set (EuclideanSpace ℝ (Fin d))
  /-- Each ambient patch `ambOpen p` is open in `ℝ^d`. -/
  isOpen_amb : ∀ p, IsOpen (ambOpen p)
  /-- Each electrode `ambOpen p ∩ ∂Ω` is nonempty. -/
  nonempty_inter : ∀ p, (ambOpen p ∩ frontier Ω).Nonempty
  /-- Distinct electrodes are pairwise disjoint on `∂Ω`. -/
  pairwise_disjoint :
    Pairwise (fun p q ↦ Disjoint (ambOpen p ∩ frontier Ω) (ambOpen q ∩ frontier Ω))

/-- The `p`-th boundary electrode subset `E_p = ambOpen p ∩ ∂Ω`. -/
def ElectrodeFamily.set {d P : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (E : ElectrodeFamily Ω P) (p : Fin P) : Set (EuclideanSpace ℝ (Fin d)) :=
  E.ambOpen p ∩ frontier Ω
@[simp, grind =] lemma ElectrodeFamily.set_apply {d P : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (E : ElectrodeFamily Ω P) (p : Fin P) : E.set p = E.ambOpen p ∩ frontier Ω := rfl

/-- Any open subset `U ⊆ ℝ^d` meeting `∂Ω` of a bounded Lipschitz domain `Ω` has strictly
positive `(d - 1)`-dimensional Euclidean surface measure on `U ∩ ∂Ω`. -/
theorem euclideanSurfaceMeasure_inter_open_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hne : (U ∩ frontier Ω).Nonempty) : 0 < euclideanSurfaceMeasure Ω (U ∩ frontier Ω) := by
  have hmeas : MeasurableSet (U ∩ frontier Ω) :=
    hU.measurableSet.inter isClosed_frontier.measurableSet
  rw [euclideanSurfaceMeasure_apply Ω hmeas, inter_assoc, inter_self, pos_iff_ne_zero, ne_eq,
    Measure.euclideanHausdorffMeasure_eq_zero_iff, ← ne_eq, ← pos_iff_ne_zero]
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, _, hcharts⟩
  obtain ⟨x₀, hx₀U, hx₀F⟩ := hne; obtain ⟨C, hCcent, hC0, hClip, hCmatch⟩ := hcharts x₀ hx₀F
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  let ρ : ℝ := min (r₀ / 2) (δ / (2 * (1 + M)))
  have hρ_pos : 0 < ρ := lt_min (half_pos hr₀) (div_pos hδ_pos (by positivity))
  have hpos_b : 0 < μH[(d - 1 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) := by
    rw [pos_iff_ne_zero]; intro h0; rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)] at h0
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (d - 1))) hρ_pos).ne' h0
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z ↦ tangentialCoord (C.toCoord z)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]; exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ⊆ proj '' (U ∩ frontier Ω) := by
    intro y' hy'; rw [mem_ball_zero_iff] at hy'
    let y : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d y' (C.profile y')
    let z : EuclideanSpace ℝ (Fin d) := C.fromCoord y; have hy_norm : ‖y‖ ≤ (1 + M) * ‖y'‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have hp_abs : |C.profile y'| ≤ M * ‖y'‖ := by simpa [hC0] using hClip y' 0
      have hp_sq : (C.profile y') ^ 2 ≤ (M * ‖y'‖) ^ 2 :=
        (sq_abs (C.profile y')).symm ▸ (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hp_abs
      rw [norm_sq_euclideanSplitJoin hd y' (C.profile y')]; nlinarith [sq_nonneg ‖y'‖, hM.le]
    have hz_dist : dist z x₀ < δ := by
      have hdist_y : dist z x₀ = ‖y‖ := by
        dsimp only [z]; rw [dist_eq_norm, ← hCcent, BoundaryGraphChart.fromCoord_apply,
          add_sub_cancel_left, C.rotation.symm.norm_map]
      rw [hdist_y]; have h1M : 0 < 1 + M := by positivity
      calc ‖y‖ ≤ (1 + M) * ‖y'‖ := hy_norm
        _ < (1 + M) * (δ / (2 * (1 + M))) :=
          mul_lt_mul_of_pos_left (hy'.trans_le (min_le_right _ _)) h1M
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    exact ⟨z, ⟨hδ_sub (mem_ball.mpr hz_dist), C.graphPoint_mem_frontier hd hr₀ hM.le hC0 hClip
      hCmatch (hy'.trans_le ((min_le_left _ _).trans (half_le_self hr₀.le)))⟩, by simp [proj, z, y]⟩
  exact hpos_b.trans_le ((measure_mono (μ := μH[(d - 1 : ℕ)]) hball_sub).trans <| by
    simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
      hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) (U ∩ frontier Ω))
/-- Every electrode `E.set p` on a bounded Lipschitz domain has positive surface measure. -/
theorem ElectrodeFamily.surfaceMeasure_pos {d P : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) (E : ElectrodeFamily Ω P) (p : Fin P) :
    0 < euclideanSurfaceMeasure Ω (E.set p) :=
  euclideanSurfaceMeasure_inter_open_pos hΩ (E.isOpen_amb p) (E.nonempty_inter p)
end Electrodes

/-! ### 3. Complete Electrode Model Weak Formulation and Lax–Milgram Coercivity -/
section CEMWeakFormulation
private lemma ae_abs_le_essSup {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {σ : α → ℝ} (hσ : MemLp σ ⊤ μ) : ∀ᵐ x ∂μ, |σ x| ≤ (eLpNormEssSup σ μ).toReal := by
  have hne : eLpNormEssSup σ μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]; exacts [hσ.eLpNorm_lt_top.ne, hσ.aestronglyMeasurable]
  filter_upwards [ae_le_eLpNormEssSup (f := σ) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs]; exact ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
    (hx.trans (ENNReal.ofReal_toReal hne).ge)

lemma memLp_smul_of_top {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : α → ℝ} (hσ : MemLp σ ⊤ μ) (g : Lp E 2 μ) :
    MemLp (fun x ↦ σ x • g x) 2 μ := by
  refine ((Lp.memLp g).const_smul (eLpNormEssSup σ μ).toReal).mono
    (hσ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_abs_le_essSup hσ] with x hx
  rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Pointwise scalar multiplication by `σ ∈ L^∞(μ)` on `L²(μ)`. -/
def smulLpL {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : α → ℝ) (hσ : MemLp σ ⊤ μ) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  let C : ℝ := (eLpNormEssSup σ μ).toReal
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_smul_of_top hσ g).toLp (fun x ↦ σ x • g x)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_smul_of_top hσ (g₁ + g₂)).coeFn_toLp,
          (memLp_smul_of_top hσ g₁).coeFn_toLp, (memLp_smul_of_top hσ g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂, Lp.coeFn_add ((memLp_smul_of_top hσ g₁).toLp _)
            ((memLp_smul_of_top hσ g₂).toLp _)] with x h1 h2 h3 h4 h5
        rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, smul_add]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(memLp_smul_of_top hσ (c • g)).coeFn_toLp,
          (memLp_smul_of_top hσ g).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((memLp_smul_of_top hσ g).toLp _)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2, h3, Pi.smul_apply, smul_comm] }
    C fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [show C * ‖g‖ = ‖C • g‖ by rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_smul_of_top hσ g).coeFn_toLp, Lp.coeFn_smul C g,
        ae_abs_le_essSup hσ] with x hx1 hx2 hle
      rw [hx1, hx2, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

lemma coeFn_smulLpL {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : α → ℝ} (hσ : MemLp σ ⊤ μ) (g : Lp E 2 μ) :
    (smulLpL σ hσ g : α → E) =ᵐ[μ] fun x ↦ σ x • g x := (memLp_smul_of_top hσ g).coeFn_toLp

/-- Continuous bilinear stiffness form `(u, v) ↦ ∫ x in Ω, σ x * ⟪∇u x, ∇v x⟫_ℝ`. -/
def conductivityForm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    ((smulLpL σ hσ).comp (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

@[simp, grind =] lemma conductivityForm_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) : conductivityForm Ω σ hσ u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [conductivityForm, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, W1p.gradientL_apply, W1p.gradientL_apply,
    MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_smulLpL hσ (W1p.gradient u)] with x hx
  rw [hx, inner_smul_left, conj_trivial]
private lemma lp_const_eq_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (c : ℝ) : Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℝ) := Lp.ext <| by
  filter_upwards [Lp.coeFn_const 2 μ c, Lp.coeFn_smul c (Lp.const 2 μ (1 : ℝ)),
    Lp.coeFn_const 2 μ (1 : ℝ)] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]; simp only [Function.const_apply, mul_one]
private lemma conductivity_integral_eq_zero_of_grad_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : W1p volume Ω 2) (hv : W1p.gradient v = 0) : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ = 0 := by
  have hae : (fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ 0 := by
    filter_upwards [hv ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    rw [hx, Pi.zero_apply, inner_zero_right, mul_zero]
  rw [integral_congr_ae hae, integral_zero]
section CEMForm
variable {d P : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)

/-- Continuous linear boundary trace–voltage jump `(u, U) ↦ γ_{E_p} u - U_p`. -/
def electrodeJumpL (p : Fin P) : CEMSpace d Ω P →L[ℝ]
    Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)) :=
  have _hsurf : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let ν := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)
  ((partialBoundaryTraceL hd hΩ (E.set p)).comp
      (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))) -
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Lp.const 2 ν (1 : ℝ))).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) p).comp
        ((zeroMeanSpace P).subtypeL.comp (WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))))

lemma electrodeJumpL_ae (p : Fin P) (u : W1p volume Ω 2) (U : zeroMeanSpace P) :
    (electrodeJumpL hd hΩ E p (WithLp.toLp 2 (u, U)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)] fun x ↦
        (partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x - U.1 p := by
  have _hsurf : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let ν := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)
  have hsub : electrodeJumpL hd hΩ E p (WithLp.toLp 2 (u, U)) =
      partialBoundaryTraceL hd hΩ (E.set p) u - Lp.const 2 ν (U.1 p) := by
    change partialBoundaryTraceL hd hΩ (E.set p) u - U.1 p • Lp.const 2 ν (1 : ℝ) = _
    rw [← lp_const_eq_smul ν (U.1 p)]
  rw [hsub]; filter_upwards [Lp.coeFn_sub (partialBoundaryTraceL hd hΩ (E.set p) u)
    (Lp.const 2 ν (U.1 p)), Lp.coeFn_const 2 ν (U.1 p)] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2]; rfl

/-- Continuous bilinear boundary impedance form for the Complete Electrode Model. -/
def cemBoundaryBilinForm (z : Fin P → ℝ) : CEMSpace d Ω P →L[ℝ] CEMSpace d Ω P →L[ℝ] ℝ :=
  ∑ p : Fin P, (z p)⁻¹ • (innerSL ℝ).bilinearComp
    (electrodeJumpL hd hΩ E p) (electrodeJumpL hd hΩ E p)

lemma cemBoundaryBilinForm_apply (z : Fin P → ℝ) (u v : W1p volume Ω 2) (U V : zeroMeanSpace P) :
    cemBoundaryBilinForm hd hΩ E z (WithLp.toLp 2 (u, U)) (WithLp.toLp 2 (v, V)) =
      ∑ p : Fin P, (z p)⁻¹ * ∫ x in E.set p,
        ((partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x - U.1 p) *
          ((partialBoundaryTraceL hd hΩ (E.set p) v : EuclideanSpace ℝ (Fin d) → ℝ) x - V.1 p)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  simp only [cemBoundaryBilinForm, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_; rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [electrodeJumpL_ae hd hΩ E p u U, electrodeJumpL_ae hd hΩ E p v V] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Complete Electrode Model weak bilinear form (`\eqref{eq:CEM}`). -/
def cemBilinForm (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (z : Fin P → ℝ) :
    CEMSpace d Ω P →L[ℝ] CEMSpace d Ω P →L[ℝ] ℝ :=
  (conductivityForm Ω σ hσ).bilinearComp (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))
    (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P)) + cemBoundaryBilinForm hd hΩ E z

@[simp, grind =] lemma cemBilinForm_apply (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (z : Fin P → ℝ)
    (u v : W1p volume Ω 2) (U V : zeroMeanSpace P) :
    cemBilinForm hd hΩ E σ hσ z (WithLp.toLp 2 (u, U)) (WithLp.toLp 2 (v, V)) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
        ∑ p : Fin P, (z p)⁻¹ * ∫ x in E.set p,
          ((partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x - U.1 p) *
            ((partialBoundaryTraceL hd hΩ (E.set p) v : EuclideanSpace ℝ (Fin d) → ℝ) x - V.1 p)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  change conductivityForm Ω σ hσ u v +
      cemBoundaryBilinForm hd hΩ E z (WithLp.toLp 2 (u, U)) (WithLp.toLp 2 (v, V)) = _
  rw [conductivityForm_apply, cemBoundaryBilinForm_apply]

/-- Symmetry of `cemBilinForm`. -/
theorem cemBilinForm_symm (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (z : Fin P → ℝ)
    (x y : CEMSpace d Ω P) : cemBilinForm hd hΩ E σ hσ z x y = cemBilinForm hd hΩ E σ hσ z y x := by
  rcases x with ⟨u, U⟩; rcases y with ⟨v, V⟩
  change cemBilinForm hd hΩ E σ hσ z (WithLp.toLp 2 (u, U)) (WithLp.toLp 2 (v, V)) =
    cemBilinForm hd hΩ E σ hσ z (WithLp.toLp 2 (v, V)) (WithLp.toLp 2 (u, U))
  rw [cemBilinForm_apply, cemBilinForm_apply]; congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp; rw [real_inner_comm])
  · exact Finset.sum_congr rfl fun p _ ↦ congrArg _ (integral_congr_ae
      (Filter.Eventually.of_forall fun w ↦ by dsimp; rw [mul_comm]))

/-- Diagonal norm-squared identity for `cemBilinForm`. -/
theorem cemBilinForm_self (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (z : Fin P → ℝ)
    (x : CEMSpace d Ω P) : cemBilinForm hd hΩ E σ hσ z x x =
      (∫ w in (Ω : Set (EuclideanSpace ℝ (Fin d))), σ w * ‖W1p.gradient x.fst w‖ ^ 2) +
        ∑ p : Fin P, (z p)⁻¹ * ‖electrodeJumpL hd hΩ E p x‖ ^ 2 := by
  change conductivityForm Ω σ hσ x.fst x.fst + cemBoundaryBilinForm hd hΩ E z x x = _
  rw [conductivityForm_apply]; congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      dsimp; rw [real_inner_self_eq_norm_sq])
  · simp only [cemBoundaryBilinForm, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
private def cemCoercivePrincipalL : CEMSpace d Ω P →L[ℝ] WithLp 2 (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × PiLp 2 (fun p : Fin P ↦
    Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((W1p.gradientL.comp (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))).prod
      ((PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun p ↦ electrodeJumpL hd hΩ E p)))
private lemma norm_sq_cemCoercivePrincipalL (x : CEMSpace d Ω P) :
    ‖cemCoercivePrincipalL hd hΩ E x‖ ^ 2 =
      ‖W1p.gradient x.fst‖ ^ 2 + ∑ p : Fin P, ‖electrodeJumpL hd hΩ E p x‖ ^ 2 := by
  change ‖WithLp.toLp 2 (W1p.gradientL x.fst,
      WithLp.toLp 2 (fun p : Fin P ↦ electrodeJumpL hd hΩ E p x))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, W1p.gradientL_apply]; rfl
private lemma cemCoercivePrincipalL_disjoint_ker (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Disjoint (cemCoercivePrincipalL hd hΩ E).ker (⊤ : Submodule ℝ (CEMSpace d Ω P)) := by
  rw [Submodule.disjoint_def]; intro x hx _
  have hx0 : ‖cemCoercivePrincipalL hd hΩ E x‖ ^ 2 = 0 := by
    rw [show cemCoercivePrincipalL hd hΩ E x = 0 from LinearMap.mem_ker.mp hx, norm_zero]; simp
  rw [norm_sq_cemCoercivePrincipalL] at hx0; have hgn : 0 ≤ ‖W1p.gradient x.fst‖ ^ 2 := sq_nonneg _
  have hsn : 0 ≤ ∑ q : Fin P, ‖electrodeJumpL hd hΩ E q x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgrad : W1p.gradient x.fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hjumps : ∀ p : Fin P, electrodeJumpL hd hΩ E p x = 0 := fun p ↦ by
    have hp_sum : ∑ q : Fin P, ‖electrodeJumpL hd hΩ E q x‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg _).mp hp_sum p (Finset.mem_univ p)))
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hu_eq : x.fst = constW1p hfin c := W1p.ext_value (Lp.ext <| by
    filter_upwards [hc, value_constW1p_ae hfin c] with y hy1 hy2; exact hy1.trans hy2.symm)
  have hc_eq : ∀ p : Fin P, x.snd.1 p = c := fun p ↦ by
    have hjump_ae := electrodeJumpL_ae hd hΩ E p x.fst x.snd
    rw [show WithLp.toLp 2 (x.fst, x.snd) = x from rfl, hjumps p] at hjump_ae
    have htr : partialBoundaryTraceL hd hΩ (E.set p) x.fst =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)]
        fun _ ↦ c := hu_eq ▸ (partialBoundaryTraceL_ae_eq hd hΩ (E.set p) (constW1p hfin c)).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae hd hΩ hfin c))
    have hzero : (0 : Lp ℝ 2 ((euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p))) =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)] 0 :=
      Lp.coeFn_zero ℝ 2 _
    have _hne : (ae ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        (E.set p))).NeBot :=
      ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact (E.surfaceMeasure_pos hΩ p).ne')
    have hconst_ae : ∀ᵐ _y ∂(euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p), c = x.snd.1 p := by
      filter_upwards [hjump_ae, htr, hzero] with y hy1 hy2 hy3
      rw [hy3, Pi.zero_apply] at hy1; exact sub_eq_zero.mp (by rw [← hy2]; exact hy1.symm)
    exact hconst_ae.exists.choose_spec.symm
  have hc0 : c = 0 := by
    have hsum0 : ∑ p : Fin P, x.snd.1 p = 0 := mem_zeroMeanSpace_iff.mp x.snd.2
    simp_rw [hc_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hfst0 : x.fst = 0 := by
    rw [hu_eq, hc0]; refine W1p.ext_value (Lp.ext ?_)
    have hval0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    filter_upwards [value_constW1p_ae hfin 0,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with y hy1 hy2
    rw [hy1, hval0, hy2]; rfl
  have hsnd0 : x.snd = 0 := by ext p; rw [hc_eq p, hc0]; rfl
  exact WithLp.ofLp_injective 2 (Prod.ext hfst0 hsnd0)
private lemma exists_cemCoercive_lower_bound (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : CEMSpace d Ω P, c ^ 2 * ‖x‖ ^ 2 ≤
      ‖W1p.gradient x.fst‖ ^ 2 + ∑ p : Fin P, ‖electrodeJumpL hd hΩ E p x‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let K₀ : CEMSpace d Ω P →L[ℝ] Lp ℝ 2 μ × zeroMeanSpace P :=
    (W1p.valueL.comp (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))).prod
      (WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))
  let K : CEMSpace d Ω P →L[ℝ] Lp ℝ 2 μ × zeroMeanSpace P := (2 : ℝ) • K₀
  have hK : IsCompactOperator K := by
    have hK1 := ((isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ).comp_clm
      (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))).clm_comp
        (ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) (zeroMeanSpace P))
    have hK2 := (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.inr ℝ (Lp ℝ 2 μ) (zeroMeanSpace P))).comp_clm
        (WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))
    have heq : (K : CEMSpace d Ω P → Lp ℝ 2 μ × zeroMeanSpace P) = (2 : ℝ) • fun x ↦
        ((ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) (zeroMeanSpace P)).comp
          (W1p.valueL.comp (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P)))) x +
        ((ContinuousLinearMap.inr ℝ (Lp ℝ 2 μ) (zeroMeanSpace P)).comp
          (WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))) x := by
      funext x; ext <;> simp [K, K₀]
    rw [heq]; exact (hK1.add hK2).smul (2 : ℝ)
  have hbound : ∀ x : CEMSpace d Ω P,
      ‖x‖ ≤ 1 * ‖cemCoercivePrincipalL hd hΩ E x‖ + ‖K x‖ := fun x ↦ by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hKnorm : ‖K x‖ = 2 * ‖K₀ x‖ := by
      change ‖(2 : ℝ) • K₀ x‖ = 2 * ‖K₀ x‖; rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    have hT_sq : ‖W1p.gradient x.fst‖ ^ 2 ≤ ‖cemCoercivePrincipalL hd hΩ E x‖ ^ 2 := by
      rw [norm_sq_cemCoercivePrincipalL]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hval_sq : ‖W1p.value x.fst‖ ^ 2 ≤ ‖K₀ x‖ ^ 2 := by
      rw [← W1p.valueL_apply]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (K₀ x)) 2
    have hsnd_sq : ‖x.snd‖ ^ 2 ≤ ‖K₀ x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (K₀ x)) 2
    have hnorm_sq : ‖x‖ ^ 2 = ‖W1p.value x.fst‖ ^ 2 + ‖W1p.gradient x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    rw [hnorm_sq, hKnorm]
    nlinarith [norm_nonneg (cemCoercivePrincipalL hd hΩ E x), norm_nonneg (K₀ x)]
  obtain ⟨c, hc_pos, hlin⟩ :=
    (cemCoercivePrincipalL hd hΩ E).exists_pos_mul_norm_le_of_compact_estimate
      hK hbound isClosed_univ (cemCoercivePrincipalL_disjoint_ker hd hΩ E hP hconn)
  exact ⟨c, hc_pos, fun x ↦ by
    have hsq := pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg x)) (hlin x Submodule.mem_top) 2
    rwa [mul_pow, norm_sq_cemCoercivePrincipalL] at hsq⟩

/-- **CEM Lax–Milgram coercivity** on preconnected bounded Lipschitz domains. -/
theorem isCoercive_cemBilinForm (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {z : Fin P → ℝ} (hz : ∀ p, 0 < z p) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ σ x) :
    IsCoercive (cemBilinForm hd hΩ E σ hσ z) := by
  obtain ⟨c, hc_pos, hlow⟩ := exists_cemCoercive_lower_bound hd hΩ E hP hconn
  have hP_ne : (Finset.univ : Finset (Fin P)).Nonempty := ⟨⟨0, hP⟩, Finset.mem_univ _⟩
  let zInvMin : ℝ := Finset.univ.inf' hP_ne fun p ↦ (z p)⁻¹; let m : ℝ := min c₀ zInvMin
  have hm_pos : 0 < m := lt_min hc₀ ((Finset.lt_inf'_iff hP_ne).2 fun p _ ↦ inv_pos.mpr (hz p))
  refine ⟨m * c ^ 2, mul_pos hm_pos (sq_pos_of_pos hc_pos), fun x ↦ ?_⟩
  have hint_lb : c₀ * ‖W1p.gradient x.fst‖ ^ 2 ≤
      ∫ w in (Ω : Set (EuclideanSpace ℝ (Fin d))), σ w * ‖W1p.gradient x.fst w‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq x.fst, ← integral_const_mul]
    have hint_sq : Integrable (fun w ↦ ‖W1p.gradient x.fst w‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (Lp.memLp (W1p.gradient x.fst)).norm.integrable_sq
    refine integral_mono_ae (hint_sq.const_mul c₀) (hint_sq.mul_of_top_right hσ) ?_
    filter_upwards [hσ_lb] with w hw; exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have hsum_lb : zInvMin * ∑ p : Fin P, ‖electrodeJumpL hd hΩ E p x‖ ^ 2 ≤
      ∑ p : Fin P, (z p)⁻¹ * ‖electrodeJumpL hd hΩ E p x‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ p)) (sq_nonneg _)
  have hfinal : m * c ^ 2 * ‖x‖ ^ 2 ≤ cemBilinForm hd hΩ E σ hσ z x x := by
    rw [cemBilinForm_self]
    calc m * c ^ 2 * ‖x‖ ^ 2 = m * (c ^ 2 * ‖x‖ ^ 2) := by ring
      _ ≤ m * (‖W1p.gradient x.fst‖ ^ 2 + ∑ p : Fin P, ‖electrodeJumpL hd hΩ E p x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hlow x) hm_pos.le
      _ = m * ‖W1p.gradient x.fst‖ ^ 2 +
            m * ∑ p : Fin P, ‖electrodeJumpL hd hΩ E p x‖ ^ 2 := by ring
      _ ≤ c₀ * ‖W1p.gradient x.fst‖ ^ 2 +
            zInvMin * ∑ p : Fin P, ‖electrodeJumpL hd hΩ E p x‖ ^ 2 := by
        gcongr <;> [exact min_le_left _ _; exact min_le_right _ _]
      _ ≤ _ := add_le_add hint_lb hsum_lb
  simpa only [mul_assoc, ← sq] using hfinal

omit hd hΩ E in
/-- Continuous linear injected-current functional `(v, V) ↦ ∑ p, I p * V p` on `CEMSpace d Ω P`. -/
def cemCurrentDual (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (P : ℕ)
    (I : Fin P → ℝ) : StrongDual ℝ (CEMSpace d Ω P) :=
  ∑ p : Fin P, (I p) • ((EuclideanSpace.proj (𝕜 := ℝ) p).comp
    ((zeroMeanSpace P).subtypeL.comp (WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))))
omit hd hΩ E in
@[simp, grind =] lemma cemCurrentDual_apply (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (P : ℕ)
    (I : Fin P → ℝ) (v : W1p volume Ω 2) (V : zeroMeanSpace P) :
    cemCurrentDual d Ω P I (WithLp.toLp 2 (v, V)) = ∑ p : Fin P, I p * V.1 p := by
  simp [cemCurrentDual]
private theorem cem_electrode_current_eq_of_var {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (z : Fin P → ℝ)
    {I : Fin P → ℝ} (hI : ∑ p : Fin P, I p = 0)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {u : W1p volume Ω 2}
    {U : zeroMeanSpace P} (htest1 : cemBilinForm hd hΩ E σ hσ z (WithLp.toLp 2 (u, U))
      (WithLp.toLp 2 (constW1p hfin 1, 0)) = 0)
    (htestV : ∀ V : zeroMeanSpace P, cemBilinForm hd hΩ E σ hσ z (WithLp.toLp 2 (u, U))
      (WithLp.toLp 2 (0, V)) = ∑ p : Fin P, I p * V.1 p) : ∀ p : Fin P, (z p)⁻¹ * ∫ x in E.set p,
        (U.1 p - (partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) = I p := by
  let σBdry := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have _hsurf : IsFiniteMeasure σBdry :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let J : Fin P → ℝ := fun p ↦ (z p)⁻¹ * ∫ x in E.set p,
      (U.1 p - (partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x) ∂σBdry
  have h1_ae : ∀ p : Fin P, (partialBoundaryTraceL hd hΩ (E.set p) (constW1p hfin 1) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σBdry.restrict (E.set p)] fun _ ↦ 1 := fun p ↦
    (partialBoundaryTraceL_ae_eq hd hΩ (E.set p) (constW1p hfin 1)).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae hd hΩ hfin 1))
  have hJ_sum : ∑ p : Fin P, J p = 0 := by
    rw [cemBilinForm_apply, conductivity_integral_eq_zero_of_grad_zero σ u _
      (gradient_constW1p hfin 1), zero_add] at htest1
    have hterm : ∀ p : Fin P, (z p)⁻¹ * ∫ x in E.set p,
          ((partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x - U.1 p) *
            ((partialBoundaryTraceL hd hΩ (E.set p) (constW1p hfin 1) :
              EuclideanSpace ℝ (Fin d) → ℝ) x - (0 : zeroMeanSpace P).1 p)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) = -J p := fun p ↦ by
      have hae : (fun x ↦ ((partialBoundaryTraceL hd hΩ (E.set p) u :
          EuclideanSpace ℝ (Fin d) → ℝ) x - U.1 p) * ((partialBoundaryTraceL hd hΩ (E.set p)
            (constW1p hfin 1) : EuclideanSpace ℝ (Fin d) → ℝ) x - (0 : zeroMeanSpace P).1 p)) =ᵐ[
          σBdry.restrict (E.set p)] fun x ↦ -(U.1 p - (partialBoundaryTraceL hd hΩ (E.set p) u :
            EuclideanSpace ℝ (Fin d) → ℝ) x) := by
        filter_upwards [h1_ae p] with x hx; rw [hx]; change (_ - _) * ((1 : ℝ) - 0) = _; ring
      change (z p)⁻¹ * ∫ x in E.set p, _ ∂σBdry = -J p
      rw [integral_congr_ae hae, integral_neg, mul_neg]
    simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero] at htest1; exact htest1
  have hJV : ∀ V : zeroMeanSpace P, ∑ p : Fin P, J p * V.1 p = ∑ p : Fin P, I p * V.1 p := by
    intro V; have hV := htestV V
    rw [cemBilinForm_apply, conductivity_integral_eq_zero_of_grad_zero σ u 0
      (by rw [← W1p.gradientL_apply, map_zero]), zero_add] at hV
    have h0_ae : ∀ p : Fin P, (partialBoundaryTraceL hd hΩ (E.set p) (0 : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σBdry.restrict (E.set p)] fun _ ↦ 0 := fun p ↦ by
      rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hterm : ∀ p : Fin P, (z p)⁻¹ * ∫ x in E.set p,
          ((partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x - U.1 p) *
            ((partialBoundaryTraceL hd hΩ (E.set p) (0 : W1p volume Ω 2) :
              EuclideanSpace ℝ (Fin d) → ℝ) x - V.1 p)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) = J p * V.1 p :=
      fun p ↦ by
        have hae : (fun x ↦ ((partialBoundaryTraceL hd hΩ (E.set p) u :
            EuclideanSpace ℝ (Fin d) → ℝ) x - U.1 p) * ((partialBoundaryTraceL hd hΩ (E.set p)
              (0 : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) x - V.1 p)) =ᵐ[
            σBdry.restrict (E.set p)] fun x ↦
            (U.1 p - (partialBoundaryTraceL hd hΩ (E.set p) u : EuclideanSpace ℝ (Fin d) → ℝ) x) *
              V.1 p := by filter_upwards [h0_ae p] with x hx; rw [hx]; ring
        change (z p)⁻¹ * ∫ x in E.set p, _ ∂σBdry = J p * V.1 p
        rw [integral_congr_ae hae, integral_mul_const]; dsimp only [J]; ring
    simp_rw [hterm] at hV; exact hV
  let diffV : zeroMeanSpace P := ⟨WithLp.toLp 2 (J - I),
    by rw [mem_zeroMeanSpace_iff]; simp [Finset.sum_sub_distrib, hJ_sum, hI]⟩
  have hsq_sum : ∑ p : Fin P, (J p - I p) ^ 2 = 0 := by
    have hsub := sub_eq_zero.mpr (hJV diffV); rw [← Finset.sum_sub_distrib] at hsub
    exact (Finset.sum_congr rfl fun p _ ↦ by
      change J p * (J p - I p) - I p * (J p - I p) = (J p - I p) ^ 2; ring).symm.trans hsub
  intro p; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg _).mp hsq_sum p (Finset.mem_univ p)))
section WeakSol
variable (hP : 1 ≤ P) (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {σ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  {z : Fin P → ℝ} (hz : ∀ p, 0 < z p) {c₀ : ℝ} (hc₀ : 0 < c₀)
  (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ σ x)
/-- Unique Lax–Milgram weak solution `(u, U) ∈ H¹(Ω) × ℰ_P` of `\eqref{eq:CEM}`. -/
def cemWeakSolution (I : Fin P → ℝ) : CEMSpace d Ω P :=
  (isCoercive_cemBilinForm hd hΩ E hP hconn hσ hz hc₀ hσ_lb).solutionOfFunctional
    (cemCurrentDual d Ω P I)
theorem cemWeakSolution_var (I : Fin P → ℝ) (v : W1p volume Ω 2) (V : zeroMeanSpace P) :
    cemBilinForm hd hΩ E σ hσ z
        (cemWeakSolution hd hΩ E hP hconn hσ hz hc₀ hσ_lb I) (WithLp.toLp 2 (v, V)) =
      ∑ p : Fin P, I p * V.1 p := by
  rw [cemWeakSolution, IsCoercive.apply_solutionOfFunctional_eq, cemCurrentDual_apply]
/-- **Exact electrode current recovery (`\eqref{eq:CEM}`)** for `cemWeakSolution`. -/
theorem cemWeakSolution_electrode_current_eq {I : Fin P → ℝ} (hI : ∑ p : Fin P, I p = 0) :
    let sol := cemWeakSolution hd hΩ E hP hconn hσ hz hc₀ hσ_lb I
    ∀ p : Fin P, (z p)⁻¹ * ∫ x in E.set p, (sol.snd.1 p -
        (partialBoundaryTraceL hd hΩ (E.set p) sol.fst : EuclideanSpace ℝ (Fin d) → ℝ) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) = I p := by
  intro sol; have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  refine cem_electrode_current_eq_of_var hd hΩ E hσ z hI hfin (u := sol.fst) (U := sol.snd) ?_ ?_
  · have hvar := cemWeakSolution_var hd hΩ E hP hconn hσ hz hc₀ hσ_lb I (constW1p hfin 1) 0
    have h0 : (∑ p : Fin P, I p * (0 : zeroMeanSpace P).1 p) = 0 := by simp
    exact hvar.trans h0
  · intro V; exact cemWeakSolution_var hd hΩ E hP hconn hσ hz hc₀ hσ_lb I 0 V
end WeakSol
end CEMForm
end CEMWeakFormulation

/-! ### 4. FEM/Galerkin CEM, Affine Stiffness Decomposition, and Smooth Forward Map `v(σ)` -/
section FEMForwardMap
/-- Coupled Galerkin subspace `W × ℰ_P ⊆ CEMSpace d Ω P` induced by `W ⊆ W^{1,2}(Ω)`. -/
def cemGalerkinSubspace {d P : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Submodule ℝ (W1p volume Ω 2)) : Submodule ℝ (CEMSpace d Ω P) :=
  Submodule.comap (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P)).toLinearMap W
@[simp, grind =] lemma mem_cemGalerkinSubspace_iff {d P : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Submodule ℝ (W1p volume Ω 2)} (x : CEMSpace d Ω P) :
    x ∈ cemGalerkinSubspace (P := P) W ↔ x.fst ∈ W := Iff.rfl
theorem isClosed_cemGalerkinSubspace {d P : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Submodule ℝ (W1p volume Ω 2)} (hW : IsClosed (W : Set (W1p volume Ω 2))) :
    IsClosed (cemGalerkinSubspace (P := P) W : Set (CEMSpace d Ω P)) :=
  hW.preimage (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P)).continuous
theorem completeSpace_cemGalerkinSubspace {d P : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Submodule ℝ (W1p volume Ω 2)} (hW : IsClosed (W : Set (W1p volume Ω 2))) :
    CompleteSpace (cemGalerkinSubspace (P := P) W) :=
  (isClosed_cemGalerkinSubspace hW).completeSpace_coe

section GalerkinGeneral
variable {d P : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)

/-- Restriction of `cemBilinForm` to `cemGalerkinSubspace W`. -/
def cemGalerkinForm (W : Submodule ℝ (W1p volume Ω 2)) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (z : Fin P → ℝ) :
    cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W →L[ℝ] ℝ :=
  (cemBilinForm hd hΩ E σ hσ z).bilinearComp
    (cemGalerkinSubspace (P := P) W).subtypeL (cemGalerkinSubspace (P := P) W).subtypeL
@[simp, grind =] lemma cemGalerkinForm_apply (W : Submodule ℝ (W1p volume Ω 2))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (z : Fin P → ℝ)
    (x y : cemGalerkinSubspace (P := P) W) :
    cemGalerkinForm hd hΩ E W σ hσ z x y = cemBilinForm hd hΩ E σ hσ z x.1 y.1 := rfl
theorem isCoercive_cemGalerkinForm (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (W : Submodule ℝ (W1p volume Ω 2))
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {z : Fin P → ℝ} (hz : ∀ p, 0 < z p) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ σ x) :
    IsCoercive (cemGalerkinForm hd hΩ E W σ hσ z) :=
  (isCoercive_cemBilinForm hd hΩ E hP hconn hσ hz hc₀ hσ_lb).restrictSubmodule _

section GalerkinSol
variable (hP : 1 ≤ P) (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {W : Submodule ℝ (W1p volume Ω 2)} (hW : IsClosed (W : Set (W1p volume Ω 2)))
  {σ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  {z : Fin P → ℝ} (hz : ∀ p, 0 < z p) {c₀ : ℝ} (hc₀ : 0 < c₀)
  (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ σ x)
/-- Unique Galerkin CEM solution `(u_W, U_W) ∈ W × ℰ_P` solving `\eqref{eq:CEM}-FE`. -/
def cemGalerkinSolution (I : Fin P → ℝ) : cemGalerkinSubspace (P := P) W :=
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  (isCoercive_cemBilinForm hd hΩ E hP hconn hσ hz hc₀ hσ_lb).galerkinSolution
    (cemGalerkinSubspace (P := P) W) (cemCurrentDual d Ω P I)
/-- Discrete boundary voltage `U_W ∈ ℰ_P` extracted from `cemGalerkinSolution`. -/
def cemGalerkinVoltage (I : Fin P → ℝ) : zeroMeanSpace P :=
  (cemGalerkinSolution hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I).1.snd
theorem cemGalerkinSolution_var (I : Fin P → ℝ) {v : W1p volume Ω 2} (hv : v ∈ W)
    (V : zeroMeanSpace P) : cemBilinForm hd hΩ E σ hσ z
      (cemGalerkinSolution hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I).1 (WithLp.toLp 2 (v, V)) =
      ∑ p : Fin P, I p * V.1 p := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  have hv_mem : WithLp.toLp 2 (v, V) ∈ cemGalerkinSubspace (P := P) W := hv
  rw [cemGalerkinSolution, IsCoercive.apply_galerkinSolution_eq _ _ _ hv_mem, cemCurrentDual_apply]
/-- **Exact electrode current recovery** for Galerkin CEM solutions whenever `1 ∈ W`. -/
theorem cemGalerkinSolution_electrode_current_eq {I : Fin P → ℝ} (hI : ∑ p : Fin P, I p = 0)
    (h1 : constW1p ((isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top) 1 ∈ W) :
    let sol := (cemGalerkinSolution hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I).1
    ∀ p : Fin P, (z p)⁻¹ * ∫ x in E.set p, (sol.snd.1 p -
        (partialBoundaryTraceL hd hΩ (E.set p) sol.fst : EuclideanSpace ℝ (Fin d) → ℝ) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) = I p := by
  intro sol; have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  refine cem_electrode_current_eq_of_var hd hΩ E hσ z hI hfin (u := sol.fst) (U := sol.snd) ?_ ?_
  · have hvar := cemGalerkinSolution_var hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I h1 0
    have h0 : (∑ p : Fin P, I p * (0 : zeroMeanSpace P).1 p) = 0 := by simp
    exact hvar.trans h0
  · intro V; exact cemGalerkinSolution_var hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I W.zero_mem V
/-- A nonzero zero-mean current pattern induces a strictly nonzero Galerkin voltage when `1 ∈ W`. -/
theorem cemGalerkinVoltage_ne_zero {I : Fin P → ℝ} (hI : ∑ p : Fin P, I p = 0) (hIne : I ≠ 0)
    (h1 : constW1p ((isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top) 1 ∈ W) :
    cemGalerkinVoltage hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I ≠ 0 := by
  intro hU0; set sol := (cemGalerkinSolution hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I).1
  have hU_eq : sol.snd = 0 := hU0
  have hvar : cemBilinForm hd hΩ E σ hσ z sol sol = 0 := by
    have htest := cemGalerkinSolution_var hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I
      (cemGalerkinSolution hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb I).2 sol.snd
    have h0 : (∑ p : Fin P, I p * sol.snd.1 p) = 0 := by simp [hU_eq]
    exact htest.trans h0
  obtain ⟨α, hα, hcoer⟩ := isCoercive_cemBilinForm hd hΩ E hP hconn hσ hz hc₀ hσ_lb
  have hnorm0 : ‖sol‖ = 0 := by
    have hle : α * ‖sol‖ * ‖sol‖ ≤ 0 := hvar ▸ hcoer sol
    by_contra hne; linarith [mul_pos (mul_pos hα (norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)))
      (norm_pos_iff.mpr (norm_ne_zero_iff.mp hne))]
  have hfst0 : sol.fst = 0 := by rw [norm_eq_zero.mp hnorm0]; rfl
  have hcur := cemGalerkinSolution_electrode_current_eq hd hΩ E hP hconn hW hσ hz hc₀ hσ_lb hI h1
  apply hIne; ext p; have hp := (hcur p).symm; rw [hU_eq, hfst0, map_zero] at hp
  have hae : (fun x ↦ ((0 : zeroMeanSpace P).1 p -
      (0 : Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        (E.set p))) x)) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E.set p)]
      fun _ ↦ 0 := by filter_upwards [Lp.coeFn_zero ℝ 2 _] with x hx; rw [hx]; simp
  rw [integral_congr_ae hae, integral_zero, mul_zero] at hp; exact hp
end GalerkinSol
end GalerkinGeneral

section AffineHelpers
private lemma inner_add_sum_smul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {N : ℕ} (A : K →L[ℝ] K) (B : Fin N → K →L[ℝ] K) (σ : Fin N → ℝ) (x y : K) :
    ⟪(A + ∑ n : Fin N, σ n • B n) x, y⟫_ℝ = ⟪A x, y⟫_ℝ + ∑ n : Fin N, σ n * ⟪B n x, y⟫_ℝ := by
  simp only [add_apply, sum_apply, smul_apply, inner_add_left, sum_inner, real_inner_smul_left]
private lemma integral_piecewiseConductivity_mul {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition Ω part) (σ : Fin N → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g Ω) :
    ∫ w in Ω, piecewiseConductivity part σ w * g w = ∑ n : Fin N, σ n * ∫ w in part n, g w := by
  have hint : ∀ n : Fin N, IntegrableOn (fun w ↦ piecewiseConductivity part σ w * g w) (part n) :=
    fun n ↦ IntegrableOn.congr_fun ((hg.mono_set (hpart.subset n)).const_mul (σ n))
      (fun w hw ↦ by rw [piecewiseConductivity_eq_of_mem hpart σ hw]) (hpart.measurableSet n)
  calc ∫ w in Ω, piecewiseConductivity part σ w * g w
      = ∫ w in ⋃ n, part n, piecewiseConductivity part σ w * g w := by rw [hpart.iUnion_eq]
    _ = ∑ n : Fin N, ∫ w in part n, piecewiseConductivity part σ w * g w :=
      integral_iUnion_fintype hpart.measurableSet hpart.pairwiseDisjoint hint
    _ = ∑ n : Fin N, σ n * ∫ w in part n, g w := Finset.sum_congr rfl fun n _ ↦ by
      rw [setIntegral_congr_fun (hpart.measurableSet n)
        (fun w hw ↦ by rw [piecewiseConductivity_eq_of_mem hpart σ hw]), integral_const_mul]
private lemma contDiffAt_affineInverse {K T : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {N : ℕ}
    (B₀ : K →L[ℝ] K) (B₁ : (Fin N → ℝ) →L[ℝ] (K →L[ℝ] K)) (evalL : (K →L[ℝ] K) →L[ℝ] T)
    {σ : Fin N → ℝ} (hinv : (B₀ + B₁ σ).IsInvertible) :
    ContDiffAt ℝ ∞ (fun τ ↦ evalL (B₀ + B₁ τ).inverse) σ := evalL.contDiff.contDiffAt.comp σ
  (hinv.contDiffAt_map_inverse.comp σ (contDiff_const.add B₁.contDiff).contDiffAt)
private lemma hasFDerivAt_affineInverse {K T : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {N : ℕ}
    (B₀ : K →L[ℝ] K) (B₁ : (Fin N → ℝ) →L[ℝ] (K →L[ℝ] K)) (evalL : (K →L[ℝ] K) →L[ℝ] T)
    {σ : Fin N → ℝ} (hinv : (B₀ + B₁ σ).IsInvertible) :
    HasFDerivAt (fun τ ↦ evalL (B₀ + B₁ τ).inverse)
      (evalL.comp ((-ContinuousLinearMap.mulLeftRight ℝ (K →L[ℝ] K)
        (B₀ + B₁ σ).inverse (B₀ + B₁ σ).inverse).comp B₁)) σ := by
  obtain ⟨e₀, he₀⟩ := hinv; let u₀ := (ContinuousLinearEquiv.unitsEquiv ℝ K).symm e₀
  have hu₀_inv : (↑u₀⁻¹ : K →L[ℝ] K) = (B₀ + B₁ σ).inverse := by
    rw [← he₀, ContinuousLinearMap.inverse_equiv]; rfl
  have hring : HasFDerivAt (ContinuousLinearMap.inverse (R := ℝ) (M := K))
      (-ContinuousLinearMap.mulLeftRight ℝ (K →L[ℝ] K)
        (B₀ + B₁ σ).inverse (B₀ + B₁ σ).inverse) (B₀ + B₁ σ) := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u₀
    rwa [ContinuousLinearMap.ringInverse_eq_inverse, show (u₀ : K →L[ℝ] K) = B₀ + B₁ σ from he₀,
      hu₀_inv] at h
  have haff : HasFDerivAt (fun τ ↦ B₀ + B₁ τ) B₁ σ := by
    have h := (hasFDerivAt_const B₀ σ).add B₁.hasFDerivAt; rwa [zero_add] at h
  have hcomp : HasFDerivAt (fun τ ↦ (B₀ + B₁ τ).inverse)
      ((-ContinuousLinearMap.mulLeftRight ℝ (K →L[ℝ] K)
        (B₀ + B₁ σ).inverse (B₀ + B₁ σ).inverse).comp B₁) σ := by
    simpa only [Function.comp_def] using hring.comp σ haff
  exact (evalL.hasFDerivAt (x := (B₀ + B₁ σ).inverse)).comp σ hcomp
end AffineHelpers

section PiecewiseStiffness
variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
lemma memLp_top_indicator_one
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part) (n : Fin N) :
    MemLp ((part n).indicator (fun _ ↦ (1 : ℝ))) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine memLp_top_of_bound
    ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator (hpart.measurableSet n)).restrict 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; by_cases hx : x ∈ part n <;> simp [hx]
/-- Element stiffness operator `cemStiffnessOp` on subdomain `part n`. -/
def cemStiffnessOp (P : ℕ)
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2))) (n : Fin N) :
    cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W :=
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  InnerProductSpace.continuousLinearMapOfBilin
    (((conductivityForm Ω ((part n).indicator (fun _ ↦ (1 : ℝ)))
          (memLp_top_indicator_one hpart n)).bilinearComp
        (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))
        (WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P))).bilinearComp
      (cemGalerkinSubspace (P := P) W).subtypeL (cemGalerkinSubspace (P := P) W).subtypeL)
lemma cemStiffnessOp_inner (P : ℕ)
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
    (n : Fin N) (x y : cemGalerkinSubspace (P := P) W) : ⟪cemStiffnessOp P hpart W hW n x, y⟫_ℝ =
      ∫ w in part n, ⟪W1p.gradient x.1.fst w, W1p.gradient y.1.fst w⟫_ℝ := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  change ⟪InnerProductSpace.continuousLinearMapOfBilin _ x, y⟫_ℝ = _
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
  change conductivityForm Ω ((part n).indicator (fun _ ↦ (1 : ℝ)))
    (memLp_top_indicator_one hpart n) x.1.fst y.1.fst = _; rw [conductivityForm_apply]
  have hind : (fun w ↦ (part n).indicator (fun _ ↦ (1 : ℝ)) w *
      ⟪W1p.gradient x.1.fst w, W1p.gradient y.1.fst w⟫_ℝ) =
      (part n).indicator (fun w ↦ ⟪W1p.gradient x.1.fst w, W1p.gradient y.1.fst w⟫_ℝ) := by
    ext w; by_cases hw : w ∈ part n <;> simp [hw]
  rw [hind, setIntegral_indicator (hpart.measurableSet n), inter_eq_right.mpr (hpart.subset n)]
/-- Linear dependence map `δ ↦ ∑ n, δ n • cemStiffnessOp P hpart W hW n`. -/
def cemPiecewiseOpLinear (P : ℕ)
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2))) :
    (Fin N → ℝ) →L[ℝ] (cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W) :=
  ∑ n : Fin N, (ContinuousLinearMap.proj n).smulRight (cemStiffnessOp P hpart W hW n)
@[simp, grind =] lemma cemPiecewiseOpLinear_apply (P : ℕ)
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2))) (δ : Fin N → ℝ) :
    cemPiecewiseOpLinear P hpart W hW δ = ∑ n : Fin N, δ n • cemStiffnessOp P hpart W hW n := by
  simp [cemPiecewiseOpLinear]
omit Ω in
lemma piecewiseConductivity_ae_lower_bound {S : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition S part) {σ : Fin N → ℝ} (hσ_pos : ∀ n, 0 < σ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᵐ x ∂volume.restrict S, c₀ ≤ piecewiseConductivity part σ x := by
  by_cases hN : 0 < N
  · have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hN_ne σ, (Finset.lt_inf'_iff hN_ne).2 fun n _ ↦ hσ_pos n, ?_⟩
    filter_upwards [ae_restrict_mem hpart.measurableSet_domain] with x hx
    rw [← hpart.iUnion_eq] at hx; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    rw [piecewiseConductivity_eq_of_mem hpart σ hn]; exact Finset.inf'_le σ (Finset.mem_univ n)
  · refine ⟨1, one_pos, ?_⟩; filter_upwards [ae_restrict_mem hpart.measurableSet_domain] with x hx
    rw [← hpart.iUnion_eq] at hx; obtain ⟨n, _⟩ := Set.mem_iUnion.mp hx
    exact absurd n.isLt (by omega)
omit N part in
/-- Fixed Galerkin right-hand-side vector representing `cemCurrentDual d Ω P i`. -/
def cemGalerkinRhs {P : ℕ} (W : Submodule ℝ (W1p volume Ω 2))
    (hW : IsClosed (W : Set (W1p volume Ω 2))) (i : Fin P → ℝ) : cemGalerkinSubspace (P := P) W :=
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  (InnerProductSpace.toDual ℝ (cemGalerkinSubspace (P := P) W)).symm
    ((cemCurrentDual d Ω P i).comp (cemGalerkinSubspace (P := P) W).subtypeL)
omit N part in
/-- Projection onto the electrode voltage component `ℰ_P` of `cemGalerkinSubspace W`. -/
def cemVoltageProj {P : ℕ} (W : Submodule ℝ (W1p volume Ω 2)) :
    cemGalerkinSubspace (P := P) W →L[ℝ] zeroMeanSpace P :=
  (WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroMeanSpace P)).comp
    (cemGalerkinSubspace (P := P) W).subtypeL
omit N part in
/-- Continuous linear map evaluating an inverse CEM operator on the `H` current right-hand sides
and projecting to boundary electrode voltages `Fin H → ℰ_P`. -/
def cemForwardEvalL {P H : ℕ} (W : Submodule ℝ (W1p volume Ω 2))
    (hW : IsClosed (W : Set (W1p volume Ω 2))) (I : Fin H → Fin P → ℝ) :
    (cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W) →L[ℝ]
      (Fin H → zeroMeanSpace P) := ContinuousLinearMap.pi fun h ↦
  (cemVoltageProj W).comp (ContinuousLinearMap.apply ℝ _ (cemGalerkinRhs W hW (I h)))
end PiecewiseStiffness

/-- Flattening continuous linear equivalence `(Fin H → ℰ_P) →L[ℝ] (Fin H → Fin (P - 1) → ℝ)`. -/
def flattenElectrodeL (P H : ℕ) (hP : 1 ≤ P) :
    (Fin H → zeroMeanSpace P) →L[ℝ] (Fin H → Fin (P - 1) → ℝ) := ContinuousLinearMap.pi fun h ↦
  (zeroMeanSpaceCLE P hP : zeroMeanSpace P →L[ℝ] (Fin (P - 1) → ℝ)).comp
    (ContinuousLinearMap.proj h)
@[simp, grind =] lemma flattenElectrodeL_apply (P H : ℕ) (hP : 1 ≤ P)
    (u : Fin H → zeroMeanSpace P) (h : Fin H) :
    flattenElectrodeL P H hP u h = zeroMeanSpaceEquiv P hP (u h) := rfl

section PiecewiseOps
variable {d P N : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
/-- Boundary impedance operator `cemBoundaryOp` on `cemGalerkinSubspace W`. -/
def cemBoundaryOp (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
    (z : Fin P → ℝ) : cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W :=
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  InnerProductSpace.continuousLinearMapOfBilin
    ((cemBoundaryBilinForm hd hΩ E z).bilinearComp
      (cemGalerkinSubspace (P := P) W).subtypeL (cemGalerkinSubspace (P := P) W).subtypeL)
lemma cemBoundaryOp_inner (W : Submodule ℝ (W1p volume Ω 2))
    (hW : IsClosed (W : Set (W1p volume Ω 2))) (z : Fin P → ℝ)
    (x y : cemGalerkinSubspace (P := P) W) :
    ⟪cemBoundaryOp hd hΩ E W hW z x, y⟫_ℝ = cemBoundaryBilinForm hd hΩ E z x.1 y.1 := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  change ⟪InnerProductSpace.continuousLinearMapOfBilin _ x, y⟫_ℝ = _
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl

section PartSubspace
variable {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
  (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
/-- Total CEM operator `cemPiecewiseOp` on `cemGalerkinSubspace W` for `piecewiseConductivity`. -/
def cemPiecewiseOp (z : Fin P → ℝ) (σ : Fin N → ℝ) :
    cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W :=
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  InnerProductSpace.continuousLinearMapOfBilin
    (cemGalerkinForm hd hΩ E W (piecewiseConductivity part σ)
      (memLp_top_piecewiseConductivity hpart σ) z)
lemma cemPiecewiseOp_inner (z : Fin P → ℝ) (σ : Fin N → ℝ) (x y : cemGalerkinSubspace (P := P) W) :
    ⟪cemPiecewiseOp hd hΩ E hpart W hW z σ x, y⟫_ℝ = cemBilinForm hd hΩ E
      (piecewiseConductivity part σ) (memLp_top_piecewiseConductivity hpart σ) z x.1 y.1 := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  change ⟪InnerProductSpace.continuousLinearMapOfBilin _ x, y⟫_ℝ = _
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply, cemGalerkinForm_apply]
/-- Symmetry of `cemPiecewiseOp`. -/
theorem cemPiecewiseOp_symm (z : Fin P → ℝ) (σ : Fin N → ℝ)
    (x y : cemGalerkinSubspace (P := P) W) : ⟪cemPiecewiseOp hd hΩ E hpart W hW z σ x, y⟫_ℝ =
      ⟪x, cemPiecewiseOp hd hΩ E hpart W hW z σ y⟫_ℝ := by
  rw [cemPiecewiseOp_inner, real_inner_comm, cemPiecewiseOp_inner]
  exact cemBilinForm_symm hd hΩ E _ _ z x.1 y.1

/-- **Affine decomposition of the FEM CEM operator**:
`cemPiecewiseOp σ = cemBoundaryOp + ∑ n, σ n • cemStiffnessOp P n`. -/
theorem cemPiecewiseOp_eq_affine (z : Fin P → ℝ) (σ : Fin N → ℝ) :
    cemPiecewiseOp hd hΩ E hpart W hW z σ =
      cemBoundaryOp hd hΩ E W hW z + ∑ n : Fin N, σ n • cemStiffnessOp P hpart W hW n := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  have hL := cemPiecewiseOp_inner hd hΩ E hpart W hW z σ x y
  have hB := cemBoundaryOp_inner hd hΩ E W hW z x y
  have hS := fun n ↦ cemStiffnessOp_inner P hpart W hW n x y
  have hR : ⟪(cemBoundaryOp hd hΩ E W hW z +
        ∑ n : Fin N, σ n • cemStiffnessOp P hpart W hW n) x, y⟫_ℝ =
      cemBoundaryBilinForm hd hΩ E z x.1 y.1 +
        ∑ n : Fin N, σ n * ∫ w in part n, ⟪W1p.gradient x.1.fst w, W1p.gradient y.1.fst w⟫_ℝ :=
    (inner_add_sum_smul (cemBoundaryOp hd hΩ E W hW z) (cemStiffnessOp P hpart W hW) σ x y).trans
      (congrArg₂ (· + ·) hB (Finset.sum_congr rfl fun n _ ↦ congrArg (σ n * ·) (hS n)))
  have hMid : cemBilinForm hd hΩ E (piecewiseConductivity part σ)
        (memLp_top_piecewiseConductivity hpart σ) z x.1 y.1 =
      cemBoundaryBilinForm hd hΩ E z x.1 y.1 +
        ∑ n : Fin N, σ n * ∫ w in part n, ⟪W1p.gradient x.1.fst w, W1p.gradient y.1.fst w⟫_ℝ := by
    have hM := cemBilinForm_apply hd hΩ E (piecewiseConductivity part σ)
      (memLp_top_piecewiseConductivity hpart σ) z x.1.fst y.1.fst x.1.snd y.1.snd
    have hBm := cemBoundaryBilinForm_apply hd hΩ E z x.1.fst y.1.fst x.1.snd y.1.snd
    change cemBilinForm hd hΩ E (piecewiseConductivity part σ)
      (memLp_top_piecewiseConductivity hpart σ) z x.1 y.1 = _ at hM
    change cemBoundaryBilinForm hd hΩ E z x.1 y.1 = _ at hBm; rw [hM, hBm, add_comm]; congr 1
    exact integral_piecewiseConductivity_mul hpart σ
      (MeasureTheory.L2.integrable_inner (W1p.gradient x.1.fst) (W1p.gradient y.1.fst))
  exact (hL.trans hMid).trans hR.symm

/-- Invertibility of `cemPiecewiseOp` for `∀ n, 0 < σ n`. -/
theorem isInvertible_cemPiecewiseOp (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (z : Fin P → ℝ) (hz : ∀ p, 0 < z p) {σ : Fin N → ℝ} (hσ_pos : ∀ n, 0 < σ n) :
    (cemPiecewiseOp hd hΩ E hpart W hW z σ).IsInvertible := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  obtain ⟨c₀, hc₀, hlb⟩ := piecewiseConductivity_ae_lower_bound hpart hσ_pos
  exact ⟨(isCoercive_cemGalerkinForm hd hΩ E hP hconn W _ hz hc₀ hlb).continuousLinearEquivOfBilin,
    by ext x; rfl⟩

/-- **FEM CEM forward map** `v(σ) = (U_W^h)_{h=1}^H : ℝ^N → (Fin H → ℰ_P)` (`\eqref{eq:fwdprob}`).
-/
def cemForwardMap {H : ℕ} (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ)
    (σ : Fin N → ℝ) (h : Fin H) : zeroMeanSpace P :=
  cemVoltageProj W ((cemPiecewiseOp hd hΩ E hpart W hW z σ).inverse (cemGalerkinRhs W hW (I h)))
/-- **Flattened FEM CEM forward map** `v_flat(σ) : ℝ^N → (Fin H → Fin (P - 1) → ℝ)`. -/
def cemForwardMapFlat {H : ℕ} (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ)
    (hP : 1 ≤ P) (σ : Fin N → ℝ) : Fin H → Fin (P - 1) → ℝ :=
  flattenElectrodeL P H hP (cemForwardMap hd hΩ E hpart W hW z I σ)
/-- Exact Fréchet derivative operator `D v(σ) : ℝ^N →L[ℝ] (Fin H → ℰ_P)` of `cemForwardMap`. -/
def cemForwardMapFDeriv {H : ℕ} (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (σ : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin H → zeroMeanSpace P) :=
  ContinuousLinearMap.pi fun h ↦
    -((cemVoltageProj W).comp ((cemPiecewiseOp hd hΩ E hpart W hW z σ).inverse.comp
      ((ContinuousLinearMap.apply ℝ _ ((cemPiecewiseOp hd hΩ E hpart W hW z σ).inverse
        (cemGalerkinRhs W hW (I h)))).comp (cemPiecewiseOpLinear P hpart W hW))))
@[simp, grind =] lemma cemForwardMapFDeriv_apply {H : ℕ} (z : Fin P → ℝ)
    (I : Fin H → Fin P → ℝ) (σ δσ : Fin N → ℝ) (h : Fin H) :
    cemForwardMapFDeriv hd hΩ E hpart W hW z I σ δσ h =
      -(cemVoltageProj W ((cemPiecewiseOp hd hΩ E hpart W hW z σ).inverse
        ((cemPiecewiseOpLinear P hpart W hW δσ)
          ((cemPiecewiseOp hd hΩ E hpart W hW z σ).inverse (cemGalerkinRhs W hW (I h)))))) := rfl
/-- Flattened Fréchet derivative `D v_flat(σ) : ℝ^N →L[ℝ] (Fin H → Fin (P - 1) → ℝ)`. -/
def cemForwardMapFlatFDeriv {H : ℕ} (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ)
    (hP : 1 ≤ P) (σ : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin H → Fin (P - 1) → ℝ) :=
  (flattenElectrodeL P H hP).comp (cemForwardMapFDeriv hd hΩ E hpart W hW z I σ)
@[simp, grind =] lemma cemForwardMapFlatFDeriv_apply {H : ℕ} (z : Fin P → ℝ)
    (I : Fin H → Fin P → ℝ) (hP : 1 ≤ P) (σ δσ : Fin N → ℝ) :
    cemForwardMapFlatFDeriv hd hΩ E hpart W hW z I hP σ δσ =
      flattenElectrodeL P H hP (cemForwardMapFDeriv hd hΩ E hpart W hW z I σ δσ) := rfl

section ForwardMapTheorems
variable {H : ℕ} (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ)
private lemma cemPiecewiseOp_eq_affine' (τ : Fin N → ℝ) :
    cemPiecewiseOp hd hΩ E hpart W hW z τ =
      cemBoundaryOp hd hΩ E W hW z + cemPiecewiseOpLinear P hpart W hW τ :=
  (cemPiecewiseOp_eq_affine hd hΩ E hpart W hW z τ).trans
    (congrArg (cemBoundaryOp hd hΩ E W hW z + ·) (cemPiecewiseOpLinear_apply P hpart W hW τ).symm)
private lemma cemForwardMap_eq_affine_eval : cemForwardMap hd hΩ E hpart W hW z I =
    fun τ ↦ cemForwardEvalL W hW I
      (cemBoundaryOp hd hΩ E W hW z + cemPiecewiseOpLinear P hpart W hW τ).inverse := by
  ext1 τ; ext1 h
  exact congrArg (fun A : cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W ↦
    cemVoltageProj W (A.inverse (cemGalerkinRhs W hW (I h))))
    (cemPiecewiseOp_eq_affine' hd hΩ E hpart W hW z τ)
/-- On positive conductivities `∀ n, 0 < σ n`, `cemForwardMap` agrees with `cemGalerkinVoltage`. -/
theorem cemForwardMap_eq_cemGalerkinVoltage (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {σ : Fin N → ℝ} (hσ_pos : ∀ n, 0 < σ n) (h : Fin H) :
    ∃ (c₀ : ℝ) (hc₀ : 0 < c₀)
      (hlb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c₀ ≤ piecewiseConductivity part σ x),
      cemForwardMap hd hΩ E hpart W hW z I σ h = cemGalerkinVoltage hd hΩ E hP hconn hW
        (memLp_top_piecewiseConductivity hpart σ) hz hc₀ hlb (I h) := by
  obtain ⟨c₀, hc₀, hlb⟩ := piecewiseConductivity_ae_lower_bound hpart hσ_pos
  refine ⟨c₀, hc₀, hlb, ?_⟩
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  let x := (cemPiecewiseOp hd hΩ E hpart W hW z σ).inverse (cemGalerkinRhs W hW (I h))
  have hAx :=
    (isInvertible_cemPiecewiseOp hd hΩ E hpart W hW hP hconn z hz hσ_pos).self_apply_inverse
      (cemGalerkinRhs W hW (I h))
  have hB := isCoercive_cemBilinForm hd hΩ E hP hconn
    (memLp_top_piecewiseConductivity hpart σ) hz hc₀ hlb
  have hx_eq : x = cemGalerkinSolution hd hΩ E hP hconn hW
      (memLp_top_piecewiseConductivity hpart σ) hz hc₀ hlb (I h) := by
    refine hB.eq_galerkinSolution (cemGalerkinSubspace (P := P) W) fun w hw ↦ ?_
    let w' : cemGalerkinSubspace (P := P) W := ⟨w, hw⟩
    have hR : ⟪cemGalerkinRhs W hW (I h), w'⟫_ℝ = cemCurrentDual d Ω P (I h) w :=
      InnerProductSpace.toDual_symm_apply
    exact (cemPiecewiseOp_inner hd hΩ E hpart W hW z σ x w').symm.trans
      ((congrArg (⟪·, w'⟫_ℝ) hAx).trans hR)
  change cemVoltageProj W x = (cemGalerkinSolution hd hΩ E hP hconn hW
    (memLp_top_piecewiseConductivity hpart σ) hz hc₀ hlb (I h)).1.snd; rw [hx_eq]; rfl
/-- **$C^\infty$ smoothness of `cemForwardMap`** on `{σ | ∀ n, 0 < σ n}`. -/
theorem contDiffAt_cemForwardMap (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {σ : Fin N → ℝ} (hσ_pos : ∀ n, 0 < σ n) :
    ContDiffAt ℝ ∞ (cemForwardMap hd hΩ E hpart W hW z I) σ := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  have hinv : (cemBoundaryOp hd hΩ E W hW z + cemPiecewiseOpLinear P hpart W hW σ).IsInvertible :=
    (congrArg ContinuousLinearMap.IsInvertible
      (cemPiecewiseOp_eq_affine' hd hΩ E hpart W hW z σ)).mp
      (isInvertible_cemPiecewiseOp hd hΩ E hpart W hW hP hconn z hz hσ_pos)
  rw [cemForwardMap_eq_affine_eval]; exact contDiffAt_affineInverse
    (cemBoundaryOp hd hΩ E W hW z) (cemPiecewiseOpLinear P hpart W hW) (cemForwardEvalL W hW I) hinv
/-- **$C^\infty$ smoothness of `cemForwardMapFlat`** on `{σ | ∀ n, 0 < σ n}`. -/
theorem contDiffAt_cemForwardMapFlat (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {σ : Fin N → ℝ} (hσ_pos : ∀ n, 0 < σ n) :
    ContDiffAt ℝ ∞ (cemForwardMapFlat hd hΩ E hpart W hW z I hP) σ :=
  (flattenElectrodeL P H hP).contDiff.contDiffAt.comp σ
    (contDiffAt_cemForwardMap hd hΩ E hpart W hW z I hP hconn hz hσ_pos)
/-- **Fréchet differentiability of `cemForwardMap`** on `{σ | ∀ n, 0 < σ n}`. -/
theorem hasFDerivAt_cemForwardMap (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {σ : Fin N → ℝ} (hσ_pos : ∀ n, 0 < σ n) :
    HasFDerivAt (cemForwardMap hd hΩ E hpart W hW z I)
      (cemForwardMapFDeriv hd hΩ E hpart W hW z I σ) σ := by
  have _hcomp : CompleteSpace (cemGalerkinSubspace (P := P) W) :=
    completeSpace_cemGalerkinSubspace hW
  have hop := cemPiecewiseOp_eq_affine' hd hΩ E hpart W hW z σ
  have hinv : (cemBoundaryOp hd hΩ E W hW z + cemPiecewiseOpLinear P hpart W hW σ).IsInvertible :=
    (congrArg ContinuousLinearMap.IsInvertible hop).mp
      (isInvertible_cemPiecewiseOp hd hΩ E hpart W hW hP hconn z hz hσ_pos)
  rw [cemForwardMap_eq_affine_eval]
  refine (hasFDerivAt_affineInverse (cemBoundaryOp hd hΩ E W hW z)
    (cemPiecewiseOpLinear P hpart W hW) (cemForwardEvalL W hW I) hinv).congr_fderiv ?_
  ext δσ h q; exact congrArg (fun u : zeroMeanSpace P ↦ u.1 q)
    (congrArg (fun A : cemGalerkinSubspace (P := P) W →L[ℝ] cemGalerkinSubspace (P := P) W ↦
      -(cemVoltageProj W (A.inverse ((cemPiecewiseOpLinear P hpart W hW δσ)
        (A.inverse (cemGalerkinRhs W hW (I h))))))) hop.symm)
/-- **Fréchet differentiability of `cemForwardMapFlat`** on `{σ | ∀ n, 0 < σ n}`. -/
theorem hasFDerivAt_cemForwardMapFlat (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {σ : Fin N → ℝ} (hσ_pos : ∀ n, 0 < σ n) :
    HasFDerivAt (cemForwardMapFlat hd hΩ E hpart W hW z I hP)
      (cemForwardMapFlatFDeriv hd hΩ E hpart W hW z I hP σ) σ :=
  (flattenElectrodeL P H hP).hasFDerivAt.comp σ
    (hasFDerivAt_cemForwardMap hd hΩ E hpart W hW z I hP hconn hz hσ_pos)
end ForwardMapTheorems
end PartSubspace
end PiecewiseOps
end FEMForwardMap

end Papers.arxiv_2507_16678
