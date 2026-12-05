module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07965.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Degenerate Positive-Semidefinite Potentials

This module formalizes Appendix Section 4.1 of Updike, Bohlsen, Qin, and Fisch
(`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*) under standard Lean axioms, extending
the trace-minimization reduction of `E_{Sp(2n)}` and `E_{SL(2n)}` to degenerate
positive-semidefinite potentials `V ≥ 0` and proving right-continuity of the `V + ε I`
regularization as `ε → 0⁺`.

## Main declarations

* `Papers.arxiv_2503_07965.CenteredQuadraticPotential.regularize` and
  `Papers.arxiv_2503_07965.posDef_add_smul_one_of_posSemidef`: positive-definite regularization
  `V + ε • 1` (`0 < ε`) of a positive-semidefinite centered quadratic potential.
* `Papers.arxiv_2503_07965.posSemidef_covarianceMatrix`,
  `Papers.arxiv_2503_07965.iInf_translate_distributionEnergy_of_posSemidef`,
  `Papers.arxiv_2503_07965.linearGromovEnergy_eq_of_posSemidef`, and
  `Papers.arxiv_2503_07965.linearGardnerEnergy_eq_of_posSemidef`: translation minimization and
  trace formulas `N V₀ + inf_{X ∈ G} tr(X V Xᵀ H)` for degenerate `V.PosSemidef`.
* `Papers.arxiv_2503_07965.monotoneOn_iInf_trace_add_smul_one`,
  `Papers.arxiv_2503_07965.tendsto_iInf_trace_add_smul_one`,
  `Papers.arxiv_2503_07965.tendsto_iInf_symplecticGroup_trace_add_smul_one`,
  `Papers.arxiv_2503_07965.tendsto_iInf_specialLinearGroup_trace_add_smul_one`,
  `Papers.arxiv_2503_07965.tendsto_linearGromovEnergy_regularize`, and
  `Papers.arxiv_2503_07965.tendsto_linearGardnerEnergy_regularize`: monotonicity on `[0, ∞)` and
  `ε → 0⁺` limit interchange for `Sp(2n)` and `SL(2n)`.

## Source correspondence

* Appendix Section 4.1 (`\label{appendix}`, `2nd_draft.tex`, lines 294–302):
  `CenteredQuadraticPotential.regularize`, `posDef_add_smul_one_of_posSemidef`,
  `iInf_translate_distributionEnergy_of_posSemidef`, `linearGromovEnergy_eq_of_posSemidef`,
  `linearGardnerEnergy_eq_of_posSemidef`, `monotoneOn_iInf_trace_add_smul_one`,
  `tendsto_iInf_trace_add_smul_one` (Eq. (18), lines 298–300),
  `tendsto_iInf_symplecticGroup_trace_add_smul_one`,
  `tendsto_iInf_specialLinearGroup_trace_add_smul_one`, `tendsto_linearGromovEnergy_regularize`,
  and `tendsto_linearGardnerEnergy_regularize`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory
open scoped Matrix.SpecialLinearGroup MatrixOrder Topology

namespace Papers.arxiv_2503_07965

/-- Regularization `ℰ_ε(z) = V₀ + (z - d)ᵀ (V + ε I) (z - d)` of a centered quadratic potential. -/
def CenteredQuadraticPotential.regularize {n : ℕ} (P : CenteredQuadraticPotential n)
    (ε : ℝ) : CenteredQuadraticPotential n where
  V₀ := P.V₀
  d := P.d
  V := P.V + ε • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  V_symm := P.V_symm.add (Matrix.isSymm_one.smul ε)

@[simp]
lemma CenteredQuadraticPotential.regularize_V₀ {n : ℕ} (P : CenteredQuadraticPotential n)
    (ε : ℝ) : (P.regularize ε).V₀ = P.V₀ := by rfl

@[simp]
lemma CenteredQuadraticPotential.regularize_d {n : ℕ} (P : CenteredQuadraticPotential n)
    (ε : ℝ) : (P.regularize ε).d = P.d := by rfl

@[simp]
lemma CenteredQuadraticPotential.regularize_V {n : ℕ} (P : CenteredQuadraticPotential n)
    (ε : ℝ) :
    (P.regularize ε).V = P.V + ε • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by rfl

lemma CenteredQuadraticPotential.regularize_eval_def {n : ℕ} (P : CenteredQuadraticPotential n)
    (ε : ℝ) :
    (P.regularize ε).eval = fun z ↦
      P.V₀ + dotProduct (z - P.d)
        ((P.V + ε • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) *ᵥ (z - P.d)) := by
  rw [CenteredQuadraticPotential.eval_def]
  rfl

lemma CenteredQuadraticPotential.regularize_eval_apply {n : ℕ} (P : CenteredQuadraticPotential n)
    (ε : ℝ) (z : PhaseSpace n) :
    (P.regularize ε).eval z =
      P.V₀ + dotProduct (z - P.d)
        ((P.V + ε • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) *ᵥ (z - P.d)) := by
  rw [CenteredQuadraticPotential.eval_apply]
  rfl

/-- Adding `ε • 1` (`0 < ε`) to a positive-semidefinite matrix yields a positive-definite
matrix. -/
theorem posDef_add_smul_one_of_posSemidef {m : Type*} [DecidableEq m]
    {V : Matrix m m ℝ} (hV : V.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (V + ε • (1 : Matrix m m ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hV (Matrix.PosDef.one.smul hε)

private lemma trace_mul_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  have hS : CFC.sqrt B * (CFC.sqrt B)ᵀ = B := hB.sqrt_mul_transpose_sqrt
  have hpsd : ((CFC.sqrt B)ᴴ * A * CFC.sqrt B).PosSemidef :=
    hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  have htr : (A * B).trace = ((CFC.sqrt B)ᴴ * A * CFC.sqrt B).trace := by
    calc (A * B).trace
        = (A * (CFC.sqrt B * (CFC.sqrt B)ᵀ)).trace := by rw [hS]
      _ = ((A * CFC.sqrt B) * (CFC.sqrt B)ᵀ).trace := by rw [Matrix.mul_assoc]
      _ = ((CFC.sqrt B)ᵀ * (A * CFC.sqrt B)).trace := Matrix.trace_mul_comm _ _
      _ = ((CFC.sqrt B)ᴴ * A * CFC.sqrt B).trace := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [htr]
  exact hpsd.trace_nonneg

private lemma posSemidef_mul_mul_transpose {m : Type*} [Fintype m]
    {V : Matrix m m ℝ} (hV : V.PosSemidef) (X : Matrix m m ℝ) :
    (X * V * Xᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hV.mul_mul_conjTranspose_same X

private lemma ciInf_const_add {ι : Type*} [Nonempty ι] (c : ℝ) {g : ι → ℝ}
    (hg : BddBelow (Set.range g)) :
    (⨅ i : ι, (c + g i)) = c + ⨅ i : ι, g i := by
  have hcg : BddBelow (Set.range fun i : ι ↦ c + g i) := by
    obtain ⟨m, hm⟩ := hg
    exact ⟨c + m, by rintro _ ⟨i, rfl⟩; linarith [hm ⟨i, rfl⟩]⟩
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ i, g i) hδ)
    exact (ciInf_le hcg i₀).trans_lt (by linarith)
  · exact le_ciInf fun i ↦ by linarith [ciInf_le hg i]

/-- The covariance matrix of a nonnegative distribution with integrable centered second moments is
positive semidefinite. -/
theorem posSemidef_covarianceMatrix {n : ℕ} {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z)
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    (covarianceMatrix f₀).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ξ ↦ ?_⟩
  · simpa only [isHermitian_iff_isSymm] using isSymm_covarianceMatrix f₀
  · rw [star_trivial, dotProduct_covarianceMatrix_mulVec hint]
    exact integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hf_nonneg _)

/-- Optimal translation minimization for a positive-semidefinite centered potential `P.V`,
extending `iInf_translate_distributionEnergy` without requiring `P.V` to be invertible. -/
theorem iInf_translate_distributionEnergy_of_posSemidef {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosSemidef) (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ)
    {f₀ : PhaseSpace n → ℝ}
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    (⨅ b : PhaseSpace n,
      distributionEnergy P.eval
        (linearTransformDist (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) b f₀)) =
      P.V₀ * particleNumber f₀ +
        (P.V * (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * covarianceMatrix f₀ *
          (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ).trace := by
  let Amat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  change (⨅ b : PhaseSpace n, distributionEnergy P.eval (linearTransformDist Amat b f₀)) =
    P.V₀ * particleNumber f₀ + (P.V * Amat * covarianceMatrix f₀ * Amatᵀ).trace
  have hdetA : |Amat.det| = 1 := by simp [Amat, A.2]
  have huA : IsUnit Amat.det := by simp [Amat, A.2]
  have hinv : ∀ w : PhaseSpace n, Amat⁻¹ *ᵥ (Amat *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, one_mulVec]
  have hmp_shift : MeasurePreserving (fun u : PhaseSpace n ↦ u + centerOfMass f₀)
      (volume : Measure (PhaseSpace n)) (volume : Measure (PhaseSpace n)) :=
    measurePreserving_add_right (volume : Measure (PhaseSpace n)) (centerOfMass f₀)
  have hf_shift : Integrable (fun u : PhaseSpace n ↦ f₀ (u + centerOfMass f₀)) :=
    (hmp_shift.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hlin_shift : ∀ j : Fin n ⊕ Fin n,
      Integrable (fun u : PhaseSpace n ↦ u j * f₀ (u + centerOfMass f₀)) := fun j ↦ by
    have h1 : Integrable (fun u : PhaseSpace n ↦
        (u j + centerOfMass f₀ j) * f₀ (u + centerOfMass f₀)) :=
      (hmp_shift.integrable_comp (hzm j).aestronglyMeasurable).mpr (hzm j)
    have hsub : (fun u : PhaseSpace n ↦ u j * f₀ (u + centerOfMass f₀)) =
        fun u ↦ (u j + centerOfMass f₀ j) * f₀ (u + centerOfMass f₀) -
          centerOfMass f₀ j * f₀ (u + centerOfMass f₀) := by ext u; ring
    rw [hsub]
    exact h1.sub (hf_shift.const_mul _)
  have hsymmV : ∀ u w : PhaseSpace n, dotProduct u (P.V *ᵥ w) = dotProduct w (P.V *ᵥ u) := by
    intro u w
    rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose, P.V_symm.eq]
  have h_eval (b : PhaseSpace n) :
      let q : PhaseSpace n := Amat *ᵥ (centerOfMass f₀ - (Amat⁻¹ *ᵥ P.d + b))
      distributionEnergy P.eval (linearTransformDist Amat b f₀) =
        P.V₀ * particleNumber f₀ +
          (P.V * Amat * covarianceMatrix f₀ * Amatᵀ).trace +
          particleNumber f₀ * dotProduct q (P.V *ᵥ q) := by
    intro q
    let s : PhaseSpace n := centerOfMass f₀ - (Amat⁻¹ *ᵥ P.d + b)
    rw [distributionEnergy_def]
    simp only [CenteredQuadraticPotential.eval_apply, linearTransformDist_apply]
    have hs1 : (∫ z : PhaseSpace n, (P.V₀ + dotProduct (z - P.d) (P.V *ᵥ (z - P.d))) *
        f₀ (Amat⁻¹ *ᵥ z + b)) =
        ∫ z : PhaseSpace n, (P.V₀ + dotProduct z (P.V *ᵥ z)) *
          f₀ (Amat⁻¹ *ᵥ z + (Amat⁻¹ *ᵥ P.d + b)) := by
      rw [← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
        (fun z ↦ (P.V₀ + dotProduct (z - P.d) (P.V *ᵥ (z - P.d))) *
          f₀ (Amat⁻¹ *ᵥ z + b)) P.d]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [add_sub_cancel_right, mulVec_add, add_assoc]
    have hs2 : (∫ z : PhaseSpace n, (P.V₀ + dotProduct z (P.V *ᵥ z)) *
        f₀ (Amat⁻¹ *ᵥ z + (Amat⁻¹ *ᵥ P.d + b))) =
        ∫ w : PhaseSpace n,
          (P.V₀ + dotProduct (Amat *ᵥ w) (P.V *ᵥ (Amat *ᵥ w))) *
            f₀ (w + (Amat⁻¹ *ᵥ P.d + b)) := by
      rw [← integral_comp_mulVec_of_abs_det_eq_one hdetA
        (fun z ↦ (P.V₀ + dotProduct z (P.V *ᵥ z)) *
          f₀ (Amat⁻¹ *ᵥ z + (Amat⁻¹ *ᵥ P.d + b)))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [hinv w])
    have hs3 : (∫ w : PhaseSpace n,
        (P.V₀ + dotProduct (Amat *ᵥ w) (P.V *ᵥ (Amat *ᵥ w))) *
          f₀ (w + (Amat⁻¹ *ᵥ P.d + b))) =
        ∫ u : PhaseSpace n,
          (P.V₀ + dotProduct (Amat *ᵥ u + q) (P.V *ᵥ (Amat *ᵥ u + q))) *
            f₀ (u + centerOfMass f₀) := by
      rw [← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
        (fun w ↦ (P.V₀ + dotProduct (Amat *ᵥ w) (P.V *ᵥ (Amat *ᵥ w))) *
          f₀ (w + (Amat⁻¹ *ᵥ P.d + b))) s]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [q, s]
      have ha : u + (centerOfMass f₀ - (Amat⁻¹ *ᵥ P.d + b)) +
          (Amat⁻¹ *ᵥ P.d + b) = u + centerOfMass f₀ := by abel
      rw [mulVec_add, ha]
    rw [hs1, hs2, hs3]
    let M : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ := fun k l ↦ (Amatᵀ * P.V * Amat) k l
    let v : PhaseSpace n := Amatᵀ *ᵥ (P.V *ᵥ q)
    have hexp : (fun u : PhaseSpace n ↦
        (P.V₀ + dotProduct (Amat *ᵥ u + q) (P.V *ᵥ (Amat *ᵥ u + q))) *
          f₀ (u + centerOfMass f₀)) =
        fun u ↦ ((P.V₀ + dotProduct q (P.V *ᵥ q)) * f₀ (u + centerOfMass f₀) +
          ∑ k, ∑ l, M k l * (u k * u l * f₀ (u + centerOfMass f₀))) +
          ∑ j, (2 * v j) * (u j * f₀ (u + centerOfMass f₀)) := by
      ext u
      have hq1 : dotProduct (Amat *ᵥ u) (P.V *ᵥ (Amat *ᵥ u)) =
          ∑ k, ∑ l, M k l * (u k * u l) := by
        have h1 : dotProduct (Amat *ᵥ u) (P.V *ᵥ (Amat *ᵥ u)) =
            dotProduct u ((Amatᵀ * P.V * Amat) *ᵥ u) := by
          rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
            Matrix.mul_assoc]
        rw [h1]
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [M]
        ring
      have hq2 : dotProduct q (P.V *ᵥ (Amat *ᵥ u)) = ∑ j, v j * u j := by
        dsimp only [v]
        rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_mul,
          P.V_symm.eq, ← mulVec_mulVec]
        rfl
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hsymmV (Amat *ᵥ u) q, hq1, hq2]
      have hsum_q : (∑ k, ∑ l, M k l * (u k * u l)) * f₀ (u + centerOfMass f₀) =
          ∑ k, ∑ l, M k l * (u k * u l * f₀ (u + centerOfMass f₀)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hsum_l2 : (∑ j, (2 * v j) * (u j * f₀ (u + centerOfMass f₀))) =
          2 * ((∑ j, v j * u j) * f₀ (u + centerOfMass f₀)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_l2]
      linarith [hsum_q]
    have hint_c : Integrable (fun u : PhaseSpace n ↦
        (P.V₀ + dotProduct q (P.V *ᵥ q)) * f₀ (u + centerOfMass f₀)) :=
      hf_shift.const_mul _
    have hint_q : Integrable (fun u : PhaseSpace n ↦
        ∑ k, ∑ l, M k l * (u k * u l * f₀ (u + centerOfMass f₀))) :=
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hint k l).const_mul (M k l)
    have hint_cq : Integrable (fun u : PhaseSpace n ↦
        (P.V₀ + dotProduct q (P.V *ᵥ q)) * f₀ (u + centerOfMass f₀) +
          ∑ k, ∑ l, M k l * (u k * u l * f₀ (u + centerOfMass f₀))) :=
      hint_c.add hint_q
    have hint_l : Integrable (fun u : PhaseSpace n ↦
        ∑ j, (2 * v j) * (u j * f₀ (u + centerOfMass f₀))) :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hlin_shift j).const_mul _
    rw [hexp, integral_add hint_cq hint_l, integral_add hint_c hint_q,
      integral_const_mul,
      MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
        f₀ (centerOfMass f₀),
      ← particleNumber_def,
      integral_finsetSum Finset.univ (fun j _ ↦ (hlin_shift j).const_mul _)]
    have hl0 : (∑ j, ∫ u : PhaseSpace n, (2 * v j) * (u j * f₀ (u + centerOfMass f₀))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, integral_coord_mul_centered_eq_zero hN.ne' hf hzm j, mul_zero]
    rw [hl0, add_zero]
    have htr : (∫ u : PhaseSpace n, ∑ k, ∑ l, M k l * (u k * u l * f₀ (u + centerOfMass f₀))) =
        (P.V * Amat * covarianceMatrix f₀ * Amatᵀ).trace := by
      have hq := integral_quadForm_comp_eq_trace P.V A hint
      have hcov : (∫ z, dotProduct z (P.V *ᵥ z) *
          f₀ (Amat⁻¹ *ᵥ z + centerOfMass f₀)) =
          ∫ u : PhaseSpace n, ∑ k, ∑ l, M k l * (u k * u l * f₀ (u + centerOfMass f₀)) := by
        rw [← integral_comp_mulVec_of_abs_det_eq_one hdetA
          (fun z ↦ dotProduct z (P.V *ᵥ z) * f₀ (Amat⁻¹ *ᵥ z + centerOfMass f₀))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [hinv u]
        have h1 : dotProduct (Amat *ᵥ u) (P.V *ᵥ (Amat *ᵥ u)) =
            dotProduct u ((Amatᵀ * P.V * Amat) *ᵥ u) := by
          rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
            Matrix.mul_assoc]
        rw [h1]
        simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [M]
        ring
      dsimp only [Amat] at hcov ⊢
      rw [← hcov]
      exact hq
    rw [htr]
    ring
  have hnonneg_q : ∀ w : PhaseSpace n, 0 ≤ particleNumber f₀ * dotProduct w (P.V *ᵥ w) :=
    fun w ↦ mul_nonneg hN.le
      (by simpa only [star_trivial, RCLike.re_to_real] using hV.re_dotProduct_nonneg w)
  apply le_antisymm
  · refine ciInf_le_of_le ?_ (centerOfMass f₀ - Amat⁻¹ *ᵥ P.d) ?_
    · refine ⟨P.V₀ * particleNumber f₀ +
        (P.V * Amat * covarianceMatrix f₀ * Amatᵀ).trace, ?_⟩
      rintro _ ⟨b, rfl⟩
      dsimp only
      rw [h_eval b]
      linarith [hnonneg_q (Amat *ᵥ (centerOfMass f₀ - (Amat⁻¹ *ᵥ P.d + b)))]
    · rw [h_eval (centerOfMass f₀ - Amat⁻¹ *ᵥ P.d)]
      have hq0 : centerOfMass f₀ -
          (Amat⁻¹ *ᵥ P.d + (centerOfMass f₀ - Amat⁻¹ *ᵥ P.d)) = 0 := by abel
      rw [hq0, mulVec_zero, mulVec_zero, dotProduct_zero, mul_zero, add_zero]
  · refine le_ciInf fun b ↦ ?_
    rw [h_eval b]
    linarith [hnonneg_q (Amat *ᵥ (centerOfMass f₀ - (Amat⁻¹ *ᵥ P.d + b)))]

/-- Equivalence between `⨅ A ∈ Sp(2n), tr(V A H Aᵀ)` and `⨅ X ∈ Sp(2n), tr(X V Xᵀ H)` via matrix
transposition `X = Aᵀ`. -/
theorem iInf_symplecticGroup_trace_eq_transpose_form {n : ℕ}
    (V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (⨅ A : Matrix.symplecticGroup (Fin n) ℝ, (V * A.1 * H * A.1ᵀ).trace) =
      ⨅ X : Matrix.symplecticGroup (Fin n) ℝ, (X.1 * V * X.1ᵀ * H).trace := by
  let e : Matrix.symplecticGroup (Fin n) ℝ ≃ Matrix.symplecticGroup (Fin n) ℝ :=
    { toFun := fun A ↦ ⟨A.1ᵀ, SymplecticGroup.transpose_mem A.2⟩
      invFun := fun X ↦ ⟨X.1ᵀ, SymplecticGroup.transpose_mem X.2⟩
      left_inv := fun A ↦ Subtype.ext (transpose_transpose _)
      right_inv := fun X ↦ Subtype.ext (transpose_transpose _) }
  refine (e.iInf_congr fun A ↦ ?_).symm
  have he : (e A).1 = A.1ᵀ := rfl
  rw [he, transpose_transpose, Matrix.trace_mul_comm (V * A.1ᵀ * H) A.1]
  simp only [Matrix.mul_assoc]

/-- Equivalence between `⨅ A ∈ SL(2n), tr(V A H Aᵀ)` and `⨅ X ∈ SL(2n), tr(X V Xᵀ H)` via matrix
transposition `X = Aᵀ`. -/
theorem iInf_specialLinearGroup_trace_eq_transpose_form {n : ℕ}
    (V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (⨅ A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ, (V * A.1 * H * A.1ᵀ).trace) =
      ⨅ X : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ, (X.1 * V * X.1ᵀ * H).trace := by
  let e : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ ≃
      Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ :=
    { toFun := fun A ↦ ⟨A.1ᵀ, by rw [det_transpose]; exact A.2⟩
      invFun := fun X ↦ ⟨X.1ᵀ, by rw [det_transpose]; exact X.2⟩
      left_inv := fun A ↦ Subtype.ext (transpose_transpose _)
      right_inv := fun X ↦ Subtype.ext (transpose_transpose _) }
  refine (e.iInf_congr fun A ↦ ?_).symm
  have he : (e A).1 = A.1ᵀ := rfl
  rw [he, transpose_transpose, Matrix.trace_mul_comm (V * A.1ᵀ * H) A.1]
  simp only [Matrix.mul_assoc]

/-- Trace formula `E_{Sp(2n)} = N V₀ + inf_{X ∈ Sp(2n)} tr(X V Xᵀ H)` for a positive-semidefinite
centered quadratic potential. -/
theorem linearGromovEnergy_eq_of_posSemidef {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosSemidef) {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGromovEnergy P.eval f₀ =
      particleNumber f₀ * P.V₀ +
        ⨅ X : Matrix.symplecticGroup (Fin n) ℝ, (X.1 * P.V * X.1ᵀ * covarianceMatrix f₀).trace := by
  have hH : (covarianceMatrix f₀).PosSemidef := posSemidef_covarianceMatrix hf_nonneg hint
  have hbdd : BddBelow (Set.range fun A : Matrix.symplecticGroup (Fin n) ℝ ↦
      (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨A, rfl⟩
    simpa only [Matrix.mul_assoc] using
      trace_mul_nonneg_of_posSemidef hV (posSemidef_mul_mul_transpose hH A.1)
  rw [linearGromovEnergy_def]
  have hstep : ∀ A : Matrix.symplecticGroup (Fin n) ℝ,
      (⨅ b : PhaseSpace n,
        distributionEnergy P.eval (linearTransformDist (A : Matrix _ _ ℝ) b f₀)) =
        P.V₀ * particleNumber f₀ + (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace := fun A ↦ by
    simpa only [coe_symplecticToSL] using
      iInf_translate_distributionEnergy_of_posSemidef P hV (symplecticToSL A) hN hf hzm hint
  rw [iInf_congr hstep, ciInf_const_add _ hbdd, iInf_symplecticGroup_trace_eq_transpose_form]
  ring

/-- Trace formula `E_{SL(2n)} = N V₀ + inf_{X ∈ SL(2n)} tr(X V Xᵀ H)` for a positive-semidefinite
centered quadratic potential. -/
theorem linearGardnerEnergy_eq_of_posSemidef {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosSemidef) {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGardnerEnergy P.eval f₀ =
      particleNumber f₀ * P.V₀ +
        ⨅ X : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ,
          (X.1 * P.V * X.1ᵀ * covarianceMatrix f₀).trace := by
  have hH : (covarianceMatrix f₀).PosSemidef := posSemidef_covarianceMatrix hf_nonneg hint
  have hbdd : BddBelow (Set.range fun A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ ↦
      (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨A, rfl⟩
    simpa only [Matrix.mul_assoc] using
      trace_mul_nonneg_of_posSemidef hV (posSemidef_mul_mul_transpose hH A.1)
  rw [linearGardnerEnergy_def]
  have hstep : ∀ A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ,
      (⨅ b : PhaseSpace n,
        distributionEnergy P.eval (linearTransformDist (A : Matrix _ _ ℝ) b f₀)) =
        P.V₀ * particleNumber f₀ + (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace := fun A ↦
    iInf_translate_distributionEnergy_of_posSemidef P hV A hN hf hzm hint
  rw [iInf_congr hstep, ciInf_const_add _ hbdd, iInf_specialLinearGroup_trace_eq_transpose_form]
  ring

/-- Monotonicity of `ε ↦ ⨅ i, tr(X_i (V + ε I) X_iᵀ H)` on `[0, ∞)` for positive-semidefinite
`V` and `H`. -/
theorem monotoneOn_iInf_trace_add_smul_one {ι m : Type*} [Nonempty ι] [Fintype m] [DecidableEq m]
    (X : ι → Matrix m m ℝ) {V H : Matrix m m ℝ}
    (hV : V.PosSemidef) (hH : H.PosSemidef) :
    MonotoneOn (fun ε : ℝ ↦ ⨅ i : ι, (X i * (V + ε • (1 : Matrix m m ℝ)) * (X i)ᵀ * H).trace)
      (Set.Ici 0) := by
  intro ε₁ hε₁ ε₂ _ hle
  have hbdd₁ : BddBelow (Set.range fun i : ι ↦
      (X i * (V + ε₁ • (1 : Matrix m m ℝ)) * (X i)ᵀ * H).trace) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hV₁ : (V + ε₁ • (1 : Matrix m m ℝ)).PosSemidef :=
      hV.add (Matrix.PosSemidef.one.smul hε₁)
    exact trace_mul_nonneg_of_posSemidef (posSemidef_mul_mul_transpose hV₁ (X i)) hH
  refine le_ciInf fun i ↦ (ciInf_le hbdd₁ i).trans ?_
  have hexp : (X i * (V + ε₂ • (1 : Matrix m m ℝ)) * (X i)ᵀ * H).trace -
      (X i * (V + ε₁ • (1 : Matrix m m ℝ)) * (X i)ᵀ * H).trace =
      (ε₂ - ε₁) * (X i * (X i)ᵀ * H).trace := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  have hXX : (X i * (X i)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (X i)
  have hdiff : 0 ≤ (ε₂ - ε₁) * (X i * (X i)ᵀ * H).trace :=
    mul_nonneg (sub_nonneg.mpr hle) (trace_mul_nonneg_of_posSemidef hXX hH)
  linarith

/-- General right-continuity limit swap `lim_{ε → 0⁺} ⨅ i, tr(X_i (V + ε I) X_iᵀ H) =
⨅ i, tr(X_i V X_iᵀ H)` for any nonempty matrix family `X` and positive-semidefinite `V` and `H`. -/
theorem tendsto_iInf_trace_add_smul_one {ι m : Type*} [Nonempty ι] [Fintype m] [DecidableEq m]
    (X : ι → Matrix m m ℝ) {V H : Matrix m m ℝ}
    (hV : V.PosSemidef) (hH : H.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ ⨅ i : ι, (X i * (V + ε • (1 : Matrix m m ℝ)) * (X i)ᵀ * H).trace)
      (𝓝[>] 0) (𝓝 (⨅ i : ι, (X i * V * (X i)ᵀ * H).trace)) := by
  let E : ℝ → ℝ := fun ε ↦ ⨅ i : ι, (X i * (V + ε • (1 : Matrix m m ℝ)) * (X i)ᵀ * H).trace
  have hE0 : E 0 = ⨅ i : ι, (X i * V * (X i)ᵀ * H).trace := by
    dsimp [E]
    simp only [zero_smul, add_zero]
  rw [← hE0, Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (E 0) (half_pos hδ))
  let T₀ : ℝ := (X i₀ * (X i₀)ᵀ * H).trace
  have hT₀_nonneg : 0 ≤ T₀ := by
    have hXX : (X i₀ * (X i₀)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (X i₀)
    exact trace_mul_nonneg_of_posSemidef hXX hH
  refine ⟨δ / (2 * (T₀ + 1)), div_pos hδ (mul_pos two_pos (by linarith)), ?_⟩
  intro ε hε_pos hε_dist
  rw [Set.mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  have hmono : E 0 ≤ E ε :=
    monotoneOn_iInf_trace_add_smul_one X hV hH le_rfl hε_pos.le hε_pos.le
  have hbdd_ε : BddBelow (Set.range fun i : ι ↦
      (X i * (V + ε • (1 : Matrix m m ℝ)) * (X i)ᵀ * H).trace) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hVε : (V + ε • (1 : Matrix m m ℝ)).PosSemidef :=
      hV.add (Matrix.PosSemidef.one.smul hε_pos.le)
    exact trace_mul_nonneg_of_posSemidef (posSemidef_mul_mul_transpose hVε (X i)) hH
  have hle_i₀ : E ε ≤ (X i₀ * V * (X i₀)ᵀ * H).trace + ε * T₀ := by
    refine (ciInf_le hbdd_ε i₀).trans_eq ?_
    dsimp [T₀]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hεT₀ : ε * T₀ < δ / 2 := by
    have hp : 0 < T₀ + 1 := by linarith
    have h1 : ε * T₀ ≤ ε * (T₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    have h2 : ε * (T₀ + 1) < δ / 2 := by
      calc ε * (T₀ + 1) < δ / (2 * (T₀ + 1)) * (T₀ + 1) := mul_lt_mul_of_pos_right hε_dist hp
        _ = δ / 2 := by field_simp
    exact h1.trans_lt h2
  have hi₀' : (X i₀ * V * (X i₀)ᵀ * H).trace < E 0 + δ / 2 := by
    simpa only [zero_smul, add_zero] using hi₀
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)]
  linarith

/-- Symplectic trace limit interchange `lim_{ε → 0⁺} inf_{X ∈ Sp(2n)} tr(X (V + ε I) Xᵀ H) =
inf_{X ∈ Sp(2n)} tr(X V Xᵀ H)` for positive-semidefinite `V` and `H`. -/
theorem tendsto_iInf_symplecticGroup_trace_add_smul_one {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hV : V.PosSemidef) (hH : H.PosSemidef) :
    Tendsto
      (fun ε : ℝ ↦ ⨅ X : Matrix.symplecticGroup (Fin n) ℝ, (X.1 * (V + ε • 1) * X.1ᵀ * H).trace)
      (𝓝[>] 0)
      (𝓝 (⨅ X : Matrix.symplecticGroup (Fin n) ℝ, (X.1 * V * X.1ᵀ * H).trace)) :=
  tendsto_iInf_trace_add_smul_one (fun X : Matrix.symplecticGroup (Fin n) ℝ ↦ X.1) hV hH

/-- Special-linear trace limit interchange `lim_{ε → 0⁺} inf_{X ∈ SL(2n)} tr(X (V + ε I) Xᵀ H) =
inf_{X ∈ SL(2n)} tr(X V Xᵀ H)` for positive-semidefinite `V` and `H`. -/
theorem tendsto_iInf_specialLinearGroup_trace_add_smul_one {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hV : V.PosSemidef) (hH : H.PosSemidef) :
    Tendsto
      (fun ε : ℝ ↦
        ⨅ X : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ, (X.1 * (V + ε • 1) * X.1ᵀ * H).trace)
      (𝓝[>] 0)
      (𝓝 (⨅ X : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ, (X.1 * V * X.1ᵀ * H).trace)) :=
  tendsto_iInf_trace_add_smul_one
    (fun X : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ ↦ X.1) hV hH

/-- Limit formula `lim_{ε → 0⁺} E_{Sp(2n)}(V + ε I) = E_{Sp(2n)}(V)` for a degenerate
positive-semidefinite centered quadratic potential. -/
theorem tendsto_linearGromovEnergy_regularize {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosSemidef) {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    Tendsto (fun ε : ℝ ↦ linearGromovEnergy (P.regularize ε).eval f₀)
      (𝓝[>] 0) (𝓝 (linearGromovEnergy P.eval f₀)) := by
  have hH : (covarianceMatrix f₀).PosSemidef := posSemidef_covarianceMatrix hf_nonneg hint
  rw [linearGromovEnergy_eq_of_posSemidef P hV hf_nonneg hN hf hzm hint]
  have hlim :=
    (tendsto_const_nhds (x := particleNumber f₀ * P.V₀)).add
      (tendsto_iInf_symplecticGroup_trace_add_smul_one hV hH)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  rw [Set.mem_Ioi] at hε
  have hVε : (P.regularize ε).V.PosSemidef :=
    (posDef_add_smul_one_of_posSemidef hV hε).posSemidef
  exact (linearGromovEnergy_eq_of_posSemidef (P.regularize ε) hVε hf_nonneg hN hf hzm hint).symm

/-- Limit formula `lim_{ε → 0⁺} E_{SL(2n)}(V + ε I) = E_{SL(2n)}(V)` for a degenerate
positive-semidefinite centered quadratic potential. -/
theorem tendsto_linearGardnerEnergy_regularize {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosSemidef) {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    Tendsto (fun ε : ℝ ↦ linearGardnerEnergy (P.regularize ε).eval f₀)
      (𝓝[>] 0) (𝓝 (linearGardnerEnergy P.eval f₀)) := by
  have hH : (covarianceMatrix f₀).PosSemidef := posSemidef_covarianceMatrix hf_nonneg hint
  rw [linearGardnerEnergy_eq_of_posSemidef P hV hf_nonneg hN hf hzm hint]
  have hlim :=
    (tendsto_const_nhds (x := particleNumber f₀ * P.V₀)).add
      (tendsto_iInf_specialLinearGroup_trace_add_smul_one hV hH)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  rw [Set.mem_Ioi] at hε
  have hVε : (P.regularize ε).V.PosSemidef :=
    (posDef_add_smul_one_of_posSemidef hV hε).posSemidef
  exact (linearGardnerEnergy_eq_of_posSemidef (P.regularize ε) hVε hf_nonneg hN hf hzm hint).symm

end Papers.arxiv_2503_07965
