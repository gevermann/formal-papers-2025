module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01757.EstimatorDesign

import PaperLib.Analysis.Matrix.SchurLoewner
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Schur-Complement LMI and Cone-Complementarity Analysis

This module formalizes the Schur-complement LMI reformulation and cone-complementarity
alternating minimization analysis from Section 3.1 of `arXiv:2505.01757v1`. The Algorithm 1
convergence refutation (`algorithmOne_convergence_counterexample`) lives in
`Papers.arxiv_2505_01757.AlgorithmOneRefutation` (`AlgorithmOneRefutation.lean`).

## Source correspondence

Correspondence with `link-rev3.tex` (`arXiv:2505.01757v1`):

* Equations (10)–(12) (`eq_lmi0`, `eq_lmi1`, `link-rev3.tex:281-294`): equivalence of
  discrete Lyapunov stability `(steinLinearMap Â Q).PosDef`, the block LMI
  `(fromBlocks Q (Âᵀ * Q) (Q * Â) Q).PosDef`, and the linearized LMI
  `(fromBlocks Q Âᵀ Â R).PosDef` with `Q = R⁻¹` (`lmi_eq_eleven_iff_steinPosDef`,
  `isSchurStable_of_lmi_eq_eleven`, `isSchurStable_iff_exists_lmi_eq_eleven`,
  `eq_ten_literal_typo_counterexample`, `lmi_eq_twelve_iff_steinPosDef`,
  `isSchurStable_of_lmi_eq_twelve`, `isSchurStable_iff_exists_lmi_eq_twelve`).
* Equation (13) (`link-rev3.tex:295-299`): cone-complementarity constraint
  `(fromBlocks Q 1 1 R).PosSemidef`, trace lower bound `Fintype.card N ≤ (Q * R).trace`, and
  exact inverse characterization `Q = R⁻¹` at equality
  (`coneComplementarity_lmi_iff_posSemidef_sub_inv`,
  `posSemidef_sub_inv_of_coneComplementarity_lmi`, `card_le_trace_mul_of_coneComplementarity_lmi`,
  `trace_mul_eq_card_of_eq_inv`, `eq_inv_of_coneComplementarity_lmi_of_trace_eq_card`,
  `trace_mul_eq_card_iff_eq_inv`).
* Equation (14) (`eq_LMI2`, `link-rev3.tex:301-309`): strict `PosDef` feasibility obstruction
  (`eq_fourteen_strict_lmi_infeasible_at_inv`, `eq_fourteen_strict_lmi_one_not_posDef`),
  repaired feasibility predicate `EqFourteenFeasible` (`eqFourteenFeasible_def`,
  `eqFourteenFeasible_iff`), trace lower bound `eqFourteenFeasible_trace_ge`, and Schur stability
  at exact trace equality `isSchurStable_of_eqFourteenFeasible_trace_eq`.
* Algorithm 1 (`alg_1`, `link-rev3.tex:311-323`): linearized objective `linearizedConeObjective`
  (`linearizedConeObjective_def`, `linearizedConeObjective_self`,
  `linearizedConeObjective_le_trace_of_isMinOn`), one-step minimization `IsAlgorithmOneStep`
  (`isAlgorithmOneStep_def`, `isAlgorithmOneStep_iff`), objective monotonicity
  `algorithmOne_step_monotone`, universal lower bound `algorithmOne_objective_lower_bound`, and
  non-vacuity witness `algorithmOne_step_nonvacuous`.

## Source notes

* Equation (10) (`link-rev3.tex:281-283`): writes `Q - Â Q Â ≻ 0` omitting the left
  transpose `Âᵀ`. Witnessed in `eq_ten_literal_typo_counterexample` (both non-symmetry on a
  Schur-stable pair and positive definiteness on an unstable non-symmetric transition matrix) and
  repaired using `steinLinearMap` (`Q - Âᵀ * Q * Â`).
* Equation (13) vs. Equation (14) (`eq_LMI2`, `link-rev3.tex:297, 306`): line 297 constrains
  `fromBlocks Q 1 1 R` to be positive semidefinite, whereas line 306 writes strict positive
  definiteness. At the target solution `Q = R⁻¹`, the Schur complement `Q - R⁻¹` vanishes, so strict
  positive definiteness is infeasible (`eq_fourteen_strict_lmi_infeasible_at_inv`). Repaired via
  `.PosSemidef` in `EqFourteenFeasible`.
* Algorithm 1 (`alg_1`, `link-rev3.tex:311-323`): alternating minimization need not converge to a
  stabilizing block-diagonal gain `K = blockdiag[K_i]` even when `(W ⊗ₖ A, D_C)` is Kalman
  observable and strictly feasible initialization exists (proven in
  `Papers.arxiv_2505_01757.AlgorithmOneRefutation.algorithmOne_convergence_counterexample`).
-/

public section

namespace Papers.arxiv_2505_01757

open Matrix
open scoped Kronecker
open scoped Topology

section EqTenToTwelve

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
/-- Equivalence between the block LMI `(fromBlocks Q (Âᵀ * Q) (Q * Â) Q).PosDef` (Equation (11))
and the Stein discrete Lyapunov condition `(steinLinearMap Â Q).PosDef` when `Q.PosDef`. -/
theorem lmi_eq_eleven_iff_steinPosDef {Â Q : Matrix N N ℝ} (hQ : Q.PosDef) :
    (fromBlocks Q (Âᵀ * Q) (Q * Â) Q).PosDef ↔ (steinLinearMap Â Q).PosDef := by
  classical
  have hB : (Âᵀ * Q)ᴴ = Q * Â := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQ.isHermitian.isSymm.eq]
  have hfb : fromBlocks Q (Âᵀ * Q) (Q * Â) Q = fromBlocks Q (Âᵀ * Q) (Âᵀ * Q)ᴴ Q := by
    rw [hB]
  have hS : Matrix.schurComplement Q (Âᵀ * Q) Q = steinLinearMap Â Q := by
    rw [Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQ.isHermitian.isSymm.eq, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Q⁻¹ (Q * Â), Matrix.mul_nonsing_inv Q hQ.det_pos.ne'.isUnit,
      Matrix.one_mul, ← Matrix.mul_assoc, steinLinearMap_apply]
  rw [hfb, Matrix.fromBlocks_posDef_iff_posDef_schurComplement, hS]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQ, h⟩⟩

/-- Any positive definite `Q` satisfying the Equation (11) block LMI certifies Schur stability of
`Â`. -/
theorem isSchurStable_of_lmi_eq_eleven {Â Q : Matrix N N ℝ} (hQ : Q.PosDef)
    (hlmi : (fromBlocks Q (Âᵀ * Q) (Q * Â) Q).PosDef) : Â.IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨Q, steinLinearMap Â Q, hQ, (lmi_eq_eleven_iff_steinPosDef hQ).mp hlmi, rfl⟩

/-- `Â` is Schur stable if and only if there exists `Q : Matrix N N ℝ` satisfying `Q.PosDef` and
`(fromBlocks Q (Âᵀ * Q) (Q * Â) Q).PosDef`. -/
theorem isSchurStable_iff_exists_lmi_eq_eleven {Â : Matrix N N ℝ} :
    Â.IsSchurStable ↔
      ∃ Q : Matrix N N ℝ, Q.PosDef ∧ (fromBlocks Q (Âᵀ * Q) (Q * Â) Q).PosDef := by
  refine ⟨fun hÂ ↦ ?_, fun ⟨_, hQ, hlmi⟩ ↦ isSchurStable_of_lmi_eq_eleven hQ hlmi⟩
  obtain ⟨Q, S, hQ, hS, hQS⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hÂ
  exact ⟨Q, hQ, (lmi_eq_eleven_iff_steinPosDef hQ).mpr (hQS ▸ hS)⟩

/-- Counterexample showing that the literal typo `Q - Â * Q * Â ≻ 0` in Equation (10)
(`link-rev3.tex:282`) is neither equivalent to Equation (11) / Schur stability nor even symmetric
in general:
1. For `Â₁ = !![0, 2; -2, 0]` and `Q₁ = 1`, `Q₁ - Â₁ * Q₁ * Â₁ = 5 • 1` is positive definite,
   yet `Â₁` is not Schur stable and `(fromBlocks Q₁ (Â₁ᵀ * Q₁) (Q₁ * Â₁) Q₁)` is not positive
   definite.
2. For `Â₂ = !![1 / 2, 1; 0, 0]` and `Q₂ = !![4, 0; 0, 8]`, `Â₂` is Schur stable and satisfies the
   repaired Stein LMI, yet `Q₂ - Â₂ * Q₂ * Â₂` is not even symmetric. -/
theorem eq_ten_literal_typo_counterexample :
    (∃ Â₁ Q₁ : Matrix (Fin 2) (Fin 2) ℝ,
      Q₁.PosDef ∧
      (Q₁ - Â₁ * Q₁ * Â₁).PosDef ∧
      ¬ (fromBlocks Q₁ (Â₁ᵀ * Q₁) (Q₁ * Â₁) Q₁).PosDef ∧
      ¬ Â₁.IsSchurStable) ∧
    (∃ Â₂ Q₂ : Matrix (Fin 2) (Fin 2) ℝ,
      Q₂.PosDef ∧
      (fromBlocks Q₂ (Â₂ᵀ * Q₂) (Q₂ * Â₂) Q₂).PosDef ∧
      Â₂.IsSchurStable ∧
      ¬ (Q₂ - Â₂ * Q₂ * Â₂).IsSymm) := by
  refine ⟨?_, ?_⟩
  · let Â₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; -2, 0]
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hmul : Q₁ - Â₁ * Q₁ * Â₁ = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Â₁, Q₁] <;> norm_num
    have hpos : (Q₁ - Â₁ * Q₁ * Â₁).PosDef := by
      rw [hmul]
      exact Matrix.PosDef.one.smul (by norm_num)
    have hnot_lmi : ¬ (fromBlocks Q₁ (Â₁ᵀ * Q₁) (Q₁ * Â₁) Q₁).PosDef := by
      intro hlmi
      have hstein := (lmi_eq_eleven_iff_steinPosDef Matrix.PosDef.one).mp hlmi
      have hdiag := hstein.diag_pos (i := (0 : Fin 2))
      have hval : steinLinearMap Â₁ Q₁ 0 0 = -3 := by
        simp [steinLinearMap_apply, Â₁, Q₁, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      rw [hval] at hdiag
      norm_num at hdiag
    have hnot_stab : ¬ Â₁.IsSchurStable := by
      intro hstab
      have hsq : Â₁ ^ 2 = (-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [sq]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Â₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hpow : ∀ k : ℕ, Â₁ ^ (2 * k) = ((-4 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, ih, hsq, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_succ]
      have hmul2 : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
      have hlim := (Matrix.isSchurStable_iff.mp hstab).comp hmul2
      have h00 : Filter.Tendsto (fun k : ℕ ↦ ((-4 : ℝ) ^ k)) Filter.atTop (𝓝 0) := by
        have ht := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 0) 0)
        refine ht.congr fun k ↦ ?_
        simp [hpow k]
      obtain ⟨k, hk⟩ :=
        ((tendsto_zero_iff_norm_tendsto_zero.mp h00).eventually
          (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).exists
      have hge : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
      have hnorm : ‖(-4 : ℝ) ^ k‖ = (4 : ℝ) ^ k := by
        rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg (by norm_num)]
      linarith
    exact ⟨Â₁, Q₁, Matrix.PosDef.one, hpos, hnot_lmi, hnot_stab⟩
  · let Â₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 0, 0]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 8]
    have hQ₂ : Q₂.PosDef := by
      have hdiag : Q₂ = Matrix.diagonal ![4, 8] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂]
      rw [hdiag]
      exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hstein : (steinLinearMap Â₂ Q₂).PosDef := by
      have hsymm : (steinLinearMap Â₂ Q₂).IsSymm := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [steinLinearMap_apply, Â₂, Q₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
      have hquad : x ⬝ᵥ (steinLinearMap Â₂ Q₂ *ᵥ x) =
          (x 0 - 2 * x 1) ^ 2 + 2 * (x 0) ^ 2 := by
        simp [steinLinearMap_apply, Â₂, Q₂, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two]
        ring
      simp only [star_trivial, hquad]
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [hx0, h1])
        have : 0 < (2 * x 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hx1)
        nlinarith [sq_nonneg (x 0 - 2 * x 1)]
      · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith [sq_nonneg (x 0 - 2 * x 1)]
    have hlmi : (fromBlocks Q₂ (Â₂ᵀ * Q₂) (Q₂ * Â₂) Q₂).PosDef :=
      (lmi_eq_eleven_iff_steinPosDef hQ₂).mpr hstein
    have hstab : Â₂.IsSchurStable := isSchurStable_of_lmi_eq_eleven hQ₂ hlmi
    have hnot_symm : ¬ (Q₂ - Â₂ * Q₂ * Â₂).IsSymm := by
      intro hsymm
      have heq := hsymm.apply 0 1
      simp [Q₂, Â₂] at heq
    exact ⟨Â₂, Q₂, hQ₂, hlmi, hstab, hnot_symm⟩

/-- Congruence-linearized LMI equivalence (Equation (12)): when `R.PosDef` and `Q = R⁻¹`,
`(fromBlocks Q Âᵀ Â R).PosDef ↔ (steinLinearMap Â Q).PosDef`. -/
theorem lmi_eq_twelve_iff_steinPosDef {Â Q R : Matrix N N ℝ} (hR : R.PosDef) (hQR : Q = R⁻¹) :
    (fromBlocks Q Âᵀ Â R).PosDef ↔ (steinLinearMap Â Q).PosDef := by
  have hfb : fromBlocks Q Âᵀ Â R = fromBlocks Q Âᵀ (Âᵀ)ᴴ R := by simp
  have hS : Matrix.schurComplement Q Âᵀ R = steinLinearMap Â Q := by
    rw [Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_transpose, ← hQR,
      steinLinearMap_apply]
  rw [hfb, Matrix.fromBlocks_posDef_iff_posDef_schurComplement, hS]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR, h⟩⟩

/-- Any `(Q, R)` with `R.PosDef`, `Q = R⁻¹`, and `(fromBlocks Q Âᵀ Â R).PosDef` certifies Schur
stability of `Â`. -/
theorem isSchurStable_of_lmi_eq_twelve {Â Q R : Matrix N N ℝ} (hR : R.PosDef) (hQR : Q = R⁻¹)
    (hlmi : (fromBlocks Q Âᵀ Â R).PosDef) : Â.IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨Q, steinLinearMap Â Q, hQR ▸ hR.inv, (lmi_eq_twelve_iff_steinPosDef hR hQR).mp hlmi, rfl⟩

/-- `Â` is Schur stable if and only if there exist `Q, R : Matrix N N ℝ` satisfying `Q.PosDef`,
`R.PosDef`, `Q = R⁻¹`, and `(fromBlocks Q Âᵀ Â R).PosDef`. -/
theorem isSchurStable_iff_exists_lmi_eq_twelve {Â : Matrix N N ℝ} :
    Â.IsSchurStable ↔
      ∃ Q R : Matrix N N ℝ, Q.PosDef ∧ R.PosDef ∧ Q = R⁻¹ ∧ (fromBlocks Q Âᵀ Â R).PosDef := by
  refine ⟨fun hÂ ↦ ?_, fun ⟨_, _, _, hR, hQR, hlmi⟩ ↦ isSchurStable_of_lmi_eq_twelve hR hQR hlmi⟩
  obtain ⟨Q, S, hQ, hS, hQS⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hÂ
  have hR : Q⁻¹.PosDef := hQ.inv
  have hQR : Q = (Q⁻¹)⁻¹ :=
    (Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Q hQ.det_pos.ne'.isUnit)).symm
  exact ⟨Q, Q⁻¹, hQ, hR, hQR, (lmi_eq_twelve_iff_steinPosDef hR hQR).mpr (hQS ▸ hS)⟩

end EqTenToTwelve

section EqThirteenAndFourteen

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Schur-complement equivalence for Equation (13): when `R.PosDef`,
`(fromBlocks Q 1 1 R).PosSemidef ↔ (Q - R⁻¹).PosSemidef`. -/
theorem coneComplementarity_lmi_iff_posSemidef_sub_inv {Q R : Matrix N N ℝ} (hR : R.PosDef) :
    (fromBlocks Q 1 1 R).PosSemidef ↔ (Q - R⁻¹).PosSemidef := by
  have hfb : fromBlocks Q (1 : Matrix N N ℝ) 1 R = fromBlocks Q 1 (1 : Matrix N N ℝ)ᴴ R := by simp
  rw [hfb, Matrix.fromBlocks_posSemidef_iff_posDef_schurComplement Q 1 hR,
    Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]

theorem posSemidef_sub_inv_of_coneComplementarity_lmi {Q R : Matrix N N ℝ} (hR : R.PosDef)
    (hlmi : (fromBlocks Q 1 1 R).PosSemidef) : (Q - R⁻¹).PosSemidef :=
  (coneComplementarity_lmi_iff_posSemidef_sub_inv hR).mp hlmi

/-- Helper: trace of `(M - R⁻¹) * R` equals `(M * R).trace - Fintype.card N` for invertible `R`. -/
private lemma trace_sub_inv_mul {M R : Matrix N N ℝ} (hR : R.PosDef) :
    ((M - R⁻¹) * R).trace = (M * R).trace - Fintype.card N := by
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.nonsing_inv_mul R hR.det_pos.ne'.isUnit]
  simp

omit [DecidableEq N] in
/-- Helper: if `S.PosSemidef` and `R.PosDef`, then `0 ≤ (S * R).trace`. -/
private lemma trace_posSemidef_mul_posDef_nonneg {S R : Matrix N N ℝ} (hS : S.PosSemidef)
    (hR : R.PosDef) : 0 ≤ (S * R).trace := by
  classical
  obtain ⟨C, hC⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
  have hconj : ((C : Matrix N N ℝ)ᵀ * S * (C : Matrix N N ℝ)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.conjTranspose_mul_mul_same (C : Matrix N N ℝ)
  have htr : (S * R).trace = ((C : Matrix N N ℝ)ᵀ * S * (C : Matrix N N ℝ)).trace := by
    calc (S * R).trace
        = ((S * (C : Matrix N N ℝ)) * (C : Matrix N N ℝ)ᵀ).trace := by
          rw [← hC, Matrix.mul_assoc]
      _ = ((C : Matrix N N ℝ)ᵀ * S * (C : Matrix N N ℝ)).trace := by
          rw [Matrix.trace_mul_comm (S * (C : Matrix N N ℝ)) _, Matrix.mul_assoc]
  rw [htr]
  exact hconj.trace_nonneg

/-- Cone complementarity trace lower bound (Equation (13)): whenever `R.PosDef` and
`(fromBlocks Q 1 1 R).PosSemidef`, `Fintype.card N ≤ (Q * R).trace`. -/
theorem card_le_trace_mul_of_coneComplementarity_lmi {Q R : Matrix N N ℝ} (hR : R.PosDef)
    (hlmi : (fromBlocks Q 1 1 R).PosSemidef) : (Fintype.card N : ℝ) ≤ (Q * R).trace := by
  have hnonneg : 0 ≤ ((Q - R⁻¹) * R).trace :=
    trace_posSemidef_mul_posDef_nonneg (posSemidef_sub_inv_of_coneComplementarity_lmi hR hlmi) hR
  rw [trace_sub_inv_mul hR, sub_nonneg] at hnonneg
  exact hnonneg

/-- At `Q = R⁻¹`, the cone-complementarity trace equals `Fintype.card N`. -/
theorem trace_mul_eq_card_of_eq_inv {Q R : Matrix N N ℝ} (hR : R.PosDef) (hQR : Q = R⁻¹) :
    (Q * R).trace = Fintype.card N := by
  rw [hQR, Matrix.nonsing_inv_mul R hR.det_pos.ne'.isUnit]
  simp

open scoped MatrixOrder in
/-- Exact inverse characterization: if `R.PosDef`, `(fromBlocks Q 1 1 R).PosSemidef`, and
`(Q * R).trace = Fintype.card N`, then `Q = R⁻¹`. -/
theorem eq_inv_of_coneComplementarity_lmi_of_trace_eq_card {Q R : Matrix N N ℝ} (hR : R.PosDef)
    (hlmi : (fromBlocks Q 1 1 R).PosSemidef) (htr : (Q * R).trace = Fintype.card N) :
    Q = R⁻¹ := by
  have hsub : (Q - R⁻¹).PosSemidef := posSemidef_sub_inv_of_coneComplementarity_lmi hR hlmi
  obtain ⟨C, hC⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
  let S : Matrix N N ℝ := CFC.sqrt (Q - R⁻¹)
  let M : Matrix N N ℝ := Sᵀ * (C : Matrix N N ℝ)
  have hM_tr : (M * Mᴴ).trace = 0 := by
    have hMM : M * Mᴴ = Sᵀ * R * S := by
      dsimp only [M]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (C : Matrix N N ℝ), hC,
        ← Matrix.mul_assoc]
    rw [hMM, Matrix.trace_mul_cycle Sᵀ R S]
    change ((S * Sᵀ) * R).trace = 0
    rw [hsub.sqrt_mul_transpose_sqrt, trace_sub_inv_mul hR, htr, sub_self]
  have hM0 : M = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hM_tr
  have hST0 : Sᵀ = 0 := by
    have hmul : Sᵀ * ((C : Matrix N N ℝ) * ((C⁻¹ : Matrix.GeneralLinearGroup N ℝ) :
        Matrix N N ℝ)) = 0 := by
      rw [← Matrix.mul_assoc]
      change M * _ = 0
      rw [hM0, Matrix.zero_mul]
    have hCCinv : (C : Matrix N N ℝ) *
        ((C⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) = 1 := by
      simp
    rwa [hCCinv, Matrix.mul_one] at hmul
  have hS0 : S = 0 := by
    simpa using congrArg Matrix.transpose hST0
  have hS_sq : S * Sᵀ = Q - R⁻¹ := hsub.sqrt_mul_transpose_sqrt
  have hsub0 : Q - R⁻¹ = 0 := by
    rw [← hS_sq, hS0, Matrix.zero_mul]
  exact sub_eq_zero.mp hsub0

/-- When `R.PosDef` and `(fromBlocks Q 1 1 R).PosSemidef`, `(Q * R).trace = Fintype.card N` holds
if and only if `Q = R⁻¹`. -/
theorem trace_mul_eq_card_iff_eq_inv {Q R : Matrix N N ℝ} (hR : R.PosDef)
    (hlmi : (fromBlocks Q 1 1 R).PosSemidef) :
    (Q * R).trace = Fintype.card N ↔ Q = R⁻¹ :=
  ⟨eq_inv_of_coneComplementarity_lmi_of_trace_eq_card hR hlmi, trace_mul_eq_card_of_eq_inv hR⟩

/-- Refutation of the strict `PosDef` formulation in Equation (14) (`link-rev3.tex:306`):
for any nonempty index type `N`, strict `(fromBlocks Q 1 1 R).PosDef` excludes the target
solution `Q = R⁻¹` and forces `(Fintype.card N : ℝ) < (Q * R).trace`. -/
theorem eq_fourteen_strict_lmi_infeasible_at_inv [Nonempty N] {Q R : Matrix N N ℝ}
    (hlmi : (fromBlocks Q 1 1 R).PosDef) :
    Q ≠ R⁻¹ ∧ (Fintype.card N : ℝ) < (Q * R).trace := by
  have hfb : fromBlocks Q (1 : Matrix N N ℝ) 1 R = fromBlocks Q 1 (1 : Matrix N N ℝ)ᴴ R := by simp
  rw [hfb, Matrix.fromBlocks_posDef_iff_posDef_schurComplement,
    Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one] at hlmi
  rcases hlmi with ⟨hR, hsub⟩
  refine ⟨fun hQR ↦ ?_, ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty N›
    have hdiag := hsub.diag_pos (i := i)
    simp [hQR] at hdiag
  · obtain ⟨C, hC⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
    have hconj : ((C : Matrix N N ℝ)ᵀ * (Q - R⁻¹) * (C : Matrix N N ℝ)).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hsub.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit C.isUnit)
    have hpos : 0 < ((C : Matrix N N ℝ)ᵀ * (Q - R⁻¹) * (C : Matrix N N ℝ)).trace := hconj.trace_pos
    have htr : ((Q - R⁻¹) * R).trace =
        ((C : Matrix N N ℝ)ᵀ * (Q - R⁻¹) * (C : Matrix N N ℝ)).trace := by
      calc ((Q - R⁻¹) * R).trace
          = (((Q - R⁻¹) * (C : Matrix N N ℝ)) * (C : Matrix N N ℝ)ᵀ).trace := by
            rw [← hC, Matrix.mul_assoc]
        _ = ((C : Matrix N N ℝ)ᵀ * (Q - R⁻¹) * (C : Matrix N N ℝ)).trace := by
            rw [Matrix.trace_mul_comm ((Q - R⁻¹) * (C : Matrix N N ℝ)) _, Matrix.mul_assoc]
    rw [← htr, trace_sub_inv_mul hR, sub_pos] at hpos
    exact hpos

/-- Explicit `1 × 1` witness that `(fromBlocks 1 1 1 1)` is not positive definite. -/
theorem eq_fourteen_strict_lmi_one_not_posDef :
    ¬ (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1).PosDef := by
  intro h
  exact (eq_fourteen_strict_lmi_infeasible_at_inv h).1 (by simp)

/-- Repaired feasibility predicate for Equation (14) (`link-rev3.tex:306`), using the non-strict
cone-complementarity LMI `(fromBlocks Q 1 1 R).PosSemidef` from Equation (13) (`:297`) together
with `Q.PosDef`, `R.PosDef`, and the closed-loop LMI `(fromBlocks Q Âᵀ Â R).PosDef`. -/
def EqFourteenFeasible {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] (W : Matrix m m ℝ) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (K_loc : m → Matrix n n ℝ) (Q R : Matrix (m × n) (m × n) ℝ) : Prop :=
  let Â := errorTransitionMatrix W A C_loc K_loc
  Q.PosDef ∧ R.PosDef ∧ (fromBlocks Q Âᵀ Â R).PosDef ∧ (fromBlocks Q 1 1 R).PosSemidef

lemma eqFourteenFeasible_def {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] (W : Matrix m m ℝ) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (K_loc : m → Matrix n n ℝ) (Q R : Matrix (m × n) (m × n) ℝ) :
    EqFourteenFeasible W A C_loc K_loc Q R =
      (let Â := errorTransitionMatrix W A C_loc K_loc
      Q.PosDef ∧ R.PosDef ∧ (fromBlocks Q Âᵀ Â R).PosDef ∧ (fromBlocks Q 1 1 R).PosSemidef) := by
  rw [EqFourteenFeasible]

lemma eqFourteenFeasible_iff {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] {W : Matrix m m ℝ} {A : Matrix n n ℝ} {C_loc : m → Matrix p n ℝ}
    {K_loc : m → Matrix n n ℝ} {Q R : Matrix (m × n) (m × n) ℝ} :
    EqFourteenFeasible W A C_loc K_loc Q R ↔
      Q.PosDef ∧ R.PosDef ∧
        (fromBlocks Q (errorTransitionMatrix W A C_loc K_loc)ᵀ
          (errorTransitionMatrix W A C_loc K_loc) R).PosDef ∧
        (fromBlocks Q 1 1 R).PosSemidef := .rfl

/-- Every feasible tuple `(K_loc, Q, R)` satisfies `(Fintype.card (m × n) : ℝ) ≤ (Q * R).trace`. -/
theorem eqFourteenFeasible_trace_ge {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] {W : Matrix m m ℝ} {A : Matrix n n ℝ} {C_loc : m → Matrix p n ℝ}
    {K_loc : m → Matrix n n ℝ} {Q R : Matrix (m × n) (m × n) ℝ}
    (h : EqFourteenFeasible W A C_loc K_loc Q R) :
    (Fintype.card (m × n) : ℝ) ≤ (Q * R).trace :=
  card_le_trace_mul_of_coneComplementarity_lmi h.2.1 h.2.2.2

/-- If a feasible tuple `(K_loc, Q, R)` attains `(Q * R).trace = Fintype.card (m × n)`, then
`errorTransitionMatrix W A C_loc K_loc` is Schur stable. -/
theorem isSchurStable_of_eqFourteenFeasible_trace_eq {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] {W : Matrix m m ℝ} {A : Matrix n n ℝ}
    {C_loc : m → Matrix p n ℝ} {K_loc : m → Matrix n n ℝ} {Q R : Matrix (m × n) (m × n) ℝ}
    (h : EqFourteenFeasible W A C_loc K_loc Q R) (htr : (Q * R).trace = Fintype.card (m × n)) :
    (errorTransitionMatrix W A C_loc K_loc).IsSchurStable := by
  have hQR := eq_inv_of_coneComplementarity_lmi_of_trace_eq_card h.2.1 h.2.2.2 htr
  exact isSchurStable_of_lmi_eq_twelve h.2.1 hQR h.2.2.1

end EqThirteenAndFourteen

section AlgorithmOne

/-- Linearized cone-complementarity objective `tr(Q_ref * R + R_ref * Q)` minimized in
Algorithm 1 (`link-rev3.tex:311-323`). -/
def linearizedConeObjective {N : Type*} [Fintype N] (Q_ref R_ref Q R : Matrix N N ℝ) : ℝ :=
  (Q_ref * R + R_ref * Q).trace

lemma linearizedConeObjective_def {N : Type*} [Fintype N] (Q_ref R_ref Q R : Matrix N N ℝ) :
    linearizedConeObjective Q_ref R_ref Q R = (Q_ref * R + R_ref * Q).trace := by
  rw [linearizedConeObjective]

@[simp]
theorem linearizedConeObjective_self {N : Type*} [Fintype N] (Q R : Matrix N N ℝ) :
    linearizedConeObjective Q R Q R = 2 * (Q * R).trace := by
  rw [linearizedConeObjective_def, Matrix.trace_add, Matrix.trace_mul_comm R Q, two_mul]

/-- If `(K, Q, R)` minimizes the linearized cone objective `linearizedConeObjective Q_t R_t` on
the `EqFourteenFeasible` set (`IsMinOn`) and `(K_t, Q_t, R_t)` is feasible, then the minimized
objective is at most `2 * (Q_t * R_t).trace`. -/
theorem linearizedConeObjective_le_trace_of_isMinOn {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] {W : Matrix m m ℝ} {A : Matrix n n ℝ}
    {C_loc : m → Matrix p n ℝ} {K_t K_next : m → Matrix n n ℝ}
    {Q_t R_t Q_next R_next : Matrix (m × n) (m × n) ℝ}
    (ht : EqFourteenFeasible W A C_loc K_t Q_t R_t)
    (hmin : IsMinOn
      (fun p : (m → Matrix n n ℝ) × Matrix (m × n) (m × n) ℝ × Matrix (m × n) (m × n) ℝ ↦
        linearizedConeObjective Q_t R_t p.2.1 p.2.2)
      {p | EqFourteenFeasible W A C_loc p.1 p.2.1 p.2.2} (K_next, Q_next, R_next)) :
    linearizedConeObjective Q_t R_t Q_next R_next ≤ 2 * (Q_t * R_t).trace := by
  have hmem : (K_t, Q_t, R_t) ∈ {p | EqFourteenFeasible W A C_loc p.1 p.2.1 p.2.2} := ht
  simpa [linearizedConeObjective_self] using hmin hmem

/-- One alternating-minimization step of Algorithm 1 (`link-rev3.tex:311-323`) from reference pair
`(Q_t, R_t)`: `(K_next, Q_next, R_next)` is feasible and minimizes
`linearizedConeObjective Q_t R_t` over all `EqFourteenFeasible` triples. -/
def IsAlgorithmOneStep {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] (W : Matrix m m ℝ) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (Q_t R_t : Matrix (m × n) (m × n) ℝ) (K_next : m → Matrix n n ℝ)
    (Q_next R_next : Matrix (m × n) (m × n) ℝ) : Prop :=
  EqFourteenFeasible W A C_loc K_next Q_next R_next ∧
    ∀ K' Q' R', EqFourteenFeasible W A C_loc K' Q' R' →
      linearizedConeObjective Q_t R_t Q_next R_next ≤ linearizedConeObjective Q_t R_t Q' R'

lemma isAlgorithmOneStep_def {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] (W : Matrix m m ℝ) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (Q_t R_t : Matrix (m × n) (m × n) ℝ) (K_next : m → Matrix n n ℝ)
    (Q_next R_next : Matrix (m × n) (m × n) ℝ) :
    IsAlgorithmOneStep W A C_loc Q_t R_t K_next Q_next R_next =
      (EqFourteenFeasible W A C_loc K_next Q_next R_next ∧
        ∀ K' Q' R', EqFourteenFeasible W A C_loc K' Q' R' →
          linearizedConeObjective Q_t R_t Q_next R_next ≤
            linearizedConeObjective Q_t R_t Q' R') := by
  rw [IsAlgorithmOneStep]

lemma isAlgorithmOneStep_iff {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] {W : Matrix m m ℝ} {A : Matrix n n ℝ} {C_loc : m → Matrix p n ℝ}
    {Q_t R_t : Matrix (m × n) (m × n) ℝ} {K_next : m → Matrix n n ℝ}
    {Q_next R_next : Matrix (m × n) (m × n) ℝ} :
    IsAlgorithmOneStep W A C_loc Q_t R_t K_next Q_next R_next ↔
      EqFourteenFeasible W A C_loc K_next Q_next R_next ∧
        ∀ K' Q' R', EqFourteenFeasible W A C_loc K' Q' R' →
          linearizedConeObjective Q_t R_t Q_next R_next ≤
            linearizedConeObjective Q_t R_t Q' R' := .rfl

/-- **Algorithm 1 Objective Monotonicity**: along any sequence of `IsAlgorithmOneStep` iterates
starting from a feasible tuple `(K_t, Q_t, R_t)`:
1. `linearizedConeObjective Q_t R_t Q_next R_next ≤ 2 * (Q_t * R_t).trace`;
2. `linearizedConeObjective Q_next R_next Q_next2 R_next2 ≤
   linearizedConeObjective Q_t R_t Q_next R_next`. -/
theorem algorithmOne_step_monotone {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] {W : Matrix m m ℝ} {A : Matrix n n ℝ} {C_loc : m → Matrix p n ℝ}
    {K_t K_next K_next2 : m → Matrix n n ℝ}
    {Q_t R_t Q_next R_next Q_next2 R_next2 : Matrix (m × n) (m × n) ℝ}
    (ht : EqFourteenFeasible W A C_loc K_t Q_t R_t)
    (hstep1 : IsAlgorithmOneStep W A C_loc Q_t R_t K_next Q_next R_next)
    (hstep2 : IsAlgorithmOneStep W A C_loc Q_next R_next K_next2 Q_next2 R_next2) :
    linearizedConeObjective Q_t R_t Q_next R_next ≤ 2 * (Q_t * R_t).trace ∧
      linearizedConeObjective Q_next R_next Q_next2 R_next2 ≤
        linearizedConeObjective Q_t R_t Q_next R_next := by
  have h1 : linearizedConeObjective Q_t R_t Q_next R_next ≤ 2 * (Q_t * R_t).trace := by
    simpa [linearizedConeObjective_self] using hstep1.2 K_t Q_t R_t ht
  have h2 :
      linearizedConeObjective Q_next R_next Q_next2 R_next2 ≤
        linearizedConeObjective Q_t R_t Q_next R_next := by
    have hle := hstep2.2 K_t Q_t R_t ht
    have hsym : linearizedConeObjective Q_next R_next Q_t R_t =
        linearizedConeObjective Q_t R_t Q_next R_next := by
      simp only [linearizedConeObjective_def, Matrix.trace_add]
      rw [Matrix.trace_mul_comm Q_next R_t, Matrix.trace_mul_comm R_next Q_t, add_comm]
    exact hle.trans_eq hsym
  exact ⟨h1, h2⟩

/-- Universal Algorithm 1 objective lower bound: for any `Q₀, R₀, Q₁, R₁` satisfying `R₀.PosDef`,
`R₁.PosDef`, and the cone-complementarity LMIs `(fromBlocks Q_i 1 1 R_i).PosSemidef`,
`2 * (Fintype.card N : ℝ) ≤ (Q₀ * R₁ + R₀ * Q₁).trace`. -/
theorem algorithmOne_objective_lower_bound {N : Type*} [Fintype N] [DecidableEq N]
    {Q₀ R₀ Q₁ R₁ : Matrix N N ℝ} (hR₀ : R₀.PosDef) (hR₁ : R₁.PosDef)
    (hlmi₀ : (fromBlocks Q₀ 1 1 R₀).PosSemidef) (hlmi₁ : (fromBlocks Q₁ 1 1 R₁).PosSemidef) :
    2 * (Fintype.card N : ℝ) ≤ (Q₀ * R₁ + R₀ * Q₁).trace := by
  obtain ⟨C₀, hC₀⟩ := hR₀.exists_generalLinearGroup_mul_transpose_eq
  obtain ⟨C₁, hC₁⟩ := hR₁.exists_generalLinearGroup_mul_transpose_eq
  let X : Matrix N N ℝ := ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
    (C₁ : Matrix N N ℝ)
  let Xinv : Matrix N N ℝ := ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
    (C₀ : Matrix N N ℝ)
  have hXXinv : X * Xinv = 1 := by
    dsimp only [X, Xinv]
    have hC₁_mul : (C₁ : Matrix N N ℝ) *
        ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) = 1 := by
      simp
    have hC₀_inv : ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
        (C₀ : Matrix N N ℝ) = 1 := by
      simp
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C₁ : Matrix N N ℝ), hC₁_mul, Matrix.one_mul,
      hC₀_inv]
  have hXinvX : Xinv * X = 1 := by
    dsimp only [X, Xinv]
    have hC₀_mul : (C₀ : Matrix N N ℝ) *
        ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) = 1 := by
      simp
    have hC₁_inv : ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
        (C₁ : Matrix N N ℝ) = 1 := by
      simp
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C₀ : Matrix N N ℝ), hC₀_mul, Matrix.one_mul,
      hC₁_inv]
  let M : Matrix N N ℝ := X - Xinvᵀ
  have hM_psd : (M * Mᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M
  have hM_nonneg : 0 ≤ (M * Mᵀ).trace := hM_psd.trace_nonneg
  have hMM_eq : M * Mᵀ = X * Xᵀ - 1 - 1 + Xinvᵀ * Xinv := by
    dsimp only [M]
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hXXinv,
      show Xinvᵀ * Xᵀ = (X * Xinv)ᵀ by exact (Matrix.transpose_mul X Xinv).symm,
      hXXinv, Matrix.transpose_one]
    abel
  have hR₀inv : R₀⁻¹ = ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ)ᵀ *
      ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hC₀_inv : ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
        (C₀ : Matrix N N ℝ) = 1 := by
      simp
    calc R₀ * (((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ)ᵀ *
          ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ))
        = (C₀ : Matrix N N ℝ) *
            (((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
              (C₀ : Matrix N N ℝ))ᵀ *
            ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) := by
          rw [← hC₀, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc (C₀ : Matrix N N ℝ)ᵀ]
      _ = (C₀ : Matrix N N ℝ) *
            ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) := by
          rw [hC₀_inv, Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := by simp
  have hR₁inv : R₁⁻¹ = ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ)ᵀ *
      ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hC₁_inv : ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
        (C₁ : Matrix N N ℝ) = 1 := by
      simp
    calc R₁ * (((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ)ᵀ *
          ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ))
        = (C₁ : Matrix N N ℝ) *
            (((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) *
              (C₁ : Matrix N N ℝ))ᵀ *
            ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) := by
          rw [← hC₁, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc (C₁ : Matrix N N ℝ)ᵀ]
      _ = (C₁ : Matrix N N ℝ) *
            ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ) := by
          rw [hC₁_inv, Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := by simp
  have hXX_tr : (X * Xᵀ).trace = (R₀⁻¹ * R₁).trace := by
    dsimp only [X]
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (C₁ : Matrix N N ℝ) (C₁ : Matrix N N ℝ)ᵀ, hC₁,
      Matrix.trace_mul_comm ((C₀⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ),
      Matrix.mul_assoc R₁, ← hR₀inv, Matrix.trace_mul_comm]
  have hXinv_tr : (Xinvᵀ * Xinv).trace = (R₁⁻¹ * R₀).trace := by
    rw [Matrix.trace_mul_comm Xinvᵀ Xinv]
    dsimp only [Xinv]
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (C₀ : Matrix N N ℝ) (C₀ : Matrix N N ℝ)ᵀ, hC₀,
      Matrix.trace_mul_comm ((C₁⁻¹ : Matrix.GeneralLinearGroup N ℝ) : Matrix N N ℝ),
      Matrix.mul_assoc R₀, ← hR₁inv, Matrix.trace_mul_comm]
  have htr_inv : 2 * (Fintype.card N : ℝ) ≤ (R₀⁻¹ * R₁).trace + (R₁⁻¹ * R₀).trace := by
    rw [hMM_eq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hXX_tr, hXinv_tr] at hM_nonneg
    simp only [Matrix.trace_one] at hM_nonneg
    linarith
  have hq₀ : 0 ≤ (Q₀ * R₁).trace - (R₀⁻¹ * R₁).trace := by
    have h := trace_posSemidef_mul_posDef_nonneg
      (posSemidef_sub_inv_of_coneComplementarity_lmi hR₀ hlmi₀) hR₁
    rwa [Matrix.sub_mul, Matrix.trace_sub] at h
  have hq₁ : 0 ≤ (R₀ * Q₁).trace - (R₁⁻¹ * R₀).trace := by
    have h := trace_posSemidef_mul_posDef_nonneg
      (posSemidef_sub_inv_of_coneComplementarity_lmi hR₁ hlmi₁) hR₀
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm Q₁ R₀] at h
    exact h
  rw [Matrix.trace_add]
  linarith

private lemma mulVec_dotProduct_real {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Non-degenerate `Fin 2 × Fin 2` witness certifying that `EqFourteenFeasible`,
`IsAlgorithmOneStep`, exact complementarity trace equality, and Schur stability of
`errorTransitionMatrix` are simultaneously satisfiable. -/
theorem algorithmOne_step_nonvacuous :
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C_loc : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
    let K₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Q₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let R₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    EqFourteenFeasible W₂ A C_loc K₀ Q₀ R₀ ∧
      IsAlgorithmOneStep W₂ A C_loc Q₀ R₀ K₀ Q₀ R₀ ∧
      (Q₀ * R₀).trace = Fintype.card (Fin 2 × Fin 2) ∧
      (errorTransitionMatrix W₂ A C_loc K₀).IsSchurStable := by
  intro W₂ A C_loc K₀ Q₀ R₀
  have hcone : (fromBlocks Q₀ 1 1 R₀).PosSemidef :=
    (coneComplementarity_lmi_iff_posSemidef_sub_inv Matrix.PosDef.one).mpr
      (by simpa [Q₀, R₀] using (Matrix.PosSemidef.zero : (0 : Matrix _ _ ℝ).PosSemidef))
  let Â := errorTransitionMatrix W₂ A C_loc K₀
  have hÂ : Â = W₂ ⊗ₖ A := by simp [Â, errorTransitionMatrix_def, show
    blockDiag K₀ = 0 by ext i j; simp [blockDiag_apply, K₀]]
  have hfeas : EqFourteenFeasible W₂ A C_loc K₀ Q₀ R₀ := by
    refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, ?_, hcone⟩
    refine (lmi_eq_twelve_iff_steinPosDef Matrix.PosDef.one (by simp [Q₀])).mpr ?_
    rw [steinLinearMap_apply, show Q₀ = 1 from rfl, Matrix.mul_one]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isSymm_one.sub
      (Matrix.posSemidef_conjTranspose_mul_self Â).isHermitian.isSymm) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ ((1 - Âᵀ * Â) *ᵥ x) = 3 / 4 * (x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 +
        x (1, 1) ^ 2) + 3 / 32 * ((x (0, 0) - x (1, 0)) ^ 2 + (x (0, 1) - x (1, 1)) ^ 2) := by
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec x Âᵀ Â, ← mulVec_dotProduct_real Â x (Â *ᵥ x)]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, hÂ,
        Matrix.kroneckerMap_apply, W₂, A, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num; ring
    rw [hq]; obtain ⟨⟨i, v⟩, hp⟩ := Function.ne_iff.mp hx
    fin_cases i <;> fin_cases v <;> dsimp at hp <;> have := sq_pos_of_ne_zero hp <;> positivity
  have htr : (Q₀ * R₀).trace = Fintype.card (Fin 2 × Fin 2) := by simp [Q₀, R₀]
  refine ⟨hfeas, ⟨hfeas, fun K' Q' R' h' ↦ ?_⟩, htr,
    isSchurStable_of_eqFourteenFeasible_trace_eq hfeas htr⟩
  rw [linearizedConeObjective_self, htr, linearizedConeObjective_def]
  exact algorithmOne_objective_lower_bound Matrix.PosDef.one h'.2.1 hcone h'.2.2.2

end AlgorithmOne

end Papers.arxiv_2505_01757
