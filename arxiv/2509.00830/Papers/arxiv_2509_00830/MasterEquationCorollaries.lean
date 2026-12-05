module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.MasterEquation
public import Papers.arxiv_2509_00830.NonIntegrableModel

/-!
# Three-Particle Transition Master Equations and General-$n$ Non-Integrable Breakdown

Formalizes the three-particle master equations of Section 3.1.1 for the Markov transition matrix
`transitionMatrixPos` and the general-$n \ge 3$ breakdown of two-particle reducibility for the
non-integrable reversed-priority model (`\eqref{4201000pm819}`, line 2057) from Eunghyun Lee,
*Multispecies totally asymmetric simple exclusion process with long-range swap*
(`arXiv:2509.00830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.transitionMatrix_threeParticle_masterEq`: recovery of all four
  three-particle master equations of Section 3.1.1 for `transitionMatrixPos 3 N Y`.
* `Papers.arxiv_2509_00830.pairwiseBCNonInt`: general-$n$ pairwise boundary condition
  `\eqref{4201000pm819}` for the non-integrable reversed-priority model.
* `Papers.arxiv_2509_00830.nonInt_reducibility_fails_ge_three`: general-$n \ge 3$ breakdown of
  cluster reducibility (`line 2057`) for `\eqref{4201000pm819}`.

## Source correspondence

* Section 3.1.1 (`\label{1152pm822}`, `\eqref{422-628-pm}`, `\eqref{1133am812}`,
  `\eqref{1134am812}`, `\eqref{1135am812}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:859-1029`):
  `transitionMatrix_threeParticle_masterEq`.
* Section 4, non-integrable alternative (`\eqref{4201000pm819}`, `line 2057`):
  `pairwiseBCNonInt`, `nonInt_reducibility_fails_ge_three`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup

/-! ### Three-particle master equations satisfied by `transitionMatrixPos` -/

/-- For $n = 3$, the Markov transition matrix `transitionMatrixPos 3 N Y` satisfies all four
three-particle master equations of Section 3.1.1 (`\eqref{422-628-pm}`, `\eqref{1133am812}`,
`\eqref{1134am812}`, `\eqref{1135am812}`). -/
theorem transitionMatrix_threeParticle_masterEq {N : ℕ} (Y X : OrderedPos 3) (t : ℝ) :
    (X.1 0 < X.1 1 - 1 ∧ X.1 1 < X.1 2 - 1 →
        threeParticleMasterEqSep (transitionMatrixPos 3 N Y) X.1 t) ∧
      (X.1 1 = X.1 0 + 1 ∧ X.1 1 < X.1 2 - 1 →
        threeParticleMasterEqAdjLeft (transitionMatrixPos 3 N Y) X.1 t) ∧
      (X.1 0 < X.1 1 - 1 ∧ X.1 2 = X.1 1 + 1 →
        threeParticleMasterEqAdjRight (transitionMatrixPos 3 N Y) X.1 t) ∧
      (X.1 1 = X.1 0 + 1 ∧ X.1 2 = X.1 1 + 1 →
        threeParticleMasterEqCluster (transitionMatrixPos 3 N Y) X.1 t) := by
  let U := transitionMatrixPos 3 N Y
  have hbase : HasMatrixDerivAt (fun s ↦ U X.1 s)
      (clusterMasterRHS (fun Z s ↦ transitionMatrix (N := N) Y Z s) X t) t := by
    simpa only [U, transitionMatrixPos_of_strictMono] using transitionMatrix_hasDerivAt_block Y X t
  have hdesc10 : descProd (matBNat 3 N ℂ) 1 0 = 1 :=
    descProd_eq_one_of_lt (matBNat 3 N ℂ) (by omega)
  have hdesc21 : descProd (matBNat 3 N ℂ) 2 1 = 1 :=
    descProd_eq_one_of_lt (matBNat 3 N ℂ) (by omega)
  have hdesc32 : descProd (matBNat 3 N ℂ) 3 2 = 1 :=
    descProd_eq_one_of_lt (matBNat 3 N ℂ) (by omega)
  have hbs0 : blockStart X 0 = 0 := by
    rw [blockStart_def]
    exact le_antisymm (Finset.min'_le _ 0 (by simp)) (Fin.zero_le _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h01, h12⟩
    have hbs1 : blockStart X 1 = 1 := by
      refine le_antisymm (by rw [blockStart_def]; exact Finset.min'_le _ 1 (by simp)) ?_
      by_contra hlt; rw [not_le, Fin.lt_def] at hlt
      have h0 : blockStart X 1 = 0 := Fin.ext (by dsimp at hlt; omega)
      have hc := blockStart_consec X 1; rw [h0] at hc; dsimp at hc; omega
    have hbs2 : blockStart X 2 = 2 := by
      refine le_antisymm (by rw [blockStart_def]; exact Finset.min'_le _ 2 (by simp)) ?_
      by_contra hlt; rw [not_le, Fin.lt_def] at hlt
      have hle : blockStart X 2 ≤ 1 := Fin.le_def.mpr (by dsimp at hlt; omega)
      have hc := blockStart_consec_of_le X hle (by decide : (1 : Fin 3) ≤ 2)
      have hc2 := blockStart_consec X 2; dsimp at hc hc2; omega
    rw [threeParticleMasterEqSep_iff]; refine hbase.congr_deriv ?_
    rw [clusterMasterRHS_def, Fin.sum_univ_three, Fin.sum_univ_three, hbs0, hbs1, hbs2]
    have hsm0 : (blockShiftPos X 0).1 = ![X.1 0 - 1, X.1 1, X.1 2] := by
      funext j; fin_cases j <;> simp [hbs0]
    have hsm1 : (blockShiftPos X 1).1 = ![X.1 0, X.1 1 - 1, X.1 2] := by
      funext j; fin_cases j <;> simp [hbs1]
    have hsm2 : (blockShiftPos X 2).1 = ![X.1 0, X.1 1, X.1 2 - 1] := by
      funext j; fin_cases j <;> simp [hbs2]
    have huX' : transitionMatrix (N := N) Y X t = U X.1 t :=
      (transitionMatrixPos_of_strictMono (n := 3) Y X t).symm
    have hU0 : transitionMatrix (N := N) Y (blockShiftPos X 0) t =
        U ![X.1 0 - 1, X.1 1, X.1 2] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm0]
    have hU1 : transitionMatrix (N := N) Y (blockShiftPos X 1) t =
        U ![X.1 0, X.1 1 - 1, X.1 2] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm1]
    have hU2 : transitionMatrix (N := N) Y (blockShiftPos X 2) t =
        U ![X.1 0, X.1 1, X.1 2 - 1] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hdesc10, hdesc21, hdesc32,
      Matrix.one_mul, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1),
      Finset.Icc_eq_empty (by omega : ¬ 3 ≤ 2), Finset.sum_empty, Matrix.zero_mul, add_zero,
      hU0, hU1, hU2, huX']
    dsimp only [U]; rw [Nat.cast_ofNat]
  · rintro ⟨h01, h12⟩
    have hbs1 : blockStart X 1 = 0 := by
      rw [blockStart_def]
      exact le_antisymm (Finset.min'_le _ 0 (by simp [h01])) (Fin.zero_le _)
    have hbs2 : blockStart X 2 = 2 := by
      refine le_antisymm (by rw [blockStart_def]; exact Finset.min'_le _ 2 (by simp)) ?_
      by_contra hlt; rw [not_le, Fin.lt_def] at hlt
      have hle : blockStart X 2 ≤ 1 := Fin.le_def.mpr (by dsimp at hlt; omega)
      have hc := blockStart_consec_of_le X hle (by decide : (1 : Fin 3) ≤ 2)
      have hc2 := blockStart_consec X 2; dsimp at hc hc2; omega
    rw [threeParticleMasterEqAdjLeft_iff]; refine hbase.congr_deriv ?_
    rw [clusterMasterRHS_def, Fin.sum_univ_three, Fin.sum_univ_three, hbs0, hbs1, hbs2]
    have hsm0 : (blockShiftPos X 0).1 = ![X.1 0 - 1, X.1 0 + 1, X.1 2] := by
      funext j; fin_cases j <;> simp [hbs0, h01]
    have hsm1 : (blockShiftPos X 1).1 = ![X.1 0 - 1, X.1 0, X.1 2] := by
      funext j; fin_cases j <;> simp [hbs1, h01]
    have hsm2 : (blockShiftPos X 2).1 = ![X.1 0, X.1 0 + 1, X.1 2 - 1] := by
      funext j; fin_cases j <;> simp [hbs2, h01]
    have huX' : transitionMatrix (N := N) Y X t = U X.1 t :=
      (transitionMatrixPos_of_strictMono (n := 3) Y X t).symm
    have hU0 : transitionMatrix (N := N) Y (blockShiftPos X 0) t =
        U ![X.1 0 - 1, X.1 0 + 1, X.1 2] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm0]
    have hU1 : transitionMatrix (N := N) Y (blockShiftPos X 1) t =
        U ![X.1 0 - 1, X.1 0, X.1 2] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm1]
    have hU2 : transitionMatrix (N := N) Y (blockShiftPos X 2) t =
        U ![X.1 0, X.1 0 + 1, X.1 2 - 1] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm2]
    have hM12 : matMSwap 3 N ℂ 1 2 = matB'Op 3 N ℂ 0 := by
      rw [matMSwap_self_succ, matB'Nat_three_one]
    have hB1 : descProd (matBNat 3 N ℂ) 1 1 = matBOp 3 N ℂ 0 := by
      rw [descProd_self, matBNat_three_one]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hdesc10, hdesc32,
      Matrix.one_mul, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.Icc_self,
      Finset.Icc_eq_empty (by omega : ¬ 3 ≤ 2), Finset.sum_empty, Finset.sum_singleton,
      Matrix.zero_mul, add_zero, zero_add, hB1, hM12, hU0, hU1, hU2, huX']
    have hux : U X.1 t = U ![X.1 0, X.1 0 + 1, X.1 2] t :=
      congrArg (fun Z ↦ U Z t) (by funext j; fin_cases j <;> simp [h01])
    dsimp only [U] at hux ⊢; rw [Nat.cast_ofNat, hux]; abel
  · rintro ⟨h01, h12⟩
    have hbs1 : blockStart X 1 = 1 := by
      refine le_antisymm (by rw [blockStart_def]; exact Finset.min'_le _ 1 (by simp)) ?_
      by_contra hlt; rw [not_le, Fin.lt_def] at hlt
      have h0 : blockStart X 1 = 0 := Fin.ext (by dsimp at hlt; omega)
      have hc := blockStart_consec X 1; rw [h0] at hc; dsimp at hc; omega
    have hbs2 : blockStart X 2 = 1 := by
      refine le_antisymm (by rw [blockStart_def]; exact Finset.min'_le _ 1 (by simp [h12])) ?_
      by_contra hlt; rw [not_le, Fin.lt_def] at hlt
      have h0 : blockStart X 2 = 0 := Fin.ext (by dsimp at hlt; omega)
      have hc := blockStart_consec_of_le X (h0 ▸ Fin.zero_le _) (by decide : (1 : Fin 3) ≤ 2)
      rw [h0] at hc; dsimp at hc; omega
    rw [threeParticleMasterEqAdjRight_iff]; refine hbase.congr_deriv ?_
    rw [clusterMasterRHS_def, Fin.sum_univ_three, Fin.sum_univ_three, hbs0, hbs1, hbs2]
    have hsm0 : (blockShiftPos X 0).1 = ![X.1 0 - 1, X.1 1, X.1 1 + 1] := by
      funext j; fin_cases j <;> simp [hbs0, h12]
    have hsm1 : (blockShiftPos X 1).1 = ![X.1 0, X.1 1 - 1, X.1 1 + 1] := by
      funext j; fin_cases j <;> simp [hbs1, h12]
    have hsm2 : (blockShiftPos X 2).1 = ![X.1 0, X.1 1 - 1, X.1 1] := by
      funext j; fin_cases j <;> simp [hbs2, h12]
    have huX' : transitionMatrix (N := N) Y X t = U X.1 t :=
      (transitionMatrixPos_of_strictMono (n := 3) Y X t).symm
    have hU0 : transitionMatrix (N := N) Y (blockShiftPos X 0) t =
        U ![X.1 0 - 1, X.1 1, X.1 1 + 1] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm0]
    have hU1 : transitionMatrix (N := N) Y (blockShiftPos X 1) t =
        U ![X.1 0, X.1 1 - 1, X.1 1 + 1] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm1]
    have hU2 : transitionMatrix (N := N) Y (blockShiftPos X 2) t =
        U ![X.1 0, X.1 1 - 1, X.1 1] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm2]
    have hM23 : matMSwap 3 N ℂ 2 3 = matB'Op 3 N ℂ 1 := by
      rw [matMSwap_self_succ, matB'Nat_three_two]
    have hB2 : descProd (matBNat 3 N ℂ) 2 2 = matBOp 3 N ℂ 1 := by
      rw [descProd_self, matBNat_three_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hdesc10, hdesc21,
      Matrix.one_mul, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1), Finset.Icc_self,
      Finset.sum_empty, Finset.sum_singleton, Matrix.zero_mul, add_zero, zero_add,
      hB2, hM23, hU0, hU1, hU2, huX']
    have hux : U X.1 t = U ![X.1 0, X.1 1, X.1 1 + 1] t :=
      congrArg (fun Z ↦ U Z t) (by funext j; fin_cases j <;> simp [h12])
    dsimp only [U] at hux ⊢; rw [Nat.cast_ofNat, hux]
  · rintro ⟨h01, h12⟩
    have hbs1 : blockStart X 1 = 0 := by
      rw [blockStart_def]; exact le_antisymm (Finset.min'_le _ 0 (by simp [h01])) (Fin.zero_le _)
    have hbs2 : blockStart X 2 = 0 := by
      rw [blockStart_def]
      exact le_antisymm (Finset.min'_le _ 0 (by simp [h01, h12]; ring)) (Fin.zero_le _)
    rw [threeParticleMasterEqCluster_iff]; refine hbase.congr_deriv ?_
    rw [clusterMasterRHS_def, Fin.sum_univ_three, Fin.sum_univ_three, hbs0, hbs1, hbs2]
    have hsm0 : (blockShiftPos X 0).1 = ![X.1 0 - 1, X.1 0 + 1, X.1 0 + 2] := by
      funext j; fin_cases j <;> simp [hbs0, h01, h12]; omega
    have hsm1 : (blockShiftPos X 1).1 = ![X.1 0 - 1, X.1 0, X.1 0 + 2] := by
      funext j; fin_cases j <;> simp [hbs1, h01, h12]; omega
    have hsm2 : (blockShiftPos X 2).1 = ![X.1 0 - 1, X.1 0, X.1 0 + 1] := by
      funext j; fin_cases j <;> simp [hbs2, h01, h12]
    have huX' : transitionMatrix (N := N) Y X t = U X.1 t :=
      (transitionMatrixPos_of_strictMono (n := 3) Y X t).symm
    have hU0 : transitionMatrix (N := N) Y (blockShiftPos X 0) t =
        U ![X.1 0 - 1, X.1 0 + 1, X.1 0 + 2] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm0]
    have hU1 : transitionMatrix (N := N) Y (blockShiftPos X 1) t =
        U ![X.1 0 - 1, X.1 0, X.1 0 + 2] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm1]
    have hU2 : transitionMatrix (N := N) Y (blockShiftPos X 2) t =
        U ![X.1 0 - 1, X.1 0, X.1 0 + 1] t := by
      rw [← transitionMatrixPos_of_strictMono (n := 3) Y _ t, hsm2]
    have hB1 : descProd (matBNat 3 N ℂ) 1 1 = matBOp 3 N ℂ 0 := by
      rw [descProd_self, matBNat_three_one]
    have hB21 : descProd (matBNat 3 N ℂ) 1 2 = threeParticleJumpTwoOp N ℂ := by
      rw [descProd_succ_right _ (by omega), descProd_self, matBNat_three_one, matBNat_three_two,
        threeParticleJumpTwoOp_def]
    have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
    have hM12 : matMSwap 3 N ℂ 1 2 = matB'Op 3 N ℂ 0 := by
      rw [matMSwap_self_succ, matB'Nat_three_one]
    have hM23 : matMSwap 3 N ℂ 2 3 = matB'Op 3 N ℂ 1 := by
      rw [matMSwap_self_succ, matB'Nat_three_two]
    have hM13 : matMSwap 3 N ℂ 1 3 =
        matB'Op 3 N ℂ 0 * matB'Op 3 N ℂ 1 * matBOp 3 N ℂ 0 := by
      conv_lhs => rw [matMSwap_def, show (3 - 1 : ℕ) = 2 by rfl]
      rw [descProd_self, ascProd_succ_right _ (by omega), ascProd_self,
        matBNat_three_two, matB'Nat_three_one, matB'Nat_three_two,
        ← Matrix.mul_assoc, threeParticle_braid_matB_matB' N ℂ]
    have hsum13 : matMSwap 3 N ℂ 1 3 + matMSwap 3 N ℂ 2 3 + matMSwap 3 N ℂ 1 2 =
        threeParticleSwapOp N ℂ := by
      rw [hM13, hM23, hM12, threeParticleSwapOp_def]; abel
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hdesc10, Matrix.one_mul,
      Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.Icc_self, hIcc12,
      Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Matrix.zero_mul, zero_add, hB1, hB21, hU0, hU1, hU2, huX']
    have hadd : (matMSwap 3 N ℂ 1 2 * U X.1 t +
        (matMSwap 3 N ℂ 1 3 + matMSwap 3 N ℂ 2 3) * U X.1 t) =
        threeParticleSwapOp N ℂ * U X.1 t := by
      rw [← Matrix.add_mul, ← hsum13]; congr 1; abel
    have hux : U X.1 t = U ![X.1 0, X.1 0 + 1, X.1 0 + 2] t :=
      congrArg (fun Z ↦ U Z t) (by funext j; fin_cases j <;> simp [h01, h12]; omega)
    rw [add_assoc (U _ t + _), hadd]
    dsimp only [U] at hux ⊢; rw [Nat.cast_ofNat, hux]; abel

/-! ### General-$n \ge 3$ failure of reducibility for the non-integrable model (Section 4) -/

/-- General-$n$ pairwise boundary condition `\eqref{4201000pm819}` for the non-integrable
reversed-priority model of Section 4. -/
def pairwiseBCNonInt {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ) : Prop :=
  ∀ (i : Fin (n - 1)) (X : PosVec n) (t : ℝ), X (strandSucc i) = X (strand i) →
    U X t = matBNonIntOp n N ℂ i * U (shiftLeftAt X (strand i)) t +
      matB'NonIntOp n N ℂ i * U (Function.update X (strandSucc i) (X (strandSucc i) + 1)) t

@[simp]
theorem pairwiseBCNonInt_iff {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ) :
    pairwiseBCNonInt U ↔ ∀ (i : Fin (n - 1)) (X : PosVec n) (t : ℝ),
      X (strandSucc i) = X (strand i) →
        U X t = matBNonIntOp n N ℂ i * U (shiftLeftAt X (strand i)) t +
          matB'NonIntOp n N ℂ i * U (Function.update X (strandSucc i) (X (strandSucc i) + 1)) t :=
  Iff.rfl

private theorem twoSiteOp_diag_mul' {n N : ℕ} {R : Type*} [CommSemiring R] (i : Fin (n - 1))
    (d : Fin N × Fin N → R) (M : Matrix (Word n N) (Word n N) R) (π ν : Word n N) :
    (twoSiteOp n i (Matrix.diagonal d) * M) π ν = d (π (strand i), π (strandSucc i)) * M π ν := by
  rw [Matrix.mul_apply, Finset.sum_eq_single π]
  · simp [twoSiteOp_apply]
  · intro μ _ hμ
    simp only [twoSiteOp_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2
    · exfalso; apply hμ; funext k
      by_cases hk1 : k = strand i
      · subst hk1; exact (Prod.mk.inj h2).1.symm
      · by_cases hk2 : k = strandSucc i
        · subst hk2; exact (Prod.mk.inj h2).2.symm
        · exact (h1 k hk1 hk2).symm
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Failure of general-$n$ two-particle reducibility (line 2057) for `\eqref{4201000pm819}`:
for all $n \ge 3$ and $N \ge 2$, there exists a solution `U` of `freeEvolODE U` and
`pairwiseBCNonInt U` such that at any consecutive configuration `X = (x, ..., x + n - 1)`,
`U (shiftLeftAt X 2) t ≠ 0` whereas `U (blockShiftLeft X 0 2) t = 0` and `U X t = 0`,
preventing any cluster boundary reduction of the form Lemma 3.11 / Proposition 3.5. -/
theorem nonInt_reducibility_fails_ge_three {n N : ℕ} (hn : 3 ≤ n) (hN : 2 ≤ N) :
    ∃ U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ,
      freeEvolODE U ∧
        pairwiseBCNonInt U ∧
        ∀ (x : ℤ) (t : ℝ),
          let X : PosVec n := fun k ↦ x + k.1
          U (shiftLeftAt X ⟨2, by omega⟩) t ≠ 0 ∧
            U (blockShiftLeft X 0 2) t = 0 ∧
            U X t = 0 ∧
            ∀ M₁ M₂ : Matrix (Word n N) (Word n N) ℂ,
              U (shiftLeftAt X ⟨2, by omega⟩) t ≠
                M₁ * U (blockShiftLeft X 0 2) t + M₂ * U X t := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let idx2 : Fin n := ⟨2, by omega⟩
  have h02 : idx0 ≠ idx2 := Fin.ne_of_val_ne (by simp [idx0, idx2])
  have h20 : idx2 ≠ idx0 := h02.symm
  let w₀ : Word n N := fun k ↦ if k.1 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let u : PosVec n → ℂ := fun X ↦ ((X idx2 - X idx0 - 2 : ℤ) : ℂ)
  let U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ :=
    fun X _ ↦ Matrix.of fun π ν ↦ if π = w₀ ∧ ν = w₀ then u X else 0
  have hdiag0 :
      ∀ {i : Fin (n - 1)} {d : Fin N × Fin N → ℂ} {M : Matrix (Word n N) (Word n N) ℂ},
        d (w₀ (strand i), w₀ (strandSucc i)) = 0 → (∀ π ν, π ≠ w₀ → M π ν = 0) →
        twoSiteOp n i (Matrix.diagonal d) * M = 0 := fun hd0 hM ↦ by
    ext π ν; rw [twoSiteOp_diag_mul']
    by_cases hπ : π = w₀
    · subst hπ; simp [hd0]
    · simp [hM π ν hπ]
  have hdiag1 :
      ∀ {i : Fin (n - 1)} {d : Fin N × Fin N → ℂ} {M : Matrix (Word n N) (Word n N) ℂ},
        d (w₀ (strand i), w₀ (strandSucc i)) = 1 → (∀ π ν, π ≠ w₀ → M π ν = 0) →
        twoSiteOp n i (Matrix.diagonal d) * M = M := fun hd1 hM ↦ by
    ext π ν; rw [twoSiteOp_diag_mul']
    by_cases hπ : π = w₀
    · subst hπ; simp [hd1]
    · simp [hM π ν hπ]
  have hsupp : ∀ X t π ν, π ≠ w₀ → U X t π ν = 0 := fun X t π ν hπ ↦ by simp [U, hπ]
  have hBNonInt : ∀ (i : Fin (n - 1)) X t,
      matBNonIntOp n N ℂ i * U X t = if i.1 = 1 then U X t else 0 := fun i X t ↦ by
    rw [matBNonIntOp_def, show matBNonInt N ℂ =
        Matrix.diagonal (fun p : Fin N × Fin N ↦ if p.2 < p.1 then (1 : ℂ) else 0) from by
      ext a b; rw [matBNonInt_apply, Matrix.diagonal_apply]; by_cases h : a = b <;> simp [h]]
    by_cases hi1 : i.1 = 1
    · rw [ite_eq_left_iff.mpr fun hn' ↦ absurd hi1 hn']
      refine hdiag1 ?_ (hsupp X t)
      have hs1 : strand i = idx1 := Fin.ext (by rw [val_strand]; exact hi1)
      have hss2 : strandSucc i = idx2 := Fin.ext (by rw [val_strandSucc]; dsimp only [idx2]; omega)
      rw [hs1, hss2]; simp [w₀, idx1, idx2]
    · rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hi1]
      refine hdiag0 ?_ (hsupp X t)
      have hv1 : (strand i).1 ≠ 1 := by rw [val_strand]; exact hi1
      dsimp only [w₀]; simp only [hv1, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun hlt ↦
        False.elim (Nat.not_lt_zero _ (Fin.lt_def.mp hlt))
  have hB'NonInt : ∀ (i : Fin (n - 1)) X t,
      matB'NonIntOp n N ℂ i * U X t = if i.1 = 1 then 0 else U X t := fun i X t ↦ by
    rw [matB'NonIntOp_def, show matB'NonInt N ℂ =
        Matrix.diagonal (fun p : Fin N × Fin N ↦ if p.1 ≤ p.2 then (1 : ℂ) else 0) from by
      ext a b; rw [matB'NonInt_apply, Matrix.diagonal_apply]; by_cases h : a = b <;> simp [h]]
    by_cases hi1 : i.1 = 1
    · rw [ite_eq_left_iff.mpr fun hn' ↦ absurd hi1 hn']
      refine hdiag0 ?_ (hsupp X t)
      have hs1 : strand i = idx1 := Fin.ext (by rw [val_strand]; exact hi1)
      have hss2 : strandSucc i = idx2 := Fin.ext (by rw [val_strandSucc]; dsimp only [idx2]; omega)
      rw [hs1, hss2]; simp [w₀, idx1, idx2]
    · rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hi1]
      refine hdiag1 ?_ (hsupp X t)
      have hv1 : (strand i).1 ≠ 1 := by rw [val_strand]; exact hi1
      dsimp only [w₀]; simp only [hv1, ↓reduceIte]
      exact ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot (Fin.le_def.mpr (Nat.zero_le _)))
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [freeEvolODE_iff]; intro X t
    have hzero : (∑ k : Fin n, U (shiftLeftAt X k) t) - (n : ℂ) • U X t = 0 := by
      ext π ν
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      by_cases h : π = w₀ ∧ ν = w₀
      · have hsum : ∑ k : Fin n, u (shiftLeftAt X k) = (n : ℂ) * u X := by
          have hk0 : idx0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          have hk2 : idx2 ∈ (Finset.univ : Finset (Fin n)).erase idx0 :=
            Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩
          have hrest :
              ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase idx0).erase idx2, u (shiftLeftAt X k) =
                ∑ _k ∈ ((Finset.univ : Finset (Fin n)).erase idx0).erase idx2, u X :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hk2' : k ≠ idx2 := (Finset.mem_erase.mp hk).1
              have hk0' : k ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [u, shiftLeftAt_of_ne X hk2'.symm, shiftLeftAt_of_ne X hk0'.symm]
          rw [← Finset.add_sum_erase _ _ hk0, ← Finset.add_sum_erase _ _ hk2, hrest,
            Finset.sum_const, Finset.card_erase_of_mem hk2, Finset.card_erase_of_mem hk0,
            Finset.card_fin, nsmul_eq_mul]
          have h0 : u (shiftLeftAt X idx0) = u X + 1 := by
            simp only [u, shiftLeftAt_of_ne X h20, shiftLeftAt_same]; push_cast; ring
          have h2 : u (shiftLeftAt X idx2) = u X - 1 := by
            simp only [u, shiftLeftAt_of_ne X h02, shiftLeftAt_same]; push_cast; ring
          rw [h0, h2]
          have hcard : (((n - 1 - 1 : ℕ) : ℂ)) + 2 = (n : ℂ) := by
            have : (n - 1 - 1) + 2 = n := by omega
            exact_mod_cast this
          calc (u X + 1) + ((u X - 1) + ↑(n - 1 - 1) * u X)
              = (↑(n - 1 - 1) + 2) * u X := by ring
            _ = (n : ℂ) * u X := by rw [hcard]
        simp only [U, Matrix.of_apply, h, and_self, ↓reduceIte] at hsum ⊢
        rw [hsum, sub_self]
      · simp [U, h]
    rw [hzero, hasMatrixDerivAt_iff]; intro π ν
    simp only [Matrix.zero_apply]; exact hasDerivAt_const t _
  · rw [pairwiseBCNonInt_iff]; intro i X t _
    rw [hBNonInt i _ t, hB'NonInt i _ t]
    by_cases hi1 : i.1 = 1
    · rw [ite_eq_left_iff.mpr fun hn' ↦ absurd hi1 hn',
        ite_eq_left_iff.mpr fun hn' ↦ absurd hi1 hn', add_zero]
      have hs : strand i = idx1 := Fin.ext (by rw [val_strand]; exact hi1)
      have h10 : idx0 ≠ idx1 := Fin.ne_of_val_ne (by simp [idx0, idx1])
      have h12 : idx2 ≠ idx1 := Fin.ne_of_val_ne (by simp [idx2, idx1])
      have hu : u X = u (shiftLeftAt X (strand i)) := by
        rw [hs]; simp [u, shiftLeftAt_of_ne X h10, shiftLeftAt_of_ne X h12]
      dsimp only [U]; rw [hu]
    · rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hi1,
        ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hi1, zero_add]
      have hss_ne0 : strandSucc i ≠ idx0 :=
        Fin.ne_of_val_ne (by rw [val_strandSucc]; dsimp [idx0]; omega)
      have hss_ne2 : strandSucc i ≠ idx2 :=
        Fin.ne_of_val_ne (by rw [val_strandSucc]; dsimp [idx2]; omega)
      have hu : u X = u (Function.update X (strandSucc i) (X (strandSucc i) + 1)) := by
        simp [u, Function.update_of_ne hss_ne0.symm, Function.update_of_ne hss_ne2.symm]
      dsimp only [U]; rw [hu]
  · intro x t X
    have hne : U (shiftLeftAt X idx2) t ≠ 0 := by
      intro h0
      have hv := congrFun (congrFun h0 w₀) w₀
      simp only [U, Matrix.of_apply, and_self, ↓reduceIte, u, shiftLeftAt_same,
        shiftLeftAt_of_ne X h02, Matrix.zero_apply] at hv
      have hint : X idx2 - 1 - X idx0 - 2 = 0 := Int.cast_eq_zero.mp hv
      dsimp [X, idx0, idx2] at hint
      omega
    have hz1 : U (blockShiftLeft X 0 2) t = 0 := by
      ext π ν; simp only [U, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff, and_imp]
      rintro rfl rfl
      have h0 : u (blockShiftLeft X 0 2) = 0 := by
        dsimp [u, blockShiftLeft_apply, X, idx0, idx2]
        simp [show (0 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 2 by decide]
      exact h0
    have hz2 : U X t = 0 := by
      ext π ν; simp only [U, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff, and_imp]
      rintro rfl rfl
      have h0 : u X = 0 := by dsimp [u, X, idx0, idx2]; simp
      exact h0
    refine ⟨hne, hz1, hz2, fun M₁ M₂ heq ↦ ?_⟩
    rw [hz1, hz2, Matrix.mul_zero, Matrix.mul_zero, add_zero] at heq
    exact hne heq

end Papers.arxiv_2509_00830
