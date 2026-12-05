module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyou Liu, Mohammad Khosravi,
   "Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
   Observation Models", arXiv:2502.15667 (v1), https://arxiv.org/abs/2502.15667. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15667.AuxiliaryLemmas
public import Papers.arxiv_2502_15667.MaximumLikelihood
public import Papers.arxiv_2502_15667.Smoother

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.PosDef
/-!
# EM Objective, Gibbs Lower Bound, Moment Expansions, and SPD Gram Matrices (`arXiv:2502.15667v1`)

Section 5.2 (Part I) and Appendix C of Diyou Liu and Mohammad Khosravi (`arXiv:2502.15667v1`):
Markov factorization (`completeDataPDF_pos`, `log_completeDataPDF_eq_markov`), EM auxiliary $Q$,
cross-entropy $I$, and Gibbs bound (`emQ`, `emCrossEntropy`, `emCrossEntropy_self_le`,
`emQ_sub_le_log_marginalLikelihood_sub`), residual Gram functionals $F_k, G_k, H_k$ and surrogate
$J_k$ (`emFk`, `emGk`, `emHk`, `emJk`, `isMaxOn_emQ_iff_isMinOn_emJk`), RTS moment expansions,
Joseph decomposition, and Proposition 2 (`emFk_posDef`, `emGk_posDef`, `emHk_posDef`).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_15667

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker Matrix.Norms.Elementwise RealInnerProductSpace
/-! ### 1. Complete-Data Markov Density Factorization (`sec_05_EM.tex:296–373`) -/
section MarkovFactorization
private lemma inner_toEuclideanLin_eq_dot' {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (v : EuclideanSpace ℝ α) :
    ⟪v, A.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have happly : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  rw [PiLp.inner_apply]; change ∑ i : α, (A.toEuclideanLin v).ofLp i * v.ofLp i = _
  rw [happly]; exact dotProduct_comm (A *ᵥ v.ofLp) v.ofLp
private lemma trace_mul_vecMulVec_self {α : Type*} [Fintype α] (M : Matrix α α ℝ) (v : α → ℝ) :
    (M * Matrix.vecMulVec v v).trace = v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma one_kronecker_det {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (S : Matrix β β ℝ) :
    ((1 : Matrix α α ℝ) ⊗ₖ S).det = S.det ^ Fintype.card α := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
section StateChainFactorization
variable {nx : Type*}
private def stateDiffMat [DecidableEq nx] (A : Matrix nx nx ℝ) (m : ℕ) :
    Matrix (Fin (m + 1) × nx) (Fin (m + 1) × nx) ℝ :=
  1 - Matrix.of fun p q ↦ if q.1.1 + 1 = p.1.1 then A p.2 q.2 else 0
private lemma stateDiffMat_mulVec_zero [Fintype nx] [DecidableEq nx] (A : Matrix nx nx ℝ) (m : ℕ)
    (v : Fin (m + 1) × nx → ℝ) (i : nx) : (stateDiffMat A m *ᵥ v) (0, i) = v (0, i) := by
  rw [stateDiffMat, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  suffices h0 : (Matrix.of (fun p q : Fin (m + 1) × nx ↦
      if q.1.1 + 1 = p.1.1 then A p.2 q.2 else 0) *ᵥ v) (0, i) = 0 by rw [h0, sub_zero]
  simp [Matrix.mulVec, dotProduct]
private lemma stateDiffMat_mulVec_succ [Fintype nx] [DecidableEq nx] (A : Matrix nx nx ℝ) (m : ℕ)
    (v : Fin (m + 1) × nx → ℝ) (t : Fin m) (i : nx) : (stateDiffMat A m *ᵥ v) (t.succ, i) =
      v (t.succ, i) - (A *ᵥ fun j ↦ v (t.castSucc, j)) i := by
  rw [stateDiffMat, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t.castSucc]
  · have heq : (t.castSucc : Fin (m + 1)).1 + 1 = (t.succ : Fin (m + 1)).1 := by simp
    simp only [heq, ↓reduceIte]
  · intro s _ hs; have hne : s.1 + 1 ≠ (t.succ : Fin (m + 1)).1 := fun h ↦ hs (Fin.ext (by
      simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at h; omega))
    simp only [hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · simp
private def splitLastStateEquiv (m : ℕ) (nx : Type*) : (Fin (m + 1) × nx) ⊕ nx ≃ Fin (m + 2) × nx :=
  { toFun := Sum.elim (fun ⟨t, i⟩ ↦ (t.castSucc, i)) (fun i ↦ (Fin.last (m + 1), i))
    invFun := fun ⟨t, i⟩ ↦ if ht : t.1 < m + 1 then Sum.inl (⟨t.1, ht⟩, i) else Sum.inr i
    left_inv := by
      rintro (⟨t, i⟩ | i)
      · simp [t.2]
      · simp [Fin.last]
    right_inv := fun ⟨t, i⟩ ↦ by
      by_cases ht : t.1 < m + 1
      · simp [ht]
      · simp only [ht, ↓reduceDIte, Sum.elim_inr]
        exact Prod.ext (Fin.ext (by dsimp [Fin.last]; omega)) rfl }
private lemma stateDiffMat_det [Fintype nx] [DecidableEq nx] (A : Matrix nx nx ℝ) :
    ∀ m : ℕ, (stateDiffMat A m).det = 1
  | 0 => by
      have h1 : stateDiffMat A 0 = 1 := by
        ext ⟨t, i⟩ ⟨s, j⟩; rw [Fin.eq_zero t, Fin.eq_zero s]; simp [stateDiffMat]
      rw [h1, Matrix.det_one]
  | m + 1 => by
      let e := splitLastStateEquiv m nx
      let C : Matrix nx (Fin (m + 1) × nx) ℝ :=
        Matrix.of fun i q ↦ if q.1 = Fin.last m then -A i q.2 else 0
      have hsub : (stateDiffMat A (m + 1)).submatrix e e =
          Matrix.fromBlocks (stateDiffMat A m) 0 C 1 := by
        ext (⟨t, i⟩ | i) (⟨s, j⟩ | j)
        · simp [stateDiffMat, e, splitLastStateEquiv, Matrix.one_apply]
        · have hne : (t.castSucc, i) ≠ (Fin.last (m + 1), j) := fun h ↦
            Fin.castSucc_ne_last t (congrArg Prod.fst h)
          have hval : m + 1 + 1 ≠ t.1 := by omega
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            stateDiffMat, Matrix.sub_apply, Matrix.of_apply, e, splitLastStateEquiv,
            Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, hne, Fin.val_last,
            Fin.val_castSucc, hval, ↓reduceIte, sub_zero]
        · have hne : (Fin.last (m + 1), i) ≠ (s.castSucc, j) := fun h ↦
            Fin.castSucc_ne_last s (congrArg Prod.fst h).symm
          have hlast : s.castSucc.1 + 1 = (Fin.last (m + 1)).1 ↔ s = Fin.last m := by
            simp only [Fin.val_castSucc, Fin.val_last, Fin.ext_iff]; omega
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, stateDiffMat,
            Matrix.sub_apply, Matrix.of_apply, e, splitLastStateEquiv, Equiv.coe_fn_mk,
            Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, hne, ↓reduceIte, hlast, zero_sub, C]
          split_ifs <;> simp
        · simp [stateDiffMat, e, splitLastStateEquiv, Matrix.one_apply]
      rw [← Matrix.det_submatrix_equiv_self e (stateDiffMat A (m + 1)), hsub,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, stateDiffMat_det A m]
private def stateInnovCovOf (S0 Sw : Matrix nx nx ℝ) (nD : ℕ) :
    Matrix (Fin (nD + 1) × nx) (Fin (nD + 1) × nx) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (if p.1 = 0 then S0 p.2 q.2 else Sw p.2 q.2) else 0
private lemma stateInnovCovOf_quad [Fintype nx] (S0 Sw : Matrix nx nx ℝ) (nD : ℕ)
    (z : Fin (nD + 1) × nx → ℝ) : z ⬝ᵥ (stateInnovCovOf S0 Sw nD *ᵥ z) =
      (fun i ↦ z (0, i)) ⬝ᵥ (S0 *ᵥ fun i ↦ z (0, i)) +
      ∑ t : Fin nD, (fun i ↦ z (t.succ, i)) ⬝ᵥ (Sw *ᵥ fun i ↦ z (t.succ, i)) := by
  simp only [stateInnovCovOf, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [(Fin.succ_ne_zero _).symm]
  · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    congr 1; rw [Finset.sum_eq_single t] <;> [simp; (intro s _ hs; simp [hs.symm]); simp]
private lemma stateInnovCovOf_mul [Fintype nx] (A0 Aw B0 Bw : Matrix nx nx ℝ) (nD : ℕ) :
    stateInnovCovOf A0 Aw nD * stateInnovCovOf B0 Bw nD =
      stateInnovCovOf (A0 * B0) (Aw * Bw) nD := by
  ext ⟨t, i⟩ ⟨s, j⟩; simp only [stateInnovCovOf, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hts : t = s
  · subst hts; rw [Finset.sum_eq_single t]
    · by_cases ht0 : t = 0 <;> simp [ht0]
    · intro r _ hr; simp [hr.symm]
    · simp
  · simp only [hts, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases htr : t = r
    · subst htr; simp [hts]
    · simp [htr]
private lemma stateInnovCovOf_det [Fintype nx] [DecidableEq nx] (S0 Sw : Matrix nx nx ℝ) (nD : ℕ) :
    (stateInnovCovOf S0 Sw nD).det = S0.det * Sw.det ^ nD := by
  let e : (Fin (nD + 1) × nx) ≃ nx ⊕ (Fin nD × nx) :=
    { toFun := fun ⟨t, i⟩ ↦ Fin.cases (Sum.inl i) (fun s ↦ Sum.inr (s, i)) t
      invFun := Sum.elim (fun i ↦ (0, i)) (fun ⟨s, i⟩ ↦ (s.succ, i))
      left_inv := fun ⟨t, i⟩ ↦ by induction t using Fin.cases <;> simp
      right_inv := by rintro (i | ⟨s, i⟩) <;> simp }
  have hsub : (stateInnovCovOf S0 Sw nD).submatrix e.symm e.symm =
      Matrix.fromBlocks S0 0 0 ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Sw) := by
    ext (i | ⟨t, i⟩) (j | ⟨s, j⟩) <;> simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, Sum.elim_inr, stateInnovCovOf, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · simp
    · simp [(Fin.succ_ne_zero s).symm]
    · simp [Fin.succ_ne_zero t]
    · by_cases hts : t = s <;> simp [hts, Fin.succ_ne_zero]
  rw [← Matrix.det_submatrix_equiv_self e.symm (stateInnovCovOf S0 Sw nD), hsub,
    Matrix.det_fromBlocks_zero₁₂, one_kronecker_det, Fintype.card_fin]
private lemma stateInnovCovOf_inv [Fintype nx] [DecidableEq nx] {S0 Sw : Matrix nx nx ℝ}
    (hS0 : S0.PosDef) (hSw : Sw.PosDef) (nD : ℕ) :
    (stateInnovCovOf S0 Sw nD)⁻¹ = stateInnovCovOf S0⁻¹ Sw⁻¹ nD :=
  Matrix.inv_eq_right_inv <| by
    rw [stateInnovCovOf_mul,
      Matrix.mul_nonsing_inv S0 ((Matrix.isUnit_iff_isUnit_det S0).mp hS0.isUnit),
      Matrix.mul_nonsing_inv Sw ((Matrix.isUnit_iff_isUnit_det Sw).mp hSw.isUnit)]
    ext ⟨t, i⟩ ⟨s, j⟩; by_cases hts : t = s
    · subst hts; by_cases ht0 : t = 0 <;> simp [stateInnovCovOf, Matrix.one_apply, ht0]
    · simp [stateInnovCovOf, Matrix.one_apply, hts]
private lemma stateCovBlock_matrix_mul_eq [Fintype nx] [DecidableEq nx] {nu ny : Type*}
    (θ : ParamSpace nx nu ny) (m : ℕ) :
    stateDiffMat θ.matA m * fullTrajCovX θ m * (stateDiffMat θ.matA m)ᵀ =
      stateInnovCovOf θ.covX0 θ.covW m := by
  let L := stateDiffMat θ.matA m; let S := fullTrajCovX θ m
  have hL_left (M : Matrix (Fin (m + 1) × nx) (Fin (m + 1) × nx) ℝ) (p q) :
      (L * M) p q = (L *ᵥ fun r ↦ M r q) p := rfl
  have hL_right (M : Matrix (Fin (m + 1) × nx) (Fin (m + 1) × nx) ℝ) (p q) :
      (M * Lᵀ) p q = (L *ᵥ fun r ↦ M p r) q := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hLS_le (t : Fin m) (i : nx) (r : Fin (m + 1)) (hr : r.1 ≤ t.1) (k : nx) :
      (L * S) (t.succ, i) (r, k) = 0 := by
    rw [hL_left, stateDiffMat_mulVec_succ]
    simpa [S, fullTrajCovX_apply, Fin.val_castSucc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      using sub_eq_zero.mpr (congrFun (congrFun (stateCovBlock_succ_left_of_le θ hr) i) k)
  have hLS_diag (t : Fin m) (i k : nx) : (L * S) (t.succ, i) (t.succ, k) = θ.covW i k := by
    rw [hL_left, stateDiffMat_mulVec_succ]
    have h12 : stateCovBlock θ t.1 (t.1 + 1) = stateCovBlock θ t.1 t.1 * θ.matAᵀ := by
      rw [← stateCovBlock_transpose, stateCovBlock_succ_left_of_le θ (le_refl t.1),
        Matrix.transpose_mul, stateCovBlock_transpose]
    have hdiag := congrFun (congrFun (stateCovBlock_succ_diag θ t.1) i) k
    change stateCovBlock θ (t.1 + 1) (t.1 + 1) i k -
      (θ.matA * stateCovBlock θ t.1 (t.1 + 1)) i k = θ.covW i k
    rw [h12, ← Matrix.mul_assoc]; simp only [Matrix.add_apply] at hdiag; linarith
  have hM_symm : (L * S * Lᵀ)ᵀ = L * S * Lᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      fullTrajCovX_transpose, Matrix.mul_assoc]
  have hlow (t : Fin m) (b : Fin (m + 1)) (hb : b.1 ≤ t.1) (i j : nx) :
      (L * S * Lᵀ) (t.succ, i) (b, j) = 0 := by
    rw [hL_right]
    induction b using Fin.cases with
    | zero => rw [stateDiffMat_mulVec_zero, hLS_le t i 0 (Nat.zero_le _) j]
    | succ s =>
      rw [stateDiffMat_mulVec_succ, hLS_le t i s.succ hb j]
      have hsc : (fun l ↦ (L * S) (t.succ, i) (s.castSucc, l)) = 0 := funext fun l ↦
        hLS_le t i s.castSucc
          (by simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hb; omega) l
      rw [hsc, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
  ext ⟨a, i⟩ ⟨b, j⟩; simp only [stateInnovCovOf, Matrix.of_apply]
  rcases lt_trichotomy a.1 b.1 with hab | hab | hab
  · have ha_ne : a ≠ b := Fin.ne_of_val_ne hab.ne
    induction b using Fin.cases with
    | zero => simp at hab
    | succ s =>
      have htr := congrFun (congrFun hM_symm (a, i)) (s.succ, j)
      simp only [Matrix.transpose_apply] at htr
      rw [← htr, hlow s a (by simp only [Fin.val_succ] at hab; omega) j i]; simp [ha_ne]
  · obtain rfl : a = b := Fin.ext hab
    induction a using Fin.cases with
    | zero =>
      rw [hL_right, stateDiffMat_mulVec_zero, hL_left, stateDiffMat_mulVec_zero]
      simp [fullTrajCovX_apply, stateCovBlock_zero_zero]
    | succ t =>
      rw [hL_right, stateDiffMat_mulVec_succ, hLS_diag]
      have htc : (fun l ↦ (L * S) (t.succ, i) (t.castSucc, l)) = 0 :=
        funext fun l ↦ hLS_le t i t.castSucc (by simp [Fin.val_castSucc]) l
      rw [htc, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]; simp [Fin.succ_ne_zero]
  · have ha_ne : a ≠ b := Fin.ne_of_val_ne hab.ne'
    induction a using Fin.cases with
    | zero => simp at hab
    | succ t => rw [hlow t b (by simp only [Fin.val_succ] at hab; omega) i j]; simp [ha_ne]
private lemma fullTrajCovX_det [Fintype nx] [DecidableEq nx] {nu ny : Type*}
    (θ : ParamSpace nx nu ny) (nD : ℕ) :
    (fullTrajCovX θ nD).det = θ.covX0.det * θ.covW.det ^ nD := by
  have hmul := congrArg Matrix.det (stateCovBlock_matrix_mul_eq θ nD)
  rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, stateDiffMat_det, one_mul, mul_one,
    stateInnovCovOf_det] at hmul
private lemma fullTrajCovX_inv_mulVec [Fintype nx] [DecidableEq nx] {nu ny : Type*}
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (nD : ℕ)
    (v : Fin (nD + 1) × nx → ℝ) : v ⬝ᵥ ((fullTrajCovX θ nD)⁻¹ *ᵥ v) =
      (fun i ↦ (stateDiffMat θ.matA nD *ᵥ v) (0, i)) ⬝ᵥ
        (θ.covX0⁻¹ *ᵥ fun i ↦ (stateDiffMat θ.matA nD *ᵥ v) (0, i)) +
      ∑ t : Fin nD, (fun i ↦ (stateDiffMat θ.matA nD *ᵥ v) (t.succ, i)) ⬝ᵥ
        (θ.covW⁻¹ *ᵥ fun i ↦ (stateDiffMat θ.matA nD *ᵥ v) (t.succ, i)) := by
  let L := stateDiffMat θ.matA nD; let D := stateInnovCovOf θ.covX0 θ.covW nD
  have hS : L * fullTrajCovX θ nD * Lᵀ = D := stateCovBlock_matrix_mul_eq θ nD
  have hLdet : IsUnit L.det := by rw [stateDiffMat_det]; exact isUnit_one
  have hDdet : IsUnit D.det := isUnit_iff_ne_zero.mpr <| by
    rw [stateInnovCovOf_det]; exact (mul_pos hθ.1.det_pos (pow_pos hθ.2.1.det_pos nD)).ne'
  have hSinv : (fullTrajCovX θ nD)⁻¹ = Lᵀ * D⁻¹ * L := Matrix.inv_eq_right_inv <| by
    have h1 : L * (fullTrajCovX θ nD * (Lᵀ * D⁻¹ * L)) = L := by
      calc L * (fullTrajCovX θ nD * (Lᵀ * D⁻¹ * L))
          = (L * fullTrajCovX θ nD * Lᵀ) * D⁻¹ * L := by simp only [Matrix.mul_assoc]
        _ = L := by rw [hS, Matrix.mul_nonsing_inv D hDdet, Matrix.one_mul]
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hLdet, Matrix.one_mul] using
      congrArg (L⁻¹ * ·) h1
  rw [hSinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  dsimp only [D]; rw [stateInnovCovOf_inv hθ.1 hθ.2.1 nD, stateInnovCovOf_quad]
private lemma stateDiffMat_mulVec_fullTrajMeanX_sub {nu ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {nD : ℕ} {θ : ParamSpace nx nu ny}
    (u : Fin nD → nu → ℝ) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :
    (∀ i, (stateDiffMat θ.matA nD *ᵥ (x.ofLp - fullTrajMeanX θ u)) (0, i) =
      x.ofLp (0, i) - θ.meanX0 i) ∧
    (∀ t : Fin nD, ∀ i, (stateDiffMat θ.matA nD *ᵥ (x.ofLp - fullTrajMeanX θ u)) (t.succ, i) =
      x.ofLp (t.succ, i) - (θ.matM *ᵥ augDynReg (fun j ↦ x.ofLp (t.castSucc, j)) (u t)) i) := by
  refine ⟨fun i ↦ ?_, fun t i ↦ ?_⟩
  · rw [stateDiffMat_mulVec_zero]; simp [fullTrajMeanX_apply, finStateMeanAt_zero]
  · rw [stateDiffMat_mulVec_succ, ParamSpace.matM_def, packMatM_mulVec_augDynReg]
    have hrec := finStateMeanAt_succ θ u t
    have hfun : (fun j ↦ (x.ofLp - fullTrajMeanX θ u) (t.castSucc, j)) =
        (fun j ↦ x.ofLp (t.castSucc, j)) - finStateMeanAt θ u t.1 := by
      ext j; simp [fullTrajMeanX_apply, Fin.val_castSucc]
    have hsub2 : (θ.matA *ᵥ fun j ↦ (x.ofLp - fullTrajMeanX θ u) (t.castSucc, j)) i =
        (θ.matA *ᵥ fun j ↦ x.ofLp (t.castSucc, j)) i - (θ.matA *ᵥ finStateMeanAt θ u t.1) i := by
      rw [hfun, Matrix.mulVec_sub]; rfl
    rw [hsub2]; simp only [Pi.sub_apply, fullTrajMeanX_apply, Fin.val_succ, hrec, Pi.add_apply]
    ring
end StateChainFactorization
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
private lemma completeDataCov_det {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (completeDataCov θ u).det = θ.covX0.det * θ.covW.det ^ nD * θ.covV.det ^ nD := by
  rw [completeDataCov_def, marginalCovY_def, ← fullObsBlockDiag_mul_fullTrajCovX_mul_transpose]
  let Sx := fullTrajCovX θ nD; let H := fullObsBlockDiag θ u
  have hSx : Sx.PosDef := fullTrajCovX_posDef hθ nD; let _ := hSx.isUnit.invertible
  have hinv_cancel : (H * Sx) * Sx⁻¹ * (Sx * Hᵀ) = H * Sx * Hᵀ := by
    rw [Matrix.mul_assoc H Sx Sx⁻¹, Matrix.mul_nonsing_inv Sx
      ((Matrix.isUnit_iff_isUnit_det Sx).mp hSx.isUnit), Matrix.mul_one, ← Matrix.mul_assoc]
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hinv_cancel, add_sub_cancel_left,
    fullTrajCovX_det, trajCovY_def, one_kronecker_det, Fintype.card_fin, mul_assoc]
private lemma completeDataCov_inv_quad {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :
    let d := (EuclideanSpace.sumEquivProd.symm (x, stackEuc y) - completeDataMean θ u).ofLp
    d ⬝ᵥ ((completeDataCov θ u)⁻¹ *ᵥ d) =
      ((fun i ↦ x.ofLp (0, i)) - θ.meanX0) ⬝ᵥ (θ.covX0⁻¹ *ᵥ ((fun i ↦ x.ofLp (0, i)) - θ.meanX0)) +
      ∑ t : Fin nD, (y t - θ.matN *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i))) ⬝ᵥ
        (θ.covV⁻¹ *ᵥ (y t - θ.matN *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))) +
      ∑ t : Fin nD, ((fun i ↦ x.ofLp (t.succ, i)) -
        θ.matM *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t)) ⬝ᵥ
        (θ.covW⁻¹ *ᵥ ((fun i ↦ x.ofLp (t.succ, i)) -
          θ.matM *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))) := by
  intro d; let Sx := fullTrajCovX θ nD; let H := fullObsBlockDiag θ u; let Sy := trajCovY θ nD
  have hSx : Sx.PosDef := fullTrajCovX_posDef hθ nD; have hSy : Sy.PosDef := trajCovY_posDef hθ nD
  have hSy_inv : Sy⁻¹ = (1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ θ.covV⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      change trajCovY θ nD * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ θ.covV⁻¹) = 1
      rw [trajCovY_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_nonsing_inv θ.covV ((Matrix.isUnit_iff_isUnit_det _).mp hθ.2.2.isUnit),
        Matrix.one_kronecker_one]
  let I₁ : Matrix (Fin (nD + 1) × nx) (Fin (nD + 1) × nx) ℝ := 1
  let I₂ : Matrix (Fin nD × ny) (Fin nD × ny) ℝ := 1
  let L := Matrix.fromBlocks I₁ 0 H I₂; let Linv := Matrix.fromBlocks I₁ 0 (-H) I₂
  let Dinv := Matrix.fromBlocks Sx⁻¹ 0 0 Sy⁻¹
  have hLinvL : Linv * L = 1 := by
    dsimp only [L, Linv, I₁, I₂]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hLLinv : L * Linv = 1 := by
    dsimp only [L, Linv, I₁, I₂]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hL_decomp : L * Matrix.fromBlocks Sx 0 0 Sy * Lᵀ = completeDataCov θ u := by
    dsimp only [L, I₁, I₂]; rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, completeDataCov_def, marginalCovY_def,
      ← fullObsBlockDiag_mul_fullTrajCovX_mul_transpose]; simp [Sx, H, Sy]
  have hCinv : (completeDataCov θ u)⁻¹ = Linvᵀ * Dinv * Linv := Matrix.inv_eq_right_inv <| by
    have hLt : Lᵀ * Linvᵀ = 1 := by rw [← Matrix.transpose_mul, hLinvL, Matrix.transpose_one]
    have hDmul : Matrix.fromBlocks Sx 0 0 Sy * Dinv = 1 := by
      dsimp only [Dinv]; rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSx.isUnit),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSy.isUnit),
        Matrix.fromBlocks_one]
    have h1 : Linv * (completeDataCov θ u * (Linvᵀ * Dinv * Linv)) = Linv := by
      calc Linv * (completeDataCov θ u * (Linvᵀ * Dinv * Linv))
          = (Linv * L) * (Matrix.fromBlocks Sx 0 0 Sy * (Lᵀ * Linvᵀ) * Dinv) * Linv := by
              rw [← hL_decomp]; simp only [Matrix.mul_assoc]
        _ = Linv := by rw [hLinvL, Matrix.one_mul, hLt, Matrix.mul_one, hDmul, Matrix.one_mul]
    simpa only [← Matrix.mul_assoc, hLLinv, Matrix.one_mul] using congrArg (L * ·) h1
  let d₁ := x.ofLp - fullTrajMeanX θ u; let d₂ := stackVec y - marginalMeanY θ u
  have hd_eq : d = Sum.elim d₁ d₂ := by
    ext (p | q); · rfl
    · change y q.1 q.2 - marginalMeanY θ u q = _; rfl
  have hLinv_d : Linv *ᵥ d = Sum.elim d₁ (d₂ - H *ᵥ d₁) := by
    rw [hd_eq]; dsimp only [Linv, I₁, I₂]; rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, Matrix.neg_mulVec]; congr 1; abel
  let rVec := fun t : Fin nD ↦ y t - θ.matN *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i))
  have hd₂_sub : d₂ - H *ᵥ d₁ = stackVec rVec := by
    ext ⟨t, i⟩; have hmean : marginalMeanY θ u (t, i) =
        (θ.xiAt (u t) *ᵥ finStateMeanAt θ u t.1 + θ.matD *ᵥ u t) i := by
      rw [marginalMeanY_def]; simp only [Pi.add_apply, obsBlockDiag_mulVec_apply, trajMeanX_apply,
        feedthroughBlockDiag_mulVec_stackVec]
    have hHd : (H *ᵥ d₁) (t, i) = (θ.xiAt (u t) *ᵥ fun j ↦ x.ofLp (t.castSucc, j)) i -
        (θ.xiAt (u t) *ᵥ finStateMeanAt θ u t.1) i := by
      have h1 : (fun j ↦ d₁ (t.castSucc, j)) =
          (fun j ↦ x.ofLp (t.castSucc, j)) - finStateMeanAt θ u t.1 := by
        ext j; simp [d₁, fullTrajMeanX_apply, Fin.val_castSucc]
      dsimp only [H]; rw [fullObsBlockDiag_mulVec_apply, h1, Matrix.mulVec_sub]; rfl
    simp only [rVec, Pi.sub_apply, d₂, stackVec_apply, hmean, hHd, ParamSpace.matN_def,
      packMatN_mulVec_augObsReg, ParamSpace.xiAt_def, Pi.add_apply]; ring
  have hsum_dot (u₁ v₁ : Fin (nD + 1) × nx → ℝ) (u₂ v₂ : Fin nD × ny → ℝ) :
      Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hCinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hLinv_d]
  dsimp only [Dinv]; rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
  rw [hsum_dot]; dsimp only [Sx, d₁]; rw [fullTrajCovX_inv_mulVec hθ nD]
  have hdiff := stateDiffMat_mulVec_fullTrajMeanX_sub (θ := θ) u x
  simp_rw [funext hdiff.1, fun t ↦ funext (hdiff.2 t)]
  have hy_eq : (d₂ - H *ᵥ d₁) ⬝ᵥ (Sy⁻¹ *ᵥ (d₂ - H *ᵥ d₁)) =
      ∑ t : Fin nD, rVec t ⬝ᵥ (θ.covV⁻¹ *ᵥ rVec t) := by
    rw [hd₂_sub, hSy_inv]; simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, stackVec_apply]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [Finset.sum_eq_single t] <;> [simp [rVec]; (intro s _ hs; simp [hs.symm]); simp]
  rw [hy_eq]; exact add_right_comm _ _ _
/-- Strict positivity of `completeDataPDF` at all `θ ∈ FeasibleParams nx nu ny`. -/
theorem completeDataPDF_pos {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ)
    (z : EuclideanSpace ℝ ((Fin (nD + 1) × nx) ⊕ (Fin nD × ny))) : 0 < completeDataPDF θ u z := by
  rw [completeDataPDF_def]; exact TauCeti.Probability.multivariateGaussianPDFReal_pos
    (completeDataCov_posDef hθ u).det_pos _ z
/-- **Markov Factorization of Log Complete-Data Density**: decomposes
$\log p(\mathbf{x}, \mathbf{y} \mid \theta, \mathbf{u})$ for $\theta \in \Theta$ into
initial-state, observation, and state-transition quadratic terms. -/
theorem log_completeDataPDF_eq_markov {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :
    Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y))) =
      -(((nD + 1) * Fintype.card nx + nD * Fintype.card ny : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2) * Real.log θ.covX0.det - ((nD : ℝ) / 2) * Real.log θ.covV.det -
        ((nD : ℝ) / 2) * Real.log θ.covW.det - (1 / 2) * (θ.covX0⁻¹ * Matrix.vecMulVec
          ((fun i ↦ x.ofLp (0, i)) - θ.meanX0) ((fun i ↦ x.ofLp (0, i)) - θ.meanX0)).trace -
        (1 / 2) * ∑ t : Fin nD, (θ.covV⁻¹ * Matrix.vecMulVec
          (y t - θ.matN *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
          (y t - θ.matN *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))).trace -
        (1 / 2) * ∑ t : Fin nD, (θ.covW⁻¹ * Matrix.vecMulVec ((fun i ↦ x.ofLp (t.succ, i)) -
            θ.matM *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
          ((fun i ↦ x.ofLp (t.succ, i)) -
            θ.matM *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))).trace := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdetC : 0 < (completeDataCov θ u).det := (completeDataCov_posDef hθ u).det_pos
  have hdetX0 : 0 < θ.covX0.det := hθ.1.det_pos; have hdetW : 0 < θ.covW.det := hθ.2.1.det_pos
  have hdetV : 0 < θ.covV.det := hθ.2.2.det_pos
  rw [completeDataPDF_def, TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hdetC _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hdetC _).ne',
    Real.log_rpow h2pi, Real.log_rpow hdetC, Real.log_exp, inner_toEuclideanLin_eq_dot',
    completeDataCov_inv_quad hθ u y x, completeDataCov_det hθ u,
    Real.log_mul (mul_pos hdetX0 (pow_pos hdetW nD)).ne' (pow_pos hdetV nD).ne',
    Real.log_mul hdetX0.ne' (pow_pos hdetW nD).ne', Real.log_pow, Real.log_pow]
  simp only [trace_mul_vecMulVec_self, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one]; ring
end MarkovFactorization
/-! ### 2. EM Auxiliary Function $Q$, Cross-Entropy & Gibbs (`sec_05_EM.tex:195–285`) -/
section EMDecompositionAndGibbs
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
/-- Expected complete-data log-likelihood auxiliary function $Q(\theta \mid \hat{\theta}_k)$. -/
def emQ {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
    Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y)))
    ∂posteriorStateLaw θhat u y
/-- Posterior cross-entropy functional $I(\theta \mid \hat{\theta}_k)$ under
`posteriorStateLaw θhat u y`. -/
def emCrossEntropy {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) : ℝ :=
  -∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
    Real.log (posteriorStatePDF θ u y x) ∂posteriorStateLaw θhat u y
theorem emQ_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) : emQ θhat u y θ =
      ∫ x, Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y)))
        ∂posteriorStateLaw θhat u y := rfl
theorem emCrossEntropy_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) : emCrossEntropy θhat u y θ =
      -∫ x, Real.log (posteriorStatePDF θ u y x) ∂posteriorStateLaw θhat u y := rfl
private lemma memLp_augObsReg_posteriorStateLaw {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (t : Fin nD) (k : (nx ⊕ (nu × nx)) ⊕ nu) :
    MemLp (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      augObsReg (u t) (fun j ↦ x.ofLp (t.castSucc, j)) k) 2 (posteriorStateLaw θhat u y) := by
  rcases k with ((j | ⟨a, j⟩) | c) <;>
    simp only [augObsReg_def, augObsStateReg_def, Sum.elim_inl, Sum.elim_inr, kroneckerVec_apply]
  · exact memLp_coord_posteriorStateLaw θhat u y (t.castSucc, j)
  · exact (memLp_coord_posteriorStateLaw θhat u y (t.castSucc, j)).const_mul (u t a)
  · exact memLp_const (u t c)
private lemma memLp_augDynReg_posteriorStateLaw {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (t : Fin nD) (k : nx ⊕ nu) :
    MemLp (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      augDynReg (fun j ↦ x.ofLp (t.castSucc, j)) (u t) k) 2 (posteriorStateLaw θhat u y) := by
  rcases k with j | c <;> simp only [augDynReg_def, Sum.elim_inl, Sum.elim_inr]
  · exact memLp_coord_posteriorStateLaw θhat u y (t.castSucc, j)
  · exact memLp_const (u t c)
private lemma memLp_obsRes_posteriorStateLaw {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) (t : Fin nD) (i : ny) :
    MemLp (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      (y t - N *ᵥ augObsReg (u t) (fun j ↦ x.ofLp (t.castSucc, j))) i) 2
      (posteriorStateLaw θhat u y) := by
  refine (memLp_const (y t i)).sub ?_; simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_augObsReg_posteriorStateLaw θhat u y t k).const_mul (N i k)
private lemma memLp_dynRes_posteriorStateLaw {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (M : Matrix nx (nx ⊕ nu) ℝ) (t : Fin nD) (i : nx) :
    MemLp (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦ ((fun j ↦ x.ofLp (t.succ, j)) -
        M *ᵥ augDynReg (fun j ↦ x.ofLp (t.castSucc, j)) (u t)) i) 2
      (posteriorStateLaw θhat u y) := by
  refine (memLp_coord_posteriorStateLaw θhat u y (t.succ, i)).sub ?_
  simp only [Matrix.mulVec, dotProduct]; exact memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_augDynReg_posteriorStateLaw θhat u y t k).const_mul (M i k)
private lemma integrable_quad_posteriorStateLaw {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (f : EuclideanSpace ℝ (Fin (nD + 1) × nx) → α → ℝ)
    (hf : ∀ i, MemLp (fun x ↦ f x i) 2 (posteriorStateLaw θhat u y)) :
    Integrable (fun x ↦ (M * Matrix.vecMulVec (f x) (f x)).trace) (posteriorStateLaw θhat u y) := by
  simp_rw [trace_mul_vecMulVec_self]; simp only [dotProduct, Matrix.mulVec]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (hf i).integrable_mul (memLp_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul (M i j))
/-- Integrability of `x ↦ Real.log (completeDataPDF θ u (x, y))` under `posteriorStateLaw θhat u y`
for all `θ ∈ FeasibleParams nx nu ny`. -/
theorem integrable_log_completeDataPDF_posteriorStateLaw {nD : ℕ}
    (θhat : ParamSpace nx nu ny) {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y))))
      (posteriorStateLaw θhat u y) := by
  rw [funext (log_completeDataPDF_eq_markov hθ u y)]
  have hint0 := integrable_quad_posteriorStateLaw θhat u y θ.covX0⁻¹
    (fun x i ↦ x.ofLp (0, i) - θ.meanX0 i)
    (fun i ↦ (memLp_coord_posteriorStateLaw θhat u y (0, i)).sub (memLp_const (θ.meanX0 i)))
  have hintV := integrable_finsetSum Finset.univ fun t _ ↦
    integrable_quad_posteriorStateLaw θhat u y θ.covV⁻¹ _
      (memLp_obsRes_posteriorStateLaw θhat u y θ.matN t)
  have hintW := integrable_finsetSum Finset.univ fun t _ ↦
    integrable_quad_posteriorStateLaw θhat u y θ.covW⁻¹ _
      (memLp_dynRes_posteriorStateLaw θhat u y θ.matM t)
  exact (((integrable_const _).sub (hint0.const_mul _)).sub (hintV.const_mul _)).sub
    (hintW.const_mul _)
private lemma log_completeDataPDF_eq_add {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :
    Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y))) =
      Real.log (posteriorStatePDF θ u y x) + Real.log (marginalLikelihood θ u y) := by
  have hpost_pos : 0 < posteriorStatePDF θ u y x := by
    rw [posteriorStatePDF_def]; exact TauCeti.Probability.multivariateGaussianPDFReal_pos
      (posteriorStateCov_posDef hθ u).det_pos _ x
  rw [completeDataPDF_eq_posteriorStatePDF_mul hθ u y x,
    Real.log_mul hpost_pos.ne' (marginalLikelihood_pos hθ u y).ne']
/-- Integrability of `x ↦ Real.log (posteriorStatePDF θ u y x)` under `posteriorStateLaw θhat u y`
for all `θ ∈ FeasibleParams nx nu ny`. -/
theorem integrable_log_posteriorStatePDF_posteriorStateLaw {nD : ℕ}
    (θhat : ParamSpace nx nu ny) {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      Real.log (posteriorStatePDF θ u y x)) (posteriorStateLaw θhat u y) := by
  have hsub : (fun x ↦ Real.log (posteriorStatePDF θ u y x)) = fun x ↦
      Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y))) -
        Real.log (marginalLikelihood θ u y) :=
    funext fun x ↦ eq_sub_of_add_eq (log_completeDataPDF_eq_add hθ u y x).symm
  rw [hsub]
  exact (integrable_log_completeDataPDF_posteriorStateLaw θhat hθ u y).sub (integrable_const _)
/-- **Log-Likelihood EM Decomposition**:
$\log p(\mathbf{y} \mid \theta, \mathbf{u}) = Q(\theta \mid \hat{\theta}) + I(\theta \mid
\hat{\theta})$ for all $\theta \in \Theta$ and $\hat{\theta} \in \mathbb{V}$. -/
theorem log_marginalLikelihood_eq_emQ_add_emCrossEntropy {nD : ℕ}
    (θhat : ParamSpace nx nu ny) {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Real.log (marginalLikelihood θ u y) = emQ θhat u y θ + emCrossEntropy θhat u y θ := by
  have hint_c := integrable_log_completeDataPDF_posteriorStateLaw θhat hθ u y
  have hint_p := integrable_log_posteriorStatePDF_posteriorStateLaw θhat hθ u y
  have heq : (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y))) -
        Real.log (posteriorStatePDF θ u y x)) = fun _ ↦ Real.log (marginalLikelihood θ u y) :=
    funext fun x ↦ sub_eq_of_eq_add' (log_completeDataPDF_eq_add hθ u y x)
  have hint_eq := integral_sub hint_c hint_p
  change ∫ x, (Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y))) -
      Real.log (posteriorStatePDF θ u y x)) ∂posteriorStateLaw θhat u y = _ at hint_eq
  rw [heq, integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul] at hint_eq
  rw [emQ_def, emCrossEntropy_def]; linarith
/-- **EM Log-Likelihood Difference Identity** expressing
$\log p(\mathbf{y} \mid \theta, \mathbf{u}) - \log p(\mathbf{y} \mid \hat{\theta}, \mathbf{u})$
via differences of $Q$ and $I$ for $\theta, \hat{\theta} \in \Theta$. -/
theorem log_marginalLikelihood_sub_eq {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Real.log (marginalLikelihood θ u y) - Real.log (marginalLikelihood θhat u y) =
      (emQ θhat u y θ - emQ θhat u y θhat) +
        (emCrossEntropy θhat u y θ - emCrossEntropy θhat u y θhat) := by
  rw [log_marginalLikelihood_eq_emQ_add_emCrossEntropy θhat hθ u y,
    log_marginalLikelihood_eq_emQ_add_emCrossEntropy θhat hθhat u y]; ring
private lemma integrable_multivariateGaussianPDFReal_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  by_contra h; linarith [integral_undef h, integral_multivariateGaussianPDFReal_eq_one m hS]
/-- **Gibbs' Inequality**: $I(\hat{\theta} \mid \hat{\theta}) \le I(\theta \mid \hat{\theta})$
for all $\theta, \hat{\theta} \in \Theta$. -/
theorem emCrossEntropy_self_le {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    emCrossEntropy θhat u y θhat ≤ emCrossEntropy θhat u y θ := by
  let ρ := TauCeti.Probability.multivariateGaussianPDF
    (posteriorStateMean θhat u y) (posteriorStateCov θhat u)
  let pHat := posteriorStatePDF θhat u y; let pTh := posteriorStatePDF θ u y
  let μhat := posteriorStateLaw θhat u y
  have hlaw : μhat = volume.withDensity ρ := by
    dsimp only [μhat]; rw [posteriorStateLaw_def]
    exact TauCeti.Probability.multivariateGaussian_eq_withDensity
      (posteriorStateCov_posDef hθhat u) _
  have hρ_meas : Measurable ρ := TauCeti.Probability.measurable_multivariateGaussianPDF _ _
  have hρ_lt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (nD + 1) × nx))), ρ x < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _
  have hp_hat (x) : 0 < pHat x := by
    dsimp only [pHat]; rw [posteriorStatePDF_def]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos
      (posteriorStateCov_posDef hθhat u).det_pos _ x
  have hp_th (x) : 0 < pTh x := by
    dsimp only [pTh]; rw [posteriorStatePDF_def]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos
      (posteriorStateCov_posDef hθ u).det_pos _ x
  have htoReal : (fun x ↦ (ρ x).toReal • (pTh x / pHat x)) = pTh := by
    ext x; dsimp only [ρ, pHat]
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF, ← posteriorStatePDF_def,
      smul_eq_mul, mul_div_cancel₀ _ (hp_hat x).ne']
  have hpdf_eq : pTh = TauCeti.Probability.multivariateGaussianPDFReal
      (posteriorStateMean θ u y) (posteriorStateCov θ u) := funext (posteriorStatePDF_def θ u y)
  have hint_r : Integrable (fun x ↦ pTh x / pHat x) μhat := by
    rw [hlaw, integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt, htoReal, hpdf_eq]
    exact integrable_multivariateGaussianPDFReal_volume _ (posteriorStateCov_posDef hθ u)
  have hratio_eq : ∫ x, (pTh x / pHat x) ∂μhat = 1 := by
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt, htoReal, hpdf_eq]
    exact integral_multivariateGaussianPDFReal_eq_one _ (posteriorStateCov_posDef hθ u)
  have hint_hat := integrable_log_posteriorStatePDF_posteriorStateLaw θhat hθhat u y
  have hint_th := integrable_log_posteriorStatePDF_posteriorStateLaw θhat hθ u y
  have hle (x) : Real.log (pTh x) - Real.log (pHat x) ≤ pTh x / pHat x - 1 := by
    rw [← Real.log_div (hp_th x).ne' (hp_hat x).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hp_th x) (hp_hat x))
  have hint_le := integral_mono (hint_th.sub hint_hat) (hint_r.sub (integrable_const (1 : ℝ))) hle
  have h1 := integral_sub hint_th hint_hat
  have h2 := integral_sub hint_r (integrable_const (1 : ℝ))
  dsimp only [Pi.sub_apply] at hint_le h1 h2
  rw [h1, h2, hratio_eq, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul, sub_self] at hint_le
  rw [emCrossEntropy_def, emCrossEntropy_def]; linarith
/-- **EM Monotonicity Lower Bound**:
$Q(\theta \mid \hat{\theta}) - Q(\hat{\theta} \mid \hat{\theta}) \le
\log p(\mathbf{y} \mid \theta, \mathbf{u}) - \log p(\mathbf{y} \mid \hat{\theta}, \mathbf{u})$
for all $\theta, \hat{\theta} \in \Theta$. -/
theorem emQ_sub_le_log_marginalLikelihood_sub {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : emQ θhat u y θ - emQ θhat u y θhat ≤
      Real.log (marginalLikelihood θ u y) - Real.log (marginalLikelihood θhat u y) := by
  linarith [log_marginalLikelihood_sub_eq hθhat hθ u y, emCrossEntropy_self_le hθhat hθ u y]
end EMDecompositionAndGibbs
/-! ### 3. Expected Residual Gram Functions $F_k, G_k, H_k$, Surrogate $J_k$ & Proposition 2 -/
section EMGramAndProposition2
private def piToMatCLE (α β : Type*) : (α → β → ℝ) ≃L[ℝ] Matrix α β ℝ :=
  { toFun := Matrix.of, invFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    continuous_toFun := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i),
    continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j }
private lemma integral_mat_apply {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {μ : Measure Ω} {F : Ω → Matrix α β ℝ} (hF : ∀ r c, Integrable (fun ω ↦ F ω r c) μ)
    (r : α) (c : β) : (∫ ω, F ω ∂μ) r c = ∫ ω, F ω r c ∂μ := by
  let G : Ω → α → β → ℝ := fun ω i j ↦ F ω i j
  have hG : Integrable G μ := integrable_pi_iff.mpr fun i ↦ integrable_pi_iff.mpr fun j ↦ hF i j
  have hM : (∫ ω, F ω ∂μ) = piToMatCLE α β (∫ ω, G ω ∂μ) := (piToMatCLE α β).integral_comp_comm G
  have hrc : (∫ ω, F ω ∂μ) r c = ((ContinuousLinearMap.proj (R := ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) r)) (∫ ω, G ω ∂μ) := congrFun (congrFun hM r) c
  exact hrc.trans (ContinuousLinearMap.integral_comp_comm _ hG).symm
private lemma integral_sub_sub_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) : (∫ ω, (a ω - b ω - c ω + d ω) ∂μ) =
      (∫ ω, a ω ∂μ) - (∫ ω, b ω ∂μ) - (∫ ω, c ω ∂μ) + (∫ ω, d ω ∂μ) := by
  have h1 := integral_add ((ha.sub hb).sub hc) hd; have h2 := integral_sub (ha.sub hb) hc
  have h3 := integral_sub ha hb
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3; rw [h1, h2, h3]
private lemma integral_sub_sub_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) : (∫ ω, (a ω - b ω - c ω - d ω) ∂μ) =
      (∫ ω, a ω ∂μ) - (∫ ω, b ω ∂μ) - (∫ ω, c ω ∂μ) - (∫ ω, d ω ∂μ) := by
  have h1 := integral_sub ((ha.sub hb).sub hc) hd; have h2 := integral_sub (ha.sub hb) hc
  have h3 := integral_sub ha hb; dsimp only [Pi.sub_apply] at h1 h2 h3; rw [h1, h2, h3]
private lemma trace_mul_finsetSum {α ι : Type*} [Fintype α] (s : Finset ι)
    (A : Matrix α α ℝ) (f : ι → Matrix α α ℝ) :
    (∑ t ∈ s, (A * f t).trace) = (A * ∑ t ∈ s, f t).trace := by
  rw [Finset.mul_sum]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm
private lemma integrable_trace_const_mul {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} (A : Matrix α α ℝ) (F : Ω → Matrix α α ℝ)
    (hF : ∀ r c, Integrable (fun ω ↦ F ω r c) μ) : Integrable (fun ω ↦ (A * F ω).trace) μ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF j i).const_mul (A i j)
private lemma integral_trace_mul_eq {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} (A : Matrix α α ℝ) (F : Ω → Matrix α α ℝ)
    (hF : ∀ r c, Integrable (fun ω ↦ F ω r c) μ) :
    ∫ ω, (A * F ω).trace ∂μ = (A * ∫ ω, F ω ∂μ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF j i).const_mul (A i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hF j i).const_mul (A i j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_mat_apply hF j i]
private lemma integral_symm_of_forall_symm {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} {F : Ω → Matrix α α ℝ} (hF : ∀ r c, Integrable (fun ω ↦ F ω r c) μ)
    (hsym : ∀ ω r c, F ω c r = F ω r c) : (∫ ω, F ω ∂μ)ᵀ = ∫ ω, F ω ∂μ := by
  ext r c; rw [Matrix.transpose_apply, integral_mat_apply hF c r, integral_mat_apply hF r c]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hsym ω r c)
private lemma vecMulVec_sub_self {α β : Type*} [Fintype β] (v : α → ℝ) (L : Matrix α β ℝ)
    (w : β → ℝ) : Matrix.vecMulVec (v - L *ᵥ w) (v - L *ᵥ w) =
      Matrix.vecMulVec v v - Matrix.vecMulVec v w * Lᵀ - L * (Matrix.vecMulVec v w)ᵀ +
        L * Matrix.vecMulVec w w * Lᵀ := by
  have hb (a b c d : α → ℝ) : Matrix.vecMulVec (a - b) (c - d) =
      Matrix.vecMulVec a c - Matrix.vecMulVec a d - Matrix.vecMulVec b c +
        Matrix.vecMulVec b d := by ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hr (u : α → ℝ) : Matrix.vecMulVec u (L *ᵥ w) = Matrix.vecMulVec u w * Lᵀ := by
    ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hl (u : α → ℝ) : Matrix.vecMulVec (L *ᵥ w) u = L * (Matrix.vecMulVec u w)ᵀ := by
    ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlw : Matrix.vecMulVec (L *ᵥ w) w = L * Matrix.vecMulVec w w := by
    ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hb, hr v, hl v, hr (L *ᵥ w), hlw]
private lemma mat_mul_sum {α β γ ι : Type*} [Fintype β] (s : Finset ι)
    (L : Matrix α β ℝ) (f : ι → Matrix β γ ℝ) : L * (∑ t ∈ s, f t) = ∑ t ∈ s, L * f t := by
  ext i k; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
private lemma sum_mat_mul {α β γ ι : Type*} [Fintype β] (s : Finset ι)
    (f : ι → Matrix α β ℝ) (R : Matrix β γ ℝ) : (∑ t ∈ s, f t) * R = ∑ t ∈ s, f t * R := by
  ext i k; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
private lemma integral_mat_mul_const {Ω α γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype γ]
    {μ : Measure Ω} (F : Ω → Matrix α γ ℝ) (hF : ∀ a b, Integrable (fun ω ↦ F ω a b) μ)
    (B : Matrix γ α ℝ) (r c : α) :
    Integrable (fun ω ↦ (F ω * B) r c) μ ∧ (∫ ω, (F ω * B) r c ∂μ) = ((∫ ω, F ω ∂μ) * B) r c := by
  simp only [Matrix.mul_apply]
  refine ⟨integrable_finsetSum Finset.univ fun b _ ↦ (hF r b).mul_const (B b c), ?_⟩
  rw [integral_finsetSum Finset.univ fun b _ ↦ (hF r b).mul_const (B b c)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_mul_const, integral_mat_apply hF]
private lemma integral_const_mul_mat {Ω α γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype γ]
    {μ : Measure Ω} (A : Matrix α γ ℝ) (F : Ω → Matrix γ α ℝ)
    (hF : ∀ a b, Integrable (fun ω ↦ F ω a b) μ) (r c : α) :
    Integrable (fun ω ↦ (A * F ω) r c) μ ∧ (∫ ω, (A * F ω) r c ∂μ) = (A * ∫ ω, F ω ∂μ) r c := by
  simp only [Matrix.mul_apply]
  refine ⟨integrable_finsetSum Finset.univ fun a _ ↦ (hF a c).const_mul (A r a), ?_⟩
  rw [integral_finsetSum Finset.univ fun a _ ↦ (hF a c).const_mul (A r a)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, integral_mat_apply hF]
private lemma integral_vecMulVec_sub_linear {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {μ : Measure Ω} {v : Ω → α → ℝ} {w : Ω → β → ℝ}
    (L : Matrix α β ℝ) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ) (hw : ∀ j, MemLp (fun ω ↦ w ω j) 2 μ) :
    ∫ ω, Matrix.vecMulVec (v ω - L *ᵥ w ω) (v ω - L *ᵥ w ω) ∂μ =
      (∫ ω, Matrix.vecMulVec (v ω) (v ω) ∂μ) - (∫ ω, Matrix.vecMulVec (v ω) (w ω) ∂μ) * Lᵀ -
        L * (∫ ω, Matrix.vecMulVec (v ω) (w ω) ∂μ)ᵀ +
        L * (∫ ω, Matrix.vecMulVec (w ω) (w ω) ∂μ) * Lᵀ := by
  have hmLp_res (i : α) : MemLp (fun ω ↦ (v ω - L *ᵥ w ω) i) 2 μ := by
    refine (hv i).sub ?_; simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun k _ ↦ (hw k).const_mul (L i k)
  have hIntRes (r c : α) :
      Integrable (fun ω ↦ Matrix.vecMulVec (v ω - L *ᵥ w ω) (v ω - L *ᵥ w ω) r c) μ :=
    (hmLp_res r).integrable_mul (hmLp_res c)
  have hIntVV (r c : α) : Integrable (fun ω ↦ Matrix.vecMulVec (v ω) (v ω) r c) μ :=
    (hv r).integrable_mul (hv c)
  have hIntVW (r : α) (c : β) : Integrable (fun ω ↦ Matrix.vecMulVec (v ω) (w ω) r c) μ :=
    (hv r).integrable_mul (hw c)
  have hIntWW (r c : β) : Integrable (fun ω ↦ Matrix.vecMulVec (w ω) (w ω) r c) μ :=
    (hw r).integrable_mul (hw c)
  have hIntVWT (a : β) (b : α) : Integrable (fun ω ↦ (Matrix.vecMulVec (v ω) (w ω))ᵀ a b) μ :=
    hIntVW b a
  have hVWT_eq : (∫ ω, (Matrix.vecMulVec (v ω) (w ω))ᵀ ∂μ) =
      (∫ ω, Matrix.vecMulVec (v ω) (w ω) ∂μ)ᵀ := by
    ext a b; rw [integral_mat_apply hIntVWT a b, Matrix.transpose_apply,
      integral_mat_apply hIntVW b a]; rfl
  have hIntLWW (r : α) (b : β) : Integrable (fun ω ↦ (L * Matrix.vecMulVec (w ω) (w ω)) r b) μ := by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦ (hIntWW a b).const_mul (L r a)
  have hLWW_eq : (∫ ω, L * Matrix.vecMulVec (w ω) (w ω) ∂μ) =
      L * ∫ ω, Matrix.vecMulVec (w ω) (w ω) ∂μ := by
    ext r b; rw [integral_mat_apply hIntLWW r b]; simp only [Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ fun a _ ↦ (hIntWW a b).const_mul (L r a)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, integral_mat_apply hIntWW]
  ext r c
  obtain ⟨hi1, he1⟩ := integral_mat_mul_const _ hIntVW Lᵀ r c
  obtain ⟨hi2, he2⟩ := integral_const_mul_mat L _ hIntVWT r c
  obtain ⟨hi3, he3⟩ := integral_mat_mul_const _ hIntLWW Lᵀ r c
  rw [integral_mat_apply hIntRes r c, funext fun ω ↦
    congrFun (congrFun (vecMulVec_sub_self (v ω) L (w ω)) r) c]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [integral_sub_sub_add (hIntVV r c) hi1 hi2 hi3, ← integral_mat_apply hIntVV r c,
    he1, he2, he3, hVWT_eq, hLWW_eq]
private lemma matrix_quad_completion_of_squares {α β : Type*} [Finite α] [Fintype β]
    [DecidableEq β] (C : Matrix α α ℝ) (B : Matrix α β ℝ) {A : Matrix β β ℝ} (hA : A.PosDef)
    (X : Matrix α β ℝ) : let X₀ := B * A⁻¹
    (C - B * X₀ᵀ - X₀ * Bᵀ + X₀ * A * X₀ᵀ = C - B * A⁻¹ * Bᵀ) ∧
      (C - B * Xᵀ - X * Bᵀ + X * A * Xᵀ = (C - B * A⁻¹ * Bᵀ) + (X - X₀) * A * (X - X₀)ᵀ) ∧
      (((X - X₀) * A * (X - X₀)ᵀ)).PosSemidef := by
  intro X₀; have hAsym : Aᵀ = A := hA.isHermitian.isSymm.eq
  have hAinvsym : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAsym]
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAinvA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hX0t : X₀ᵀ = A⁻¹ * Bᵀ := by dsimp [X₀]; rw [Matrix.transpose_mul, hAinvsym]
  have hX0A : X₀ * A = B := by dsimp [X₀]; rw [Matrix.mul_assoc, hAinvA, Matrix.mul_one]
  have h1 : C - B * X₀ᵀ - X₀ * Bᵀ + X₀ * A * X₀ᵀ = C - B * A⁻¹ * Bᵀ := by
    rw [hX0A, hX0t]; dsimp [X₀]; simp only [Matrix.mul_assoc]; abel
  have hexp : (X - X₀) * A * (X - X₀)ᵀ = X * A * Xᵀ - X * Bᵀ - B * Xᵀ + B * A⁻¹ * Bᵀ := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      hX0A, hX0t]
    have hXA : X * A * (A⁻¹ * Bᵀ) = X * Bᵀ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc X A A⁻¹, hAAinv, Matrix.mul_one]
    rw [hXA]; simp only [Matrix.mul_assoc]; abel
  refine ⟨h1, by rw [hexp]; abel, ?_⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.posSemidef.mul_mul_conjTranspose_same (X - X₀)
private lemma posDef_emGk_core {nu ny α : Type*} [Fintype nu] [Fintype ny] [Fintype α] {nD : ℕ}
    {u : Fin nD → nu → ℝ} {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y)
    (sReg : Fin nD → α → ℝ) (C : Matrix ny α ℝ) (D : Matrix ny nu ℝ)
    {Spsi : Matrix α α ℝ} (hSpsi : Spsi.PosDef) :
    ((∑ t : Fin nD, Matrix.vecMulVec (C *ᵥ sReg t + D *ᵥ u t - y t)
        (C *ᵥ sReg t + D *ᵥ u t - y t)) + C * Spsi * Cᵀ).PosDef := by
  let rt (t : Fin nD) := C *ᵥ sReg t + D *ᵥ u t - y t
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSpsi.isHermitian.isSymm.eq, Matrix.mul_assoc]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
    have hq1 : z ⬝ᵥ ((∑ t : Fin nD, Matrix.vecMulVec (rt t) (rt t)) *ᵥ z) =
        ∑ t : Fin nD, (rt t ⬝ᵥ z) ^ 2 := by
      simp only [Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hq2 : z ⬝ᵥ ((C * Spsi * Cᵀ) *ᵥ z) = (Cᵀ *ᵥ z) ⬝ᵥ (Spsi *ᵥ (Cᵀ *ᵥ z)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change z ⬝ᵥ ((∑ t : Fin nD, Matrix.vecMulVec (rt t) (rt t)) *ᵥ z) + _ > 0; rw [hq1, hq2]
    have hnn1 : 0 ≤ ∑ t : Fin nD, (rt t ⬝ᵥ z) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ (Cᵀ *ᵥ z) ⬝ᵥ (Spsi *ᵥ (Cᵀ *ᵥ z)) := by
      simpa using hSpsi.posSemidef.re_dotProduct_nonneg (Cᵀ *ᵥ z)
    refine lt_of_le_of_ne (add_nonneg hnn1 hnn2) fun h0 ↦ hz ?_
    have hC0 : Cᵀ *ᵥ z = 0 := by
      by_contra hne; linarith [show 0 < (Cᵀ *ᵥ z) ⬝ᵥ (Spsi *ᵥ (Cᵀ *ᵥ z)) by
        simpa using hSpsi.dotProduct_mulVec_pos hne]
    have hsum0 : ∑ t : Fin nD, (rt t ⬝ᵥ z) ^ 2 = 0 := le_antisymm (by linarith) hnn1
    let qio : nu ⊕ ny → ℝ := Sum.elim (Dᵀ *ᵥ z) (-z)
    have hqio0 : qio = 0 := (outputExcitation_iff_transpose_mulVec_eq_zero u y).mp hy qio <| by
      ext t; have ht0 : rt t ⬝ᵥ z = 0 := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 t (Finset.mem_univ t))
      have hCz : (C *ᵥ sReg t) ⬝ᵥ z = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC0,
          zero_dotProduct]
      have hDz : (D *ᵥ u t) ⬝ᵥ z = u t ⬝ᵥ (Dᵀ *ᵥ z) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      dsimp only [rt] at ht0; rw [sub_dotProduct, add_dotProduct, hCz, zero_add, hDz] at ht0
      simpa only [qio, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ioDataMatrix_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, Pi.zero_apply, ← sub_eq_add_neg] using ht0
    ext i; simpa using neg_eq_zero.mp (congrFun hqio0 (Sum.inr i))
/-- Output outer-product moment sum $Y = \sum_{t=0}^{n_D-1} y_t y_t^\top$. -/
def emOutputMoment {ny : Type*} {nD : ℕ} (y : Fin nD → ny → ℝ) : Matrix ny ny ℝ :=
  ∑ t : Fin nD, Matrix.vecMulVec (y t) (y t)
theorem emOutputMoment_def {ny : Type*} {nD : ℕ} (y : Fin nD → ny → ℝ) :
    emOutputMoment y = ∑ t : Fin nD, Matrix.vecMulVec (y t) (y t) := rfl
section CoreEMGramDefs
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
/-- Posterior initial-state Gram matrix $F_k(\mu_{x_0})$ under `posteriorStateLaw θhat u y`. -/
def emFk {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (mux0 : nx → ℝ) : Matrix nx nx ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
    Matrix.vecMulVec ((fun i ↦ x.ofLp (0, i)) - mux0) ((fun i ↦ x.ofLp (0, i)) - mux0)
    ∂posteriorStateLaw θhat u y
/-- Posterior observation Gram matrix $G_k(N)$ under `posteriorStateLaw θhat u y`. -/
def emGk {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) : Matrix ny ny ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx), (∑ t : Fin nD, Matrix.vecMulVec
      (y t - N *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
      (y t - N *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))) ∂posteriorStateLaw θhat u y
/-- Posterior dynamics Gram matrix $H_k(M)$ under `posteriorStateLaw θhat u y`. -/
def emHk {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (M : Matrix nx (nx ⊕ nu) ℝ) : Matrix nx nx ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx), (∑ t : Fin nD, Matrix.vecMulVec
      ((fun i ↦ x.ofLp (t.succ, i)) - M *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
      ((fun i ↦ x.ofLp (t.succ, i)) - M *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t)))
    ∂posteriorStateLaw θhat u y
/-- M-step surrogate objective $J_k(\theta)$ on `ParamSpace nx nu ny`. -/
def emJk {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : ℝ :=
  ((nD : ℝ) / 2) * Real.log θ.covV.det + (1 / 2) * Real.log θ.covX0.det +
    ((nD : ℝ) / 2) * Real.log θ.covW.det + (1 / 2) * (θ.covX0⁻¹ * emFk θhat u y θ.meanX0).trace +
    (1 / 2) * (θ.covV⁻¹ * emGk θhat u y θ.matN).trace +
    (1 / 2) * (θ.covW⁻¹ * emHk θhat u y θ.matM).trace
/-- Extended-real M-step surrogate cost $J_k : \mathbb{V} \to \overline{\mathbb{R}}$. -/
def emJkEReal {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : EReal := by
  classical exact if θ ∈ FeasibleParams nx nu ny then (emJk θhat u y θ : EReal) else ⊤
theorem emFk_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (mux0 : nx → ℝ) : emFk θhat u y mux0 = ∫ x, Matrix.vecMulVec ((fun i ↦ x.ofLp (0, i)) - mux0)
      ((fun i ↦ x.ofLp (0, i)) - mux0) ∂posteriorStateLaw θhat u y := rfl
theorem emGk_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) : emGk θhat u y N = ∫ x, (∑ t : Fin nD,
      Matrix.vecMulVec (y t - N *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
      (y t - N *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i))))
      ∂posteriorStateLaw θhat u y := rfl
theorem emHk_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (M : Matrix nx (nx ⊕ nu) ℝ) : emHk θhat u y M = ∫ x, (∑ t : Fin nD, Matrix.vecMulVec
      ((fun i ↦ x.ofLp (t.succ, i)) - M *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
      ((fun i ↦ x.ofLp (t.succ, i)) - M *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t)))
      ∂posteriorStateLaw θhat u y := rfl
theorem emJk_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : emJk θhat u y θ =
      ((nD : ℝ) / 2) * Real.log θ.covV.det + (1 / 2) * Real.log θ.covX0.det +
        ((nD : ℝ) / 2) * Real.log θ.covW.det +
        (1 / 2) * (θ.covX0⁻¹ * emFk θhat u y θ.meanX0).trace +
        (1 / 2) * (θ.covV⁻¹ * emGk θhat u y θ.matN).trace +
        (1 / 2) * (θ.covW⁻¹ * emHk θhat u y θ.matM).trace := rfl
@[simp, grind =] theorem emJkEReal_of_mem {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) : emJkEReal θhat u y θ = (emJk θhat u y θ : EReal) := by
  classical simp [emJkEReal, hθ]
@[simp, grind =] theorem emJkEReal_of_not_mem {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) {θ : ParamSpace nx nu ny}
    (hθ : θ ∉ FeasibleParams nx nu ny) : emJkEReal θhat u y θ = ⊤ := by
  classical simp [emJkEReal, hθ]
@[simp, grind =] theorem emFk_transpose {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (mux0 : nx → ℝ) : (emFk θhat u y mux0)ᵀ = emFk θhat u y mux0 := by
  rw [emFk_def]; refine integral_symm_of_forall_symm (fun r c ↦ ?_) fun _ _ _ ↦ mul_comm _ _
  exact ((memLp_coord_posteriorStateLaw θhat u y (0, r)).sub
    (memLp_const (mux0 r))).integrable_mul
    ((memLp_coord_posteriorStateLaw θhat u y (0, c)).sub (memLp_const (mux0 c)))
@[simp, grind =] theorem emGk_transpose {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) :
    (emGk θhat u y N)ᵀ = emGk θhat u y N := by
  rw [emGk_def]; refine integral_symm_of_forall_symm (fun r c ↦ ?_) fun _ _ _ ↦ by
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  simp only [Matrix.sum_apply]; exact integrable_finsetSum Finset.univ fun t _ ↦
    (memLp_obsRes_posteriorStateLaw θhat u y N t r).integrable_mul
      (memLp_obsRes_posteriorStateLaw θhat u y N t c)
@[simp, grind =] theorem emHk_transpose {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (M : Matrix nx (nx ⊕ nu) ℝ) : (emHk θhat u y M)ᵀ = emHk θhat u y M := by
  rw [emHk_def]; refine integral_symm_of_forall_symm (fun r c ↦ ?_) fun _ _ _ ↦ by
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  simp only [Matrix.sum_apply]; exact integrable_finsetSum Finset.univ fun t _ ↦
    (memLp_dynRes_posteriorStateLaw θhat u y M t r).integrable_mul
      (memLp_dynRes_posteriorStateLaw θhat u y M t c)
/-- **Exact Identity Linking $Q(\theta \mid \hat{\theta})$ and $J_k(\theta)$**: for
$\theta \in \Theta$, $Q(\theta \mid \hat{\theta}) = -J_k(\theta) - \frac{(n_D + 1)n_x +
n_D n_y}{2} \log(2\pi)$. -/
theorem emQ_eq_neg_emJk_sub_const {nD : ℕ} (θhat : ParamSpace nx nu ny) {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    emQ θhat u y θ = -emJk θhat u y θ -
      (((nD + 1) * Fintype.card nx + nD * Fintype.card ny : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [emQ_def]; let c₀ : ℝ := -(((nD + 1) * Fintype.card nx + nD * Fintype.card ny : ℝ) / 2) *
      Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.covX0.det -
      ((nD : ℝ) / 2) * Real.log θ.covV.det - ((nD : ℝ) / 2) * Real.log θ.covW.det
  let FF (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : Matrix nx nx ℝ :=
    Matrix.vecMulVec ((fun i ↦ x.ofLp (0, i)) - θ.meanX0) ((fun i ↦ x.ofLp (0, i)) - θ.meanX0)
  let FG (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : Matrix ny ny ℝ := ∑ t : Fin nD,
    Matrix.vecMulVec (y t - θ.matN *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
      (y t - θ.matN *ᵥ augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
  let FH (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : Matrix nx nx ℝ := ∑ t : Fin nD,
    Matrix.vecMulVec
      ((fun i ↦ x.ofLp (t.succ, i)) - θ.matM *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
      ((fun i ↦ x.ofLp (t.succ, i)) - θ.matM *ᵥ augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
  have hmarkov : (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      Real.log (completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y)))) =
      fun x ↦ c₀ - (1 / 2) * (θ.covX0⁻¹ * FF x).trace -
        (1 / 2) * (θ.covV⁻¹ * FG x).trace - (1 / 2) * (θ.covW⁻¹ * FH x).trace := by
    ext x; rw [log_completeDataPDF_eq_markov hθ u y x, trace_mul_finsetSum, trace_mul_finsetSum]
  have hIntF (r c : nx) : Integrable (fun x ↦ FF x r c) (posteriorStateLaw θhat u y) :=
    ((memLp_coord_posteriorStateLaw θhat u y (0, r)).sub
      (memLp_const (θ.meanX0 r))).integrable_mul
      ((memLp_coord_posteriorStateLaw θhat u y (0, c)).sub (memLp_const (θ.meanX0 c)))
  have hIntG (r c : ny) : Integrable (fun x ↦ FG x r c) (posteriorStateLaw θhat u y) := by
    simp only [FG, Matrix.sum_apply]; exact integrable_finsetSum Finset.univ fun t _ ↦
      (memLp_obsRes_posteriorStateLaw θhat u y θ.matN t r).integrable_mul
        (memLp_obsRes_posteriorStateLaw θhat u y θ.matN t c)
  have hIntH (r c : nx) : Integrable (fun x ↦ FH x r c) (posteriorStateLaw θhat u y) := by
    simp only [FH, Matrix.sum_apply]; exact integrable_finsetSum Finset.univ fun t _ ↦
      (memLp_dynRes_posteriorStateLaw θhat u y θ.matM t r).integrable_mul
        (memLp_dynRes_posteriorStateLaw θhat u y θ.matM t c)
  rw [hmarkov, integral_sub_sub_sub (integrable_const c₀)
    ((integrable_trace_const_mul θ.covX0⁻¹ FF hIntF).const_mul (1 / 2 : ℝ))
    ((integrable_trace_const_mul θ.covV⁻¹ FG hIntG).const_mul (1 / 2 : ℝ))
    ((integrable_trace_const_mul θ.covW⁻¹ FH hIntH).const_mul (1 / 2 : ℝ)),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_trace_mul_eq θ.covX0⁻¹ FF hIntF, integral_trace_mul_eq θ.covV⁻¹ FG hIntG,
    integral_trace_mul_eq θ.covW⁻¹ FH hIntH]
  dsimp only [c₀, FF, FG, FH]; rw [← emFk_def, ← emGk_def, ← emHk_def, emJk_def]; ring
/-- Difference identity $Q(\theta \mid \hat{\theta}) - Q(\theta' \mid \hat{\theta}) =
-(J_k(\theta) - J_k(\theta'))$ on $\Theta$. -/
theorem emQ_sub_eq_neg_emJk_sub {nD : ℕ} (θhat : ParamSpace nx nu ny)
    {θ θ' : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (hθ' : θ' ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    emQ θhat u y θ - emQ θhat u y θ' = -(emJk θhat u y θ - emJk θhat u y θ') := by
  rw [emQ_eq_neg_emJk_sub_const θhat hθ u y, emQ_eq_neg_emJk_sub_const θhat hθ' u y]; ring
/-- **M-Step Maximization–Minimization Equivalence**: `θstar ∈ FeasibleParams` maximizes
`emQ θhat u y` on $\Theta$ if and only if it minimizes `emJk θhat u y` on $\Theta$. -/
theorem isMaxOn_emQ_iff_isMinOn_emJk {nD : ℕ} (θhat : ParamSpace nx nu ny)
    {θstar : ParamSpace nx nu ny} (hθstar : θstar ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    IsMaxOn (emQ θhat u y) (FeasibleParams nx nu ny) θstar ↔
      IsMinOn (emJk θhat u y) (FeasibleParams nx nu ny) θstar := by
  refine forall₂_congr fun θ hθ ↦ ?_
  change emQ θhat u y θ ≤ emQ θhat u y θstar ↔ emJk θhat u y θstar ≤ emJk θhat u y θ
  have hdiff := emQ_sub_eq_neg_emJk_sub θhat hθ hθstar u y
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Set equality between maximizers of `emQ` on $\Theta$ and minimizers of `emJk` on $\Theta$. -/
theorem argmax_emQ_eq_argmin_emJk {nD : ℕ} (θhat : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    {θ ∈ FeasibleParams nx nu ny | IsMaxOn (emQ θhat u y) (FeasibleParams nx nu ny) θ} =
      {θ ∈ FeasibleParams nx nu ny | IsMinOn (emJk θhat u y) (FeasibleParams nx nu ny) θ} := by
  ext θ; exact and_congr_right fun hθ ↦ isMaxOn_emQ_iff_isMinOn_emJk θhat hθ u y
/-- Minimizing `emJk` over $\Theta$ is equivalent to minimizing `emJkEReal` over $\mathbb{V}$. -/
theorem isMinOn_emJk_iff_isMinOn_emJkEReal_univ {nD : ℕ} (θhat : ParamSpace nx nu ny)
    {θstar : ParamSpace nx nu ny} (hθstar : θstar ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    IsMinOn (emJk θhat u y) (FeasibleParams nx nu ny) θstar ↔
      IsMinOn (emJkEReal θhat u y) Set.univ θstar := by
  refine ⟨fun hmin θ _ ↦ ?_, fun hmin θ hθ ↦ ?_⟩
  · by_cases hθ : θ ∈ FeasibleParams nx nu ny
    · change emJkEReal θhat u y θstar ≤ emJkEReal θhat u y θ
      rw [emJkEReal_of_mem θhat u y hθstar, emJkEReal_of_mem θhat u y hθ]
      exact EReal.coe_le_coe_iff.mpr (hmin hθ)
    · change emJkEReal θhat u y θstar ≤ emJkEReal θhat u y θ
      rw [emJkEReal_of_not_mem θhat u y hθ]; exact le_top
  · have hle : emJkEReal θhat u y θstar ≤ emJkEReal θhat u y θ := hmin (Set.mem_univ θ)
    rw [emJkEReal_of_mem θhat u y hθstar, emJkEReal_of_mem θhat u y hθ] at hle
    exact EReal.coe_le_coe_iff.mp hle
/-- Dynamics cross-moment matrix built from smoothed RTS means, covariances, and lag-one gains.
-/
def emCrossM {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Matrix nx (nx ⊕ nu) ℝ :=
  ∑ t : Fin nD, packMatM (Matrix.vecMulVec (rtsMean θhat u y t.succ) (rtsMean θhat u y t.castSucc) +
    rtsCov θhat u t.succ * (rtsGain θhat u t)ᵀ) (Matrix.vecMulVec (rtsMean θhat u y t.succ) (u t))
/-- Next-state second-moment sum $\sum_{t=0}^{n_D-1} (\hat{x}_{t+1\mid n_D}
\hat{x}_{t+1\mid n_D}^\top + P_{t+1\mid n_D})$. -/
def emNextStateMoment {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Matrix nx nx ℝ := ∑ t : Fin nD,
  (Matrix.vecMulVec (rtsMean θhat u y t.succ) (rtsMean θhat u y t.succ) + rtsCov θhat u t.succ)
/-- Observation cross-moment matrix $\Pi^\top = \sum_{t=0}^{n_D-1} y_t z_t^\top$ evaluated at
the RTS smoothed means. -/
def emCrossN {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ :=
  ∑ t : Fin nD, Matrix.vecMulVec (y t) (augObsReg (u t) (rtsMean θhat u y t.castSucc))
theorem emCrossM_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emCrossM θhat u y = ∑ t : Fin nD, packMatM
      (Matrix.vecMulVec (rtsMean θhat u y t.succ) (rtsMean θhat u y t.castSucc) +
        rtsCov θhat u t.succ * (rtsGain θhat u t)ᵀ)
      (Matrix.vecMulVec (rtsMean θhat u y t.succ) (u t)) := rfl
theorem emNextStateMoment_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emNextStateMoment θhat u y = ∑ t : Fin nD,
      (Matrix.vecMulVec (rtsMean θhat u y t.succ) (rtsMean θhat u y t.succ) +
        rtsCov θhat u t.succ) := rfl
theorem emCrossN_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : emCrossN θhat u y =
      ∑ t : Fin nD, Matrix.vecMulVec (y t) (augObsReg (u t) (rtsMean θhat u y t.castSucc)) := rfl
/-- Exact RTS moment representation of `posteriorPhi θhat u y` for $\hat{\theta} \in \Theta$. -/
theorem posteriorPhi_eq_rtsMoments {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    posteriorPhi θhat u y = phiFromMoments (fun t ↦ rtsMean θhat u y t.castSucc)
      (fun t ↦ rtsCov θhat u t.castSucc) u := by
  rw [posteriorPhi_eq_phiFromMoments hθhat u y]; congr 1
  · ext t i; exact posteriorStateMean_eq_rtsMean hθhat u y t.castSucc i
  · ext t i j; exact congrFun (congrFun (posteriorStateCov_diag_eq_rtsCov hθhat u t.castSucc) i) j
/-- Exact RTS moment representation of `posteriorPsi θhat u y` for $\hat{\theta} \in \Theta$. -/
theorem posteriorPsi_eq_rtsMoments {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    posteriorPsi θhat u y = psiFromMoments (fun t ↦ rtsMean θhat u y t.castSucc)
      (fun t ↦ rtsCov θhat u t.castSucc) u := by
  rw [posteriorPsi_eq_psiFromMoments hθhat u y]; congr 1
  · ext t i; exact posteriorStateMean_eq_rtsMean hθhat u y t.castSucc i
  · ext t i j; exact congrFun (congrFun (posteriorStateCov_diag_eq_rtsCov hθhat u t.castSucc) i) j
private lemma integral_finsetSum_mat {α β : Type*} [Fintype α] [Fintype β] {nD m : ℕ}
    (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin (nD + 1) × nx) → Matrix α β ℝ)
    (hF : ∀ t r c, Integrable (fun x ↦ F t x r c) (posteriorStateLaw θhat u y)) :
    ∫ x, (∑ t : Fin m, F t x) ∂posteriorStateLaw θhat u y =
      ∑ t : Fin m, ∫ x, F t x ∂posteriorStateLaw θhat u y := by
  have hSum (r : α) (c : β) :
      Integrable (fun x ↦ (∑ t : Fin m, F t x) r c) (posteriorStateLaw θhat u y) := by
    simp only [Matrix.sum_apply]; exact integrable_finsetSum Finset.univ fun t _ ↦ hF t r c
  ext r c; rw [integral_mat_apply hSum r c]; simp only [Matrix.sum_apply]
  rw [integral_finsetSum Finset.univ fun t _ ↦ hF t r c]
  exact Finset.sum_congr rfl fun t _ ↦ (integral_mat_apply (hF t) r c).symm
/-- **Closed-Form RTS Expansion of $F_k(\mu_{x_0})$** for $\hat{\theta} \in \Theta$:
$F_k(\mu_{x_0}) = P_{0 \mid n_D} + (\hat{x}_{0 \mid n_D} - \mu_{x_0})(\hat{x}_{0 \mid n_D} -
\mu_{x_0})^\top$. -/
theorem emFk_eq_rtsCov_add {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (mux0 : nx → ℝ) : emFk θhat u y mux0 = rtsCov θhat u 0 +
      Matrix.vecMulVec (rtsMean θhat u y 0 - mux0) (rtsMean θhat u y 0 - mux0) := by
  let L : Matrix nx Unit ℝ := Matrix.of fun i _ ↦ mux0 i
  have hL : L *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = mux0 := by ext i; simp [L, Matrix.mulVec, dotProduct]
  rw [emFk_def, ← hL, integral_vecMulVec_sub_linear L
    (fun i ↦ memLp_coord_posteriorStateLaw θhat u y (0, i)) (fun _ ↦ memLp_const 1),
    integral_vecMulVec_self_posteriorStateLaw hθhat u y 0]
  have hVW : (∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      Matrix.vecMulVec (fun i ↦ x.ofLp (0, i)) (fun _ : Unit ↦ (1 : ℝ))
      ∂posteriorStateLaw θhat u y) = Matrix.vecMulVec (rtsMean θhat u y 0) (fun _ ↦ 1) := by
    have hInt (r : nx) (_ : Unit) : Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
        Matrix.vecMulVec (fun i ↦ x.ofLp (0, i)) (fun _ : Unit ↦ (1 : ℝ)) r ())
        (posteriorStateLaw θhat u y) := by
      simpa [Matrix.vecMulVec_apply] using
        (memLp_coord_posteriorStateLaw θhat u y (0, r)).integrable one_le_two
    ext r ⟨⟩; rw [integral_mat_apply (fun i ⟨⟩ ↦ hInt i ()) r ()]
    simp only [Matrix.vecMulVec_apply, mul_one]; rw [← eval_integral (integrable_pi_iff.mp
      (integrable_stateSlice_posteriorStateLaw θhat u y 0)) r,
      integral_posteriorStateLaw_eq_rtsMean hθhat u y 0]
  have hWW : (∫ _ : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      Matrix.vecMulVec (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (1 : ℝ))
      ∂posteriorStateLaw θhat u y) = Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
    simp [Measure.real_def, measure_univ]
  rw [hVW, hWW, vecMulVec_sub_self (rtsMean θhat u y 0) L (fun _ ↦ 1)]; abel
/-- **Closed-Form RTS Quadratic Expansion of $G_k(N)$** for $\hat{\theta} \in \Theta$ in terms of
`posteriorPsi`, `emCrossN`, and `emOutputMoment`. -/
theorem emGk_eq_quad {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) :
    emGk θhat u y N = N * posteriorPsi θhat u y * Nᵀ - N * (emCrossN θhat u y)ᵀ -
        emCrossN θhat u y * Nᵀ + emOutputMoment y := by
  let z (t : Fin nD) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :=
    augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i))
  let FG (t : Fin nD) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : Matrix ny ny ℝ :=
    Matrix.vecMulVec (y t - N *ᵥ z t x) (y t - N *ᵥ z t x)
  rw [emGk_def]; change ∫ x, (∑ t : Fin nD, FG t x) ∂posteriorStateLaw θhat u y = _
  rw [integral_finsetSum_mat θhat u y FG fun t r c ↦
    (memLp_obsRes_posteriorStateLaw θhat u y N t r).integrable_mul
      (memLp_obsRes_posteriorStateLaw θhat u y N t c)]
  have hstep (t : Fin nD) : (∫ x, FG t x ∂posteriorStateLaw θhat u y) = _ :=
    integral_vecMulVec_sub_linear N (fun i ↦ (memLp_const (y t i) : MemLp _ 2 _))
      (memLp_augObsReg_posteriorStateLaw θhat u y t)
  simp_rw [hstep]; have hYY (t : Fin nD) : (∫ _ : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      Matrix.vecMulVec (y t) (y t) ∂posteriorStateLaw θhat u y) = Matrix.vecMulVec (y t) (y t) := by
    simp [Measure.real_def, measure_univ]
  have hYZ (t : Fin nD) : (∫ x, Matrix.vecMulVec (y t) (z t x) ∂posteriorStateLaw θhat u y) =
      Matrix.vecMulVec (y t) (augObsReg (u t) (rtsMean θhat u y t.castSucc)) := by
    have hInt (r : ny) (c : (nx ⊕ (nu × nx)) ⊕ nu) :
        Integrable (fun x ↦ Matrix.vecMulVec (y t) (z t x) r c) (posteriorStateLaw θhat u y) :=
      (memLp_const (y t r) : MemLp _ 2 _).integrable_mul
        (memLp_augObsReg_posteriorStateLaw θhat u y t c)
    ext r c; rw [integral_mat_apply hInt r c]; simp only [Matrix.vecMulVec_apply]
    rw [integral_const_mul]; congr 1
    have heval (j : nx) : ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx), x.ofLp (t.castSucc, j)
        ∂posteriorStateLaw θhat u y = rtsMean θhat u y t.castSucc j := by
      rw [← eval_integral (integrable_pi_iff.mp
        (integrable_stateSlice_posteriorStateLaw θhat u y t.castSucc)) j,
        integral_posteriorStateLaw_eq_rtsMean hθhat u y t.castSucc]
    rcases c with ((j | ⟨a, j⟩) | c₀) <;>
      simp only [z, augObsReg_def, augObsStateReg_def, Sum.elim_inl, Sum.elim_inr,
        kroneckerVec_apply]
    · exact heval j
    · rw [integral_const_mul, heval j]
    · simp [Measure.real_def, measure_univ]
  simp_rw [hYY, hYZ]
  let FPsi (t : Fin nD) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :=
    Matrix.vecMulVec (z t x) (z t x)
  have hPsi : posteriorPsi θhat u y = ∑ t : Fin nD, ∫ x, FPsi t x ∂posteriorStateLaw θhat u y := by
    rw [posteriorPsi_def]; exact integral_finsetSum_mat θhat u y FPsi fun t r c ↦
      (memLp_augObsReg_posteriorStateLaw θhat u y t r).integrable_mul
        (memLp_augObsReg_posteriorStateLaw θhat u y t c)
  dsimp only [FPsi] at hPsi
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← sum_mat_mul, ← mat_mul_sum, ← Matrix.transpose_sum, ← sum_mat_mul, ← mat_mul_sum,
    ← emOutputMoment_def, ← emCrossN_def, ← hPsi]; abel
/-- **Closed-Form RTS Quadratic Expansion of $H_k(M)$** for $\hat{\theta} \in \Theta$ in terms of
`emNextStateMoment`, `emCrossM`, and `posteriorPhi`. -/
theorem emHk_eq_quad {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (M : Matrix nx (nx ⊕ nu) ℝ) :
    emHk θhat u y M = emNextStateMoment θhat u y - emCrossM θhat u y * Mᵀ -
        M * (emCrossM θhat u y)ᵀ + M * posteriorPhi θhat u y * Mᵀ := by
  let w (t : Fin nD) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :=
    augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t)
  let xs (t : Fin nD) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) := fun i ↦ x.ofLp (t.succ, i)
  let FH (t : Fin nD) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) : Matrix nx nx ℝ :=
    Matrix.vecMulVec (xs t x - M *ᵥ w t x) (xs t x - M *ᵥ w t x)
  rw [emHk_def]; change ∫ x, (∑ t : Fin nD, FH t x) ∂posteriorStateLaw θhat u y = _
  rw [integral_finsetSum_mat θhat u y FH fun t r c ↦
    (memLp_dynRes_posteriorStateLaw θhat u y M t r).integrable_mul
      (memLp_dynRes_posteriorStateLaw θhat u y M t c)]
  have hstep (t : Fin nD) : (∫ x, FH t x ∂posteriorStateLaw θhat u y) = _ :=
    integral_vecMulVec_sub_linear M (fun i ↦ memLp_coord_posteriorStateLaw θhat u y (t.succ, i))
      (memLp_augDynReg_posteriorStateLaw θhat u y t)
  have hSelf (t : Fin nD) : (∫ x, Matrix.vecMulVec (xs t x) (xs t x) ∂posteriorStateLaw θhat u y) =
      Matrix.vecMulVec (rtsMean θhat u y t.succ) (rtsMean θhat u y t.succ) +
        rtsCov θhat u t.succ := integral_vecMulVec_self_posteriorStateLaw hθhat u y t.succ
  have hCross (t : Fin nD) : (∫ x, Matrix.vecMulVec (xs t x) (w t x) ∂posteriorStateLaw θhat u y) =
      packMatM (Matrix.vecMulVec (rtsMean θhat u y t.succ) (rtsMean θhat u y t.castSucc) +
        rtsCov θhat u t.succ * (rtsGain θhat u t)ᵀ)
        (Matrix.vecMulVec (rtsMean θhat u y t.succ) (u t)) := by
    have hInt (r : nx) (c : nx ⊕ nu) :
        Integrable (fun x ↦ Matrix.vecMulVec (xs t x) (w t x) r c) (posteriorStateLaw θhat u y) :=
      (memLp_coord_posteriorStateLaw θhat u y (t.succ, r)).integrable_mul
        (memLp_augDynReg_posteriorStateLaw θhat u y t c)
    ext r (j | a)
    · rw [integral_mat_apply hInt r (Sum.inl j), packMatM_def, Matrix.fromCols_apply_inl]
      have hIntXX (i k : nx) : Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
          Matrix.vecMulVec (fun a ↦ x.ofLp (t.succ, a)) (fun b ↦ x.ofLp (t.castSucc, b)) i k)
          (posteriorStateLaw θhat u y) :=
        (memLp_coord_posteriorStateLaw θhat u y (t.succ, i)).integrable_mul
          (memLp_coord_posteriorStateLaw θhat u y (t.castSucc, k))
      exact (integral_mat_apply hIntXX r j).symm.trans
        (congrFun (congrFun (integral_vecMulVec_succ_posteriorStateLaw hθhat u y t) r) j)
    · rw [integral_mat_apply hInt r (Sum.inr a)]
      simp only [xs, w, augDynReg_def, Matrix.vecMulVec_apply, Sum.elim_inr, packMatM_def,
        Matrix.fromCols_apply_inr, integral_mul_const]
      rw [← eval_integral (integrable_pi_iff.mp
        (integrable_stateSlice_posteriorStateLaw θhat u y t.succ)) r,
        integral_posteriorStateLaw_eq_rtsMean hθhat u y t.succ]
  simp_rw [hstep, hSelf, hCross]
  let FPhi (t : Fin nD) (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :=
    Matrix.vecMulVec (w t x) (w t x)
  have hPhi : posteriorPhi θhat u y = ∑ t : Fin nD, ∫ x, FPhi t x ∂posteriorStateLaw θhat u y := by
    rw [posteriorPhi_def]; exact integral_finsetSum_mat θhat u y FPhi fun t r c ↦
      (memLp_augDynReg_posteriorStateLaw θhat u y t r).integrable_mul
        (memLp_augDynReg_posteriorStateLaw θhat u y t c)
  dsimp only [FPhi] at hPhi
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← sum_mat_mul, ← mat_mul_sum, ← Matrix.transpose_sum, ← sum_mat_mul, ← mat_mul_sum,
    ← emNextStateMoment_def, ← emCrossM_def, ← hPhi]
/-- Uniform $M$-independent Joseph precision lower bound matrix for $H_k(M)$. -/
def emHkLowerBound {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : Matrix nx nx ℝ :=
  ∑ t : Fin nD, ((rtsCov θhat u t.succ)⁻¹ + (rtsGain θhat u t)ᵀ *
    ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA) * rtsGain θhat u t)⁻¹
theorem emHkLowerBound_def {nD : ℕ} (θhat : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    emHkLowerBound θhat u = ∑ t : Fin nD, ((rtsCov θhat u t.succ)⁻¹ + (rtsGain θhat u t)ᵀ *
      ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA) * rtsGain θhat u t)⁻¹ := rfl
/-- **Joseph Decomposition of $H_k(M)$** for $\hat{\theta} \in \Theta$: expresses $H_k(M)$ as a
sum of residual rank-one outer products and symmetric Joseph-form SPD terms. -/
theorem emHk_eq_sum_joseph_add {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (M : Matrix nx (nx ⊕ nu) ℝ) : let A := M.toCols₁
    emHk θhat u y M = ∑ t : Fin nD, (Matrix.vecMulVec
          (rtsMean θhat u y t.succ - M *ᵥ augDynReg (rtsMean θhat u y t.castSucc) (u t))
          (rtsMean θhat u y t.succ - M *ᵥ augDynReg (rtsMean θhat u y t.castSucc) (u t)) +
        ((1 - A * rtsGain θhat u t) * rtsCov θhat u t.succ * (1 - A * rtsGain θhat u t)ᵀ +
          A * ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA)⁻¹ * Aᵀ)) := by
  intro A
  rw [emHk_eq_quad hθhat u y M, posteriorPhi_eq_rtsMoments hθhat u y, emNextStateMoment_def,
    emCrossM_def, phiFromMoments_def, sum_mat_mul, Matrix.transpose_sum, mat_mul_sum,
    mat_mul_sum, sum_mat_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hM : M = Matrix.fromCols A M.toCols₂ := (Matrix.fromCols_toCols M).symm
  let m1 := rtsMean θhat u y t.succ; let m0 := rtsMean θhat u y t.castSucc
  let P1 := rtsCov θhat u t.succ; let P0 := rtsCov θhat u t.castSucc
  let Lt := rtsGain θhat u t; let r0 := augDynReg m0 (u t)
  let Cm := packMatM (Matrix.vecMulVec m1 m0 + P1 * Ltᵀ) (Matrix.vecMulVec m1 (u t))
  have hmean := vecMulVec_sub_self m1 M r0
  have hcross1 : Cm * Mᵀ = Matrix.vecMulVec m1 r0 * Mᵀ + P1 * Ltᵀ * Aᵀ := by
    have hsplit : Cm = Matrix.vecMulVec m1 r0 + Matrix.fromCols (P1 * Ltᵀ) 0 := by
      ext i (j | a) <;> simp [Cm, packMatM_def, r0, augDynReg_def, Matrix.vecMulVec_apply]
    rw [hsplit, Matrix.add_mul]; congr 1
    conv_lhs => rw [hM, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    simp [Matrix.mul_assoc]
  have hPsym : P1ᵀ = P1 := (rtsCov_posDef hθhat u t.succ).isHermitian.isSymm.eq
  have hcross2 : M * Cmᵀ = M * (Matrix.vecMulVec m1 r0)ᵀ + A * Lt * P1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
      hPsym, Matrix.mul_assoc] using congrArg Matrix.transpose hcross1
  let Bm := Matrix.fromBlocks (Matrix.vecMulVec m0 m0 + P0) (Matrix.vecMulVec m0 (u t))
    (Matrix.vecMulVec (u t) m0) (Matrix.vecMulVec (u t) (u t))
  have hphi_t : M * Bm * Mᵀ = M * Matrix.vecMulVec r0 r0 * Mᵀ + A * P0 * Aᵀ := by
    have hfb : Bm = Matrix.vecMulVec r0 r0 + Matrix.fromBlocks P0 0 0 0 := by
      ext (i | a) (j | b) <;> simp [Bm, r0, augDynReg_def, Matrix.vecMulVec_apply]
    rw [hfb, Matrix.mul_add, Matrix.add_mul]; congr 1
    conv_lhs => rw [hM, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp
  change (Matrix.vecMulVec m1 m1 + P1) - Cm * Mᵀ - M * Cmᵀ + M * Bm * Mᵀ =
    Matrix.vecMulVec (m1 - M *ᵥ r0) (m1 - M *ᵥ r0) + ((1 - A * Lt) * P1 * (1 - A * Lt)ᵀ +
      A * ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA)⁻¹ * Aᵀ)
  rw [hcross1, hcross2, hphi_t]
  have hP0_eq : P0 = ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA)⁻¹ +
      Lt * P1 * Ltᵀ := rtsCov_castSucc_eq_inv_add hθhat u t
  rw [hP0_eq]; have hjoseph : P1 - P1 * Ltᵀ * Aᵀ - A * Lt * P1 +
      A * (((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA)⁻¹ + Lt * P1 * Ltᵀ) * Aᵀ =
      (1 - A * Lt) * P1 * (1 - A * Lt)ᵀ +
        A * ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA)⁻¹ * Aᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]; abel
  ext i j; have hm := congrFun (congrFun hmean i) j; have hj := congrFun (congrFun hjoseph i) j
  simp only [Matrix.add_apply, Matrix.sub_apply] at hm hj ⊢; linarith
/-- **Strict Positivity and Lower Bound of $F_k(\mu_{x_0})$**: for $\hat{\theta} \in \Theta$,
$F_k(\mu_{x_0}) \succeq P_{0\mid n_D} \succ 0$. -/
theorem emFk_posDef {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (mux0 : nx → ℝ) : (emFk θhat u y mux0).PosDef ∧ (rtsCov θhat u 0).PosDef ∧
      (emFk θhat u y mux0 - rtsCov θhat u 0).PosSemidef := by
  have hP0 := rtsCov_posDef hθhat u 0
  have hpsd := Matrix.posSemidef_vecMulVec_self_star (rtsMean θhat u y 0 - mux0)
  rw [emFk_eq_rtsCov_add hθhat u y mux0, add_sub_cancel_left]
  exact ⟨hP0.add_posSemidef hpsd, hP0, hpsd⟩
private lemma posSemidef_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Matrix α α ℝ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero (n := α) (R := ℝ)
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- **Strict Positivity and Uniform Lower Bound of $H_k(M)$**: for $\hat{\theta} \in \Theta$ and
`InputExcitation u`, $H_k(M) \succ 0$ with uniform Loewner lower bound `emHkLowerBound θhat u`. -/
theorem emHk_posDef {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    (y : Fin nD → ny → ℝ) : (emHkLowerBound θhat u).PosDef ∧ (∀ M, (emHk θhat u y M).PosDef) ∧
      ∀ M, (emHk θhat u y M - emHkLowerBound θhat u).PosSemidef := by
  let Q (t : Fin nD) := ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA)⁻¹
  have hQ_inv_pd (t : Fin nD) :
      ((kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (kfFiltCov_posDef hθhat u t).inv.add_posSemidef
      ((FeasibleParams.covW_posDef hθhat).inv.posSemidef.conjTranspose_mul_mul_same θhat.matA)
  have hQ_pd (t : Fin nD) : (Q t).PosDef := (hQ_inv_pd t).inv
  have hQ_inv_eq (t : Fin nD) : (Q t)⁻¹ =
      (kfFiltCov θhat u t)⁻¹ + θhat.matAᵀ * θhat.covW⁻¹ * θhat.matA :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hQ_inv_pd t).isUnit)
  have hLB_eq : emHkLowerBound θhat u = ∑ t : Fin nD,
      ((rtsCov θhat u t.succ)⁻¹ + (rtsGain θhat u t)ᵀ * (Q t)⁻¹ * rtsGain θhat u t)⁻¹ := by
    simp only [emHkLowerBound_def, hQ_inv_eq]
  have hterm_pd (t : Fin nD) :=
    posDef_precision_inv (rtsGain θhat u t) (rtsCov_posDef hθhat u t.succ) (hQ_pd t)
  have hLB_pd : (emHkLowerBound θhat u).PosDef := by
    let t₀ : Fin nD := ⟨0, hu.one_le_horizon⟩
    rw [hLB_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]; exact (hterm_pd t₀).add_posSemidef
      (posSemidef_finset_sum _ _ fun t _ ↦ (hterm_pd t).posSemidef)
  have hdiff_psd : ∀ M, (emHk θhat u y M - emHkLowerBound θhat u).PosSemidef := fun M ↦ by
    rw [emHk_eq_sum_joseph_add hθhat u y M, hLB_eq, ← Finset.sum_sub_distrib]
    refine posSemidef_finset_sum _ _ fun t _ ↦ ?_
    rw [add_sub_assoc]; exact (Matrix.posSemidef_vecMulVec_self_star _).add
      (posSemidef_joseph_sub_precision_inv (rtsGain θhat u t) M.toCols₁
        (rtsCov_posDef hθhat u t.succ) (hQ_pd t))
  refine ⟨hLB_pd, fun M ↦ ?_, hdiff_psd⟩
  rw [show emHk θhat u y M = emHkLowerBound θhat u + (emHk θhat u y M - emHkLowerBound θhat u) from
    (add_sub_cancel _ _).symm]
  exact hLB_pd.add_posSemidef (hdiff_psd M)
private lemma emGk_posDef_forall {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y)
    (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) : (emGk θhat u y N).PosDef := by
  let sR (t : Fin nD) := augObsStateReg (u t) (rtsMean θhat u y t.castSucc)
  let pS (t : Fin nD) := psiStateBlock (rtsCov θhat u t.castSucc) (u t)
  have hPsiC_pd : (∑ t : Fin nD, pS t).PosDef := by
    have hsub : (∑ t : Fin nD, pS t) =
        (psiFromMoments (fun _ ↦ (0 : nx → ℝ)) (fun t ↦ rtsCov θhat u t.castSucc) u).submatrix
          Sum.inl Sum.inl := by
      rw [psiFromMoments_eq_sum_vecMulVec_add]; ext (i | ⟨a, i⟩) (j | ⟨b, j⟩) <;>
        simp [pS, Matrix.sum_apply, augObsReg_def, augObsStateReg_def, Matrix.vecMulVec_apply]
    rw [hsub]; exact (posDef_psiFromMoments _ (fun t ↦ rtsCov_posDef hθhat u t.castSucc)
      hu).submatrix Sum.inl_injective
  let C := N.toCols₁; let D := N.toCols₂; have hN : N = Matrix.fromCols C D :=
    (Matrix.fromCols_toCols N).symm
  have hdecomp : emGk θhat u y N =
      (∑ t : Fin nD, Matrix.vecMulVec (C *ᵥ sR t + D *ᵥ u t - y t) (C *ᵥ sR t + D *ᵥ u t - y t)) +
        C * (∑ t : Fin nD, pS t) * Cᵀ := by
    rw [emGk_eq_quad hθhat u y N, posteriorPsi_eq_rtsMoments hθhat u y,
      psiFromMoments_eq_sum_vecMulVec_add, emCrossN_def, emOutputMoment_def,
      mat_mul_sum, sum_mat_mul, Matrix.transpose_sum, mat_mul_sum, sum_mat_mul,
      mat_mul_sum, sum_mat_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    let r0 := augObsReg (u t) (rtsMean θhat u y t.castSucc)
    have hNr : C *ᵥ sR t + D *ᵥ u t = N *ᵥ r0 := by
      dsimp only [r0]; rw [augObsReg_def, hN, Matrix.fromCols_mulVec_sumElim]
    have h1 : Matrix.vecMulVec (N *ᵥ r0 - y t) (N *ᵥ r0 - y t) =
        N * Matrix.vecMulVec r0 r0 * Nᵀ - N * (Matrix.vecMulVec (y t) r0)ᵀ -
          Matrix.vecMulVec (y t) r0 * Nᵀ + Matrix.vecMulVec (y t) (y t) := by
      have hv := vecMulVec_sub_self (y t) N r0
      have hneg : Matrix.vecMulVec (N *ᵥ r0 - y t) (N *ᵥ r0 - y t) =
          Matrix.vecMulVec (y t - N *ᵥ r0) (y t - N *ᵥ r0) := by
        ext i j; simp [Matrix.vecMulVec_apply]; ring
      rw [hneg, hv]; abel
    have h2 : N * Matrix.fromBlocks (pS t) 0 0 0 * Nᵀ = C * pS t * Cᵀ := by
      conv_lhs => rw [hN, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
        Matrix.fromCols_mul_fromRows]
      simp
    change _ = Matrix.vecMulVec (C *ᵥ sR t + D *ᵥ u t - y t) (C *ᵥ sR t + D *ᵥ u t - y t) +
      C * pS t * Cᵀ
    rw [hNr, Matrix.mul_add, Matrix.add_mul, h1, h2]; abel
  rw [hdecomp]; exact posDef_emGk_core hy sR C D hPsiC_pd
/-- **Joint Positive Definiteness of Posterior Gram Functionals**: for $\hat{\theta} \in \Theta$,
`InputExcitation u`, and `OutputExcitation u y`, $F_k(\mu_{x_0})$, $G_k(N)$, and $H_k(M)$ are
positive definite for all $(\mu_{x_0}, N, M)$. -/
theorem emGram_posDef {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) : (∀ mux0, (emFk θhat u y mux0).PosDef) ∧
      (∀ N, (emGk θhat u y N).PosDef) ∧ (∀ M, (emHk θhat u y M).PosDef) :=
  ⟨fun mux0 ↦ (emFk_posDef hθhat u y mux0).1, emGk_posDef_forall hθhat hu hy,
    (emHk_posDef hθhat hu y).2.1⟩
section DecidableNuOpt
variable [DecidableEq nu]
/-- **Completion of Squares for $G_k(N)$** for $\hat{\theta} \in \Theta$ and `InputExcitation u`
around $N^\star = \Pi^\top \Psi^{-1}$. -/
theorem emGk_eq_opt_add {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    (y : Fin nD → ny → ℝ) (N : Matrix ny ((nx ⊕ (nu × nx)) ⊕ nu) ℝ) :
    let Nhat := emCrossN θhat u y * (posteriorPsi θhat u y)⁻¹
    emGk θhat u y Nhat =
        emOutputMoment y - emCrossN θhat u y * (posteriorPsi θhat u y)⁻¹ * (emCrossN θhat u y)ᵀ ∧
      emGk θhat u y N = emGk θhat u y Nhat + (N - Nhat) * posteriorPsi θhat u y * (N - Nhat)ᵀ ∧
      (emGk θhat u y N - emGk θhat u y Nhat).PosSemidef := by
  intro Nhat; obtain ⟨hopt, hquad, hpsd⟩ := matrix_quad_completion_of_squares (emOutputMoment y)
    (emCrossN θhat u y) (posDef_posteriorPsi hθhat hu y) N
  have hG (X) : emGk θhat u y X = emOutputMoment y - emCrossN θhat u y * Xᵀ -
      X * (emCrossN θhat u y)ᵀ + X * posteriorPsi θhat u y * Xᵀ := by
    rw [emGk_eq_quad hθhat u y X]; abel
  rw [hG Nhat, hG N]; dsimp only [Nhat] at hopt hquad hpsd ⊢
  refine ⟨hopt, by rw [hopt, hquad], ?_⟩; rw [hopt, hquad, add_sub_cancel_left]; exact hpsd
/-- **Completion of Squares for $H_k(M)$** for $\hat{\theta} \in \Theta$ and `InputExcitation u`
around $M^\star = \mathrm{emCrossM} \cdot \Phi^{-1}$. -/
theorem emHk_eq_opt_add {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    (y : Fin nD → ny → ℝ) (M : Matrix nx (nx ⊕ nu) ℝ) :
    let Mhat := emCrossM θhat u y * (posteriorPhi θhat u y)⁻¹
    emHk θhat u y Mhat = emNextStateMoment θhat u y -
          emCrossM θhat u y * (posteriorPhi θhat u y)⁻¹ * (emCrossM θhat u y)ᵀ ∧
      emHk θhat u y M = emHk θhat u y Mhat + (M - Mhat) * posteriorPhi θhat u y * (M - Mhat)ᵀ ∧
      (emHk θhat u y M - emHk θhat u y Mhat).PosSemidef := by
  intro Mhat; obtain ⟨hopt, hquad, hpsd⟩ := matrix_quad_completion_of_squares
    (emNextStateMoment θhat u y) (emCrossM θhat u y) (posDef_posteriorPhi hθhat hu y) M
  dsimp only [Mhat] at hopt hquad hpsd ⊢; rw [emHk_eq_quad hθhat u y Mhat, emHk_eq_quad hθhat u y M]
  refine ⟨hopt, by rw [hopt, hquad], ?_⟩; rw [hopt, hquad, add_sub_cancel_left]; exact hpsd
/-- **Strict Positivity and Uniform Lower Bound of $G_k(N)$**: for $\hat{\theta} \in \Theta$,
`InputExcitation u`, and `OutputExcitation u y`, $G_k(N) \succeq G_k(\Pi^\top \Psi^{-1}) \succ 0$.
-/
theorem emGk_posDef {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    let Nhat := emCrossN θhat u y * (posteriorPsi θhat u y)⁻¹
    (∀ N, (emGk θhat u y N).PosDef) ∧ (emGk θhat u y Nhat).PosDef ∧
      ∀ N, (emGk θhat u y N - emGk θhat u y Nhat).PosSemidef := by
  intro Nhat; exact ⟨emGk_posDef_forall hθhat hu hy, emGk_posDef_forall hθhat hu hy Nhat,
    fun N ↦ (emGk_eq_opt_add hθhat hu y N).2.2⟩
end DecidableNuOpt
end CoreEMGramDefs
end EMGramAndProposition2
end Papers.arxiv_2502_15667
