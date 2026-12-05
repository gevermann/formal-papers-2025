module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.OutputJordan
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Popov–Belevitch–Hautus Criteria for Output Controllability

This module formalizes the PBH theorems, counterexample, and single-uncontrollable-eigenvalue
corollaries of Appendix A of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining
Structural Network Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417`):

1. **PBH output-controllability theorem**:
   proving the three-way equivalence among output controllability, trivial intersection of
   `Im Cᵀ` with the direct sum of PBH left-eigenvector kernels, and full row-rank of the
   coupled PBH block matrix `pbhBlockMatrix A B K_C`, both over algebraically closed fields and
   for real systems via complexification (`|P| ≤ |V|` follows automatically from full row rank of
   `C`, generalizing the `p < n` assumption).
2. **Minimality counterexample**:
   explicit `2 × 2` real diagonalizable witness `(counterexA, counterexB, counterexC)` showing
   that per-eigenvalue full row-rank of `C [λᵢ I - A, B]` does not imply output controllability.
3. **Single-uncontrollable-eigenvalue PBH corollary**:
   defining `IsUncontrollableEigenvalue` and proving the single-eigenvalue reduction of the PBH
   output-controllability rank test over algebraically closed fields and over `ℝ`.

## Main declarations

- `Papers.arxiv_2504_17417.pbhBlockMatrix`, `Papers.arxiv_2504_17417.outputPBH_tfae`,
  `Papers.arxiv_2504_17417.outputPBH_real_tfae`.
- `Papers.arxiv_2504_17417.counterexA`, `Papers.arxiv_2504_17417.counterexB`,
  `Papers.arxiv_2504_17417.counterexC`,
  `Papers.arxiv_2504_17417.counterexample_rank_mul_fromCols_not_iff_outputControllable`.
- `Papers.arxiv_2504_17417.IsUncontrollableEigenvalue`,
  `Papers.arxiv_2504_17417.outputPBH_cor`, `Papers.arxiv_2504_17417.outputPBH_cor_real`,
  `Papers.arxiv_2504_17417.outputPBH_cor_real_zero`.

## Source correspondence

Corresponds to Appendix A of Peruzzo–Baggio–Ticozzi (`arXiv:2504.17417`):
- Main PBH theorem: `outputPBH_tfae`, `outputPBH_real_tfae`.
- Counterexample to Eq.:
  `counterexample_rank_mul_fromCols_not_iff_outputControllable`.
- Single-uncontrollable-eigenvalue corollary (`\label{cor:PBH}`, Eq. `\label{eq:PBH-output2}`):
  `outputPBH_cor`, `outputPBH_cor_real`, `outputPBH_cor_real_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17417

open scoped Matrix Kronecker Polynomial

/-! ### 1. PBH Criteria for Output Controllability -/

section OutputPBHTheorem

variable {K V U P Q : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- Column vector `𝟏_α` of all ones (`α × Unit`) over `K`. -/
def onesColMatrix (α K : Type*) [One K] : Matrix α Unit K := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `onesColMatrix`. -/
theorem onesColMatrix_def (α K : Type*) [One K] :
    onesColMatrix α K = Matrix.of (fun (_ : α) (_ : Unit) ↦ (1 : K)) := rfl

/-- Entrywise evaluation of `onesColMatrix`. -/
@[simp, grind =]
theorem onesColMatrix_apply (α K : Type*) [One K] (i : α) (u : Unit) :
    onesColMatrix α K i u = 1 := rfl

/-- Block-diagonal pencil matrix `diag([μ I - A, B])_{μ ∈ eigSet A}` reindexed to row type
`eigSet A × V`. -/
noncomputable def pbhPencilDiagMatrix (A : Matrix V V K) (B : Matrix V U K) :
    Matrix (eigSet A × V) (eigSet A × (V ⊕ U)) K :=
  let _ := Classical.decEq (eigSet A)
  Matrix.reindex (Equiv.prodComm V (eigSet A)) (Equiv.prodComm (V ⊕ U) (eigSet A))
    (Matrix.blockDiagonal fun μ : eigSet A ↦ Matrix.fromCols (μ.1 • (1 : Matrix V V K) - A) B)

/-- Entrywise evaluation of `pbhPencilDiagMatrix`. -/
theorem pbhPencilDiagMatrix_apply (A : Matrix V V K) (B : Matrix V U K)
    (μ₁ : eigSet A) (v : V) (μ₂ : eigSet A) (s : V ⊕ U) :
    pbhPencilDiagMatrix A B (μ₁, v) (μ₂, s) =
      let _ := Classical.decEq (eigSet A)
      if μ₁ = μ₂ then Matrix.fromCols (μ₂.1 • (1 : Matrix V V K) - A) B v s else 0 := by
  simp only [pbhPencilDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Coupled PBH block matrix `[diag([μ I - A, B])_{μ ∈ eigSet A}, 𝟏_r ⊗ K_C]`. -/
noncomputable def pbhBlockMatrix (A : Matrix V V K) (B : Matrix V U K) (K_C : Matrix V Q K) :
    Matrix (eigSet A × V) ((eigSet A × (V ⊕ U)) ⊕ (Unit × Q)) K :=
  Matrix.fromCols (pbhPencilDiagMatrix A B) (onesColMatrix (eigSet A) K ⊗ₖ K_C)

/-- Definitional expansion of `pbhBlockMatrix`. -/
theorem pbhBlockMatrix_def (A : Matrix V V K) (B : Matrix V U K) (K_C : Matrix V Q K) :
    pbhBlockMatrix A B K_C =
      Matrix.fromCols (pbhPencilDiagMatrix A B) (onesColMatrix (eigSet A) K ⊗ₖ K_C) := rfl

/-- Full row-rank of `pbhBlockMatrix A B K_C` is equivalent to the PBH subspace condition for any
kernel matrix `K_C` satisfying `Im K_C = ker C`. -/
theorem rank_pbhBlockMatrix_eq_card_iff [Fintype U] [Fintype P] [Fintype Q]
    {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K} {K_C : Matrix V Q K}
    (hC : C.rank = Fintype.card P)
    (hKC : LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin) :
    (pbhBlockMatrix A B K_C).rank = (eigSet A).card * Fintype.card V ↔
      LinearMap.range C.transpose.mulVecLin ⊓
        (⨆ μ ∈ eigSet A,
          LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
            LinearMap.ker B.transpose.mulVecLin) = ⊥ := by
  classical
  have hcard : Fintype.card (eigSet A × V) = (eigSet A).card * Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_coe]
  rw [← hcard, ← Matrix.rank_transpose, Matrix.rank_eq_card_iff_mulVec_injective]
  let W : K → Submodule K (V → K) := fun μ ↦
    LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
      LinearMap.ker B.transpose.mulVecLin
  have hW_indep : iSupIndep W := by
    refine (Module.End.eigenspaces_iSupIndep A.transpose.mulVecLin).mono fun μ ↦
      inf_le_left.trans ?_
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hx
    exact Module.End.mem_eigenspace_iff.mpr hx.symm
  have hker_iff : ∀ x : eigSet A × V → K,
      (pbhBlockMatrix A B K_C).transpose *ᵥ x = 0 ↔
        (∀ μ : eigSet A, (fun v ↦ x (μ, v)) ∈ W μ.1) ∧
          (∑ μ : eigSet A, fun v ↦ x (μ, v)) ∈ LinearMap.range C.transpose.mulVecLin := by
    intro x
    rw [pbhBlockMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
    have hdiag_eval (μ : eigSet A) (s : V ⊕ U) :
        ((pbhPencilDiagMatrix A B).transpose *ᵥ x) (μ, s) =
          ∑ v : V, Matrix.fromCols (μ.1 • (1 : Matrix V V K) - A) B v s * x (μ, v) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
        pbhPencilDiagMatrix_apply]
      rw [Finset.sum_eq_single μ (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp
    have hdiag : (pbhPencilDiagMatrix A B).transpose *ᵥ x = 0 ↔
        ∀ μ : eigSet A, (fun v ↦ x (μ, v)) ∈ W μ.1 := by
      constructor
      · intro h0 μ
        refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
        · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext v
          have hv := congrFun h0 (μ, Sum.inl v); rw [hdiag_eval] at hv
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm] using hv
        · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext u
          have hu := congrFun h0 (μ, Sum.inr u); rw [hdiag_eval] at hu
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hu
      · intro hW; ext ⟨μ, s⟩; rw [hdiag_eval, Pi.zero_apply]
        rcases Submodule.mem_inf.mp (hW μ) with ⟨hA, hB⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hA hB
        rcases s with v | u
        · simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm] using congrFun hA v
        · simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hB u
    have hkron : (onesColMatrix (eigSet A) K ⊗ₖ K_C).transpose *ᵥ x = 0 ↔
        (∑ μ : eigSet A, fun v ↦ x (μ, v)) ∈ LinearMap.range C.transpose.mulVecLin := by
      rw [range_transpose_eq_ker_transpose_of_range_eq_ker hC hKC, LinearMap.mem_ker,
        Matrix.mulVecLin_apply]
      have hvec : (onesColMatrix (eigSet A) K ⊗ₖ K_C).transpose *ᵥ x =
          fun p : Unit × Q ↦ (K_C.transpose *ᵥ ∑ μ : eigSet A, fun v ↦ x (μ, v)) p.2 := by
        ext ⟨u, q⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kronecker_apply,
          onesColMatrix_apply, one_mul, Fintype.sum_prod_type, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hvec]
      exact ⟨fun h0 ↦ funext fun q ↦ congrFun h0 ((), q),
        fun h0 ↦ funext fun ⟨_, q⟩ ↦ congrFun h0 q⟩
    exact ⟨fun h ↦ ⟨hdiag.mp (funext fun p ↦ congrFun h (Sum.inl p)),
      hkron.mp (funext fun p ↦ congrFun h (Sum.inr p))⟩,
      fun ⟨h1, h2⟩ ↦ by rw [hdiag.mpr h1, hkron.mpr h2]; ext (_ | _) <;> rfl⟩
  change Function.Injective (pbhBlockMatrix A B K_C).transpose.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hinj; rw [eq_bot_iff]; rintro y ⟨hyC, hy_sup⟩
    obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W y).mp hy_sup
    let x : eigSet A × V → K := fun p ↦ (w p.1.1 : V → K) p.2
    have hx_sum : (∑ μ : eigSet A, fun v ↦ x (μ, v)) = y := by
      rw [← hw]; exact Finset.sum_coe_sort (eigSet A) (fun μ ↦ (w μ : V → K))
    have hx0 : x = 0 := hinj x ((hker_iff x).mpr ⟨fun μ ↦ (w μ).property, hx_sum ▸ hyC⟩)
    exact (Submodule.mem_bot K).mpr (by
      rw [← hx_sum]; exact Finset.sum_eq_zero fun μ _ ↦ funext fun v ↦ congrFun hx0 (μ, v))
  · intro hbot x hx; obtain ⟨hxW, hxC⟩ := (hker_iff x).mp hx
    let f : K → V → K := fun μ v ↦ if h : μ ∈ eigSet A then x (⟨μ, h⟩, v) else 0
    have hfW : ∀ μ ∈ eigSet A, f μ ∈ W μ := fun μ hμ ↦ by simpa [f, hμ] using hxW ⟨μ, hμ⟩
    have hf_sum : ∑ μ ∈ eigSet A, f μ = ∑ μ : eigSet A, fun v ↦ x (μ, v) := by
      rw [← Finset.sum_coe_sort (eigSet A) f]
      exact Finset.sum_congr rfl fun μ _ ↦ by simp [f, μ.2]
    have hmem_bot : (∑ μ ∈ eigSet A, f μ) ∈
        LinearMap.range C.transpose.mulVecLin ⊓ ⨆ μ ∈ eigSet A, W μ :=
      ⟨hf_sum ▸ hxC, Submodule.sum_mem_biSup hfW⟩
    rw [hbot, Submodule.mem_bot] at hmem_bot
    have hf0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W).mp hW_indep
      (eigSet A) f hfW hmem_bot
    ext ⟨μ, v⟩; simpa [f, μ.2] using congrFun (hf0 μ.1 μ.2) v

/-- **PBH Output-Controllability Theorem** over any algebraically closed field: assuming full row
rank of `C` and `N ∩ ker Bᵀ ≤ Im Cᵀ`, output controllability, trivial intersection of `Im Cᵀ` with
the direct sum of left PBH kernels, and full row rank of `pbhBlockMatrix A B K_C` are
equivalent. -/
theorem outputPBH_tfae [IsAlgClosed K] [Fintype U] [Fintype P]
    {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace A ⊓ LinearMap.ker B.transpose.mulVecLin ≤
      LinearMap.range C.transpose.mulVecLin) :
    List.TFAE
      [ IsOutputControllable A B C,
        LinearMap.range C.transpose.mulVecLin ⊓
          (⨆ μ ∈ eigSet A,
            LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
              LinearMap.ker B.transpose.mulVecLin) = ⊥,
        ∀ K_C : Matrix V (Fin (Fintype.card V - Fintype.card P)) K,
          LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin →
            (pbhBlockMatrix A B K_C).rank = (eigSet A).card * Fintype.card V ] := by
  tfae_have 1 ↔ 2 := by
    rw [isOutputControllable_iff_inf_iSup_primaryUncontrollable_eq_bot hC]
    refine ⟨fun hbot ↦ eq_bot_iff.mpr (le_trans (inf_le_inf_left _ (iSup₂_mono fun μ _ ↦
      ker_inf_ker_le_primaryUncontrollableSubspace A B μ)) hbot.le), fun hbot ↦ ?_⟩
    by_contra hne
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨x, hx⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ y).mp (Submodule.mem_inf.mp hy).2
    by_cases hord : ∀ μ ∈ eigSet A, (μ • (1 : Matrix V V K) - A.transpose) *ᵥ (x μ : V → K) = 0
    · have hy_mem : y ∈ ⨆ μ ∈ eigSet A,
          LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
            LinearMap.ker B.transpose.mulVecLin := by
        rw [← hx]
        refine Submodule.sum_mem_biSup fun μ hμ ↦ Submodule.mem_inf.mpr ⟨?_, ?_⟩
        · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hord μ hμ
        · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          simpa using (mem_primaryUncontrollableSubspace_iff.mp (x μ).property).2 0
            ((minpolyMult_pos_iff_mem_eigSet A μ).mpr hμ)
      have hy_both : y ∈ LinearMap.range C.transpose.mulVecLin ⊓
          ⨆ μ ∈ eigSet A,
            LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
              LinearMap.ker B.transpose.mulVecLin := ⟨(Submodule.mem_inf.mp hy).1, hy_mem⟩
      rw [hbot, Submodule.mem_bot] at hy_both; exact hy0 hy_both
    · push Not at hord; obtain ⟨μ, hμ, hne1⟩ := hord
      let M : Matrix V V K := μ • (1 : Matrix V V K) - A.transpose
      have hx_mem := mem_primaryUncontrollableSubspace_iff.mp (x μ).property
      have hν_pos : 0 < minpolyMult A μ := (minpolyMult_pos_iff_mem_eigSet A μ).mpr hμ
      have hex : ∃ k : ℕ, (M ^ (k + 1)) *ᵥ (x μ : V → K) = 0 :=
        ⟨minpolyMult A μ - 1, by rw [Nat.sub_add_cancel hν_pos]; exact hx_mem.1⟩
      classical
      let q : ℕ := Nat.find hex
      have hq_spec : (M ^ (q + 1)) *ᵥ (x μ : V → K) = 0 := Nat.find_spec hex
      have hq_lt : q < minpolyMult A μ := lt_of_le_of_lt
        (Nat.find_le (by rw [Nat.sub_add_cancel hν_pos]; exact hx_mem.1))
        (Nat.sub_lt hν_pos Nat.zero_lt_one)
      have hq_pos : 1 ≤ q := by
        by_contra h0; have hq0 : q = 0 := by omega
        rw [hq0, zero_add, pow_one] at hq_spec; exact hne1 hq_spec
      have hq_nz : (M ^ q) *ᵥ (x μ : V → K) ≠ 0 := by
        have hmin := Nat.find_min hex (Nat.sub_lt hq_pos Nat.zero_lt_one)
        rwa [Nat.sub_add_cancel hq_pos] at hmin
      let z : V → K := (M ^ q) *ᵥ (x μ : V → K)
      have hzB : z ∈ LinearMap.ker B.transpose.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]; exact hx_mem.2 q hq_lt
      have hzC : z ∈ LinearMap.range C.transpose.mulVecLin :=
        hN ⟨pow_mulVec_mem_nontrivialJordanEigenvectorSubspace hq_pos hq_spec, hzB⟩
      have hzA : z ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ']
        exact hq_spec
      have hz_both : z ∈ LinearMap.range C.transpose.mulVecLin ⊓
          ⨆ ν ∈ eigSet A,
            LinearMap.ker (ν • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
              LinearMap.ker B.transpose.mulVecLin :=
        ⟨hzC, Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ⟨hzA, hzB⟩)⟩
      rw [hbot, Submodule.mem_bot] at hz_both; exact hq_nz hz_both
  tfae_have 2 ↔ 3 := by
    refine ⟨fun hbot K_C hKC ↦ (rank_pbhBlockMatrix_eq_card_iff hC hKC).mpr hbot, fun hfor ↦ ?_⟩
    obtain ⟨K_C, hKC⟩ := exists_matrix_range_eq_ker hC
    exact (rank_pbhBlockMatrix_eq_card_iff hC hKC).mp (hfor K_C hKC)
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of the PBH output-controllability theorem over an algebraically
closed field. -/
theorem outputPBH_iff_eigenspace_disjoint [IsAlgClosed K] [Fintype U] [Fintype P]
    {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace A ⊓ LinearMap.ker B.transpose.mulVecLin ≤
      LinearMap.range C.transpose.mulVecLin) :
    IsOutputControllable A B C ↔
      LinearMap.range C.transpose.mulVecLin ⊓
        (⨆ μ ∈ eigSet A,
          LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
            LinearMap.ker B.transpose.mulVecLin) = ⊥ :=
  (outputPBH_tfae hC hN).out 1 2

/-- Equivalence `(i) ↔ (iii)` of the PBH output-controllability theorem for any kernel matrix
`K_C : Matrix V Q K` with `Im K_C = ker C`. -/
theorem outputPBH_iff_rank_pbhBlockMatrix [IsAlgClosed K] [Fintype U] [Fintype P] [Fintype Q]
    {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace A ⊓ LinearMap.ker B.transpose.mulVecLin ≤
      LinearMap.range C.transpose.mulVecLin)
    {K_C : Matrix V Q K} (hKC : LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin) :
    IsOutputControllable A B C ↔
      (pbhBlockMatrix A B K_C).rank = (eigSet A).card * Fintype.card V :=
  (outputPBH_iff_eigenspace_disjoint hC hN).trans
    (rank_pbhBlockMatrix_eq_card_iff hC hKC).symm

/-- **Real PBH Output-Controllability Theorem** via complexification `Matrix.map (algebraMap ℝ ℂ)`
for real matrices `(A, B, C)`. -/
theorem outputPBH_real_tfae [Fintype U] [Fintype P]
    {A : Matrix V V ℝ} {B : Matrix V U ℝ} {C : Matrix P V ℝ}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace (A.map (algebraMap ℝ ℂ)) ⊓
        LinearMap.ker (B.map (algebraMap ℝ ℂ)).transpose.mulVecLin ≤
      LinearMap.range (C.map (algebraMap ℝ ℂ)).transpose.mulVecLin) :
    let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
    List.TFAE
      [ IsOutputControllable A B C,
        LinearMap.range (C.map φ).transpose.mulVecLin ⊓
          (⨆ μ ∈ eigSet (A.map φ),
            LinearMap.ker (μ • (1 : Matrix V V ℂ) - (A.map φ).transpose).mulVecLin ⊓
              LinearMap.ker (B.map φ).transpose.mulVecLin) = ⊥,
        ∀ K_C : Matrix V (Fin (Fintype.card V - Fintype.card P)) ℝ,
          LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin →
            (pbhBlockMatrix (A.map φ) (B.map φ) (K_C.map φ)).rank =
              (eigSet (A.map φ)).card * Fintype.card V ] := by
  intro φ
  have hCℂ : (C.map φ).rank = Fintype.card P := by rw [Matrix.rank_map, hC]
  have h01 := outputPBH_iff_eigenspace_disjoint (A := A.map φ) (B := B.map φ) (C := C.map φ)
    hCℂ hN
  tfae_have 1 ↔ 2 := by rw [← isOutputControllable_map_iff φ A B C]; exact h01
  tfae_have 2 ↔ 3 := by
    refine ⟨fun hbot K_C hKC ↦ (rank_pbhBlockMatrix_eq_card_iff hCℂ
      (range_map_eq_ker_map_of_range_eq_ker φ hKC)).mpr hbot, fun hfor ↦ ?_⟩
    obtain ⟨K_C, hKC⟩ := exists_matrix_range_eq_ker hC
    exact (rank_pbhBlockMatrix_eq_card_iff hCℂ
      (range_map_eq_ker_map_of_range_eq_ker φ hKC)).mp (hfor K_C hKC)
  tfae_finish

/-- Equivalence `(i) ↔ (iii)` of the real PBH output-controllability theorem for any real kernel
matrix `K_C : Matrix V Q ℝ` satisfying `Im K_C = ker C`. -/
theorem outputPBH_real_iff_rank_pbhBlockMatrix [Fintype U] [Fintype P] [Fintype Q]
    {A : Matrix V V ℝ} {B : Matrix V U ℝ} {C : Matrix P V ℝ}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace (A.map (algebraMap ℝ ℂ)) ⊓
        LinearMap.ker (B.map (algebraMap ℝ ℂ)).transpose.mulVecLin ≤
      LinearMap.range (C.map (algebraMap ℝ ℂ)).transpose.mulVecLin)
    {K_C : Matrix V Q ℝ} (hKC : LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin) :
    let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
    IsOutputControllable A B C ↔
      (pbhBlockMatrix (A.map φ) (B.map φ) (K_C.map φ)).rank =
        (eigSet (A.map φ)).card * Fintype.card V := by
  intro φ
  have hCℂ : (C.map φ).rank = Fintype.card P := by rw [Matrix.rank_map, hC]
  rw [← isOutputControllable_map_iff φ A B C]
  exact outputPBH_iff_rank_pbhBlockMatrix hCℂ hN
    (range_map_eq_ker_map_of_range_eq_ker φ hKC)

end OutputPBHTheorem

/-! ### 2. Counterexample Showing Per-Eigenvalue PBH Output Rank Fails -/

section Counterexample

/-- Diagonal `2 × 2` state matrix `diag(1, 0)` for the Appendix A PBH counterexample. -/
def counterexA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Zero `2 × 1` input matrix for the Appendix A PBH counterexample. -/
def counterexB : Matrix (Fin 2) (Fin 1) ℝ := 0

/-- All-ones `1 × 2` output matrix `[1, 1]` for the Appendix A PBH counterexample. -/
def counterexC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

theorem counterexA_eq_diagonal :
    counterexA = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [counterexA]

/-- `counterexC` has full row rank `1`. -/
theorem counterexC_rank : counterexC.rank = 1 := by
  refine le_antisymm (counterexC.rank_le_card_height.trans (by simp)) ?_
  have hnz : counterexC *ᵥ (Pi.single 0 (1 : ℝ)) ≠ 0 := by
    intro h0; have h := congrFun h0 0; simp [counterexC, Matrix.mulVec, dotProduct] at h
  exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨counterexC *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩, hnz⟩))

/-- `counterexA` is diagonalizable, so `nontrivialJordanEigenvectorSubspace` vanishes on its
complexification. -/
theorem counterexA_nontrivialJordanEigenvectorSubspace :
    nontrivialJordanEigenvectorSubspace (counterexA.map (algebraMap ℝ ℂ)) = ⊥ := by
  have hdiag : counterexA.map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
    rw [counterexA_eq_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag]
  exact nontrivialJordanEigenvectorSubspace_eq_bot_of_isSimilar_diagonal (Matrix.IsSimilar.refl _)

/-- `(counterexA, counterexB, counterexC)` is not output controllable because `counterexB = 0`. -/
theorem not_isOutputControllable_counterex :
    ¬ IsOutputControllable counterexA counterexB counterexC := by
  rw [isOutputControllable_iff, outputControllabilityMatrix_def]
  have hzero : counterexC * Matrix.controllabilityMatrix counterexA counterexB = 0 := by
    ext i p; simp [Matrix.mul_apply, counterexB, Matrix.controllabilityMatrix_apply]
  rw [hzero, Matrix.rank_zero]; simp

/-- The eigenvalues of `counterexA` over `ℂ` are `{0, 1}`. -/
theorem eigSet_counterexA_complex :
    eigSet (counterexA.map (algebraMap ℝ ℂ)) = {(0 : ℂ), 1} := by
  have hdiag : counterexA.map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
    rw [counterexA_eq_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcp : (counterexA.map (algebraMap ℝ ℂ)).charpoly = (Polynomial.X - 1) * Polynomial.X := by
    rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_two]; simp
  ext μ; let _ := Classical.decEq ℂ
  rw [eigSet_def, Multiset.mem_toFinset, Polynomial.mem_roots
    ((counterexA.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero), Polynomial.IsRoot.def, hcp,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, mul_eq_zero,
    sub_eq_zero]
  simp [or_comm]

/-- For every scalar `μ : ℂ`, the single-eigenvalue matrix
`C_ℂ * [μ I - A_ℂ, B_ℂ]` of the counterexample has full row rank `1`. -/
theorem rank_counterexC_mul_fromCols_eq_one (μ : ℂ) :
    ((counterexC.map (algebraMap ℝ ℂ)) *
        Matrix.fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          counterexA.map (algebraMap ℝ ℂ)) (counterexB.map (algebraMap ℝ ℂ))).rank = 1 := by
  let M := (counterexC.map (algebraMap ℝ ℂ)) *
    Matrix.fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      counterexA.map (algebraMap ℝ ℂ)) (counterexB.map (algebraMap ℝ ℂ))
  refine le_antisymm (M.rank_le_card_height.trans (by simp)) ?_
  have hnz : ∃ v : Fin 2 ⊕ Fin 1 → ℂ, M *ᵥ v ≠ 0 := by
    by_cases hμ : μ = 0
    · refine ⟨Sum.elim (Pi.single 0 (1 : ℂ)) 0, fun h0 ↦ ?_⟩
      have h := congrFun h0 0
      simp [M, hμ, counterexC, counterexA, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.fromCols_apply_inl] at h
    · refine ⟨Sum.elim (Pi.single 1 (1 : ℂ)) 0, fun h0 ↦ ?_⟩
      have h : μ = 0 := by
        simpa [M, counterexC, counterexA, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.fromCols_apply_inl] using congrFun h0 0
      exact hμ h
  obtain ⟨v, hv⟩ := hnz
  exact Module.finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨M *ᵥ v, ⟨v, rfl⟩, hv⟩))

/-- **Appendix A counterexample witness**: `(counterexA, counterexB, counterexC)` satisfies `p < n`,
full row rank of `C`, and `N = ⊥`, yet is not output controllable even though
`rank (C [μ I - A, B]) = p` holds at every eigenvalue `μ`. -/
theorem counterexample_rank_mul_fromCols_not_iff_outputControllable :
    Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      counterexC.rank = Fintype.card (Fin 1) ∧
      nontrivialJordanEigenvectorSubspace (counterexA.map (algebraMap ℝ ℂ)) = ⊥ ∧
      ¬ IsOutputControllable counterexA counterexB counterexC ∧
      ∀ μ ∈ eigSet (counterexA.map (algebraMap ℝ ℂ)),
        ((counterexC.map (algebraMap ℝ ℂ)) *
          Matrix.fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            counterexA.map (algebraMap ℝ ℂ)) (counterexB.map (algebraMap ℝ ℂ))).rank =
          Fintype.card (Fin 1) :=
  ⟨by decide, counterexC_rank, counterexA_nontrivialJordanEigenvectorSubspace,
    not_isOutputControllable_counterex,
    fun μ _ ↦ by simpa using rank_counterexC_mul_fromCols_eq_one μ⟩

end Counterexample

/-! ### 3. Single-Uncontrollable-Eigenvalue PBH Corollary -/

section SingleUncontrollableCorollary

variable {K V U P : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- A scalar `μ : K` is an *uncontrollable eigenvalue* (uncontrollable mode) of `(A, B)` if the
PBH controllability pencil `[μ I - A, B]` drops below full row rank `|V|`. -/
def IsUncontrollableEigenvalue [Fintype U] (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    Prop :=
  (Matrix.fromCols (μ • (1 : Matrix V V K) - A) B).rank < Fintype.card V

/-- Definitional expansion of `IsUncontrollableEigenvalue`. -/
theorem isUncontrollableEigenvalue_def [Fintype U] (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    IsUncontrollableEigenvalue A B μ =
      ((Matrix.fromCols (μ • (1 : Matrix V V K) - A) B).rank < Fintype.card V) := rfl

private lemma ker_fromCols_transpose_sub (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    LinearMap.ker (Matrix.fromCols (μ • (1 : Matrix V V K) - A) B).transpose.mulVecLin =
      LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
        LinearMap.ker B.transpose.mulVecLin := by
  ext v
  simp only [Matrix.transpose_fromCols, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec,
    Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ext (_ | _) <;> rfl⟩

/-- `μ` is an uncontrollable eigenvalue of `(A, B)` iff `ker (μ I - Aᵀ) ∩ ker Bᵀ ≠ ⊥`. -/
theorem isUncontrollableEigenvalue_iff_ker_ne_bot [Fintype U] (A : Matrix V V K) (B : Matrix V U K)
    (μ : K) :
    IsUncontrollableEigenvalue A B μ ↔
      LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
        LinearMap.ker B.transpose.mulVecLin ≠ ⊥ := by
  let M : Matrix V (V ⊕ U) K := Matrix.fromCols (μ • (1 : Matrix V V K) - A) B
  have hle : M.transpose.rank ≤ Fintype.card V := M.transpose.rank_le_card_width
  have hfull : M.transpose.rank = Fintype.card V ↔
      LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
        LinearMap.ker B.transpose.mulVecLin = ⊥ := by
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    change Function.Injective M.transpose.mulVecLin ↔ _
    rw [← LinearMap.ker_eq_bot, ker_fromCols_transpose_sub]
  rw [isUncontrollableEigenvalue_def, ← Matrix.rank_transpose]
  change M.transpose.rank < Fintype.card V ↔ _
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, hfull]

/-- `μ` is an uncontrollable eigenvalue of `(A, B)` iff there exists a nonzero left eigenvector `v`
of `A` with `Aᵀ *ᵥ v = μ • v` and `Bᵀ *ᵥ v = 0`. -/
theorem isUncontrollableEigenvalue_iff_exists_left_eigenvector [Fintype U]
    (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    IsUncontrollableEigenvalue A B μ ↔
      ∃ v : V → K, v ≠ 0 ∧ A.transpose *ᵥ v = μ • v ∧ B.transpose *ᵥ v = 0 := by
  rw [isUncontrollableEigenvalue_iff_ker_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv0⟩; obtain ⟨hvA, hvB⟩ := Submodule.mem_inf.mp hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hvA
    exact ⟨v, hv0, hvA.symm, hvB⟩
  · rintro ⟨v, hv0, hvA, hvB⟩; refine ⟨v, Submodule.mem_inf.mpr ⟨?_, hvB⟩, hv0⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hvA, sub_self]

/-- Every uncontrollable eigenvalue of `(A, B)` lies in `eigSet A`. -/
theorem IsUncontrollableEigenvalue.mem_eigSet [Fintype U] {A : Matrix V V K} {B : Matrix V U K}
    {μ : K} (hμ : IsUncontrollableEigenvalue A B μ) :
    μ ∈ eigSet A := by
  obtain ⟨v, hv0, hvA, _⟩ := (isUncontrollableEigenvalue_iff_exists_left_eigenvector A B μ).mp hμ
  exact (mem_eigSet_transpose_iff A μ).mpr
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hvA, hv0⟩)

omit [Fintype V] in
private lemma fromCols_map_sub {L : Type*} [Field L] (φ : K →+* L)
    (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    Matrix.fromCols (φ μ • (1 : Matrix V V L) - A.map φ) (B.map φ) =
      (Matrix.fromCols (μ • (1 : Matrix V V K) - A) B).map φ := by
  ext i (j | j)
  · simp [Matrix.one_apply, apply_ite φ]
  · simp

/-- Field-extension invariance of `IsUncontrollableEigenvalue`. -/
theorem isUncontrollableEigenvalue_map_iff {L : Type*} [Field L] [Fintype U]
    (φ : K →+* L) (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    IsUncontrollableEigenvalue (A.map φ) (B.map φ) (φ μ) ↔ IsUncontrollableEigenvalue A B μ := by
  rw [isUncontrollableEigenvalue_def, isUncontrollableEigenvalue_def, fromCols_map_sub,
    Matrix.rank_map]

/-- Reduction of the PBH output-controllability criterion whenever every eigenvalue other than `μ₀`
is controllable. -/
theorem isOutputControllable_iff_rank_mul_fromCols_of_forall_ne [IsAlgClosed K]
    [Fintype U] [Fintype P] {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace A ⊓ LinearMap.ker B.transpose.mulVecLin ≤
      LinearMap.range C.transpose.mulVecLin)
    {μ₀ : K} (honly : ∀ μ : K, μ ≠ μ₀ → ¬ IsUncontrollableEigenvalue A B μ) :
    IsOutputControllable A B C ↔
      (C * Matrix.fromCols (μ₀ • (1 : Matrix V V K) - A) B).rank = Fintype.card P := by
  rw [outputPBH_iff_eigenspace_disjoint hC hN]
  have hsup :
      (⨆ μ ∈ eigSet A,
        LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
          LinearMap.ker B.transpose.mulVecLin) =
      LinearMap.ker (μ₀ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
        LinearMap.ker B.transpose.mulVecLin := by
    refine le_antisymm (iSup₂_le fun μ _ ↦ ?_) ?_
    · by_cases hμ : μ = μ₀
      · subst hμ; exact le_rfl
      · have hbot : LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
            LinearMap.ker B.transpose.mulVecLin = ⊥ :=
          not_not.mp ((isUncontrollableEigenvalue_iff_ker_ne_bot A B μ).not.mp (honly μ hμ))
        rw [hbot]; exact bot_le
    · by_cases hμ₀ : μ₀ ∈ eigSet A
      · exact le_biSup (fun μ ↦ LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
          LinearMap.ker B.transpose.mulVecLin) hμ₀
      · have hbot : LinearMap.ker (μ₀ • (1 : Matrix V V K) - A.transpose).mulVecLin = ⊥ := by
          by_contra hne
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, sub_eq_zero] at hv
          exact hμ₀ ((mem_eigSet_transpose_iff A μ₀).mpr
            (Module.End.hasEigenvalue_of_hasEigenvector
              ⟨Module.End.mem_eigenspace_iff.mpr hv.symm, hv0⟩))
        rw [hbot, bot_inf_eq]; exact bot_le
  rw [hsup, rank_mul_eq_card_iff_range_transpose_inf_ker_transpose_eq_bot hC,
    ker_fromCols_transpose_sub]

/-- **Single-Uncontrollable-Eigenvalue PBH Corollary** over an algebraically closed field: under
full row rank of `C`, `N ∩ ker Bᵀ ≤ Im Cᵀ`, and unique uncontrollable eigenvalue `μ₀`, `(A, B, C)`
is output controllable iff `rank (C [μ₀ I - A, B]) = |P|`. -/
theorem outputPBH_cor [IsAlgClosed K] [Fintype U] [Fintype P]
    {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace A ⊓ LinearMap.ker B.transpose.mulVecLin ≤
      LinearMap.range C.transpose.mulVecLin)
    {μ₀ : K} (huniq : IsUncontrollableEigenvalue A B μ₀ ∧
      ∀ μ : K, IsUncontrollableEigenvalue A B μ → μ = μ₀) :
    IsOutputControllable A B C ↔
      (C * Matrix.fromCols (μ₀ • (1 : Matrix V V K) - A) B).rank = Fintype.card P :=
  isOutputControllable_iff_rank_mul_fromCols_of_forall_ne hC hN
    fun μ hne hunc ↦ hne (huniq.2 μ hunc)

/-- **Real Single-Uncontrollable-Eigenvalue PBH Corollary** for real systems `(A, B, C)` whose
unique uncontrollable complex eigenvalue is real (`algebraMap ℝ ℂ μ₀`). -/
theorem outputPBH_cor_real [Fintype U] [Fintype P]
    {A : Matrix V V ℝ} {B : Matrix V U ℝ} {C : Matrix P V ℝ}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace (A.map (algebraMap ℝ ℂ)) ⊓
        LinearMap.ker (B.map (algebraMap ℝ ℂ)).transpose.mulVecLin ≤
      LinearMap.range (C.map (algebraMap ℝ ℂ)).transpose.mulVecLin)
    {μ₀ : ℝ}
    (huniq : IsUncontrollableEigenvalue (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))
        (algebraMap ℝ ℂ μ₀) ∧
      ∀ μ : ℂ, IsUncontrollableEigenvalue (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) μ →
        μ = algebraMap ℝ ℂ μ₀) :
    IsOutputControllable A B C ↔
      (C * Matrix.fromCols (μ₀ • (1 : Matrix V V ℝ) - A) B).rank = Fintype.card P := by
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hCℂ : (C.map φ).rank = Fintype.card P := by rw [Matrix.rank_map, hC]
  have hcor := outputPBH_cor (A := A.map φ) (B := B.map φ) (C := C.map φ) hCℂ hN huniq
  have hmap : C.map φ * Matrix.fromCols (φ μ₀ • (1 : Matrix V V ℂ) - A.map φ) (B.map φ) =
      (C * Matrix.fromCols (μ₀ • (1 : Matrix V V ℝ) - A) B).map φ := by
    rw [fromCols_map_sub]
    ext i s
    rcases s with j | j <;> simp [Matrix.mul_apply, map_sum, map_mul]
  rw [← isOutputControllable_map_iff φ A B C, hcor, hmap, Matrix.rank_map]

omit [DecidableEq V] in
/-- Swapping and negating the `A` block preserves rank: `rank (C [-A, B]) = rank (C [B, A])`. -/
theorem rank_mul_fromCols_neg_eq_rank_mul_fromCols_swap [Fintype U]
    (A : Matrix V V K) (B : Matrix V U K) (C : Matrix P V K) :
    (C * Matrix.fromCols (-A) B).rank = (C * Matrix.fromCols B A).rank := by
  have heq :
      LinearMap.range (C * Matrix.fromCols (-A) B).mulVecLin =
        LinearMap.range (C * Matrix.fromCols B A).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.mul_fromCols, Matrix.mul_neg,
      Matrix.fromCols_mulVec]
    constructor
    · rintro ⟨w, rfl⟩; refine ⟨Sum.elim (w ∘ Sum.inr) (-(w ∘ Sum.inl)), ?_⟩
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.neg_mulVec,
        add_comm]
    · rintro ⟨w, rfl⟩; refine ⟨Sum.elim (-(w ∘ Sum.inr)) (w ∘ Sum.inl), ?_⟩
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.neg_mulVec,
        neg_neg, add_comm]
  rw [Matrix.rank, Matrix.rank, heq]

/-- Specialization of `outputPBH_cor_real` at `μ₀ = 0`: when `0` is the unique uncontrollable
complex eigenvalue of `(A, B)`, `(A, B, C)` is output controllable iff
`(C * Matrix.fromCols B A).rank = |P|`. -/
theorem outputPBH_cor_real_zero [Fintype U] [Fintype P]
    {A : Matrix V V ℝ} {B : Matrix V U ℝ} {C : Matrix P V ℝ}
    (hC : C.rank = Fintype.card P)
    (hN : nontrivialJordanEigenvectorSubspace (A.map (algebraMap ℝ ℂ)) ⊓
        LinearMap.ker (B.map (algebraMap ℝ ℂ)).transpose.mulVecLin ≤
      LinearMap.range (C.map (algebraMap ℝ ℂ)).transpose.mulVecLin)
    (huniq : IsUncontrollableEigenvalue (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) 0 ∧
      ∀ μ : ℂ, IsUncontrollableEigenvalue (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) μ →
        μ = 0) :
    IsOutputControllable A B C ↔
      (C * Matrix.fromCols B A).rank = Fintype.card P := by
  have huniq' :
      IsUncontrollableEigenvalue (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))
          (algebraMap ℝ ℂ 0) ∧
        ∀ μ : ℂ, IsUncontrollableEigenvalue (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) μ →
          μ = algebraMap ℝ ℂ 0 := by
    simpa using huniq
  have h := outputPBH_cor_real hC hN huniq'
  rw [zero_smul, zero_sub, rank_mul_fromCols_neg_eq_rank_mul_fromCols_swap] at h; exact h

end SingleUncontrollableCorollary

end Papers.arxiv_2504_17417
