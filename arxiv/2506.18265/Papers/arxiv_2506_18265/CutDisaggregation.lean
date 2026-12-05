module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel de Roux, Zedong Peng, David E.
   Bernal Neira, "Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems",
   arXiv:2506.18265 (v1), https://arxiv.org/abs/2506.18265v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import PaperLib.Optimization.Conic.RotatedConeCuts
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Conic.CuttingPlane
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Cut Disaggregation for Binary Semidefinite Programs

This module formalizes the cut disaggregation and rotated second-order cone strengthening results
from Subsection `\ref{subsec:dissagregations}` of de Roux, Peng, and Bernal Neira
(`arXiv:2506.18265v1`) under standard Lean axioms, recalling the general principal-submatrix and
rotated-cone cut machinery from `PaperLib.Optimization.Conic.RotatedConeCuts`:

1. **Spectral rank-one disaggregation (Observation 2)**: any real symmetric positive semidefinite
   matrix decomposes as a nonnegatively weighted sum of outer products of orthonormal eigenvectors
   (`exists_spectral_sum_vecMulVec`), so verifying the rank-one quadratic cuts
   $v_j^\top X v_j \ge 0$ implies the aggregated Frobenius cut $\langle X, S \rangle \ge 0$
   (`observation_2_eig_disaggregation`).
2. **Second-order cone cut disaggregation (Lemma 2)**: for the bordered
   matrix $\begin{bmatrix} X & x \\ x^\top & 1 \end{bmatrix}$ on `Fin n ⊕ Unit` (and on
   `Fin (n + 1)` via `TauCeti.finSumUnitEquiv`), Schur-complement positive semidefiniteness
   $X - x x^\top \succeq 0$ validates every second-order cone cut $(w^\top x)^2 \le w^\top X w$
   (`soc_cut_valid_of_schur_psd`), while the sharp cut-only theorem (`lemma_2_soc_valid_of_cuts`)
   derives $\left\langle \begin{bmatrix} X & x \\ x^\top & 1 \end{bmatrix}, S \right\rangle \ge 0$
   from those cuts alone, and `lemma_2_soc_valid` recovers the paper's full statement.
3. **Kim--Kojima--Yamashita rotated second-order cone disaggregation (`\eqref{constr_rsoc}`)**:
   recalls `PaperLib.Optimization.Conic.RotatedConeCuts` to characterize positive
   semidefiniteness of a symmetric matrix via removing the $i$-th row and column
   (`posSemidef_iff_removeIdx`, handling both $X_{ii} > 0$ and $X_{ii} = 0$), relates membership in
   `ProperCone.rotatedSecondOrderCone` (`memRotatedSOC3`) to quadratic inequalities
   (`rsoc_cut_equiv`), derives validity from $X \succeq 0$ (`rsoc_cut_of_posSemidef`), and
   recovers the $2 \times 2$ minor rotated second-order cone cuts
   (`rsoc_cut_single_recovers_minor`, `rsoc_cut_e_add_sub_recovers_minor`,
   `rsoc_cut_minor_of_posSemidef`, `abs_entry_mul_two_le_diag_sum_of_memRotatedSOC3`).
4. **Non-vacuity and sharpness witnesses**: explicit `Fin 2` and `Fin 3` witnesses demonstrating
   non-diagonal PSD verification, separation of a non-PSD BSDP candidate by a single SOC/RSOC cut,
   and sharpness of `lemma_2_soc_valid_of_cuts` when the bordered matrix is not PSD.

## Main declarations

- `Papers.arxiv_2506_18265.exists_spectral_sum_vecMulVec`,
  `Papers.arxiv_2506_18265.observation_2_eig_disaggregation`,
  `Papers.arxiv_2506_18265.observation_2_eig_disaggregation_symm`.
- `Papers.arxiv_2506_18265.posSemidef_blockBorder_one_iff`,
  `Papers.arxiv_2506_18265.soc_cut_valid_of_schur_psd`,
  `Papers.arxiv_2506_18265.lemma_2_soc_valid_of_cuts`,
  `Papers.arxiv_2506_18265.lemma_2_soc_valid`,
  `Papers.arxiv_2506_18265.borderMatrix`,
  `Papers.arxiv_2506_18265.lemma_2_soc_valid_of_cuts_fin`,
  `Papers.arxiv_2506_18265.lemma_2_soc_valid_fin`.
- `Papers.arxiv_2506_18265.removeIdxMat`,
  `Papers.arxiv_2506_18265.removeIdxRow`,
  `Papers.arxiv_2506_18265.posSemidef_iff_removeIdx`,
  `Papers.arxiv_2506_18265.memRotatedSOC3`,
  `Papers.arxiv_2506_18265.memRotatedSOC3_iff`,
  `Papers.arxiv_2506_18265.rsoc_cut_equiv`,
  `Papers.arxiv_2506_18265.rsoc_cut_of_posSemidef`,
  `Papers.arxiv_2506_18265.rsoc_cut_single_recovers_minor`,
  `Papers.arxiv_2506_18265.rsoc_cut_e_add_sub_recovers_minor`,
  `Papers.arxiv_2506_18265.rsoc_cut_minor_of_posSemidef`,
  `Papers.arxiv_2506_18265.abs_entry_mul_two_le_diag_sum_of_memRotatedSOC3`.
- `Papers.arxiv_2506_18265.fin_two_bordered_psd_witness`,
  `Papers.arxiv_2506_18265.fin_two_soc_cut_detects_non_psd_witness`.

## Source correspondence

Corresponds to `arxiv-format.tex`, Section `\ref{oa_sec:3}`,
Subsection `\ref{subsec:dissagregations}`:
- Observation 2: `exists_spectral_sum_vecMulVec`, `observation_2_eig_disaggregation`,
  `observation_2_eig_disaggregation_symm`.
- Lemma 2: `posSemidef_blockBorder_one_iff`,
  `soc_cut_valid_of_schur_psd`, `lemma_2_soc_valid_of_cuts`, `lemma_2_soc_valid`,
  `borderMatrix`, `lemma_2_soc_valid_of_cuts_fin`, `lemma_2_soc_valid_fin`.
- Kim--Kojima--Yamashita RSOC disaggregation (`\eqref{constr_rsoc}`): `removeIdxMat`,
  `removeIdxRow`, `posSemidef_iff_removeIdx`, `memRotatedSOC3`, `memRotatedSOC3_iff`,
  `rsoc_cut_equiv`, `rsoc_cut_of_posSemidef`, `rsoc_cut_single_recovers_minor`,
  `rsoc_cut_e_add_sub_recovers_minor`, `rsoc_cut_minor_of_posSemidef`,
  `abs_entry_mul_two_le_diag_sum_of_memRotatedSOC3`.

## Source formula notes

None in this subsection (see `Papers/arxiv_2506_18265/README.md` for global notation notes).
-/

@[expose] public section

namespace Papers.arxiv_2506_18265

open scoped Matrix

/-! ### Trace and rank-one outer product helpers -/

private lemma trace_transpose_mul_vecMulVec {m : Type*} [Fintype m]
    (X : Matrix m m ℝ) (v : m → ℝ) :
    (Xᵀ * Matrix.vecMulVec v v).trace = v ⬝ᵥ (X *ᵥ v) := by
  rw [Matrix.trace_mul_vecMulVec, dotProduct_comm, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma trace_transpose_mul_sum_vecMulVec {m ι : Type*} [Fintype m] [Fintype ι]
    (X : Matrix m m ℝ) (lam : ι → ℝ) (v : ι → m → ℝ) :
    (Xᵀ * ∑ j : ι, lam j • Matrix.vecMulVec (v j) (v j)).trace =
      ∑ j : ι, lam j * (v j ⬝ᵥ (X *ᵥ v j)) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_transpose_mul_vecMulVec]

private lemma trace_mul_sum_vecMulVec {m ι : Type*} [Fintype m] [Fintype ι]
    (X : Matrix m m ℝ) (lam : ι → ℝ) (v : ι → m → ℝ) :
    (X * ∑ j : ι, lam j • Matrix.vecMulVec (v j) (v j)).trace =
      ∑ j : ι, lam j * (v j ⬝ᵥ (X *ᵥ v j)) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_vecMulVec]

private lemma vecMulVec_mulVec_self {m : Type*} [Fintype m] (x y w : m → ℝ) :
    Matrix.vecMulVec x y *ᵥ w = (y ⬝ᵥ w) • x := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma dotProduct_vecMulVec_self {m : Type*} [Fintype m] (x w : m → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec x x *ᵥ w) = (w ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm x w, sq]

private lemma nonneg_weights_of_orthonormal_sum_vecMulVec {m ι : Type*} [Fintype m] [Fintype ι]
    {S : Matrix m m ℝ} {lam : ι → ℝ} {v : ι → m → ℝ}
    (hS : S.PosSemidef)
    (hv : Orthonormal ℝ (fun j ↦ WithLp.toLp 2 (v j)))
    (hS_eq : S = ∑ j : ι, lam j • Matrix.vecMulVec (v j) (v j)) :
    ∀ k : ι, 0 ≤ lam k := by
  classical
  intro k
  have hnn : 0 ≤ v k ⬝ᵥ (S *ᵥ v k) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (v k)
  have hval : v k ⬝ᵥ (S *ᵥ v k) = lam k := by
    rw [hS_eq, Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ j : ι,
        v k ⬝ᵥ ((lam j • Matrix.vecMulVec (v j) (v j)) *ᵥ v k) =
          if k = j then lam k else 0 := by
      intro j
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_self,
        dotProduct_smul, smul_eq_mul]
      have hdot : v k ⬝ᵥ v j =
          inner ℝ (WithLp.toLp 2 (v k)) (WithLp.toLp 2 (v j)) := by
        rw [PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [mul_comm]
      have hjk : v j ⬝ᵥ v k = v k ⬝ᵥ v j := dotProduct_comm _ _
      rw [hjk, hdot, (orthonormal_iff_ite.mp hv) k j]
      split_ifs with hkj
      · subst hkj; ring
      · ring
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith

/-! ### Spectral eigenvalue cut disaggregation -/

/-- Spectral rank-one outer-product decomposition of a real symmetric positive semidefinite
matrix `S` into nonnegative eigenvalues and an orthonormal eigenvector family. -/
theorem exists_spectral_sum_vecMulVec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm ∧ S.PosSemidef) :
    ∃ (lam : Fin n → ℝ) (v : Fin n → Fin n → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      Orthonormal ℝ (fun j ↦ WithLp.toLp 2 (v j)) ∧
      S = ∑ j, lam j • Matrix.vecMulVec (v j) (v j) := by
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS.1
  let lam : Fin n → ℝ := hH.eigenvalues
  let v : Fin n → Fin n → ℝ := fun j ↦ (hH.eigenvectorBasis j).ofLp
  refine ⟨lam, v, ?_, ?_, ?_⟩
  · exact fun j ↦ hH.posSemidef_iff_eigenvalues_nonneg.mp hS.2 j
  · convert hH.eigenvectorBasis.orthonormal using 1
  · have hspec := hH.spectral_theorem
    ext a b
    have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) hspec
    rw [Unitary.conjStarAlgAut_apply] at hab
    rw [hab]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    calc ∑ x : Fin n,
          (∑ x_1 : Fin n,
            (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) a x_1 *
              if x_1 = x then lam x_1 else 0) *
            (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) b x
        = ∑ x : Fin n,
            ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) a x * lam x) *
              (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) b x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy
            simp [hy]
          · intro hx
            exact False.elim (hx (Finset.mem_univ x))
      _ = ∑ j : Fin n, lam j * (v j a * v j b) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [v, Matrix.IsHermitian.eigenvectorUnitary_apply]
          ring

/-- Any nonnegatively weighted rank-one sum `S = ∑ j, lam j • v j v jᵀ` has nonnegative Frobenius
pairing `0 ≤ (Xᵀ * S).trace` whenever each rank-one cut `0 ≤ v j ⬝ᵥ (X *ᵥ v j)` holds. -/
theorem observation_2_eig_disaggregation {n k : ℕ} {X S : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin k → ℝ} {v : Fin k → Fin n → ℝ}
    (hS : S = ∑ j : Fin k, lam j • Matrix.vecMulVec (v j) (v j))
    (hlam : ∀ j, 0 ≤ lam j)
    (hcuts : ∀ j, 0 ≤ v j ⬝ᵥ (X *ᵥ v j)) :
    0 ≤ (Xᵀ * S).trace := by
  rw [hS, trace_transpose_mul_sum_vecMulVec]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hcuts j)

/-- Symmetric specialization of `observation_2_eig_disaggregation` concluding `0 ≤ (X * S).trace`.
-/
theorem observation_2_eig_disaggregation_symm {n k : ℕ} {X S : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm)
    {lam : Fin k → ℝ} {v : Fin k → Fin n → ℝ}
    (hS : S = ∑ j : Fin k, lam j • Matrix.vecMulVec (v j) (v j))
    (hlam : ∀ j, 0 ≤ lam j)
    (hcuts : ∀ j, 0 ≤ v j ⬝ᵥ (X *ᵥ v j)) :
    0 ≤ (X * S).trace := by
  rw [← hX.eq]
  exact observation_2_eig_disaggregation hS hlam hcuts

/-! ### Second-order cone cut disaggregation -/

/-- Schur complement equivalence for a unit-bordered matrix:
`Matrix.blockBorder X x 1` is positive semidefinite if and only if `X - x xᵀ` is positive
semidefinite. -/
theorem posSemidef_blockBorder_one_iff {m : Type*} [Finite m]
    (X : Matrix m m ℝ) (x : m → ℝ) :
    (Matrix.blockBorder X x 1).PosSemidef ↔ (X - Matrix.vecMulVec x x).PosSemidef := by
  cases nonempty_fintype m
  have hherm : (Matrix.blockBorder X x 1).IsHermitian ↔
      (X - Matrix.vecMulVec x x).IsHermitian := by
    rw [Matrix.isHermitian_blockBorder_iff_of_trivialStar, Matrix.isHermitian_iff_isSymm,
      Matrix.isHermitian_iff_isSymm]
    refine ⟨fun hX ↦ Matrix.IsSymm.sub hX ?_, fun hsub ↦ ?_⟩
    · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    · have hvec : (Matrix.vecMulVec x x).IsSymm := by
        ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
      simpa using hsub.add hvec
  have hquad : ∀ (w : m → ℝ) (z : ℝ),
      Sum.elim w (fun _ ↦ z) ⬝ᵥ (Matrix.blockBorder X x 1 *ᵥ Sum.elim w (fun _ ↦ z)) =
        w ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ w) + (w ⬝ᵥ x + z) ^ 2 := by
    intro w z
    rw [Matrix.dotProduct_blockBorder_mulVec, Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_vecMulVec_self, dotProduct_comm x w]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hq⟩ ↦ ⟨hherm.mp hH, fun w ↦ ?_⟩, fun ⟨hH, hq⟩ ↦ ⟨hherm.mpr hH, fun v ↦ ?_⟩⟩
  · have hv := hq (Sum.elim w fun _ ↦ -(w ⬝ᵥ x))
    rw [star_trivial, hquad w (-(w ⬝ᵥ x)), add_neg_cancel, sq, mul_zero, add_zero] at hv
    simpa only [star_trivial] using hv
  · have hv_eq : v = Sum.elim (v ∘ Sum.inl) (fun _ ↦ v (Sum.inr ())) := by
      ext (i | _) <;> rfl
    rw [star_trivial, hv_eq, hquad]
    have hw : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ (v ∘ Sum.inl)) := by
      simpa only [star_trivial] using hq (v ∘ Sum.inl)
    exact add_nonneg hw (sq_nonneg _)

/-- Every second-order cone cut `(w ⬝ᵥ x) ^ 2 ≤ w ⬝ᵥ (X *ᵥ w)` is valid whenever
`(X - Matrix.vecMulVec x x).PosSemidef`. -/
theorem soc_cut_valid_of_schur_psd {m : Type*} [Fintype m]
    {X : Matrix m m ℝ} {x : m → ℝ}
    (hschur : (X - Matrix.vecMulVec x x).PosSemidef) (w : m → ℝ) :
    (w ⬝ᵥ x) ^ 2 ≤ w ⬝ᵥ (X *ᵥ w) := by
  have hnn := hschur.dotProduct_mulVec_nonneg w
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_self] at hnn
  linarith

/-- Sharp second-order cone cut disaggregation: assuming only `X.IsSymm`, nonnegative weights
`0 ≤ lam j`, and the quadratic cuts
`((v j ∘ Sum.inl) ⬝ᵥ x) ^ 2 ≤ (v j ∘ Sum.inl) ⬝ᵥ (X *ᵥ (v j ∘ Sum.inl))`,
the bordered matrix `Matrix.blockBorder X x 1` satisfies
`0 ≤ ((Matrix.blockBorder X x 1)ᵀ * S).trace` for
`S = ∑ j, lam j • Matrix.vecMulVec (v j) (v j)`. -/
theorem lemma_2_soc_valid_of_cuts {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    {lam : ι → ℝ} {v : ι → Fin n ⊕ Unit → ℝ}
    (hX : X.IsSymm)
    (hS : S = ∑ j : ι, lam j • Matrix.vecMulVec (v j) (v j))
    (hlam : ∀ j, 0 ≤ lam j)
    (hcuts : ∀ j, ((v j ∘ Sum.inl) ⬝ᵥ x) ^ 2 ≤ (v j ∘ Sum.inl) ⬝ᵥ (X *ᵥ (v j ∘ Sum.inl))) :
    0 ≤ ((Matrix.blockBorder X x 1)ᵀ * S).trace := by
  have hsymm : (Matrix.blockBorder X x 1).IsSymm :=
    (Matrix.isSymm_blockBorder_iff X x 1).mpr hX
  rw [hS, hsymm.eq, trace_mul_sum_vecMulVec]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) ?_
  have hv_eq : v j = Sum.elim (v j ∘ Sum.inl) (fun _ ↦ v j (Sum.inr ())) := by
    ext (i | _) <;> rfl
  rw [hv_eq, Matrix.dotProduct_blockBorder_mulVec, dotProduct_comm x (v j ∘ Sum.inl)]
  have hsq : 0 ≤ ((v j ∘ Sum.inl) ⬝ᵥ x + v j (Sum.inr ())) ^ 2 := sq_nonneg _
  have hcut := hcuts j
  linarith

/-- Full second-order cone cut disaggregation statement matching the bordered-PSD formulation:
for `(Matrix.blockBorder X x 1).PosSemidef`, an orthonormal spectral decomposition
`S = ∑ j, lam j • v j v jᵀ` of `S.PosSemidef`, and the cuts
`((v j ∘ Sum.inl) ⬝ᵥ x) ^ 2 ≤ (v j ∘ Sum.inl) ⬝ᵥ (X *ᵥ (v j ∘ Sum.inl))`, we obtain
`0 ≤ ((Matrix.blockBorder X x 1)ᵀ * S).trace`. -/
theorem lemma_2_soc_valid {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    {lam : Fin (n + 1) → ℝ} {v : Fin (n + 1) → Fin n ⊕ Unit → ℝ}
    (hpsd : (Matrix.blockBorder X x 1).PosSemidef)
    (hS : S.PosSemidef)
    (hv : Orthonormal ℝ (fun j ↦ WithLp.toLp 2 (v j)))
    (hS_eq : S = ∑ j : Fin (n + 1), lam j • Matrix.vecMulVec (v j) (v j))
    (hcuts : ∀ j, ((v j ∘ Sum.inl) ⬝ᵥ x) ^ 2 ≤ (v j ∘ Sum.inl) ⬝ᵥ (X *ᵥ (v j ∘ Sum.inl))) :
    0 ≤ ((Matrix.blockBorder X x 1)ᵀ * S).trace := by
  have hX : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp <|
    (Matrix.isHermitian_blockBorder_iff_of_trivialStar X x 1).mp hpsd.isHermitian
  have hlam : ∀ j, 0 ≤ lam j := nonneg_weights_of_orthonormal_sum_vecMulVec hS hv hS_eq
  exact lemma_2_soc_valid_of_cuts hX hS_eq hlam hcuts

/-- The `(n + 1) × (n + 1)` bordered matrix `[[X, x], [xᵀ, 1]]` indexed by `Fin (n + 1)` via
`TauCeti.finSumUnitEquiv n`. -/
def borderMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Matrix.blockBorder X x 1).submatrix
    (TauCeti.finSumUnitEquiv n).symm (TauCeti.finSumUnitEquiv n).symm

/-- Definitional formula for `borderMatrix`. -/
lemma borderMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    borderMatrix X x =
      (Matrix.blockBorder X x 1).submatrix
        (TauCeti.finSumUnitEquiv n).symm (TauCeti.finSumUnitEquiv n).symm := rfl

@[simp, grind =] lemma borderMatrix_castSucc_castSucc {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    borderMatrix X x i.castSucc j.castSucc = X i j := by
  simp [borderMatrix]

@[simp, grind =] lemma borderMatrix_castSucc_last {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    borderMatrix X x i.castSucc (Fin.last n) = x i := by
  simp [borderMatrix]

@[simp, grind =] lemma borderMatrix_last_castSucc {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (j : Fin n) :
    borderMatrix X x (Fin.last n) j.castSucc = x j := by
  simp [borderMatrix]

@[simp, grind =] lemma borderMatrix_last_last {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    borderMatrix X x (Fin.last n) (Fin.last n) = 1 := by
  simp [borderMatrix]

/-- `borderMatrix X x` is symmetric if and only if `X` is symmetric. -/
theorem isSymm_borderMatrix_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (borderMatrix X x).IsSymm ↔ X.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have hij := h.apply i.castSucc j.castSucc
    simpa [borderMatrix] using hij
  · exact ((Matrix.isSymm_blockBorder_iff X x 1).mpr h).submatrix (TauCeti.finSumUnitEquiv n).symm

/-- `borderMatrix X x` is positive semidefinite if and only if `(X - x xᵀ).PosSemidef`. -/
theorem posSemidef_borderMatrix_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (borderMatrix X x).PosSemidef ↔ (X - Matrix.vecMulVec x x).PosSemidef := by
  rw [← posSemidef_blockBorder_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix (TauCeti.finSumUnitEquiv n).symm⟩
  have hsub :
      (borderMatrix X x).submatrix (TauCeti.finSumUnitEquiv n) (TauCeti.finSumUnitEquiv n) =
        Matrix.blockBorder X x 1 := by
    ext i j
    simp [borderMatrix]
  exact hsub ▸ h.submatrix (TauCeti.finSumUnitEquiv n)

/-- Sharp second-order cone cut disaggregation on `Fin (n + 1)`, using `Fin.init (v j)` for the
first `n` coordinates of each `v j : Fin (n + 1) → ℝ`. -/
theorem lemma_2_soc_valid_of_cuts_fin {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
    (hX : X.IsSymm)
    (hS : S = ∑ j : ι, lam j • Matrix.vecMulVec (v j) (v j))
    (hlam : ∀ j, 0 ≤ lam j)
    (hcuts : ∀ j, (Fin.init (v j) ⬝ᵥ x) ^ 2 ≤ Fin.init (v j) ⬝ᵥ (X *ᵥ Fin.init (v j))) :
    0 ≤ ((borderMatrix X x)ᵀ * S).trace := by
  let e := TauCeti.finSumUnitEquiv n
  let v' : ι → Fin n ⊕ Unit → ℝ := fun j ↦ v j ∘ e
  let S' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := S.submatrix e e
  have hS' : S' = ∑ j : ι, lam j • Matrix.vecMulVec (v' j) (v' j) := by
    ext a b
    simp [S', v', hS, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hcuts' :
      ∀ j, ((v' j ∘ Sum.inl) ⬝ᵥ x) ^ 2 ≤ (v' j ∘ Sum.inl) ⬝ᵥ (X *ᵥ (v' j ∘ Sum.inl)) := by
    intro j
    have hinit : v' j ∘ Sum.inl = Fin.init (v j) := by
      ext i; simp [v', e, Fin.init]
    simpa only [hinit] using hcuts j
  have htr : ((borderMatrix X x)ᵀ * S).trace = ((Matrix.blockBorder X x 1)ᵀ * S').trace := by
    have hbm_t : (borderMatrix X x)ᵀ =
        (Matrix.blockBorder X x 1)ᵀ.submatrix e.symm e.symm := by
      ext i j; rfl
    rw [hbm_t]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, S', Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp
  rw [htr]
  exact lemma_2_soc_valid_of_cuts hX hS' hlam hcuts'

/-- Full second-order cone cut disaggregation on `Fin (n + 1)` assuming
`(borderMatrix X x).PosSemidef`, `S.PosSemidef`, orthonormality, and the SOC cuts. -/
theorem lemma_2_soc_valid_fin {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam : Fin (n + 1) → ℝ} {v : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hpsd : (borderMatrix X x).PosSemidef)
    (hS : S.PosSemidef)
    (hv : Orthonormal ℝ (fun j ↦ WithLp.toLp 2 (v j)))
    (hS_eq : S = ∑ j : Fin (n + 1), lam j • Matrix.vecMulVec (v j) (v j))
    (hcuts : ∀ j, (Fin.init (v j) ⬝ᵥ x) ^ 2 ≤ Fin.init (v j) ⬝ᵥ (X *ᵥ Fin.init (v j))) :
    0 ≤ ((borderMatrix X x)ᵀ * S).trace := by
  have hX : X.IsSymm := (isSymm_borderMatrix_iff X x).mp
    (Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian)
  have hlam : ∀ j, 0 ≤ lam j := nonneg_weights_of_orthonormal_sum_vecMulVec hS hv hS_eq
  exact lemma_2_soc_valid_of_cuts_fin hX hS_eq hlam hcuts

/-! ### Kim--Kojima--Yamashita rotated second-order cone disaggregation -/

/-- Principal `n × n` submatrix obtained by deleting row `i` and column `i` from `X`. -/
abbrev removeIdxMat {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.removeIdxMat X i

/-- Definitional formula for `removeIdxMat`. -/
lemma removeIdxMat_def {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    removeIdxMat X i = X.submatrix i.succAbove i.succAbove :=
  Matrix.removeIdxMat_def X i

/-- Entrywise formula for `removeIdxMat`. -/
@[simp, grind =] lemma removeIdxMat_apply {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (k l : Fin n) :
    removeIdxMat X i k l = X (i.succAbove k) (i.succAbove l) :=
  Matrix.removeIdxMat_apply X i k l

/-- Symmetry of `removeIdxMat X i` inherited from `X.IsSymm`. -/
theorem isSymm_removeIdxMat {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.IsSymm) (i : Fin (n + 1)) : (removeIdxMat X i).IsSymm :=
  Matrix.isSymm_removeIdxMat hX i

/-- Off-diagonal vector obtained by deleting entry `i` from the `i`-th row of `X`. -/
abbrev removeIdxRow {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    Fin n → ℝ :=
  Matrix.removeIdxRow X i

/-- Definitional formula for `removeIdxRow`. -/
lemma removeIdxRow_def {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    removeIdxRow X i = fun k ↦ X i (i.succAbove k) :=
  Matrix.removeIdxRow_def X i

/-- Entrywise formula for `removeIdxRow`. -/
@[simp, grind =] lemma removeIdxRow_apply {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (k : Fin n) :
    removeIdxRow X i k = X i (i.succAbove k) :=
  Matrix.removeIdxRow_apply X i k

/-- Decomposition of the quadratic form `w ⬝ᵥ (X *ᵥ w)` around coordinate `i` for symmetric `X`.
-/
theorem dotProduct_mulVec_eq_removeIdx {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.IsSymm) (i : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    w ⬝ᵥ (X *ᵥ w) =
      X i i * (w i) ^ 2 +
        2 * w i * ((fun k ↦ w (i.succAbove k)) ⬝ᵥ removeIdxRow X i) +
        (fun k ↦ w (i.succAbove k)) ⬝ᵥ (removeIdxMat X i *ᵥ fun k ↦ w (i.succAbove k)) :=
  Matrix.dotProduct_mulVec_eq_removeIdx hX i w

/-- Characterization of positive semidefiniteness of a symmetric `(n + 1) × (n + 1)` matrix `X`
via deleting row and column `i`: `X.PosSemidef` holds if and only if `0 ≤ X i i`,
`(removeIdxMat X i).PosSemidef`, and
`(X i i • removeIdxMat X i - Matrix.vecMulVec (removeIdxRow X i) (removeIdxRow X i)).PosSemidef`.
This handles both `X i i > 0` and `X i i = 0`. -/
theorem posSemidef_iff_removeIdx {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.IsSymm) (i : Fin (n + 1)) :
    X.PosSemidef ↔
      0 ≤ X i i ∧
      (removeIdxMat X i).PosSemidef ∧
      (X i i • removeIdxMat X i -
        Matrix.vecMulVec (removeIdxRow X i) (removeIdxRow X i)).PosSemidef :=
  Matrix.posSemidef_iff_removeIdx hX i

/-- Membership of `(r, s, t)` in the 3-dimensional rotated second-order cone
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 1))`. -/
abbrev memRotatedSOC3 (r s t : ℝ) : Prop :=
  ProperCone.memRotatedSOC r s ![t]

/-- Definitional formula for `memRotatedSOC3`. -/
lemma memRotatedSOC3_def (r s t : ℝ) :
    memRotatedSOC3 r s t =
      (WithLp.toLp 2
          (WithLp.toLp 2 (r, s),
            (WithLp.toLp 2 (![t] : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 1))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 1))) :=
  ProperCone.memRotatedSOC_def r s ![t]

/-- Characterization of `memRotatedSOC3 r s t` as `0 ≤ r ∧ 0 ≤ s ∧ t ^ 2 ≤ 2 * r * s`. -/
theorem memRotatedSOC3_iff (r s t : ℝ) :
    memRotatedSOC3 r s t ↔ 0 ≤ r ∧ 0 ≤ s ∧ t ^ 2 ≤ 2 * r * s := by
  simp

/-- Equivalence between the rotated second-order cone cut
`memRotatedSOC3 (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar)) (√2 * (wbar ⬝ᵥ removeIdxRow X i))`
and the pair of quadratic inequalities
`0 ≤ wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar)` and
`(wbar ⬝ᵥ removeIdxRow X i) ^ 2 ≤ wbar ⬝ᵥ ((X i i • removeIdxMat X i) *ᵥ wbar)` when `0 ≤ X i i`.
-/
theorem rsoc_cut_equiv {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (i : Fin (n + 1)) (hdiag : 0 ≤ X i i) (wbar : Fin n → ℝ) :
    memRotatedSOC3 (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar))
        (√2 * (wbar ⬝ᵥ removeIdxRow X i)) ↔
      0 ≤ wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar) ∧
        (wbar ⬝ᵥ removeIdxRow X i) ^ 2 ≤
          wbar ⬝ᵥ ((X i i • removeIdxMat X i) *ᵥ wbar) :=
  Matrix.rsoc_cut_equiv i hdiag wbar

/-- Every positive semidefinite matrix `X` satisfies the rotated second-order cone disaggregation
cuts for every index `i : Fin (n + 1)` and test vector `wbar : Fin n → ℝ`. -/
theorem rsoc_cut_of_posSemidef {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.PosSemidef) (i : Fin (n + 1)) (wbar : Fin n → ℝ) :
    memRotatedSOC3 (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar))
      (√2 * (wbar ⬝ᵥ removeIdxRow X i)) :=
  Matrix.rsoc_cut_of_posSemidef hX i wbar

/-- Specializing `rsoc_cut_of_posSemidef` to `wbar = Pi.single j 1` recovers the `2 × 2` principal
minor rotated second-order cone cut
`memRotatedSOC3 (X i i) (X (i.succAbove j) (i.succAbove j)) (√2 * X i (i.succAbove j))`. -/
theorem rsoc_cut_single_recovers_minor {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.PosSemidef) (i : Fin (n + 1)) (j : Fin n) :
    memRotatedSOC3 (X i i) (X (i.succAbove j) (i.succAbove j)) (√2 * X i (i.succAbove j)) :=
  Matrix.rsoc_cut_single_recovers_minor hX i j

/-- Evaluating the rotated second-order cone cut at `w = e_i ± e_k` (`k = i.succAbove j`)
recovers the `2 × 2` principal minor rotated second-order cone cut. -/
theorem rsoc_cut_e_add_sub_recovers_minor {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (i : Fin (n + 1)) (j : Fin n) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let w : Fin (n + 1) → ℝ := Pi.single i 1 + s • Pi.single (i.succAbove j) 1
    let wbar : Fin n → ℝ := fun l ↦ w (i.succAbove l)
    memRotatedSOC3 (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar))
        (√2 * (wbar ⬝ᵥ removeIdxRow X i)) ↔
      memRotatedSOC3 (X i i) (X (i.succAbove j) (i.succAbove j))
        (√2 * X i (i.succAbove j)) :=
  Matrix.rsoc_cut_e_add_sub_recovers_minor i j s hs

/-- Rotated second-order cone minor cut `memRotatedSOC3 (X i i) (X k k) (√2 * X i k)` for all
pairs `(i, k)` of indices of a positive semidefinite matrix `X`. -/
theorem rsoc_cut_minor_of_posSemidef {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.PosSemidef) (i k : Fin (n + 1)) :
    memRotatedSOC3 (X i i) (X k k) (√2 * X i k) :=
  Matrix.rsoc_cut_minor_of_posSemidef hX i k

/-- Any `2 × 2` minor rotated second-order cone cut implies the polyhedral off-diagonal bound
`2 * |c| ≤ a + b`. -/
theorem abs_entry_mul_two_le_diag_sum_of_memRotatedSOC3 {a b c : ℝ}
    (h : memRotatedSOC3 a b (√2 * c)) :
    2 * |c| ≤ a + b :=
  Matrix.abs_entry_mul_two_le_diag_sum_of_memRotatedSOC h

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-diagonal witness on `Fin 2` and `Fin 3`:
for `X = !![1, 1/2; 1/2, 1]` and `x = ![1/2, 1/2]`, `X - x xᵀ` and `borderMatrix X x` are
positive semidefinite, every SOC cut `(w ⬝ᵥ x)^2 ≤ w ⬝ᵥ (X *ᵥ w)` holds, and the RSOC cut
holds for `i = 0`, `wbar = ![1, 1]` as well as on the `2 × 2` minor `(1, 1, √2 / 2)`. -/
theorem fin_two_bordered_psd_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    X.IsSymm ∧
      (X - Matrix.vecMulVec x x).PosSemidef ∧
      (Matrix.blockBorder X x 1).PosSemidef ∧
      (borderMatrix X x).PosSemidef ∧
      memRotatedSOC3 ((borderMatrix X x) 0 0)
        ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ (removeIdxMat (borderMatrix X x) 0 *ᵥ ![1, 1]))
        (√2 * ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ removeIdxRow (borderMatrix X x) 0)) ∧
      memRotatedSOC3 ((borderMatrix X x) 0 0) ((borderMatrix X x) 1 1)
        (√2 * (borderMatrix X x) 0 1) := by
  intro X x
  have hX_symm : X.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hschur_herm : (X - Matrix.vecMulVec x x).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine hX_symm.sub ?_
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hschur : (X - Matrix.vecMulVec x x).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hschur_herm fun w ↦ ?_
    rw [star_trivial]
    have hcalc : w ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ w) =
        (3 / 4 : ℝ) * (w 0) ^ 2 + (1 / 2 : ℝ) * (w 0 * w 1) + (3 / 4 : ℝ) * (w 1) ^ 2 := by
      simp only [X, x, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hcalc]
    nlinarith [sq_nonneg (w 0 + w 1), sq_nonneg (w 0), sq_nonneg (w 1)]
  have hblk : (Matrix.blockBorder X x 1).PosSemidef :=
    (posSemidef_blockBorder_one_iff X x).mpr hschur
  have hbm : (borderMatrix X x).PosSemidef :=
    (posSemidef_borderMatrix_iff X x).mpr hschur
  exact ⟨hX_symm, hschur, hblk, hbm,
    rsoc_cut_of_posSemidef hbm 0 ![1, 1],
    rsoc_cut_single_recovers_minor hbm 0 0⟩

/-- Sharpness and separation witness on `Fin 2` and `Fin 3`:
for the BSDP candidate `X = I₂` and `x = ![1, 1]` (satisfying `X.PosSemidef` and `diag X = x`),
`X - x xᵀ` and `borderMatrix X x` fail positive semidefiniteness, detected by both the SOC cut at
`w = ![1, 1]` and the RSOC cut at `i = 2`, `wbar = ![1, 1]`; meanwhile `lemma_2_soc_valid_of_cuts`
still certifies `0 ≤ ((Matrix.blockBorder X x 1)ᵀ * S).trace` on `S = v vᵀ` for
`v = Sum.elim ![1, -1] (fun _ ↦ 1)`. -/
theorem fin_two_soc_cut_detects_non_psd_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 ⊕ Unit → ℝ := Sum.elim ![1, -1] (fun _ ↦ 1)
    let S : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := Matrix.vecMulVec v v
    X.PosSemidef ∧
      (∀ i, X i i = x i) ∧
      (w ⬝ᵥ (X *ᵥ w) < (w ⬝ᵥ x) ^ 2) ∧
      ¬ (X - Matrix.vecMulVec x x).PosSemidef ∧
      ¬ (Matrix.blockBorder X x 1).PosSemidef ∧
      ¬ (borderMatrix X x).PosSemidef ∧
      ¬ memRotatedSOC3 ((borderMatrix X x) 2 2)
          (w ⬝ᵥ (removeIdxMat (borderMatrix X x) 2 *ᵥ w))
          (√2 * (w ⬝ᵥ removeIdxRow (borderMatrix X x) 2)) ∧
      S.PosSemidef ∧
      0 ≤ ((Matrix.blockBorder X x 1)ᵀ * S).trace := by
  intro X x w v S
  have hX_psd : X.PosSemidef := Matrix.PosSemidef.one
  have hdiag : ∀ i, X i i = x i := fun i ↦ by fin_cases i <;> simp [X, x]
  have hfail : w ⬝ᵥ (X *ᵥ w) < (w ⬝ᵥ x) ^ 2 := by
    norm_num [X, x, w, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hnot_schur : ¬ (X - Matrix.vecMulVec x x).PosSemidef := fun h ↦ by
    have hle := soc_cut_valid_of_schur_psd h w
    linarith
  have hnot_blk : ¬ (Matrix.blockBorder X x 1).PosSemidef := fun h ↦
    hnot_schur ((posSemidef_blockBorder_one_iff X x).mp h)
  have hnot_bm : ¬ (borderMatrix X x).PosSemidef := fun h ↦
    hnot_schur ((posSemidef_borderMatrix_iff X x).mp h)
  have hnot_rsoc : ¬ memRotatedSOC3 ((borderMatrix X x) 2 2)
      (w ⬝ᵥ (removeIdxMat (borderMatrix X x) 2 *ᵥ w))
      (√2 * (w ⬝ᵥ removeIdxRow (borderMatrix X x) 2)) := by
    rw [memRotatedSOC3_iff, mul_pow, Real.sq_sqrt zero_le_two]
    have h22 : (borderMatrix X x) 2 2 = 1 := by
      simpa using borderMatrix_last_last X x
    have hquad : w ⬝ᵥ (removeIdxMat (borderMatrix X x) 2 *ᵥ w) = 2 := by
      have hsub : removeIdxMat (borderMatrix X x) 2 = X := by
        ext i j
        have hi : (2 : Fin 3).succAbove i = i.castSucc := by fin_cases i <;> rfl
        have hj : (2 : Fin 3).succAbove j = j.castSucc := by fin_cases j <;> rfl
        rw [removeIdxMat_apply, hi, hj, borderMatrix_castSucc_castSucc]
      rw [hsub]
      norm_num [X, w, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hrow : w ⬝ᵥ removeIdxRow (borderMatrix X x) 2 = 2 := by
      have hrow_eq : removeIdxRow (borderMatrix X x) 2 = x := by
        ext j
        have hj : (2 : Fin 3).succAbove j = j.castSucc := by fin_cases j <;> rfl
        rw [removeIdxRow_apply, hj]
        simpa using borderMatrix_last_castSucc X x j
      rw [hrow_eq]
      norm_num [x, w, dotProduct, Fin.sum_univ_two]
    rw [h22, hquad, hrow]
    norm_num
  have hS_psd : S.PosSemidef := Matrix.posSemidef_vecMulVec_self v
  have hS_sum : S = ∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℝ)) j • Matrix.vecMulVec v v := by
    simp [S]
  have hcuts : ∀ _ : Fin 1,
      ((v ∘ Sum.inl) ⬝ᵥ x) ^ 2 ≤ (v ∘ Sum.inl) ⬝ᵥ (X *ᵥ (v ∘ Sum.inl)) := fun _ ↦ by
    have hinl : v ∘ Sum.inl = ![1, -1] := by ext i; rfl
    rw [hinl]
    norm_num [X, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have htr : 0 ≤ ((Matrix.blockBorder X x 1)ᵀ * S).trace :=
    lemma_2_soc_valid_of_cuts Matrix.isSymm_one hS_sum (fun _ ↦ zero_le_one) hcuts
  exact ⟨hX_psd, hdiag, hfail, hnot_schur, hnot_blk, hnot_bm, hnot_rsoc, hS_psd, htr⟩

end Papers.arxiv_2506_18265
