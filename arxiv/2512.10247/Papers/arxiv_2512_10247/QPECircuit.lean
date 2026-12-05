module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs
public import Papers.arxiv_2512_10247.QueryCircuit
public import Papers.arxiv_2512_10247.Qubitization
public import Papers.arxiv_2512_10247.SymmetricQPE

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Logic.Equiv.Prod

/-!
# Linear-Cost Symmetric QPE Circuits and `K`-Fold Boosting (`arXiv:2512.10247`)

This module compiles single-shot and `K`-fold symmetric quantum phase estimation into explicit
`CatalyticStep` query circuits with strictly linear call and evolution-time cost (`2 M` and
`2 K M` applications of the underlying walk circuit), and proves the `K * M * η` approximate
eigenstate stability bound used in Algorithms 1 and 2 (`alg:main` and `alg:local`) of
Chi-Fang Chen and Robbie King, *"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`).

## Main definitions

* `splitOuterEquiv`, `reindexVec`: wire-reassociation equivalence `(((α₀ × α₁) × β) × ι) ≃
  (α₀ × ((α₁ × β) × ι))` and isometric state reindexing on `EuclideanSpace ℂ`.
* `ctrlSignedPowCircuit`: linear-cost (`2 M` walk calls) controlled signed-power circuit
  evaluating to `ctrlSignedPow M W`.
* `sqpeCircuit`, `kFoldSqpeCircuit`: single-shot and `K`-fold symmetric QPE query circuits.

## Main results

* `evalCircuit_ctrlSignedPowCircuit`, `evalCircuit_sqpeCircuit`: exact evaluation of the linear-cost
  QPE circuits to `ctrlSignedPow` and `sqpeUnitary`.
* `circuitBlockEncodingCalls_kFoldSqpeCircuit`, `circuitEvolutionTime_kFoldSqpeCircuit_le`:
  exact call count `2 * K * M * calls(cW)` and evolution time `≤ 2 * K * M * time(cW)`.
* `norm_kFoldSqpeCircuit_approx_eigenstate`: `K`-fold approximate-eigenstate error bound
  `‖U_K (|0^K⟩ ⊗ w) - (sqpeState M φ)^{⊗ K} ⊗ w‖ ≤ (K * M : ℝ) * η`.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Matrix

section WireReindexing

/-- Wire-reassociation equivalence `(((α₀ × α₁) × β) × ι) ≃ (α₀ × ((α₁ × β) × ι))`. -/
def splitOuterEquiv (α₀ α₁ β ι : Type*) :
    (((α₀ × α₁) × β) × ι) ≃ (α₀ × ((α₁ × β) × ι)) :=
  ((Equiv.prodAssoc α₀ α₁ β).prodCongr (Equiv.refl ι)).trans (Equiv.prodAssoc α₀ (α₁ × β) ι)

/-- Forward action of `splitOuterEquiv`. -/
@[simp] theorem splitOuterEquiv_apply {α₀ α₁ β ι : Type*} (p : ((α₀ × α₁) × β) × ι) :
    splitOuterEquiv α₀ α₁ β ι p = (p.1.1.1, ((p.1.1.2, p.1.2), p.2)) := by rfl

/-- Inverse action of `splitOuterEquiv`. -/
@[simp] theorem splitOuterEquiv_symm_apply {α₀ α₁ β ι : Type*} (p : α₀ × ((α₁ × β) × ι)) :
    (splitOuterEquiv α₀ α₁ β ι).symm p = (((p.1, p.2.1.1), p.2.1.2), p.2.2) := by rfl

/-- Isometric reindexing of a vector in `EuclideanSpace ℂ γ₁` along `e : γ₁ ≃ γ₂`. -/
noncomputable def reindexVec {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (v : EuclideanSpace ℂ γ₁) :
    EuclideanSpace ℂ γ₂ :=
  WithLp.toLp 2 fun y ↦ v.ofLp (e.symm y)

/-- Entry formula for `reindexVec`. -/
@[simp] theorem reindexVec_apply {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (v : EuclideanSpace ℂ γ₁) (y : γ₂) :
    (reindexVec e v).ofLp y = v.ofLp (e.symm y) := by rfl

/-- `reindexVec` preserves Euclidean norm. -/
theorem norm_reindexVec {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (e : γ₁ ≃ γ₂) (v : EuclideanSpace ℂ γ₁) :
    ‖reindexVec e v‖ = ‖v‖ := by
  have hsq : ‖reindexVec e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  nlinarith [norm_nonneg (reindexVec e v), norm_nonneg v]

/-- `reindexVec` preserves vector addition. -/
theorem reindexVec_add {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (u v : EuclideanSpace ℂ γ₁) :
    reindexVec e (u + v) = reindexVec e u + reindexVec e v := by
  ext y; simp

/-- `reindexVec` preserves vector subtraction. -/
theorem reindexVec_sub {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (u v : EuclideanSpace ℂ γ₁) :
    reindexVec e (u - v) = reindexVec e u - reindexVec e v := by
  ext y; simp

/-- `reindexVec` preserves scalar multiplication. -/
theorem reindexVec_smul {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (c : ℂ) (v : EuclideanSpace ℂ γ₁) :
    reindexVec e (c • v) = c • reindexVec e v := by
  ext y; simp

/-- `reindexVec e.symm (reindexVec e v) = v`. -/
@[simp] theorem reindexVec_symm_self {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (v : EuclideanSpace ℂ γ₁) :
    reindexVec e.symm (reindexVec e v) = v := by
  ext x; simp

/-- `reindexVec e (reindexVec e.symm v) = v`. -/
@[simp] theorem reindexVec_self_symm {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (v : EuclideanSpace ℂ γ₂) :
    reindexVec e (reindexVec e.symm v) = v := by
  ext y; simp

/-- `reindexVec` intertwines `Matrix.reindex e e M` with `M`. -/
theorem toEuclideanLin_reindex {γ₁ γ₂ : Type*}
    [Fintype γ₁] [DecidableEq γ₁] [Fintype γ₂] [DecidableEq γ₂]
    (e : γ₁ ≃ γ₂) (M : Matrix γ₁ γ₁ ℂ) (v : EuclideanSpace ℂ γ₁) :
    (Matrix.reindex e e M).toEuclideanLin (reindexVec e v) =
      reindexVec e (M.toEuclideanLin v) := by
  ext y
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, reindexVec_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- `Matrix.reindex e e` is a ring homomorphism on matrices. -/
theorem reindex_mul_self {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (e : γ₁ ≃ γ₂) (A B : Matrix γ₁ γ₁ ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

/-- `Matrix.reindex e e` preserves the identity matrix. -/
theorem reindex_one_self {γ₁ γ₂ : Type*} [DecidableEq γ₁] [DecidableEq γ₂] (e : γ₁ ≃ γ₂) :
    Matrix.reindex e e (1 : Matrix γ₁ γ₁ ℂ) = 1 := by
  ext p q
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

/-- `Matrix.reindex e e` preserves conjugate transpose. -/
theorem reindex_conjTranspose_self {γ₁ γ₂ : Type*} (e : γ₁ ≃ γ₂) (A : Matrix γ₁ γ₁ ℂ) :
    Matrix.reindex e e Aᴴ = (Matrix.reindex e e A)ᴴ := by
  ext p q
  simp [Matrix.reindex_apply, Matrix.conjTranspose_apply]

/-- `Matrix.reindex e e` preserves unitarity. -/
theorem reindex_mem_unitaryGroup {γ₁ γ₂ : Type*}
    [Fintype γ₁] [DecidableEq γ₁] [Fintype γ₂] [DecidableEq γ₂]
    (e : γ₁ ≃ γ₂) {U : Matrix γ₁ γ₁ ℂ} (hU : U ∈ Matrix.unitaryGroup γ₁ ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup γ₂ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← reindex_conjTranspose_self,
    ← reindex_mul_self]
  have h1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at h1
  rw [h1, reindex_one_self]

/-- Action of `(A ⊗ₖ B)` on a product state `prodState u v`. -/
theorem kronecker_toEuclideanLin_prodState {γ₁ γ₂ : Type*}
    [Fintype γ₁] [DecidableEq γ₁] [Fintype γ₂] [DecidableEq γ₂]
    (A : Matrix γ₁ γ₁ ℂ) (B : Matrix γ₂ γ₂ ℂ)
    (u : EuclideanSpace ℂ γ₁) (v : EuclideanSpace ℂ γ₂) :
    (A ⊗ₖ B).toEuclideanLin (Cslib.Quantum.prodState u v) =
      Cslib.Quantum.prodState (A.toEuclideanLin u) (B.toEuclideanLin v) := by
  ext ⟨a, b⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Cslib.Quantum.prodState_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

end WireReindexing

section LinearCostSQPECircuit

/-- Recursive builder for `ctrlSignedPowCircuit`: after `s` steps (`0 ≤ s ≤ M`), applies
`W^{min s (j - M)}` when `j ≥ M` and `(Wᴴ)^{min s (M - j)}` when `j < M`, using `2 * s` copies
of `cW / adjCircuit cW`. -/
def ctrlSignedPowAux {β α₁ ι : Type*} [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    ℕ → List (CatalyticStep β (Fin (2 * M + 1) × α₁) ι)
  | 0 => []
  | s + 1 =>
      ctrlSignedPowAux M cW s ++
        ctrlLiftCircuit (fun j : Fin (2 * M + 1) ↦ decide (M + s < j.val)) cW ++
        ctrlLiftCircuit (fun j : Fin (2 * M + 1) ↦ decide (j.val + s < M)) (adjCircuit cW)

/-- Linear-cost controlled signed-power circuit implementing `ctrlSignedPow M W` using `2 * M`
controlled calls to `cW / adjCircuit cW`. -/
def ctrlSignedPowCircuit {β α₁ ι : Type*} [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    List (CatalyticStep β (Fin (2 * M + 1) × α₁) ι) :=
  ctrlSignedPowAux M cW M

/-- Call count of `ctrlSignedPowAux M cW s` is `2 * s * circuitBlockEncodingCalls cW`. -/
private theorem circuitBlockEncodingCalls_ctrlSignedPowAux {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) (s : ℕ) :
    circuitBlockEncodingCalls (ctrlSignedPowAux M cW s) =
      2 * s * circuitBlockEncodingCalls cW := by
  induction s with
  | zero => simp [ctrlSignedPowAux]
  | succ s ih =>
    simp only [ctrlSignedPowAux, circuitBlockEncodingCalls_append, ih,
      circuitBlockEncodingCalls_ctrlLiftCircuit, circuitBlockEncodingCalls_adjCircuit]
    ring

/-- Call count of `ctrlSignedPowCircuit M cW` is `2 * M * circuitBlockEncodingCalls cW`. -/
theorem circuitBlockEncodingCalls_ctrlSignedPowCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    circuitBlockEncodingCalls (ctrlSignedPowCircuit M cW) =
      2 * M * circuitBlockEncodingCalls cW :=
  circuitBlockEncodingCalls_ctrlSignedPowAux M cW M

/-- Evolution time of `ctrlSignedPowAux M cW s` is at most `2 * s * circuitEvolutionTime cW`. -/
private theorem circuitEvolutionTime_ctrlSignedPowAux_le {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) (s : ℕ) :
    circuitEvolutionTime (ctrlSignedPowAux M cW s) ≤
      2 * (s : ℝ) * circuitEvolutionTime cW := by
  induction s with
  | zero => simp [ctrlSignedPowAux]
  | succ s ih =>
    simp only [ctrlSignedPowAux, circuitEvolutionTime_append]
    have h1 := circuitEvolutionTime_ctrlLiftCircuit_le
      (fun j : Fin (2 * M + 1) ↦ decide (M + s < j.val)) cW
    have h2 := (circuitEvolutionTime_ctrlLiftCircuit_le
      (fun j : Fin (2 * M + 1) ↦ decide (j.val + s < M)) (adjCircuit cW)).trans_eq
      (circuitEvolutionTime_adjCircuit cW)
    push_cast
    linarith

/-- Evolution time of `ctrlSignedPowCircuit M cW` is at most `2 * M * circuitEvolutionTime cW`. -/
theorem circuitEvolutionTime_ctrlSignedPowCircuit_le {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    circuitEvolutionTime (ctrlSignedPowCircuit M cW) ≤
      2 * (M : ℝ) * circuitEvolutionTime cW :=
  circuitEvolutionTime_ctrlSignedPowAux_le M cW M

/-- Helper: reindexing a `blockCtrlMatrix` along `splitOuterEquiv` yields a clean block-diagonal
matrix on `α₀ × ((α₁ × β) × ι)`. -/
theorem reindex_splitOuter_blockCtrlMatrix {α₀ α₁ β ι : Type*}
    [DecidableEq α₀] [DecidableEq α₁] [DecidableEq β] [DecidableEq ι]
    (Q : α₀ → Bool) (U : Matrix ((α₁ × β) × ι) ((α₁ × β) × ι) ℂ)
    (p q : α₀ × ((α₁ × β) × ι)) :
    Matrix.reindex (splitOuterEquiv α₀ α₁ β ι) (splitOuterEquiv α₀ α₁ β ι) (blockCtrlMatrix Q U)
        p q =
      if p.1 = q.1 then
        if Q p.1 then U p.2 q.2 else (1 : Matrix ((α₁ × β) × ι) ((α₁ × β) × ι) ℂ) p.2 q.2
      else 0 := by
  rcases p with ⟨pa, ⟨⟨pa1, pb⟩, pi⟩⟩
  rcases q with ⟨qa, ⟨⟨qa1, qb⟩, qi⟩⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitOuterEquiv_symm_apply,
    blockCtrlMatrix_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : pa = qa <;> simp [h1, and_assoc]

/-- Block-diagonal matrix on `α₀ × γ` with `a`-th diagonal block `F a`. -/
private def blockDiagMat {α₀ γ : Type*} [DecidableEq α₀] (F : α₀ → Matrix γ γ ℂ) :
    Matrix (α₀ × γ) (α₀ × γ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then F p.1 p.2 q.2 else 0

/-- Product of two block-diagonal matrices on `α₀ × γ` multiplies block-by-block. -/
private theorem blockDiagMat_mul {α₀ γ : Type*} [Fintype α₀] [DecidableEq α₀] [Fintype γ]
    (F G : α₀ → Matrix γ γ ℂ) :
    blockDiagMat F * blockDiagMat G = blockDiagMat fun a ↦ F a * G a := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [blockDiagMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : a = c
    · subst h1; simp [hab]
    · simp [h1]

/-- Exact block-diagonal evaluation of `ctrlSignedPowAux M cW s`. -/
private theorem evalCircuit_ctrlSignedPowAux {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) (s : ℕ) :
    let e := splitOuterEquiv (Fin (2 * M + 1)) α₁ β ι
    let W := evalCircuit H V_A cW
    Matrix.reindex e e (evalCircuit H V_A (ctrlSignedPowAux M cW s)) =
      blockDiagMat fun j : Fin (2 * M + 1) ↦
        if M ≤ j.val then W ^ min s (j.val - M) else Wᴴ ^ min s (M - j.val) := by
  intro e W
  induction s with
  | zero =>
    simp only [ctrlSignedPowAux, evalCircuit_nil, reindex_one_self]
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [blockDiagMat, Matrix.one_apply, Matrix.of_apply, Nat.zero_min, pow_zero, ite_self,
      Prod.ext_iff]
    by_cases h : a = b <;> simp [h]
  | succ s ih =>
    simp only [ctrlSignedPowAux, evalCircuit_append, evalCircuit_ctrlLiftCircuit,
      evalCircuit_adjCircuit hH V_A, reindex_mul_self, ih]
    have hstep1 :
        Matrix.reindex e e
          (blockCtrlMatrix (fun j : Fin (2 * M + 1) ↦ decide (M + s < j.val)) W) =
        blockDiagMat fun j : Fin (2 * M + 1) ↦ if M + s < j.val then W else 1 := by
      ext ⟨a, x⟩ ⟨b, y⟩
      rw [reindex_splitOuter_blockCtrlMatrix]
      simp only [blockDiagMat, Matrix.of_apply, decide_eq_true_eq]
      by_cases hab : a = b
      · subst hab; by_cases hlt : M + s < a.val <;> simp [hlt]
      · simp [hab]
    have hstep2 :
        Matrix.reindex e e
          (blockCtrlMatrix (fun j : Fin (2 * M + 1) ↦ decide (j.val + s < M)) Wᴴ) =
        blockDiagMat fun j : Fin (2 * M + 1) ↦ if j.val + s < M then Wᴴ else 1 := by
      ext ⟨a, x⟩ ⟨b, y⟩
      rw [reindex_splitOuter_blockCtrlMatrix]
      simp only [blockDiagMat, Matrix.of_apply, decide_eq_true_eq]
      by_cases hab : a = b
      · subst hab; by_cases hlt : a.val + s < M <;> simp [hlt]
      · simp [hab]
    rw [hstep1, hstep2, blockDiagMat_mul, blockDiagMat_mul]
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [blockDiagMat, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases hM : M ≤ a.val
      · have hnot : ¬(a.val + s < M) := by omega
        simp only [hM, ↓reduceIte, hnot, Matrix.one_mul]
        by_cases hlt : M + s < a.val
        · have hmin1 : min s (a.val - M) = s := by omega
          have hmin2 : min (s + 1) (a.val - M) = s + 1 := by omega
          simp [hlt, hmin1, hmin2, pow_succ']
        · have hmin1 : min (s + 1) (a.val - M) = min s (a.val - M) := by omega
          simp [hlt, hmin1]
      · have hnot : ¬(M + s < a.val) := by omega
        simp only [hM, ↓reduceIte, hnot, Matrix.one_mul]
        by_cases hlt : a.val + s < M
        · have hmin1 : min s (M - a.val) = s := by omega
          have hmin2 : min (s + 1) (M - a.val) = s + 1 := by omega
          simp [hlt, hmin1, hmin2, pow_succ']
        · have hmin1 : min (s + 1) (M - a.val) = min s (M - a.val) := by omega
          simp [hlt, hmin1]
    · simp [hab]

/-- Exact evaluation of `ctrlSignedPowCircuit M cW`: under `splitOuterEquiv`, it equals
`ctrlSignedPow M (evalCircuit H V_A cW)`. -/
theorem evalCircuit_ctrlSignedPowCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    let e := splitOuterEquiv (Fin (2 * M + 1)) α₁ β ι
    Matrix.reindex e e (evalCircuit H V_A (ctrlSignedPowCircuit M cW)) =
      ctrlSignedPow M (evalCircuit H V_A cW) := by
  intro e
  rw [ctrlSignedPowCircuit, evalCircuit_ctrlSignedPowAux hH V_A M cW M]
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [blockDiagMat, Matrix.of_apply, ctrlSignedPow_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have ha : a.val < 2 * M + 1 := a.isLt
    by_cases hM : M ≤ a.val
    · have hmin : min M (a.val - M) = a.val - M := by omega
      simp [hM, hmin]
    · have hmin : min M (M - a.val) = M - a.val := by omega
      simp only [hM, ↓reduceIte, hmin]
  · simp [hab]

/-- Single-shot symmetric QPE query circuit on `((Fin (2 * M + 1) × α₁) × β) × ι`. -/
noncomputable def sqpeCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    List (CatalyticStep β (Fin (2 * M + 1) × α₁) ι) :=
  let F := centeredQftInv M
  let hF := centeredQftInv_mem_unitaryGroup M
  let hFstar : Fᴴ ∈ Matrix.unitaryGroup (Fin (2 * M + 1)) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hF
  let gFstar : Matrix ((Fin (2 * M + 1) × α₁) × β) ((Fin (2 * M + 1) × α₁) × β) ℂ :=
    (Fᴴ ⊗ₖ (1 : Matrix α₁ α₁ ℂ)) ⊗ₖ (1 : Matrix β β ℂ)
  let gF : Matrix ((Fin (2 * M + 1) × α₁) × β) ((Fin (2 * M + 1) × α₁) × β) ℂ :=
    (F ⊗ₖ (1 : Matrix α₁ α₁ ℂ)) ⊗ₖ (1 : Matrix β β ℂ)
  [.ancillaGate gFstar
      (kronecker_mem_unitaryGroup
        (kronecker_mem_unitaryGroup hFstar (Submonoid.one_mem _)) (Submonoid.one_mem _))] ++
    ctrlSignedPowCircuit M cW ++
  [.ancillaGate gF
      (kronecker_mem_unitaryGroup
        (kronecker_mem_unitaryGroup hF (Submonoid.one_mem _)) (Submonoid.one_mem _))]

/-- Call count of `sqpeCircuit M cW` is `2 * M * circuitBlockEncodingCalls cW`. -/
theorem circuitBlockEncodingCalls_sqpeCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    circuitBlockEncodingCalls (sqpeCircuit M cW) = 2 * M * circuitBlockEncodingCalls cW := by
  simp [sqpeCircuit, circuitBlockEncodingCalls_append,
    circuitBlockEncodingCalls_ctrlSignedPowCircuit]

/-- Evolution time of `sqpeCircuit M cW` is at most `2 * M * circuitEvolutionTime cW`. -/
theorem circuitEvolutionTime_sqpeCircuit_le {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    circuitEvolutionTime (sqpeCircuit M cW) ≤ 2 * (M : ℝ) * circuitEvolutionTime cW := by
  simp only [sqpeCircuit, circuitEvolutionTime_append, circuitEvolutionTime_cons,
    circuitEvolutionTime_nil, CatalyticStep.evolutionTime_ancillaGate, zero_add, add_zero]
  exact circuitEvolutionTime_ctrlSignedPowCircuit_le M cW

/-- Exact evaluation of `sqpeCircuit M cW`: under `splitOuterEquiv`, it equals
`sqpeUnitary M (evalCircuit H V_A cW)`. -/
theorem evalCircuit_sqpeCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    let e := splitOuterEquiv (Fin (2 * M + 1)) α₁ β ι
    Matrix.reindex e e (evalCircuit H V_A (sqpeCircuit M cW)) =
      sqpeUnitary M (evalCircuit H V_A cW) := by
  intro e
  rw [sqpeUnitary_eq]
  simp only [sqpeCircuit, evalCircuit_append, evalCircuit_cons, evalCircuit_nil, Matrix.one_mul,
    CatalyticStep.eval_ancillaGate, reindex_mul_self]
  have hkr : ∀ U : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ,
      Matrix.reindex e e (((U ⊗ₖ (1 : Matrix α₁ α₁ ℂ)) ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ
        (1 : Matrix ι ι ℂ)) =
      U ⊗ₖ (1 : Matrix ((α₁ × β) × ι) ((α₁ × β) × ι) ℂ) := by
    intro U
    ext ⟨pa, ⟨⟨pa1, pb⟩, pi⟩⟩ ⟨qa, ⟨⟨qa1, qb⟩, qi⟩⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, splitOuterEquiv_symm_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : pa1 = qa1 <;> by_cases h2 : pb = qb <;> by_cases h3 : pi = qi <;>
      simp [h1, h2, h3]
  rw [hkr (centeredQftInv M), hkr (centeredQftInv M)ᴴ,
    evalCircuit_ctrlSignedPowCircuit hH V_A M cW, Matrix.mul_assoc]

end LinearCostSQPECircuit

section KFoldSQPECircuit

/-- Reindexing equivalence isolating coordinate `r : Fin K` of `Fin K → Fin (2 * M + 1)` as the
active QPE register alongside ancilla `α₁`. -/
def coordReindexEquiv {K : ℕ} (M : ℕ) (α₁ : Type*) (r : Fin K) :
    (({j : Fin K // j ≠ r} → Fin (2 * M + 1)) × (Fin (2 * M + 1) × α₁)) ≃
      ((Fin K → Fin (2 * M + 1)) × α₁) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((Equiv.prodComm _ _).trans
      (Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm).prodCongr (Equiv.refl α₁))

/-- Single-coordinate QPE circuit acting on coordinate `r : Fin K` of
`(Fin K → Fin (2 * M + 1)) × α₁`. -/
noncomputable def singleCoordSqpeCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (K M : ℕ) (r : Fin K) (cW : List (CatalyticStep β α₁ ι)) :
    List (CatalyticStep β ((Fin K → Fin (2 * M + 1)) × α₁) ι) :=
  reindexCircuit (coordReindexEquiv M α₁ r)
    (ctrlLiftCircuit (fun _ : {j : Fin K // j ≠ r} → Fin (2 * M + 1) ↦ true) (sqpeCircuit M cW))

/-- Recursive `s`-coordinate prefix of `K`-fold symmetric QPE (`0 ≤ s ≤ K`). -/
noncomputable def kFoldSqpePrefix {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (K M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    (s : ℕ) → s ≤ K → List (CatalyticStep β ((Fin K → Fin (2 * M + 1)) × α₁) ι)
  | 0, _ => []
  | s + 1, hs =>
      kFoldSqpePrefix K M cW s (Nat.le_of_succ_le hs) ++
        singleCoordSqpeCircuit K M ⟨s, hs⟩ cW

/-- `K`-fold parallel/sequential symmetric QPE circuit on `((Fin K → Fin (2*M+1)) × α₁) × β × ι`. -/
noncomputable def kFoldSqpeCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (K M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    List (CatalyticStep β ((Fin K → Fin (2 * M + 1)) × α₁) ι) :=
  kFoldSqpePrefix K M cW K le_rfl

/-- Call count of `kFoldSqpePrefix K M cW s hs` is `2 * s * M * circuitBlockEncodingCalls cW`. -/
private theorem circuitBlockEncodingCalls_kFoldSqpePrefix {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (K M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    ∀ (s : ℕ) (hs : s ≤ K),
      circuitBlockEncodingCalls (kFoldSqpePrefix K M cW s hs) =
        2 * s * M * circuitBlockEncodingCalls cW
  | 0, _ => by simp [kFoldSqpePrefix]
  | s + 1, hs => by
    simp only [kFoldSqpePrefix, circuitBlockEncodingCalls_append,
      circuitBlockEncodingCalls_kFoldSqpePrefix K M cW s (Nat.le_of_succ_le hs),
      singleCoordSqpeCircuit, circuitBlockEncodingCalls_reindexCircuit,
      circuitBlockEncodingCalls_ctrlLiftCircuit, circuitBlockEncodingCalls_sqpeCircuit]
    ring

/-- Call count of `kFoldSqpeCircuit K M cW` is `2 * K * M * circuitBlockEncodingCalls cW`. -/
theorem circuitBlockEncodingCalls_kFoldSqpeCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (K M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    circuitBlockEncodingCalls (kFoldSqpeCircuit K M cW) =
      2 * K * M * circuitBlockEncodingCalls cW :=
  circuitBlockEncodingCalls_kFoldSqpePrefix K M cW K le_rfl

/-- Evolution time of `kFoldSqpePrefix K M cW s hs` is at most
`2 * s * M * circuitEvolutionTime cW`. -/
private theorem circuitEvolutionTime_kFoldSqpePrefix_le {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (K M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    ∀ (s : ℕ) (hs : s ≤ K),
      circuitEvolutionTime (kFoldSqpePrefix K M cW s hs) ≤
        2 * (s : ℝ) * (M : ℝ) * circuitEvolutionTime cW
  | 0, _ => by simp [kFoldSqpePrefix]
  | s + 1, hs => by
    simp only [kFoldSqpePrefix, circuitEvolutionTime_append, singleCoordSqpeCircuit,
      circuitEvolutionTime_reindexCircuit]
    have hprev := circuitEvolutionTime_kFoldSqpePrefix_le K M cW s (Nat.le_of_succ_le hs)
    have hcur := (circuitEvolutionTime_ctrlLiftCircuit_le
      (fun _ : {j : Fin K // j ≠ ⟨s, hs⟩} → Fin (2 * M + 1) ↦ true) (sqpeCircuit M cW)).trans
      (circuitEvolutionTime_sqpeCircuit_le M cW)
    push_cast
    linarith

/-- Evolution time of `kFoldSqpeCircuit K M cW` is at most `2 * K * M * circuitEvolutionTime cW`. -/
theorem circuitEvolutionTime_kFoldSqpeCircuit_le {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁]
    (K M : ℕ) (cW : List (CatalyticStep β α₁ ι)) :
    circuitEvolutionTime (kFoldSqpeCircuit K M cW) ≤
      2 * (K : ℝ) * (M : ℝ) * circuitEvolutionTime cW :=
  circuitEvolutionTime_kFoldSqpePrefix_le K M cW K le_rfl

/-- Split-coordinate equivalence on `(Fin K → Fin (2*M+1)) × γ` isolating coordinate `r`. -/
private def splitCoordWireEquiv {K : ℕ} (M : ℕ) (γ : Type*) (r : Fin K) :
    ((Fin K → Fin (2 * M + 1)) × γ) ≃
      (({j : Fin K // j ≠ r} → Fin (2 * M + 1)) × (Fin (2 * M + 1) × γ)) :=
  (((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).trans (Equiv.prodComm _ _)).prodCongr
    (Equiv.refl γ)).trans (Equiv.prodAssoc _ _ _)

private theorem splitCoordWireEquiv_symm_apply {K : ℕ} (M : ℕ) (γ : Type*) (r : Fin K)
    (p : ({j : Fin K // j ≠ r} → Fin (2 * M + 1)) × (Fin (2 * M + 1) × γ)) :
    (splitCoordWireEquiv M γ r).symm p =
      ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm (p.2.1, p.1), p.2.2) := by rfl

private theorem coordReindexEquiv_symm_apply {K : ℕ} (M : ℕ) (α₁ : Type*) (r : Fin K)
    (x : Fin K → Fin (2 * M + 1)) (a : α₁) :
    (coordReindexEquiv M α₁ r).symm (x, a) =
      ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1)) x).2,
        ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1)) x).1, a)) := by rfl

/-- Exact evaluation of `singleCoordSqpeCircuit K M r cW` after isolating coordinate `r`:
it acts as `I ⊗ sqpeUnitary M W` on `({j ≠ r} → Fin (2M+1)) × (Fin (2M+1) × ((α₁ × β) × ι))`. -/
private theorem evalCircuit_singleCoordSqpeCircuit {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (K M : ℕ) (r : Fin K) (cW : List (CatalyticStep β α₁ ι)) :
    let e_out := splitOuterEquiv (Fin K → Fin (2 * M + 1)) α₁ β ι
    let e_c := splitCoordWireEquiv M ((α₁ × β) × ι) r
    Matrix.reindex e_c e_c (Matrix.reindex e_out e_out
      (evalCircuit H V_A (singleCoordSqpeCircuit K M r cW))) =
    (1 : Matrix ({j : Fin K // j ≠ r} → Fin (2 * M + 1))
        ({j : Fin K // j ≠ r} → Fin (2 * M + 1)) ℂ) ⊗ₖ
      sqpeUnitary M (evalCircuit H V_A cW) := by
  intro e_out e_c
  rw [singleCoordSqpeCircuit, evalCircuit_reindexCircuit, evalCircuit_ctrlLiftCircuit,
    ← evalCircuit_sqpeCircuit hH V_A M cW]
  ext ⟨rest1, ⟨y1, ⟨⟨a1, b1⟩, i1⟩⟩⟩ ⟨rest2, ⟨y2, ⟨⟨a2, b2⟩, i2⟩⟩⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e_c, splitCoordWireEquiv_symm_apply,
    e_out, splitOuterEquiv_symm_apply, ancillaWireEquiv_symm_apply, coordReindexEquiv_symm_apply,
    Equiv.apply_symm_apply, blockCtrlMatrix_apply, ↓reduceIte, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  by_cases hrest : rest1 = rest2 <;> simp [hrest]

/-- Intermediate `s`-prefix ideal state on `Fin K → Fin (2 * M + 1)`: coordinates `< s` hold
`sqpeState M φ` and coordinates `≥ s` hold `|0⟩`. -/
private noncomputable def prefixSqpeState (K M : ℕ) (φ : ℝ) (s : ℕ) :
    EuclideanSpace ℂ (Fin K → Fin (2 * M + 1)) :=
  let z0 : Fin (2 * M + 1) := ⟨0, Nat.succ_pos _⟩
  WithLp.toLp 2 fun x : Fin K → Fin (2 * M + 1) ↦
    ∏ j : Fin K,
      if j.val < s then (sqpeState M φ).ofLp (x j) else (Cslib.Quantum.ket z0).ofLp (x j)

/-- Helper: `prefixSqpeState K M φ s` splits cleanly across coordinate `r = ⟨s, hs⟩` into a unit
`rest` state tensored with `|0⟩`, while `prefixSqpeState K M φ (s + 1)` splits into the SAME
`rest` state tensored with `sqpeState M φ`. -/
private theorem prefixSqpeState_split {K M : ℕ} (φ : ℝ) {s : ℕ} (hs : s < K)
    {γ : Type*} (w : EuclideanSpace ℂ γ) :
    let r : Fin K := ⟨s, hs⟩
    let z0 : Fin (2 * M + 1) := ⟨0, Nat.succ_pos _⟩
    let e_c := splitCoordWireEquiv M γ r
    ∃ rest : EuclideanSpace ℂ ({j : Fin K // j ≠ r} → Fin (2 * M + 1)),
      ‖rest‖ = 1 ∧
      reindexVec e_c (Cslib.Quantum.prodState (prefixSqpeState K M φ s) w) =
        Cslib.Quantum.prodState rest (Cslib.Quantum.prodState (Cslib.Quantum.ket z0) w) ∧
      reindexVec e_c (Cslib.Quantum.prodState (prefixSqpeState K M φ (s + 1)) w) =
        Cslib.Quantum.prodState rest (Cslib.Quantum.prodState (sqpeState M φ) w) := by
  intro r z0 e_c
  let coordVec : Fin K → EuclideanSpace ℂ (Fin (2 * M + 1)) := fun j ↦
    if j.val < s then sqpeState M φ else Cslib.Quantum.ket z0
  let rest : EuclideanSpace ℂ ({j : Fin K // j ≠ r} → Fin (2 * M + 1)) :=
    WithLp.toLp 2 fun f ↦ ∏ j : {j : Fin K // j ≠ r}, (coordVec j.1).ofLp (f j)
  have hrest_norm : ‖rest‖ = 1 := by
    have hsq : ‖rest‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ f : {j : Fin K // j ≠ r} → Fin (2 * M + 1),
          ‖rest.ofLp f‖ ^ 2 =
            ∏ j : {j : Fin K // j ≠ r}, ‖(coordVec j.1).ofLp (f j)‖ ^ 2 := fun f ↦ by
        simp only [rest, norm_prod, Finset.prod_pow]
      simp_rw [hterm]
      rw [← Fintype.prod_sum
        (fun (j : {j : Fin K // j ≠ r}) (y : Fin (2 * M + 1)) ↦ ‖(coordVec j.1).ofLp y‖ ^ 2)]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [← EuclideanSpace.norm_sq_eq]
      simp only [coordVec]
      split_ifs
      · rw [norm_sqpeState, one_pow]
      · rw [Cslib.Quantum.norm_ket, one_pow]
    nlinarith [norm_nonneg rest]
  have hsplit_prod : ∀ (v_r : EuclideanSpace ℂ (Fin (2 * M + 1)))
      (f : {j : Fin K // j ≠ r} → Fin (2 * M + 1)) (y : Fin (2 * M + 1)),
      (∏ j : Fin K,
          if j = r then v_r.ofLp ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm
              (y, f) j)
          else (coordVec j).ofLp ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm
              (y, f) j)) =
        rest.ofLp f * v_r.ofLp y := by
    intro v_r f y
    set x := (Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm (y, f)
    have hxr : x r = y := by
      have h := Equiv.apply_symm_apply (Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))) (y, f)
      exact congrArg Prod.fst h
    have hxne : ∀ j : {j : Fin K // j ≠ r}, x j.1 = f j := fun j ↦ by
      have h := Equiv.apply_symm_apply (Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))) (y, f)
      exact congrFun (congrArg Prod.snd h) j
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [↓reduceIte, hxr, mul_comm]
    congr 1
    simp only [rest]
    refine (Finset.prod_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_).symm
    · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
    · intro j _; simp only [j.2, ↓reduceIte, hxne j]
  refine ⟨rest, hrest_norm, ?_, ?_⟩
  · ext ⟨f, ⟨y, g⟩⟩
    simp only [reindexVec_apply, e_c, splitCoordWireEquiv_symm_apply,
      Cslib.Quantum.prodState_apply, prefixSqpeState]
    have heq : (∏ j : Fin K,
        if j.val < s then
          (sqpeState M φ).ofLp
            ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm (y, f) j)
        else (Cslib.Quantum.ket z0).ofLp
            ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm (y, f) j)) =
        rest.ofLp f * (Cslib.Quantum.ket z0).ofLp y := by
      rw [← hsplit_prod (Cslib.Quantum.ket z0) f y]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjr : j = r
      · subst hjr; simp [r]
      · simp only [hjr, ↓reduceIte, coordVec]
        split_ifs <;> rfl
    rw [heq, mul_assoc]
  · ext ⟨f, ⟨y, g⟩⟩
    simp only [reindexVec_apply, e_c, splitCoordWireEquiv_symm_apply,
      Cslib.Quantum.prodState_apply, prefixSqpeState]
    have heq : (∏ j : Fin K,
        if j.val < s + 1 then
          (sqpeState M φ).ofLp
            ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm (y, f) j)
        else (Cslib.Quantum.ket z0).ofLp
            ((Equiv.piSplitAt r (fun _ : Fin K ↦ Fin (2 * M + 1))).symm (y, f) j)) =
        rest.ofLp f * (sqpeState M φ).ofLp y := by
      rw [← hsplit_prod (sqpeState M φ) f y]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjr : j = r
      · subst hjr; simp [r]
      · have hne : j.val ≠ s := fun h ↦ hjr (Fin.ext h)
        have hiff : j.val < s + 1 ↔ j.val < s := by omega
        simp only [hjr, ↓reduceIte, coordVec, hiff]
        split_ifs <;> rfl
    rw [heq, mul_assoc]

/-- **`K`-fold approximate-eigenstate stability of `kFoldSqpeCircuit`**:
if `‖W w - e^{i φ} w‖ ≤ η` (`0 ≤ η`, `H` Hermitian, `V_A` unitary), then `kFoldSqpeCircuit K M cW`
maps `|0^K⟩ ⊗ w` to within `(K * M : ℝ) * η` of `(sqpeState M φ)^{⊗ K} ⊗ w`. -/
theorem norm_kFoldSqpeCircuit_approx_eigenstate {β α₁ ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α₁] [DecidableEq α₁] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hH : H.IsHermitian) (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ)
    (K M : ℕ) (cW : List (CatalyticStep β α₁ ι))
    {w : EuclideanSpace ℂ ((α₁ × β) × ι)} {φ η : ℝ} (hη : 0 ≤ η)
    (happrox : ‖(evalCircuit H V_A cW).toEuclideanLin w -
        Complex.exp (Complex.I * (φ : ℂ)) • w‖ ≤ η) :
    let e := splitOuterEquiv (Fin K → Fin (2 * M + 1)) α₁ β ι
    let U_K := Matrix.reindex e e (evalCircuit H V_A (kFoldSqpeCircuit K M cW))
    let z0K : Fin K → Fin (2 * M + 1) := fun _ ↦ ⟨0, Nat.succ_pos _⟩
    ‖U_K.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0K) w) -
        Cslib.Quantum.prodState (tensorPow K (sqpeState M φ)) w‖ ≤
      (K : ℝ) * (M : ℝ) * η := by
  intro e U_K z0K
  have hW_unit : evalCircuit H V_A cW ∈ Matrix.unitaryGroup ((α₁ × β) × ι) ℂ :=
    evalCircuit_mem_unitaryGroup hH hV cW
  have hind : ∀ (s : ℕ) (hs : s ≤ K),
      ‖(Matrix.reindex e e (evalCircuit H V_A (kFoldSqpePrefix K M cW s hs))).toEuclideanLin
          (Cslib.Quantum.prodState (Cslib.Quantum.ket z0K) w) -
        Cslib.Quantum.prodState (prefixSqpeState K M φ s) w‖ ≤
      (s : ℝ) * (M : ℝ) * η := by
    intro s
    induction s with
    | zero =>
      intro _
      have h0 : prefixSqpeState K M φ 0 = Cslib.Quantum.ket z0K := by
        ext x
        simp only [prefixSqpeState, WithLp.ofLp_toLp, Nat.not_lt_zero, ↓reduceIte,
          Cslib.Quantum.ket_apply]
        by_cases hx : x = z0K
        · subst hx; simp [z0K]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
          have hex : ∃ j : Fin K, x j ≠ ⟨0, Nat.succ_pos _⟩ := by
            by_contra hall; push Not at hall; exact hx (funext hall)
          obtain ⟨j₀, hj₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀)
      simp [kFoldSqpePrefix, h0]
    | succ s ih =>
      intro hs
      have hs_lt : s < K := hs
      let r : Fin K := ⟨s, hs_lt⟩
      let S_r := Matrix.reindex e e (evalCircuit H V_A (singleCoordSqpeCircuit K M r cW))
      let P_s := Matrix.reindex e e
        (evalCircuit H V_A (kFoldSqpePrefix K M cW s (Nat.le_of_succ_le hs)))
      have hSr_unit : S_r ∈ Matrix.unitaryGroup ((Fin K → Fin (2 * M + 1)) × ((α₁ × β) × ι)) ℂ :=
        reindex_mem_unitaryGroup e (evalCircuit_mem_unitaryGroup hH hV _)
      have hcomp : Matrix.reindex e e (evalCircuit H V_A (kFoldSqpePrefix K M cW (s + 1) hs)) =
          S_r * P_s := by
        simp only [kFoldSqpePrefix, evalCircuit_append, reindex_mul_self, S_r, P_s, r]
      rw [hcomp, toEuclideanLin_mul_apply]
      have hsplit : S_r.toEuclideanLin
            (P_s.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0K) w)) -
            Cslib.Quantum.prodState (prefixSqpeState K M φ (s + 1)) w =
          S_r.toEuclideanLin
            (P_s.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0K) w) -
              Cslib.Quantum.prodState (prefixSqpeState K M φ s) w) +
          (S_r.toEuclideanLin (Cslib.Quantum.prodState (prefixSqpeState K M φ s) w) -
            Cslib.Quantum.prodState (prefixSqpeState K M φ (s + 1)) w) := by
        rw [map_sub]; abel
      rw [hsplit]
      have hterm1 : ‖S_r.toEuclideanLin
            (P_s.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0K) w) -
              Cslib.Quantum.prodState (prefixSqpeState K M φ s) w)‖ ≤
          (s : ℝ) * (M : ℝ) * η := by
        rw [norm_toEuclideanLin_of_unitary hSr_unit]
        exact ih (Nat.le_of_succ_le hs)
      have hterm2 : ‖S_r.toEuclideanLin (Cslib.Quantum.prodState (prefixSqpeState K M φ s) w) -
            Cslib.Quantum.prodState (prefixSqpeState K M φ (s + 1)) w‖ ≤
          (M : ℝ) * η := by
        let e_c := splitCoordWireEquiv M ((α₁ × β) × ι) r
        rw [← norm_reindexVec e_c, reindexVec_sub, ← toEuclideanLin_reindex e_c]
        have hSr_eq := evalCircuit_singleCoordSqpeCircuit hH V_A K M r cW
        change ‖(Matrix.reindex e_c e_c S_r).toEuclideanLin _ - _‖ ≤ _
        rw [show Matrix.reindex e_c e_c S_r =
            (1 : Matrix ({j : Fin K // j ≠ r} → Fin (2 * M + 1))
              ({j : Fin K // j ≠ r} → Fin (2 * M + 1)) ℂ) ⊗ₖ
              sqpeUnitary M (evalCircuit H V_A cW) from hSr_eq]
        obtain ⟨rest, hrest_norm, hst_s, hst_s1⟩ := prefixSqpeState_split (M := M) φ hs_lt w
        rw [hst_s, hst_s1, kronecker_toEuclideanLin_prodState, toEuclideanLin_one_apply]
        have hsub_prod :
            Cslib.Quantum.prodState rest ((sqpeUnitary M (evalCircuit H V_A cW)).toEuclideanLin
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (⟨0, Nat.succ_pos _⟩ : Fin (2 * M + 1)))
                w)) -
            Cslib.Quantum.prodState rest (Cslib.Quantum.prodState (sqpeState M φ) w) =
            Cslib.Quantum.prodState rest
              ((sqpeUnitary M (evalCircuit H V_A cW)).toEuclideanLin
                (Cslib.Quantum.prodState
                  (Cslib.Quantum.ket (⟨0, Nat.succ_pos _⟩ : Fin (2 * M + 1))) w) -
                Cslib.Quantum.prodState (sqpeState M φ) w) := by
          ext ⟨f, p⟩
          simp [Cslib.Quantum.prodState_apply, mul_sub]
        rw [hsub_prod, Cslib.Quantum.norm_prodState, hrest_norm, one_mul]
        exact norm_sqpeUnitary_approx_eigenstate hW_unit hη happrox M
      calc
        ‖S_r.toEuclideanLin
              (P_s.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0K) w) -
                Cslib.Quantum.prodState (prefixSqpeState K M φ s) w) +
            (S_r.toEuclideanLin (Cslib.Quantum.prodState (prefixSqpeState K M φ s) w) -
              Cslib.Quantum.prodState (prefixSqpeState K M φ (s + 1)) w)‖
          ≤ ‖S_r.toEuclideanLin
                (P_s.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0K) w) -
                  Cslib.Quantum.prodState (prefixSqpeState K M φ s) w)‖ +
              ‖S_r.toEuclideanLin (Cslib.Quantum.prodState (prefixSqpeState K M φ s) w) -
                Cslib.Quantum.prodState (prefixSqpeState K M φ (s + 1)) w‖ := norm_add_le _ _
        _ ≤ (s : ℝ) * (M : ℝ) * η + (M : ℝ) * η := add_le_add hterm1 hterm2
        _ = ((s + 1 : ℕ) : ℝ) * (M : ℝ) * η := by push_cast; ring
  have hK : prefixSqpeState K M φ K = tensorPow K (sqpeState M φ) := by
    ext x
    simp only [prefixSqpeState, WithLp.ofLp_toLp, tensorPow_apply]
    refine Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]
  simpa [U_K, kFoldSqpeCircuit, hK] using hind K le_rfl

end KFoldSQPECircuit

end Papers.arxiv_2512_10247
