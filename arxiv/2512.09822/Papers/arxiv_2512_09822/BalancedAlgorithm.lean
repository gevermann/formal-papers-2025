module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2512_09822.BlockEncoding
public import Papers.arxiv_2512_09822.ChebyshevLifting
public import Papers.arxiv_2512_09822.GeodesicAndTree
public import Papers.arxiv_2512_09822.InversionPower
public import Papers.arxiv_2512_09822.OptimalTransport
public import Papers.arxiv_2512_09822.QSVT

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced `p = q` Quantum Algorithm (Lemma 3.4, Section 3.2, Theorem 2.1 Part 2)

This module formalizes Lemma 3.4 (`lemma: summationdiagonal`), the permutation projector `Π` and
its Lemma 3.5 block encoding, the gate-level block encoding of `(p! p β)⁻¹ Π D_P`, the refutation
of the `main.tex:527` `(p + 1)!` typo, and the complete end-to-end balanced `p = q` quantum
algorithm (Section 3.2 and Theorem 2.1 Part 2) of `arXiv:2512.09822`.

## Main definitions

* `colBlockMatrix`, `sumTensorDiagMatrix`, `basePIndexEquiv`: Lemma 3.4 diagonal tensor-sum
  operator `D_P` and base-`p` indexing Eq. (3.24).
* `permProj`, `permBellState`, `permBellPrepUnitary`, `permProjBlockEncoding`: permutation
  projector `Π` (Eq. (3.25)) and its exact Lemma 3.5 unitary block encoding.
* `colSwapPerm`, `colBlockEncoding`, `sumTensorDiagBlockEncoding`, `ProjectedSumAnc`,
  `projectedSumBlockEncoding`, `balancedInvBlockEncoding`: gate-level block-encoding pipeline
  from `U₄` to the scaled CKS pseudoinverse `(2 L)⁻¹ (projectedSumMatrix)⁺`.
* `projectedSumMatrix`, `projectedSumDiag`: target operator `(p! p β)⁻¹ Π D_P` and its diagonal.

## Main results

* `sumTensorDiagMatrix_eq_diagonal`: **Lemma 3.4** (`lemma: summationdiagonal`, `main.tex:423-430`).
* `partialTraceLeft_pureState_permBellState`, `isExactBlockEncoding_permProj`: Lemma 3.5
  realization of `(p!)⁻¹ Π`.
* `isApproxBlockEncoding_colBlockEncoding`, `isApproxBlockEncoding_sumTensorDiag`,
  `isApproxBlockEncoding_projectedSum`: end-to-end block-encoding accuracy for `(p! p β)⁻¹ Π D_P`.
* `factorial_mul_ne_succ_factorial`: refutation of the `main.tex:527` typo `1 / ((p + 1)! α^{1/4})`.
* `projectedSum_spectral_identity`: exact spectrum and Moore–Penrose pseudoinverse of `Π D_P`
  under the sharp positivity condition `0 < edgeEarthMoverDist W x y`.
* `balanced_quantum_wasserstein_end_to_end`, `balanced_quantum_wasserstein_inversion_error`,
  `balanced_quantum_orc_estimate`: **Section 3.2 & Theorem 2.1 Part 2** end-to-end guarantees
  wired directly to `powBlockEncoding (balancedInvBlockEncoding ...)`.
-/

public section

namespace Papers.arxiv_2512_09822

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open SimpleGraph Cslib.Quantum

/-! ### Part 1: Lemma 3.4 (`lemma: summationdiagonal`) and Permutation Projector `Π` -/

/-- `k`-th column diagonal block `D_k = diag_i d_{i, k}` from Lemma 3.4 (`main.tex:427`). -/
def colBlockMatrix {p : ℕ} (d : Fin p → Fin p → ℝ) (k : Fin p) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun i : Fin p ↦ (d i k : ℂ)

/-- Tensor-sum diagonal matrix `D_P = ∑_k I^{⊗k} ⊗ D_k ⊗ I^{⊗(p-1-k)}` of Lemma 3.4
(`main.tex:428`). -/
def sumTensorDiagMatrix {p : ℕ} (d : Fin p → Fin p → ℝ) :
    Matrix (Fin p → Fin p) (Fin p → Fin p) ℂ :=
  ∑ k : Fin p, piTensorMatrix fun j : Fin p ↦ if j = k then colBlockMatrix d k else 1

/-- **Lemma 3.4 (`lemma: summationdiagonal`, `main.tex:423-430`)**:
`D_P` is diagonal with `(f, f)` entry equal to `∑_{k=1}^p d_{f(k), k}`. -/
theorem sumTensorDiagMatrix_eq_diagonal {p : ℕ} (d : Fin p → Fin p → ℝ) :
    sumTensorDiagMatrix d =
      Matrix.diagonal fun f : Fin p → Fin p ↦ ((∑ k : Fin p, d (f k) k : ℝ) : ℂ) := by
  ext f g
  by_cases hfg : f = g
  · subst hfg
    simp only [sumTensorDiagMatrix, Matrix.sum_apply, piTensorMatrix_apply,
      Matrix.diagonal_apply_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_eq_single k]
    · simp [colBlockMatrix]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  · simp only [sumTensorDiagMatrix, Matrix.sum_apply, piTensorMatrix_apply,
      Matrix.diagonal_apply_ne _ hfg]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hex : ∃ j : Fin p, f j ≠ g j := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjk : j = k
    · subst hjk; simp [colBlockMatrix, hj]
    · simp [hjk, hj]

/-- Base-`p` indexing bijection `(Fin p → Fin p) ≃ Fin (p ^ p)` corresponding to Eq. (3.24)
(`main.tex:434`). -/
noncomputable def basePIndexEquiv (p : ℕ) : (Fin p → Fin p) ≃ Fin (p ^ p) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Permutation projector `Π = ∑_{f injective} |f⟩⟨f|` of Eq. (3.25) (`main.tex:437`). -/
def permProj (p : ℕ) : Matrix (Fin p → Fin p) (Fin p → Fin p) ℂ :=
  Matrix.diagonal fun f : Fin p → Fin p ↦ if Function.Injective f then 1 else 0

/-- Maximally entangled permutation state `|Φ_Π⟩ = (p!)^{-1/2} ∑_{f injective} |f⟩|f⟩`
(`main.tex:515`). -/
noncomputable def permBellState (p : ℕ) :
    EuclideanSpace ℂ ((Fin p → Fin p) × (Fin p → Fin p)) :=
  WithLp.toLp 2 fun q : (Fin p → Fin p) × (Fin p → Fin p) ↦
    if q.1 = q.2 ∧ Function.Injective q.1 then
      (((Real.sqrt (Nat.factorial p : ℝ))⁻¹ : ℝ) : ℂ)
    else 0

theorem card_injective_fin (p : ℕ) :
    (Finset.univ.filter fun f : Fin p → Fin p ↦ Function.Injective f).card = Nat.factorial p := by
  have heq : { f : Fin p → Fin p // Function.Injective f } ≃ Equiv.Perm (Fin p) :=
    { toFun := fun ⟨f, hf⟩ ↦ Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      invFun := fun σ ↦ ⟨σ, σ.injective⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
  calc (Finset.univ.filter fun f : Fin p → Fin p ↦ Function.Injective f).card
      = Fintype.card { f : Fin p → Fin p // Function.Injective f } :=
        (Fintype.card_subtype _).symm
    _ = Fintype.card (Equiv.Perm (Fin p)) := Fintype.card_congr heq
    _ = Nat.factorial p := by rw [Fintype.card_perm, Fintype.card_fin]

theorem norm_permBellState_eq_one (p : ℕ) : ‖permBellState p‖ = 1 := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hsq : ‖permBellState p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hdiag : ∀ f : Fin p → Fin p,
        ∑ g : Fin p → Fin p, ‖(permBellState p).ofLp (f, g)‖ ^ 2 =
        if Function.Injective f then (Nat.factorial p : ℝ)⁻¹ else 0 := by
      intro f
      rw [Finset.sum_eq_single f]
      · by_cases hf : Function.Injective f
        · simp only [permBellState, hf, and_self, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, inv_pow, Real.sq_sqrt hfac_pos.le]
        · simp [permBellState, hf]
      · intro g _ hgf; simp [permBellState, Ne.symm hgf]
      · intro h; exact absurd (Finset.mem_univ f) h
    simp_rw [hdiag]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : Fin p → Fin p ↦ Function.Injective f)]
    have h0 : ∑ f ∈ Finset.univ.filter (fun f : Fin p → Fin p ↦ ¬Function.Injective f),
        (if Function.Injective f then (Nat.factorial p : ℝ)⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun f hf ↦ by simp [(Finset.mem_filter.mp hf).2]
    rw [h0, add_zero]
    have h1 : ∑ f ∈ Finset.univ.filter (fun f : Fin p → Fin p ↦ Function.Injective f),
        (if Function.Injective f then (Nat.factorial p : ℝ)⁻¹ else 0) =
        ∑ _f ∈ Finset.univ.filter (fun f : Fin p → Fin p ↦ Function.Injective f),
          (Nat.factorial p : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun f hf ↦ by simp [(Finset.mem_filter.mp hf).2]
    rw [h1, Finset.sum_const, card_injective_fin p, nsmul_eq_mul, mul_inv_cancel₀ hfac_pos.ne']
  nlinarith [norm_nonneg (permBellState p)]

/-- **Tracing out the first register of `|Φ_Π⟩⟨Φ_Π|` yields `(p!)⁻¹ Π` (`main.tex:515`)**. -/
theorem partialTraceLeft_pureState_permBellState (p : ℕ) :
    partialTraceLeft (pureState (permBellState p)) =
      (((Nat.factorial p : ℝ)⁻¹ : ℝ) : ℂ) • permProj p := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  ext f g
  simp only [partialTraceLeft_apply, pureState_apply, Matrix.smul_apply, permProj, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · by_cases hfg : f = g
    · subst hfg
      by_cases hf : Function.Injective f
      · simp only [permBellState, hf, and_self, ↓reduceIte, Matrix.diagonal_apply_eq, mul_one,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hfac_pos.le]
      · simp [permBellState, hf]
    · simp [permBellState, hfg]
  · intro h _ hhf; simp [permBellState, hhf]
  · intro h; exact absurd (Finset.mem_univ f) h

/-- Explicit unitary preparing `permBellState p` from `|(0, 0)⟩` via `statePrepUnitary`. -/
noncomputable def permBellPrepUnitary (p : ℕ) [NeZero p] :
    Matrix ((Fin p → Fin p) × (Fin p → Fin p)) ((Fin p → Fin p) × (Fin p → Fin p)) ℂ :=
  statePrepUnitary (fun _ ↦ 0, fun _ ↦ 0) (fun q ↦ (permBellState p).ofLp q)

/-- Exact unitary block encoding of `(p!)⁻¹ Π` built via Lemma 3.5 (`densityMatrixBlockEncoding`).
-/
noncomputable def permProjBlockEncoding (p : ℕ) [NeZero p] :
    Matrix (((Fin p → Fin p) × (Fin p → Fin p)) × (Fin p → Fin p))
           (((Fin p → Fin p) × (Fin p → Fin p)) × (Fin p → Fin p)) ℂ :=
  densityMatrixBlockEncoding (permBellPrepUnitary p)

theorem isExactBlockEncoding_permProj (p : ℕ) [NeZero p] :
    IsExactBlockEncoding ((fun _ : Fin p ↦ (0 : Fin p)), (fun _ : Fin p ↦ (0 : Fin p)))
      (permProjBlockEncoding p) ((((Nat.factorial p : ℝ)⁻¹ : ℝ) : ℂ) • permProj p) := by
  let a0 : (Fin p → Fin p) × (Fin p → Fin p) := (fun _ ↦ 0, fun _ ↦ 0)
  have hU_mem : permBellPrepUnitary p ∈
      Matrix.unitaryGroup ((Fin p → Fin p) × (Fin p → Fin p)) ℂ :=
    statePrepUnitary_mem_unitaryGroup a0 (fun q ↦ (permBellState p).ofLp q)
  have hprep : matCLM (permBellPrepUnitary p) (ket a0) = permBellState p := by
    have hnorm : ∑ q : (Fin p → Fin p) × (Fin p → Fin p), ‖(permBellState p).ofLp q‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_permBellState_eq_one p, one_pow]
    ext q
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ket_apply]
    rw [Finset.sum_eq_single a0]
    · simp only [↓reduceIte, mul_one]
      exact statePrepUnitary_apply_col a0 (fun q ↦ (permBellState p).ofLp q) hnorm q
    · intro q' _ hq'; simp [hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h := isExactBlockEncoding_densityMatrix (U := permBellPrepUnitary p)
    (fun _ : Fin p ↦ (0 : Fin p)) (fun _ : Fin p ↦ (0 : Fin p)) hU_mem
  change IsExactBlockEncoding a0 (permProjBlockEncoding p)
    (partialTraceLeft (pureState (matCLM (permBellPrepUnitary p) (ket a0)))) at h
  rwa [hprep, partialTraceLeft_pureState_permBellState p] at h

/-! ### Part 2: Gate-Level Block Encodings of `D_k`, `D_P / (p β)`, and `Π D_P / (p! p β)` -/

/-- **Involution permutation `τ_k`** swapping `((x, y), i) ↔ (((eX i).1, (eY k).1), i)` on
`(V × V) × Fin p`, enabling exact extraction of column block `D_k` from `U_d` with 1 call to `U_d`
for arbitrary finite graphs `V` (even when `p ∤ |V|` or neighborhoods overlap). -/
def colSwapPerm {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors G x y) (eY : Fin p ≃ exclNeighbors G y x) (k : Fin p) :
    Equiv.Perm ((V × V) × Fin p) where
  toFun q := (Equiv.swap (x, y) ((eX q.2).1, (eY k).1) q.1, q.2)
  invFun q := (Equiv.swap (x, y) ((eX q.2).1, (eY k).1) q.1, q.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

/-- Block encoding of `β⁻¹ D_k` built from `U_d` using 1 call to `U_d` and conjugation by
`colSwapPerm` (`main.tex:447-496`). -/
def colBlockEncoding {α V : Type*} [Fintype α] [Fintype V] [DecidableEq α] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors G x y) (eY : Fin p ≃ exclNeighbors G y x) (k : Fin p)
    (U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ) :
    Matrix ((α × (V × V)) × Fin p) ((α × (V × V)) × Fin p) ℂ :=
  (conjBlockEncoding (Equiv.Perm.permMatrix ℂ (colSwapPerm eX eY k))
    ((U_d ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).reindex
      (Equiv.prodAssoc α (V × V) (Fin p)) (Equiv.prodAssoc α (V × V) (Fin p)))).reindex
    (Equiv.prodAssoc α (V × V) (Fin p)).symm (Equiv.prodAssoc α (V × V) (Fin p)).symm

theorem isApproxBlockEncoding_colBlockEncoding {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V) {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x) (k : Fin p)
    {a₀ : α} {β ε_d : ℝ} {U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hUd : IsApproxBlockEncoding a₀ ε_d U_d (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W)) :
    IsApproxBlockEncoding (a₀, (x, y)) ε_d (colBlockEncoding eX eY k U_d)
      (((β⁻¹ : ℝ) : ℂ) •
        colBlockMatrix (fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1) k) where
  unitary := by
    have hU_pad : (U_d ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).reindex
        (Equiv.prodAssoc α (V × V) (Fin p)) (Equiv.prodAssoc α (V × V) (Fin p)) ∈
        Matrix.unitaryGroup (α × ((V × V) × Fin p)) ℂ :=
      reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hUd.unitary (one_mem _))
    have hconj : conjBlockEncoding (Equiv.Perm.permMatrix ℂ (colSwapPerm eX eY k))
        ((U_d ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).reindex
          (Equiv.prodAssoc α (V × V) (Fin p)) (Equiv.prodAssoc α (V × V) (Fin p))) ∈
        Matrix.unitaryGroup (α × ((V × V) × Fin p)) ℂ :=
      conjBlockEncoding_mem_unitaryGroup hU_pad (permMatrix_mem_unitaryGroup _)
    exact reindex_mem_unitaryGroup _ hconj
  error_nonneg := hUd.error_nonneg
  norm_sub_le := by
    let P : Matrix ((V × V) × Fin p) ((V × V) × Fin p) ℂ :=
      Equiv.Perm.permMatrix ℂ (colSwapPerm eX eY k)
    let B : Matrix (V × V) (V × V) ℂ := topLeftBlock a₀ U_d
    let A : Matrix (V × V) (V × V) ℂ := ((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W
    have hP_u : P ∈ Matrix.unitaryGroup ((V × V) × Fin p) ℂ := permMatrix_mem_unitaryGroup _
    have hblk_eq : topLeftBlock (a₀, (x, y)) (colBlockEncoding eX eY k U_d) =
        topLeftBlock (x, y) (P * (B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ) := by
      ext i j
      have h1 := congrFun (congrFun (topLeftBlock_conjBlockEncoding a₀ P
        ((U_d ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).reindex
          (Equiv.prodAssoc α (V × V) (Fin p)) (Equiv.prodAssoc α (V × V) (Fin p))))
        ((x, y), i)) ((x, y), j)
      have htl_pad : topLeftBlock a₀
          ((U_d ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).reindex
            (Equiv.prodAssoc α (V × V) (Fin p)) (Equiv.prodAssoc α (V × V) (Fin p))) =
          B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ) := by
        ext ⟨u, r⟩ ⟨v, s⟩
        simp [topLeftBlock_apply, B, Matrix.kroneckerMap_apply]
      rw [htl_pad] at h1
      simpa [colBlockEncoding, topLeftBlock_apply] using h1
    have htarget : topLeftBlock (x, y) (P * (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ) =
        ((β⁻¹ : ℝ) : ℂ) •
          colBlockMatrix (fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1) k := by
      let M : Matrix ((V × V) × Fin p) ((V × V) × Fin p) ℂ :=
        A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)
      let τ := colSwapPerm eX eY k
      have hPM : ∀ q r : (V × V) × Fin p, (P * M) q r = M (τ q) r := by
        intro q r
        simp only [P, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
        rw [Finset.sum_eq_single (τ q)]
        · simp [τ]
        · intro s _ hs; simp [τ, Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      ext i j
      simp only [topLeftBlock_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      change ∑ r : (V × V) × Fin p, (P * M) ((x, y), i) r * star (P ((x, y), j) r) = _
      simp_rw [hPM]
      simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      rw [Finset.sum_eq_single (τ ((x, y), j))]
      · simp only [τ, ↓reduceIte, star_one, mul_one, M, Matrix.kroneckerMap_apply,
          colSwapPerm, Equiv.coe_fn_mk, Equiv.swap_apply_left, Matrix.one_apply, A,
          Matrix.smul_apply, colBlockMatrix, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp [geodesicDistMatrix_apply_diag]
        · simp [hij]
      · intro r _ hr; simp [τ, Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hblk_eq, ← htarget]
    have hdiff_tl : topLeftBlock (x, y) (P * (B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ) -
        topLeftBlock (x, y) (P * (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ) =
        topLeftBlock (x, y) (P * ((B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ) := by
      have hsub_k : (B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ) =
          B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ) - A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ) := by
        ext ⟨u, r⟩ ⟨v, s⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
      have hlin : P * (B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ -
          P * (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ =
          P * ((B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ := by
        rw [hsub_k]; noncomm_ring
      rw [← hlin]; ext i j; simp [topLeftBlock_apply]
    rw [hdiff_tl]
    have hP'_u : Pᴴ ∈ Matrix.unitaryGroup ((V × V) × Fin p) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hP_u
    have hkron : ‖(B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)‖ ≤ ‖B - A‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hsq : ‖matCLM ((B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) v‖ ^ 2 ≤
          (‖B - A‖ * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        let slice : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 fun u ↦ v.ofLp (u, r)
        have hslice : ∑ u : V × V,
            ‖(matCLM ((B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) v).ofLp (u, r)‖ ^ 2 =
            ‖matCLM (B - A) slice‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 2
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
            Matrix.kroneckerMap_apply, Matrix.one_apply, slice]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hs; simp [Ne.symm hs]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hslice]
        have hle := ContinuousLinearMap.le_opNorm (matCLM (B - A)) slice
        rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
        simpa [mul_pow, EuclideanSpace.norm_sq_eq, slice] using
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      have h1 : 0 ≤ ‖matCLM ((B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) v‖ := norm_nonneg _
      have h2 : 0 ≤ ‖B - A‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    calc ‖topLeftBlock (x, y) (P * ((B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ)‖
        ≤ ‖P * ((B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * Pᴴ‖ :=
          l2_opNorm_topLeftBlock_le _ _
      _ = ‖(B - A) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)‖ := by
          rw [l2_opNorm_mul_unitary _ hP'_u, l2_opNorm_unitary_mul hP_u]
      _ ≤ ‖B - A‖ := hkron
      _ ≤ ε_d := hUd.norm_sub_le

/-- Block encoding of `(p β)⁻¹ D_P` built from `U_d` via `colBlockEncoding`, `piTensorBlockEncoding`
(Lemma B.2), and `lcuBlockEncoding` (Lemma B.3), using `p` calls to `U_d` (`main.tex:487-509`). -/
noncomputable def sumTensorDiagBlockEncoding {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] {G : SimpleGraph V} {x y : V} {p : ℕ} [NeZero p]
    (eX : Fin p ≃ exclNeighbors G x y) (eY : Fin p ≃ exclNeighbors G y x)
    (U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ) :
    Matrix ((Fin p × (Fin p → α × (V × V))) × (Fin p → Fin p))
           ((Fin p × (Fin p → α × (V × V))) × (Fin p → Fin p)) ℂ :=
  lcuBlockEncoding (fun _ : Fin p ↦ (1 : ℂ)) fun k : Fin p ↦
    piTensorBlockEncoding fun j : Fin p ↦
      if j = k then colBlockEncoding eX eY k U_d else 1

theorem isApproxBlockEncoding_sumTensorDiag {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V) {x y : V} {p : ℕ} [NeZero p]
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    {a₀ : α} {β ε_d : ℝ} {U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hUd : IsApproxBlockEncoding a₀ ε_d U_d (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W)) :
    IsApproxBlockEncoding ((0 : Fin p), fun _ : Fin p ↦ (a₀, (x, y))) ε_d
      (sumTensorDiagBlockEncoding eX eY U_d)
      (((p : ℂ)⁻¹ * ((β⁻¹ : ℝ) : ℂ)) •
        sumTensorDiagMatrix (fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1)) := by
  let d : Fin p → Fin p → ℝ := fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1
  have hslot : ∀ k : Fin p,
      IsApproxBlockEncoding (fun _ : Fin p ↦ (a₀, (x, y))) ε_d
        (piTensorBlockEncoding fun j : Fin p ↦ if j = k then colBlockEncoding eX eY k U_d else 1)
        (piTensorMatrix fun j : Fin p ↦
          if j = k then ((β⁻¹ : ℝ) : ℂ) • colBlockMatrix d k else 1) := by
    intro k
    have hcol := isApproxBlockEncoding_colBlockEncoding W eX eY k hUd
    refine
      { unitary := piTensorBlockEncoding_mem_unitaryGroup fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simpa using hcol.unitary
          · simp [hjk, one_mem]
        error_nonneg := hUd.error_nonneg
        norm_sub_le := ?_ }
    have htl : topLeftBlock (fun _ : Fin p ↦ (a₀, (x, y)))
        (piTensorBlockEncoding fun j : Fin p ↦ if j = k then colBlockEncoding eX eY k U_d else 1) =
        piTensorMatrix fun j : Fin p ↦
          if j = k then topLeftBlock (a₀, (x, y)) (colBlockEncoding eX eY k U_d) else 1 := by
      rw [topLeftBlock_piTensorBlockEncoding]
      congr 1; funext j
      by_cases hjk : j = k
      · subst hjk; simp
      · ext r s; simp [hjk, topLeftBlock_apply, Matrix.one_apply]
    rw [htl]
    exact (piTensorMatrix_norm_single_sub k _ _).trans hcol.norm_sub_le
  have hlcu := IsApproxBlockEncoding.lcu (s := fun _ : Fin p ↦ (1 : ℂ)) (fun _ ↦ by simp) hslot
  have hsum_eq : ((p : ℂ)⁻¹ • ∑ k : Fin p, (1 : ℂ) •
      piTensorMatrix fun j : Fin p ↦ if j = k then ((β⁻¹ : ℝ) : ℂ) • colBlockMatrix d k else 1) =
      ((p : ℂ)⁻¹ * ((β⁻¹ : ℝ) : ℂ)) • sumTensorDiagMatrix d := by
    rw [← smul_smul]
    congr 1
    simp only [one_smul, sumTensorDiagMatrix, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext f g
    simp only [piTensorMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hsum_eq] at hlcu
  exact hlcu

/-- Named ancilla register for `projectedSumBlockEncoding`, bundling the permutation-projector
ancillas (`permA, permB`) and the tensor-sum LCU ancillas (`termIdx, colAnc`). -/
@[ext]
structure ProjectedSumAnc (α V : Type*) (p : ℕ) where
  /-- First Bell-register index of `permProjBlockEncoding`. -/
  permA : Fin p → Fin p
  /-- Second Bell-register index of `permProjBlockEncoding`. -/
  permB : Fin p → Fin p
  /-- LCU summation index of `sumTensorDiagBlockEncoding`. -/
  termIdx : Fin p
  /-- Per-slot column block-encoding ancillas of `sumTensorDiagBlockEncoding`. -/
  colAnc : Fin p → α × (V × V)

/-- Canonical equivalence between `ProjectedSumAnc α V p` and the raw product ancilla of
`prodBlockEncoding (permProjBlockEncoding p) (sumTensorDiagBlockEncoding ...)`. -/
def projectedSumAncEquiv (α V : Type*) (p : ℕ) :
    ProjectedSumAnc α V p ≃
      ((Fin p → Fin p) × (Fin p → Fin p)) × (Fin p × (Fin p → α × (V × V))) where
  toFun a := ((a.permA, a.permB), (a.termIdx, a.colAnc))
  invFun q := ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

instance instFintypeProjectedSumAnc {α V : Type*} [Fintype α] [Fintype V] {p : ℕ} :
    Fintype (ProjectedSumAnc α V p) :=
  Fintype.ofEquiv _ (projectedSumAncEquiv α V p).symm

instance instDecidableEqProjectedSumAnc {α V : Type*} [DecidableEq α] [DecidableEq V] {p : ℕ} :
    DecidableEq (ProjectedSumAnc α V p) := fun a b ↦
  let _ : DecidableEq (Fin p → Fin p) := Fintype.decidablePiFintype
  let _ : DecidableEq (Fin p → α × (V × V)) := Fintype.decidablePiFintype
  decidable_of_iff
    (a.permA = b.permA ∧ a.permB = b.permB ∧ a.termIdx = b.termIdx ∧ a.colAnc = b.colAnc)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ by cases a; cases b; simp_all,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Distinguished zero ancilla state of `ProjectedSumAnc α V p`. -/
def ProjectedSumAnc.zero {α V : Type*} {p : ℕ} [NeZero p] (a₀ : α) (x y : V) :
    ProjectedSumAnc α V p where
  permA := fun _ ↦ 0
  permB := fun _ ↦ 0
  termIdx := 0
  colAnc := fun _ ↦ (a₀, (x, y))

/-- Block encoding of `(p! p β)⁻¹ Π D_P` built by multiplying `permProjBlockEncoding` and
`sumTensorDiagBlockEncoding` via Lemma B.1 (`prodBlockEncoding`, `main.tex:523`). -/
noncomputable def projectedSumBlockEncoding {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] {G : SimpleGraph V} {x y : V} {p : ℕ} [NeZero p]
    (eX : Fin p ≃ exclNeighbors G x y) (eY : Fin p ≃ exclNeighbors G y x)
    (U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ) :
    Matrix (ProjectedSumAnc α V p × (Fin p → Fin p))
           (ProjectedSumAnc α V p × (Fin p → Fin p)) ℂ :=
  (prodBlockEncoding (permProjBlockEncoding p) (sumTensorDiagBlockEncoding eX eY U_d)).reindex
    ((projectedSumAncEquiv α V p).symm.prodCongr (Equiv.refl _))
    ((projectedSumAncEquiv α V p).symm.prodCongr (Equiv.refl _))

/-- Target projected operator `A = (p! p β)⁻¹ Π D_P` of Section 3.2 (`main.tex:523, 540`). -/
noncomputable def projectedSumMatrix {V : Type*}
    (W : WeightedGraph V) {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    (β : ℝ) : Matrix (Fin p → Fin p) (Fin p → Fin p) ℂ :=
  ((((Nat.factorial p : ℝ) * (p : ℝ) * β)⁻¹ : ℝ) : ℂ) •
    (permProj p *
      sumTensorDiagMatrix (fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1))

private lemma prodBlockEncoding_reindex_mem_unitaryGroup {α₁ α₂ γ σ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype γ] [Fintype σ]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq γ] [DecidableEq σ]
    (e : γ ≃ α₁ × α₂)
    {U₁ : Matrix (α₁ × σ) (α₁ × σ) ℂ} {U₂ : Matrix (α₂ × σ) (α₂ × σ) ℂ}
    (h₁ : U₁ ∈ Matrix.unitaryGroup (α₁ × σ) ℂ) (h₂ : U₂ ∈ Matrix.unitaryGroup (α₂ × σ) ℂ) :
    (prodBlockEncoding U₁ U₂).reindex (e.symm.prodCongr (Equiv.refl σ))
        (e.symm.prodCongr (Equiv.refl σ)) ∈ Matrix.unitaryGroup (γ × σ) ℂ :=
  reindex_mem_unitaryGroup _ (prodBlockEncoding_mem_unitaryGroup h₁ h₂)

/-- End-to-end approximation guarantee for `projectedSumBlockEncoding` (`main.tex:523`). -/
theorem isApproxBlockEncoding_projectedSum {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V) {x y : V} {p : ℕ} [NeZero p]
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    {a₀ : α} {β ε_d : ℝ} {U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hUd : IsApproxBlockEncoding a₀ ε_d U_d (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W)) :
    IsApproxBlockEncoding (ProjectedSumAnc.zero a₀ x y) ε_d
      (projectedSumBlockEncoding eX eY U_d)
      (projectedSumMatrix W eX eY β) := by
  have hPi := isExactBlockEncoding_permProj p
  have hDP := isApproxBlockEncoding_sumTensorDiag W eX eY hUd
  refine
    { unitary := prodBlockEncoding_reindex_mem_unitaryGroup
        (projectedSumAncEquiv α V p) hPi.unitary hDP.unitary
      error_nonneg := hUd.error_nonneg
      norm_sub_le := ?_ }
  have htl : topLeftBlock (ProjectedSumAnc.zero a₀ x y) (projectedSumBlockEncoding eX eY U_d) =
      ((((Nat.factorial p : ℝ)⁻¹ : ℝ) : ℂ) • permProj p) *
        topLeftBlock ((0 : Fin p), fun _ : Fin p ↦ (a₀, (x, y)))
          (sumTensorDiagBlockEncoding eX eY U_d) := by
    have h1 := topLeftBlock_prodBlockEncoding
      ((fun _ : Fin p ↦ (0 : Fin p)), (fun _ : Fin p ↦ (0 : Fin p)))
      ((0 : Fin p), fun _ : Fin p ↦ (a₀, (x, y)))
      (permProjBlockEncoding p) (sumTensorDiagBlockEncoding eX eY U_d)
    rw [hPi.block_eq] at h1
    rw [← h1]
    ext f g
    simp [projectedSumBlockEncoding, ProjectedSumAnc.zero, projectedSumAncEquiv,
      topLeftBlock_apply]
  have hmat : ((((Nat.factorial p : ℝ)⁻¹ : ℝ) : ℂ) • permProj p) *
      (((p : ℂ)⁻¹ * ((β⁻¹ : ℝ) : ℂ)) •
        sumTensorDiagMatrix (fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1)) =
      projectedSumMatrix W eX eY β := by
    rw [projectedSumMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [htl, ← hmat, ← Matrix.mul_sub]
  have hPi_norm : ‖((((Nat.factorial p : ℝ)⁻¹ : ℝ) : ℂ) • permProj p)‖ ≤ 1 := by
    rw [← hPi.block_eq]
    exact (l2_opNorm_topLeftBlock_le _ _).trans (l2_opNorm_le_one_of_unitary hPi.unitary)
  calc ‖((((Nat.factorial p : ℝ)⁻¹ : ℝ) : ℂ) • permProj p) *
          (topLeftBlock ((0 : Fin p), fun _ : Fin p ↦ (a₀, (x, y)))
              (sumTensorDiagBlockEncoding eX eY U_d) -
            ((p : ℂ)⁻¹ * ((β⁻¹ : ℝ) : ℂ)) •
              sumTensorDiagMatrix (fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1))‖
      ≤ ‖((((Nat.factorial p : ℝ)⁻¹ : ℝ) : ℂ) • permProj p)‖ *
          ‖topLeftBlock ((0 : Fin p), fun _ : Fin p ↦ (a₀, (x, y)))
              (sumTensorDiagBlockEncoding eX eY U_d) -
            ((p : ℂ)⁻¹ * ((β⁻¹ : ℝ) : ℂ)) •
              sumTensorDiagMatrix (fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ε_d := mul_le_mul hPi_norm hDP.norm_sub_le (norm_nonneg _) zero_le_one
    _ = ε_d := one_mul _

/-! ### Part 3: Spectrum of `Π D_P`, Typo Refutation, and Theorem 2.1 Part 2 -/

/-- **Counterexample #4 (`main.tex:527` typo)**: For every `p : ℕ`, `p! * p ≠ (p + 1)!`.
The scaling factor in `main.tex:527` should be `1 / (p! p α^{1/4})` (as correctly written on
lines 523 and 540), not `1 / ((p + 1)! α^{1/4})`. -/
theorem factorial_mul_ne_succ_factorial (p : ℕ) :
    Nat.factorial p * p ≠ Nat.factorial (p + 1) := by
  rw [Nat.factorial_succ, mul_comm (p + 1)]
  intro h
  have hpos : 0 < Nat.factorial p := Nat.factorial_pos p
  have hpeq := Nat.eq_of_mul_eq_mul_left hpos h
  omega

/-- Diagonal entries of `projectedSumMatrix W eX eY β`. -/
noncomputable def projectedSumDiag {V : Type*}
    (W : WeightedGraph V) {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    (β : ℝ) (f : Fin p → Fin p) : ℝ :=
  if Function.Injective f then
    ((Nat.factorial p : ℝ) * (p : ℝ) * β)⁻¹ *
      ∑ k : Fin p, vertexDist W.graph W.weight (eX (f k)).1 (eY k).1
  else 0

theorem projectedSumDiag_of_injective {V : Type*}
    (W : WeightedGraph V) {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    (β : ℝ) {f : Fin p → Fin p} (hf : Function.Injective f) :
    projectedSumDiag W eX eY β f =
      ((Nat.factorial p : ℝ) * (p : ℝ) * β)⁻¹ *
        ∑ k : Fin p, vertexDist W.graph W.weight (eX (f k)).1 (eY k).1 := by
  simp [projectedSumDiag, hf]

theorem projectedSumDiag_of_not_injective {V : Type*}
    (W : WeightedGraph V) {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    (β : ℝ) {f : Fin p → Fin p} (hf : ¬Function.Injective f) :
    projectedSumDiag W eX eY β f = 0 := by
  simp [projectedSumDiag, hf]

theorem projectedSumMatrix_eq_diagonal {V : Type*}
    (W : WeightedGraph V) {x y : V} {p : ℕ}
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    (β : ℝ) :
    projectedSumMatrix W eX eY β =
      Matrix.diagonal fun f : Fin p → Fin p ↦ (projectedSumDiag W eX eY β f : ℂ) := by
  rw [projectedSumMatrix, sumTensorDiagMatrix_eq_diagonal, permProj, Matrix.diagonal_mul_diagonal]
  ext f g
  by_cases hfg : f = g
  · subst hfg
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, projectedSumDiag]
    by_cases hf : Function.Injective f
    · simp only [hf, ↓reduceIte, one_mul, Complex.ofReal_mul]
    · simp [hf]
  · simp [hfg]

/-- **Exact Spectral Identity for Section 3.2 (`main.tex:538-542`)**:
Under the sharp positivity hypothesis `0 < edgeEarthMoverDist W x y`, with `∀ i j, d(x_i, y_j) ≤ β`,
every eigenvalue of `A = projectedSumMatrix W eX eY β` is either `0` (non-injective indices) or in
`[W₁ / (p! β), 1]`, the minimum positive eigenvalue equals `W₁ / (p! β)`, and the maximum
eigenvalue of its Moore–Penrose pseudoinverse `hermPseudoinv hA` equals `(p! β) / W₁`. -/
theorem projectedSum_spectral_identity {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] {x y : V} {p : ℕ} [NeZero p]
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    {β : ℝ} (hβ : 0 < β)
    (hdbnd : ∀ i j : Fin p, vertexDist W.graph W.weight (eX i).1 (eY j).1 ≤ β)
    (hWpos : 0 < edgeEarthMoverDist W x y) :
    let A := projectedSumMatrix W eX eY β
    let lamMin := edgeEarthMoverDist W x y / ((Nat.factorial p : ℝ) * β)
    ∃ hA : A.IsHermitian,
      ‖A‖ ≤ 1 ∧
      0 < lamMin ∧ lamMin ≤ 1 ∧
      (∀ f, projectedSumDiag W eX eY β f = 0 ∨
        lamMin ≤ projectedSumDiag W eX eY β f ∧ projectedSumDiag W eX eY β f ≤ 1) ∧
      (∃ f, projectedSumDiag W eX eY β f = lamMin) ∧
      (∀ k, hA.eigenvalues k = 0 ∨ lamMin ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ 1) ∧
      hermPseudoinv hA = Matrix.diagonal (fun f ↦
        ((if projectedSumDiag W eX eY β f = 0 then 0
          else (projectedSumDiag W eX eY β f)⁻¹ : ℝ) : ℂ)) := by
  intro A lamMin
  have hA_diag := projectedSumMatrix_eq_diagonal W eX eY β
  have hA : A.IsHermitian := by
    rw [show A = Matrix.diagonal fun f ↦ (projectedSumDiag W eX eY β f : ℂ) from hA_diag,
      Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext f; simp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial p : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos p)
  have hW_eq := edgeEarthMoverDist_eq_inf_perm W eX eY
  have hdiag_prop : ∀ f, projectedSumDiag W eX eY β f = 0 ∨
      lamMin ≤ projectedSumDiag W eX eY β f ∧ projectedSumDiag W eX eY β f ≤ 1 := by
    intro f
    by_cases hf : Function.Injective f
    · right
      let π : Equiv.Perm (Fin p) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      have hW_le : edgeEarthMoverDist W x y ≤
          (p : ℝ)⁻¹ * ∑ k : Fin p, vertexDist W.graph W.weight (eX (f k)).1 (eY k).1 := by
        rw [hW_eq]
        exact Finset.inf'_le (fun σ : Equiv.Perm (Fin p) ↦
          (p : ℝ)⁻¹ * ∑ j : Fin p, vertexDist W.graph W.weight (eX (σ j)).1 (eY j).1)
          (Finset.mem_univ π)
      have hlo : lamMin ≤ projectedSumDiag W eX eY β f := by
        simp only [lamMin, projectedSumDiag, hf, ↓reduceIte]
        have hrew : ((Nat.factorial p : ℝ) * (p : ℝ) * β)⁻¹ *
            ∑ k : Fin p, vertexDist W.graph W.weight (eX (f k)).1 (eY k).1 =
            ((p : ℝ)⁻¹ * ∑ k : Fin p, vertexDist W.graph W.weight (eX (f k)).1 (eY k).1) /
              ((Nat.factorial p : ℝ) * β) := by
          field_simp [hfac_pos.ne', hp_pos.ne', hβ.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right hW_le (by positivity)
      have hhi : projectedSumDiag W eX eY β f ≤ 1 := by
        simp only [projectedSumDiag, hf, ↓reduceIte]
        have hsum_le : ∑ k : Fin p, vertexDist W.graph W.weight (eX (f k)).1 (eY k).1 ≤
            (p : ℝ) * β := by
          calc ∑ k : Fin p, vertexDist W.graph W.weight (eX (f k)).1 (eY k).1
              ≤ ∑ _k : Fin p, β := Finset.sum_le_sum fun k _ ↦ hdbnd (f k) k
            _ = (p : ℝ) * β := by simp
        have hden : (p : ℝ) * β ≤ (Nat.factorial p : ℝ) * (p : ℝ) * β := by
          have hpβ : 0 < (p : ℝ) * β := mul_pos hp_pos hβ
          have h1 : 1 * ((p : ℝ) * β) ≤ (Nat.factorial p : ℝ) * ((p : ℝ) * β) :=
            mul_le_mul_of_nonneg_right hfac_ge1 hpβ.le
          linarith
        rw [← div_eq_inv_mul, div_le_one (by positivity)]
        exact hsum_le.trans hden
      exact ⟨hlo, hhi⟩
    · left; simp [projectedSumDiag, hf]
  have hattain : ∃ f, projectedSumDiag W eX eY β f = lamMin := by
    obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin p) ↦
        (p : ℝ)⁻¹ * ∑ j : Fin p, vertexDist W.graph W.weight (eX (σ j)).1 (eY j).1)
    refine ⟨π, ?_⟩
    simp only [projectedSumDiag, π.injective, ↓reduceIte, lamMin]
    rw [hW_eq, hπ]
    field_simp [hfac_pos.ne', hp_pos.ne', hβ.ne']
  obtain ⟨f₀, hf₀⟩ := hattain
  have hlam_pos : 0 < lamMin := div_pos hWpos (by positivity)
  have hlam_le : lamMin ≤ 1 := by
    rcases hdiag_prop f₀ with h0 | ⟨_, hhi⟩
    · linarith
    · linarith
  have hAn : ‖A‖ ≤ 1 := by
    rw [show A = Matrix.diagonal fun f ↦ (projectedSumDiag W eX eY β f : ℂ) from hA_diag,
      Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro f
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rcases hdiag_prop f with h0 | ⟨hlo, hhi⟩
    · simp [h0]
    · rw [abs_of_nonneg (hlam_pos.le.trans hlo)]; exact hhi
  have heig_prop : ∀ k, hA.eigenvalues k = 0 ∨
      lamMin ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ 1 := by
    intro k
    have hA' : (Matrix.diagonal fun f ↦ (projectedSumDiag W eX eY β f : ℂ)).IsHermitian := by
      rwa [← hA_diag]
    obtain ⟨f, hf⟩ := eigenvalues_diagonal_mem (projectedSumDiag W eX eY β) hA' k
    have heq : hA.eigenvalues k = projectedSumDiag W eX eY β f := by
      have : hA.eigenvalues k = hA'.eigenvalues k := by congr 1
      rw [this, hf]
    rw [heq]
    exact hdiag_prop f
  have hpinv : hermPseudoinv hA = Matrix.diagonal (fun f ↦
      ((if projectedSumDiag W eX eY β f = 0 then 0
        else (projectedSumDiag W eX eY β f)⁻¹ : ℝ) : ℂ)) := by
    have hA' : (Matrix.diagonal fun f ↦ (projectedSumDiag W eX eY β f : ℂ)).IsHermitian := by
      rwa [← hA_diag]
    have h1 := hermPseudoinv_diagonal (projectedSumDiag W eX eY β) hA'
    have heq : hermPseudoinv hA = hermPseudoinv hA' := by congr 1
    rw [heq, h1]
  exact ⟨hA, hAn, hlam_pos, hlam_le, hdiag_prop, ⟨f₀, hf₀⟩, heig_prop, hpinv⟩

/-- Named ancilla register for `balancedInvBlockEncoding`, parameterized by natural degrees
`m_d, m_inv : ℕ` so typeclass resolution (`Fintype`, `DecidableEq`) stays O(1). -/
@[ext]
structure BalancedInvAnc (α V : Type*) (p m_d m_inv : ℕ) where
  /-- Scaling qubit from Lemma B.4 (`scaleBlockEncoding 2`). -/
  scaleBit : Fin 2
  /-- Chebyshev LCU index from Lemma B.5 (`pseudoinvBlockEncoding`). -/
  chebIdx : Fin (2 * m_inv + 2)
  /-- Hermitianization qubit from `hermitianizeBlockEncoding`. -/
  hermBit : Fin 2
  /-- Inner projected-sum ancilla from `projectedSumBlockEncoding`. -/
  projAnc : ProjectedSumAnc (Fin 2 × (Fin 2 × (Fin (2 * m_d + 1) × (Fin 2 × α)))) V p

/-- Canonical equivalence between `BalancedInvAnc` and the nested product ancilla of
`scaleBlockEncoding 2 (pseudoinvBlockEncoding ...)`. -/
def balancedInvAncEquiv (α V : Type*) (p m_d m_inv : ℕ) :
    BalancedInvAnc α V p m_d m_inv ≃
      Fin 2 × (Fin (2 * m_inv + 2) ×
        (Fin 2 × ProjectedSumAnc (Fin 2 × (Fin 2 × (Fin (2 * m_d + 1) × (Fin 2 × α)))) V p)) where
  toFun a := (a.scaleBit, (a.chebIdx, (a.hermBit, a.projAnc)))
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

instance instFintypeBalancedInvAnc {α V : Type*} [Fintype α] [Fintype V] {p m_d m_inv : ℕ} :
    Fintype (BalancedInvAnc α V p m_d m_inv) :=
  Fintype.ofEquiv _ (balancedInvAncEquiv α V p m_d m_inv).symm

instance instDecidableEqBalancedInvAnc {α V : Type*} [DecidableEq α] [DecidableEq V]
    {p m_d m_inv : ℕ} : DecidableEq (BalancedInvAnc α V p m_d m_inv) := fun a b ↦
  decidable_of_iff
    (a.scaleBit = b.scaleBit ∧ a.chebIdx = b.chebIdx ∧
      a.hermBit = b.hermBit ∧ a.projAnc = b.projAnc)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ by cases a; cases b; simp_all,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Distinguished zero ancilla state for `balancedInvBlockEncoding`. -/
noncomputable def balancedInvAncZero {α V : Type*} {p : ℕ} [NeZero p] (a₀ : α) (x y : V)
    (κ₄ ε_d κ_A ε_inv : ℝ) :
    BalancedInvAnc α V p (posPowerM κ₄ ε_d) (cksParamM κ_A ε_inv) where
  scaleBit := 0
  chebIdx := 0
  hermBit := 0
  projAnc := ProjectedSumAnc.zero
    ((0 : Fin 2), ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ₄ ε_d + 1)), ((0 : Fin 2), a₀)))) x y

/-- Complete end-to-end unitary circuit for the scaled CKS pseudoinverse `(2 L)⁻¹ (Π D_P)⁺`
in Section 3.2: composes Repaired Lemma 3.3 (`geodesicDistBlockEncoding`), Lemma 3.4/3.5/B.1–B.3
(`projectedSumBlockEncoding`), Lemma B.5 (`pseudoinvBlockEncoding`), and Lemma B.4
(`scaleBlockEncoding 2`, guaranteeing contraction norm `≤ 1` unconditionally via
`kappa_le_two_mul_cksNorm`). -/
noncomputable def balancedInvBlockEncoding {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] {G : SimpleGraph V} {x y : V} {p : ℕ} [NeZero p]
    (a₀ : α) (κ₄ ε_d κ_A ε_inv : ℝ)
    (eX : Fin p ≃ exclNeighbors G x y) (eY : Fin p ≃ exclNeighbors G y x)
    (U₄ : Matrix (α × (V × V)) (α × (V × V)) ℂ) :
    Matrix (BalancedInvAnc α V p (posPowerM κ₄ ε_d) (cksParamM κ_A ε_inv) × (Fin p → Fin p))
           (BalancedInvAnc α V p (posPowerM κ₄ ε_d) (cksParamM κ_A ε_inv) × (Fin p → Fin p)) ℂ :=
  (scaleBlockEncoding 2
    (pseudoinvBlockEncoding
      (ProjectedSumAnc.zero
        ((0 : Fin 2), ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ₄ ε_d + 1)), ((0 : Fin 2), a₀))))
        x y)
      (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv)
      (projectedSumBlockEncoding eX eY (geodesicDistBlockEncoding a₀ κ₄ ε_d U₄)))).reindex
    ((balancedInvAncEquiv α V p (posPowerM κ₄ ε_d) (cksParamM κ_A ε_inv)).symm.prodCongr
      (Equiv.refl _))
    ((balancedInvAncEquiv α V p (posPowerM κ₄ ε_d) (cksParamM κ_A ε_inv)).symm.prodCongr
      (Equiv.refl _))

private lemma isApproxBlockEncoding_scale2_pseudoinv {γ σ δ : Type*} [Fintype γ] [Fintype σ]
    [Fintype δ] [DecidableEq γ] [DecidableEq σ] [DecidableEq δ]
    {a : γ} {κ_A ε_d ε_inv : ℝ} {U_A : Matrix (γ × σ) (γ × σ) ℂ} {A : Matrix σ σ ℂ}
    (hκA : 1 ≤ κ_A) (hεi0 : 0 < ε_inv) (hεi1 : ε_inv ≤ 1)
    (hUA : IsApproxBlockEncoding a ε_d U_A A) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1)
    (hspec : ∀ k, hA.eigenvalues k = 0 ∨ κ_A⁻¹ ≤ |hA.eigenvalues k|)
    (hεd_inv : 3 * ((2 * cksParamM κ_A ε_inv + 1 : ℕ) : ℝ) * Real.sqrt ε_d ≤ ε_inv / 2)
    (e : δ ≃ Fin 2 × (Fin (2 * cksParamM κ_A ε_inv + 2) × (Fin 2 × γ))) :
    IsApproxBlockEncoding
      (e.symm ((0 : Fin 2), ((0 : Fin (2 * cksParamM κ_A ε_inv + 2)), ((0 : Fin 2), a))))
      (ε_inv / 2)
      ((scaleBlockEncoding 2
        (pseudoinvBlockEncoding a (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv) U_A)).reindex
          (e.symm.prodCongr (Equiv.refl σ)) (e.symm.prodCongr (Equiv.refl σ)))
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (((cksNorm (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv) : ℝ) : ℂ)⁻¹ •
          hermPseudoinv hA)) := by
  have hraw := isApproxBlockEncoding_pseudoinv hκA hεi0 hεi1 hUA hA hAn hspec hεd_inv
  have hsc := hraw.scale (p := 2) (by norm_num)
  refine
    { unitary := reindex_mem_unitaryGroup _ hsc.unitary
      error_nonneg := hsc.error_nonneg
      norm_sub_le := ?_ }
  have htl : topLeftBlock
      (e.symm ((0 : Fin 2), ((0 : Fin (2 * cksParamM κ_A ε_inv + 2)), ((0 : Fin 2), a))))
      ((scaleBlockEncoding 2
        (pseudoinvBlockEncoding a (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv) U_A)).reindex
          (e.symm.prodCongr (Equiv.refl σ)) (e.symm.prodCongr (Equiv.refl σ))) =
      topLeftBlock ((0 : Fin 2), ((0 : Fin (2 * cksParamM κ_A ε_inv + 2)), ((0 : Fin 2), a)))
        (scaleBlockEncoding 2
          (pseudoinvBlockEncoding a (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv) U_A)) := by
    ext f g
    simp [topLeftBlock_apply]
  rw [htl]
  exact hsc.norm_sub_le

/-- **Theorem 2.1 Part 2 (End-to-End Balanced `p = q` Quantum Algorithm,
`main.tex:208-214, 523-578`)**:
Starting from ANY `ε₀`-approximate unitary block encoding `U₄` of Eq. (3.1)
(`geodesicFourthPowerMatrix W α_s`), composing:
1. Repaired Lemma 3.3 (`geodesicDistBlockEncoding`, `2 * posPowerM κ₄ ε_d` calls to `U₄`/`U₄ᴴ`),
2. Section 3.2 block encoding (`projectedSumBlockEncoding`, `p` calls to `U_d` + 1 Lemma 3.5 call),
3. Lemma B.5 CKS pseudoinversion + Lemma B.4 scaling (`balancedInvBlockEncoding`, `2 * m_inv + 1`
   calls to `U_A`/`U_Aᴴ`, unconditionally a contraction of norm `≤ 1` via
   `kappa_le_two_mul_cksNorm`),
4. Lemma 3.6 power method (`powBlockEncoding` + `powerMethod_approx_error`, `2 * k_pm + 1` calls),

yields an explicit unitary circuit `U_inv = balancedInvBlockEncoding ...` block-encoding
`B = (2 L)⁻¹ • (projectedSumMatrix)⁺` (largest eigenvalue `μ_max = (p! β) / (2 L W₁(x, y)) ≤ 1`)
such that Hadamard-test estimates `r_odd, r_even` of the actual power circuits
`powBlockEncoding U_inv (2 * k_pm + 1)` and `powBlockEncoding U_inv (2 * k_pm)` recover `μ_max`
with explicit non-asymptotic dependencies on `κ₄, p, p!, κ_A, Δ_inv, γ, ε_inv, δ_meas`. -/
theorem balanced_quantum_wasserstein_end_to_end {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    {x y : V} {p : ℕ} [NeZero p]
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x)
    {a₀ : α} {α_s κ₄ ε_d ε_inv ε₀ Δ_inv γ δ_meas r_odd r_even : ℝ}
    (hα : 0 < α_s) (hκ₄ : 1 ≤ κ₄)
    (hεd0 : 0 < ε_d) (hεd1 : ε_d ≤ 1) (hεi0 : 0 < ε_inv) (hεi1 : ε_inv ≤ 1)
    (hbound_hi : ∀ u v : V, vertexDist W.graph W.weight u v ^ 4 ≤ α_s)
    (hbound_lo : ∀ u v : V, u ≠ v → κ₄⁻¹ ≤ vertexDist W.graph W.weight u v ^ 4 / α_s)
    (hWpos : 0 < edgeEarthMoverDist W x y)
    {U₄ : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hU₄ : IsApproxBlockEncoding a₀ ε₀ U₄ (geodesicFourthPowerMatrix W α_s))
    (hε₀ : 6 * (posPowerM κ₄ ε_d : ℝ) * Real.sqrt ε₀ ≤ ε_d / 2)
    (hεd_inv :
      let κ_A := (Nat.factorial p : ℝ) * (2 * α_s ^ (1 / 4 : ℝ)) / edgeEarthMoverDist W x y
      3 * ((2 * cksParamM κ_A ε_inv + 1 : ℕ) : ℝ) * Real.sqrt ε_d ≤ ε_inv / 2)
    (hΔ : 0 ≤ Δ_inv)
    (hgap :
      let β := 2 * α_s ^ (1 / 4 : ℝ)
      let κ_A := (Nat.factorial p : ℝ) * β / edgeEarthMoverDist W x y
      let L := cksNorm (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv)
      ∀ f : Fin p → Fin p,
        let val := if projectedSumDiag W eX eY β f = 0 then 0
          else (2 * L * projectedSumDiag W eX eY β f)⁻¹
        val = κ_A / (2 * L) ∨ val ≤ κ_A / (2 * L) - Δ_inv)
    {ψ₀ : EuclideanSpace ℂ (Fin p → Fin p)} (hψ₀ : ‖ψ₀‖ = 1) (hγ : 0 < γ)
    (hoverlap :
      let β := 2 * α_s ^ (1 / 4 : ℝ)
      let lamMin := edgeEarthMoverDist W x y / ((Nat.factorial p : ℝ) * β)
      γ ^ 2 ≤ ∑ f ∈ Finset.univ.filter (fun f ↦ projectedSumDiag W eX eY β f = lamMin),
        ‖ψ₀.ofLp f‖ ^ 2)
    (k_pm : ℕ) (hδm_nn : 0 ≤ δ_meas)
    (hr_odd :
      let κ_A := (Nat.factorial p : ℝ) * (2 * α_s ^ (1 / 4 : ℝ)) / edgeEarthMoverDist W x y
      let a_inv := balancedInvAncZero a₀ x y κ₄ ε_d κ_A ε_inv
      let U_inv := balancedInvBlockEncoding a₀ κ₄ ε_d κ_A ε_inv eX eY U₄
      |r_odd - Complex.re (inner ℂ (tensorState (ket (powAncZero a_inv (2 * k_pm + 1))) ψ₀)
          (matCLM (powBlockEncoding U_inv (2 * k_pm + 1))
            (tensorState (ket (powAncZero a_inv (2 * k_pm + 1))) ψ₀)))| ≤ δ_meas)
    (hr_even :
      let κ_A := (Nat.factorial p : ℝ) * (2 * α_s ^ (1 / 4 : ℝ)) / edgeEarthMoverDist W x y
      let a_inv := balancedInvAncZero a₀ x y κ₄ ε_d κ_A ε_inv
      let U_inv := balancedInvBlockEncoding a₀ κ₄ ε_d κ_A ε_inv eX eY U₄
      |r_even - Complex.re (inner ℂ (tensorState (ket (powAncZero a_inv (2 * k_pm))) ψ₀)
          (matCLM (powBlockEncoding U_inv (2 * k_pm))
            (tensorState (ket (powAncZero a_inv (2 * k_pm))) ψ₀)))| ≤ δ_meas)
    (hδ_half :
      let β := 2 * α_s ^ (1 / 4 : ℝ)
      let κ_A := (Nat.factorial p : ℝ) * β / edgeEarthMoverDist W x y
      let L := cksNorm (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv)
      ((2 * k_pm + 1 : ℕ) : ℝ) * (ε_inv / 2) + δ_meas ≤
        γ ^ 2 * (κ_A / (2 * L)) ^ (2 * k_pm) / 2) :
    let β := 2 * α_s ^ (1 / 4 : ℝ)
    let κ_A := (Nat.factorial p : ℝ) * β / edgeEarthMoverDist W x y
    let L := cksNorm (cksParamB κ_A ε_inv) (cksParamM κ_A ε_inv)
    let B : Matrix (Fin p → Fin p) (Fin p → Fin p) ℂ :=
      Matrix.diagonal fun f ↦
        ((if projectedSumDiag W eX eY β f = 0 then 0
          else (2 * L * projectedSumDiag W eX eY β f)⁻¹ : ℝ) : ℂ)
    let a_inv := balancedInvAncZero a₀ x y κ₄ ε_d κ_A ε_inv
    let U_inv := balancedInvBlockEncoding a₀ κ₄ ε_d κ_A ε_inv eX eY U₄
    let δ_tot := ((2 * k_pm + 1 : ℕ) : ℝ) * (ε_inv / 2) + δ_meas
    IsApproxBlockEncoding a_inv (ε_inv / 2) U_inv B ∧
    |r_odd / r_even - (Nat.factorial p : ℝ) * β / (2 * L * edgeEarthMoverDist W x y)| ≤
      γ⁻¹ ^ 2 * Real.exp (-2 * (k_pm : ℝ) * Δ_inv) +
        4 * δ_tot / (γ ^ 2 * (κ_A / (2 * L)) ^ (2 * k_pm)) := by
  intro β κ_A L B a_inv U_inv δ_tot
  have hβ : 0 < β := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hdbnd : ∀ i j : Fin p, vertexDist W.graph W.weight (eX i).1 (eY j).1 ≤ β := by
    intro i j
    have h4 := hbound_hi (eX i).1 (eY j).1
    have hdnn : 0 ≤ vertexDist W.graph W.weight (eX i).1 (eY j).1 :=
      vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) _ _
    have h1 : vertexDist W.graph W.weight (eX i).1 (eY j).1 ≤ α_s ^ (1 / 4 : ℝ) := by
      have hpow : (vertexDist W.graph W.weight (eX i).1 (eY j).1 ^ 4) ^ (1 / 4 : ℝ) ≤
          α_s ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (pow_nonneg hdnn 4) h4 (by norm_num)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hdnn] at hpow
      norm_num at hpow; exact hpow
    dsimp [β]; linarith [Real.rpow_nonneg hα.le (1 / 4 : ℝ)]
  obtain ⟨hA, hAn, hlam_pos, hlam_le, hdiag_prop, _, heig_prop, hpinv⟩ :=
    projectedSum_spectral_identity W eX eY hβ hdbnd hWpos
  have hκA_ge1 : 1 ≤ κ_A := by
    have hinv : κ_A = (edgeEarthMoverDist W x y / ((Nat.factorial p : ℝ) * β))⁻¹ := by
      simp only [κ_A, inv_div]
    rw [hinv]; exact (one_le_inv₀ hlam_pos).mpr hlam_le
  have hκA_inv : κ_A⁻¹ = edgeEarthMoverDist W x y / ((Nat.factorial p : ℝ) * β) := by
    simp only [κ_A, inv_div]
  have hL_pos : 0 < L :=
    lt_of_lt_of_le zero_lt_one (cksNorm_bounds (one_le_cksParamB κ_A ε_inv) _).1
  have hκA_le_2L : κ_A / (2 * L) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact kappa_le_two_mul_cksNorm hκA_ge1 hεi0 hεi1
  have hUd := isApproxBlockEncoding_geodesicDist W hα hκ₄ hεd0 hεd1 hbound_hi hbound_lo hU₄ hε₀
  have hUA := isApproxBlockEncoding_projectedSum W eX eY hUd
  have hspec_A : ∀ k, hA.eigenvalues k = 0 ∨ κ_A⁻¹ ≤ |hA.eigenvalues k| := by
    intro k
    rcases heig_prop k with h0 | ⟨hlo, _⟩
    · exact Or.inl h0
    · right; rw [hκA_inv, abs_of_nonneg (hlam_pos.le.trans hlo)]; exact hlo
  have hUinv_sc : IsApproxBlockEncoding a_inv (ε_inv / 2) U_inv
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (((L : ℝ) : ℂ)⁻¹ • hermPseudoinv hA)) :=
    isApproxBlockEncoding_scale2_pseudoinv hκA_ge1 hεi0 hεi1 hUA hA hAn hspec_A hεd_inv
      (balancedInvAncEquiv α V p (posPowerM κ₄ ε_d) (cksParamM κ_A ε_inv))
  have hB_eq : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (((L : ℝ) : ℂ)⁻¹ • hermPseudoinv hA) = B := by
    rw [hpinv, smul_smul]
    ext f g
    by_cases hfg : f = g
    · subst hfg
      simp only [B, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      by_cases h0 : projectedSumDiag W eX eY β f = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        push_cast; rw [mul_inv, mul_inv]
    · simp [B, hfg]
  rw [hB_eq] at hUinv_sc
  refine ⟨hUinv_sc, ?_⟩
  let gB : (Fin p → Fin p) → ℝ := fun f ↦
    if projectedSumDiag W eX eY β f = 0 then 0 else (2 * L * projectedSumDiag W eX eY β f)⁻¹
  have hB_herm : B.IsHermitian := by
    rw [show B = Matrix.diagonal fun f ↦ (gB f : ℂ) from rfl, Matrix.IsHermitian,
      Matrix.diagonal_conjTranspose]
    congr 1; ext f; simp
  have hB_nn : ∀ k, 0 ≤ hB_herm.eigenvalues k := by
    intro k
    obtain ⟨f, hf⟩ := eigenvalues_diagonal_mem gB hB_herm k
    rw [hf]
    dsimp [gB]
    split_ifs with h0
    · exact le_rfl
    · rcases hdiag_prop f with h0' | ⟨hlo, _⟩
      · exact absurd h0' h0
      · exact inv_nonneg.mpr (mul_nonneg (by positivity) (hlam_pos.le.trans hlo))
  have hB_max : ∀ k, hB_herm.eigenvalues k ≤ κ_A / (2 * L) := by
    intro k
    obtain ⟨f, hf⟩ := eigenvalues_diagonal_mem gB hB_herm k
    rw [hf]
    dsimp [gB]
    split_ifs with h0
    · exact div_nonneg (lt_of_lt_of_le zero_lt_one hκA_ge1).le (by positivity)
    · rcases hdiag_prop f with h0' | ⟨hlo, _⟩
      · exact absurd h0' h0
      · rw [mul_inv, ← div_eq_inv_mul, div_le_div_iff_of_pos_right (by positivity),
          inv_le_comm₀ (lt_of_lt_of_le hlam_pos hlo) (lt_of_lt_of_le zero_lt_one hκA_ge1), hκA_inv]
        exact hlo
  have hB_norm : ‖B‖ ≤ 1 := by
    rw [show B = Matrix.diagonal fun f ↦ (gB f : ℂ) from rfl, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro f
    simp only [Complex.norm_real, Real.norm_eq_abs, gB]
    split_ifs with h0
    · simp
    · rcases hdiag_prop f with h0' | ⟨hlo, _⟩
      · exact absurd h0' h0
      · have hpos : 0 < 2 * L * projectedSumDiag W eX eY β f :=
          mul_pos (by positivity) (lt_of_lt_of_le hlam_pos hlo)
        rw [abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        have hle : (2 * L * projectedSumDiag W eX eY β f)⁻¹ ≤ κ_A / (2 * L) := by
          rw [mul_inv, ← div_eq_inv_mul, div_le_div_iff_of_pos_right (by positivity),
            inv_le_comm₀ (lt_of_lt_of_le hlam_pos hlo) (lt_of_lt_of_le zero_lt_one hκA_ge1),
            hκA_inv]
          exact hlo
        exact hle.trans hκA_le_2L
  have hB_gap : ∀ k,
      hB_herm.eigenvalues k = κ_A / (2 * L) ∨ hB_herm.eigenvalues k ≤ κ_A / (2 * L) - Δ_inv := by
    intro k
    obtain ⟨f, hf⟩ := eigenvalues_diagonal_mem gB hB_herm k
    rw [hf]
    exact hgap f
  have hoverlap_B : γ ^ 2 ≤
      ∑ k ∈ Finset.univ.filter (fun k ↦ hB_herm.eigenvalues k = κ_A / (2 * L)),
        ‖inner ℂ (hB_herm.eigenvectorBasis k) ψ₀‖ ^ 2 := by
    rw [sum_eigenbasis_weight_diagonal gB hB_herm (κ_A / (2 * L)) ψ₀]
    refine hoverlap.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _)
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hne : projectedSumDiag W eX eY β f ≠ 0 := by rw [hf.2]; exact hlam_pos.ne'
    dsimp [gB]
    simp only [hne, ↓reduceIte]
    rw [hf.2]
    dsimp [κ_A]
    field_simp [hL_pos.ne', hWpos.ne', hfac_pos.ne', hβ.ne']
    ring
  have hUpow_odd := hUinv_sc.pow hB_norm (2 * k_pm + 1)
  have hUpow_even := hUinv_sc.pow hB_norm (2 * k_pm)
  have hov_odd := approxBlockEncoding_overlap_error hUpow_odd ψ₀ ψ₀
  rw [hψ₀, mul_one, mul_one] at hov_odd
  have hov_even := approxBlockEncoding_overlap_error hUpow_even ψ₀ ψ₀
  rw [hψ₀, mul_one, mul_one] at hov_even
  have hr_odd_B : |r_odd - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm + 1)) ψ₀))| ≤ δ_tot := by
    set c_odd := Complex.re (inner ℂ (tensorState (ket (powAncZero a_inv (2 * k_pm + 1))) ψ₀)
      (matCLM (powBlockEncoding U_inv (2 * k_pm + 1))
        (tensorState (ket (powAncZero a_inv (2 * k_pm + 1))) ψ₀)))
    have hre : |c_odd - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm + 1)) ψ₀))| ≤
        ((2 * k_pm + 1 : ℕ) : ℝ) * (ε_inv / 2) := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hov_odd
    calc |r_odd - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm + 1)) ψ₀))|
        = |(r_odd - c_odd) +
            (c_odd - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm + 1)) ψ₀)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ |r_odd - c_odd| +
            |c_odd - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm + 1)) ψ₀))| := abs_add_le _ _
      _ ≤ δ_meas + ((2 * k_pm + 1 : ℕ) : ℝ) * (ε_inv / 2) := add_le_add hr_odd hre
      _ = δ_tot := add_comm _ _
  have hr_even_B : |r_even - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm)) ψ₀))| ≤ δ_tot := by
    set c_even := Complex.re (inner ℂ (tensorState (ket (powAncZero a_inv (2 * k_pm))) ψ₀)
      (matCLM (powBlockEncoding U_inv (2 * k_pm))
        (tensorState (ket (powAncZero a_inv (2 * k_pm))) ψ₀)))
    have hre : |c_even - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm)) ψ₀))| ≤
        ((2 * k_pm : ℕ) : ℝ) * (ε_inv / 2) := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hov_even
    have hmono : ((2 * k_pm : ℕ) : ℝ) * (ε_inv / 2) ≤ ((2 * k_pm + 1 : ℕ) : ℝ) * (ε_inv / 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact_mod_cast Nat.le_succ (2 * k_pm)
    calc |r_even - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm)) ψ₀))|
        = |(r_even - c_even) +
            (c_even - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm)) ψ₀)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ |r_even - c_even| +
            |c_even - Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm)) ψ₀))| := abs_add_le _ _
      _ ≤ δ_meas + ((2 * k_pm : ℕ) : ℝ) * (ε_inv / 2) := add_le_add hr_even hre
      _ ≤ δ_meas + ((2 * k_pm + 1 : ℕ) : ℝ) * (ε_inv / 2) := by linarith
      _ = δ_tot := add_comm _ _
  have hpe_lb : γ ^ 2 * (κ_A / (2 * L)) ^ (2 * k_pm) ≤
      Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm)) ψ₀)) :=
    (powerMethod_rayleigh_error hB_herm hB_nn
      (div_pos (lt_of_lt_of_le zero_lt_one hκA_ge1) (by positivity)) hκA_le_2L hΔ hB_max hB_gap
      hψ₀ hγ hoverlap_B k_pm).1
  have hδ_tot_nn : 0 ≤ δ_tot := by positivity
  have hδ_half' : δ_tot ≤ Complex.re (inner ℂ ψ₀ (matCLM (B ^ (2 * k_pm)) ψ₀)) / 2 :=
    hδ_half.trans (div_le_div_of_nonneg_right hpe_lb (by norm_num))
  have hpm := powerMethod_approx_error hB_herm hB_nn
    (div_pos (lt_of_lt_of_le zero_lt_one hκA_ge1) (by positivity)) hκA_le_2L hΔ hB_max hB_gap
    hψ₀ hγ hoverlap_B k_pm hδ_tot_nn hr_odd_B hr_even_B hδ_half'
  have heq_target : κ_A / (2 * L) =
      (Nat.factorial p : ℝ) * β / (2 * L * edgeEarthMoverDist W x y) := by
    simp only [κ_A]; rw [div_div, mul_comm (edgeEarthMoverDist W x y) (2 * L)]
  rw [← heq_target]
  exact hpm

/-- **Inversion of Rayleigh quotient to `W₁(x, y)` (`main.tex:540-542`)**:
If `μ_hat` approximates `μ_max = (p! β) / (2 L W₁)` to additive error `η ≤ μ_max / 2`, then
`W_hat = (p! β) / (2 L μ_hat)` approximates `W₁` to error `(4 L W₁^2 / (p! β)) * η`. -/
theorem balanced_quantum_wasserstein_inversion_error {p : ℕ} {β L W₁ μ_hat η : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (hW₁ : 0 < W₁)
    (hμ : |μ_hat - (Nat.factorial p : ℝ) * β / (2 * L * W₁)| ≤ η)
    (hsmall : η ≤ (Nat.factorial p : ℝ) * β / (2 * L * W₁) / 2) :
    |(Nat.factorial p : ℝ) * β / (2 * L * μ_hat) - W₁| ≤
      4 * L * W₁ ^ 2 / ((Nat.factorial p : ℝ) * β) * η := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  set μ_max := (Nat.factorial p : ℝ) * β / (2 * L * W₁)
  have hμmax_pos : 0 < μ_max := by positivity
  have hμhat_lb : μ_max / 2 ≤ μ_hat := by linarith [(abs_le.mp hμ).1]
  have hμhat_pos : 0 < μ_hat := by linarith
  have hdiff : (Nat.factorial p : ℝ) * β / (2 * L * μ_hat) - W₁ =
      W₁ * (μ_max - μ_hat) / μ_hat := by
    simp only [μ_max]
    field_simp [hL.ne', hW₁.ne', hμhat_pos.ne']
  rw [hdiff, abs_div, abs_mul, abs_of_pos hW₁, abs_of_pos hμhat_pos, abs_sub_comm]
  calc W₁ * |μ_hat - μ_max| / μ_hat
      ≤ W₁ * η / (μ_max / 2) :=
        div_le_div₀ (mul_nonneg hW₁.le ((abs_nonneg _).trans hμ))
          (mul_le_mul_of_nonneg_left hμ hW₁.le) (by positivity) hμhat_lb
    _ = 4 * L * W₁ ^ 2 / ((Nat.factorial p : ℝ) * β) * η := by
        simp only [μ_max]; field_simp [hfac_pos.ne', hβ.ne', hL.ne', hW₁.ne']; ring

/-- **Balanced Quantum Ollivier–Ricci Curvature Estimate (`main.tex:208, 540`)**:
Combining an `ε_W`-accurate estimate `W_hat` of `edgeEarthMoverDist W x y` with an
`ε_d`-accurate estimate `d_hat` of `vertexDist W.graph W.weight x y` (`ε_d ≤ d_G(x,y) / 2`),
`1 - W_hat / d_hat` estimates `ollivierRicci W x y` to additive error
`2 (W₁ ε_d + d_G(x,y) ε_W) / d_G(x,y)^2`. -/
theorem balanced_quantum_orc_estimate {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] {x y : V} (hxy : W.graph.Adj x y)
    {W_hat d_hat ε_W ε_d : ℝ}
    (hW_err : |W_hat - edgeEarthMoverDist W x y| ≤ ε_W)
    (hd_err : |d_hat - vertexDist W.graph W.weight x y| ≤ ε_d)
    (hW_nn : 0 ≤ edgeEarthMoverDist W x y)
    (hsmall : ε_d ≤ vertexDist W.graph W.weight x y / 2) :
    |(1 - W_hat / d_hat) - ollivierRicci W x y| ≤
      2 * (edgeEarthMoverDist W x y * ε_d + vertexDist W.graph W.weight x y * ε_W) /
        vertexDist W.graph W.weight x y ^ 2 := by
  set d := vertexDist W.graph W.weight x y
  set W₁ := edgeEarthMoverDist W x y
  have hd_pos : 0 < d :=
    vertexDist_pos_of_ne (fun _ _ h ↦ W.weight_pos h) (W.connected x y) hxy.ne
  have hdhat_lb : d / 2 ≤ d_hat := by linarith [(abs_le.mp hd_err).1]
  have hdhat_pos : 0 < d_hat := by linarith
  have hdiff : (1 - W_hat / d_hat) - ollivierRicci W x y =
      (W₁ * (d_hat - d) - d * (W_hat - W₁)) / (d * d_hat) := by
    rw [ollivierRicci_eq_one_sub_div]
    change (1 - W_hat / d_hat) - (1 - W₁ / d) = _
    field_simp [hd_pos.ne', hdhat_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hd_pos hdhat_pos)]
  have hnum : |W₁ * (d_hat - d) - d * (W_hat - W₁)| ≤ W₁ * ε_d + d * ε_W := by
    calc |W₁ * (d_hat - d) - d * (W_hat - W₁)|
        ≤ |W₁ * (d_hat - d)| + |d * (W_hat - W₁)| := abs_sub _ _
      _ = W₁ * |d_hat - d| + d * |W_hat - W₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hW_nn, abs_of_pos hd_pos]
      _ ≤ W₁ * ε_d + d * ε_W :=
          add_le_add (mul_le_mul_of_nonneg_left hd_err hW_nn)
            (mul_le_mul_of_nonneg_left hW_err hd_pos.le)
  have hden : d * (d / 2) ≤ d * d_hat := mul_le_mul_of_nonneg_left hdhat_lb hd_pos.le
  have hεW : 0 ≤ ε_W := (abs_nonneg _).trans hW_err
  have hεd : 0 ≤ ε_d := (abs_nonneg _).trans hd_err
  calc |W₁ * (d_hat - d) - d * (W_hat - W₁)| / (d * d_hat)
      ≤ (W₁ * ε_d + d * ε_W) / (d * (d / 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 2 * (W₁ * ε_d + d * ε_W) / d ^ 2 := by field_simp [hd_pos.ne']

end Papers.arxiv_2512_09822
