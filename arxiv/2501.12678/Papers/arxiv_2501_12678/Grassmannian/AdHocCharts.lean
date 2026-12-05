module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2501_12678.Grassmannian.Projection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Grassmannian Ad Hoc Charts, Matrix Resolvent Identities, Unitary Action, and Transition Maps

This module formalizes §4.1.2 (`sec:ad_hoc`, `eqn:qa_action`, `clm:Q_A`, `eqn:qa_action_general`,
`eqn:grass_transition_map`), Algorithm 2 (`alg:qa_from_a`), Algorithm 5 (`alg:grass_trans_map`),
and Appendix F.2 Lemmas F.1–F.4 of Robinett, Orecchia, and Riesenfeld (`arXiv:2501.12678v1`):

1. **Resolvent & Square-Root Intertwining Identities (Lemmas F.1–F.4)**:
   - **Lemma F.1** (`lem:Q_A_lem_2`, `ex_supplement.tex` line 739): equality form
     `inv_one_add_transpose_mul_self_mul_transpose`, subtraction form
     `inv_one_add_transpose_mul_self_mul_transpose_sub`, and transposed form
     `mul_inv_one_add_transpose_mul_self`.
   - **Lemma F.2** (`lem:Q_A_lem_1`, `ex_supplement.tex` line 753):
     `inv_one_add_transpose_mul_self_add`.
   - **Lemma F.3** (`lem:Q_A_lem_3`, `ex_supplement.tex` line 768):
     `mul_inv_one_add_transpose_mul_self_add`.
   - **Lemma F.4** (`len:A_commutes_with_root`, `ex_supplement.tex` line 777): both root forms
     `mul_sqrt_one_add_transpose_mul_self` ($A\sqrt{I_k + A^\top A} = \sqrt{I_m + A A^\top} A$)
     and `transpose_mul_sqrt_one_add_self_mul_transpose`
     ($A^\top\sqrt{I_m + A A^\top} = \sqrt{I_k + A^\top A} A^\top$), together with inverse-root
     forms `mul_sqrt_inv_one_add_transpose_mul_self` and
     `transpose_mul_sqrt_inv_one_add_self_mul_transpose`, proved unconditionally via algebraic
     resolvent multiplication and `Commute.cfcₙ_nnreal` without assuming $\|A\|_2 < 1$.
   - **Neumann-series divergence witness** (`neumann_series_not_summable_of_entry_two`): explicit
     counterexample $A = (2) \in \mathbb{R}^{1\times 1}$ showing the Neumann/binomial series in
     `ex_supplement.tex` lines 745–751 and 784–792 diverge whenever $\|A\|_2 \ge 1$.
2. **Ad Hoc Chart Centering `orthMatrixQA` (Claim 2, Algorithm 2) and Unitary Bridge**:
   `orthMatrixQA`, `orthMatrixQA_mul_transpose`, `transpose_mul_orthMatrixQA`,
   `orthMatrixQA_action_center₀`, `orthMatrixQA_action_center`, the direct counterexample
   `qa_action_general_printed_ne` for literal Eq. (4.3), the unitary group lift
   `orthMatrixQAUnitary`, and the action bridge `mapLinearIsometryEquiv_orthMatrixQAUnitary_graph`.
3. **Grassmann Atlas-Graph Transition Map and Algorithm 5**:
   `grassmannTransitionSpan`, `grassmannTransitionMap`, `grassmannTransitionMap_spec`, the
   Algorithm 5 step invariant `alg5TransitionFrame_spec`, and the stale-$P$ counterexample
   `alg5TransitionFrame_stale_perm_ne`.

## Main declarations

* `Papers.«arxiv-2501.12678».inv_one_add_transpose_mul_self_mul_transpose`,
  `Papers.«arxiv-2501.12678».inv_one_add_transpose_mul_self_add`,
  `Papers.«arxiv-2501.12678».mul_inv_one_add_transpose_mul_self_add`,
  `Papers.«arxiv-2501.12678».mul_sqrt_one_add_transpose_mul_self`,
  `Papers.«arxiv-2501.12678».mul_sqrt_inv_one_add_transpose_mul_self`,
  `Papers.«arxiv-2501.12678».neumann_series_not_summable_of_entry_two`: Unconditional resolvent
  and square-root intertwining laws (Lemmas F.1–F.4) together with the Neumann/binomial series
  divergence witness at $A = (2)$.
* `Papers.«arxiv-2501.12678».orthMatrixQA`,
  `Papers.«arxiv-2501.12678».orthMatrixQA_mul_transpose`,
  `Papers.«arxiv-2501.12678».transpose_mul_orthMatrixQA`,
  `Papers.«arxiv-2501.12678».orthMatrixQA_action_center₀`,
  `Papers.«arxiv-2501.12678».orthMatrixQA_action_center`,
  `Papers.«arxiv-2501.12678».qa_action_general_printed_ne`,
  `Papers.«arxiv-2501.12678».orthMatrixQAUnitary`,
  `Papers.«arxiv-2501.12678».mapLinearIsometryEquiv_orthMatrixQAUnitary_graph`: Ad hoc orthogonal
  matrix $Q_A$ (Claim 2, Alg. 2), permutation-conjugated chart centering, Eq. (4.3)
  counterexample, and `TauCeti.finiteGrassmannian` unitary bridge.
* `Papers.«arxiv-2501.12678».grassmannTransitionSpan`,
  `Papers.«arxiv-2501.12678».grassmannTransitionMap`,
  `Papers.«arxiv-2501.12678».grassmannTransitionMap_spec`,
  `Papers.«arxiv-2501.12678».alg5TransitionFrame`,
  `Papers.«arxiv-2501.12678».alg5TransitionFrame_spec`,
  `Papers.«arxiv-2501.12678».alg5TransitionFrame_stale_perm_ne`: Grassmann transition map,
  Algorithm 5 step invariant, and stale-permutation counterexample.

## Source correspondence

* §4.1.2 (`sec:ad_hoc`, `eqn:qa_action`, `clm:Q_A`, `eqn:qa_action_general`,
  `eqn:grass_transition_map`, `ex_article.tex` lines 333–384): `orthMatrixQA`,
  `orthMatrixQA_mul_transpose`, `transpose_mul_orthMatrixQA`, `orthMatrixQA_action_center₀`,
  `orthMatrixQA_action_center`, `qa_action_general_printed_ne`, `orthMatrixQAUnitary`,
  `mapLinearIsometryEquiv_orthMatrixQAUnitary_graph`, `grassmannTransitionSpan`,
  `grassmannTransitionMap`, `grassmannTransitionMap_spec`.
* App. F.2 (`prf:Q_A`, `lem:Q_A_lem_2`, `lem:Q_A_lem_1`, `lem:Q_A_lem_3`,
  `len:A_commutes_with_root`, `ex_supplement.tex` lines 698–796):
  `inv_one_add_transpose_mul_self_mul_transpose`, `inv_one_add_transpose_mul_self_add`,
  `mul_inv_one_add_transpose_mul_self_add`, `mul_sqrt_one_add_transpose_mul_self`,
  `transpose_mul_sqrt_one_add_self_mul_transpose`, `mul_sqrt_inv_one_add_transpose_mul_self`,
  `transpose_mul_sqrt_inv_one_add_self_mul_transpose`,
  `neumann_series_not_summable_of_entry_two`.
* Alg. 2 (`alg:qa_from_a`, `ex_supplement.tex` lines 218–229) and Alg. 5 (`alg:grass_trans_map`,
  `ex_supplement.tex` lines 107–124): `orthMatrixQA`, `alg5TransitionFrame`,
  `alg5TransitionFrame_spec`, `alg5TransitionFrame_stale_perm_ne`.

## Formalization Notes

* Eq. (4.3) (`\label{eqn:qa_action_general}`, `ex_article.tex` line 361, `arXiv:2501.12678v1`):
  the printed formula
  $\varphi_\pi^{-1}(A) = Q_A P_\pi \mathrm{diag}(I_k, 0_{n-k}) P_\pi^\top Q_A^\top$
  applies $Q_A$ outside $P_\pi$ rather than conjugating $Q_A$ by $P_\pi$; at $k = m = 1$,
  $A = (1)$, and $\pi = \mathrm{swap}$, the printed expression has `(Sum.inl 0, Sum.inr 0)` entry
  $-1/2$ whereas $\varphi_\pi^{-1}(A)$ has entry $1/2$ (`qa_action_general_printed_ne`).
  Conjugating $Q_A$ by $P_\pi$ as in Algorithm 5 line 117 restores the exact identity
  `(P_π Q_A P_πᵀ) (ehresmannCenter π) (P_π Q_A P_πᵀ)ᵀ = ehresmannChartInv π A`
  (`orthMatrixQA_action_center`).
* Proof-method caveat in Appendix F.2 (`ex_supplement.tex` lines 745–751 and 784–792,
  `arXiv:2501.12678v1`): Lemmas F.1 and F.4 are invoked for general
  $A \in \mathbb{R}^{(n-k)\times k}$ via Neumann/binomial series in $A^\top A$ and $A A^\top$,
  which diverge for $\|A\|_2 \ge 1$ (`neumann_series_not_summable_of_entry_two`); the statements
  themselves hold unconditionally for all $A$ by algebraic resolvent and functional-calculus
  proofs.
* Algorithm 5 (`alg:grass_trans_map`, `ex_supplement.tex` lines 112–117, `arXiv:2501.12678v1`):
  after updating indices $i_1, \ldots, i_k \gets \mathrm{ATLAS\_identify\_chart}(Y)$, the update
  $Q_A \gets P \tilde{Q}_A P^\top$ requires recomputing $P$ from the updated indices
  (`alg5TransitionFrame`, `alg5TransitionFrame_spec`); keeping the stale permutation $P_{\pi_1}$
  fails to recenter to `ehresmannCenter π₂` (`alg5TransitionFrame_stale_perm_ne`).
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2501_12678

/-! ### 1. Resolvent Identities, Operator Square-Root Intertwining, and Neumann Caveat -/

/-- Intertwining polynomial identity $(I_k + A^\top A) A^\top = A^\top (I_m + A A^\top)$. -/
private lemma one_add_transpose_mul_self_mul_transpose {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix m k ℝ) :
    (1 + Aᵀ * A) * Aᵀ = Aᵀ * (1 + A * Aᵀ) := by
  simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

/-- **Lemma F.1** (`\label{lem:Q_A_lem_2}`, `ex_supplement.tex` line 739), equality form:
$(I_k + A^\top A)^{-1} A^\top = A^\top (I_m + A A^\top)^{-1}$ for all
$A \in \mathbb{R}^{m \times k}$. -/
lemma inv_one_add_transpose_mul_self_mul_transpose {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix m k ℝ) :
    (1 + Aᵀ * A)⁻¹ * Aᵀ = Aᵀ * (1 + A * Aᵀ)⁻¹ := by
  have hk := isUnit_det_one_add_transpose_mul_self A
  have hm := isUnit_det_one_add_self_mul_transpose A
  calc
    (1 + Aᵀ * A)⁻¹ * Aᵀ
      = (1 + Aᵀ * A)⁻¹ * Aᵀ * ((1 + A * Aᵀ) * (1 + A * Aᵀ)⁻¹) := by
      rw [mul_nonsing_inv _ hm, Matrix.mul_one]
    _ = (1 + Aᵀ * A)⁻¹ * ((1 + Aᵀ * A) * Aᵀ) * (1 + A * Aᵀ)⁻¹ := by
      rw [one_add_transpose_mul_self_mul_transpose]
      simp [Matrix.mul_assoc]
    _ = Aᵀ * (1 + A * Aᵀ)⁻¹ := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hk, Matrix.one_mul]

/-- **Lemma F.1** (`\label{lem:Q_A_lem_2}`, `ex_supplement.tex` line 739), subtraction form:
$(I_k + A^\top A)^{-1} A^\top - A^\top (I_m + A A^\top)^{-1} = 0$. -/
lemma inv_one_add_transpose_mul_self_mul_transpose_sub {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix m k ℝ) :
    (1 + Aᵀ * A)⁻¹ * Aᵀ - Aᵀ * (1 + A * Aᵀ)⁻¹ = 0 := by
  rw [inv_one_add_transpose_mul_self_mul_transpose, sub_self]

/-- Transposed form of Lemma F.1 (`ex_supplement.tex` line 711):
$A (I_k + A^\top A)^{-1} = (I_m + A A^\top)^{-1} A$. -/
lemma mul_inv_one_add_transpose_mul_self {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix m k ℝ) :
    A * (1 + Aᵀ * A)⁻¹ = (1 + A * Aᵀ)⁻¹ * A := by
  simpa using (inv_one_add_transpose_mul_self_mul_transpose Aᵀ).symm

/-- **Lemma F.2** (`\label{lem:Q_A_lem_1}`, `ex_supplement.tex` line 753):
$(I_k + A^\top A)^{-1} + A^\top (I_m + A A^\top)^{-1} A = I_k$. -/
lemma inv_one_add_transpose_mul_self_add {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix m k ℝ) :
    (1 + Aᵀ * A)⁻¹ + Aᵀ * (1 + A * Aᵀ)⁻¹ * A = 1 := by
  have hk := isUnit_det_one_add_transpose_mul_self A
  calc
    (1 + Aᵀ * A)⁻¹ + Aᵀ * (1 + A * Aᵀ)⁻¹ * A
      = (1 + Aᵀ * A)⁻¹ + (1 + Aᵀ * A)⁻¹ * (Aᵀ * A) := by
      rw [← inv_one_add_transpose_mul_self_mul_transpose, Matrix.mul_assoc]
    _ = (1 + Aᵀ * A)⁻¹ * (1 + Aᵀ * A) := by
      rw [Matrix.mul_add, Matrix.mul_one]
    _ = 1 := nonsing_inv_mul _ hk

/-- **Lemma F.3** (`\label{lem:Q_A_lem_3}`, `ex_supplement.tex` line 768):
$A (I_k + A^\top A)^{-1} A^\top + (I_m + A A^\top)^{-1} = I_m$. -/
lemma mul_inv_one_add_transpose_mul_self_add {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix m k ℝ) :
    A * (1 + Aᵀ * A)⁻¹ * Aᵀ + (1 + A * Aᵀ)⁻¹ = 1 := by
  rw [add_comm]
  simpa using inv_one_add_transpose_mul_self_add Aᵀ

/-- A block-diagonal matrix $\mathrm{diag}(M_1, M_2)$ formed from two positive semidefinite matrices
is positive semidefinite. -/
lemma posSemidef_fromBlocks_zero {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {M₁ : Matrix n₁ n₁ ℝ} {M₂ : Matrix n₂ n₂ ℝ}
    (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    (Matrix.fromBlocks M₁ 0 0 M₂).PosSemidef := by
  have := Fintype.ofFinite n₁
  have := Fintype.ofFinite n₂
  refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.fromBlocks h₁.1 (by simp) h₂.1)
    fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x]
  simp only [dotProduct_mulVec, star_trivial, vecMul_fromBlocks, vecMul_zero, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  have h1 := h₁.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h2 := h₂.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  simp only [dotProduct_mulVec, star_trivial] at h1 h2
  exact add_nonneg h1 h2

/-- The operator square root `CFC.sqrt` distributes across a positive semidefinite block-diagonal
matrix $\mathrm{diag}(M_1, M_2)$. -/
lemma sqrt_fromBlocks_zero {k m : ℕ}
    {M₁ : Matrix (Fin k) (Fin k) ℝ} {M₂ : Matrix (Fin m) (Fin m) ℝ}
    (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    CFC.sqrt (Matrix.fromBlocks M₁ 0 0 M₂) =
      Matrix.fromBlocks (CFC.sqrt M₁) 0 0 (CFC.sqrt M₂) := by
  have hM : 0 ≤ Matrix.fromBlocks M₁ 0 0 M₂ := (posSemidef_fromBlocks_zero h₁ h₂).nonneg
  have hS₁ : (CFC.sqrt M₁).PosSemidef := (CFC.sqrt_nonneg M₁).posSemidef
  have hS₂ : (CFC.sqrt M₂).PosSemidef := (CFC.sqrt_nonneg M₂).posSemidef
  have hS : 0 ≤ Matrix.fromBlocks (CFC.sqrt M₁) 0 0 (CFC.sqrt M₂) :=
    (posSemidef_fromBlocks_zero hS₁ hS₂).nonneg
  rw [CFC.sqrt_eq_iff _ _ hM hS]
  have hsq₁ : CFC.sqrt M₁ * CFC.sqrt M₁ = M₁ := CFC.sqrt_mul_sqrt_self M₁ h₁.nonneg
  have hsq₂ : CFC.sqrt M₂ * CFC.sqrt M₂ = M₂ := CFC.sqrt_mul_sqrt_self M₂ h₂.nonneg
  simp [fromBlocks_multiply, hsq₁, hsq₂]

/-- If a block-diagonal positive semidefinite matrix $\mathrm{diag}(M_1, M_2)$ intertwines $A$ and
$A^\top$, then its operator square roots also intertwine $A$ and $A^\top$. -/
lemma sqrt_intertwine_of_intertwine {k m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {M₁ : Matrix (Fin k) (Fin k) ℝ}
    {M₂ : Matrix (Fin m) (Fin m) ℝ}
    (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef)
    (hinter₁ : M₁ * Aᵀ = Aᵀ * M₂) (hinter₂ : M₂ * A = A * M₁) :
    CFC.sqrt M₁ * Aᵀ = Aᵀ * CFC.sqrt M₂ ∧ CFC.sqrt M₂ * A = A * CFC.sqrt M₁ := by
  let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ := Matrix.fromBlocks M₁ 0 0 M₂
  let J : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ := Matrix.fromBlocks 0 Aᵀ A 0
  have hcomm : Commute M J := by
    change M * J = J * M
    simp [M, J, fromBlocks_multiply, hinter₁, hinter₂]
  have hsqrt_comm : Commute (CFC.sqrt M) J := hcomm.cfcₙ_nnreal NNReal.sqrt
  have hsqrt_eq : CFC.sqrt M * J = J * CFC.sqrt M := hsqrt_comm
  rw [sqrt_fromBlocks_zero h₁ h₂] at hsqrt_eq
  simp only [J, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    at hsqrt_eq
  refine ⟨?_, ?_⟩
  · ext i j
    have := congr_fun (congr_fun hsqrt_eq (Sum.inl i)) (Sum.inr j)
    simpa using this
  · ext i j
    have := congr_fun (congr_fun hsqrt_eq (Sum.inr i)) (Sum.inl j)
    simpa using this

/-- **Lemma F.4** (`\label{len:A_commutes_with_root}`, `ex_supplement.tex` line 777), first
identity: $A \sqrt{I_k + A^\top A} = \sqrt{I_m + A A^\top} A$. -/
lemma mul_sqrt_one_add_transpose_mul_self {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    A * CFC.sqrt (1 + Aᵀ * A) = CFC.sqrt (1 + A * Aᵀ) * A := by
  have h := sqrt_intertwine_of_intertwine A
    (posDef_one_add_transpose_mul_self A).posSemidef
    (posDef_one_add_self_mul_transpose A).posSemidef
    (one_add_transpose_mul_self_mul_transpose A)
    (by simpa using (one_add_transpose_mul_self_mul_transpose Aᵀ))
  exact h.2.symm

/-- **Lemma F.4** (`\label{len:A_commutes_with_root}`, `ex_supplement.tex` line 777), second
identity: $A^\top \sqrt{I_m + A A^\top} = \sqrt{I_k + A^\top A} A^\top$. -/
lemma transpose_mul_sqrt_one_add_self_mul_transpose {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Aᵀ * CFC.sqrt (1 + A * Aᵀ) = CFC.sqrt (1 + Aᵀ * A) * Aᵀ := by
  have h := sqrt_intertwine_of_intertwine A
    (posDef_one_add_transpose_mul_self A).posSemidef
    (posDef_one_add_self_mul_transpose A).posSemidef
    (one_add_transpose_mul_self_mul_transpose A)
    (by simpa using (one_add_transpose_mul_self_mul_transpose Aᵀ))
  exact h.1.symm

/-- Inverse square-root intertwining law:
$A \sqrt{(I_k + A^\top A)^{-1}} = \sqrt{(I_m + A A^\top)^{-1}} A$. -/
lemma mul_sqrt_inv_one_add_transpose_mul_self {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    A * CFC.sqrt (1 + Aᵀ * A)⁻¹ = CFC.sqrt (1 + A * Aᵀ)⁻¹ * A := by
  have h := sqrt_intertwine_of_intertwine A
    (posDef_one_add_transpose_mul_self A).posSemidef.inv
    (posDef_one_add_self_mul_transpose A).posSemidef.inv
    (inv_one_add_transpose_mul_self_mul_transpose A)
    (mul_inv_one_add_transpose_mul_self A).symm
  exact h.2.symm

/-- Transposed inverse square-root intertwining law:
$A^\top \sqrt{(I_m + A A^\top)^{-1}} = \sqrt{(I_k + A^\top A)^{-1}} A^\top$. -/
lemma transpose_mul_sqrt_inv_one_add_self_mul_transpose {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹ = CFC.sqrt (1 + Aᵀ * A)⁻¹ * Aᵀ := by
  have h := sqrt_intertwine_of_intertwine A
    (posDef_one_add_transpose_mul_self A).posSemidef.inv
    (posDef_one_add_self_mul_transpose A).posSemidef.inv
    (inv_one_add_transpose_mul_self_mul_transpose A)
    (mul_inv_one_add_transpose_mul_self A).symm
  exact h.1.symm

private lemma transpose_cfc_sqrt {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  have h := (CFC.sqrt_nonneg M).posSemidef.isHermitian
  simpa [IsHermitian] using h

/-- Explicit Neumann- and binomial-series divergence witness for
$A = (2) \in \mathbb{R}^{1 \times 1}$:
the $j$-th Neumann term $(-(A^\top A))^j$ satisfies $((-(A^\top A))^j)_{0,0} = (-4)^j$ and the
Lemma F.4 binomial term $|\binom{1/2}{j}|(-(A^\top A))^j$ has norm $\ge 2$ for all $j \ge 1$, so
neither series in Appendix F.2 (`ex_supplement.tex` lines 745–751 and 784–792) is summable when
$\|A\|_2 \ge 1$. -/
theorem neumann_series_not_summable_of_entry_two :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    (∀ j : ℕ, ((-(Aᵀ * A)) ^ j) 0 0 = (-4 : ℝ) ^ j) ∧
      ¬ Summable (fun j : ℕ ↦ (-(Aᵀ * A)) ^ j) ∧
      ¬ Summable (fun j : ℕ ↦ |Ring.choose (1 / 2 : ℝ) j| • (-(Aᵀ * A)) ^ j) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  have hA : -(Aᵀ * A) = Matrix.of fun _ _ ↦ (-4 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Function.swap]
    norm_num
  have hpow : ∀ j : ℕ, ((-(Aᵀ * A)) ^ j) 0 0 = (-4 : ℝ) ^ j := by
    intro j
    rw [hA]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
      simp [pow_succ]
  have hc : Continuous (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  have hneumann : ¬ Summable (fun j : ℕ ↦ (-(Aᵀ * A)) ^ j) := by
    intro hsum
    have htend : Filter.Tendsto (fun j : ℕ ↦ ((-(Aᵀ * A)) ^ j) 0 0) Filter.atTop (nhds 0) := by
      change Filter.Tendsto ((fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) ∘ fun j ↦ (-(Aᵀ * A)) ^ j)
        Filter.atTop (nhds ((0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0))
      exact (hc.tendsto 0).comp hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 : ℝ) zero_lt_one
    have hge := hN N le_rfl
    rw [hpow N, dist_zero_right, Real.norm_eq_abs, abs_pow, abs_neg,
      abs_of_pos (by norm_num)] at hge
    have hpow_ge : (1 : ℝ) ≤ (4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    linarith
  have hchoose_succ : ∀ j : ℕ,
      Ring.choose (1 / 2 : ℝ) (j + 1) =
        Ring.choose (1 / 2 : ℝ) j * ((1 / 2 : ℝ) - j) / (j + 1) := by
    intro j
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
      descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv]
    ring
  have hbin_ge : ∀ n : ℕ, (2 : ℝ) ≤ |Ring.choose (1 / 2 : ℝ) (n + 1)| * (4 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_add, pow_one, Ring.choose_one_right]
      norm_num
    | succ n ih =>
      rw [hchoose_succ (n + 1), abs_div, abs_mul, Nat.cast_succ]
      have hden_pos : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
      have habs_den : |((n : ℝ) + 1 + 1)| = (n : ℝ) + 1 + 1 := abs_of_pos hden_pos
      rw [habs_den, pow_succ (4 : ℝ) (n + 1)]
      have hfac_eq :
          |Ring.choose (1 / 2 : ℝ) (n + 1)| * |(1 / 2 : ℝ) - ((n : ℝ) + 1)| /
              ((n : ℝ) + 1 + 1) * ((4 : ℝ) ^ (n + 1) * 4) =
            (|Ring.choose (1 / 2 : ℝ) (n + 1)| * (4 : ℝ) ^ (n + 1)) *
              (|(1 / 2 : ℝ) - ((n : ℝ) + 1)| * 4 / ((n : ℝ) + 1 + 1)) := by ring
      rw [hfac_eq]
      have hneg : (1 / 2 : ℝ) - ((n : ℝ) + 1) < 0 := by linarith
      have hnum : |(1 / 2 : ℝ) - ((n : ℝ) + 1)| * 4 = 4 * (n : ℝ) + 2 := by
        rw [abs_of_neg hneg]; ring
      have hratio : (1 : ℝ) ≤ |(1 / 2 : ℝ) - ((n : ℝ) + 1)| * 4 / ((n : ℝ) + 1 + 1) := by
        rw [hnum, one_le_div hden_pos]; linarith
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ (|Ring.choose (1 / 2 : ℝ) (n + 1)| * (4 : ℝ) ^ (n + 1)) *
              (|(1 / 2 : ℝ) - ((n : ℝ) + 1)| * 4 / ((n : ℝ) + 1 + 1)) :=
            mul_le_mul ih hratio (by norm_num) (by positivity)
  have hbinom : ¬ Summable (fun j : ℕ ↦ |Ring.choose (1 / 2 : ℝ) j| • (-(Aᵀ * A)) ^ j) := by
    intro hsum
    have htend : Filter.Tendsto
        (fun j : ℕ ↦ (|Ring.choose (1 / 2 : ℝ) j| • (-(Aᵀ * A)) ^ j) 0 0)
        Filter.atTop (nhds 0) := by
      change Filter.Tendsto
        ((fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) ∘
          fun j ↦ |Ring.choose (1 / 2 : ℝ) j| • (-(Aᵀ * A)) ^ j)
        Filter.atTop (nhds ((0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0))
      exact (hc.tendsto 0).comp hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 : ℝ) zero_lt_one
    have hge := hN (N + 1) (Nat.le_succ N)
    simp only [Matrix.smul_apply, smul_eq_mul, dist_zero_right, Real.norm_eq_abs,
      hpow (N + 1), abs_mul, abs_abs, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      at hge
    linarith [hbin_ge N]
  exact ⟨hpow, hneumann, hbinom⟩

/-! ### 2. Ad Hoc Chart Matrix `Q_A` (Claim 2, Algorithm 2) and Unitary Bridge -/

/-- The ad hoc chart-centering orthogonal matrix $Q_A$ of **Claim 2** (`\label{clm:Q_A}`,
`ex_article.tex` lines 343–351 and Algorithm 2):
$$Q_A = \begin{pmatrix} \sqrt{(I_k + A^\top A)^{-1}} & -A^\top \sqrt{(I_m + A A^\top)^{-1}} \\
A \sqrt{(I_k + A^\top A)^{-1}} & \sqrt{(I_m + A A^\top)^{-1}} \end{pmatrix}.$$ -/
noncomputable def orthMatrixQA {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (CFC.sqrt (1 + Aᵀ * A)⁻¹)
    (-Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹)
    (A * CFC.sqrt (1 + Aᵀ * A)⁻¹)
    (CFC.sqrt (1 + A * Aᵀ)⁻¹)

lemma orthMatrixQA_def {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    orthMatrixQA A = Matrix.fromBlocks
      (CFC.sqrt (1 + Aᵀ * A)⁻¹)
      (-Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹)
      (A * CFC.sqrt (1 + Aᵀ * A)⁻¹)
      (CFC.sqrt (1 + A * Aᵀ)⁻¹) := by rfl

@[simp]
lemma orthMatrixQA_zero (k m : ℕ) :
    orthMatrixQA (0 : Matrix (Fin m) (Fin k) ℝ) = 1 := by
  simp [orthMatrixQA, ← fromBlocks_one]

/-- **Claim 2**, part 1 (`\label{clm:Q_A}`, `\label{prf:Q_A}`, `ex_supplement.tex` lines
706–721): $Q_A Q_A^\top = I_{k+m}$. -/
@[simp]
lemma orthMatrixQA_mul_transpose {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    orthMatrixQA A * (orthMatrixQA A)ᵀ = 1 := by
  have h₁ : 0 ≤ (1 + Aᵀ * A)⁻¹ := (posDef_one_add_transpose_mul_self A).posSemidef.inv.nonneg
  have h₂ : 0 ≤ (1 + A * Aᵀ)⁻¹ := (posDef_one_add_self_mul_transpose A).posSemidef.inv.nonneg
  have hsq₁ : CFC.sqrt (1 + Aᵀ * A)⁻¹ * CFC.sqrt (1 + Aᵀ * A)⁻¹ = (1 + Aᵀ * A)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ h₁
  have hsq₂ : CFC.sqrt (1 + A * Aᵀ)⁻¹ * CFC.sqrt (1 + A * Aᵀ)⁻¹ = (1 + A * Aᵀ)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ h₂
  rw [orthMatrixQA, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_mul, transpose_neg, transpose_transpose, transpose_cfc_sqrt,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hb11 : CFC.sqrt (1 + Aᵀ * A)⁻¹ * CFC.sqrt (1 + Aᵀ * A)⁻¹ +
      Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹ * (CFC.sqrt (1 + A * Aᵀ)⁻¹ * A) = 1 := by
    rw [hsq₁, ← Matrix.mul_assoc (Aᵀ * _), Matrix.mul_assoc Aᵀ, hsq₂,
      inv_one_add_transpose_mul_self_add]
  have hb12 : CFC.sqrt (1 + Aᵀ * A)⁻¹ * (CFC.sqrt (1 + Aᵀ * A)⁻¹ * Aᵀ) +
      -(Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹ * CFC.sqrt (1 + A * Aᵀ)⁻¹) = 0 := by
    rw [← Matrix.mul_assoc, hsq₁, Matrix.mul_assoc, hsq₂,
      inv_one_add_transpose_mul_self_mul_transpose, add_neg_cancel]
  have hb21 : A * CFC.sqrt (1 + Aᵀ * A)⁻¹ * CFC.sqrt (1 + Aᵀ * A)⁻¹ +
      -(CFC.sqrt (1 + A * Aᵀ)⁻¹ * (CFC.sqrt (1 + A * Aᵀ)⁻¹ * A)) = 0 := by
    rw [Matrix.mul_assoc, hsq₁, ← Matrix.mul_assoc, hsq₂,
      mul_inv_one_add_transpose_mul_self, add_neg_cancel]
  have hb22 : A * CFC.sqrt (1 + Aᵀ * A)⁻¹ * (CFC.sqrt (1 + Aᵀ * A)⁻¹ * Aᵀ) +
      CFC.sqrt (1 + A * Aᵀ)⁻¹ * CFC.sqrt (1 + A * Aᵀ)⁻¹ = 1 := by
    rw [← Matrix.mul_assoc (A * _), Matrix.mul_assoc A, hsq₁, hsq₂,
      mul_inv_one_add_transpose_mul_self_add]
  rw [hb11, hb12, hb21, hb22, fromBlocks_one]

/-- **Claim 2**, part 2 (`\label{clm:Q_A}`): $Q_A^\top Q_A = I_{k+m}$. -/
@[simp]
lemma transpose_mul_orthMatrixQA {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    (orthMatrixQA A)ᵀ * orthMatrixQA A = 1 := by
  have h₁ : 0 ≤ (1 + Aᵀ * A)⁻¹ := (posDef_one_add_transpose_mul_self A).posSemidef.inv.nonneg
  have h₂ : 0 ≤ (1 + A * Aᵀ)⁻¹ := (posDef_one_add_self_mul_transpose A).posSemidef.inv.nonneg
  have hsq₁ : CFC.sqrt (1 + Aᵀ * A)⁻¹ * CFC.sqrt (1 + Aᵀ * A)⁻¹ = (1 + Aᵀ * A)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ h₁
  have hsq₂ : CFC.sqrt (1 + A * Aᵀ)⁻¹ * CFC.sqrt (1 + A * Aᵀ)⁻¹ = (1 + A * Aᵀ)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ h₂
  rw [orthMatrixQA, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_mul, transpose_neg, transpose_transpose, transpose_cfc_sqrt,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hb11 : CFC.sqrt (1 + Aᵀ * A)⁻¹ * CFC.sqrt (1 + Aᵀ * A)⁻¹ +
      CFC.sqrt (1 + Aᵀ * A)⁻¹ * Aᵀ * (A * CFC.sqrt (1 + Aᵀ * A)⁻¹) = 1 := by
    rw [← transpose_mul_sqrt_inv_one_add_self_mul_transpose,
      mul_sqrt_inv_one_add_transpose_mul_self, hsq₁, ← Matrix.mul_assoc (Aᵀ * _),
      Matrix.mul_assoc Aᵀ, hsq₂, inv_one_add_transpose_mul_self_add]
  have hb12 : -(CFC.sqrt (1 + Aᵀ * A)⁻¹ * (Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹)) +
      CFC.sqrt (1 + Aᵀ * A)⁻¹ * Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹ = 0 := by
    simp [Matrix.mul_assoc]
  have hb21 : -(CFC.sqrt (1 + A * Aᵀ)⁻¹ * A * CFC.sqrt (1 + Aᵀ * A)⁻¹) +
      CFC.sqrt (1 + A * Aᵀ)⁻¹ * (A * CFC.sqrt (1 + Aᵀ * A)⁻¹) = 0 := by
    simp [Matrix.mul_assoc]
  have hb22 : CFC.sqrt (1 + A * Aᵀ)⁻¹ * A * (Aᵀ * CFC.sqrt (1 + A * Aᵀ)⁻¹) +
      CFC.sqrt (1 + A * Aᵀ)⁻¹ * CFC.sqrt (1 + A * Aᵀ)⁻¹ = 1 := by
    rw [← mul_sqrt_inv_one_add_transpose_mul_self,
      transpose_mul_sqrt_inv_one_add_self_mul_transpose, ← Matrix.mul_assoc (A * _),
      Matrix.mul_assoc A, hsq₁, hsq₂, mul_inv_one_add_transpose_mul_self_add]
  rw [hb11, hb12, hb21, hb22, fromBlocks_one]

/-- **Claim 2**, part 3 (`\label{clm:Q_A}`, `\label{eqn:qa_action}`, `ex_article.tex` line 335
and `ex_supplement.tex` lines 723–736):
$$Q_A \begin{pmatrix} I_k & 0 \\ 0 & 0 \end{pmatrix} Q_A^\top = \varphi_0^{-1}(A).$$ -/
lemma orthMatrixQA_action_center₀ {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    orthMatrixQA A * ehresmannCenter₀ k m * (orthMatrixQA A)ᵀ = ehresmannChartInv₀ A := by
  have h₁ : 0 ≤ (1 + Aᵀ * A)⁻¹ := (posDef_one_add_transpose_mul_self A).posSemidef.inv.nonneg
  have hsq₁ : CFC.sqrt (1 + Aᵀ * A)⁻¹ * CFC.sqrt (1 + Aᵀ * A)⁻¹ = (1 + Aᵀ * A)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ h₁
  rw [orthMatrixQA, ehresmannCenter₀_def, ehresmannChartInv₀_eq_fromBlocks,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_mul, transpose_neg, transpose_transpose, transpose_cfc_sqrt,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hb12 : CFC.sqrt (1 + Aᵀ * A)⁻¹ * (CFC.sqrt (1 + Aᵀ * A)⁻¹ * Aᵀ) =
      (1 + Aᵀ * A)⁻¹ * Aᵀ := by rw [← Matrix.mul_assoc, hsq₁]
  have hb21 : A * CFC.sqrt (1 + Aᵀ * A)⁻¹ * CFC.sqrt (1 + Aᵀ * A)⁻¹ =
      A * (1 + Aᵀ * A)⁻¹ := by rw [Matrix.mul_assoc, hsq₁]
  have hb22 : A * CFC.sqrt (1 + Aᵀ * A)⁻¹ * (CFC.sqrt (1 + Aᵀ * A)⁻¹ * Aᵀ) =
      A * (1 + Aᵀ * A)⁻¹ * Aᵀ := by rw [← Matrix.mul_assoc (A * _), Matrix.mul_assoc A, hsq₁]
  rw [hsq₁, hb12, hb21, hb22]

private lemma symm_permMatrix_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) :
    π⁻¹.permMatrix ℝ * (π⁻¹.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

private lemma transpose_mul_symm_permMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) :
    (π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

private lemma conj_symm_permMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (P : Matrix n n ℝ) (i j : n) :
    (π⁻¹.permMatrix ℝ * P * (π⁻¹.permMatrix ℝ)ᵀ) i j = P (π.symm i) (π.symm j) := by
  rw [Matrix.transpose_permMatrix, inv_inv,
    Matrix.mul_permMatrix_eq_colSlice, Matrix.permMatrix_mul_eq_rowSlice]
  rfl

/-- General Ehresmann chart centering action (`\label{eqn:qa_action_general}`, `ex_article.tex`
line 360 and Algorithm 5 line 117): the permutation-conjugated orthogonal matrix
$\tilde{Q}_{A,\pi} = P_\pi Q_A P_\pi^\top$ acts on `ehresmannCenter π` to produce
$\varphi_\pi^{-1}(A)$. -/
lemma orthMatrixQA_action_center {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    (π⁻¹.permMatrix ℝ * orthMatrixQA A * (π⁻¹.permMatrix ℝ)ᵀ) * ehresmannCenter π *
      (π⁻¹.permMatrix ℝ * orthMatrixQA A * (π⁻¹.permMatrix ℝ)ᵀ)ᵀ = ehresmannChartInv π A := by
  rw [ehresmannCenter_def, ehresmannChartInv_eq_conj]
  have h1 : (π⁻¹.permMatrix ℝ * orthMatrixQA A * (π⁻¹.permMatrix ℝ)ᵀ) *
      (π⁻¹.permMatrix ℝ * ehresmannCenter₀ k m * (π⁻¹.permMatrix ℝ)ᵀ) =
      π⁻¹.permMatrix ℝ * (orthMatrixQA A * ehresmannCenter₀ k m) *
        (π⁻¹.permMatrix ℝ)ᵀ := by
    calc
      (π⁻¹.permMatrix ℝ * orthMatrixQA A * (π⁻¹.permMatrix ℝ)ᵀ) *
          (π⁻¹.permMatrix ℝ * ehresmannCenter₀ k m * (π⁻¹.permMatrix ℝ)ᵀ)
        = π⁻¹.permMatrix ℝ * orthMatrixQA A * ((π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ) *
            ehresmannCenter₀ k m * (π⁻¹.permMatrix ℝ)ᵀ := by simp only [Matrix.mul_assoc]
      _ = π⁻¹.permMatrix ℝ * (orthMatrixQA A * ehresmannCenter₀ k m) *
            (π⁻¹.permMatrix ℝ)ᵀ := by
        rw [transpose_mul_symm_permMatrix, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  have h2 : (π⁻¹.permMatrix ℝ * orthMatrixQA A * (π⁻¹.permMatrix ℝ)ᵀ)ᵀ =
      π⁻¹.permMatrix ℝ * (orthMatrixQA A)ᵀ * (π⁻¹.permMatrix ℝ)ᵀ := by simp [Matrix.mul_assoc]
  rw [h1, h2]
  calc
    (π⁻¹.permMatrix ℝ * (orthMatrixQA A * ehresmannCenter₀ k m) * (π⁻¹.permMatrix ℝ)ᵀ) *
        (π⁻¹.permMatrix ℝ * (orthMatrixQA A)ᵀ * (π⁻¹.permMatrix ℝ)ᵀ)
      = π⁻¹.permMatrix ℝ * (orthMatrixQA A * ehresmannCenter₀ k m) *
          ((π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ) * (orthMatrixQA A)ᵀ *
          (π⁻¹.permMatrix ℝ)ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = π⁻¹.permMatrix ℝ * (orthMatrixQA A * ehresmannCenter₀ k m * (orthMatrixQA A)ᵀ) *
          (π⁻¹.permMatrix ℝ)ᵀ := by
      rw [transpose_mul_symm_permMatrix, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = π⁻¹.permMatrix ℝ * ehresmannChartInv₀ A * (π⁻¹.permMatrix ℝ)ᵀ := by
      rw [orthMatrixQA_action_center₀]

/-- **Counterexample for literal Eq. (4.3) (`\label{eqn:qa_action_general}`, `ex_article.tex`
line 361)**: applying $Q_A$ outside $P_\pi$ rather than conjugating $Q_A$ by $P_\pi$ fails at
$k = m = 1$, $A = (1)$, $\pi = \mathrm{swap}$, where
$(Q_A\,\mathrm{ehresmannCenter}\,\pi\,Q_A^\top)_{(\mathrm{inl}\,0, \mathrm{inr}\,0)} = -1/2$
whereas $\varphi_\pi^{-1}(A)_{(\mathrm{inl}\,0, \mathrm{inr}\,0)} = 1/2$. -/
theorem qa_action_general_printed_ne :
    let π : Equiv.Perm (Fin 1 ⊕ Fin 1) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    (orthMatrixQA A * ehresmannCenter π * (orthMatrixQA A)ᵀ) (Sum.inl 0) (Sum.inr 0) =
      -(1 / 2 : ℝ) ∧
      ehresmannChartInv π A (Sum.inl 0) (Sum.inr 0) = (1 / 2 : ℝ) ∧
      orthMatrixQA A * ehresmannCenter π * (orthMatrixQA A)ᵀ ≠ ehresmannChartInv π A := by
  dsimp only
  let π : Equiv.Perm (Fin 1 ⊕ Fin 1) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hcenter_sum : ehresmannCenter₀ 1 1 + ehresmannCenter π = 1 := by
    rw [ehresmannCenter_def, ehresmannCenter₀_def]
    ext x y
    rw [Matrix.add_apply, conj_symm_permMatrix_apply]
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp [π]
  have hcenter_eq : ehresmannCenter π = 1 - ehresmannCenter₀ 1 1 :=
    eq_sub_of_add_eq' hcenter_sum
  have hmat : orthMatrixQA A * ehresmannCenter π * (orthMatrixQA A)ᵀ =
      1 - ehresmannChartInv₀ A := by
    rw [hcenter_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, orthMatrixQA_mul_transpose,
      orthMatrixQA_action_center₀]
  have hinv2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ 0 0 = (1 / 2 : ℝ) := by
    have hmul : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A) * ((1 / 2 : ℝ) • 1) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [A, Matrix.mul_apply]; norm_num
    have hu : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A).det :=
      isUnit_det_one_add_transpose_mul_self A
    have hinv_eq : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ = (1 / 2 : ℝ) • 1 := by
      calc ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹
        _ = ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ *
            (((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A) * ((1 / 2 : ℝ) • 1)) := by
          rw [hmul]
        _ = (1 / 2 : ℝ) • 1 := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
    simp [hinv_eq]
  have hchart_inl_inr : ehresmannChartInv₀ A (Sum.inl 0) (Sum.inr 0) = (1 / 2 : ℝ) := by
    rw [ehresmannChartInv₀_eq_fromBlocks, fromBlocks_apply₁₂]
    simpa [A] using hinv2
  have hchart_inr_inl : ehresmannChartInv₀ A (Sum.inr 0) (Sum.inl 0) = (1 / 2 : ℝ) := by
    rw [ehresmannChartInv₀_eq_fromBlocks, fromBlocks_apply₂₁]
    simpa [A] using hinv2
  have h1 : (orthMatrixQA A * ehresmannCenter π * (orthMatrixQA A)ᵀ) (Sum.inl 0) (Sum.inr 0) =
      -(1 / 2 : ℝ) := by
    rw [hmat]
    simp [Matrix.sub_apply, hchart_inl_inr]
  have h2 : ehresmannChartInv π A (Sum.inl 0) (Sum.inr 0) = (1 / 2 : ℝ) := by
    rw [ehresmannChartInv_eq_conj, conj_symm_permMatrix_apply]
    simpa [π] using hchart_inr_inl
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hent := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr 0)) heq
  rw [h1, h2] at hent
  norm_num at hent

/-- Unitary-group element in `Matrix.unitaryGroup (Fin (k + m)) ℝ` induced by `orthMatrixQA A`. -/
noncomputable def orthMatrixQAUnitary {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix.unitaryGroup (Fin (k + m)) ℝ :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (orthMatrixQA A), by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv (orthMatrixQA A))ᵀ *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (orthMatrixQA A) = 1
    simp [reindex_apply, submatrix_mul_equiv, transpose_mul_orthMatrixQA]⟩

lemma coe_orthMatrixQAUnitary {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    (orthMatrixQAUnitary A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (orthMatrixQA A) := by rfl

/-- Canonical unitary-group bridge: acting on the base graph plane `graph 0` by
`orthMatrixQAUnitary A` in `TauCeti.finiteGrassmannian ℝ k (k + m)` produces `graph Aᵀ`. -/
theorem mapLinearIsometryEquiv_orthMatrixQAUnitary_graph {k m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) :
    TauCeti.finiteGrassmannian.mapLinearIsometryEquiv
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (orthMatrixQAUnitary A))
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ)) =
      TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ := by
  apply TauCeti.finiteGrassmannian.starProjectionMap_injective
  rw [TauCeti.finiteGrassmannian.starProjectionMap_mapLinearIsometryEquiv_unitary]
  have hzero : (0 : Matrix (Fin k) (Fin m) ℝ) = (0 : Matrix (Fin m) (Fin k) ℝ)ᵀ := by simp
  rw [hzero, ← (starProjectionMap_graph_transpose (0 : Matrix (Fin m) (Fin k) ℝ)).1,
    ← (starProjectionMap_graph_transpose A).1]
  have hU_inv : (((orthMatrixQAUnitary A)⁻¹ : Matrix.unitaryGroup (Fin (k + m)) ℝ) :
      Matrix (Fin (k + m)) (Fin (k + m)) ℝ) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (orthMatrixQA A))ᵀ := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, coe_orthMatrixQAUnitary]
  rw [coe_orthMatrixQAUnitary, hU_inv, ehresmannChartInv₀_zero, ← map_mul, ← map_mul]
  congr 1
  have hact := orthMatrixQA_action_center₀ A
  have htr : (Matrix.reindex finSumFinEquiv finSumFinEquiv (orthMatrixQA A))ᵀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (orthMatrixQA A)ᵀ := by
    ext i j; simp
  rw [htr]
  simp only [reindex_apply, submatrix_mul_equiv]
  exact congrArg (fun M ↦ M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hact

/-! ### 3. Grassmann Atlas-Graph Transition Map and Algorithm 5 Step Invariant -/

/-- The intermediate spanning matrix
$R = P_{\pi_2}^\top Q_{A'}^\top Q_A P_{\pi_1} \binom{I_k}{B}$ in the Grassmann atlas-graph
transition map $\psi_{(A, \pi_1) \to (A', \pi_2)}(B)$ (`\label{eqn:grass_transition_map}`,
`ex_article.tex` lines 367–371). -/
noncomputable def grassmannTransitionSpan {k m : ℕ}
    (A A' B : Matrix (Fin m) (Fin k) ℝ)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m)) :
    Matrix (Fin k ⊕ Fin m) (Fin k) ℝ :=
  (π₂⁻¹.permMatrix ℝ)ᵀ * (orthMatrixQA A')ᵀ * orthMatrixQA A * π₁⁻¹.permMatrix ℝ *
    ehresmannLift B

lemma grassmannTransitionSpan_def {k m : ℕ}
    (A A' B : Matrix (Fin m) (Fin k) ℝ)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m)) :
    grassmannTransitionSpan A A' B π₁ π₂ =
      (π₂⁻¹.permMatrix ℝ)ᵀ * (orthMatrixQA A')ᵀ * orthMatrixQA A * π₁⁻¹.permMatrix ℝ *
        ehresmannLift B := by rfl

/-- The Grassmann atlas-graph coordinate transition map
$\psi_{(A, \pi_1) \to (A', \pi_2)}(B) = ((0_{m,k} \mid I_m) R) ((I_k \mid 0_{k,m}) R)^{-1}$
(`eqn:grass_transition_map`, `ex_article.tex` line 369). -/
noncomputable def grassmannTransitionMap {k m : ℕ}
    (A A' B : Matrix (Fin m) (Fin k) ℝ)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m)) :
    Matrix (Fin m) (Fin k) ℝ :=
  ingestMatrix₀ (grassmannTransitionSpan A A' B π₁ π₂)

lemma grassmannTransitionMap_def {k m : ℕ}
    (A A' B : Matrix (Fin m) (Fin k) ℝ)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m)) :
    grassmannTransitionMap A A' B π₁ π₂ =
      ingestMatrix₀ (grassmannTransitionSpan A A' B π₁ π₂) := by rfl

/-- Fundamental transition map soundness (`eqn:grass_transition_map`, `ex_article.tex`
lines 367–371): when the upper block of $R$ is invertible, applying $\varphi_{\pi_2}^{-1}$ and
conjugating by $Q_{A'}$ recovers the exact Grassmannian point
$Q_A \varphi_{\pi_1}^{-1}(B) Q_A^\top$. -/
theorem grassmannTransitionMap_spec {k m : ℕ}
    (A A' B : Matrix (Fin m) (Fin k) ℝ)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m))
    (hU : IsUnit (upperBlock (grassmannTransitionSpan A A' B π₁ π₂)).det) :
    orthMatrixQA A' * ehresmannChartInv π₂ (grassmannTransitionMap A A' B π₁ π₂) *
      (orthMatrixQA A')ᵀ =
      orthMatrixQA A * ehresmannChartInv π₁ B * (orthMatrixQA A)ᵀ := by
  let Q₂ := orthMatrixQA A' * π₂⁻¹.permMatrix ℝ
  have hQ₂ : Q₂ * Q₂ᵀ = 1 := by
    calc
      (orthMatrixQA A' * π₂⁻¹.permMatrix ℝ) * (orthMatrixQA A' * π₂⁻¹.permMatrix ℝ)ᵀ
        = orthMatrixQA A' * (π₂⁻¹.permMatrix ℝ * (π₂⁻¹.permMatrix ℝ)ᵀ) *
            (orthMatrixQA A')ᵀ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [symm_permMatrix_mul_transpose, Matrix.mul_one, orthMatrixQA_mul_transpose]
  have hR : grassmannTransitionSpan A A' B π₁ π₂ =
      Q₂ᵀ * (orthMatrixQA A * (π₁⁻¹.permMatrix ℝ * ehresmannLift B)) := by
    simp [Q₂, grassmannTransitionSpan, Matrix.mul_assoc]
  have hU' :
      IsUnit (upperBlock
        (Q₂ᵀ * (orthMatrixQA A * (π₁⁻¹.permMatrix ℝ * ehresmannLift B)))).det := by
    rwa [← hR]
  have hing := conj_ehresmannChartInv₀_ingestMatrix hQ₂
    (orthMatrixQA A * (π₁⁻¹.permMatrix ℝ * ehresmannLift B)) hU'
  have hmap : grassmannTransitionMap A A' B π₁ π₂ =
      ingestMatrix Q₂ (orthMatrixQA A * (π₁⁻¹.permMatrix ℝ * ehresmannLift B)) := by
    rw [grassmannTransitionMap, ingestMatrix_def, hR]
  rw [ehresmannChartInv_eq_conj, hmap]
  calc
    orthMatrixQA A' * (π₂⁻¹.permMatrix ℝ *
        ehresmannChartInv₀
          (ingestMatrix Q₂ (orthMatrixQA A * (π₁⁻¹.permMatrix ℝ * ehresmannLift B))) *
        (π₂⁻¹.permMatrix ℝ)ᵀ) * (orthMatrixQA A')ᵀ
      = Q₂ * ehresmannChartInv₀
          (ingestMatrix Q₂ (orthMatrixQA A * (π₁⁻¹.permMatrix ℝ * ehresmannLift B))) *
          Q₂ᵀ := by
      simp [Q₂, Matrix.mul_assoc]
    _ = Matrix.colProjMatrix (orthMatrixQA A * (π₁⁻¹.permMatrix ℝ * ehresmannLift B)) := hing
    _ = orthMatrixQA A * ehresmannChartInv π₁ B * (orthMatrixQA A)ᵀ := by
      rw [colProjMatrix_left_mul_orthogonal _ (transpose_mul_orthMatrixQA A),
        ehresmannChartInv_def]

/-- Single step of **Algorithm 5** (`alg:grass_trans_map`, `ex_supplement.tex` lines 107–124):
given orthogonal frame $Q$, current chart permutation $\pi_1$, coordinate matrix $A$, and new
chart permutation $\pi_2$, returns the updated orthogonal frame
$P_{\pi_2} Q_{\tilde{A}} P_{\pi_2}^\top$ where $\tilde{A} = \mathrm{ingestMatrix}(P_{\pi_2},
Q P_{\pi_1} \binom{I_k}{A})$. -/
noncomputable def alg5TransitionFrame {k m : ℕ}
    (Q : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  let Y := Q * π₁⁻¹.permMatrix ℝ * ehresmannLift A
  let A_tilde := ingestMatrix (π₂⁻¹.permMatrix ℝ) Y
  π₂⁻¹.permMatrix ℝ * orthMatrixQA A_tilde * (π₂⁻¹.permMatrix ℝ)ᵀ

lemma alg5TransitionFrame_def {k m : ℕ}
    (Q : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    alg5TransitionFrame Q π₁ π₂ A =
      π₂⁻¹.permMatrix ℝ *
        orthMatrixQA
          (ingestMatrix (π₂⁻¹.permMatrix ℝ) (Q * π₁⁻¹.permMatrix ℝ * ehresmannLift A)) *
        (π₂⁻¹.permMatrix ℝ)ᵀ := by rfl

/-- Algorithm 5 (`alg:grass_trans_map`) preserves orthogonality of the updated frame
$Q_{\mathrm{new}}$ and re-centers the ambient Grassmannian point $Q \varphi_{\pi_1}^{-1}(A) Q^\top$
at the origin `ehresmannCenter π₂` of the new chart:
$Q_{\mathrm{new}} \varphi_{\pi_2}^{-1}(0) Q_{\mathrm{new}}^\top = Q \varphi_{\pi_1}^{-1}(A) Q^\top$.
-/
theorem alg5TransitionFrame_spec {k m : ℕ}
    (Q : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ) (hQ : Qᵀ * Q = 1)
    (π₁ π₂ : Equiv.Perm (Fin k ⊕ Fin m)) (A : Matrix (Fin m) (Fin k) ℝ)
    (hU : IsUnit (upperBlock
      ((π₂⁻¹.permMatrix ℝ)ᵀ * (Q * π₁⁻¹.permMatrix ℝ * ehresmannLift A))).det) :
    let Q_new := alg5TransitionFrame Q π₁ π₂ A
    Q_newᵀ * Q_new = 1 ∧
      Q_new * ehresmannChartInv π₂ (0 : Matrix (Fin m) (Fin k) ℝ) * Q_newᵀ =
        Q * ehresmannChartInv π₁ A * Qᵀ := by
  intro Q_new
  let Y := Q * π₁⁻¹.permMatrix ℝ * ehresmannLift A
  let A_tilde := ingestMatrix (π₂⁻¹.permMatrix ℝ) Y
  have hQ_new_orth : Q_newᵀ * Q_new = 1 := by
    dsimp only [Q_new]
    rw [alg5TransitionFrame_def]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (π₂⁻¹.permMatrix ℝ)ᵀ (π₂⁻¹.permMatrix ℝ),
      transpose_mul_symm_permMatrix, Matrix.one_mul, ← Matrix.mul_assoc (orthMatrixQA _)ᵀ,
      transpose_mul_orthMatrixQA, Matrix.one_mul, symm_permMatrix_mul_transpose]
  refine ⟨hQ_new_orth, ?_⟩
  rw [ehresmannChartInv_zero]
  dsimp only [Q_new]
  rw [alg5TransitionFrame_def]
  change (π₂⁻¹.permMatrix ℝ * orthMatrixQA A_tilde * (π₂⁻¹.permMatrix ℝ)ᵀ) *
      ehresmannCenter π₂ *
      (π₂⁻¹.permMatrix ℝ * orthMatrixQA A_tilde * (π₂⁻¹.permMatrix ℝ)ᵀ)ᵀ =
    Q * ehresmannChartInv π₁ A * Qᵀ
  rw [orthMatrixQA_action_center π₂ A_tilde, ehresmannChartInv_eq_conj π₂ A_tilde]
  have hing := conj_ehresmannChartInv₀_ingestMatrix (symm_permMatrix_mul_transpose π₂) Y hU
  change π₂⁻¹.permMatrix ℝ * ehresmannChartInv₀ A_tilde * (π₂⁻¹.permMatrix ℝ)ᵀ =
    Q * ehresmannChartInv π₁ A * Qᵀ
  rw [hing]
  simp only [Y, Matrix.mul_assoc]
  rw [colProjMatrix_left_mul_orthogonal _ hQ, ehresmannChartInv_def]
  simp only [Matrix.mul_assoc]

/-- **Counterexample for Algorithm 5 (`alg:grass_trans_map`, `ex_supplement.tex` lines 112–117)**:
at $k = m = 1, Q = I_2, \pi_1 = 1, \pi_2 = \mathrm{swap}, A = (1)$, omitting recomputation of $P$
after updating the chart permutation keeps $P_{\pi_1} \tilde{Q}_A P_{\pi_1}^\top = Q_{(1)}$, which
maps `ehresmannCenter π₂` to a matrix with `(inl 0, inr 0)` entry `-1/2 ≠ 1/2` rather than
recovering `ehresmannChartInv π₁ A`. -/
theorem alg5TransitionFrame_stale_perm_ne :
    let π₁ : Equiv.Perm (Fin 1 ⊕ Fin 1) := 1
    let π₂ : Equiv.Perm (Fin 1 ⊕ Fin 1) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Y := (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * π₁⁻¹.permMatrix ℝ *
      ehresmannLift A
    let A_tilde := ingestMatrix (π₂⁻¹.permMatrix ℝ) Y
    let Q_stale := π₁⁻¹.permMatrix ℝ * orthMatrixQA A_tilde * (π₁⁻¹.permMatrix ℝ)ᵀ
    (Q_stale * ehresmannCenter π₂ * Q_staleᵀ) (Sum.inl 0) (Sum.inr 0) = -(1 / 2 : ℝ) ∧
      ehresmannChartInv π₁ A (Sum.inl 0) (Sum.inr 0) = (1 / 2 : ℝ) ∧
      Q_stale * ehresmannCenter π₂ * Q_staleᵀ ≠ ehresmannChartInv π₁ A := by
  dsimp only
  let π₂ : Equiv.Perm (Fin 1 ⊕ Fin 1) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hY : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
      (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ * ehresmannLift A =
      ehresmannLift A := by simp
  have hA_tilde : ingestMatrix (π₂⁻¹.permMatrix ℝ) (ehresmannLift A) = A := by
    rw [ingestMatrix_def, ingestMatrix₀_def, Matrix.transpose_permMatrix, inv_inv,
      Matrix.permMatrix_mul_eq_rowSlice]
    ext i j; fin_cases i; fin_cases j
    simp [upperBlock_def, lowerBlock_def, π₂, A]
  have hcenter_sum : ehresmannCenter₀ 1 1 + ehresmannCenter π₂ = 1 := by
    rw [ehresmannCenter_def, ehresmannCenter₀_def]
    ext x y
    rw [Matrix.add_apply, conj_symm_permMatrix_apply]
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp [π₂]
  have hcenter_eq : ehresmannCenter π₂ = 1 - ehresmannCenter₀ 1 1 :=
    eq_sub_of_add_eq' hcenter_sum
  have hQ_stale : ((1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ * orthMatrixQA A *
      ((1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ)ᵀ) = orthMatrixQA A := by simp
  have hmat : orthMatrixQA A * ehresmannCenter π₂ * (orthMatrixQA A)ᵀ =
      1 - ehresmannChartInv₀ A := by
    rw [hcenter_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, orthMatrixQA_mul_transpose,
      orthMatrixQA_action_center₀]
  have hinv2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ 0 0 = (1 / 2 : ℝ) := by
    have hmul : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A) * ((1 / 2 : ℝ) • 1) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [A, Matrix.mul_apply]; norm_num
    have hu : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A).det :=
      isUnit_det_one_add_transpose_mul_self A
    have hinv_eq : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ = (1 / 2 : ℝ) • 1 := by
      calc ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹
        _ = ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ *
            (((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A) * ((1 / 2 : ℝ) • 1)) := by
          rw [hmul]
        _ = (1 / 2 : ℝ) • 1 := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
    simp [hinv_eq]
  have hchart_entry : ehresmannChartInv₀ A (Sum.inl 0) (Sum.inr 0) = (1 / 2 : ℝ) := by
    rw [ehresmannChartInv₀_eq_fromBlocks, fromBlocks_apply₁₂]
    simpa [A] using hinv2
  have h1 : ((1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ *
      orthMatrixQA (ingestMatrix (π₂⁻¹.permMatrix ℝ)
        ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
          (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ * ehresmannLift A)) *
      ((1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ)ᵀ * ehresmannCenter π₂ *
      ((1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ *
        orthMatrixQA (ingestMatrix (π₂⁻¹.permMatrix ℝ)
          ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
            (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ * ehresmannLift A)) *
        ((1 : Equiv.Perm (Fin 1 ⊕ Fin 1))⁻¹.permMatrix ℝ)ᵀ)ᵀ) (Sum.inl 0) (Sum.inr 0) =
      -(1 / 2 : ℝ) := by
    rw [hY, hA_tilde, hQ_stale, hmat]
    simp [Matrix.sub_apply, hchart_entry]
  have h2 : ehresmannChartInv (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) A (Sum.inl 0) (Sum.inr 0) =
      (1 / 2 : ℝ) := by
    rw [ehresmannChartInv_eq_conj]
    simpa using hchart_entry
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hent := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr 0)) heq
  rw [h1, h2] at hent
  norm_num at hent

end Papers.arxiv_2501_12678
