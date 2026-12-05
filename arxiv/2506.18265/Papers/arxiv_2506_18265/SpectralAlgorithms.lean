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

public import Papers.arxiv_2506_18265.SpectralSOC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergence and Separation for Spectral Second-Order Outer-Approximation Algorithms

This module formalizes under standard Lean axioms the convergence and separation theorems for
Algorithms 2 and 3 from Section 4.1 of
Daniel de Roux, Zedong Peng, and David E. Bernal Neira, "Spectral Outer-Approximation Algorithms
for Binary Semidefinite Problems" (`arXiv:2506.18265v1`):

1. **Bordered Lagrangian dual `DSDP(x^L)` for `BSDP` inner subproblems**: dual feasibility
   (`BQCQP.IsBorderDualFeasible`), dual objective (`BQCQP.borderDualObj`), exact duality-gap
   identity (`BQCQP.border_duality_gap_eq`), weak duality (`BQCQP.border_weak_duality`),
   unconditional strong duality on `BSDP`-feasible iterates
   (`BQCQP.exists_borderDual_strong_duality`), and the finite-convergence duality lemma
   (`BQCQP.lemma_1_soc_bsdp`).
2. **Algorithm 2 non-cycling and `2^n` finite termination**:
   execution trace `SpecSocOAIterate`, cut-set positive semidefiniteness and monotonicity
   (`SpecSocOAIterate.posSemidef_𝒯`, `SpecSocOAIterate.𝒯_mono`), non-cycling (`alg2_no_cycling`),
   `2^n` iteration bound (`alg2_finite_termination`), and finite termination
   (`alg2_terminates_within_bound`).
3. **Algorithm 3 `ε`-threshold spectral lazy-cut separation**:
   `soc_bsdp_lazy_cut_of_eigenvalue_lt_neg`.
4. **Concrete `Fin 2` non-vacuity witness**: `alg2_fin_two_witness` on `alg2WitnessBqcqp` and
   positive-objective witness `alg2PosObjTrace` on `alg2PosObjBqcqp`.

## Main declarations

- `BQCQP.IsBorderDualFeasible`, `BQCQP.borderDualObj`, `BQCQP.border_duality_gap_eq`,
  `BQCQP.border_weak_duality`, `BQCQP.exists_borderDual_strong_duality`,
  `BQCQP.lemma_1_soc_bsdp`.
- `SpecSocOAIterate`, `SpecSocOAIterate.posSemidef_𝒯`, `SpecSocOAIterate.𝒯_mono`,
  `alg2_no_cycling`, `alg2_finite_termination`, `alg2_terminates_within_bound`.
- `soc_bsdp_lazy_cut_of_eigenvalue_lt_neg`.
- `alg2_fin_two_witness`, `alg2_pos_obj_witness`.

## Source correspondence

- Section 4.1, Algorithm 2, and Algorithm 3.

## Formalization Notes

- In `\eqref{soc_bsdp}` and `\eqref{BSDP}`, the factor of `2` on `2 d_iᵀ x` is omitted; this
  module uses the repaired `BQCQP.IsBSDPFeasible` and `BQCQP.IsSOCBSDPFeasible` definitions from
  `Preliminaries.lean` and `SpectralSOC.lean`.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2506_18265

/-! ### 1. Bordered Lagrangian dual `DSDP(x^L)` for `BSDP` inner subproblems -/

section BorderDual

/-- Dual feasibility of `(μ, ν, γ, Shat)` for the bordered inner Lagrangian dual `DSDP(x^L)` of
`P : BQCQP n r q`: `μ ≥ 0`, `Shat succeq 0` on `Fin n ⊕ Unit`, top-left block
`P.C + ∑ i, μ i • P.A i + diag(ν) = Shat₁₁`, and border column
`2 d_0 + 2 ∑ i, μ i d_i - ν + γ = 2 Shat₁₂`, where `γ` is the dual multiplier for `x = x^L`. -/
def BQCQP.IsBorderDualFeasible {n r q : ℕ} (P : BQCQP n r q)
    (μ : Fin r → ℝ) (ν γ : Fin n → ℝ)
    (Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧
    Shat.PosSemidef ∧
    (∀ j k : Fin n,
      (P.C + (∑ i : Fin r, μ i • P.A i) + Matrix.diagonal ν) j k =
        Shat (Sum.inl j) (Sum.inl k)) ∧
    (∀ j : Fin n,
      2 * P.d0 j + 2 * (∑ i : Fin r, μ i * P.d i j) - ν j + γ j =
        2 * Shat (Sum.inl j) (Sum.inr ()))

/-- Definitional equality for `BQCQP.IsBorderDualFeasible`. -/
lemma BQCQP.isBorderDualFeasible_def {n r q : ℕ} (P : BQCQP n r q)
    (μ : Fin r → ℝ) (ν γ : Fin n → ℝ)
    (Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    P.IsBorderDualFeasible μ ν γ Shat =
      ((∀ i, 0 ≤ μ i) ∧
        Shat.PosSemidef ∧
        (∀ j k : Fin n,
          (P.C + (∑ i : Fin r, μ i • P.A i) + Matrix.diagonal ν) j k =
            Shat (Sum.inl j) (Sum.inl k)) ∧
        (∀ j : Fin n,
          2 * P.d0 j + 2 * (∑ i : Fin r, μ i * P.d i j) - ν j + γ j =
            2 * Shat (Sum.inl j) (Sum.inr ()))) := rfl

/-- Characterization of `BQCQP.IsBorderDualFeasible`. -/
@[simp, grind =] lemma BQCQP.isBorderDualFeasible_iff {n r q : ℕ} (P : BQCQP n r q)
    (μ : Fin r → ℝ) (ν γ : Fin n → ℝ)
    (Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    P.IsBorderDualFeasible μ ν γ Shat ↔
      (∀ i, 0 ≤ μ i) ∧
        Shat.PosSemidef ∧
        (∀ j k : Fin n,
          (P.C + (∑ i : Fin r, μ i • P.A i) + Matrix.diagonal ν) j k =
            Shat (Sum.inl j) (Sum.inl k)) ∧
        (∀ j : Fin n,
          2 * P.d0 j + 2 * (∑ i : Fin r, μ i * P.d i j) - ν j + γ j =
            2 * Shat (Sum.inl j) (Sum.inr ())) := .rfl

/-- Bordered dual objective `-(∑ i, μ i * P.b i) - γ ⬝ᵥ xL - Shat₂₂` for `DSDP(x^L)`. -/
def BQCQP.borderDualObj {n r q : ℕ} (P : BQCQP n r q) (xL : Fin n → ℝ)
    (μ : Fin r → ℝ) (γ : Fin n → ℝ)
    (Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : ℝ :=
  -(∑ i : Fin r, μ i * P.b i) - γ ⬝ᵥ xL - Shat (Sum.inr ()) (Sum.inr ())

/-- Definitional formula for `BQCQP.borderDualObj`. -/
lemma BQCQP.borderDualObj_def {n r q : ℕ} (P : BQCQP n r q) (xL : Fin n → ℝ)
    (μ : Fin r → ℝ) (γ : Fin n → ℝ)
    (Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    P.borderDualObj xL μ γ Shat =
      -(∑ i : Fin r, μ i * P.b i) - γ ⬝ᵥ xL - Shat (Sum.inr ()) (Sum.inr ()) := rfl

/-- Unfolding lemma for `BQCQP.borderDualObj`. -/
@[simp, grind =] lemma BQCQP.borderDualObj_apply {n r q : ℕ} (P : BQCQP n r q) (xL : Fin n → ℝ)
    (μ : Fin r → ℝ) (γ : Fin n → ℝ)
    (Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    P.borderDualObj xL μ γ Shat =
      -(∑ i : Fin r, μ i * P.b i) - γ ⬝ᵥ xL - Shat (Sum.inr ()) (Sum.inr ()) := rfl

private lemma trace_blockBorder_transpose_mul {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (x : Fin n → ℝ)
    {Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hShat : Shat.IsSymm) :
    ((Matrix.blockBorder X x 1)ᵀ * Shat).trace =
      frobInner (Shat.submatrix Sum.inl Sum.inl) X +
        2 * ∑ j : Fin n, Shat (Sum.inl j) (Sum.inr ()) * x j +
        Shat (Sum.inr ()) (Sum.inr ()) := by
  have hShat_eq : Shat =
      Matrix.blockBorder (Shat.submatrix Sum.inl Sum.inl)
        (fun j ↦ Shat (Sum.inl j) (Sum.inr ())) (Shat (Sum.inr ()) (Sum.inr ())) := by
    ext (j | ⟨⟩) (k | ⟨⟩)
    · rfl
    · rfl
    · simpa using hShat.apply (Sum.inl k) (Sum.inr ())
    · rfl
  have htr_sym : (Matrix.blockBorder X x 1)ᵀ = Matrix.blockBorder X x 1 := by
    rw [Matrix.transpose_blockBorder, hX.eq]
  have hS11_sym : (Shat.submatrix Sum.inl Sum.inl).IsSymm := hShat.submatrix Sum.inl
  rw [htr_sym]
  conv_lhs => rw [hShat_eq]
  rw [Matrix.trace_blockBorder_mul, one_mul, Matrix.trace_mul_comm,
    ← frobInner_eq_trace_mul hS11_sym]
  simp [dotProduct, mul_comm]

/-- **Bordered duality-gap identity**: for symmetric `X` with `X.diag = x` and bordered
dual-feasible `(μ, ν, γ, Shat)` relative to fixed binary vector `xL`, the primal-dual gap
decomposes as
`tr((blockBorder X x 1)ᵀ * Shat) + ∑ i, μ i * (P.b i - (⟨P.A i, X⟩ + 2 d_iᵀ x)) + γ ⬝ᵥ (xL - x)`. -/
theorem BQCQP.border_duality_gap_eq {n r q : ℕ} (P : BQCQP n r q)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) {x xL : Fin n → ℝ} (hdiag : X.diag = x)
    {μ : Fin r → ℝ} {ν γ : Fin n → ℝ} {Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hdual : P.IsBorderDualFeasible μ ν γ Shat) :
    P.bsdpObj X x - P.borderDualObj xL μ γ Shat =
      ((Matrix.blockBorder X x 1)ᵀ * Shat).trace +
        ∑ i : Fin r, μ i * (P.b i - (frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x))) +
        γ ⬝ᵥ (xL - x) := by
  have hShat_symm : Shat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hdual.2.1.isHermitian
  have hS11 : Shat.submatrix Sum.inl Sum.inl =
      P.C + (∑ i : Fin r, μ i • P.A i) + Matrix.diagonal ν := by
    ext j k
    exact (hdual.2.2.1 j k).symm
  have hdiag_frob : frobInner (Matrix.diagonal ν) X = ∑ j : Fin n, ν j * x j := by
    rw [frobInner_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [← congrFun hdiag j]
    · intro k _ hkj
      simp [hkj.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hborder_sum :
      2 * ∑ j : Fin n, Shat (Sum.inl j) (Sum.inr ()) * x j =
        2 * (P.d0 ⬝ᵥ x) + 2 * (∑ i : Fin r, μ i * (P.d i ⬝ᵥ x)) -
          ∑ j : Fin n, ν j * x j + γ ⬝ᵥ x := by
    have hterm : ∑ j : Fin n, 2 * Shat (Sum.inl j) (Sum.inr ()) * x j =
        2 * (P.d0 ⬝ᵥ x) + 2 * (∑ i : Fin r, μ i * (P.d i ⬝ᵥ x)) -
          ∑ j : Fin n, ν j * x j + γ ⬝ᵥ x := by
      calc ∑ j : Fin n, 2 * Shat (Sum.inl j) (Sum.inr ()) * x j
          = ∑ j : Fin n,
              (2 * P.d0 j + 2 * (∑ i : Fin r, μ i * P.d i j) - ν j + γ j) * x j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hdual.2.2.2 j]
        _ = (∑ j : Fin n, 2 * (P.d0 j * x j)) +
              (∑ j : Fin n, 2 * ((∑ i : Fin r, μ i * P.d i j) * x j)) -
              (∑ j : Fin n, ν j * x j) + ∑ j : Fin n, γ j * x j := by
            simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            congr 1; congr 1; congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ by ring
            · refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 2 * (P.d0 ⬝ᵥ x) + 2 * (∑ i : Fin r, μ i * (P.d i ⬝ᵥ x)) -
              ∑ j : Fin n, ν j * x j + γ ⬝ᵥ x := by
            simp only [← Finset.mul_sum, dotProduct]
            congr 1; congr 1; congr 1; congr 1
            calc ∑ j : Fin n, (∑ i : Fin r, μ i * P.d i j) * x j
                = ∑ j : Fin n, ∑ i : Fin r, μ i * (P.d i j * x j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = ∑ i : Fin r, ∑ j : Fin n, μ i * (P.d i j * x j) := Finset.sum_comm
              _ = ∑ i : Fin r, μ i * ∑ j : Fin n, P.d i j * x j := by
                  refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    calc 2 * ∑ j : Fin n, Shat (Sum.inl j) (Sum.inr ()) * x j
        = ∑ j : Fin n, 2 * Shat (Sum.inl j) (Sum.inr ()) * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * (P.d0 ⬝ᵥ x) + 2 * (∑ i : Fin r, μ i * (P.d i ⬝ᵥ x)) -
            ∑ j : Fin n, ν j * x j + γ ⬝ᵥ x := hterm
  have htr := trace_blockBorder_transpose_mul hX x hShat_symm
  rw [hS11, frobInner_add_left, frobInner_add_left, frobInner_sum_left, hdiag_frob, hborder_sum]
    at htr
  have hsumA : ∑ i : Fin r, frobInner (μ i • P.A i) X =
      ∑ i : Fin r, μ i * frobInner (P.A i) X :=
    Finset.sum_congr rfl fun i _ ↦ frobInner_smul_left (μ i) (P.A i) X
  have hsum_slack :
      ∑ i : Fin r, μ i * (P.b i - (frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x))) =
        (∑ i : Fin r, μ i * P.b i) -
          (∑ i : Fin r, μ i * frobInner (P.A i) X) -
          ∑ i : Fin r, μ i * (2 * (P.d i ⬝ᵥ x)) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hsum_d : 2 * (∑ i : Fin r, μ i * (P.d i ⬝ᵥ x)) =
      ∑ i : Fin r, μ i * (2 * (P.d i ⬝ᵥ x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hgamma_sub : γ ⬝ᵥ (xL - x) = γ ⬝ᵥ xL - γ ⬝ᵥ x := by
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [BQCQP.bsdpObj_def, BQCQP.borderDualObj_def, htr, hsumA, hsum_slack, hsum_d, hgamma_sub]
  ring

/-- **Weak duality for the bordered inner dual `DSDP(x^L)`**: if `(X, x)` is `SOC(𝒮, 𝒯)`-feasible
with `x = xL` and `(μ, ν, γ, Shat)` is bordered dual-feasible with `Shat ∈ 𝒯`, then
`P.borderDualObj xL μ γ Shat ≤ P.bsdpObj X x`. -/
theorem BQCQP.border_weak_duality {n r q : ℕ} (P : BQCQP n r q)
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    {X : Matrix (Fin n) (Fin n) ℝ} {x xL : Fin n → ℝ}
    (hX : P.IsSOCBSDPFeasible 𝒮 𝒯 X x) (hx_eq : x = xL)
    {μ : Fin r → ℝ} {ν γ : Fin n → ℝ} {Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hShat : Shat ∈ 𝒯) (hdual : P.IsBorderDualFeasible μ ν γ Shat) :
    P.borderDualObj xL μ γ Shat ≤ P.bsdpObj X x := by
  have hgap := P.border_duality_gap_eq hX.1 (xL := xL) hX.2.2.2.1 hdual
  have htr : 0 ≤ ((Matrix.blockBorder X x 1)ᵀ * Shat).trace := hX.2.2.2.2.2.2 Shat hShat
  have hsum : 0 ≤ ∑ i : Fin r, μ i * (P.b i - (frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x))) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdual.1 i) ?_
    linarith [hX.2.1 i]
  have hgam : γ ⬝ᵥ (xL - x) = 0 := by simp [hx_eq]
  linarith

/-- **Unconditional existence of a strong-dual bordered certificate for every `BSDP`-feasible
iterate**: for any `P : BQCQP n r q` and any `BSDP`-feasible pair `(X', x')` (hence
`X' = x' x'ᵀ`), there exist `(μ, ν, γ, Shat)` with `P.IsBorderDualFeasible μ ν γ Shat` and
`P.borderDualObj x' μ γ Shat = P.bsdpObj X' x'`. -/
theorem BQCQP.exists_borderDual_strong_duality {n r q : ℕ} (P : BQCQP n r q)
    {X' : Matrix (Fin n) (Fin n) ℝ} {x' : Fin n → ℝ}
    (hX' : P.IsBSDPFeasible X' x') :
    ∃ (μ : Fin r → ℝ) (ν γ : Fin n → ℝ) (Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      P.IsBorderDualFeasible μ ν γ Shat ∧
        P.borderDualObj x' μ γ Shat = P.bsdpObj X' x' := by
  let R : Fin n → ℝ := fun j ↦ ∑ k : Fin n, |P.C j k|
  let M : Matrix (Fin n) (Fin n) ℝ := P.C + Matrix.diagonal R
  let μ : Fin r → ℝ := 0
  let ν : Fin n → ℝ := R
  let w : Fin n → ℝ := -(M *ᵥ x')
  let c : ℝ := x' ⬝ᵥ (M *ᵥ x')
  let Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.blockBorder M w c
  let γ : Fin n → ℝ := fun j ↦ ν j - 2 * P.d0 j + 2 * w j
  have hM_symm : M.IsSymm := P.hC.add (Matrix.isSymm_diagonal R)
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM_symm, fun u ↦ ?_⟩
    have hquad : star u ⬝ᵥ (M *ᵥ u) =
        (∑ j : Fin n, ∑ k : Fin n, P.C j k * u j * u k) +
          ∑ j : Fin n, ∑ k : Fin n, |P.C j k| * u j ^ 2 := by
      calc star u ⬝ᵥ (M *ᵥ u)
          = ∑ j : Fin n, u j * ∑ k : Fin n, (P.C j k + Matrix.diagonal R j k) * u k := rfl
        _ = ∑ j : Fin n, (∑ k : Fin n, u j * (P.C j k * u k) +
              ∑ k : Fin n, u j * (Matrix.diagonal R j k * u k)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ j : Fin n, ∑ k : Fin n, P.C j k * u j * u k) +
              ∑ j : Fin n, ∑ k : Fin n, u j * (Matrix.diagonal R j k * u k) := by
            rw [Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · calc u j * (Matrix.diagonal R j j * u j)
                  = u j * ((∑ k : Fin n, |P.C j k|) * u j) := by
                    rw [Matrix.diagonal_apply_eq]
                _ = u j * (∑ k : Fin n, |P.C j k| * u j) := by
                    rw [Finset.sum_mul]
                _ = ∑ k : Fin n, u j * (|P.C j k| * u j) :=
                    Finset.mul_sum Finset.univ (fun k ↦ |P.C j k| * u j) (u j)
                _ = ∑ k : Fin n, |P.C j k| * u j ^ 2 :=
                    Finset.sum_congr rfl fun k _ ↦ by ring
            · intro k _ hkj; simp [Matrix.diagonal_apply_ne _ hkj.symm]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hswap : (∑ j : Fin n, ∑ k : Fin n, |P.C j k| * u k ^ 2) =
        ∑ j : Fin n, ∑ k : Fin n, |P.C j k| * u j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [P.hC.apply j k]
    have hdiag_dom :
        star u ⬝ᵥ (M *ᵥ u) =
          (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
            (|P.C j k| * (u j ^ 2 + u k ^ 2) + 2 * P.C j k * u j * u k) := by
      calc star u ⬝ᵥ (M *ᵥ u)
          = (∑ j : Fin n, ∑ k : Fin n, P.C j k * u j * u k) +
              (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n, |P.C j k| * u j ^ 2) +
              (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n, |P.C j k| * u k ^ 2) := by
            rw [hquad, hswap]; ring
        _ = (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
              (|P.C j k| * (u j ^ 2 + u k ^ 2) + 2 * P.C j k * u j * u k) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiag_dom]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
    rcases le_total 0 (P.C j k) with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
      nlinarith [sq_nonneg (u j + u k)]
    · rw [abs_of_nonpos hnonpos]
      nlinarith [sq_nonneg (u j - u k)]
  have hShat_psd : Shat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hShat_symm : Shat.IsSymm :=
      (Matrix.isSymm_blockBorder_iff M w c).mpr hM_symm
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hShat_symm, fun z ↦ ?_⟩
    set u : Fin n → ℝ := fun j ↦ z (Sum.inl j)
    set s : ℝ := z (Sum.inr ())
    set y : Fin n → ℝ := fun j ↦ u j - s * x' j
    have hz_split : z = Sum.elim u (fun _ ↦ s) := by
      ext x
      rcases x with j | ⟨⟩ <;> rfl
    have hMy_symm : u ⬝ᵥ (M *ᵥ x') = x' ⬝ᵥ (M *ᵥ u) := by
      calc u ⬝ᵥ (M *ᵥ x') = (u ᵥ* M) ⬝ᵥ x' := Matrix.dotProduct_mulVec u M x'
        _ = (Mᵀ *ᵥ u) ⬝ᵥ x' := by rw [← Matrix.mulVec_transpose]
        _ = (M *ᵥ u) ⬝ᵥ x' := by rw [hM_symm.eq]
        _ = x' ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
    have hy_quad : y ⬝ᵥ (M *ᵥ y) =
        u ⬝ᵥ (M *ᵥ u) + 2 * s * (w ⬝ᵥ u) + s ^ 2 * c := by
      have hMy : M *ᵥ y = M *ᵥ u - s • (M *ᵥ x') := by
        ext j
        calc (M *ᵥ y) j = ∑ k : Fin n, M j k * (u k - s * x' k) := rfl
          _ = ∑ k : Fin n, (M j k * u k - s * (M j k * x' k)) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (M *ᵥ u - s • (M *ᵥ x')) j := by
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
                Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hMy]
      have hw_u : w ⬝ᵥ u = -(u ⬝ᵥ (M *ᵥ x')) := by
        calc w ⬝ᵥ u = ∑ i : Fin n, w i * u i := rfl
          _ = ∑ i : Fin n, -(u i * (M *ᵥ x') i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                have hwi : w i = -((M *ᵥ x') i) := rfl
                rw [hwi]
                ring
          _ = -∑ i : Fin n, u i * (M *ᵥ x') i :=
              Finset.sum_neg_distrib (f := fun i ↦ u i * (M *ᵥ x') i)
          _ = -(u ⬝ᵥ (M *ᵥ x')) := rfl
      calc y ⬝ᵥ (M *ᵥ u - s • (M *ᵥ x'))
          = ∑ i : Fin n, (u i - s * x' i) * ((M *ᵥ u) i - s * (M *ᵥ x') i) := rfl
        _ = (∑ i : Fin n, u i * (M *ᵥ u) i) - s * (∑ i : Fin n, u i * (M *ᵥ x') i) -
              s * (∑ i : Fin n, x' i * (M *ᵥ u) i) + s ^ 2 * (∑ i : Fin n, x' i * (M *ᵥ x') i) := by
            calc ∑ i : Fin n, (u i - s * x' i) * ((M *ᵥ u) i - s * (M *ᵥ x') i)
                = ∑ i : Fin n, (u i * (M *ᵥ u) i - s * (u i * (M *ᵥ x') i) -
                    s * (x' i * (M *ᵥ u) i) + s ^ 2 * (x' i * (M *ᵥ x') i)) :=
                  Finset.sum_congr rfl fun i _ ↦ by ring
              _ = _ := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = u ⬝ᵥ (M *ᵥ u) - s * (u ⬝ᵥ (M *ᵥ x')) - s * (x' ⬝ᵥ (M *ᵥ u)) + s ^ 2 * c := rfl
        _ = u ⬝ᵥ (M *ᵥ u) + 2 * s * (w ⬝ᵥ u) + s ^ 2 * c := by
            rw [hw_u, hMy_symm]
            ring
    calc star z ⬝ᵥ (Shat *ᵥ z)
        = Sum.elim u (fun _ ↦ s) ⬝ᵥ (Matrix.blockBorder M w c *ᵥ Sum.elim u (fun _ ↦ s)) := by
          rw [← hz_split]; rfl
      _ = u ⬝ᵥ (M *ᵥ u) + 2 * s * (w ⬝ᵥ u) + s ^ 2 * c :=
          Matrix.dotProduct_blockBorder_mulVec M w c u s
      _ = y ⬝ᵥ (M *ᵥ y) := hy_quad.symm
      _ ≥ 0 := Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd |>.2 y
  have hfeas : P.IsBorderDualFeasible μ ν γ Shat := by
    refine ⟨fun _ ↦ le_rfl, hShat_psd, fun j k ↦ ?_, fun j ↦ ?_⟩
    · change (P.C + (∑ i : Fin r, μ i • P.A i) + Matrix.diagonal ν) j k =
        Matrix.blockBorder M w c (Sum.inl j) (Sum.inl k)
      have hsum0 : (∑ i : Fin r, μ i • P.A i) = 0 := by simp [μ]
      rw [hsum0, add_zero, Matrix.blockBorder_apply_inl_inl]
    · change 2 * P.d0 j + 2 * (∑ i : Fin r, μ i * P.d i j) - ν j + γ j =
        2 * Matrix.blockBorder M w c (Sum.inl j) (Sum.inr ())
      have hsum0 : (∑ i : Fin r, μ i * P.d i j) = 0 := by simp [μ]
      rw [hsum0, Matrix.blockBorder_apply_inl_inr]
      dsimp only [γ]
      ring
  have hX'_eq : X' = Matrix.vecMulVec x' x' := P.eq_vecMulVec_of_isBSDPFeasible hX'
  have hx_bin : UnitCommitment.IsBinaryVec x' := hX'.2.2.2.2
  have hdiag_nu : ν ⬝ᵥ x' = x' ⬝ᵥ (Matrix.diagonal ν *ᵥ x') := by
    calc ν ⬝ᵥ x' = ∑ j : Fin n, ν j * x' j := rfl
      _ = ∑ j : Fin n, ν j * x' j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases (UnitCommitment.isBinaryVec_iff x').mp hx_bin j with hj0 | hj1
          · rw [hj0]; ring
          · rw [hj1]; ring
      _ = ∑ j : Fin n, x' j * (Matrix.diagonal ν *ᵥ x') j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hrow : (Matrix.diagonal ν *ᵥ x') j = ν j * x' j := by
            change ∑ k : Fin n, Matrix.diagonal ν j k * x' k = ν j * x' j
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Matrix.diagonal_apply_ne _ hkj.symm]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
          rw [hrow]
          ring
  have hfrob_C : frobInner P.C X' = x' ⬝ᵥ (P.C *ᵥ x') := by
    rw [hX'_eq, frobInner_vecMulVec P.hC]
  have hobj : P.borderDualObj x' μ γ Shat = P.bsdpObj X' x' := by
    rw [BQCQP.borderDualObj_def, BQCQP.bsdpObj_def, hfrob_C]
    change -(∑ i : Fin r, μ i * P.b i) - γ ⬝ᵥ x' -
      Matrix.blockBorder M w c (Sum.inr ()) (Sum.inr ()) =
      x' ⬝ᵥ (P.C *ᵥ x') + 2 * (P.d0 ⬝ᵥ x')
    rw [Matrix.blockBorder_apply_inr_inr]
    have hmu0 : (∑ i : Fin r, μ i * P.b i) = 0 := by simp [μ]
    have hgam_dot : γ ⬝ᵥ x' = ν ⬝ᵥ x' - 2 * (P.d0 ⬝ᵥ x') + 2 * (w ⬝ᵥ x') := by
      calc γ ⬝ᵥ x'
          = ∑ j : Fin n, (ν j * x' j - 2 * (P.d0 j * x' j) + 2 * (w j * x' j)) :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp only [γ]; ring
        _ = ν ⬝ᵥ x' - 2 * (P.d0 ⬝ᵥ x') + 2 * (w ⬝ᵥ x') := by
            simp only [dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hw_dot : w ⬝ᵥ x' = -(x' ⬝ᵥ (M *ᵥ x')) := by
      calc w ⬝ᵥ x' = ∑ j : Fin n, w j * x' j := rfl
        _ = ∑ j : Fin n, -(x' j * (M *ᵥ x') j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              have hwj : w j = -((M *ᵥ x') j) := rfl
              rw [hwj]
              ring
        _ = -∑ j : Fin n, x' j * (M *ᵥ x') j :=
            Finset.sum_neg_distrib (f := fun j ↦ x' j * (M *ᵥ x') j)
        _ = -(x' ⬝ᵥ (M *ᵥ x')) := rfl
    have hMC : x' ⬝ᵥ (Matrix.diagonal ν *ᵥ x') =
        x' ⬝ᵥ (M *ᵥ x') - x' ⬝ᵥ (P.C *ᵥ x') := by
      have hsub : Matrix.diagonal ν = M - P.C := by simp [M, ν]
      rw [hsub, Matrix.sub_mulVec, dotProduct_sub]
    rw [hmu0, hgam_dot, hdiag_nu, hMC, hw_dot]
    dsimp only [c]
    ring
  exact ⟨μ, ν, γ, Shat, hfeas, hobj⟩

/-- **Finite-convergence duality lemma for `SOC(𝒮, 𝒯)`**: if `Shat ∈ 𝒯` is an optimal dual
solution of `DSDP(x')` matching the inner primal objective `P.bsdpObj X' x'` for a `BSDP`-feasible
pair `(X', x')`, and `(Xbar, xbar)` is `SOC(𝒮, 𝒯)`-optimal with `xbar = x'`, then
`P.bsdpObj X' x' = P.bsdpObj Xbar xbar` and `(X', x')` is globally optimal for `BSDP`. -/
theorem BQCQP.lemma_1_soc_bsdp {n r q : ℕ} (P : BQCQP n r q)
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {X' Xbar : Matrix (Fin n) (Fin n) ℝ} {x' xbar : Fin n → ℝ} (hx_eq : xbar = x')
    {μ : Fin r → ℝ} {ν γ : Fin n → ℝ} {Shat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hShat : Shat ∈ 𝒯) (hdual : P.IsBorderDualFeasible μ ν γ Shat)
    (hsd : P.borderDualObj x' μ γ Shat = P.bsdpObj X' x')
    (hX' : P.IsBSDPFeasible X' x') (hXbar : P.IsSOCBSDPOptimal 𝒮 𝒯 Xbar xbar) :
    P.bsdpObj X' x' = P.bsdpObj Xbar xbar ∧ P.IsBSDPOptimal X' x' := by
  have hweak : P.borderDualObj x' μ γ Shat ≤ P.bsdpObj Xbar xbar :=
    P.border_weak_duality hXbar.1 hx_eq hShat hdual
  have hlower : P.bsdpObj Xbar xbar ≤ P.bsdpObj X' x' :=
    soc_bsdp_lower_bound_bsdp h𝒯 hXbar hX'
  have heq : P.bsdpObj X' x' = P.bsdpObj Xbar xbar := by linarith
  refine ⟨heq, hX', fun Y y hY ↦ ?_⟩
  rw [heq]
  exact soc_bsdp_lower_bound_bsdp h𝒯 hXbar hY

end BorderDual

/-! ### 2. Spectral initialization (Steps 1–3) and Algorithm 2 -/

section Alg2Convergence

/-- Spectral initialization condition (Steps 1–3 of Algorithms 2 and 3): `𝒮` is the set of
columns of an orthogonal matrix `Q` simultaneously diagonalizing `P.C` and a commuting constraint
aggregation `commutingAgg P.A q2` whose support is disjoint from a multiplier `q1` satisfying
`commutingAgg P.A q1 = 1`. -/
def BQCQP.IsSpectralInitSet {n r q : ℕ} (P : BQCQP n r q) (𝒮 : Set (Fin n → ℝ)) : Prop :=
  ∃ (q1 q2 : Fin r → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (dC dA2 : Fin n → ℝ),
    commutingAgg P.A q1 = 1 ∧
    (∀ i : Fin r, q1 i = 0 ∨ q2 i = 0) ∧
    IsCommutingAggFeasible P.C P.A q2 ∧
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    Qᵀ * P.C * Q = Matrix.diagonal dC ∧
    Qᵀ * commutingAgg P.A q2 * Q = Matrix.diagonal dA2 ∧
    𝒮 = Set.range (fun j : Fin n ↦ fun k : Fin n ↦ Q k j)

lemma BQCQP.isSpectralInitSet_def {n r q : ℕ} (P : BQCQP n r q) (𝒮 : Set (Fin n → ℝ)) :
    P.IsSpectralInitSet 𝒮 =
      (∃ (q1 q2 : Fin r → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (dC dA2 : Fin n → ℝ),
        commutingAgg P.A q1 = 1 ∧
        (∀ i : Fin r, q1 i = 0 ∨ q2 i = 0) ∧
        IsCommutingAggFeasible P.C P.A q2 ∧
        Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        Qᵀ * P.C * Q = Matrix.diagonal dC ∧
        Qᵀ * commutingAgg P.A q2 * Q = Matrix.diagonal dA2 ∧
        𝒮 = Set.range (fun j : Fin n ↦ fun k : Fin n ↦ Q k j)) := rfl

@[simp, grind =] lemma BQCQP.isSpectralInitSet_iff {n r q : ℕ} (P : BQCQP n r q)
    (𝒮 : Set (Fin n → ℝ)) :
    P.IsSpectralInitSet 𝒮 ↔
      ∃ (q1 q2 : Fin r → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (dC dA2 : Fin n → ℝ),
        commutingAgg P.A q1 = 1 ∧
        (∀ i : Fin r, q1 i = 0 ∨ q2 i = 0) ∧
        IsCommutingAggFeasible P.C P.A q2 ∧
        Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        Qᵀ * P.C * Q = Matrix.diagonal dC ∧
        Qᵀ * commutingAgg P.A q2 * Q = Matrix.diagonal dA2 ∧
        𝒮 = Set.range (fun j : Fin n ↦ fun k : Fin n ↦ Q k j) := .rfl

/-- Existence of a valid spectral initialization cut set `𝒮` whenever `I` lies in the span of
`P.A` (taking `q2 = 0` as a fallback solution to `\eqref{prog_commute}`). -/
theorem BQCQP.exists_spectralInitSet {n r q : ℕ} (P : BQCQP n r q)
    (hq1 : ∃ q1 : Fin r → ℝ, commutingAgg P.A q1 = 1) :
    ∃ 𝒮 : Set (Fin n → ℝ), P.IsSpectralInitSet 𝒮 := by
  obtain ⟨q1, hq1_eq⟩ := hq1
  obtain ⟨Q, hQ, dC, dA2, hC_diag, hA2_diag, -⟩ :=
    exists_simultaneous_eigbasis_of_commute P.hC P.hA (isCommutingAggFeasible_zero P.C P.A)
  exact ⟨Set.range (fun j : Fin n ↦ fun k : Fin n ↦ Q k j),
    q1, 0, Q, dC, dA2, hq1_eq, fun _ ↦ Or.inr rfl, isCommutingAggFeasible_zero P.C P.A,
    hQ, hC_diag, hA2_diag, rfl⟩

/-- Any orthogonal matrix `Q` witnessing `P.IsSpectralInitSet 𝒮` simultaneously diagonalizes
`P.C`, `commutingAgg P.A q1` (`= 1`), and `commutingAgg P.A q2`. -/
theorem BQCQP.IsSpectralInitSet.simultaneous_diag_all {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} (h𝒮 : P.IsSpectralInitSet 𝒮) :
    ∃ (q1 q2 : Fin r → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (dC dA2 : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      Qᵀ * P.C * Q = Matrix.diagonal dC ∧
      Qᵀ * commutingAgg P.A q1 * Q = Matrix.diagonal (fun _ ↦ 1) ∧
      Qᵀ * commutingAgg P.A q2 * Q = Matrix.diagonal dA2 ∧
      𝒮 = Set.range (fun j : Fin n ↦ fun k : Fin n ↦ Q k j) := by
  obtain ⟨q1, q2, Q, dC, dA2, hq1, _, _, hQ, hC_diag, hA2_diag, h𝒮_eq⟩ := h𝒮
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  refine ⟨q1, q2, Q, dC, dA2, hQ, hC_diag, ?_, hA2_diag, h𝒮_eq⟩
  rw [hq1, Matrix.mul_one, hQtQ, Matrix.diagonal_one]

/-- Positive/nonzero scalar rescaling of the cut vectors in `𝒮` leaves `SOC(𝒮, 𝒯)` feasibility
unchanged. -/
theorem BQCQP.isSOCBSDPFeasible_congr_smul {n r q : ℕ} (P : BQCQP n r q)
    {𝒮 𝒮' : Set (Fin n → ℝ)}
    (h1 : ∀ v ∈ 𝒮, ∃ (c : ℝ) (u : Fin n → ℝ), c ≠ 0 ∧ u ∈ 𝒮' ∧ v = c • u)
    (h2 : ∀ u ∈ 𝒮', ∃ (c : ℝ) (v : Fin n → ℝ), c ≠ 0 ∧ v ∈ 𝒮 ∧ u = c • v)
    (𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsSOCBSDPFeasible 𝒮 𝒯 X x ↔ P.IsSOCBSDPFeasible 𝒮' 𝒯 X x := by
  have hquad_smul : ∀ (c : ℝ) (u : Fin n → ℝ),
      (c • u) ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ (c • u)) =
        c ^ 2 * (u ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ u)) := fun c u ↦ by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [BQCQP.isSOCBSDPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h u hu
    obtain ⟨c, v, hc, hv, rfl⟩ := h2 u hu
    rw [hquad_smul]
    exact mul_nonneg (sq_nonneg c) (h v hv)
  · intro h v hv
    obtain ⟨c, u, hc, hu, rfl⟩ := h1 v hv
    rw [hquad_smul]
    exact mul_nonneg (sq_nonneg c) (h u hu)

/-- Finite execution trace of length `M` of Algorithm 2 for
`P : BQCQP n r q` and fixed spectral cut set `𝒮`. -/
structure SpecSocOAIterate {n r q : ℕ} (P : BQCQP n r q) (𝒮 : Set (Fin n → ℝ)) (M : ℕ) where
  /-- Active cut family `𝒯_k` of bordered PSD matrices at iteration `k`. -/
  𝒯 : Fin M → Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
  /-- Outer-approximation matrix iterate `Xbar_k` solving `SOC(𝒮, 𝒯_k)`. -/
  Xbar : Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Outer-approximation binary vector iterate `xbar_k` solving `SOC(𝒮, 𝒯_k)`. -/
  xbar : Fin M → Fin n → ℝ
  /-- Inner-SDP matrix minimizer `X'_k` at iteration `k`. -/
  X' : Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Inner-SDP binary vector `x'_k` matching `xbar_k`. -/
  x' : Fin M → Fin n → ℝ
  /-- Bordered dual inequality multiplier `μ_k`. -/
  μ : Fin M → Fin r → ℝ
  /-- Bordered dual diagonal multiplier `ν_k`. -/
  ν : Fin M → Fin n → ℝ
  /-- Bordered dual fixed-binary multiplier `γ_k` for `x = x'_k`. -/
  γ : Fin M → Fin n → ℝ
  /-- Bordered dual slack matrix cut `Shat_k` generated at iteration `k`. -/
  Shat : Fin M → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ
  /-- All initial bordered cuts in `𝒯_0` are positive semidefinite. -/
  init_psd : ∀ hM : 0 < M, ∀ T ∈ 𝒯 ⟨0, hM⟩, T.PosSemidef
  /-- Cut-set update `𝒯_{k+1} = insert (Shat k) (𝒯 k)`. -/
  step_insert : ∀ (k : ℕ) (hk : k + 1 < M),
    𝒯 ⟨k + 1, hk⟩ = insert (Shat ⟨k, Nat.lt_of_succ_lt hk⟩) (𝒯 ⟨k, Nat.lt_of_succ_lt hk⟩)
  /-- `(Xbar_k, xbar_k)` is optimal for `SOC(𝒮, 𝒯_k)`. -/
  soc_opt : ∀ k : Fin M, P.IsSOCBSDPOptimal 𝒮 (𝒯 k) (Xbar k) (xbar k)
  /-- `(X'_k, x'_k)` is feasible for `BSDP`. -/
  inner_bsdp_feas : ∀ k : Fin M, P.IsBSDPFeasible (X' k) (x' k)
  /-- Inner vector iterate `x'_k` equals `xbar_k`. -/
  inner_match_x : ∀ k : Fin M, x' k = xbar k
  /-- `(μ_k, ν_k, γ_k, Shat_k)` is bordered dual feasible. -/
  dual_feas : ∀ k : Fin M, P.IsBorderDualFeasible (μ k) (ν k) (γ k) (Shat k)
  /-- Strong duality between the inner subproblem and bordered dual at iteration `k`. -/
  strong_duality : ∀ k : Fin M,
    P.borderDualObj (x' k) (μ k) (γ k) (Shat k) = P.bsdpObj (X' k) (x' k)

/-- Every cut matrix in `tr.𝒯 k` along a `SpecSocOAIterate` trace is positive semidefinite. -/
theorem SpecSocOAIterate.posSemidef_𝒯 {n r q M : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} (tr : SpecSocOAIterate P 𝒮 M) :
    ∀ (k : Fin M) {T : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ},
      T ∈ tr.𝒯 k → T.PosSemidef := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact fun T hT ↦ tr.init_psd hk T hT
  | succ k ih =>
    intro T hT
    rw [tr.step_insert k hk] at hT
    rcases Set.mem_insert_iff.mp hT with rfl | hprev
    · exact (tr.dual_feas ⟨k, Nat.lt_of_succ_lt hk⟩).2.1
    · exact ih (Nat.lt_of_succ_lt hk) hprev

/-- Monotonicity of cut sets `tr.𝒯 a ⊆ tr.𝒯 b` for `a ≤ b` along a `SpecSocOAIterate` trace. -/
theorem SpecSocOAIterate.𝒯_mono {n r q M : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} (tr : SpecSocOAIterate P 𝒮 M) {a b : Fin M} (hab : a ≤ b) :
    tr.𝒯 a ⊆ tr.𝒯 b := by
  obtain ⟨k, hk⟩ := a
  obtain ⟨m, hm⟩ := b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  clear hab
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih =>
    have hkd : k + d < M := Nat.lt_of_succ_lt hm
    have hstep : tr.𝒯 ⟨k + d, hkd⟩ ⊆ tr.𝒯 ⟨k + d + 1, hm⟩ := by
      rw [tr.step_insert (k + d) hm]
      exact Set.subset_insert _ _
    exact (ih hkd).trans hstep

/-- **Non-cycling of Algorithm 2**: if `k < m` and `tr.xbar m = tr.xbar k`, then the duality gap
vanishes at step `m` (`P.bsdpObj (tr.X' m) (tr.x' m) = P.bsdpObj (tr.Xbar m) (tr.xbar m)`) and
`(tr.X' m, tr.x' m)` is globally optimal for `BSDP`. -/
theorem alg2_no_cycling {n r q M : ℕ} {P : BQCQP n r q} {𝒮 : Set (Fin n → ℝ)}
    (tr : SpecSocOAIterate P 𝒮 M) {k m : Fin M} (hkm : k < m)
    (hx_eq : tr.xbar m = tr.xbar k) :
    P.bsdpObj (tr.X' m) (tr.x' m) = P.bsdpObj (tr.Xbar m) (tr.xbar m) ∧
      P.IsBSDPOptimal (tr.X' m) (tr.x' m) := by
  have hk1_lt : k.1 + 1 < M := Nat.lt_of_le_of_lt hkm m.2
  have hShat_mem : tr.Shat k ∈ tr.𝒯 m := by
    have h1 : tr.Shat k ∈ tr.𝒯 ⟨k.1 + 1, hk1_lt⟩ := by
      rw [tr.step_insert k.1 hk1_lt]; exact Set.mem_insert _ _
    exact tr.𝒯_mono (Nat.succ_le_of_lt hkm) h1
  have hx_m_k : tr.x' m = tr.x' k := by
    rw [tr.inner_match_x m, tr.inner_match_x k, hx_eq]
  have hX'_m_k : tr.X' m = tr.X' k := by
    rw [P.eq_vecMulVec_of_isBSDPFeasible (tr.inner_bsdp_feas m),
      P.eq_vecMulVec_of_isBSDPFeasible (tr.inner_bsdp_feas k), hx_m_k]
  have hsd_m :
      P.borderDualObj (tr.x' m) (tr.μ k) (tr.γ k) (tr.Shat k) = P.bsdpObj (tr.X' m) (tr.x' m) := by
    rw [hX'_m_k, hx_m_k]
    exact tr.strong_duality k
  exact P.lemma_1_soc_bsdp (fun T hT ↦ tr.posSemidef_𝒯 m hT) (tr.inner_match_x m).symm hShat_mem
    (tr.dual_feas k) hsd_m (tr.inner_bsdp_feas m) (tr.soc_opt m)

/-- **Finite `2^n` termination bound for Algorithm 2**: if `0 ≤ ε` and every iteration `k : Fin M`
has duality gap strictly exceeding `ε`, then `M ≤ 2 ^ n`. -/
theorem alg2_finite_termination {n r q M : ℕ} {P : BQCQP n r q} {𝒮 : Set (Fin n → ℝ)}
    (tr : SpecSocOAIterate P 𝒮 M) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : ∀ k : Fin M, ε < |P.bsdpObj (tr.X' k) (tr.x' k) - P.bsdpObj (tr.Xbar k) (tr.xbar k)|) :
    M ≤ 2 ^ n := by
  let f : Fin M → (Fin n → Bool) := fun k i ↦ decide (tr.xbar k i = 1)
  have hinj : Function.Injective f := by
    intro k m hkm
    by_contra hne
    have hx_eq_of_f : ∀ a b : Fin M, f a = f b → tr.xbar b = tr.xbar a := by
      intro a b hab
      ext i
      have hbi : decide (tr.xbar a i = 1) = decide (tr.xbar b i = 1) := congrFun hab i
      rcases (UnitCommitment.isBinaryVec_iff (tr.xbar a)).mp (tr.soc_opt a).1.2.2.2.2.1 i with
        ha0 | ha1 <;>
      rcases (UnitCommitment.isBinaryVec_iff (tr.xbar b)).mp (tr.soc_opt b).1.2.2.2.2.1 i with
        hb0 | hb1
      · rw [ha0, hb0]
      · simp [ha0, hb1] at hbi
      · simp [ha1, hb0] at hbi
      · rw [ha1, hb1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := hgap m
      rw [(alg2_no_cycling tr hlt (hx_eq_of_f k m hkm)).1, sub_self, abs_zero] at hm
      linarith
    · have hk := hgap k
      rw [(alg2_no_cycling tr hgt (hx_eq_of_f m k hkm.symm)).1, sub_self, abs_zero] at hk
      linarith
  have hcard : Fintype.card (Fin M) ≤ Fintype.card (Fin n → Bool) :=
    Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using hcard

/-- Any `SpecSocOAIterate` trace of length strictly exceeding `2 ^ n` reaches the stopping
criterion `|P.bsdpObj (tr.X' k) (tr.x' k) - P.bsdpObj (tr.Xbar k) (tr.xbar k)| ≤ ε` for any
`ε ≥ 0`. -/
theorem alg2_terminates_within_bound {n r q M : ℕ} {P : BQCQP n r q} {𝒮 : Set (Fin n → ℝ)}
    (tr : SpecSocOAIterate P 𝒮 M) {ε : ℝ} (hε : 0 ≤ ε) (hM : 2 ^ n < M) :
    ∃ k : Fin M, |P.bsdpObj (tr.X' k) (tr.x' k) - P.bsdpObj (tr.Xbar k) (tr.xbar k)| ≤ ε := by
  by_contra h
  push Not at h
  exact absurd (alg2_finite_termination tr hε h) (not_le.mpr hM)

end Alg2Convergence

/-! ### 3. Algorithm 3 `ε`-threshold spectral lazy-cut separation -/

section Alg3LazyCut

/-- **`ε`-threshold spectral lazy-cut separation in `SOC(𝒮, 𝒯)` (Algorithm 3)**: if `(X, x)` is
`SOC(𝒮, 𝒯)`-feasible, `0 ≤ ε`, and either `X` or `X - x xᵀ` has an eigenvalue strictly below `-ε`,
then there exists a unit eigenvector `w` (`w ⬝ᵥ w = 1`) cutting off `(X, x)` from
`SOC(insert w 𝒮, 𝒯)` while preserving every `BSDP`-feasible solution (whenever every `T ∈ 𝒯`
is positive semidefinite). -/
theorem soc_bsdp_lazy_cut_of_eigenvalue_lt_neg {n r q : ℕ} {P : BQCQP n r q}
    {𝒮 : Set (Fin n → ℝ)} {𝒯 : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hX : P.IsSOCBSDPFeasible 𝒮 𝒯 X x) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub_symm : (X - Matrix.vecMulVec x x).IsSymm :=
      hX.1.sub (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]))
    (hlt : (∃ i : Fin n, (Matrix.isHermitian_iff_isSymm.mpr hX.1).eigenvalues i < -ε) ∨
      (∃ i : Fin n, (Matrix.isHermitian_iff_isSymm.mpr hsub_symm).eigenvalues i < -ε)) :
    ∃ w : Fin n → ℝ,
      w ⬝ᵥ w = 1 ∧
      ¬ P.IsSOCBSDPFeasible (insert w 𝒮) 𝒯 X x ∧
      (∀ X' x', P.IsBSDPFeasible X' x' → P.IsSOCBSDPFeasible (insert w 𝒮) 𝒯 X' x') := by
  rcases hlt with hltX | hltSchur
  · obtain ⟨lam, w, _, hlam, hw1, _, hquad, _⟩ :=
      spectral_lazy_cut_of_eigenvalue_lt_neg hX.1 hε hltX
    refine ⟨w, hw1, fun hins ↦ ?_, fun X' x' hX' ↦ isSOCBSDPFeasible_of_isBSDPFeasible h𝒯 hX'⟩
    have hcut := hins.2.2.2.2.2.1 w (Set.mem_insert w 𝒮)
    rw [Matrix.sub_mulVec, dotProduct_sub] at hcut
    have hvv : w ⬝ᵥ (Matrix.vecMulVec x x *ᵥ w) = (w ⬝ᵥ x) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, hvv] at hcut
    linarith [sq_nonneg (w ⬝ᵥ x)]
  · obtain ⟨lam, w, _, hlam, hw1, _, hquad, _⟩ :=
      spectral_lazy_cut_of_eigenvalue_lt_neg hsub_symm hε hltSchur
    refine ⟨w, hw1, fun hins ↦ ?_, fun X' x' hX' ↦ isSOCBSDPFeasible_of_isBSDPFeasible h𝒯 hX'⟩
    have hcut := hins.2.2.2.2.2.1 w (Set.mem_insert w 𝒮)
    linarith

end Alg3LazyCut

/-! ### 4. Concrete `Fin 2` non-vacuity witnesses -/

section Witnesses

/-- Concrete non-degenerate `BQCQP 2 1 1` instance for the `Fin 2` Algorithm 2 witness, with
`C = !![1, 1; 1, 1]`, `d0 = ![-2, -2]`, `A₀ = !![0, -1; -1, 0]`, `d₀ = 0`, `b₀ = 0`,
`D = !![1, -1]`, and `t = ![0]`. -/
def alg2WitnessBqcqp : BQCQP 2 1 1 where
  C := !![1, 1; 1, 1]
  hC := by ext i j; fin_cases i <;> fin_cases j <;> simp
  d0 := ![-2, -2]
  A := fun _ ↦ !![0, -1; -1, 0]
  hA := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
  d := fun _ ↦ ![0, 0]
  b := fun _ ↦ 0
  D := !![1, -1]
  t := ![0]

private lemma alg2Witness_Xopt_eq :
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.vecMulVec ![1, 1] ![1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec_apply]

private lemma alg2Witness_Shat0_psd :
    (Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4).PosSemidef := by
  let v : Fin 2 ⊕ Unit → ℝ := Sum.elim ![1, 1] (fun _ ↦ -2)
  have hS_eq :
      Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4 =
        Matrix.vecMulVec v v := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · fin_cases i <;> fin_cases j <;> norm_num [v, Matrix.vecMulVec_apply]
    · fin_cases i <;> norm_num [v, Matrix.vecMulVec_apply]
    · fin_cases j <;> norm_num [v, Matrix.vecMulVec_apply]
    · norm_num [v, Matrix.vecMulVec_apply]
  rw [hS_eq]
  exact Matrix.posSemidef_vecMulVec_self v

private lemma alg2Witness_dual_feas :
    alg2WitnessBqcqp.IsBorderDualFeasible ![0] ![0, 0] ![0, 0]
      (Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4) := by
  refine ⟨fun i ↦ by fin_cases i; norm_num, alg2Witness_Shat0_psd, fun j k ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> fin_cases k <;>
      norm_num [alg2WitnessBqcqp, Fin.sum_univ_one, Matrix.diagonal_apply]
  · fin_cases j <;> norm_num [alg2WitnessBqcqp, Fin.sum_univ_one]

private lemma alg2Witness_inner_bsdp_feas :
    alg2WitnessBqcqp.IsBSDPFeasible !![1, 1; 1, 1] ![1, 1] := by
  rw [alg2Witness_Xopt_eq, alg2WitnessBqcqp.isBSDPFeasible_vecMulVec_iff]
  refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ Or.inr (by fin_cases i <;> rfl),
    fun i ↦ ?_, ?_⟩
  · fin_cases i; norm_num [alg2WitnessBqcqp, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · ext i; fin_cases i; norm_num [alg2WitnessBqcqp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma alg2Witness_soc_opt0 :
    alg2WitnessBqcqp.IsSOCBSDPOptimal {![1, -1]} ∅ 1 ![1, 1] := by
  have hfeas0 : alg2WitnessBqcqp.IsSOCBSDPFeasible {![1, -1]} ∅ 1 ![1, 1] := by
    refine ⟨Matrix.isSymm_one, fun i ↦ ?_, ?_, ?_, ?_, ?_, fun _ hT ↦ False.elim hT⟩
    · fin_cases i; rw [frobInner_eq_sum]
      norm_num [alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i; norm_num [alg2WitnessBqcqp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp
    · exact (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ Or.inr (by fin_cases i <;> rfl)
    · intro v hv; rcases hv with rfl
      norm_num [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  refine ⟨hfeas0, fun X' x' hX' ↦ ?_⟩
  have hdiag : X' 0 0 = x' 0 ∧ X' 1 1 = x' 1 :=
    ⟨congrFun hX'.2.2.2.1 0, congrFun hX'.2.2.2.1 1⟩
  have h01 : X' 1 0 = X' 0 1 := hX'.1.apply 0 1
  have hA0 := hX'.2.1 0
  rw [frobInner_eq_sum] at hA0
  norm_num [alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two, h01] at hA0
  have hDx : x' 0 = x' 1 := by
    have h0 := congrFun hX'.2.2.1 0
    norm_num [alg2WitnessBqcqp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith
  have hx1_le : x' 1 ≤ 1 := hX'.2.2.2.2.1.le_one 1
  have hobj_X' : alg2WitnessBqcqp.bsdpObj X' x' = 2 * X' 0 1 - 6 * x' 1 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    norm_num [alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two, hdiag.1, hdiag.2, h01, hDx]
    ring
  have hobj_1 : alg2WitnessBqcqp.bsdpObj 1 ![1, 1] = -6 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    norm_num [alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two]
  linarith

private lemma alg2Witness_soc_opt1 :
    alg2WitnessBqcqp.IsSOCBSDPOptimal {![1, -1]}
      {Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4}
      !![1, 1; 1, 1] ![1, 1] := by
  have hpsd_set :
      ∀ T ∈ ({Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4} :
          Set (Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ)), T.PosSemidef := by
    rintro T rfl
    exact alg2Witness_Shat0_psd
  have hfeas : alg2WitnessBqcqp.IsSOCBSDPFeasible {![1, -1]}
      {Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4}
      !![1, 1; 1, 1] ![1, 1] :=
    isSOCBSDPFeasible_of_isBSDPFeasible hpsd_set alg2Witness_inner_bsdp_feas
  refine ⟨hfeas, fun X' x' hX' ↦ ?_⟩
  have hweak := alg2WitnessBqcqp.border_weak_duality hX' rfl rfl alg2Witness_dual_feas
  have hdual_val :
      alg2WitnessBqcqp.borderDualObj x' ![0] ![0, 0]
        (Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4) = -4 := by
    rw [BQCQP.borderDualObj_def, Fin.sum_univ_one]
    norm_num [alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two]
  have hprimal_val : alg2WitnessBqcqp.bsdpObj !![1, 1; 1, 1] ![1, 1] = -4 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    norm_num [alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two]
  linarith

/-- Concrete 2-step `SpecSocOAIterate` trace on `alg2WitnessBqcqp` with `𝒮 = {![1, -1]}`. -/
noncomputable def alg2WitnessTrace : SpecSocOAIterate alg2WitnessBqcqp {![1, -1]} 2 where
  𝒯 := ![∅, {Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4}]
  Xbar := ![1, !![1, 1; 1, 1]]
  xbar := ![![1, 1], ![1, 1]]
  X' := ![!![1, 1; 1, 1], !![1, 1; 1, 1]]
  x' := ![![1, 1], ![1, 1]]
  μ := ![![0], ![0]]
  ν := ![![0, 0], ![0, 0]]
  γ := ![![0, 0], ![0, 0]]
  Shat := ![Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4,
    Matrix.blockBorder (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![-2, -2] 4]
  init_psd := fun _ _ hT ↦ False.elim hT
  step_insert := fun k hk ↦ by
    rcases k with _ | k
    · ext T; simp
    · omega
  soc_opt := fun k ↦ by
    fin_cases k
    · exact alg2Witness_soc_opt0
    · exact alg2Witness_soc_opt1
  inner_bsdp_feas := fun k ↦ by fin_cases k <;> exact alg2Witness_inner_bsdp_feas
  inner_match_x := fun k ↦ by fin_cases k <;> rfl
  dual_feas := fun k ↦ by fin_cases k <;> exact alg2Witness_dual_feas
  strong_duality := fun k ↦ by
    fin_cases k <;>
    · rw [BQCQP.borderDualObj_def, BQCQP.bsdpObj_def, frobInner_eq_sum, Fin.sum_univ_one]
      norm_num [alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two]

/-- **Concrete `Fin 2` non-vacuity witness for Algorithm 2 (`alg2_fin_two_witness`)**:
on `alg2WitnessBqcqp` with `𝒮 = {![1, -1]}` and `𝒯₀ = ∅`, `alg2WitnessTrace` has initial
relaxation objective `-6`, inner `BSDP` objective `-4` (gap `2`), repeats
`xbar 1 = xbar 0 = ![1, 1]` after inserting `Shat₀ = blockBorder !![1, 1; 1, 1] ![-2, -2] 4`,
closes the gap to `0` at step `1`, and certifies global `BSDP` optimality via
`alg2_no_cycling`. -/
theorem alg2_fin_two_witness :
    alg2WitnessTrace.𝒯 0 = ∅ ∧
      alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.Xbar 0) (alg2WitnessTrace.xbar 0) = -6 ∧
      alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.X' 0) (alg2WitnessTrace.x' 0) = -4 ∧
      |alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.X' 0) (alg2WitnessTrace.x' 0) -
        alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.Xbar 0) (alg2WitnessTrace.xbar 0)| = 2 ∧
      alg2WitnessTrace.xbar 1 = alg2WitnessTrace.xbar 0 ∧
      alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.X' 1) (alg2WitnessTrace.x' 1) =
        alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.Xbar 1) (alg2WitnessTrace.xbar 1) ∧
      alg2WitnessBqcqp.IsBSDPOptimal (alg2WitnessTrace.X' 1) (alg2WitnessTrace.x' 1) := by
  have hobj0 : alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.Xbar 0) (alg2WitnessTrace.xbar 0) =
    -6 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    norm_num [alg2WitnessTrace, alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two]
  have hobj0' : alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.X' 0) (alg2WitnessTrace.x' 0) =
    -4 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    norm_num [alg2WitnessTrace, alg2WitnessBqcqp, dotProduct, Fin.sum_univ_two]
  have hgap0 :
      |alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.X' 0) (alg2WitnessTrace.x' 0) -
        alg2WitnessBqcqp.bsdpObj (alg2WitnessTrace.Xbar 0) (alg2WitnessTrace.xbar 0)| = 2 := by
    rw [hobj0, hobj0']; norm_num
  have hx_eq : alg2WitnessTrace.xbar 1 = alg2WitnessTrace.xbar 0 := rfl
  have hstep1 := alg2_no_cycling alg2WitnessTrace (by decide : (0 : Fin 2) < 1) hx_eq
  exact ⟨rfl, hobj0, hobj0', hgap0, hx_eq, hstep1.1, hstep1.2⟩

/-- Strictly positive-objective `BQCQP 1 0 1` instance (`C = !![1], d0 = ![0], D = !![1], t = ![1]`)
showing that non-zero `γ = ![-2]` witnesses strong duality and `SpecSocOAIterate` on
positive-objective iterates where `bsdpObj = 1 > 0`. -/
def alg2PosObjBqcqp : BQCQP 1 0 1 where
  C := !![1]
  hC := by ext i j; fin_cases i; fin_cases j; rfl
  d0 := ![0]
  A := Fin.elim0
  hA := fun i ↦ Fin.elim0 i
  d := Fin.elim0
  b := Fin.elim0
  D := !![1]
  t := ![1]

private lemma alg2PosObj_bsdp_feas :
    alg2PosObjBqcqp.IsBSDPFeasible !![1] ![1] := by
  have hXeq : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.vecMulVec ![1] ![1] := by
    ext i j; fin_cases i; fin_cases j; norm_num [Matrix.vecMulVec_apply]
  rw [hXeq, alg2PosObjBqcqp.isBSDPFeasible_vecMulVec_iff]
  refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ Or.inr (by fin_cases i; rfl),
    fun i ↦ Fin.elim0 i, ?_⟩
  ext i; fin_cases i
  calc (alg2PosObjBqcqp.D *ᵥ ![1]) 0
      = alg2PosObjBqcqp.D 0 0 * (![1] : Fin 1 → ℝ) 0 := by simp [Matrix.mulVec, dotProduct]
    _ = 1 * 1 := rfl
    _ = alg2PosObjBqcqp.t 0 := by norm_num; rfl

private lemma alg2PosObj_dual_feas :
    alg2PosObjBqcqp.IsBorderDualFeasible Fin.elim0 ![0] ![-2]
      (Matrix.blockBorder !![1] ![-1] 1) := by
  have hSpsd : (Matrix.blockBorder (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![-1] 1).PosSemidef := by
    let v : Fin 1 ⊕ Unit → ℝ := Sum.elim ![1] (fun _ ↦ -1)
    have hEq : Matrix.blockBorder (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![-1] 1 =
        Matrix.vecMulVec v v := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j; norm_num [v, Matrix.vecMulVec_apply]
      · fin_cases i; norm_num [v, Matrix.vecMulVec_apply]
      · fin_cases j; norm_num [v, Matrix.vecMulVec_apply]
      · norm_num [v, Matrix.vecMulVec_apply]
    rw [hEq]
    exact Matrix.posSemidef_vecMulVec_self v
  refine ⟨fun i ↦ Fin.elim0 i, hSpsd, fun j k ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j; fin_cases k
    have hsum0 : (∑ i : Fin 0, (Fin.elim0 i : ℝ) • alg2PosObjBqcqp.A i) = 0 :=
      Finset.sum_empty
    change alg2PosObjBqcqp.C 0 0 +
      (∑ i : Fin 0, (Fin.elim0 i : ℝ) • alg2PosObjBqcqp.A i) 0 0 +
      Matrix.diagonal (![0] : Fin 1 → ℝ) 0 0 =
      Matrix.blockBorder (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![-1] 1 (Sum.inl 0) (Sum.inl 0)
    rw [hsum0, Matrix.blockBorder_apply_inl_inl]
    simp [alg2PosObjBqcqp]
  · fin_cases j
    have hsum0 : (∑ i : Fin 0, (Fin.elim0 i : ℝ) * alg2PosObjBqcqp.d i 0) = 0 :=
      Finset.sum_empty
    change 2 * alg2PosObjBqcqp.d0 0 +
      2 * (∑ i : Fin 0, (Fin.elim0 i : ℝ) * alg2PosObjBqcqp.d i 0) -
      (![0] : Fin 1 → ℝ) 0 + (![-2] : Fin 1 → ℝ) 0 =
      2 * Matrix.blockBorder (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![-1] 1 (Sum.inl 0) (Sum.inr ())
    rw [hsum0, Matrix.blockBorder_apply_inl_inr]
    have hd0 : alg2PosObjBqcqp.d0 0 = 0 := rfl
    have hnu0 : (![0] : Fin 1 → ℝ) 0 = 0 := rfl
    have hgam0 : (![-2] : Fin 1 → ℝ) 0 = -2 := rfl
    have hb0 : (![-1] : Fin 1 → ℝ) 0 = -1 := rfl
    rw [hd0, hnu0, hgam0, hb0]
    norm_num

private lemma alg2PosObj_soc_opt :
    alg2PosObjBqcqp.IsSOCBSDPOptimal ∅ {Matrix.blockBorder !![1] ![-1] 1} !![1] ![1] := by
  have hpsd_set :
      ∀ T ∈ ({Matrix.blockBorder (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![-1] 1} :
          Set (Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ)), T.PosSemidef := by
    rintro T rfl
    exact alg2PosObj_dual_feas.2.1
  refine ⟨isSOCBSDPFeasible_of_isBSDPFeasible hpsd_set alg2PosObj_bsdp_feas, fun X' x' hX' ↦ ?_⟩
  have hx_eq : x' = ![1] := by
    ext j; fin_cases j
    have hDx : (alg2PosObjBqcqp.D *ᵥ x') 0 = alg2PosObjBqcqp.t 0 := congrFun hX'.2.2.1 0
    have hDx' : (alg2PosObjBqcqp.D *ᵥ x') 0 = x' 0 := by
      calc (alg2PosObjBqcqp.D *ᵥ x') 0
          = alg2PosObjBqcqp.D 0 0 * x' 0 := by simp [Matrix.mulVec, dotProduct]
        _ = 1 * x' 0 := rfl
        _ = x' 0 := one_mul _
    have ht0 : alg2PosObjBqcqp.t 0 = 1 := rfl
    rw [hDx', ht0] at hDx
    exact hDx
  have hweak := alg2PosObjBqcqp.border_weak_duality hX' hx_eq rfl alg2PosObj_dual_feas
  have hdual :
      alg2PosObjBqcqp.borderDualObj ![1] Fin.elim0 ![-2] (Matrix.blockBorder !![1] ![-1] 1) =
        1 := by
    rw [BQCQP.borderDualObj_def]
    have hsum0 : (∑ i : Fin 0, (Fin.elim0 i : ℝ) * alg2PosObjBqcqp.b i) = 0 :=
      Finset.sum_empty
    have hdot : (![-2] : Fin 1 → ℝ) ⬝ᵥ ![1] = -2 := by
      calc (![-2] : Fin 1 → ℝ) ⬝ᵥ ![1] =
          ∑ i : Fin 1, (![-2] : Fin 1 → ℝ) i * (![1] : Fin 1 → ℝ) i := rfl
        _ = (![-2] : Fin 1 → ℝ) 0 * (![1] : Fin 1 → ℝ) 0 := by simp
        _ = (-2 : ℝ) * 1 := rfl
        _ = -2 := by norm_num
    change -(∑ i : Fin 0, (Fin.elim0 i : ℝ) * alg2PosObjBqcqp.b i) -
      (![-2] : Fin 1 → ℝ) ⬝ᵥ ![1] -
      Matrix.blockBorder (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![-1] 1 (Sum.inr ()) (Sum.inr ()) = 1
    rw [Matrix.blockBorder_apply_inr_inr, hsum0, hdot]
    norm_num
  have hprim : alg2PosObjBqcqp.bsdpObj !![1] ![1] = 1 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    have hfrob : (∑ i : Fin 1, ∑ j : Fin 1,
        alg2PosObjBqcqp.C i j * (!![1] : Matrix (Fin 1) (Fin 1) ℝ) i j) = 1 := by
      calc (∑ i : Fin 1, ∑ j : Fin 1,
            alg2PosObjBqcqp.C i j * (!![1] : Matrix (Fin 1) (Fin 1) ℝ) i j)
          = alg2PosObjBqcqp.C 0 0 * (!![1] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by simp
        _ = 1 * 1 := rfl
        _ = 1 := one_mul 1
    have hdot : alg2PosObjBqcqp.d0 ⬝ᵥ ![1] = 0 := by
      calc alg2PosObjBqcqp.d0 ⬝ᵥ ![1] =
          ∑ i : Fin 1, alg2PosObjBqcqp.d0 i * (![1] : Fin 1 → ℝ) i := rfl
        _ = alg2PosObjBqcqp.d0 0 * (![1] : Fin 1 → ℝ) 0 := by simp
        _ = 0 * 1 := rfl
        _ = 0 := zero_mul 1
    rw [hfrob, hdot]
    norm_num
  rw [hdual] at hweak
  rw [hprim]
  exact hweak

/-- Concrete positive-objective `SpecSocOAIterate` trace where `bsdpObj = 1 > 0` requires
`γ = ![-2] ≠ 0`. -/
noncomputable def alg2PosObjTrace : SpecSocOAIterate alg2PosObjBqcqp ∅ 1 where
  𝒯 := ![{Matrix.blockBorder !![1] ![-1] 1}]
  Xbar := ![!![1]]
  xbar := ![![1]]
  X' := ![!![1]]
  x' := ![![1]]
  μ := ![Fin.elim0]
  ν := ![![0]]
  γ := ![![-2]]
  Shat := ![Matrix.blockBorder !![1] ![-1] 1]
  init_psd := fun _ _ hT ↦ by
    rcases hT with rfl
    exact alg2PosObj_dual_feas.2.1
  step_insert := fun k hk ↦ False.elim (by omega)
  soc_opt := fun k ↦ by fin_cases k; exact alg2PosObj_soc_opt
  inner_bsdp_feas := fun k ↦ by fin_cases k; exact alg2PosObj_bsdp_feas
  inner_match_x := fun k ↦ by fin_cases k; rfl
  dual_feas := fun k ↦ by fin_cases k; exact alg2PosObj_dual_feas
  strong_duality := fun k ↦ by
    fin_cases k
    rw [BQCQP.borderDualObj_def, BQCQP.bsdpObj_def, frobInner_eq_sum]
    change -(∑ i : Fin 0, (Fin.elim0 i : ℝ) * alg2PosObjBqcqp.b i) -
      (![-2] : Fin 1 → ℝ) ⬝ᵥ ![1] -
      Matrix.blockBorder (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ![-1] 1 (Sum.inr ()) (Sum.inr ()) =
      (∑ i : Fin 1, ∑ j : Fin 1,
        alg2PosObjBqcqp.C i j * (!![1] : Matrix (Fin 1) (Fin 1) ℝ) i j) +
      2 * (alg2PosObjBqcqp.d0 ⬝ᵥ ![1])
    rw [Matrix.blockBorder_apply_inr_inr]
    have hsum0 : (∑ i : Fin 0, (Fin.elim0 i : ℝ) * alg2PosObjBqcqp.b i) = 0 :=
      Finset.sum_empty
    have hdot1 : (![-2] : Fin 1 → ℝ) ⬝ᵥ ![1] = -2 := by
      calc (![-2] : Fin 1 → ℝ) ⬝ᵥ ![1] =
          ∑ i : Fin 1, (![-2] : Fin 1 → ℝ) i * (![1] : Fin 1 → ℝ) i := rfl
        _ = (![-2] : Fin 1 → ℝ) 0 * (![1] : Fin 1 → ℝ) 0 := by simp
        _ = (-2 : ℝ) * 1 := rfl
        _ = -2 := by norm_num
    have hdot2 : alg2PosObjBqcqp.d0 ⬝ᵥ ![1] = 0 := by
      calc alg2PosObjBqcqp.d0 ⬝ᵥ ![1] =
          ∑ i : Fin 1, alg2PosObjBqcqp.d0 i * (![1] : Fin 1 → ℝ) i := rfl
        _ = alg2PosObjBqcqp.d0 0 * (![1] : Fin 1 → ℝ) 0 := by simp
        _ = 0 * 1 := rfl
        _ = 0 := zero_mul 1
    have hfrob : (∑ i : Fin 1, ∑ j : Fin 1, alg2PosObjBqcqp.C i j *
        (!![1] : Matrix (Fin 1) (Fin 1) ℝ) i j) = 1 := by
      calc (∑ i : Fin 1, ∑ j : Fin 1,
            alg2PosObjBqcqp.C i j * (!![1] : Matrix (Fin 1) (Fin 1) ℝ) i j)
          = alg2PosObjBqcqp.C 0 0 * (!![1] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by simp
        _ = 1 * 1 := rfl
        _ = 1 := one_mul 1
    rw [hsum0, hdot1, hdot2, hfrob]
    norm_num

/-- Positive-objective strong-duality witness theorem for `alg2PosObjTrace`: `bsdpObj = 1 > 0`,
`borderDualObj = 1`, and `alg2PosObj_dual_feas` is satisfied with `γ = ![-2]`. -/
theorem alg2_pos_obj_witness :
    alg2PosObjBqcqp.bsdpObj (alg2PosObjTrace.X' 0) (alg2PosObjTrace.x' 0) = 1 ∧
      alg2PosObjBqcqp.borderDualObj (alg2PosObjTrace.x' 0) (alg2PosObjTrace.μ 0)
        (alg2PosObjTrace.γ 0) (alg2PosObjTrace.Shat 0) = 1 := by
  have hprim : alg2PosObjBqcqp.bsdpObj (alg2PosObjTrace.X' 0) (alg2PosObjTrace.x' 0) = 1 := by
    rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    have hX0 : alg2PosObjTrace.X' 0 = !![1] := rfl
    have hx0 : alg2PosObjTrace.x' 0 = ![1] := rfl
    rw [hX0, hx0]
    simp [alg2PosObjBqcqp, dotProduct]
  exact ⟨hprim, (alg2PosObjTrace.strong_duality 0).trans hprim⟩

end Witnesses

end Papers.arxiv_2506_18265
