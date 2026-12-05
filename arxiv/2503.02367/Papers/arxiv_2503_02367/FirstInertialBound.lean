module

/- Source paper attribution (adapted work):
Title: Eigenvalue bounds for the quantum chromatic number of graph powers
Authors: Aida Abiad, Benjamin Jany
Source: arXiv:2503.02367 (v1), https://arxiv.org/abs/2503.02367
Copyright: Copyright (c) 2025 Aida Abiad, Benjamin Jany
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2503_02367.HoffmanBound
public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

/-!
# Polynomial Inertial Parameters and Quantum `k`-Distance Independence Bounds

This module defines the polynomial diagonal minimum $w(p)$ and threshold eigenvalue counts used in
the first inertial-type bound of `arXiv:2503.02367v1` (Abiad and Jany) and establishes the
Wocjan–Elphick–Abiad quantum $k$-distance independence upper bound (`[WEA2022, Theorem 3.3]`):

1. **Polynomial inertial parameters $w(p)$ and threshold counts**:
   `inertialMinDiag G p` $= \min_{u \in V} (p(A_G))_{uu}$,
   `inertialUpperCount G p` $= |\{i : w(p) \le p(\lambda_i)\}|$, and
   `inertialLowerCount G p` $= |\{i : p(\lambda_i) \le W(p)\}|$, with positivity from the trace
   identity $\mathrm{tr}(p(A_G)) = \sum_i p(\lambda_i)$ and negation duality between $p$ and $-p$.
2. **Quantum $k$-distance independence inertia bound (`[WEA2022, Theorem 3.3]`)**:
   $\alpha_{kq}(G) = \alpha_q(G^k) \le \min\{|\{i : w(p) \le p(\lambda_i)\}|,\,
   |\{i : p(\lambda_i) \le W(p)\}|\}$ for every real polynomial $p$ of degree at most $k$, via the
   zero-diagonal Hermitian weighted adjacency matrix
   $M_1 = p(A_G) - w(p) I - \mathrm{diag}((p(A_G))_{uu} - w(p))$ of $G^k$,
   `SimpleGraph.quantumIndepNum_le_nonnegInertia`, and Weyl Loewner monotonicity.

## Main declarations

- **Polynomial diagonal minimum & threshold counts**:
  `Papers.arxiv_2503_02367.inertialMinDiag`, `Papers.arxiv_2503_02367.inertialMinDiag_def`,
  `Papers.arxiv_2503_02367.inertialMinDiag_le_aeval_adjMatrix_diag`,
  `Papers.arxiv_2503_02367.le_inertialMinDiag_iff`,
  `Papers.arxiv_2503_02367.inertialMinDiag_X`, `Papers.arxiv_2503_02367.inertialMinDiag_neg`,
  `Papers.arxiv_2503_02367.inertialMinDiag_le_hoffmanMaxDiag`,
  `Papers.arxiv_2503_02367.inertialUpperCount`,
  `Papers.arxiv_2503_02367.inertialUpperCount_def`,
  `Papers.arxiv_2503_02367.inertialUpperCount_le_card`,
  `Papers.arxiv_2503_02367.inertialUpperCount_pos`,
  `Papers.arxiv_2503_02367.inertialUpperCount_X`,
  `Papers.arxiv_2503_02367.inertialLowerCount`,
  `Papers.arxiv_2503_02367.inertialLowerCount_def`,
  `Papers.arxiv_2503_02367.inertialLowerCount_le_card`,
  `Papers.arxiv_2503_02367.inertialUpperCount_neg`,
  `Papers.arxiv_2503_02367.inertialLowerCount_neg`,
  `Papers.arxiv_2503_02367.inertialLowerCount_pos`,
  `Papers.arxiv_2503_02367.inertialLowerCount_X`.
- **Zero-diagonal polynomial matrix & quantum `k`-independence bounds**:
  `Papers.arxiv_2503_02367.shiftedZeroDiagMatrix`,
  `Papers.arxiv_2503_02367.isHermitian_shiftedZeroDiagMatrix`,
  `Papers.arxiv_2503_02367.shiftedZeroDiagMatrix_diag_eq_zero`,
  `Papers.arxiv_2503_02367.shiftedZeroDiagMatrix_apply_eq_zero_of_not_graphPower_adj`,
  `Papers.arxiv_2503_02367.nonnegInertia_shiftedZeroDiagMatrix_le_inertialUpperCount`,
  `Papers.arxiv_2503_02367.quantumIndepNum_graphPower_le_inertialUpperCount`,
  `Papers.arxiv_2503_02367.quantumIndepNum_graphPower_le_inertialLowerCount`,
  `Papers.arxiv_2503_02367.quantumIndepNum_graphPower_le_min_inertialCount`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02367v1`):
- Section 2, Theorem 2 (L370–375): parameter definitions $w(p)$, $W(p)$, and eigenvalue threshold
  counts.
- Section 4.1, Theorem 10 (proof L516–518):
  `Papers.arxiv_2503_02367.quantumIndepNum_graphPower_le_min_inertialCount`
  (`[WEA2022, Theorem 3.3]`).
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2503_02367

/-! ### 1. Polynomial Diagonal Minimum `w(p)` and Inertial Threshold Counts -/

section InertialParameters

variable {V : Type*}

/-- The minimum diagonal entry $w(p) := \min_{u \in V} (p(A_G))_{uu}$ of a real polynomial `p`
evaluated at the real adjacency matrix of a nonempty finite simple graph `G`. -/
noncomputable def inertialMinDiag [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u

/-- Definitional unfolding of `Papers.arxiv_2503_02367.inertialMinDiag`. -/
theorem inertialMinDiag_def [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialMinDiag G p =
      Finset.univ.inf' Finset.univ_nonempty fun u : V ↦
        (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  rfl

/-- Every diagonal entry `(p(A_G))_{uu}` is bounded below by `inertialMinDiag G p`. -/
theorem inertialMinDiag_le_aeval_adjMatrix_diag [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) (u : V) :
    inertialMinDiag G p ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  Finset.inf'_le (f := fun v : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) (Finset.mem_univ u)

/-- Lower-bound characterization of `inertialMinDiag G p`. -/
theorem le_inertialMinDiag_iff [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) {c : ℝ} :
    c ≤ inertialMinDiag G p ↔ ∀ u : V, c ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
  simp [inertialMinDiag_def]

/-- For the linear monomial `p = X`, every diagonal entry of `G.adjMatrix ℝ` vanishes, so
`inertialMinDiag G X = 0`. -/
@[simp]
theorem inertialMinDiag_X [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    inertialMinDiag G Polynomial.X = 0 := by
  refine le_antisymm ?_ (by rw [le_inertialMinDiag_iff]; intro u; simp)
  obtain ⟨u⟩ := ‹Nonempty V›
  simpa using inertialMinDiag_le_aeval_adjMatrix_diag G Polynomial.X u

/-- Negation duality between `inertialMinDiag` and `hoffmanMaxDiag`: `w(-p) = -W(p)`. -/
theorem inertialMinDiag_neg [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialMinDiag G (-p) = -hoffmanMaxDiag G p := by
  refine le_antisymm ?_ ?_
  · rw [← neg_le_neg_iff, neg_neg, hoffmanMaxDiag_le_iff]
    intro u; have h := inertialMinDiag_le_aeval_adjMatrix_diag G (-p) u
    simp only [map_neg, Matrix.neg_apply] at h; linarith
  · rw [le_inertialMinDiag_iff]; intro u
    simp only [map_neg, Matrix.neg_apply, neg_le_neg_iff]
    exact aeval_adjMatrix_diag_le_hoffmanMaxDiag G p u

/-- For every polynomial `p`, `w(p) ≤ W(p)`. -/
theorem inertialMinDiag_le_hoffmanMaxDiag [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialMinDiag G p ≤ hoffmanMaxDiag G p := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact (inertialMinDiag_le_aeval_adjMatrix_diag G p u).trans
    (aeval_adjMatrix_diag_le_hoffmanMaxDiag G p u)

/-- The upper inertial count $|\{i : w(p) \le p(\lambda_i)\}|$ of adjacency eigenvalues whose
polynomial image is at least $w(p)$. -/
noncomputable def inertialUpperCount [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) : ℕ :=
  #{i : Fin (Fintype.card V) | inertialMinDiag G p ≤ p.eval (G.adjEigenvalues i)}

/-- Definitional unfolding of `Papers.arxiv_2503_02367.inertialUpperCount`. -/
theorem inertialUpperCount_def [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialUpperCount G p =
      #{i : Fin (Fintype.card V) | inertialMinDiag G p ≤ p.eval (G.adjEigenvalues i)} :=
  rfl

/-- `inertialUpperCount G p` never exceeds `Fintype.card V`. -/
theorem inertialUpperCount_le_card [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialUpperCount G p ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

/-- By the trace identity $\sum_i p(\lambda_i) = \mathrm{tr}(p(A_G)) \ge |V| w(p)$, at least one
eigenvalue satisfies $w(p) \le p(\lambda_i)$, so `0 < inertialUpperCount G p`. -/
theorem inertialUpperCount_pos [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    0 < inertialUpperCount G p := by
  by_contra h0
  have hempty :
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        inertialMinDiag G p ≤ p.eval (G.adjEigenvalues i)) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  have hlt : ∀ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) < inertialMinDiag G p := by
    intro i; by_contra hle
    have hmem : i ∈ Finset.univ.filter fun j : Fin (Fintype.card V) ↦
        inertialMinDiag G p ≤ p.eval (G.adjEigenvalues j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩
    rw [hempty] at hmem; exact Finset.notMem_empty i hmem
  have hsum_lt :
      (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) <
        (Fintype.card V : ℝ) * inertialMinDiag G p := by
    calc (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i))
        < ∑ _i : Fin (Fintype.card V), inertialMinDiag G p :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
      _ = (Fintype.card V : ℝ) * inertialMinDiag G p := by simp
  have htr_ge :
      (Fintype.card V : ℝ) * inertialMinDiag G p ≤ (Polynomial.aeval (G.adjMatrix ℝ) p).trace := by
    calc (Fintype.card V : ℝ) * inertialMinDiag G p
        = ∑ _u : V, inertialMinDiag G p := by simp
      _ ≤ ∑ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
          Finset.sum_le_sum fun u _ ↦ inertialMinDiag_le_aeval_adjMatrix_diag G p u
      _ = (Polynomial.aeval (G.adjMatrix ℝ) p).trace := rfl
  have htr_eq :
      (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
        ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
    let hA := G.isHermitian_adjMatrix_real
    have hunit : (hA.eigenvectorUnitary : Matrix V V ℝ)ᴴ *
        (hA.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have htr_V : (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
        ∑ u : V, p.eval (hA.eigenvalues u) := by
      rw [hA.aeval_eq_conj_diagonal p, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        hunit, Matrix.one_mul]; simp [Matrix.trace]
    rw [htr_V]
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact (Fintype.sum_equiv e (fun i ↦ p.eval (G.adjEigenvalues i))
      (fun u ↦ p.eval (hA.eigenvalues u)) fun i ↦ by
        simp [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]).symm
  rw [htr_eq] at htr_ge; linarith

/-- For `p = X`, `inertialUpperCount G X` counts non-negative adjacency eigenvalues `n⁺ + n⁰`. -/
@[simp]
theorem inertialUpperCount_X [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    inertialUpperCount G Polynomial.X = #{i : Fin (Fintype.card V) | 0 ≤ G.adjEigenvalues i} := by
  simp [inertialUpperCount_def]

/-- The lower inertial count $|\{i : p(\lambda_i) \le W(p)\}|$ of adjacency eigenvalues whose
polynomial image is at most $W(p)$. -/
noncomputable def inertialLowerCount [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) : ℕ :=
  #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ hoffmanMaxDiag G p}

/-- Definitional unfolding of `Papers.arxiv_2503_02367.inertialLowerCount`. -/
theorem inertialLowerCount_def [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialLowerCount G p =
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ hoffmanMaxDiag G p} :=
  rfl

/-- `inertialLowerCount G p` never exceeds `Fintype.card V`. -/
theorem inertialLowerCount_le_card [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialLowerCount G p ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

/-- Negation duality: `inertialUpperCount G (-p) = inertialLowerCount G p`. -/
theorem inertialUpperCount_neg [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialUpperCount G (-p) = inertialLowerCount G p := by
  rw [inertialUpperCount_def, inertialLowerCount_def]; congr 1; ext i; simp [inertialMinDiag_neg]

/-- Negation duality: `inertialLowerCount G (-p) = inertialUpperCount G p`. -/
theorem inertialLowerCount_neg [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    inertialLowerCount G (-p) = inertialUpperCount G p := by
  simpa [neg_neg] using (inertialUpperCount_neg G (-p)).symm

/-- Positivity of `inertialLowerCount G p`. -/
theorem inertialLowerCount_pos [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    0 < inertialLowerCount G p := by
  rw [← inertialUpperCount_neg]; exact inertialUpperCount_pos G (-p)

/-- For `p = X`, `inertialLowerCount G X` counts non-positive adjacency eigenvalues `n⁻ + n⁰`. -/
@[simp]
theorem inertialLowerCount_X [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    inertialLowerCount G Polynomial.X = #{i : Fin (Fintype.card V) | G.adjEigenvalues i ≤ 0} := by
  simp [inertialLowerCount_def]

end InertialParameters

/-! ### 2. Quantum `k`-Distance Independence Bound (`[WEA2022, Theorem 3.3]`) -/

section QuantumDistIndepBound

variable {V : Type*}

/-- The zero-diagonal real symmetric matrix
$M_1 := p(A_G) - w(p) I - \mathrm{diag}((p(A_G))_{uu} - w(p))$, which belongs to the Hermitian
weighted adjacency set of `G.graphPower k` whenever `p.natDegree ≤ k`. -/
noncomputable def shiftedZeroDiagMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) : Matrix V V ℝ :=
  let w := inertialMinDiag G p
  Polynomial.aeval (G.adjMatrix ℝ) p - w • (1 : Matrix V V ℝ) -
    Matrix.diagonal fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u - w

/-- `shiftedZeroDiagMatrix G p` is real symmetric (`IsHermitian`). -/
theorem isHermitian_shiftedZeroDiagMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    (shiftedZeroDiagMatrix G p).IsHermitian := by
  have hp : (Polynomial.aeval (G.adjMatrix ℝ) p).IsHermitian :=
    G.isHermitian_adjMatrix_real.aeval p
  have hw : (inertialMinDiag G p • (1 : Matrix V V ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  have hd : (Matrix.diagonal fun u : V ↦
      (Polynomial.aeval (G.adjMatrix ℝ) p) u u - inertialMinDiag G p).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext u; simp)
  exact (hp.sub hw).sub hd

/-- Every diagonal entry of `shiftedZeroDiagMatrix G p` vanishes. -/
theorem shiftedZeroDiagMatrix_diag_eq_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) (u : V) :
    shiftedZeroDiagMatrix G p u u = 0 := by
  simp [shiftedZeroDiagMatrix]

/-- For `p.natDegree ≤ k`, `shiftedZeroDiagMatrix G p` vanishes on all non-adjacent pairs of
`G.graphPower k`. -/
theorem shiftedZeroDiagMatrix_apply_eq_zero_of_not_graphPower_adj
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) {u v : V} (huv : u ≠ v)
    (hna : ¬ (G.graphPower k).Adj u v) :
    shiftedZeroDiagMatrix G p u v = 0 := by
  rw [SimpleGraph.graphPower_adj, not_and, not_le] at hna
  have hp0 : (Polynomial.aeval (G.adjMatrix ℝ) p) u v = 0 :=
    G.aeval_adjMatrix_apply_eq_zero_of_lt_edist hp (hna huv)
  simp [shiftedZeroDiagMatrix, hp0, huv]

private lemma mem_hermitianWeightedAdjSet_shiftedZeroDiagMatrix
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (shiftedZeroDiagMatrix G p).map (algebraMap ℝ ℂ) ∈
      (G.graphPower k).hermitianWeightedAdjSet := by
  rw [SimpleGraph.mem_hermitianWeightedAdjSet_iff]
  refine ⟨(isHermitian_shiftedZeroDiagMatrix G p).map_algebraMap_real, fun u ↦ ?_,
    fun u v huv hna ↦ ?_⟩
  · simp [shiftedZeroDiagMatrix_diag_eq_zero G p u]
  · simp [shiftedZeroDiagMatrix_apply_eq_zero_of_not_graphPower_adj G hp huv hna]

/-- By Weyl Loewner monotonicity against $p(A_G) - w(p) I$, the nonnegative inertia of
`shiftedZeroDiagMatrix G p` is bounded above by `inertialUpperCount G p`. -/
theorem nonnegInertia_shiftedZeroDiagMatrix_le_inertialUpperCount
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) :
    (isHermitian_shiftedZeroDiagMatrix G p).nonnegInertia ≤ inertialUpperCount G p := by
  let hA := G.isHermitian_adjMatrix_real
  let w := inertialMinDiag G p
  let B : Matrix V V ℝ := Polynomial.aeval (G.adjMatrix ℝ) (p - Polynomial.C w)
  have hB_eq : B = Polynomial.aeval (G.adjMatrix ℝ) p - w • (1 : Matrix V V ℝ) := by
    simp [B, Algebra.algebraMap_eq_smul_one]
  let hB : B.IsHermitian := hA.aeval (p - Polynomial.C w)
  let hM : (shiftedZeroDiagMatrix G p).IsHermitian := isHermitian_shiftedZeroDiagMatrix G p
  have hdiff : B - shiftedZeroDiagMatrix G p =
      Matrix.diagonal fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u - w := by
    rw [hB_eq]
    dsimp only [shiftedZeroDiagMatrix, w]
    abel
  have hpsd : (B - shiftedZeroDiagMatrix G p).PosSemidef := by
    rw [hdiff]
    exact Matrix.PosSemidef.diagonal fun u ↦
      sub_nonneg.mpr (inertialMinDiag_le_aeval_adjMatrix_diag G p u)
  have hweyl : ∀ i : Fin (Fintype.card V), hM.eigenvalues₀ i ≤ hB.eigenvalues₀ i := fun i ↦
    hM.eigenvalues₀_le_of_posSemidef_sub hB hpsd i
  have hM_count :
      hM.nonnegInertia ≤ #{i : Fin (Fintype.card V) | 0 ≤ hB.eigenvalues₀ i} := by
    rw [Matrix.IsHermitian.nonnegInertia_def, hM.card_eigenvalues_eq_card_eigenvalues₀]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hweyl i)
  have hB_count :
      #{i : Fin (Fintype.card V) | 0 ≤ hB.eigenvalues₀ i} = inertialUpperCount G p := by
    rw [← hB.card_eigenvalues_eq_card_eigenvalues₀]
    change #{i : V | 0 ≤ (hA.aeval (p - Polynomial.C w)).eigenvalues i} = _
    rw [hA.card_eigenvalues_aeval_ge (p - Polynomial.C w) 0,
      hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ 0 ≤ (p - Polynomial.C w).eval x),
      inertialUpperCount_def]
    congr 1
    ext i
    simp [SimpleGraph.adjEigenvalues_def, w, sub_nonneg]
  exact hM_count.trans_eq hB_count

/-- **Wocjan–Elphick–Abiad quantum `k`-independence upper bound (upper inertia count)**:
for every nonempty finite simple graph `G` and real polynomial `p` of degree at most `k`,
`(G.graphPower k).quantumIndepNum ≤ inertialUpperCount G p`. -/
theorem quantumIndepNum_graphPower_le_inertialUpperCount
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (G.graphPower k).quantumIndepNum ≤ inertialUpperCount G p := by
  let hMC := (isHermitian_shiftedZeroDiagMatrix G p).map_algebraMap_real (𝕜 := ℂ)
  have hle := (G.graphPower k).quantumIndepNum_le_nonnegInertia hMC
    (mem_hermitianWeightedAdjSet_shiftedZeroDiagMatrix G hp)
  rw [(isHermitian_shiftedZeroDiagMatrix G p).nonnegInertia_map_algebraMap_real] at hle
  exact hle.trans (nonnegInertia_shiftedZeroDiagMatrix_le_inertialUpperCount G p)

/-- **Wocjan–Elphick–Abiad quantum `k`-independence upper bound (lower inertia count)**:
applying the upper count bound to `-p` yields
`(G.graphPower k).quantumIndepNum ≤ inertialLowerCount G p`. -/
theorem quantumIndepNum_graphPower_le_inertialLowerCount
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (G.graphPower k).quantumIndepNum ≤ inertialLowerCount G p := by
  have hp' : (-p).natDegree ≤ k := by simpa using hp
  rw [← inertialUpperCount_neg]
  exact quantumIndepNum_graphPower_le_inertialUpperCount G hp'

/-- **Wocjan–Elphick–Abiad quantum `k`-independence bound (`[WEA2022, Theorem 3.3]`)**:
for any nonempty finite simple graph `G` and real polynomial `p` of degree at most `k`,
`(G.graphPower k).quantumIndepNum ≤ min (inertialUpperCount G p) (inertialLowerCount G p)`. -/
theorem quantumIndepNum_graphPower_le_min_inertialCount
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (G.graphPower k).quantumIndepNum ≤ min (inertialUpperCount G p) (inertialLowerCount G p) :=
  le_min (quantumIndepNum_graphPower_le_inertialUpperCount G hp)
    (quantumIndepNum_graphPower_le_inertialLowerCount G hp)

end QuantumDistIndepBound

end Papers.arxiv_2503_02367
