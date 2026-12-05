module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sopan Bansode, Sharad Barde, Ganesh Mundhe,
   "On Euler-Sombor Energy of Graphs", arXiv:2502.08304v1, https://arxiv.org/abs/2502.08304v1.
   Original paper copyright (c) 2025 Sopan Bansode, Sharad Barde, Ganesh Mundhe, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2502_08304.Defs
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
import PaperLib.LinearAlgebra.TraceNorm.DaySo
import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2502_08304.RegularCompleteSpectra
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Euler-Sombor Energy of Graphs: Explicit Formulas, Bounds, and Singular-Value Lemma

This module formalizes Theorem 4.1, Corollaries 4.2–4.4, Theorems 4.5–4.6, and Lemma 4.7 from
Section 4 of Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs*
(`arXiv:2502.08304v1`, `main.tex` lines 358–417), reusing
`SimpleGraph.energy_top`, `SimpleGraph.weightedEnergy_completeBipartiteFin`, and
`PaperLib.LinearAlgebra.TraceNorm.DaySo`.

## Main declarations

* `Papers.arxiv_2502_08304.esEnergy_of_isRegularOfDegree`,
  `Papers.arxiv_2502_08304.esEnergy_completeGraph`,
  `Papers.arxiv_2502_08304.esEnergy_completeGraph_eq`,
  `Papers.arxiv_2502_08304.esEnergy_cycleGraph`,
  `Papers.arxiv_2502_08304.esEnergy_completeBipartiteGraph`,
  `Papers.arxiv_2502_08304.esEnergy_completeBipartiteGraph_eq`: exact Euler-Sombor energy
  identities for regular graphs, complete graphs $K_n$, cycles $C_n$, and complete bipartite
  graphs $K_{m,n}$.
* `Papers.arxiv_2502_08304.two_mul_sqrt_fi_add_sz_le_esEnergy`,
  `Papers.arxiv_2502_08304.esEnergy_le_sqrt_two_mul_card_mul_fi_add_sz`: McClelland-type lower
  and upper bounds for $E_{ES}(G)$ in terms of $FI(G) + SZ(G)$.
* `Papers.arxiv_2502_08304.counterexample_lemma_4_7_signed_eigenvalues`,
  `Papers.arxiv_2502_08304.sum_singularValues_add_le`,
  `Papers.arxiv_2502_08304.sum_singularValues_add_eq_iff`: signed-eigenvalue counterexample,
  Ky Fan singular-value subadditivity, and orthogonal positive-semidefinite equality
  characterization.

## Source correspondence

* `main.tex`, lines 358–417 (Section 4, Theorem 4.1, Corollaries
  4.2–4.4, Theorems 4.5–4.6, and Lemma 4.7).

## Formalization Notes

* Singular-value notation vs. signed eigenvalues in `main.tex` lines 411–417 is documented in
  `README.md#formalization-notes` (§4) with `counterexample_lemma_4_7_signed_eigenvalues`,
  `sum_singularValues_add_le`, and `sum_singularValues_add_eq_iff`.
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private isomorphism helper -/

private def completeBipartiteFinIso (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g completeMultipartiteGraphFin ![m, n] where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | .inl a => ⟨0, a⟩
        | .inr b => ⟨1, b⟩
      invFun := fun u ↦ match u with
        | ⟨⟨0, _⟩, a⟩ => .inl a
        | ⟨⟨1, _⟩, b⟩ => .inr b
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun u ↦ by rcases u with ⟨⟨i, _⟩, x⟩; interval_cases i <;> rfl }
  map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp

/-! ### Section 4 Graph Energies (Theorem 4.1, Corollaries 4.2–4.4) -/

/-- For an $r$-regular finite simple graph $G$, the Euler-Sombor energy satisfies
$E_{ES}(G) = r \sqrt{3}\, E(G)$. -/
theorem esEnergy_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    esEnergy G = (r : ℝ) * Real.sqrt 3 * G.energy :=
  esEnergy_eq_mul_energy_of_esMatrix_eq_smul (by positivity) (esMatrix_of_isRegularOfDegree hreg)

/-- For the complete graph $K_n$ ($1 \le n$), $E_{ES}(K_n) = \sqrt{3}\,(n - 1)\,E(K_n)$. -/
theorem esEnergy_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    esEnergy (⊤ : SimpleGraph (Fin n)) =
      Real.sqrt 3 * ((n : ℝ) - 1) * (⊤ : SimpleGraph (Fin n)).energy := by
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa only [Fintype.card_fin] using SimpleGraph.IsRegularOfDegree.top (V := Fin n)
  rw [esEnergy_of_isRegularOfDegree hreg, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Explicit closed form for the Euler-Sombor energy of the complete graph $K_n$ ($1 \le n$):
$E_{ES}(K_n) = 2 (n - 1)^2 \sqrt{3}$. -/
theorem esEnergy_completeGraph_eq {n : ℕ} (hn : 1 ≤ n) :
    esEnergy (⊤ : SimpleGraph (Fin n)) = 2 * ((n : ℝ) - 1) ^ 2 * Real.sqrt 3 := by
  rw [esEnergy_completeGraph hn, SimpleGraph.energy_top hn, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- For the cycle graph $C_n$ ($3 \le n$), $E_{ES}(C_n) = 2 \sqrt{3}\, E(C_n)$. -/
theorem esEnergy_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    esEnergy (cycleGraph n) = 2 * Real.sqrt 3 * (cycleGraph n).energy := by
  simpa only [Nat.cast_ofNat] using
    esEnergy_of_isRegularOfDegree (SimpleGraph.isRegularOfDegree_cycleGraph hn)

/-- For the complete bipartite graph $K_{m,n}$,
$E_{ES}(K_{m,n}) = \sqrt{m^2 + n^2 + mn}\, E(K_{m,n})$. -/
theorem esEnergy_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    esEnergy (completeBipartiteGraph (Fin m) (Fin n)) =
      Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) *
        (completeBipartiteGraph (Fin m) (Fin n)).energy :=
  esEnergy_eq_mul_energy_of_esMatrix_eq_smul (Real.sqrt_nonneg _)
    (esMatrix_completeBipartiteGraph m n)

/-- Explicit closed form for the Euler-Sombor energy of the complete bipartite graph $K_{m,n}$:
$E_{ES}(K_{m,n}) = 2 \sqrt{mn} \sqrt{m^2 + n^2 + mn}$. -/
theorem esEnergy_completeBipartiteGraph_eq (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    esEnergy (completeBipartiteGraph (Fin m) (Fin n)) =
      2 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
        Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hbot : completeBipartiteGraph (Fin 0) (Fin n) = ⊥ := by
      ext u v
      rcases u with a | b <;> rcases v with a' | b'
      · simp
      · exact Fin.elim0 a
      · exact Fin.elim0 a'
      · simp
    rw [esEnergy_completeBipartiteGraph, (SimpleGraph.energy_eq_zero_iff_eq_bot _).mpr hbot]
    simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hbot : completeBipartiteGraph (Fin m) (Fin 0) = ⊥ := by
        ext u v
        rcases u with a | b <;> rcases v with a' | b'
        · simp
        · exact Fin.elim0 b'
        · exact Fin.elim0 b
        · simp
      rw [esEnergy_completeBipartiteGraph, (SimpleGraph.energy_eq_zero_iff_eq_bot _).mpr hbot]
      simp
    · classical
      rw [esEnergy_completeBipartiteGraph, (completeBipartiteFinIso m n).energy_eq,
        ← SimpleGraph.weightedEnergy_adjWeight_eq_energy,
        SimpleGraph.weightedEnergy_completeBipartiteFin hm hn adjWeight adjWeight_comm,
        SimpleGraph.adjWeight_def, abs_one, mul_one]
      ring

/-! ### McClelland-Type Bounds (Theorems 4.5–4.6) -/

/-- Lower bound for the Euler-Sombor energy in terms of the Forgotten and Second Zagreb indices:
$2 \sqrt{FI(G) + SZ(G)} \le E_{ES}(G)$. -/
theorem two_mul_sqrt_fi_add_sz_le_esEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * Real.sqrt (G.forgottenIndex + G.secondZagrebIndex) ≤ esEnergy G := by
  let S : ℝ := G.forgottenIndex + G.secondZagrebIndex
  have hS : 0 ≤ S := forgottenIndex_add_secondZagrebIndex_nonneg G
  have hsq_le : (2 * Real.sqrt S) ^ 2 ≤ esEnergy G ^ 2 := by
    have hsplit :
        (∑ i : Fin (Fintype.card V), esEigenvalues G i) ^ 2 =
          ∑ i : Fin (Fintype.card V), esEigenvalues G i ^ 2 +
            ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, esEigenvalues G i * esEigenvalues G j := by
      rw [sq, Finset.sum_mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    have hcross :
        ∑ i : Fin (Fintype.card V),
            ∑ j ∈ Finset.univ.erase i, esEigenvalues G i * esEigenvalues G j = -(2 * S) := by
      rw [sum_esEigenvalues_eq_zero G, zero_pow two_ne_zero, sum_esEigenvalues_sq G] at hsplit
      linarith
    have habs_cross :
        2 * S ≤
          ∑ i : Fin (Fintype.card V),
            ∑ j ∈ Finset.univ.erase i, |esEigenvalues G i| * |esEigenvalues G j| := by
      calc
        2 * S = |-(2 * S)| := by rw [abs_neg, abs_of_nonneg (by positivity)]
        _ = |∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, esEigenvalues G i * esEigenvalues G j| := by rw [hcross]
        _ ≤ ∑ i : Fin (Fintype.card V),
              |∑ j ∈ Finset.univ.erase i, esEigenvalues G i * esEigenvalues G j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, |esEigenvalues G i * esEigenvalues G j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, |esEigenvalues G i| * |esEigenvalues G j| := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            exact abs_mul _ _
    have hE_sq :
        esEnergy G ^ 2 =
          2 * S +
            ∑ i : Fin (Fintype.card V),
              ∑ j ∈ Finset.univ.erase i, |esEigenvalues G i| * |esEigenvalues G j| := by
      rw [esEnergy_eq_sum_abs_esEigenvalues, sq, Finset.sum_mul_sum, ← sum_esEigenvalues_sq G]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sq, sq_abs]
    rw [mul_pow, Real.sq_sqrt hS, hE_sq]
    linarith
  have hlhs_nonneg : 0 ≤ 2 * Real.sqrt S := by positivity
  nlinarith [sq_nonneg (esEnergy G - 2 * Real.sqrt S), esEnergy_nonneg G]

/-- McClelland-type upper bound for the Euler-Sombor energy:
$E_{ES}(G) \le \sqrt{2 |V| (FI(G) + SZ(G))}$. -/
theorem esEnergy_le_sqrt_two_mul_card_mul_fi_add_sz {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    esEnergy G ≤ Real.sqrt (2 * (Fintype.card V : ℝ) *
      (G.forgottenIndex + G.secondZagrebIndex)) := by
  have hcs :
      esEnergy G ^ 2 ≤
        (Fintype.card (Fin (Fintype.card V)) : ℝ) *
          ∑ i : Fin (Fintype.card V), |esEigenvalues G i| ^ 2 := by
    rw [esEnergy_eq_sum_abs_esEigenvalues]
    exact sq_sum_le_card_mul_sum_sq
  have hsq : ∑ i : Fin (Fintype.card V), |esEigenvalues G i| ^ 2 =
      2 * (G.forgottenIndex + G.secondZagrebIndex) := by
    simp_rw [sq_abs]
    exact sum_esEigenvalues_sq G
  rw [Fintype.card_fin, hsq] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-! ### Singular-Value Subadditivity and Equality Characterization (Lemma 4.7) -/

/-- Counterexample showing that reading $\nu_i$ as signed eigenvalues rather than singular values
makes the orthogonal positive-semidefinite equality criterion false: for $M_1 = I_2$ and
$M_2 = -I_2$, the signed eigenvalues add linearly, yet no orthogonal $M \in O(2)$ makes both
$M M_1$ and $M M_2$ positive semidefinite. -/
theorem counterexample_lemma_4_7_signed_eigenvalues :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
    (∑ i : Fin 2,
        ((isHermitian_one : M₁.IsHermitian).add
          (isHermitian_one.neg : M₂.IsHermitian)).eigenvalues₀ i =
      (∑ i : Fin 2, (isHermitian_one : M₁.IsHermitian).eigenvalues₀ i) +
        ∑ i : Fin 2, (isHermitian_one.neg : M₂.IsHermitian).eigenvalues₀ i) ∧
      ¬ ∃ M ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        (M * M₁).PosSemidef ∧ (M * M₂).PosSemidef := by
  intro M₁ M₂
  have hsum_tr : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian),
      ∑ i : Fin 2, hA.eigenvalues₀ i = A.trace := fun hA ↦ by
    have h1 : ∑ i : Fin 2, hA.eigenvalues₀ i = ∑ i : Fin 2, hA.eigenvalues i := by
      refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin 2)) _ _ fun i ↦ ?_
      exact (hA.eigenvalues_apply_equivOfCardEq i).symm
    rw [h1]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_eq_sum_eigenvalues.symm
  refine ⟨?_, ?_⟩
  · rw [hsum_tr, hsum_tr, hsum_tr, Matrix.trace_add]
  · rintro ⟨M, hM, hMM₁, hMM₂⟩
    rw [Matrix.mul_one] at hMM₁
    rw [show M * M₂ = -M by simp [M₂]] at hMM₂
    have hM_symm : Mᵀ = M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hMM₁.isHermitian.eq
    have hquad_zero : ∀ x : Fin 2 → ℝ, x ⬝ᵥ M *ᵥ x = 0 := fun x ↦ by
      have h1 : 0 ≤ x ⬝ᵥ M *ᵥ x := by
        simpa only [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMM₁).2 x
      have h2 : 0 ≤ x ⬝ᵥ (-M) *ᵥ x := by
        simpa only [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMM₂).2 x
      rw [Matrix.neg_mulVec, dotProduct_neg] at h2
      linarith
    have hM_zero : M = 0 := by
      ext i j
      have hsingle : ∀ a b : Fin 2, Pi.single a (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single b 1 = M a b := by
        intro a b
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul,
          Matrix.col_apply]
      have hii : M i i = 0 := by simpa [hsingle i i] using hquad_zero (Pi.single i 1)
      have hjj : M j j = 0 := by simpa [hsingle j j] using hquad_zero (Pi.single j 1)
      have hij : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
          M *ᵥ (Pi.single i 1 + Pi.single j 1) = 0 := hquad_zero _
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hij
      rw [hsingle i i, hsingle j i, hsingle i j, hsingle j j, hii, hjj] at hij
      have hji : M j i = M i j := by
        rw [← Matrix.transpose_apply M i j, hM_symm]
      rw [Matrix.zero_apply]
      linarith
    have hMtM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hM
    rw [hM_zero, Matrix.transpose_zero, Matrix.zero_mul] at hMtM
    have h00 := congrFun (congrFun hMtM 0) 0
    simp at h00

/-- Singular-value subadditivity (Ky Fan 1-norm triangle inequality) for square real matrices:
$\sum_{i=1}^n \sigma_i(M_1 + M_2) \le \sum_{i=1}^n \sigma_i(M_1) + \sum_{i=1}^n \sigma_i(M_2)$. -/
theorem sum_singularValues_add_le {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, (M₁ + M₂).toEuclideanLin.singularValues i ≤
      (∑ i : Fin n, M₁.toEuclideanLin.singularValues i) +
        ∑ i : Fin n, M₂.toEuclideanLin.singularValues i :=
  Matrix.sum_singularValues_add_le M₁ M₂

/-- Equality characterization in singular-value subadditivity: equality holds iff there exists an
orthogonal matrix $M \in O(n)$ such that $M M_1$ and $M M_2$ are both positive semidefinite. -/
theorem sum_singularValues_add_eq_iff {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, (M₁ + M₂).toEuclideanLin.singularValues i =
      (∑ i : Fin n, M₁.toEuclideanLin.singularValues i) +
        ∑ i : Fin n, M₂.toEuclideanLin.singularValues i) ↔
      ∃ M ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        (M * M₁).PosSemidef ∧ (M * M₂).PosSemidef :=
  Matrix.sum_singularValues_add_eq_iff_exists_orthogonal_posSemidef M₁ M₂

end Papers.arxiv_2502_08304
