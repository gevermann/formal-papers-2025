module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
public import PaperLib.Combinatorics.SpectralGraph.VertexEnergy
public import Papers.arxiv_2509_02155.Defs
public import Papers.arxiv_2509_02155.MatrixLemmas

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ABS Energy of $k$-Splitting and $k$-Shadow Graphs of Regular Graphs

Kronecker-product matrix decompositions, characteristic polynomials, adjacency energies, and
atom--bond sum-connectivity ($ABS$) energies of the $k$-splitting graph `G.multiSplittingGraph k`
($Spl_k(G)$) and $k$-shadow graph `G.shadowGraph k` ($D_k(G)$) of an `r`-regular finite simple
graph `G`, from Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, and A. N. Bhavale, *On the
Characteristic polynomial of ABS Matrix and ABS-Energy of Some Graphs* (`arXiv:2509.02155v1`,
Section 4).

## Main declarations

- **$k$-splitting factor matrix and Kronecker spectrum**:
  `Papers.arxiv_2509_02155.splittingFactorMatrix`,
  `Papers.arxiv_2509_02155.splittingFactorMatrix_def`,
  `Papers.arxiv_2509_02155.splittingFactorMatrix_apply`,
  `Papers.arxiv_2509_02155.isSymm_splittingFactorMatrix`,
  `Papers.arxiv_2509_02155.isHermitian_splittingFactorMatrix`,
  `Papers.arxiv_2509_02155.charpoly_splittingFactorMatrix`,
  `Papers.arxiv_2509_02155.charpolyEnergy_splittingFactorMatrix`.
- **Adjacency and $ABS$ energy of `G.multiSplittingGraph k` ($Spl_k(G)$)**:
  `Papers.arxiv_2509_02155.multiSplittingEquiv`,
  `Papers.arxiv_2509_02155.reindex_adjMatrix_multiSplittingGraph`,
  `Papers.arxiv_2509_02155.energy_multiSplittingGraph`,
  `Papers.arxiv_2509_02155.reindex_absMatrix_multiSplittingGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_eq_mul_energy_multiSplittingGraph`.
- **All-ones matrix and $ABS$ energy of `G.shadowGraph k` ($D_k(G)$)**:
  `Papers.arxiv_2509_02155.isHermitian_allOnesMatrix_fin`,
  `Papers.arxiv_2509_02155.charpoly_allOnesMatrix_fin`,
  `Papers.arxiv_2509_02155.charpolyEnergy_allOnesMatrix_fin`,
  `Papers.arxiv_2509_02155.adjMatrix_shadowGraph_eq_allOnesMatrix_kronecker`,
  `Papers.arxiv_2509_02155.energy_shadowGraph`,
  `Papers.arxiv_2509_02155.absMatrix_shadowGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.absEnergy_shadowGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.absEnergy_shadowGraph_eq_mul_energy_shadowGraph`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`, Section 4,
L579–712):
- Theorem 4.2 (L603–679): Kronecker decomposition $\tilde{A}(Spl_k(G)) = D \otimes A(G)$,
  characteristic polynomial and eigenvalues of $D$, and $ABS$ energy of $Spl_k(G)$.
- Theorem 4.3 (L680–712): Kronecker decomposition
  $\tilde{A}(D_k(G)) = \sqrt{1 - 1 / (kr)}\, J_k \otimes A(G)$, eigenvalues of $J_k$, and $ABS$
  energy of $D_k(G)$.

## Formalization Notes

Two algebraic discrepancies occur in Section 4 of `arXiv:2509.02155v1`:
1. **Theorem 4.2 (L603–605, L663–678)**:
   - In L663–664, the Schur complement step evaluates $J_{1 \times k} I_k J_{k \times 1}$ as $1$
     rather than $k$, omitting the factor $k$ on the off-diagonal square term in
     $\det(\xi I - D) = \xi^{k - 1}(\xi^2 - c_1 \xi - k c_2^2)$. Keeping the factor $k$ yields
     discriminant
     $\frac{4 r k^3 + (13 r - 8) k^2 + (11 r - 9) k + 2 r - 2}{r (k + 1) (k + 2)}$
     instead of the printed $\frac{5 r k^2 + 15 r k - 9 k + 10 r - 10}{r (k + 1) (k + 2)}$.
   - In L676–678 (and the theorem statement L604), the sum $\sum_{j=1}^n |\lambda_j| = E_A(G)$ is
     written as $E_A(Spl_k(G))$, whereas $E_A(Spl_k(G)) = \sqrt{4k + 1}\, E_A(G)$.
   Both exact repaired forms — in terms of $E_A(G)$
   (`absEnergy_multiSplittingGraph_of_isRegularOfDegree`) and in terms of $E_A(Spl_k(G))$
   (`absEnergy_multiSplittingGraph_eq_mul_energy_multiSplittingGraph`) — are established below.
2. **Theorem 4.3 (L680–682, L710–711)**:
   In L711 (and the theorem statement L681), $\sum_{j=1}^n |\lambda_j| = E_A(G)$ is replaced by
   $E_A(D_k(G)) = k E_A(G)$, double-counting the factor $k$. The true identity is
   $E_{ABS}(D_k(G)) = k \sqrt{1 - \frac{1}{kr}}\, E_A(G) = \sqrt{1 - \frac{1}{kr}}\, E_A(D_k(G))$;
   both forms are proved in `absEnergy_shadowGraph_of_isRegularOfDegree` and
   `absEnergy_shadowGraph_eq_mul_energy_shadowGraph`.
-/

public section

open scoped Kronecker Matrix Polynomial Finset

namespace Papers.arxiv_2509_02155

open SimpleGraph

private lemma absEnergy_eq_charpolyEnergy_absMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    absEnergy G = (absMatrix G).charpolyEnergy := by
  rw [absEnergy_def, G.degreeWeightedEnergy_def, absMatrix_def]

private lemma charpolyEnergy_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℝ) :
    (Matrix.reindex e e M).charpolyEnergy = M.charpolyEnergy := by
  rw [Matrix.charpolyEnergy_def, Matrix.charpolyEnergy_def, Matrix.charpoly_reindex]

/-! ### 1. Factor Matrix $D$ and $ABS$ Energy of $k$-Splitting Graphs -/

section SplittingGraph

/-- The $(k + 1) \times (k + 1)$ factor matrix $D(c_1, c_2, k)$ with `(0, 0)`-entry `c₁`,
remaining row-`0` and column-`0` entries `c₂`, and `0` elsewhere. -/
def splittingFactorMatrix (c₁ c₂ : ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then c₁ else if i = 0 ∨ j = 0 then c₂ else 0

/-- Definitional expansion of `splittingFactorMatrix`. -/
theorem splittingFactorMatrix_def (c₁ c₂ : ℝ) (k : ℕ) :
    splittingFactorMatrix c₁ c₂ k =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then c₁ else if i = 0 ∨ j = 0 then c₂ else 0 := by
  rfl

/-- Entrywise evaluation of `splittingFactorMatrix`. -/
@[simp]
theorem splittingFactorMatrix_apply (c₁ c₂ : ℝ) (k : ℕ) (i j : Fin (k + 1)) :
    splittingFactorMatrix c₁ c₂ k i j =
      if i = 0 ∧ j = 0 then c₁ else if i = 0 ∨ j = 0 then c₂ else 0 := by
  rfl

/-- The factor matrix `splittingFactorMatrix c₁ c₂ k` is symmetric. -/
theorem isSymm_splittingFactorMatrix (c₁ c₂ : ℝ) (k : ℕ) :
    (splittingFactorMatrix c₁ c₂ k).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [and_comm, or_comm]

/-- The factor matrix `splittingFactorMatrix c₁ c₂ k` is real Hermitian. -/
theorem isHermitian_splittingFactorMatrix (c₁ c₂ : ℝ) (k : ℕ) :
    (splittingFactorMatrix c₁ c₂ k).IsHermitian :=
  isHermitian_of_isSymm (isSymm_splittingFactorMatrix c₁ c₂ k)

private def unitSumFinEquivFinSucc (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k + 1) where
  toFun
    | .inl () => 0
    | .inr i => i.succ
  invFun := Fin.cases (.inl ()) .inr
  left_inv x := by rcases x with ⟨⟨⟩⟩ | i <;> simp
  right_inv j := Fin.cases rfl (fun _ ↦ rfl) j

/-- For `1 ≤ k`, the characteristic polynomial of `splittingFactorMatrix c₁ c₂ k` equals
$X^{k - 1} (X^2 - c_1 X - k c_2^2)$. -/
theorem charpoly_splittingFactorMatrix (c₁ c₂ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (splittingFactorMatrix c₁ c₂ k).charpoly =
      Polynomial.X ^ (k - 1) *
        (Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X - Polynomial.C ((k : ℝ) * c₂ ^ 2)) := by
  let A : Matrix Unit Unit ℝ[X] := Matrix.of fun _ _ ↦ Polynomial.X - Polynomial.C c₁
  let B : Matrix Unit (Fin k) ℝ := Matrix.of fun _ _ ↦ -c₂
  let Cmat : Matrix (Fin k) Unit ℝ := Matrix.of fun _ _ ↦ -c₂
  have hsub :
      (splittingFactorMatrix c₁ c₂ k).charmatrix.submatrix
          (unitSumFinEquivFinSucc k) (unitSumFinEquivFinSucc k) =
        Matrix.fromBlocks A (B.map Polynomial.C) (Cmat.map Polynomial.C)
          ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin k) (Fin k) ℝ[X])) := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp [unitSumFinEquivFinSucc, A, Matrix.charmatrix_apply_eq]
    · have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp [unitSumFinEquivFinSucc, B,
        (splittingFactorMatrix c₁ c₂ k).charmatrix_apply_ne 0 j.succ hne]
    · simp [unitSumFinEquivFinSucc, Cmat]
    · by_cases hij : i = j
      · subst hij
        simp [unitSumFinEquivFinSucc, Matrix.charmatrix_apply_eq, Fin.succ_ne_zero]
      · simp [unitSumFinEquivFinSucc, hij, Fin.succ_ne_zero]
  have hdet_eq :
      (splittingFactorMatrix c₁ c₂ k).charpoly =
        (Matrix.fromBlocks A (B.map Polynomial.C) (Cmat.map Polynomial.C)
          ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin k) (Fin k) ℝ[X]))).det := by
    rw [Matrix.charpoly, ← Matrix.det_submatrix_equiv_self (unitSumFinEquivFinSucc k), hsub]
  have hschur := det_fromBlocks_X_botRight A B Cmat
  rw [← hdet_eq, Fintype.card_unit, pow_one, Fintype.card_fin] at hschur
  have h11 :
      ((Polynomial.X : ℝ[X]) • A - (B * Cmat).map Polynomial.C).det =
        Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X -
          Polynomial.C ((k : ℝ) * c₂ ^ 2) := by
    rw [Matrix.det_unique]
    have hbc : (B * Cmat) () () = (k : ℝ) * c₂ ^ 2 := by
      simp [B, Cmat, Matrix.mul_apply, sq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, A,
      Matrix.of_apply, hbc]
    ring
  rw [h11] at hschur
  have hk_pow : (Polynomial.X : ℝ[X]) ^ k = Polynomial.X ^ (k - 1) * Polynomial.X := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_add, pow_one]
  refine mul_right_cancel₀ Polynomial.X_ne_zero ?_
  rw [hschur, hk_pow]
  ring

/-- The characteristic-polynomial energy of `splittingFactorMatrix c₁ c₂ k` equals
$\sqrt{c_1^2 + 4 k c_2^2}$ for all `c₁, c₂ : ℝ` and all `k : ℕ`. -/
theorem charpolyEnergy_splittingFactorMatrix (c₁ c₂ : ℝ) (k : ℕ) :
    (splittingFactorMatrix c₁ c₂ k).charpolyEnergy =
      Real.sqrt (c₁ ^ 2 + 4 * (k : ℝ) * c₂ ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcp :
        (splittingFactorMatrix c₁ c₂ 0).charpoly = Polynomial.X - Polynomial.C c₁ := by
      rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
      simp
    rw [Matrix.charpolyEnergy_def, hcp, Polynomial.roots_X_sub_C, Multiset.map_singleton,
      Multiset.sum_singleton]
    simp [Real.sqrt_sq_eq_abs]
  · let Δ : ℝ := c₁ ^ 2 + 4 * (k : ℝ) * c₂ ^ 2
    let s : ℝ := Real.sqrt Δ
    let r₁ : ℝ := (c₁ + s) / 2
    let r₂ : ℝ := (c₁ - s) / 2
    have hΔ : 0 ≤ Δ := by positivity
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ
    have hc₁_abs : |c₁| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs]
      have hterm : 0 ≤ 4 * (k : ℝ) * c₂ ^ 2 := by positivity
      exact Real.sqrt_le_sqrt (by dsimp [Δ]; linarith)
    have hc₁_bounds := abs_le.mp hc₁_abs
    have hr₁_nonneg : 0 ≤ r₁ := by dsimp [r₁]; linarith
    have hr₂_nonpos : r₂ ≤ 0 := by dsimp [r₂]; linarith
    have hquad :
        Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X - Polynomial.C ((k : ℝ) * c₂ ^ 2) =
          (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
      have hsum : r₁ + r₂ = c₁ := by dsimp [r₁, r₂]; ring
      have hprod : r₁ * r₂ = -((k : ℝ) * c₂ ^ 2) := by
        calc
          r₁ * r₂ = (c₁ ^ 2 - s ^ 2) / 4 := by dsimp [r₁, r₂]; ring
          _ = -((k : ℝ) * c₂ ^ 2) := by rw [hs_sq]; dsimp [Δ]; ring
      calc
        Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X - Polynomial.C ((k : ℝ) * c₂ ^ 2)
            = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
                Polynomial.C (r₁ * r₂) := by
              rw [hsum, hprod, Polynomial.C_neg, sub_eq_add_neg]
        _ = Polynomial.X ^ 2 - (Polynomial.C r₁ + Polynomial.C r₂) * Polynomial.X +
              Polynomial.C r₁ * Polynomial.C r₂ := by
              rw [Polynomial.C_add, Polynomial.C_mul]
        _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by ring
    have hpow : (Polynomial.X : ℝ[X]) ^ (k - 1) = (Polynomial.X - Polynomial.C 0) ^ (k - 1) := by
      simp
    have hp_ne : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (k - 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)
    have hq₁_ne : Polynomial.X - Polynomial.C r₁ ≠ 0 := Polynomial.X_sub_C_ne_zero r₁
    have hq₂_ne : Polynomial.X - Polynomial.C r₂ ≠ 0 := Polynomial.X_sub_C_ne_zero r₂
    rw [Matrix.charpolyEnergy_def, charpoly_splittingFactorMatrix c₁ c₂ hk, hpow, hquad,
      Matrix.sum_abs_roots_mul hp_ne (mul_ne_zero hq₁_ne hq₂_ne),
      Matrix.sum_abs_roots_mul hq₁_ne hq₂_ne, Matrix.sum_map_abs_roots_X_sub_C_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [abs_zero, mul_zero, zero_add, Multiset.map_singleton, Multiset.sum_singleton,
      abs_of_nonneg hr₁_nonneg, abs_of_nonpos hr₂_nonpos]
    dsimp [r₁, r₂, s, Δ]
    ring

/-- Canonical vertex bijection identifying `V ⊕ (Fin k × V)` of `G.multiSplittingGraph k` with
`Fin (k + 1) × V` by sending `Sum.inl u` to `(0, u)` and `Sum.inr (i, u)` to `(i.succ, u)`. -/
def multiSplittingEquiv (k : ℕ) (V : Type*) : V ⊕ (Fin k × V) ≃ Fin (k + 1) × V where
  toFun
    | .inl u => (0, u)
    | .inr (i, u) => (i.succ, u)
  invFun p := Fin.cases (.inl p.2) (fun i ↦ .inr (i, p.2)) p.1
  left_inv
    | .inl _ => rfl
    | .inr (_, _) => by simp
  right_inv := fun ⟨j, _⟩ ↦ Fin.cases rfl (fun _ ↦ rfl) j

@[simp]
theorem multiSplittingEquiv_symm_zero {V : Type*} (k : ℕ) (u : V) :
    (multiSplittingEquiv k V).symm (0, u) = .inl u := by rfl

@[simp]
theorem multiSplittingEquiv_symm_succ {V : Type*} (k : ℕ) (i : Fin k) (u : V) :
    (multiSplittingEquiv k V).symm (i.succ, u) = .inr (i, u) := by simp [multiSplittingEquiv]

/-- Under `multiSplittingEquiv`, the adjacency matrix of `G.multiSplittingGraph k` equals the
Kronecker product `splittingFactorMatrix 1 1 k ⊗ₖ G.adjMatrix ℝ`. -/
theorem reindex_adjMatrix_multiSplittingGraph {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Matrix.reindex (multiSplittingEquiv k V) (multiSplittingEquiv k V)
        ((G.multiSplittingGraph k).adjMatrix ℝ) =
      splittingFactorMatrix 1 1 k ⊗ₖ G.adjMatrix ℝ := by
  ext ⟨a, u⟩ ⟨b, v⟩
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply, Fin.succ_ne_zero]
  · simp [SimpleGraph.adjMatrix_apply, Fin.succ_ne_zero]
  · simp [SimpleGraph.adjMatrix_apply, Fin.succ_ne_zero]

/-- The adjacency energy of `G.multiSplittingGraph k` equals $\sqrt{4k + 1}\, E_A(G)$. -/
theorem energy_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.multiSplittingGraph k).energy = Real.sqrt (4 * (k : ℝ) + 1) * G.energy := by
  rw [SimpleGraph.energy_eq_charpolyEnergy, SimpleGraph.energy_eq_charpolyEnergy,
    ← charpolyEnergy_reindex (multiSplittingEquiv k V), reindex_adjMatrix_multiSplittingGraph,
    charpolyEnergy_kronecker_of_isHermitian' (isHermitian_splittingFactorMatrix 1 1 k)
      G.isHermitian_adjMatrix_real,
    charpolyEnergy_splittingFactorMatrix]
  congr 2
  ring

/-- For an `r`-regular finite simple graph `G` with `1 ≤ r`, reindexing `absMatrix
(G.multiSplittingGraph k)` along `multiSplittingEquiv` yields `D ⊗ₖ G.adjMatrix ℝ`, where `D` is
`splittingFactorMatrix` with diagonal weight $\sqrt{(2r(k + 1) - 2) / (2r(k + 1))}$ and
off-diagonal weight $\sqrt{(r(k + 2) - 2) / (r(k + 2))}$. -/
theorem reindex_absMatrix_multiSplittingGraph_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (k : ℕ) :
    Matrix.reindex (multiSplittingEquiv k V) (multiSplittingEquiv k V)
        (absMatrix (G.multiSplittingGraph k)) =
      splittingFactorMatrix
        (Real.sqrt ((2 * (r : ℝ) * ((k : ℝ) + 1) - 2) / (2 * (r : ℝ) * ((k : ℝ) + 1))))
        (Real.sqrt (((r : ℝ) * ((k : ℝ) + 2) - 2) / ((r : ℝ) * ((k : ℝ) + 2)))) k ⊗ₖ
      G.adjMatrix ℝ := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hw00 :
      Real.sqrt ((((k : ℝ) + 1) * (r : ℝ) - 1) / (((k : ℝ) + 1) * (r : ℝ))) =
        Real.sqrt ((2 * (r : ℝ) * ((k : ℝ) + 1) - 2) / (2 * (r : ℝ) * ((k : ℝ) + 1))) := by
    congr 1
    field_simp [hr0, hk1]
  have hw0s :
      absWeight (((k : ℝ) + 1) * (r : ℝ)) (r : ℝ) =
        Real.sqrt (((r : ℝ) * ((k : ℝ) + 2) - 2) / ((r : ℝ) * ((k : ℝ) + 2))) := by
    rw [absWeight_def]
    congr 1
    ring
  ext ⟨a, u⟩ ⟨b, v⟩
  by_cases huv : G.Adj u v
  · refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · simpa [absWeight_self, huv, SimpleGraph.adjMatrix_apply,
        G.degree_multiSplittingGraph_inl, hreg u, hreg v] using hw00
    · simpa [huv, SimpleGraph.adjMatrix_apply, Fin.succ_ne_zero,
        G.degree_multiSplittingGraph_inl, G.degree_multiSplittingGraph_inr, hreg u, hreg v]
        using hw0s
    · simpa [huv, SimpleGraph.adjMatrix_apply, Fin.succ_ne_zero,
        G.degree_multiSplittingGraph_inl, G.degree_multiSplittingGraph_inr, hreg u, hreg v,
        absWeight_comm (r : ℝ)] using hw0s
    · simp [huv, SimpleGraph.adjMatrix_apply, Fin.succ_ne_zero]
  · refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
      simp [huv, SimpleGraph.adjMatrix_apply]

/-- For an `r`-regular finite simple graph `G` with `1 ≤ r` and any `k : ℕ`, the $ABS$ energy of
`G.multiSplittingGraph k` in terms of `G.energy` equals
$\sqrt{\frac{4 r k^3 + (13 r - 8) k^2 + (11 r - 9) k + 2 r - 2}{r (k + 1) (k + 2)}}\, E_A(G)$. -/
theorem absEnergy_multiSplittingGraph_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (k : ℕ) :
    absEnergy (G.multiSplittingGraph k) =
      Real.sqrt ((4 * (r : ℝ) * (k : ℝ) ^ 3 + (13 * (r : ℝ) - 8) * (k : ℝ) ^ 2 +
        (11 * (r : ℝ) - 9) * (k : ℝ) + 2 * (r : ℝ) - 2) /
        ((r : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) * G.energy := by
  have hr_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have h1_nonneg :
      0 ≤ (2 * (r : ℝ) * ((k : ℝ) + 1) - 2) / (2 * (r : ℝ) * ((k : ℝ) + 1)) :=
    div_nonneg (by nlinarith) (by positivity)
  have h2_nonneg :
      0 ≤ ((r : ℝ) * ((k : ℝ) + 2) - 2) / ((r : ℝ) * ((k : ℝ) + 2)) :=
    div_nonneg (by nlinarith) (by positivity)
  rw [absEnergy_eq_charpolyEnergy_absMatrix,
    ← charpolyEnergy_reindex (multiSplittingEquiv k V),
    reindex_absMatrix_multiSplittingGraph_of_isRegularOfDegree hreg hr,
    charpolyEnergy_kronecker_of_isHermitian' (isHermitian_splittingFactorMatrix _ _ k)
      G.isHermitian_adjMatrix_real,
    charpolyEnergy_splittingFactorMatrix, ← SimpleGraph.energy_eq_charpolyEnergy]
  congr 2
  rw [Real.sq_sqrt h1_nonneg, Real.sq_sqrt h2_nonneg]
  field_simp [hr_pos.ne', hk1_pos.ne', hk2_pos.ne']
  ring

/-- For an `r`-regular finite simple graph `G` with `1 ≤ r` and any `k : ℕ`, the $ABS$ energy of
`G.multiSplittingGraph k` in terms of `(G.multiSplittingGraph k).energy` equals
$\sqrt{\frac{4 r k^3 + (13 r - 8) k^2 + (11 r - 9) k + 2 r - 2}{r (k + 1) (k + 2) (4k + 1)}}\,
E_A(Spl_k(G))$. -/
theorem absEnergy_multiSplittingGraph_eq_mul_energy_multiSplittingGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) (k : ℕ) :
    absEnergy (G.multiSplittingGraph k) =
      Real.sqrt ((4 * (r : ℝ) * (k : ℝ) ^ 3 + (13 * (r : ℝ) - 8) * (k : ℝ) ^ 2 +
        (11 * (r : ℝ) - 9) * (k : ℝ) + 2 * (r : ℝ) - 2) /
        ((r : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (4 * (k : ℝ) + 1))) *
        (G.multiSplittingGraph k).energy := by
  have hr_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnum_nonneg :
      0 ≤ 4 * (r : ℝ) * (k : ℝ) ^ 3 + (13 * (r : ℝ) - 8) * (k : ℝ) ^ 2 +
        (11 * (r : ℝ) - 9) * (k : ℝ) + 2 * (r : ℝ) - 2 := by
    have hk_sq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    have hk_cube : 0 ≤ (k : ℝ) ^ 3 := by positivity
    nlinarith
  have hden_pos : 0 < (r : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have h4k1_pos : 0 < 4 * (k : ℝ) + 1 := by positivity
  have hsqrt_ne : Real.sqrt (4 * (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h4k1_pos).ne'
  have hcoef :
      Real.sqrt ((4 * (r : ℝ) * (k : ℝ) ^ 3 + (13 * (r : ℝ) - 8) * (k : ℝ) ^ 2 +
          (11 * (r : ℝ) - 9) * (k : ℝ) + 2 * (r : ℝ) - 2) /
          ((r : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (4 * (k : ℝ) + 1))) *
        Real.sqrt (4 * (k : ℝ) + 1) =
      Real.sqrt ((4 * (r : ℝ) * (k : ℝ) ^ 3 + (13 * (r : ℝ) - 8) * (k : ℝ) ^ 2 +
          (11 * (r : ℝ) - 9) * (k : ℝ) + 2 * (r : ℝ) - 2) /
          ((r : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    rw [← div_div _ ((r : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) (4 * (k : ℝ) + 1),
      Real.sqrt_div (div_nonneg hnum_nonneg hden_pos.le), div_mul_cancel₀ _ hsqrt_ne]
  rw [absEnergy_multiSplittingGraph_of_isRegularOfDegree hreg hr k, energy_multiSplittingGraph,
    ← mul_assoc, hcoef]

end SplittingGraph

/-! ### 2. All-Ones Matrix $J_k$ and $ABS$ Energy of $k$-Shadow Graphs -/

section ShadowGraph

/-- The real $k \times k$ all-ones matrix `SimpleGraph.allOnesMatrix (Fin k) ℝ` is Hermitian. -/
theorem isHermitian_allOnesMatrix_fin (k : ℕ) :
    (SimpleGraph.allOnesMatrix (Fin k) ℝ).IsHermitian :=
  isHermitian_of_isSymm (SimpleGraph.isSymm_allOnesMatrix (Fin k) ℝ)

/-- For `1 ≤ k`, the characteristic polynomial of `SimpleGraph.allOnesMatrix (Fin k) ℝ` equals
$(X - k) X^{k - 1}$. -/
theorem charpoly_allOnesMatrix_fin {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.allOnesMatrix (Fin k) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) * Polynomial.X ^ (k - 1) := by
  let col : Matrix (Fin k) Unit ℝ := Matrix.of fun _ _ ↦ 1
  let row : Matrix Unit (Fin k) ℝ := Matrix.of fun _ _ ↦ 1
  let P : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ[X] :=
    Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin k) (Fin k) ℝ[X]))
      (col.map Polynomial.C) (row.map Polynomial.C) (1 : Matrix Unit Unit ℝ[X])
  have hdet_one : IsUnit (1 : Matrix Unit Unit ℝ[X]).det := by simp
  have hbot : P.det = (SimpleGraph.allOnesMatrix (Fin k) ℝ).charpoly := by
    dsimp [P]
    rw [det_fromBlocks_of_isUnit_botRight _ _ _ _ hdet_one, Matrix.det_one, one_mul, inv_one,
      Matrix.mul_one, Matrix.charpoly]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [col, row, Matrix.mul_apply, Matrix.charmatrix_apply_eq]
    · simp [col, row, hij, Matrix.mul_apply]
  have htop := det_fromBlocks_X_topLeft col row (1 : Matrix Unit Unit ℝ[X])
  change P.det * (Polynomial.X : ℝ[X]) ^ Fintype.card Unit = _ at htop
  rw [hbot, Fintype.card_unit, pow_one, Fintype.card_fin] at htop
  have h11 :
      ((Polynomial.X : ℝ[X]) • (1 : Matrix Unit Unit ℝ[X]) -
          (row * col).map Polynomial.C).det =
        Polynomial.X - Polynomial.C (k : ℝ) := by
    rw [Matrix.det_unique]
    simp [row, col, Matrix.mul_apply]
  rw [h11] at htop
  have hk_pow : (Polynomial.X : ℝ[X]) ^ k = Polynomial.X ^ (k - 1) * Polynomial.X := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_add, pow_one]
  refine mul_right_cancel₀ Polynomial.X_ne_zero ?_
  rw [htop, hk_pow]
  ring

/-- The characteristic-polynomial energy of `SimpleGraph.allOnesMatrix (Fin k) ℝ` equals `k` for
all `k : ℕ`. -/
theorem charpolyEnergy_allOnesMatrix_fin (k : ℕ) :
    (SimpleGraph.allOnesMatrix (Fin k) ℝ).charpolyEnergy = (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Matrix.charpolyEnergy_def, Matrix.charpoly, Matrix.det_isEmpty]
    simp
  · have hpow : (Polynomial.X : ℝ[X]) ^ (k - 1) = (Polynomial.X - Polynomial.C 0) ^ (k - 1) := by
      simp
    have h1 : Polynomial.X - Polynomial.C (k : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (k - 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)
    rw [Matrix.charpolyEnergy_def, charpoly_allOnesMatrix_fin hk, hpow,
      Matrix.sum_abs_roots_mul h1 h2, Polynomial.roots_X_sub_C,
      Matrix.sum_map_abs_roots_X_sub_C_pow]
    simp

/-- The adjacency matrix of `G.shadowGraph k` decomposes as the Kronecker product
`SimpleGraph.allOnesMatrix (Fin k) ℝ ⊗ₖ G.adjMatrix ℝ`. -/
theorem adjMatrix_shadowGraph_eq_allOnesMatrix_kronecker {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.shadowGraph k).adjMatrix ℝ = SimpleGraph.allOnesMatrix (Fin k) ℝ ⊗ₖ G.adjMatrix ℝ :=
  G.adjMatrix_shadowGraph k ℝ

/-- The adjacency energy of `G.shadowGraph k` equals $k\, E_A(G)$. -/
theorem energy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.shadowGraph k).energy = (k : ℝ) * G.energy := by
  rw [SimpleGraph.energy_eq_charpolyEnergy, SimpleGraph.energy_eq_charpolyEnergy,
    adjMatrix_shadowGraph_eq_allOnesMatrix_kronecker,
    charpolyEnergy_kronecker_of_isHermitian' (isHermitian_allOnesMatrix_fin k)
      G.isHermitian_adjMatrix_real,
    charpolyEnergy_allOnesMatrix_fin]

/-- The $k$-shadow graph `G.shadowGraph k` of an `r`-regular finite simple graph is
`(k * r)`-regular. -/
theorem isRegularOfDegree_shadowGraph {V : Type*} [Fintype V] {k r : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree r) :
    (G.shadowGraph k).IsRegularOfDegree (k * r) :=
  fun ⟨j, u⟩ ↦ by rw [G.degree_shadowGraph j u, hreg u]

/-- For an `r`-regular finite simple graph `G` with `1 ≤ k` and `1 ≤ r`, the $ABS$ matrix of
`G.shadowGraph k` equals $\sqrt{1 - 1 / (kr)} \cdot (J_k \otimes A(G))$. -/
theorem absMatrix_shadowGraph_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    absMatrix (G.shadowGraph k) =
      Real.sqrt (1 - 1 / ((k : ℝ) * (r : ℝ))) •
        (SimpleGraph.allOnesMatrix (Fin k) ℝ ⊗ₖ G.adjMatrix ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [absMatrix_def,
    (G.shadowGraph k).weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree absWeight
      (isRegularOfDegree_shadowGraph hreg),
    adjMatrix_shadowGraph_eq_allOnesMatrix_kronecker, absWeight_self]
  congr 2
  push_cast
  rw [sub_div, div_self (mul_ne_zero hk0 hr0)]

/-- For an `r`-regular finite simple graph `G` with `1 ≤ k` and `1 ≤ r`, the $ABS$ energy of
`G.shadowGraph k` in terms of `G.energy` equals $k \sqrt{1 - 1 / (kr)}\, E_A(G)$. -/
theorem absEnergy_shadowGraph_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    absEnergy (G.shadowGraph k) =
      (k : ℝ) * Real.sqrt (1 - 1 / ((k : ℝ) * (r : ℝ))) * G.energy := by
  let c : ℝ := Real.sqrt (1 - 1 / ((k : ℝ) * (r : ℝ)))
  have hK : (SimpleGraph.allOnesMatrix (Fin k) ℝ ⊗ₖ G.adjMatrix ℝ).IsHermitian :=
    isHermitian_kronecker (isHermitian_allOnesMatrix_fin k) G.isHermitian_adjMatrix_real
  rw [absEnergy_eq_charpolyEnergy_absMatrix, absMatrix_shadowGraph_of_isRegularOfDegree hreg hk hr,
    ← (hK.smul (IsSelfAdjoint.all c)).energy_eq_charpolyEnergy, hK.energy_smul c,
    abs_of_nonneg (Real.sqrt_nonneg _), hK.energy_eq_charpolyEnergy,
    charpolyEnergy_kronecker_of_isHermitian' (isHermitian_allOnesMatrix_fin k)
      G.isHermitian_adjMatrix_real,
    charpolyEnergy_allOnesMatrix_fin, ← SimpleGraph.energy_eq_charpolyEnergy]
  ring

/-- For an `r`-regular finite simple graph `G` with `1 ≤ k` and `1 ≤ r`, the $ABS$ energy of
`G.shadowGraph k` in terms of `(G.shadowGraph k).energy` equals
$\sqrt{1 - 1 / (kr)}\, E_A(D_k(G))$. -/
theorem absEnergy_shadowGraph_eq_mul_energy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    absEnergy (G.shadowGraph k) =
      Real.sqrt (1 - 1 / ((k : ℝ) * (r : ℝ))) * (G.shadowGraph k).energy := by
  rw [absEnergy_shadowGraph_of_isRegularOfDegree hreg hk hr, energy_shadowGraph]
  ring

end ShadowGraph

end Papers.arxiv_2509_02155
