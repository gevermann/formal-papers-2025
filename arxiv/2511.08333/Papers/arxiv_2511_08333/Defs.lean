module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrix Families, Descending Coefficients, and Congruence-Class Sets

Core $\{\pm 1\}$-matrix families, matrix walk sums, descending polynomial coefficients
$\mathsf{c}_k(p)$, and characteristic-polynomial residue-class sets $\mathcal{C}_e(\mathsf{M}_n)$
for the formalization of `arXiv:2511.08333v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».allOnesMatrix`, `Papers.«arxiv-2511.08333».onesVec`,
  `Papers.«arxiv-2511.08333».walkSum`: the all-ones matrix $J$, all-ones vector $\mathbf{1}$, and
  matrix walk sum $\mathbf{1}^\top A^k \mathbf{1}$.
- `Papers.«arxiv-2511.08333».unitDiagPmOneMatrices`,
  `Papers.«arxiv-2511.08333».symmUnitDiagPmOneMatrices`,
  `Papers.«arxiv-2511.08333».skewUnitDiagPmOneMatrices`: the matrix families $\mathsf{U}_n$,
  $\mathsf{S}_n$, and $\mathsf{T}_n$ together with their finite-set counterparts and digraph/graph
  matrix constructors $J - 2 A(\Gamma)$.
- `Papers.«arxiv-2511.08333».polyTopCoeff`: descending polynomial coefficients $\mathsf{c}_k(p)$.
- `Papers.«arxiv-2511.08333».charpolyResidueTuple`, `Papers.«arxiv-2511.08333».charpolyModSet`,
  `Papers.«arxiv-2511.08333».charpolyModFinset`: the residue-class sets
  $\mathcal{C}_e(\mathsf{M}_n)$ modulo $2^e$.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 1 (`paper.tex:82-126`): $\mathsf{U}_n$, $\mathsf{S}_n$, $\mathsf{T}_n$, and
    $\mathcal{C}_e(\mathsf{M}_n)$.
  - Section 2 (`paper.tex:199-201`, `paper.tex:257-260`, `paper.tex:355-358`): $\mathsf{c}_k(p)$,
    $J$, $\mathbf{1}$, and $\mathbf{1}^\top A^k \mathbf{1}$.

## Formalization notes

None in this module (see `## Formalization Notes` in `Papers/arxiv-2511.08333/README.md` for notes
on downstream statements).
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### All-ones matrices, walk sums, and $\{\pm 1\}$-matrix families -/

/-- The all-ones matrix $J$ indexed by $V$ with integer entries. -/
def allOnesMatrix (V : Type*) : Matrix V V ℤ :=
  Matrix.of fun _ _ ↦ 1

lemma allOnesMatrix_def (V : Type*) :
    allOnesMatrix V = Matrix.of fun _ _ ↦ (1 : ℤ) := by
  rfl

@[simp]
theorem allOnesMatrix_apply (V : Type*) (u v : V) :
    allOnesMatrix V u v = 1 := by
  rfl

@[simp]
theorem transpose_allOnesMatrix (V : Type*) :
    (allOnesMatrix V)ᵀ = allOnesMatrix V := by
  ext u v
  simp

theorem allOnesMatrix_reindex {U V : Type*} (e : U ≃ V) :
    Matrix.reindex e e (allOnesMatrix U) = allOnesMatrix V := by
  ext u v
  simp

/-- The all-ones vector $\mathbf{1}$ indexed by $V$ with integer entries. -/
def onesVec (V : Type*) : V → ℤ :=
  fun _ ↦ 1

lemma onesVec_def (V : Type*) :
    onesVec V = fun _ ↦ (1 : ℤ) := by
  rfl

@[simp]
theorem onesVec_apply (V : Type*) (v : V) :
    onesVec V v = 1 := by
  rfl

theorem vecMulVec_onesVec (V : Type*) :
    vecMulVec (onesVec V) (onesVec V) = allOnesMatrix V := by
  ext u v
  simp [vecMulVec_apply]

/-- Total $k$-step matrix walk sum $\mathbf{1}^\top A^k \mathbf{1} = \sum_{u, v} [A^k]_{u, v}$. -/
def walkSum {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) (k : ℕ) : ℤ :=
  onesVec V ⬝ᵥ ((A ^ k) *ᵥ onesVec V)

lemma walkSum_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) (k : ℕ) :
    walkSum A k = onesVec V ⬝ᵥ ((A ^ k) *ᵥ onesVec V) := by
  rfl

theorem walkSum_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) (k : ℕ) :
    walkSum A k = ∑ u : V, ∑ v : V, (A ^ k) u v := by
  simp [walkSum_def, dotProduct, mulVec]

@[simp]
theorem walkSum_zero {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) :
    walkSum A 0 = Fintype.card V := by
  simp [walkSum_eq_sum, Matrix.one_apply]

@[simp]
theorem walkSum_zero_matrix {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    walkSum (0 : Matrix V V ℤ) k = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [walkSum_eq_sum, zero_pow hk0]

theorem walkSum_reindex {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (e : U ≃ V) (A : Matrix U U ℤ) (k : ℕ) :
    walkSum (Matrix.reindex e e A) k = walkSum A k := by
  rw [walkSum_eq_sum, walkSum_eq_sum]
  have hpow : (Matrix.reindex e e A) ^ k = Matrix.reindex e e (A ^ k) := by
    simpa using ((Matrix.reindexAlgEquiv ℤ ℤ e).map_pow A k).symm
  rw [hpow, ← e.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← e.sum_comp]
  simp

/-- Predicate for $\{\pm 1\}$-matrices with unit diagonal (`1` on the diagonal and `±1`
everywhere). -/
def IsUnitDiagPmOneMatrix {V : Type*} (M : Matrix V V ℤ) : Prop :=
  (∀ i : V, M i i = 1) ∧ ∀ i j : V, M i j = 1 ∨ M i j = -1

lemma isUnitDiagPmOneMatrix_def {V : Type*} (M : Matrix V V ℤ) :
    IsUnitDiagPmOneMatrix M =
      ((∀ i : V, M i i = 1) ∧ ∀ i j : V, M i j = 1 ∨ M i j = -1) := by
  rfl

@[simp]
theorem isUnitDiagPmOneMatrix_iff {V : Type*} {M : Matrix V V ℤ} :
    IsUnitDiagPmOneMatrix M ↔
      (∀ i : V, M i i = 1) ∧ ∀ i j : V, M i j = 1 ∨ M i j = -1 := by
  rfl

/-- The set $\mathsf{U}_n$ of $n \times n$ $\{\pm 1\}$-matrices with all diagonal entries equal to
$1$. -/
def unitDiagPmOneMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℤ) :=
  {M | IsUnitDiagPmOneMatrix M}

lemma unitDiagPmOneMatrices_def (n : ℕ) :
    unitDiagPmOneMatrices n = {M | IsUnitDiagPmOneMatrix M} := by
  rfl

@[simp]
theorem mem_unitDiagPmOneMatrices {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ unitDiagPmOneMatrices n ↔ IsUnitDiagPmOneMatrix M := by
  rfl

/-- The set $\mathsf{S}_n$ of symmetric matrices in $\mathsf{U}_n$. -/
def symmUnitDiagPmOneMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℤ) :=
  {M | M ∈ unitDiagPmOneMatrices n ∧ Mᵀ = M}

lemma symmUnitDiagPmOneMatrices_def (n : ℕ) :
    symmUnitDiagPmOneMatrices n = {M | M ∈ unitDiagPmOneMatrices n ∧ Mᵀ = M} := by
  rfl

@[simp]
theorem mem_symmUnitDiagPmOneMatrices {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ symmUnitDiagPmOneMatrices n ↔ IsUnitDiagPmOneMatrix M ∧ Mᵀ = M := by
  rfl

/-- The set $\mathsf{T}_n$ of skew-symmetric matrices in $\mathsf{U}_n$, defined by
$(M - I)^\top = -(M - I)$. -/
def skewUnitDiagPmOneMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℤ) :=
  {M | M ∈ unitDiagPmOneMatrices n ∧ (M - 1)ᵀ = -(M - 1)}

lemma skewUnitDiagPmOneMatrices_def (n : ℕ) :
    skewUnitDiagPmOneMatrices n =
      {M | M ∈ unitDiagPmOneMatrices n ∧ (M - 1)ᵀ = -(M - 1)} := by
  rfl

@[simp]
theorem mem_skewUnitDiagPmOneMatrices {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ skewUnitDiagPmOneMatrices n ↔
      IsUnitDiagPmOneMatrix M ∧ (M - 1)ᵀ = -(M - 1) := by
  rfl

/-- The $\{\pm 1\}$-matrix $J - 2 A(\Gamma)$ associated to a digraph $\Gamma$. -/
noncomputable def pmOneMatrixOfDigraph {V : Type*} (D : Digraph V) : Matrix V V ℤ :=
  allOnesMatrix V - (2 : ℤ) • D.adjMatrix ℤ

lemma pmOneMatrixOfDigraph_def {V : Type*} (D : Digraph V) :
    pmOneMatrixOfDigraph D = allOnesMatrix V - (2 : ℤ) • D.adjMatrix ℤ := by
  rfl

theorem pmOneMatrixOfDigraph_apply {V : Type*} (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    pmOneMatrixOfDigraph D u v = if D.Adj u v then -1 else 1 := by
  change (allOnesMatrix V - (2 : ℤ) • D.adjMatrix ℤ) u v = if D.Adj u v then -1 else 1
  rw [Matrix.sub_apply, allOnesMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : D.Adj u v
  · rw [Digraph.adjMatrix_apply_of_adj h]
    simp [h]
  · rw [Digraph.adjMatrix_apply_of_not_adj h]
    simp [h]

/-- The symmetric $\{\pm 1\}$-matrix $J - 2 A(\Gamma)$ associated to a simple graph $\Gamma$. -/
noncomputable def pmOneMatrixOfGraph {V : Type*} (G : SimpleGraph V) : Matrix V V ℤ := by
  classical exact allOnesMatrix V - (2 : ℤ) • G.adjMatrix ℤ

lemma pmOneMatrixOfGraph_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    pmOneMatrixOfGraph G = allOnesMatrix V - (2 : ℤ) • G.adjMatrix ℤ := by
  classical
  ext u v
  simp [pmOneMatrixOfGraph, SimpleGraph.adjMatrix_apply]

@[simp]
theorem toDigraph_adjMatrix_int {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.adjMatrix ℤ = G.adjMatrix ℤ := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj u v
  · simpa [h] using (Digraph.adjMatrix_apply_of_adj (D := G.toDigraph) (R := ℤ) h)
  · simpa [h] using (Digraph.adjMatrix_apply_of_not_adj (D := G.toDigraph) (R := ℤ) h)

@[simp]
theorem pmOneMatrixOfDigraph_toDigraph {V : Type*} (G : SimpleGraph V) :
    pmOneMatrixOfDigraph G.toDigraph = pmOneMatrixOfGraph G := by
  classical
  rw [pmOneMatrixOfDigraph_def, pmOneMatrixOfGraph_def, toDigraph_adjMatrix_int]

/-- Finite set of all $n \times n$ unit-diagonal $\{\pm 1\}$-matrices $\mathsf{U}_n$. -/
noncomputable def unitDiagPmOneFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) := by
  classical
  exact ((Fintype.piFinset fun i : Fin n ↦
    Fintype.piFinset fun j : Fin n ↦
      if i = j then ({1} : Finset ℤ) else ({1, -1} : Finset ℤ)).map
    ⟨Matrix.of, Matrix.of.injective⟩)

@[simp]
theorem mem_unitDiagPmOneFinset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ unitDiagPmOneFinset n ↔ M ∈ unitDiagPmOneMatrices n := by
  classical
  simp only [unitDiagPmOneFinset, mem_map, Function.Embedding.coeFn_mk, Fintype.mem_piFinset,
    mem_unitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · simpa using hf i i
    · by_cases hij : i = j
      · subst hij
        left
        simpa using hf i i
      · simpa [hij] using hf i j
  · rintro ⟨hdiag, hpm⟩
    refine ⟨M, fun i j ↦ ?_, rfl⟩
    by_cases hij : i = j
    · subst hij
      simp [hdiag i]
    · simpa [hij] using hpm i j

@[simp]
theorem coe_unitDiagPmOneFinset (n : ℕ) :
    (unitDiagPmOneFinset n : Set (Matrix (Fin n) (Fin n) ℤ)) = unitDiagPmOneMatrices n := by
  ext M
  exact mem_unitDiagPmOneFinset

/-- Finite set $\mathsf{S}_n$ of symmetric unit-diagonal $\{\pm 1\}$-matrices. -/
noncomputable def symmUnitDiagPmOneFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) := by
  classical exact (unitDiagPmOneFinset n).filter fun M ↦ Mᵀ = M

@[simp]
theorem mem_symmUnitDiagPmOneFinset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ symmUnitDiagPmOneFinset n ↔ M ∈ symmUnitDiagPmOneMatrices n := by
  classical simp [symmUnitDiagPmOneFinset]

@[simp]
theorem coe_symmUnitDiagPmOneFinset (n : ℕ) :
    (symmUnitDiagPmOneFinset n : Set (Matrix (Fin n) (Fin n) ℤ)) =
      symmUnitDiagPmOneMatrices n := by
  ext M
  exact mem_symmUnitDiagPmOneFinset

/-- Finite set $\mathsf{T}_n$ of skew-symmetric unit-diagonal $\{\pm 1\}$-matrices. -/
noncomputable def skewUnitDiagPmOneFinset (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) := by
  classical exact (unitDiagPmOneFinset n).filter fun M ↦ (M - 1)ᵀ = -(M - 1)

@[simp]
theorem mem_skewUnitDiagPmOneFinset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ skewUnitDiagPmOneFinset n ↔ M ∈ skewUnitDiagPmOneMatrices n := by
  classical simp [skewUnitDiagPmOneFinset]

@[simp]
theorem coe_skewUnitDiagPmOneFinset (n : ℕ) :
    (skewUnitDiagPmOneFinset n : Set (Matrix (Fin n) (Fin n) ℤ)) =
      skewUnitDiagPmOneMatrices n := by
  ext M
  exact mem_skewUnitDiagPmOneFinset

/-! ### Descending polynomial coefficients and residue-class sets -/

/-- Descending coefficient $\mathsf{c}_k(p)$ of $x^{\deg p - k}$ in $p(x)$, equal to $0$ when
$k > \deg p$. -/
def polyTopCoeff {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) : R :=
  if k ≤ p.natDegree then p.coeff (p.natDegree - k) else 0

lemma polyTopCoeff_def {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) :
    polyTopCoeff p k = if k ≤ p.natDegree then p.coeff (p.natDegree - k) else 0 := by
  rfl

@[simp]
theorem polyTopCoeff_zero_left {R : Type*} [Semiring R] (k : ℕ) :
    polyTopCoeff (0 : R[X]) k = 0 := by
  simp [polyTopCoeff_def]

@[simp]
theorem polyTopCoeff_zero_right {R : Type*} [Semiring R] (p : R[X]) :
    polyTopCoeff p 0 = p.leadingCoeff := by
  simp [polyTopCoeff_def]

theorem polyTopCoeff_of_le {R : Type*} [Semiring R] {p : R[X]} {k : ℕ} (hk : k ≤ p.natDegree) :
    polyTopCoeff p k = p.coeff (p.natDegree - k) := by
  simp [polyTopCoeff_def, hk]

theorem polyTopCoeff_of_gt {R : Type*} [Semiring R] {p : R[X]} {k : ℕ} (hk : p.natDegree < k) :
    polyTopCoeff p k = 0 := by
  rw [polyTopCoeff_def, ite_eq_right_iff]
  intro hle
  omega

theorem polyTopCoeff_monic_zero {R : Type*} [Semiring R] {p : R[X]} (hp : p.Monic) :
    polyTopCoeff p 0 = 1 := by
  rw [polyTopCoeff_zero_right, hp.leadingCoeff]

@[simp]
theorem polyTopCoeff_map_of_natDegree_eq {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (p : R[X]) (hd : (p.map f).natDegree = p.natDegree) (k : ℕ) :
    polyTopCoeff (p.map f) k = f (polyTopCoeff p k) := by
  simp only [polyTopCoeff_def, hd, coeff_map]
  split_ifs <;> simp

/-- Cauchy product formula for descending coefficients $\mathsf{c}_k(p \cdot q)$ whenever
$\deg(p \cdot q) = \deg p + \deg q$. -/
theorem polyTopCoeff_mul_of_natDegree_add {R : Type*} [Semiring R] {p q : R[X]}
    (hd : (p * q).natDegree = p.natDegree + q.natDegree) (k : ℕ) :
    polyTopCoeff (p * q) k = ∑ j ∈ range (k + 1), polyTopCoeff p j * polyTopCoeff q (k - j) := by
  by_cases hk : k ≤ p.natDegree + q.natDegree
  · rw [polyTopCoeff_of_le (hd ▸ hk), hd, Polynomial.coeff_mul]
    set N := p.natDegree + q.natDegree - k
    symm
    have hsub :
        ∑ j ∈ range (k + 1), polyTopCoeff p j * polyTopCoeff q (k - j) =
          ∑ j ∈ (range (k + 1)).filter (fun j ↦ j ≤ p.natDegree ∧ k - j ≤ q.natDegree),
            p.coeff (p.natDegree - j) * q.coeff (q.natDegree - (k - j)) := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : j ≤ p.natDegree
      · by_cases h2 : k - j ≤ q.natDegree
        · simp [h1, h2, polyTopCoeff_of_le]
        · simp [h1, h2, polyTopCoeff_of_gt (Nat.lt_of_not_ge h2)]
      · simp [h1, polyTopCoeff_of_gt (Nat.lt_of_not_ge h1)]
    rw [hsub]
    have hfilt :
        ∑ x ∈ antidiagonal N, p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ (antidiagonal N).filter (fun x ↦ x.1 ≤ p.natDegree ∧ x.2 ≤ q.natDegree),
            p.coeff x.1 * q.coeff x.2 := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx1 : x.1 ≤ p.natDegree
      · by_cases hx2 : x.2 ≤ q.natDegree
        · simp [hx1, hx2]
        · simp [hx1, hx2, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hx2)]
      · simp [hx1, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hx1)]
    rw [hfilt]
    refine sum_bij (fun j _ ↦ (p.natDegree - j, q.natDegree - (k - j))) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      simp only [mem_filter, mem_antidiagonal, N]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [mem_filter, mem_range] at hj₁ hj₂
      have hfst := congrArg Prod.fst heq
      dsimp at hfst
      omega
    · intro x hx
      simp only [mem_filter, mem_antidiagonal, N] at hx
      refine ⟨p.natDegree - x.1, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        omega
      · ext <;> dsimp <;> omega
    · intros
      rfl
  · rw [polyTopCoeff_of_gt (hd ▸ Nat.lt_of_not_ge hk)]
    symm
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    by_cases h1 : j ≤ p.natDegree
    · have h2 : q.natDegree < k - j := by omega
      rw [polyTopCoeff_of_gt h2, mul_zero]
    · rw [polyTopCoeff_of_gt (Nat.lt_of_not_ge h1), zero_mul]

/-- Residue tuple $(\overline{a_2}^{(e)}, \dots, \overline{a_e}^{(e)})$ of the characteristic
polynomial of $M$ modulo $2^e$. -/
noncomputable def charpolyResidueTuple {n : ℕ} (e : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    Icc 2 e → ZMod (2 ^ e) :=
  fun i ↦ ((polyTopCoeff M.charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e))

lemma charpolyResidueTuple_def {n : ℕ} (e : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    charpolyResidueTuple e M =
      fun i : Icc 2 e ↦ ((polyTopCoeff M.charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e)) := by
  rfl

@[simp]
theorem charpolyResidueTuple_apply {n : ℕ} (e : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (i : Icc 2 e) :
    charpolyResidueTuple e M i = ((polyTopCoeff M.charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e)) := by
  rfl

/-- The set $\mathcal{C}_e(\mathsf{M}_n)$ of congruence-class tuples modulo $2^e$ of characteristic
polynomials of matrices in $\mathsf{M}_n$. -/
noncomputable def charpolyModSet {n : ℕ} (e : ℕ) (S : Set (Matrix (Fin n) (Fin n) ℤ)) :
    Set (Icc 2 e → ZMod (2 ^ e)) :=
  charpolyResidueTuple e '' S

lemma charpolyModSet_def {n : ℕ} (e : ℕ) (S : Set (Matrix (Fin n) (Fin n) ℤ)) :
    charpolyModSet e S = charpolyResidueTuple e '' S := by
  rfl

@[simp]
theorem mem_charpolyModSet {n : ℕ} {e : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℤ)}
    {t : Icc 2 e → ZMod (2 ^ e)} :
    t ∈ charpolyModSet e S ↔ ∃ M ∈ S, charpolyResidueTuple e M = t := by
  rfl

/-- Finite-set version of $\mathcal{C}_e(\mathsf{M}_n)$ on a `Finset` of matrices. -/
noncomputable def charpolyModFinset {n : ℕ} (e : ℕ) (S : Finset (Matrix (Fin n) (Fin n) ℤ)) :
    Finset (Icc 2 e → ZMod (2 ^ e)) := by
  classical exact S.image (charpolyResidueTuple e)

@[simp]
theorem mem_charpolyModFinset {n : ℕ} {e : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    {t : Icc 2 e → ZMod (2 ^ e)} :
    t ∈ charpolyModFinset e S ↔ ∃ M ∈ S, charpolyResidueTuple e M = t := by
  classical simp [charpolyModFinset]

@[simp]
theorem coe_charpolyModFinset {n : ℕ} (e : ℕ) (S : Finset (Matrix (Fin n) (Fin n) ℤ)) :
    (charpolyModFinset e S : Set (Icc 2 e → ZMod (2 ^ e))) =
      charpolyModSet e (S : Set (Matrix (Fin n) (Fin n) ℤ)) := by
  ext t
  simp

end Papers.arxiv_2511_08333
