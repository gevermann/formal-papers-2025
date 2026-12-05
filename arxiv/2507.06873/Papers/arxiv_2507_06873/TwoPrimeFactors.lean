module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2507_06873.Basic
public import Papers.arxiv_2507_06873.Planarity
public import Papers.arxiv_2507_06873.SpectralVariation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Divisibility Relation Graphs with Two Prime Factors and Summary Main Theorems

This file formalizes the spectral theory of divisibility relation graphs $D_n$ when $n$ has two
distinct prime factors, together with the unified summary statements of the paper's main theorem
and intended-domain non-vacuity witnesses, under standard Lean axioms.

First, for distinct primes $p \neq q$ and any $a \ge 0$, we prove that the adjacency matrix
determinant of $D_{p q^a}$ over any commutative ring $R$ is periodic in $a$ of period $6$:
$$\det(A_{D_{p q^a}}) = \det(A_{D_{p q^{a+6}}}).$$
Combining this Schur-complement block periodicity with exact determinant evaluations for
$0 \le a \le 5$ yields the closed-form modulo-$6$ sequence $(-1, 0, 3, 5, 4, 1)$, and hence the
equivalence that $0$ is an eigenvalue of $D_{p q^a}$ if and only if $a \equiv 1 \pmod 6$.

Second, for distinct primes $p \neq q$ and exponents $a \equiv b \equiv 1 \pmod 6$, we construct
the explicit period-$6$ Toeplitz kernel vector (`biprimeZeroVec`) on
`Fin (a + 1) × Fin (b + 1)` and prove that $0$ is an eigenvalue of $D_{p^a q^b}$.

Finally, we assemble direct entrypoints for the summary main theorem items and prove concrete
non-vacuity theorems on composite integers $n \in \{6, 18, 30, 2 \cdot 3^7, 2^7 \cdot 3^7\}$.

## Main declarations

* `Papers.arxiv_2507_06873.Iso.det_adjMatrix_eq`: graph isomorphisms preserve adjacency matrix
  determinants over any commutative ring `R`.
* `Papers.arxiv_2507_06873.hasGraphEigenvalue_zero_iff_det_adjMatrix_eq_zero`: `0` is an
  eigenvalue of a finite simple graph `G` if and only if `(G.adjMatrix ℝ).det = 0`.
* `Papers.arxiv_2507_06873.divisibilityGraphMulPrimePowIsoProdChain`: graph isomorphism
  `divisibilityGraph (p * q ^ a) ≃g comparabilityGraph (Fin 2 × Fin (a + 1))` for distinct primes
  `p ≠ q` and all `a : ℕ`.
* `Papers.arxiv_2507_06873.det_adjMatrix_divisibilityGraph_mul_prime_pow_add_six`: period-$6$
  determinant identity $\det(A_{D_{p q^a}}) = \det(A_{D_{p q^{a+6}}})$ over any commutative ring.
* `Papers.arxiv_2507_06873.det_adjMatrix_divisibilityGraph_mul_prime_pow`: closed-form modulo-$6$
  determinant formula $(-1, 0, 3, 5, 4, 1)$ for $D_{p q^a}$ over any commutative ring.
* `Papers.arxiv_2507_06873.hasGraphEigenvalue_zero_divisibilityGraph_mul_prime_pow_iff`:
  `HasGraphEigenvalue (divisibilityGraph (p * q ^ a)) 0 ↔ a % 6 = 1`.
* `Papers.arxiv_2507_06873.biprimeZeroVec`,
  `Papers.arxiv_2507_06873.adjMatrix_mulVec_biprimeZeroVec`,
  `Papers.arxiv_2507_06873.hasGraphEigenvalue_zero_divisibilityGraph_prime_pow_mul_prime_pow`:
  explicit Toeplitz kernel vector and eigenvalue-$0$ theorem for $D_{p^a q^b}$ when
  $a \equiv b \equiv 1 \pmod 6$.
* `Papers.arxiv_2507_06873.divisibilityCharpoly_dvd_and_sq_dvd_mul_primes`,
  `Papers.arxiv_2507_06873.hasGraphEigenvalue_neg_two_and_one_of_moebius_eq_neg_one`,
  `Papers.arxiv_2507_06873.hasGraphEigenvalue_zero_divisibilityGraph_eq_mul_prime_pow_iff`,
  `Papers.arxiv_2507_06873.hasGraphEigenvalue_zero_divisibilityGraph_eq_prime_pow_mul_prime_pow`:
  combined summary statements matching the items of the paper's opening main theorem.
* `Papers.arxiv_2507_06873.nonvacuity_divisibilityGraph_30`,
  `Papers.arxiv_2507_06873.nonvacuity_divisibilityGraph_6`,
  `Papers.arxiv_2507_06873.nonvacuity_divisibilityGraph_biprime_powers`,
  `Papers.arxiv_2507_06873.nonvacuity_divisibilityGraph_two_seventh_three_seventh`:
  joint intended-domain non-vacuity witnesses.

## Source correspondence

* Theorem 1.2 (1)–(7) (`arxiv_version.tex`, lines 286–298):
  `isTopologicallyPlanar_divisibilityGraph_iff_distinct_primes` (in `Planarity.lean`),
  `divisibilityCharpoly_dvd_and_sq_dvd_mul_primes`,
  `hasGraphEigenvalue_neg_one_divisibilityGraph` and
  `hasGraphEigenvalue_neg_one_divisibilityGraph_iff` (in `SpectralVariation.lean`),
  `hasGraphEigenvalue_neg_two_and_one_of_moebius_eq_neg_one`,
  `hasGraphEigenvalue_zero_of_moebius_eq_one` (in `SpectralVariation.lean`),
  `hasGraphEigenvalue_zero_divisibilityGraph_eq_mul_prime_pow_iff`,
  `hasGraphEigenvalue_zero_divisibilityGraph_eq_prime_pow_mul_prime_pow`.
* Section 3.3, Proposition 3.16 (`arxiv_version.tex`, lines 1319–1401):
  `det_adjMatrix_comparabilityGraph_fin2_add_six`,
  `det_adjMatrix_divisibilityGraph_mul_prime_pow_add_six`.
* Section 3.3, Proposition 3.17 (`arxiv_version.tex`, lines 1403–1411):
  `det_adjMatrix_divisibilityGraph_mul_prime_pow`,
  `hasGraphEigenvalue_zero_divisibilityGraph_mul_prime_pow_iff`.
* Section 3.3, Proposition 3.18 (`arxiv_version.tex`, lines 1414–1643):
  `biprimeZeroVec`, `biprimeZeroVec_ne_zero`, `adjMatrix_mulVec_biprimeZeroVec`,
  `hasGraphEigenvalue_zero_divisibilityGraph_prime_pow_mul_prime_pow`.

## Formalization notes

None in Section 3.3 (for Theorem 1.2 (3)–(4) boundary hypotheses, see `SpectralVariation.lean` and
`Papers/arxiv_2507_06873/README.md`).
-/

public section

namespace Papers.arxiv_2507_06873

open Finset BigOperators
open scoped Matrix Polynomial Papers.arxiv_2507_06873

/-! ### 1. Adjacency determinant invariance, zero eigenvalue criterion, and $D_{p q^a}$ model -/

section DetAndChainIso

namespace Iso

/-- Graph-isomorphic finite simple graphs have equal adjacency matrix determinants over any
commutative ring `R`. -/
theorem det_adjMatrix_eq (R : Type*) [CommRing R] {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (G.adjMatrix R).det = (H.adjMatrix R).det := by
  rw [← e.reindex_adjMatrix R, Matrix.det_reindex_self]

end Iso

/-- Over `ℝ`, `0` is an eigenvalue of a finite simple graph `G` if and only if the determinant of
its real adjacency matrix vanishes. -/
theorem hasGraphEigenvalue_zero_iff_det_adjMatrix_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasGraphEigenvalue G 0 ↔ (G.adjMatrix ℝ).det = 0 := by
  rw [hasGraphEigenvalue_iff_exists_mulVec, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by simp

/-- The adjacency matrix determinant of any finite simple graph over a commutative ring `R` is the
integer cast of its integral adjacency matrix determinant. -/
private theorem adjMatrix_det_eq_intCast (R : Type*) [CommRing R] {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix R).det = (((G.adjMatrix ℤ).det : ℤ) : R) := by
  have hmap : (Int.castRingHom R).mapMatrix (G.adjMatrix ℤ) = G.adjMatrix R := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  rw [← hmap, ← RingHom.map_det]
  rfl

/-- For distinct primes `p ≠ q` and any exponent `a : ℕ` (including `a = 0`), the divisibility
relation graph `divisibilityGraph (p * q ^ a)` is isomorphic to
`Order.comparabilityGraph (Fin 2 × Fin (a + 1))`. -/
@[expose] def divisibilityGraphMulPrimePowIsoProdChain {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a : ℕ) :
    divisibilityGraph (p * q ^ a) ≃g Order.comparabilityGraph (Fin 2 × Fin (a + 1)) :=
  pow_one p ▸ divisibilityGraphIsoProdChain hp hq hpq 1 a

end DetAndChainIso

/-! ### 2. Period-6 determinant law and modulo-6 classification for $D_{p q^a}$ (Section 3.3) -/

section PeriodSixDeterminant

/-- Vertex enumeration `Fin (2 * (a + 1)) ≃ Fin 2 × Fin (a + 1)` listing `(0, 0), ..., (0, a)`
followed by `(1, 0), ..., (1, a)`. -/
private def fin2ProdEquiv (a : ℕ) : Fin (2 * (a + 1)) ≃ Fin 2 × Fin (a + 1) where
  toFun k :=
    (⟨k.val / (a + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos a)).mpr k.isLt⟩,
     ⟨k.val % (a + 1), Nat.mod_lt _ (Nat.succ_pos a)⟩)
  invFun p := ⟨p.1.val * (a + 1) + p.2.val, by
    rcases p with ⟨⟨e, he⟩, ⟨j, hj⟩⟩
    interval_cases e <;> dsimp only <;> omega⟩
  left_inv k := by
    ext
    dsimp only
    rw [mul_comm]
    exact Nat.div_add_mod k.val (a + 1)
  right_inv := fun ⟨e, j⟩ ↦ by
    have hj : j.val < a + 1 := j.isLt
    have hdiv : (e.val * (a + 1) + j.val) / (a + 1) = e.val := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos a), Nat.div_eq_of_lt hj, add_zero]
    have hmod : (e.val * (a + 1) + j.val) % (a + 1) = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    ext <;> dsimp only
    · exact hdiv
    · exact hmod

/-- The integral adjacency matrix $M_a$ of `Order.comparabilityGraph (Fin 2 × Fin (a + 1))`
flattened along `fin2ProdEquiv a`. -/
private def biprimeFlatMatrix (a : ℕ) : Matrix (Fin (2 * (a + 1))) (Fin (2 * (a + 1))) ℤ :=
  ((Order.comparabilityGraph (Fin 2 × Fin (a + 1))).adjMatrix ℤ).submatrix
    (fin2ProdEquiv a) (fin2ProdEquiv a)

private theorem det_biprimeFlatMatrix (a : ℕ) :
    (biprimeFlatMatrix a).det =
      ((Order.comparabilityGraph (Fin 2 × Fin (a + 1))).adjMatrix ℤ).det :=
  Matrix.det_submatrix_equiv_self (fin2ProdEquiv a) _

/-- Computable arithmetic formula for entry `(u, v)` of `biprimeFlatMatrix a`. -/
private def biprimeEntry (a u v : ℕ) : ℤ :=
  if u = v then 0
  else
    let e₁ := u / (a + 1)
    let j₁ := u % (a + 1)
    let e₂ := v / (a + 1)
    let j₂ := v % (a + 1)
    if (e₁ ≤ e₂ ∧ j₁ ≤ j₂) ∨ (e₂ ≤ e₁ ∧ j₂ ≤ j₁) then 1 else 0

private theorem biprimeFlatMatrix_apply (a : ℕ) (u v : Fin (2 * (a + 1))) :
    biprimeFlatMatrix a u v = biprimeEntry a u.val v.val := by
  simp only [biprimeFlatMatrix, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    comparabilityGraph_adj_iff_le, biprimeEntry]
  have hne : fin2ProdEquiv a u ≠ fin2ProdEquiv a v ↔ u.val ≠ v.val := by
    rw [(fin2ProdEquiv a).injective.ne_iff, ne_eq, Fin.ext_iff]
  have hle : ∀ x y : Fin (2 * (a + 1)),
      fin2ProdEquiv a x ≤ fin2ProdEquiv a y ↔
        x.val / (a + 1) ≤ y.val / (a + 1) ∧ x.val % (a + 1) ≤ y.val % (a + 1) := by
    intro x y
    simp only [fin2ProdEquiv, Equiv.coe_fn_mk, Prod.le_def, Fin.le_iff_val_le_val]
  simp only [hne, hle u v, hle v u]
  by_cases huv : u.val = v.val <;> simp [huv]

private def natRangeSum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, f => natRangeSum k f + f k

private theorem sum_fin_eq_natRangeSum (n : ℕ) (g : Fin n → ℤ) :
    (∑ k : Fin n, g k) = natRangeSum n (fun k ↦ if hk : k < n then g ⟨k, hk⟩ else 0) := by
  let F : ℕ → ℤ := fun k ↦ if hk : k < n then g ⟨k, hk⟩ else 0
  have hfg : ∑ k : Fin n, g k = ∑ k : Fin n, F k.val :=
    Finset.sum_congr rfl fun k _ ↦ by simp [F, k.isLt]
  rw [hfg, Fin.sum_univ_eq_sum_range F]
  have hrec : ∀ m : ℕ, ∑ x ∈ Finset.range m, F x = natRangeSum m F := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, ih, natRangeSum]
  exact hrec n

private def natRangeProd : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 1
  | k + 1, f => natRangeProd k f * f k

private theorem prod_fin_eq_natRangeProd (n : ℕ) (g : Fin n → ℤ) :
    (∏ k : Fin n, g k) = natRangeProd n (fun k ↦ if hk : k < n then g ⟨k, hk⟩ else 0) := by
  let F : ℕ → ℤ := fun k ↦ if hk : k < n then g ⟨k, hk⟩ else 0
  have hfg : ∏ k : Fin n, g k = ∏ k : Fin n, F k.val :=
    Finset.prod_congr rfl fun k _ ↦ by simp [F, k.isLt]
  rw [hfg, Fin.prod_univ_eq_prod_range F]
  have hrec : ∀ m : ℕ, ∏ x ∈ Finset.range m, F x = natRangeProd m F := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.prod_range_succ, ih, natRangeProd]
  exact hrec n

private def matEntry (T : List (List ℤ)) (i j : ℕ) : ℤ :=
  (T.getD i []).getD j 0

private def matOfRows (n : ℕ) (T : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ matEntry T i.val j.val

private def swap01Nat (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 0 else k

private theorem coe_swap_zero_one {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    ((Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ k) : ℕ) = swap01Nat k.val := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  change (Equiv.swap i0 i1 k).val = if k.val = 0 then 1 else if k.val = 1 then 0 else k.val
  split_ifs with hk0 hk1
  · rw [show k = i0 from Fin.ext hk0, Equiv.swap_apply_left]
  · rw [show k = i1 from Fin.ext hk1, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk0 (congr_arg Fin.val h))
      (fun h ↦ hk1 (congr_arg Fin.val h))]

/-- Row-swapped integer Gaussian elimination certificate for `biprimeFlatMatrix a`, phrased in
primitive `ℕ`/`ℤ` arithmetic for fast kernel verification. -/
private theorem det_biprimeFlatMatrix_of_cert (a : ℕ) (TE TU : List (List ℤ)) (d : ℤ)
    (hE : ∀ i < 2 * (a + 1), ∀ j < 2 * (a + 1), i < j → matEntry TE i j = 0)
    (hU : ∀ i < 2 * (a + 1), ∀ j < 2 * (a + 1), j < i → matEntry TU i j = 0)
    (hmul : ∀ i < 2 * (a + 1), ∀ j < 2 * (a + 1),
      natRangeSum (2 * (a + 1))
        (fun k ↦ matEntry TE i k * biprimeEntry a (swap01Nat k) j) = matEntry TU i j)
    (hE_pos : 0 < natRangeProd (2 * (a + 1)) (fun i ↦ matEntry TE i i))
    (hprod : natRangeProd (2 * (a + 1)) (fun i ↦ matEntry TE i i) * (-d) =
      natRangeProd (2 * (a + 1)) (fun i ↦ matEntry TU i i)) :
    (biprimeFlatMatrix a).det = d := by
  let n := 2 * (a + 1)
  have hn : 2 ≤ n := by omega
  let E : Matrix (Fin n) (Fin n) ℤ := matOfRows n TE
  let U : Matrix (Fin n) (Fin n) ℤ := matOfRows n TU
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have hE_tri : E.IsLowerTriangular := fun i j hij ↦ hE i.val i.isLt j.val j.isLt hij
  have hU_tri : U.IsUpperTriangular := fun i j hij ↦ hU i.val i.isLt j.val j.isLt hij
  have hmat_mul : E * (biprimeFlatMatrix a).submatrix (Equiv.swap i0 i1) id = U := by
    ext i j
    rw [Matrix.mul_apply, sum_fin_eq_natRangeSum]
    have hsum_eq :
        natRangeSum n (fun k ↦ if hk : k < n then
          E i ⟨k, hk⟩ * ((biprimeFlatMatrix a).submatrix (Equiv.swap i0 i1) id) ⟨k, hk⟩ j else 0) =
        natRangeSum n (fun k ↦ matEntry TE i.val k * biprimeEntry a (swap01Nat k) j.val) := by
      have hbody : ∀ k < n,
          (if hk : k < n then
            E i ⟨k, hk⟩ * ((biprimeFlatMatrix a).submatrix (Equiv.swap i0 i1) id) ⟨k, hk⟩ j
          else 0) = matEntry TE i.val k * biprimeEntry a (swap01Nat k) j.val := by
        intro k hk
        simp only [hk, ↓reduceDIte, E, matOfRows, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
          biprimeFlatMatrix_apply]
        rw [coe_swap_zero_one hn ⟨k, hk⟩]
      have hrec : ∀ m ≤ n,
          natRangeSum m (fun k ↦ if hk : k < n then
            E i ⟨k, hk⟩ * ((biprimeFlatMatrix a).submatrix (Equiv.swap i0 i1) id) ⟨k, hk⟩ j
          else 0) =
          natRangeSum m (fun k ↦ matEntry TE i.val k * biprimeEntry a (swap01Nat k) j.val) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [natRangeSum, natRangeSum, ih (by omega), hbody m (by omega)]
      exact hrec n le_rfl
    rw [hsum_eq]
    exact hmul i.val i.isLt j.val j.isLt
  have hdiag_eq : ∀ T : List (List ℤ),
      (∏ i : Fin n, matOfRows n T i i) = natRangeProd n (fun i ↦ matEntry T i i) := by
    intro T
    rw [prod_fin_eq_natRangeProd]
    have hrec : ∀ m ≤ n,
        natRangeProd m (fun k ↦ if hk : k < n then matOfRows n T ⟨k, hk⟩ ⟨k, hk⟩ else 0) =
          natRangeProd m (fun k ↦ matEntry T k k) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hm_lt : m < n := by omega
        rw [natRangeProd, natRangeProd, ih (by omega)]
        simp only [hm_lt, ↓reduceDIte, matOfRows, Matrix.of_apply]
    exact hrec n le_rfl
  have hdet := congr_arg Matrix.det hmat_mul
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular E hE_tri,
    Matrix.det_of_isUpperTriangular hU_tri, Matrix.det_permute,
    Equiv.Perm.sign_swap hne] at hdet
  push_cast at hdet
  rw [hdiag_eq TE, hdiag_eq TU] at hdet
  have hcancel : (-1 : ℤ) * (biprimeFlatMatrix a).det = -d :=
    mul_left_cancel₀ hE_pos.ne' (hdet.trans hprod.symm)
  omega

private def rowsE0 : List (List ℤ) := [[1, 0], [0, 1]]
private def rowsU0 : List (List ℤ) := [[1, 0], [0, 1]]

private def rowsE1 : List (List ℤ) :=
  [[1, 0, 0, 0],
   [0, 1, 0, 0],
   [-1, 0, 1, 0],
   [-1, -1, 0, 1]]

private def rowsU1 : List (List ℤ) :=
  [[1, 0, 0, 1],
   [0, 1, 1, 1],
   [0, 0, 0, 0],
   [0, 0, 0, -2]]

private def rowsE2 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [-1, -1, 1, 0, 0, 0],
   [-1, 1, -1, 2, 0, 0],
   [1, -1, 0, -2, 1, 0],
   [-1, -1, 0, 0, -1, 2]]

private def rowsU2 : List (List ℤ) :=
  [[1, 0, 1, 0, 1, 1],
   [0, 1, 1, 1, 1, 1],
   [0, 0, -2, -1, -2, -1],
   [0, 0, 0, 1, 2, 1],
   [0, 0, 0, 0, -2, -1],
   [0, 0, 0, 0, 0, -3]]

private def rowsE3 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0],
   [-1, -1, 1, 0, 0, 0, 0, 0],
   [-1, -1, -1, 2, 0, 0, 0, 0],
   [-1, 2, -1, -1, 3, 0, 0, 0],
   [1, -1, 0, 0, -2, 1, 0, 0],
   [0, -1, 1, -1, -1, -1, 2, 0],
   [-2, -1, -1, 1, 1, -1, -2, 4]]

private def rowsU3 : List (List ℤ) :=
  [[1, 0, 1, 1, 0, 1, 1, 1],
   [0, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, -2, -1, -1, -2, -1, -1],
   [0, 0, 0, -3, -1, -2, -3, -1],
   [0, 0, 0, 0, 2, 4, 3, 2],
   [0, 0, 0, 0, 0, -2, -1, -1],
   [0, 0, 0, 0, 0, 0, -2, -1],
   [0, 0, 0, 0, 0, 0, 0, -5]]

private def rowsE4 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
   [-1, -1, -1, 2, 0, 0, 0, 0, 0, 0],
   [-1, -1, -1, -1, 3, 0, 0, 0, 0, 0],
   [-1, 3, -1, -1, -1, 4, 0, 0, 0, 0],
   [1, -1, 0, 0, 0, -2, 1, 0, 0, 0],
   [1, -3, 4, -2, -2, -4, -3, 6, 0, 0],
   [-1, -2, 1, 2, -3, -1, -2, -1, 5, 0],
   [-1, 0, -1, 0, 1, 1, 0, -1, -1, 2]]

private def rowsU4 : List (List ℤ) :=
  [[1, 0, 1, 1, 1, 0, 1, 1, 1, 1],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, -2, -1, -1, -1, -2, -1, -1, -1],
   [0, 0, 0, -3, -1, -1, -2, -3, -1, -1],
   [0, 0, 0, 0, -4, -1, -2, -3, -4, -1],
   [0, 0, 0, 0, 0, 3, 6, 5, 4, 3],
   [0, 0, 0, 0, 0, 0, -2, -1, -1, -1],
   [0, 0, 0, 0, 0, 0, 0, -5, -1, -3],
   [0, 0, 0, 0, 0, 0, 0, 0, -4, -2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -2]]

private def rowsE5 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, -1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, -1, -1, -1, 3, 0, 0, 0, 0, 0, 0, 0],
   [-1, -1, -1, -1, -1, 4, 0, 0, 0, 0, 0, 0],
   [-1, 4, -1, -1, -1, -1, 5, 0, 0, 0, 0, 0],
   [1, -1, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0],
   [1, -2, 3, -1, -1, -1, -3, -2, 4, 0, 0, 0],
   [0, -1, 1, 1, -1, -1, -1, -1, 0, 2, 0, 0],
   [-1, -1, 0, 1, 1, -2, 0, -1, -1, 0, 3, 0],
   [-1, 1, -2, -1, 1, 2, 2, 1, -1, -2, -1, 2]]

private def rowsU5 : List (List ℤ) :=
  [[1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, -2, -1, -1, -1, -1, -2, -1, -1, -1, -1],
   [0, 0, 0, -3, -1, -1, -1, -2, -3, -1, -1, -1],
   [0, 0, 0, 0, -4, -1, -1, -2, -3, -4, -1, -1],
   [0, 0, 0, 0, 0, -5, -1, -2, -3, -4, -5, -1],
   [0, 0, 0, 0, 0, 0, 4, 8, 7, 6, 5, 4],
   [0, 0, 0, 0, 0, 0, 0, -2, -1, -1, -1, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -1, -2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]]

private theorem det_biprimeFlatMatrix_zero : (biprimeFlatMatrix 0).det = -1 :=
  det_biprimeFlatMatrix_of_cert 0 rowsE0 rowsU0 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem det_biprimeFlatMatrix_one : (biprimeFlatMatrix 1).det = 0 :=
  det_biprimeFlatMatrix_of_cert 1 rowsE1 rowsU1 0
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem det_biprimeFlatMatrix_two : (biprimeFlatMatrix 2).det = 3 :=
  det_biprimeFlatMatrix_of_cert 2 rowsE2 rowsU2 3
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem det_biprimeFlatMatrix_three : (biprimeFlatMatrix 3).det = 5 :=
  det_biprimeFlatMatrix_of_cert 3 rowsE3 rowsU3 5
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem det_biprimeFlatMatrix_four : (biprimeFlatMatrix 4).det = 4 :=
  det_biprimeFlatMatrix_of_cert 4 rowsE4 rowsU4 4
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem det_biprimeFlatMatrix_five : (biprimeFlatMatrix 5).det = 1 :=
  det_biprimeFlatMatrix_of_cert 5 rowsE5 rowsU5 1
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The explicit $12 \times 12$ integer inverse matrix $M_5^{-1}$ of `biprimeFlatMatrix 5`. -/
private def rowsM5Inv : List (List ℤ) :=
  [[-2, 1, 2, 1, -1, -2, -2, -1, 1, 2, 1, -1],
   [1, -2, -1, 0, 1, 1, 2, 0, -1, -1, 0, 1],
   [2, -1, -4, -1, 2, 3, 3, 2, -2, -3, -1, 2],
   [1, 0, -1, -2, 1, 2, 1, 1, 0, -2, -1, 1],
   [-1, 1, 2, 1, -2, -1, -2, -1, 1, 2, 0, -1],
   [-2, 1, 3, 2, -1, -4, -3, -2, 1, 3, 2, -2],
   [-2, 2, 3, 1, -2, -3, -4, -1, 2, 3, 1, -2],
   [-1, 0, 2, 1, -1, -2, -1, -2, 1, 2, 1, -1],
   [1, -1, -2, 0, 1, 1, 2, 1, -2, -1, 0, 1],
   [2, -1, -3, -2, 2, 3, 3, 2, -1, -4, -1, 2],
   [1, 0, -1, -1, 0, 2, 1, 1, 0, -1, -2, 1],
   [-1, 1, 2, 1, -1, -2, -2, -1, 1, 2, 1, -2]]

private def biprimeM5Inv : Matrix (Fin 12) (Fin 12) ℤ :=
  matOfRows 12 rowsM5Inv

private theorem biprimeFlatMatrix_five_mul_inv :
    biprimeFlatMatrix 5 * biprimeM5Inv = 1 := by
  have hcert : ∀ i < 12, ∀ j < 12,
      natRangeSum 12 (fun k ↦ biprimeEntry 5 i k * matEntry rowsM5Inv k j) =
        if i = j then 1 else 0 := by
    decide
  ext i j
  rw [Matrix.mul_apply, sum_fin_eq_natRangeSum]
  simp only [Matrix.one_apply, Fin.ext_iff]
  have hrec : ∀ m ≤ 12,
      natRangeSum m (fun k ↦ if hk : k < 12 then
        biprimeFlatMatrix 5 i ⟨k, hk⟩ * biprimeM5Inv ⟨k, hk⟩ j else 0) =
      natRangeSum m (fun k ↦ biprimeEntry 5 i.val k * matEntry rowsM5Inv k j.val) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < 12 := by omega
      rw [natRangeSum, natRangeSum, ih (by omega)]
      simp only [hm_lt, ↓reduceDIte, biprimeFlatMatrix_apply,
        biprimeM5Inv, matOfRows, Matrix.of_apply]
  rw [hrec 12 le_rfl]
  exact hcert i.val i.isLt j.val j.isLt

/-- The two row patterns `(1, ..., 1)` (`e = 0`) and `(0, ..., 0, 1, ..., 1)` (`e = 1`) of the
off-diagonal coupling block $B$ in $M_{a+6}$. -/
private def biprimeRowPatternNat (e k : ℕ) : ℤ :=
  if e = 0 then 1 else if k < 6 then 0 else 1

private theorem biprimeRowPatternNat_quad_m5Inv :
    ∀ e₁ < 2, ∀ e₂ < 2,
      natRangeSum 12 (fun l ↦
        natRangeSum 12 (fun k ↦ biprimeRowPatternNat e₁ k * matEntry rowsM5Inv k l) *
          biprimeRowPatternNat e₂ l) = 0 := by
  decide

private def biprimeOffBlock (a : ℕ) : Matrix (Fin 2 × Fin (a + 1)) (Fin 12) ℤ :=
  Matrix.of fun p k ↦ biprimeRowPatternNat p.1.val k.val

private theorem biprimeOffBlock_mul_inv_mul_transpose (a : ℕ) :
    biprimeOffBlock a * biprimeM5Inv * (biprimeOffBlock a)ᵀ = 0 := by
  ext u₁ u₂
  rw [Matrix.mul_apply, sum_fin_eq_natRangeSum, Matrix.zero_apply]
  have houter : ∀ m ≤ 12,
      natRangeSum m (fun l ↦ if hl : l < 12 then
        (biprimeOffBlock a * biprimeM5Inv) u₁ ⟨l, hl⟩ * (biprimeOffBlock a)ᵀ ⟨l, hl⟩ u₂ else 0) =
      natRangeSum m (fun l ↦
        natRangeSum 12 (fun k ↦ biprimeRowPatternNat u₁.1.val k * matEntry rowsM5Inv k l) *
          biprimeRowPatternNat u₂.1.val l) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < 12 := by omega
      rw [natRangeSum, natRangeSum, ih (by omega)]
      congr 1
      simp only [hm_lt, ↓reduceDIte, Matrix.transpose_apply, biprimeOffBlock, Matrix.of_apply]
      congr 1
      rw [Matrix.mul_apply, sum_fin_eq_natRangeSum]
      have hinner : ∀ s ≤ 12,
          natRangeSum s (fun k ↦ if hk : k < 12 then
            biprimeRowPatternNat u₁.1.val k * biprimeM5Inv ⟨k, hk⟩ ⟨m, hm_lt⟩ else 0) =
          natRangeSum s (fun k ↦ biprimeRowPatternNat u₁.1.val k * matEntry rowsM5Inv k m) := by
        intro s hs
        induction s with
        | zero => rfl
        | succ s ihs =>
          have hs_lt : s < 12 := by omega
          rw [natRangeSum, natRangeSum, ihs (by omega)]
          simp only [hs_lt, ↓reduceDIte, biprimeM5Inv, matOfRows, Matrix.of_apply]
      exact hinner 12 le_rfl
  rw [houter 12 le_rfl]
  exact biprimeRowPatternNat_quad_m5Inv u₁.1.val u₁.1.isLt u₂.1.val u₂.1.isLt

/-- Decomposition equivalence `(Fin 2 × Fin (a + 1)) ⊕ Fin 12 ≃ Fin 2 × Fin (a + 6 + 1)`
separating the initial prefix `{0, ..., a}` from the upper $6$-step tail
`{(0, a + 1), ..., (0, a + 6), (1, a + 1), ..., (1, a + 6)}`. -/
private def tailSplitEquiv (a : ℕ) :
    (Fin 2 × Fin (a + 1)) ⊕ Fin 12 ≃ Fin 2 × Fin (a + 6 + 1) where
  toFun
    | .inl (e, j) => (e, ⟨j.val, by omega⟩)
    | .inr k => (⟨k.val / 6, by omega⟩, ⟨a + 1 + k.val % 6, by omega⟩)
  invFun := fun ⟨e, m⟩ ↦
    if hm : m.val < a + 1 then
      .inl (e, ⟨m.val, hm⟩)
    else
      .inr ⟨e.val * 6 + (m.val - (a + 1)), by
        have he := e.isLt
        have hm' := m.isLt
        omega⟩
  left_inv
    | .inl (e, j) => by simp [j.isLt]
    | .inr k => by
      have hnot : ¬ a + 1 + k.val % 6 < a + 1 := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv := fun ⟨e, m⟩ ↦ by
    by_cases hm : m.val < a + 1
    · simp [hm]
    · simp only [hm, ↓reduceDIte]
      have he := e.isLt
      have hm' := m.isLt
      ext <;> dsimp only <;> omega

private theorem submatrix_tailSplitEquiv_adjMatrix (a : ℕ) :
    ((Order.comparabilityGraph (Fin 2 × Fin (a + 6 + 1))).adjMatrix ℤ).submatrix
        (tailSplitEquiv a) (tailSplitEquiv a) =
      Matrix.fromBlocks ((Order.comparabilityGraph (Fin 2 × Fin (a + 1))).adjMatrix ℤ)
        (biprimeOffBlock a) (biprimeOffBlock a)ᵀ (biprimeFlatMatrix 5) := by
  have hadj_cross : ∀ (u : Fin 2 × Fin (a + 1)) (k : Fin 12),
      ((Order.comparabilityGraph (Fin 2 × Fin (a + 6 + 1))).adjMatrix ℤ)
          (tailSplitEquiv a (.inl u)) (tailSplitEquiv a (.inr k)) =
        biprimeOffBlock a u k := by
    rintro ⟨⟨e, he⟩, ⟨j, hj⟩⟩ ⟨k, hk⟩
    simp only [SimpleGraph.adjMatrix_apply, comparabilityGraph_adj_iff_le,
      ne_eq, Prod.ext_iff, Fin.ext_iff, Prod.le_def, Fin.le_iff_val_le_val, tailSplitEquiv,
      Equiv.coe_fn_mk, biprimeOffBlock, Matrix.of_apply, biprimeRowPatternNat]
    interval_cases e
    · simp
      omega
    · by_cases hk6 : k < 6 <;> simp [hk6] <;> omega
  ext (⟨e₁, j₁⟩ | k₁) (⟨e₂, j₂⟩ | k₂)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, SimpleGraph.adjMatrix_apply,
      comparabilityGraph_adj_iff_le, ne_eq, Prod.ext_iff, Fin.ext_iff, Prod.le_def,
      Fin.le_iff_val_le_val, tailSplitEquiv, Equiv.coe_fn_mk]
  · exact hadj_cross (e₁, j₁) k₂
  · change ((Order.comparabilityGraph (Fin 2 × Fin (a + 6 + 1))).adjMatrix ℤ)
        (tailSplitEquiv a (.inr k₁)) (tailSplitEquiv a (.inl (e₂, j₂))) =
      biprimeOffBlock a (e₂, j₂) k₁
    rw [SimpleGraph.adjMatrix_apply,
      if_congr ((Order.comparabilityGraph (Fin 2 × Fin (a + 6 + 1))).adj_comm _ _) rfl rfl,
      ← SimpleGraph.adjMatrix_apply]
    exact hadj_cross (e₂, j₂) k₁
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, biprimeFlatMatrix,
      SimpleGraph.adjMatrix_apply, comparabilityGraph_adj_iff_le, ne_eq, Prod.ext_iff,
      Fin.ext_iff, Prod.le_def, Fin.le_iff_val_le_val, tailSplitEquiv, fin2ProdEquiv,
      Equiv.coe_fn_mk, show (5 + 1 : ℕ) = 6 from rfl]
    have hk1 := k₁.isLt
    have hk2 := k₂.isLt
    split_ifs <;> omega

/-- Period-$6$ determinant identity on `Order.comparabilityGraph (Fin 2 × Fin (a + 1))` over `ℤ`. -/
theorem det_adjMatrix_comparabilityGraph_fin2_add_six (a : ℕ) :
    ((Order.comparabilityGraph (Fin 2 × Fin (a + 1))).adjMatrix ℤ).det =
      ((Order.comparabilityGraph (Fin 2 × Fin (a + 6 + 1))).adjMatrix ℤ).det := by
  let Ma := (Order.comparabilityGraph (Fin 2 × Fin (a + 1))).adjMatrix ℤ
  let B := biprimeOffBlock a
  let D := biprimeFlatMatrix 5
  let P : Matrix ((Fin 2 × Fin (a + 1)) ⊕ Fin 12) ((Fin 2 × Fin (a + 1)) ⊕ Fin 12) ℤ :=
    Matrix.fromBlocks 1 0 (-(biprimeM5Inv * Bᵀ)) 1
  have hP_det : P.det = 1 := by
    simp [P]
  have hmul : Matrix.fromBlocks Ma B Bᵀ D * P = Matrix.fromBlocks Ma B 0 D := by
    have h11 : Ma + -(B * (biprimeM5Inv * Bᵀ)) = Ma := by
      rw [← Matrix.mul_assoc B biprimeM5Inv Bᵀ, biprimeOffBlock_mul_inv_mul_transpose a,
        neg_zero, add_zero]
    have h21 : Bᵀ + -(D * (biprimeM5Inv * Bᵀ)) = 0 := by
      rw [← Matrix.mul_assoc D biprimeM5Inv Bᵀ, biprimeFlatMatrix_five_mul_inv, Matrix.one_mul,
        add_neg_cancel]
    simp [P, Matrix.fromBlocks_multiply, Matrix.mul_neg, h11, h21]
  have hdet_eq : (Matrix.fromBlocks Ma B Bᵀ D).det = Ma.det := by
    have h := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, hP_det, mul_one, Matrix.det_fromBlocks_zero₂₁,
      det_biprimeFlatMatrix_five, mul_one] at h
    exact h
  rw [← Matrix.det_submatrix_equiv_self (tailSplitEquiv a)
      ((Order.comparabilityGraph (Fin 2 × Fin (a + 6 + 1))).adjMatrix ℤ),
    submatrix_tailSplitEquiv_adjMatrix a]
  exact hdet_eq.symm

/-- Period-$6$ adjacency determinant law for $D_{p q^a}$: for any commutative ring `R`, distinct
primes `p ≠ q`, and exponent `a : ℕ`, the adjacency matrices of `divisibilityGraph (p * q ^ a)`
and `divisibilityGraph (p * q ^ (a + 6))` have equal determinants. -/
theorem det_adjMatrix_divisibilityGraph_mul_prime_pow_add_six (R : Type*) [CommRing R]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a : ℕ) :
    ((divisibilityGraph (p * q ^ a)).adjMatrix R).det =
      ((divisibilityGraph (p * q ^ (a + 6))).adjMatrix R).det := by
  rw [Iso.det_adjMatrix_eq R (divisibilityGraphMulPrimePowIsoProdChain hp hq hpq a),
    Iso.det_adjMatrix_eq R (divisibilityGraphMulPrimePowIsoProdChain hp hq hpq (a + 6)),
    adjMatrix_det_eq_intCast R, adjMatrix_det_eq_intCast R,
    det_adjMatrix_comparabilityGraph_fin2_add_six a]

private theorem det_adjMatrix_comparabilityGraph_fin2_add_six_mul (r m : ℕ) :
    ((Order.comparabilityGraph (Fin 2 × Fin (r + 6 * m + 1))).adjMatrix ℤ).det =
      ((Order.comparabilityGraph (Fin 2 × Fin (r + 1))).adjMatrix ℤ).det := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : r + 6 * (m + 1) = (r + 6 * m) + 6 := by omega
    rw [hstep, ← det_adjMatrix_comparabilityGraph_fin2_add_six (r + 6 * m), ih]

private theorem det_biprimeFlatMatrix_fin6 (r : Fin 6) :
    (biprimeFlatMatrix r.val).det = ![(-1 : ℤ), 0, 3, 5, 4, 1] r := by
  fin_cases r
  · exact det_biprimeFlatMatrix_zero
  · exact det_biprimeFlatMatrix_one
  · exact det_biprimeFlatMatrix_two
  · exact det_biprimeFlatMatrix_three
  · exact det_biprimeFlatMatrix_four
  · exact det_biprimeFlatMatrix_five

private theorem det_adjMatrix_comparabilityGraph_fin2_int (a : ℕ) :
    ((Order.comparabilityGraph (Fin 2 × Fin (a + 1))).adjMatrix ℤ).det =
      ![(-1 : ℤ), 0, 3, 5, 4, 1] ⟨a % 6, Nat.mod_lt a (by decide)⟩ := by
  have hmod : a = a % 6 + 6 * (a / 6) := (Nat.mod_add_div a 6).symm
  conv_lhs => rw [hmod]
  rw [det_adjMatrix_comparabilityGraph_fin2_add_six_mul, ← det_biprimeFlatMatrix]
  exact det_biprimeFlatMatrix_fin6 ⟨a % 6, Nat.mod_lt a (by decide)⟩

/-- Closed-form modulo-$6$ determinant formula for $D_{p q^a}$ over any commutative ring `R`: for
distinct primes `p ≠ q` and any `a : ℕ`, $\det(A_{D_{p q^a}})$ takes the periodic values
$(-1, 0, 3, 5, 4, 1)$ according to $a \bmod 6$. -/
theorem det_adjMatrix_divisibilityGraph_mul_prime_pow (R : Type*) [CommRing R]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a : ℕ) :
    ((divisibilityGraph (p * q ^ a)).adjMatrix R).det =
      ((![(-1 : ℤ), 0, 3, 5, 4, 1] ⟨a % 6, Nat.mod_lt a (by decide)⟩ : ℤ) : R) := by
  rw [Iso.det_adjMatrix_eq R (divisibilityGraphMulPrimePowIsoProdChain hp hq hpq a),
    adjMatrix_det_eq_intCast R, det_adjMatrix_comparabilityGraph_fin2_int a]

/-- For distinct primes `p ≠ q` and any `a : ℕ`, `0` is an eigenvalue of
`divisibilityGraph (p * q ^ a)` if and only if `a % 6 = 1`. -/
theorem hasGraphEigenvalue_zero_divisibilityGraph_mul_prime_pow_iff
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a : ℕ) :
    HasGraphEigenvalue (divisibilityGraph (p * q ^ a)) 0 ↔ a % 6 = 1 := by
  rw [hasGraphEigenvalue_zero_iff_det_adjMatrix_eq_zero,
    det_adjMatrix_divisibilityGraph_mul_prime_pow ℝ hp hq hpq a, Int.cast_eq_zero]
  have hfin : ∀ r : Fin 6, ![(-1 : ℤ), 0, 3, 5, 4, 1] r = 0 ↔ r.val = 1 := fun r ↦ by
    fin_cases r <;> decide
  exact hfin ⟨a % 6, Nat.mod_lt a (by decide)⟩

end PeriodSixDeterminant

/-! ### 3. Eigenvalue $0$ for $D_{p^a q^b}$ when $a \equiv b \equiv 1 \pmod 6$ (Section 3.3) -/

section BiprimeZeroEigenvalue

/-- Period-$6$ Toeplitz vector on `Fin (a + 1) × Fin (b + 1)` built from the $6$-periodic template
`![0, 1, 1, 0, -1, -1]` shifted along `j - i mod 6`. -/
@[expose] def biprimeZeroVec (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) : ℝ :=
  ![(0 : ℝ), 1, 1, 0, -1, -1] ⟨(p.2.val + 6 - p.1.val % 6) % 6, Nat.mod_lt _ (by decide)⟩

/-- Explicit definition of `biprimeZeroVec`. -/
theorem biprimeZeroVec_def (a b : ℕ) :
    biprimeZeroVec a b = fun p : Fin (a + 1) × Fin (b + 1) ↦
      ![(0 : ℝ), 1, 1, 0, -1, -1]
        ⟨(p.2.val + 6 - p.1.val % 6) % 6, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- Coordinate evaluation formula for `biprimeZeroVec`. -/
@[simp, grind =]
theorem biprimeZeroVec_apply (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    biprimeZeroVec a b (i, j) =
      ![(0 : ℝ), 1, 1, 0, -1, -1]
        ⟨(j.val + 6 - i.val % 6) % 6, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- Whenever `1 ≤ b`, `biprimeZeroVec a b` is nonzero (taking value `1` at `(0, 1)`). -/
theorem biprimeZeroVec_ne_zero {a b : ℕ} (hb : 1 ≤ b) :
    biprimeZeroVec a b ≠ 0 := by
  intro hzero
  have hval := congr_fun hzero (⟨0, Nat.succ_pos a⟩, ⟨1, by omega⟩)
  simp [biprimeZeroVec_apply] at hval

private def psiInt (x y : ℕ) : ℤ :=
  ![(0 : ℤ), 1, 1, 0, -1, -1] ⟨(y + 6 - x % 6) % 6, Nat.mod_lt _ (by decide)⟩

private theorem biprimeZeroVec_eq_intCast (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) :
    biprimeZeroVec a b p = (psiInt p.1.val p.2.val : ℝ) := by
  rcases p with ⟨i, j⟩
  rw [biprimeZeroVec_apply, psiInt]
  have hfin : ∀ r : Fin 6,
      ![(0 : ℝ), 1, 1, 0, -1, -1] r = ((![(0 : ℤ), 1, 1, 0, -1, -1] r : ℤ) : ℝ) := fun r ↦ by
    fin_cases r <;> simp
  exact hfin ⟨(j.val + 6 - i.val % 6) % 6, Nat.mod_lt _ (by decide)⟩

private theorem psiInt_mod (x y : ℕ) : psiInt x y = psiInt (x % 6) (y % 6) := by
  simp only [psiInt]
  congr 2
  omega

private theorem psiInt_periodic_left (x y : ℕ) : psiInt (x + 6) y = psiInt x y := by
  rw [psiInt_mod (x + 6) y, psiInt_mod x y, Nat.add_mod_right]

private theorem psiInt_periodic_right (x y : ℕ) : psiInt x (y + 6) = psiInt x y := by
  rw [psiInt_mod x (y + 6), psiInt_mod x y, Nat.add_mod_right]

private theorem sum_range_six_psiInt_right (x : ℕ) :
    ∑ y ∈ Finset.range 6, psiInt x y = 0 := by
  have hcongr : ∑ y ∈ Finset.range 6, psiInt x y = ∑ y ∈ Finset.range 6, psiInt (x % 6) y :=
    Finset.sum_congr rfl fun y _ ↦ by rw [psiInt_mod x y, psiInt_mod (x % 6) y, Nat.mod_mod]
  rw [hcongr]
  have hx : x % 6 < 6 := Nat.mod_lt x (by decide)
  generalize x % 6 = r at hx ⊢
  interval_cases r <;> decide

private theorem sum_range_six_psiInt_left (y : ℕ) :
    ∑ x ∈ Finset.range 6, psiInt x y = 0 := by
  have hcongr : ∑ x ∈ Finset.range 6, psiInt x y = ∑ x ∈ Finset.range 6, psiInt x (y % 6) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [psiInt_mod x y, psiInt_mod x (y % 6), Nat.mod_mod]
  rw [hcongr]
  have hy : y % 6 < 6 := Nat.mod_lt y (by decide)
  generalize y % 6 = r at hy ⊢
  interval_cases r <;> decide

private theorem sum_range_periodic_six_eq_mod {g : ℕ → ℤ}
    (hper : ∀ n, g (n + 6) = g n) (hzero : ∑ r ∈ Finset.range 6, g r = 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, g k = ∑ k ∈ Finset.range (n % 6), g k := by
  have hshift : ∀ m x : ℕ, g (6 * m + x) = g x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 6 * (m + 1) + x = (6 * m + x) + 6 by omega, hper, ih]
  have hmul : ∀ m : ℕ, ∑ k ∈ Finset.range (6 * m), g k = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 6 * (m + 1) = 6 * m + 6 by omega, Finset.sum_range_add, ih, zero_add]
      simp_rw [hshift m]
      exact hzero
  conv_lhs => rw [show n = 6 * (n / 6) + n % 6 by omega]
  rw [Finset.sum_range_add, hmul (n / 6), zero_add]
  exact Finset.sum_congr rfl fun x _ ↦ hshift (n / 6) x

private theorem sum_fin_le_eq_sum_range {n : ℕ} (g : ℕ → ℤ) (i : Fin (n + 1)) :
    (∑ k : Fin (n + 1) with k ≤ i, g k.val) = ∑ x ∈ Finset.range (i.val + 1), g x := by
  refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_filter, Fin.le_def] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ _ k₂ _ h
    exact Fin.ext h
  · intro x hx
    rw [Finset.mem_range] at hx
    have hi := i.isLt
    refine ⟨⟨x, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega

private theorem sum_fin_lt_eq_sum_range {n : ℕ} (g : ℕ → ℤ) (i : Fin (n + 1)) :
    (∑ k : Fin (n + 1) with k < i, g k.val) = ∑ x ∈ Finset.range i.val, g x := by
  refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Finset.mem_range.mpr hk.2
  · intro k₁ _ k₂ _ h
    exact Fin.ext h
  · intro x hx
    rw [Finset.mem_range] at hx
    have hi := i.isLt
    refine ⟨⟨x, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact hx

private theorem sum_fin_ge_eq_sub_sum_range {n : ℕ} (g : ℕ → ℤ) (i : Fin (n + 1)) :
    (∑ k : Fin (n + 1) with i ≤ k, g k.val) =
      (∑ x ∈ Finset.range (n + 1), g x) - (∑ x ∈ Finset.range i.val, g x) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (p := fun k : Fin (n + 1) ↦ i ≤ k) (f := fun k ↦ g k.val)
  simp only [not_le] at hpart
  rw [sum_fin_lt_eq_sum_range, Fin.sum_univ_eq_sum_range] at hpart
  omega

private theorem sum_filter_lt_add_self_int {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] (f : P → ℤ) (p : P) :
    (∑ q with q < p, f q) + f p = ∑ q with q ≤ p, f q := by
  classical
  have hset : ({q : P | q ≤ p} : Finset P) = insert p ({q : P | q < p} : Finset P) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp_right id,
      fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) le_of_lt⟩
  rw [hset, Finset.sum_insert (by simp), add_comm]

private theorem sum_filter_gt_add_self_int {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] (f : P → ℤ) (p : P) :
    (∑ q with p < q, f q) + f p = ∑ q with p ≤ q, f q := by
  classical
  have hset : ({q : P | p ≤ q} : Finset P) = insert p ({q : P | p < q} : Finset P) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
      fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) le_of_lt⟩
  rw [hset, Finset.sum_insert (by simp), add_comm]

private def biprimeResidueCheck (u v : ℕ) : ℤ :=
  (∑ x ∈ Finset.range ((u + 1) % 6), ∑ y ∈ Finset.range ((v + 1) % 6), psiInt x y) +
    ((∑ x ∈ Finset.range 2,
        ((∑ y ∈ Finset.range 2, psiInt x y) - (∑ y ∈ Finset.range v, psiInt x y))) -
      (∑ x ∈ Finset.range u,
        ((∑ y ∈ Finset.range 2, psiInt x y) - (∑ y ∈ Finset.range v, psiInt x y)))) -
    2 * psiInt u v

private theorem biprimeResidueCheck_eq_zero :
    ∀ u < 6, ∀ v < 6, biprimeResidueCheck u v = 0 := by
  decide

private theorem adjMatrix_int_mulVec_psiInt {a b : ℕ} (ha : a % 6 = 1) (hb : b % 6 = 1)
    (p : Fin (a + 1) × Fin (b + 1)) :
    (((Order.comparabilityGraph (Fin (a + 1) × Fin (b + 1))).adjMatrix ℤ) *ᵥ
      (fun q : Fin (a + 1) × Fin (b + 1) ↦ psiInt q.1.val q.2.val)) p = 0 := by
  let f : Fin (a + 1) × Fin (b + 1) → ℤ := fun q ↦ psiInt q.1.val q.2.val
  rcases p with ⟨i₁, j₁⟩
  rw [comparabilityGraph_adjMatrix_mulVec_apply]
  have hlt_le := sum_filter_lt_add_self_int f (i₁, j₁)
  have hgt_ge := sum_filter_gt_add_self_int f (i₁, j₁)
  have hrect_low : (∑ q : Fin (a + 1) × Fin (b + 1) with q ≤ (i₁, j₁), f q) =
      ∑ x ∈ Finset.range ((i₁.val % 6 + 1) % 6),
        ∑ y ∈ Finset.range ((j₁.val % 6 + 1) % 6), psiInt x y := by
    have hprod : ({q : Fin (a + 1) × Fin (b + 1) | q ≤ (i₁, j₁)} : Finset _) =
        ({i : Fin (a + 1) | i ≤ i₁} : Finset _) ×ˢ ({j : Fin (b + 1) | j ≤ j₁} : Finset _) := by
      ext ⟨i, j⟩
      simp [Prod.le_def]
    rw [hprod, Finset.sum_product]
    have hinner : ∀ i : Fin (a + 1),
        (∑ j : Fin (b + 1) with j ≤ j₁, f (i, j)) =
          ∑ y ∈ Finset.range ((j₁.val % 6 + 1) % 6), psiInt i.val y := by
      intro i
      rw [sum_fin_le_eq_sum_range (psiInt i.val) j₁,
        sum_range_periodic_six_eq_mod (psiInt_periodic_right i.val)
          (sum_range_six_psiInt_right i.val) (j₁.val + 1),
        show (j₁.val + 1) % 6 = (j₁.val % 6 + 1) % 6 by omega]
    simp_rw [hinner]
    let H₁ : ℕ → ℤ := fun x ↦ ∑ y ∈ Finset.range ((j₁.val % 6 + 1) % 6), psiInt x y
    change (∑ i : Fin (a + 1) with i ≤ i₁, H₁ i.val) = _
    have hH₁_per : ∀ x, H₁ (x + 6) = H₁ x := fun x ↦
      Finset.sum_congr rfl fun y _ ↦ psiInt_periodic_left x y
    have hH₁_zero : ∑ x ∈ Finset.range 6, H₁ x = 0 := by
      dsimp only [H₁]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y _ ↦ sum_range_six_psiInt_left y
    rw [sum_fin_le_eq_sum_range H₁ i₁,
      sum_range_periodic_six_eq_mod hH₁_per hH₁_zero (i₁.val + 1),
      show (i₁.val + 1) % 6 = (i₁.val % 6 + 1) % 6 by omega]
  have hrect_high : (∑ q : Fin (a + 1) × Fin (b + 1) with (i₁, j₁) ≤ q, f q) =
      (∑ x ∈ Finset.range 2,
        ((∑ y ∈ Finset.range 2, psiInt x y) - (∑ y ∈ Finset.range (j₁.val % 6), psiInt x y))) -
      (∑ x ∈ Finset.range (i₁.val % 6),
        ((∑ y ∈ Finset.range 2, psiInt x y) - (∑ y ∈ Finset.range (j₁.val % 6), psiInt x y))) := by
    have hprod : ({q : Fin (a + 1) × Fin (b + 1) | (i₁, j₁) ≤ q} : Finset _) =
        ({i : Fin (a + 1) | i₁ ≤ i} : Finset _) ×ˢ ({j : Fin (b + 1) | j₁ ≤ j} : Finset _) := by
      ext ⟨i, j⟩
      simp [Prod.le_def]
    rw [hprod, Finset.sum_product]
    have hb2 : (b + 1) % 6 = 2 := by omega
    have ha2 : (a + 1) % 6 = 2 := by omega
    have hinner : ∀ i : Fin (a + 1),
        (∑ j : Fin (b + 1) with j₁ ≤ j, f (i, j)) =
          (∑ y ∈ Finset.range 2, psiInt i.val y) -
            (∑ y ∈ Finset.range (j₁.val % 6), psiInt i.val y) := by
      intro i
      rw [sum_fin_ge_eq_sub_sum_range (psiInt i.val) j₁,
        sum_range_periodic_six_eq_mod (psiInt_periodic_right i.val)
          (sum_range_six_psiInt_right i.val) (b + 1),
        sum_range_periodic_six_eq_mod (psiInt_periodic_right i.val)
          (sum_range_six_psiInt_right i.val) j₁.val, hb2]
    simp_rw [hinner]
    let H₂ : ℕ → ℤ := fun x ↦
      (∑ y ∈ Finset.range 2, psiInt x y) - (∑ y ∈ Finset.range (j₁.val % 6), psiInt x y)
    change (∑ i : Fin (a + 1) with i₁ ≤ i, H₂ i.val) = _
    have hH₂_per : ∀ x, H₂ (x + 6) = H₂ x := fun x ↦ by
      dsimp only [H₂]
      congr 1 <;> exact Finset.sum_congr rfl fun y _ ↦ psiInt_periodic_left x y
    have hH₂_zero : ∑ x ∈ Finset.range 6, H₂ x = 0 := by
      dsimp only [H₂]
      rw [Finset.sum_sub_distrib, Finset.sum_comm,
        Finset.sum_comm (s := Finset.range 6) (t := Finset.range (j₁.val % 6))]
      simp [sum_range_six_psiInt_left]
    rw [sum_fin_ge_eq_sub_sum_range H₂ i₁,
      sum_range_periodic_six_eq_mod hH₂_per hH₂_zero (a + 1),
      sum_range_periodic_six_eq_mod hH₂_per hH₂_zero i₁.val, ha2]
  have hf_uv : f (i₁, j₁) = psiInt (i₁.val % 6) (j₁.val % 6) := psiInt_mod i₁.val j₁.val
  have hcheck := biprimeResidueCheck_eq_zero (i₁.val % 6) (Nat.mod_lt _ (by decide))
    (j₁.val % 6) (Nat.mod_lt _ (by decide))
  dsimp only [biprimeResidueCheck] at hcheck
  change (∑ q with q < (i₁, j₁), f q) + (∑ q with (i₁, j₁) < q, f q) = 0
  omega

/-- When `a % 6 = 1` and `b % 6 = 1`, `biprimeZeroVec a b` lies in the kernel of the real adjacency
matrix of `Order.comparabilityGraph (Fin (a + 1) × Fin (b + 1))`. -/
theorem adjMatrix_mulVec_biprimeZeroVec {a b : ℕ} (ha : a % 6 = 1) (hb : b % 6 = 1) :
    ((Order.comparabilityGraph (Fin (a + 1) × Fin (b + 1))).adjMatrix ℝ) *ᵥ
      biprimeZeroVec a b = 0 := by
  ext p
  rw [Pi.zero_apply, comparabilityGraph_adjMatrix_mulVec_apply]
  simp_rw [biprimeZeroVec_eq_intCast]
  rw [← Int.cast_sum, ← Int.cast_sum, ← Int.cast_add,
    ← comparabilityGraph_adjMatrix_mulVec_apply, adjMatrix_int_mulVec_psiInt ha hb p,
    Int.cast_zero]

/-- If `p ≠ q` are distinct primes and `a % 6 = 1`, `b % 6 = 1`, then `0` is an eigenvalue of
`divisibilityGraph (p ^ a * q ^ b)`. -/
theorem hasGraphEigenvalue_zero_divisibilityGraph_prime_pow_mul_prime_pow
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (ha : a % 6 = 1) (hb : b % 6 = 1) :
    HasGraphEigenvalue (divisibilityGraph (p ^ a * q ^ b)) 0 := by
  rw [Iso.hasGraphEigenvalue_iff (divisibilityGraphIsoProdChain hp hq hpq a b) 0,
    hasGraphEigenvalue_iff_exists_mulVec]
  exact ⟨biprimeZeroVec a b, biprimeZeroVec_ne_zero (by omega),
    by simpa using adjMatrix_mulVec_biprimeZeroVec ha hb⟩

end BiprimeZeroEigenvalue

/-! ### 4. Combined summary main theorem statements and intended-domain non-vacuity witnesses -/

section SummaryAndNonVacuity

/-- Combined characteristic-polynomial divisibility theorem when multiplying `n` by two distinct
primes `p ≠ q` coprime to `n`: `divisibilityCharpoly R n` divides
`divisibilityCharpoly R (n * p * q)`, and if `n` admits an exact prime divisor `r ∥ n`
(`r ∣ n` and `¬ r ^ 2 ∣ n`), then `divisibilityCharpoly R n ^ 2` divides
`divisibilityCharpoly R (n * p * q)`. -/
theorem divisibilityCharpoly_dvd_and_sq_dvd_mul_primes (R : Type*) [CommRing R]
    {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : n.Coprime (p * q)) :
    divisibilityCharpoly R n ∣ divisibilityCharpoly R (n * p * q) ∧
      ((∃ r, r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n) →
        divisibilityCharpoly R n ^ 2 ∣ divisibilityCharpoly R (n * p * q)) := by
  refine ⟨divisibilityCharpoly_dvd_mul_primes R hp hq hpq hcop, ?_⟩
  obtain ⟨hnp, hnq⟩ := Nat.coprime_mul_iff_right.mp hcop
  have hpn : ¬ p ∣ n := hp.coprime_iff_not_dvd.mp hnp.symm
  have hqn : ¬ q ∣ n := hq.coprime_iff_not_dvd.mp hnq.symm
  rintro ⟨r, hr, hrn, hr2n⟩
  exact divisibilityCharpoly_sq_dvd_mul_primes_of_exact_prime_dvd R hp hq hpq hpn hqn hr hrn hr2n

/-- Combined special-eigenvalue theorem for squarefree integers `n` with
`ArithmeticFunction.moebius n = -1` and `2 ≤ ArithmeticFunction.cardFactors n`: both `-2` and `1`
are eigenvalues of `divisibilityGraph n`. -/
theorem hasGraphEigenvalue_neg_two_and_one_of_moebius_eq_neg_one {n : ℕ}
    (hμ : ArithmeticFunction.moebius n = -1)
    (hΩ : 2 ≤ ArithmeticFunction.cardFactors n) :
    HasGraphEigenvalue (divisibilityGraph n) (-2) ∧
      HasGraphEigenvalue (divisibilityGraph n) 1 :=
  ⟨hasGraphEigenvalue_neg_two_of_moebius_eq_neg_one hμ hΩ,
    hasGraphEigenvalue_one_of_moebius_eq_neg_one hμ⟩

/-- Explicit `n = p * q ^ a` presentation of the modulo-$6$ zero-eigenvalue equivalence for
distinct primes `p ≠ q` (holding for all `a : ℕ`, and in particular for `1 ≤ a`). -/
theorem hasGraphEigenvalue_zero_divisibilityGraph_eq_mul_prime_pow_iff {n p q a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : n = p * q ^ a) :
    HasGraphEigenvalue (divisibilityGraph n) 0 ↔ a % 6 = 1 := by
  subst hn
  exact hasGraphEigenvalue_zero_divisibilityGraph_mul_prime_pow_iff hp hq hpq a

/-- Explicit `n = p ^ a * q ^ b` presentation of the zero-eigenvalue theorem for distinct primes
`p ≠ q` when `a % 6 = 1` and `b % 6 = 1` (which automatically imply `1 ≤ a` and `1 ≤ b`). -/
theorem hasGraphEigenvalue_zero_divisibilityGraph_eq_prime_pow_mul_prime_pow
    {n p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p ^ a * q ^ b) (ha : a % 6 = 1) (hb : b % 6 = 1) :
    HasGraphEigenvalue (divisibilityGraph n) 0 := by
  subst hn
  exact hasGraphEigenvalue_zero_divisibilityGraph_prime_pow_mul_prime_pow hp hq hpq ha hb

/-- Joint intended-domain non-vacuity witness at $n = 30 = 2 \cdot 3 \cdot 5$: $\mu(30) = -1$,
$\Omega(30) = 3 \ge 2$, $D_{30}$ is non-planar, $f_2^2 \mid f_{30}$ over `ℝ`, and $-2, -1, 1$ are
all eigenvalues of $D_{30}$. -/
theorem nonvacuity_divisibilityGraph_30 :
    ArithmeticFunction.moebius 30 = -1 ∧
      2 ≤ ArithmeticFunction.cardFactors 30 ∧
      ¬ (divisibilityGraph 30).IsTopologicallyPlanar ∧
      divisibilityCharpoly ℝ 2 ^ 2 ∣ divisibilityCharpoly ℝ 30 ∧
      HasGraphEigenvalue (divisibilityGraph 30) (-2) ∧
      HasGraphEigenvalue (divisibilityGraph 30) (-1) ∧
      HasGraphEigenvalue (divisibilityGraph 30) 1 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by decide
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by decide
  have hmu : ArithmeticFunction.moebius 30 = -1 := by
    rw [h30, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
      ArithmeticFunction.moebius_apply_prime hp2, ArithmeticFunction.moebius_apply_prime hp3,
      ArithmeticFunction.moebius_apply_prime hp5]
    decide
  have hΩ : 2 ≤ ArithmeticFunction.cardFactors 30 := by
    rw [h30, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime hp2,
      ArithmeticFunction.cardFactors_apply_prime hp3,
      ArithmeticFunction.cardFactors_apply_prime hp5]
    decide
  have hplan : ¬ (divisibilityGraph 30).IsTopologicallyPlanar := by
    rw [h30]
    exact not_isTopologicallyPlanar_divisibilityGraph_three_primes hp2 hp3 hp5
      (by decide) (by decide) (by decide)
  have hdvd : divisibilityCharpoly ℝ 2 ^ 2 ∣ divisibilityCharpoly ℝ 30 := by
    rw [h30]
    exact divisibilityCharpoly_sq_dvd_mul_primes_of_exact_prime_dvd ℝ hp3 hp5 (by decide)
      (by decide) (by decide) hp2 (dvd_refl 2) (by decide)
  obtain ⟨heig_neg2, heig_1⟩ := hasGraphEigenvalue_neg_two_and_one_of_moebius_eq_neg_one hmu hΩ
  exact ⟨hmu, hΩ, hplan, hdvd, heig_neg2,
    hasGraphEigenvalue_neg_one_divisibilityGraph (by decide), heig_1⟩

/-- Joint intended-domain non-vacuity witness at $n = 6 = 2 \cdot 3$: $\mu(6) = 1$, $D_6$ is
topologically planar, and both $-1$ and $0$ are eigenvalues of $D_6$. -/
theorem nonvacuity_divisibilityGraph_6 :
    ArithmeticFunction.moebius 6 = 1 ∧
      (divisibilityGraph 6).IsTopologicallyPlanar ∧
      HasGraphEigenvalue (divisibilityGraph 6) (-1) ∧
      HasGraphEigenvalue (divisibilityGraph 6) 0 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h6 : (6 : ℕ) = 2 * 3 := by decide
  have hmu : ArithmeticFunction.moebius 6 = 1 := by
    rw [h6, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
      ArithmeticFunction.moebius_apply_prime hp2, ArithmeticFunction.moebius_apply_prime hp3]
    decide
  have hplan : (divisibilityGraph 6).IsTopologicallyPlanar := by
    rw [h6]
    exact isTopologicallyPlanar_divisibilityGraph_mul_primes hp2 hp3
  exact ⟨hmu, hplan, hasGraphEigenvalue_neg_one_divisibilityGraph (by decide),
    hasGraphEigenvalue_zero_of_moebius_eq_one hmu⟩

/-- Joint intended-domain non-vacuity witness comparing $n = 18 = 2 \cdot 3^2$ ($a = 2 \not\equiv 1
\pmod 6$, planar, $0$ not an eigenvalue) with $n = 2 \cdot 3^7$ ($a = 7 \equiv 1 \pmod 6$,
non-planar, $0$ is an eigenvalue). -/
theorem nonvacuity_divisibilityGraph_biprime_powers :
    (divisibilityGraph 18).IsTopologicallyPlanar ∧
      ¬ HasGraphEigenvalue (divisibilityGraph 18) 0 ∧
      ¬ (divisibilityGraph (2 * 3 ^ 7)).IsTopologicallyPlanar ∧
      HasGraphEigenvalue (divisibilityGraph (2 * 3 ^ 7)) 0 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h18 : (18 : ℕ) = 3 ^ 2 * 2 := by decide
    rw [h18]
    exact isTopologicallyPlanar_divisibilityGraph_sq_mul_prime hp3 hp2 (by decide)
  · rw [hasGraphEigenvalue_zero_divisibilityGraph_eq_mul_prime_pow_iff hp2 hp3
        (by decide) (show 18 = 2 * 3 ^ 2 by decide)]
    decide
  · exact not_isTopologicallyPlanar_divisibilityGraph_of_dvd (by decide)
      (show 3 ^ 4 ∣ 2 * 3 ^ 7 by decide)
      (not_isTopologicallyPlanar_divisibilityGraph_pow_four hp3)
  · exact (hasGraphEigenvalue_zero_divisibilityGraph_mul_prime_pow_iff hp2 hp3
      (by decide) 7).mpr (by decide)

/-- Joint intended-domain non-vacuity witness at $n = 2^7 \cdot 3^7$ ($a = b = 7 \equiv 1
\pmod 6$): both $0$ and $-1$ are eigenvalues of $D_{2^7 \cdot 3^7}$, and $D_{2^7 \cdot 3^7}$ is not
topologically planar. -/
theorem nonvacuity_divisibilityGraph_two_seventh_three_seventh :
    HasGraphEigenvalue (divisibilityGraph (2 ^ 7 * 3 ^ 7)) 0 ∧
      HasGraphEigenvalue (divisibilityGraph (2 ^ 7 * 3 ^ 7)) (-1) ∧
      ¬ (divisibilityGraph (2 ^ 7 * 3 ^ 7)).IsTopologicallyPlanar :=
  ⟨hasGraphEigenvalue_zero_divisibilityGraph_prime_pow_mul_prime_pow
      Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide),
    hasGraphEigenvalue_neg_one_divisibilityGraph (by decide),
    not_isTopologicallyPlanar_divisibilityGraph_of_dvd (by decide)
      (show 2 ^ 4 ∣ 2 ^ 7 * 3 ^ 7 by decide)
      (not_isTopologicallyPlanar_divisibilityGraph_pow_four Nat.prime_two)⟩

end SummaryAndNonVacuity

end Papers.arxiv_2507_06873

end
