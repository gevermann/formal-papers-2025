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

public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Tournament Joins and Walk-Polynomial Power-Sum Additivity

Formalization of Sections 6.2–6.3 of `arXiv:2511.08333v1` under standard Lean axioms: walk sums of
tournament joins (`\label{lem:sumProdAdjTourn}`), walk-polynomial power-sum additivity
(`\label{cor:powerSumSum}`) and its iterated-join extensions, together with the sharp quotient
identity and counterexample for the literal product claim in Corollary 6.2.

## Main declarations

- `Papers.«arxiv-2511.08333».walkSum_tournamentJoin_any`,
  `Papers.«arxiv-2511.08333».walkSum_tournamentJoin`: Lemma 6.1 (`\label{lem:sumProdAdjTourn}`).
- `Papers.«arxiv-2511.08333».polyTopCoeff_walkPoly_tournamentJoin`,
  `Papers.«arxiv-2511.08333».walkPoly_mul_divByMonic_eq_walkPoly_tournamentJoin`,
  `Papers.«arxiv-2511.08333».intPolyPowerSum_walkPoly_tournamentJoin_any`,
  `Papers.«arxiv-2511.08333».intPolyPowerSum_walkPoly_tournamentJoin`,
  `Papers.«arxiv-2511.08333».charpoly_tournamentCopies`,
  `Papers.«arxiv-2511.08333».charpoly_tournamentIndexedJoin`,
  `Papers.«arxiv-2511.08333».intPolyPowerSum_charpoly_tournamentIndexedJoin`,
  `Papers.«arxiv-2511.08333».intPolyPowerSum_walkPoly_tournamentIndexedJoin`: Corollary 6.2
  (`\label{cor:powerSumSum}`) and its iterated-join extensions, together with
  `Papers.«arxiv-2511.08333».walkPoly_tournamentJoin_ne_mul_counterexample`.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 6.2 (`paper.tex:1161-1177`): Lemma 6.1 (`\label{lem:sumProdAdjTourn}`).
  - Section 6.3 (`paper.tex:1188-1199`): Corollary 6.2 (`\label{cor:powerSumSum}`).
  - Section 6.5 (`paper.tex:1492-1496`): iterated join power-sum additivity.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2511.08333/README.md` for
`walkPoly_tournamentJoin_ne_mul_counterexample` (`cor:powerSumSum`, `paper.tex:1192`).
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Section 6.2: Walk Sums of Tournament Joins (Lemma 6.1) -/

private theorem fromBlocks_lower_pow {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (A₁ : Matrix V₁ V₁ ℤ) (J : Matrix V₂ V₁ ℤ)
    (A₂ : Matrix V₂ V₂ ℤ) (k : ℕ) :
    (Matrix.fromBlocks A₁ 0 J A₂) ^ k =
      Matrix.fromBlocks (A₁ ^ k) 0 (∑ i ∈ Icc 1 k, (A₂ ^ (k - i)) * J * (A₁ ^ (i - 1)))
        (A₂ ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ', ih, Matrix.fromBlocks_multiply]
    have h21 :
        J * A₁ ^ k + A₂ * ∑ i ∈ Icc 1 k, A₂ ^ (k - i) * J * A₁ ^ (i - 1) =
          ∑ i ∈ Icc 1 (k + 1), A₂ ^ (k + 1 - i) * J * A₁ ^ (i - 1) := by
      rw [Matrix.mul_sum]
      have hsub :
          ∑ i ∈ Icc 1 k, A₂ * (A₂ ^ (k - i) * J * A₁ ^ (i - 1)) =
            ∑ i ∈ Icc 1 k, A₂ ^ (k + 1 - i) * J * A₁ ^ (i - 1) :=
        sum_congr rfl fun i hi ↦ by
          have hksub : k + 1 - i = (k - i) + 1 := by rw [mem_Icc] at hi; omega
          rw [hksub, pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hsub, hIcc, sum_insert (by simp)]
      simp
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ', h21]

private theorem sum_mul_allOnes_mul {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (B : Matrix V₂ V₂ ℤ) (C : Matrix V₁ V₁ ℤ) :
    ∑ u₂ : V₂, ∑ v₁ : V₁, ((B * (Matrix.of (fun _ _ ↦ (1 : ℤ)) : Matrix V₂ V₁ ℤ)) * C) u₂ v₁ =
      (∑ x : V₁, ∑ v₁ : V₁, C x v₁) * (∑ u₂ : V₂, ∑ y : V₂, B u₂ y) := by
  have h1 : ∀ u₂ v₁,
      ((B * (Matrix.of (fun _ _ ↦ (1 : ℤ)) : Matrix V₂ V₁ ℤ)) * C) u₂ v₁ =
        ∑ x : V₁, (∑ y : V₂, B u₂ y) * C x v₁ := fun u₂ v₁ ↦ by
    simp [Matrix.mul_apply]
  simp_rw [h1]
  rw [sum_comm]
  calc
    ∑ v₁ : V₁, ∑ u₂ : V₂, ∑ x : V₁, (∑ y : V₂, B u₂ y) * C x v₁
        = ∑ v₁ : V₁, ∑ x : V₁, ∑ u₂ : V₂, (∑ y : V₂, B u₂ y) * C x v₁ :=
          sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ x : V₁, ∑ v₁ : V₁, (∑ u₂ : V₂, ∑ y : V₂, B u₂ y) * C x v₁ := by
          simp_rw [← sum_mul]; exact sum_comm
    _ = (∑ x : V₁, ∑ v₁ : V₁, C x v₁) * ∑ u₂ : V₂, ∑ y : V₂, B u₂ y := by
          simp_rw [← mul_sum]; exact mul_comm _ _

/-- Walk-sum formula (`paper.tex:1161-1166`, Lemma 6.1) for arbitrary finite digraphs
$\Gamma_1 \oplus \Gamma_2$. -/
theorem walkSum_tournamentJoin_any {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (D₁ : Digraph V₁) (D₂ : Digraph V₂) (k : ℕ) :
    walkSum ((tournamentJoin D₁ D₂).adjMatrix ℤ) k =
      walkSum (D₁.adjMatrix ℤ) k + walkSum (D₂.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D₁.adjMatrix ℤ) (i - 1) * walkSum (D₂.adjMatrix ℤ) (k - i) := by
  rw [walkSum_eq_sum, adjMatrix_tournamentJoin,
    fromBlocks_lower_pow (D₁.adjMatrix ℤ) (Matrix.of fun _ _ ↦ 1) (D₂.adjMatrix ℤ) k,
    Fintype.sum_sum_type]
  set A₁k := D₁.adjMatrix ℤ ^ k
  set A₂k := D₂.adjMatrix ℤ ^ k
  set J : Matrix V₂ V₁ ℤ := Matrix.of fun _ _ ↦ (1 : ℤ)
  set M12 : Matrix V₂ V₁ ℤ :=
    ∑ i ∈ Icc 1 k, (D₂.adjMatrix ℤ ^ (k - i) * J) * D₁.adjMatrix ℤ ^ (i - 1)
  have hs1 : ∑ u₁ : V₁, ∑ v : V₁ ⊕ V₂, (Matrix.fromBlocks A₁k 0 M12 A₂k) (.inl u₁) v =
      walkSum (D₁.adjMatrix ℤ) k := by
    rw [walkSum_eq_sum]
    refine sum_congr rfl fun u₁ _ ↦ ?_
    simp [Fintype.sum_sum_type]; rfl
  have hs2 : ∑ u₂ : V₂, ∑ v : V₁ ⊕ V₂, (Matrix.fromBlocks A₁k 0 M12 A₂k) (.inr u₂) v =
      walkSum (D₂.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D₁.adjMatrix ℤ) (i - 1) * walkSum (D₂.adjMatrix ℤ) (k - i) := by
    have hsplit : ∑ u₂ : V₂, ∑ v : V₁ ⊕ V₂, (Matrix.fromBlocks A₁k 0 M12 A₂k) (.inr u₂) v =
        (∑ u₂ : V₂, ∑ v₁ : V₁, M12 u₂ v₁) + walkSum (D₂.adjMatrix ℤ) k := by
      rw [walkSum_eq_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u₂ _ ↦ ?_
      simp [Fintype.sum_sum_type]; rfl
    rw [hsplit, add_comm]; congr 1
    simp_rw [show ∀ u₂ v₁, M12 u₂ v₁ = ∑ i ∈ Icc 1 k,
      ((D₂.adjMatrix ℤ ^ (k - i) * J) * D₁.adjMatrix ℤ ^ (i - 1)) u₂ v₁ from
      fun u₂ v₁ ↦ by simp only [M12, Matrix.sum_apply]]
    rw [sum_comm]
    calc
      ∑ v₁ : V₁, ∑ u₂ : V₂, ∑ i ∈ Icc 1 k,
          ((D₂.adjMatrix ℤ ^ (k - i) * J) * D₁.adjMatrix ℤ ^ (i - 1)) u₂ v₁
          = ∑ v₁ : V₁, ∑ i ∈ Icc 1 k, ∑ u₂ : V₂,
              ((D₂.adjMatrix ℤ ^ (k - i) * J) * D₁.adjMatrix ℤ ^ (i - 1)) u₂ v₁ :=
            sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ i ∈ Icc 1 k, ∑ u₂ : V₂, ∑ v₁ : V₁,
              ((D₂.adjMatrix ℤ ^ (k - i) * J) * D₁.adjMatrix ℤ ^ (i - 1)) u₂ v₁ := by
            rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ i ∈ Icc 1 k, walkSum (D₁.adjMatrix ℤ) (i - 1) * walkSum (D₂.adjMatrix ℤ) (k - i) :=
            sum_congr rfl fun i _ ↦ by
              rw [sum_mul_allOnes_mul, walkSum_eq_sum, walkSum_eq_sum]
  rw [hs1, hs2, add_assoc]

/-- Lemma 6.1 (`\label{lem:sumProdAdjTourn}`, `paper.tex:1161-1166`): walk sum of the join
$\Gamma_1 \oplus \Gamma_2$ of two finite tournaments. -/
theorem walkSum_tournamentJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (_h₁ : D₁.IsTournament) (_h₂ : D₂.IsTournament) (k : ℕ) :
    walkSum ((tournamentJoin D₁ D₂).adjMatrix ℤ) k =
      walkSum (D₁.adjMatrix ℤ) k + walkSum (D₂.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D₁.adjMatrix ℤ) (i - 1) * walkSum (D₂.adjMatrix ℤ) (k - i) :=
  walkSum_tournamentJoin_any D₁ D₂ k

/-! ### Section 6.3: Walk Polynomials and Power-Sum Additivity (Corollary 6.2) -/

/-- Descending-coefficient agreement between $\mathrm{Walk}_{\Gamma_1 \oplus \Gamma_2, d}$ and
$\mathrm{Walk}_{\Gamma_1, d} \cdot \mathrm{Walk}_{\Gamma_2, d}$ for $0 \le k \le d$. -/
theorem polyTopCoeff_walkPoly_tournamentJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (D₁ : Digraph V₁) (D₂ : Digraph V₂) {d k : ℕ} (hk : k ≤ d) :
    polyTopCoeff (walkPoly (tournamentJoin D₁ D₂) d) k =
      polyTopCoeff (walkPoly D₁ d * walkPoly D₂ d) k := by
  rw [polyTopCoeff_mul_of_natDegree_add
    ((monic_walkPoly D₁ d).natDegree_mul (monic_walkPoly D₂ d)) k]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [polyTopCoeff_walkPoly (tournamentJoin D₁ D₂) hk1 hk,
      walkSum_tournamentJoin_any D₁ D₂ (k - 1)]
    have hrange : range (k + 1) = insert 0 (insert k (Icc 1 (k - 1))) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp; omega), sum_insert (by simp; omega)]
    simp only [Nat.sub_zero, Nat.sub_self, polyTopCoeff_walkPoly_zero, one_mul, mul_one,
      polyTopCoeff_walkPoly D₁ hk1 hk, polyTopCoeff_walkPoly D₂ hk1 hk]
    have hsub :
        ∑ j ∈ Icc 1 (k - 1),
            polyTopCoeff (walkPoly D₁ d) j * polyTopCoeff (walkPoly D₂ d) (k - j) =
          ∑ i ∈ Icc 1 (k - 1),
            walkSum (D₁.adjMatrix ℤ) (i - 1) * walkSum (D₂.adjMatrix ℤ) (k - 1 - i) :=
      sum_congr rfl fun j hj ↦ by
        rw [mem_Icc] at hj
        rw [polyTopCoeff_walkPoly D₁ hj.1 (by omega),
          polyTopCoeff_walkPoly D₂ (by omega) (by omega), show k - j - 1 = k - 1 - j by omega]
    rw [hsub]; ring

/-- Sharp polynomial identity (`paper.tex:1192`): dividing $\mathrm{Walk}_{\Gamma_1, d} \cdot
\mathrm{Walk}_{\Gamma_2, d}$ by $x^d$ yields $\mathrm{Walk}_{\Gamma_1 \oplus \Gamma_2, d}$. -/
theorem walkPoly_mul_divByMonic_eq_walkPoly_tournamentJoin {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (d : ℕ) :
    (walkPoly D₁ d * walkPoly D₂ d) /ₘ (X ^ d) = walkPoly (tournamentJoin D₁ D₂) d := by
  have hmXd : (X ^ d : ℤ[X]).Monic := monic_X_pow d
  set P := walkPoly D₁ d * walkPoly D₂ d
  set Q := walkPoly (tournamentJoin D₁ D₂) d
  have hPdeg : P.natDegree = 2 * d := by
    rw [show P = walkPoly D₁ d * walkPoly D₂ d from rfl,
      (monic_walkPoly D₁ d).natDegree_mul (monic_walkPoly D₂ d),
      natDegree_walkPoly, natDegree_walkPoly]
    omega
  have hQdeg : Q.natDegree = d := natDegree_walkPoly _ d
  have hrem_deg : (P - X ^ d * Q).degree < (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_X_pow_mul']
    by_cases hm2 : m ≤ 2 * d
    · have hk : 2 * d - m ≤ d := by omega
      have htop := polyTopCoeff_walkPoly_tournamentJoin D₁ D₂ hk
      rw [polyTopCoeff_of_le (by rw [hQdeg]; omega), hQdeg] at htop
      rw [polyTopCoeff_of_le (by rw [hPdeg]; omega), hPdeg] at htop
      have hm1 : d - (2 * d - m) = m - d := by omega
      have hm2' : 2 * d - (2 * d - m) = m := by omega
      rw [hm1, hm2'] at htop
      simp only [hm, ↓reduceIte]
      change P.coeff m - Q.coeff (m - d) = 0
      rw [htop, sub_self]
    · have hmP : P.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hmQ : Q.coeff (m - d) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hm, hmP, hmQ]
  have huniq := Polynomial.div_modByMonic_unique Q (P - X ^ d * Q) hmXd
    ⟨show (P - X ^ d * Q) + X ^ d * Q = P by ring, hrem_deg⟩
  exact huniq.1

private theorem intPolyPowerSum_eq_of_polyTopCoeff_eq {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic)
    {d : ℕ} (hcoeff : ∀ k ∈ Icc 1 d, polyTopCoeff p k = polyTopCoeff q k) :
    ∀ k ∈ Icc 1 d, intPolyPowerSum p k = intPolyPowerSum q k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [mem_Icc] at hk
    rw [intPolyPowerSum_monic_newton hp hk.1, intPolyPowerSum_monic_newton hq hk.1]
    rw [hcoeff k (mem_Icc.mpr hk)]
    congr 2
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_Icc] at hi
    have hik : k - i ∈ Icc 1 d := mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hcoeff i (mem_Icc.mpr ⟨hi.1, by omega⟩), ih (k - i) (by omega) hik]

/-- General-digraph power-sum additivity of walk polynomials (`paper.tex:1194-1195`,
Corollary 6.2). -/
theorem intPolyPowerSum_walkPoly_tournamentJoin_any {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (D₁ : Digraph V₁) (D₂ : Digraph V₂) {d k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    intPolyPowerSum (walkPoly (tournamentJoin D₁ D₂) d) k =
      intPolyPowerSum (walkPoly D₁ d) k + intPolyPowerSum (walkPoly D₂ d) k := by
  have hm₁ := monic_walkPoly D₁ d
  have hm₂ := monic_walkPoly D₂ d
  have hmJ := monic_walkPoly (tournamentJoin D₁ D₂) d
  have heq := intPolyPowerSum_eq_of_polyTopCoeff_eq hmJ (hm₁.mul hm₂)
    (fun i hi ↦ polyTopCoeff_walkPoly_tournamentJoin D₁ D₂ (mem_Icc.mp hi).2) k
    (mem_Icc.mpr ⟨hk1, hkd⟩)
  rw [heq, intPolyPowerSum_monic_mul hm₁ hm₂ k]

/-- Corollary 6.2 (`\label{cor:powerSumSum}`, `paper.tex:1188-1196`): power-sum additivity of the
walk polynomial $\mathrm{Walk}_{\Gamma_1 \oplus \Gamma_2, d}$ for $k \in \{1, \dots, d\}$. -/
theorem intPolyPowerSum_walkPoly_tournamentJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {d : ℕ} (_hd : 1 ≤ d) {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (_h₁ : D₁.IsTournament) (_h₂ : D₂.IsTournament) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    intPolyPowerSum (walkPoly (tournamentJoin D₁ D₂) d) k =
      intPolyPowerSum (walkPoly D₁ d) k + intPolyPowerSum (walkPoly D₂ d) k :=
  intPolyPowerSum_walkPoly_tournamentJoin_any D₁ D₂ hk1 hkd

private theorem adjMatrix_reindex_of_equiv {U V : Type*} (e : U ≃ V) (D : Digraph U)
    (E : Digraph V) (hadj : ∀ u v : U, D.Adj u v ↔ E.Adj (e u) (e v)) :
    Matrix.reindex e e (D.adjMatrix ℤ) = E.adjMatrix ℤ := by
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply,
    Digraph.adjMatrix_apply]
  have h := hadj (e.symm u) (e.symm v)
  simp only [Equiv.apply_symm_apply] at h
  simp [h]

private theorem charpoly_eq_of_digraphEquiv {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (e : U ≃ V) (D : Digraph U) (E : Digraph V)
    (hadj : ∀ u v : U, D.Adj u v ↔ E.Adj (e u) (e v)) :
    (D.adjMatrix ℤ).charpoly = (E.adjMatrix ℤ).charpoly := by
  rw [← adjMatrix_reindex_of_equiv e D E hadj, Matrix.charpoly_reindex]

private theorem walkPoly_eq_of_digraphEquiv {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (e : U ≃ V) (D : Digraph U) (E : Digraph V)
    (hadj : ∀ u v : U, D.Adj u v ↔ E.Adj (e u) (e v)) (d : ℕ) :
    walkPoly D d = walkPoly E d := by
  rw [walkPoly_def, walkPoly_def]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← adjMatrix_reindex_of_equiv e D E hadj, walkSum_reindex]

private noncomputable def finSuccProdEquiv (d : ℕ) (V : Type*) :
    (Fin d × V) ⊕ V ≃ Fin (d + 1) × V where
  toFun
    | .inl ⟨i, v⟩ => ⟨i.castSucc, v⟩
    | .inr v => ⟨Fin.last d, v⟩
  invFun p :=
    if h : (p.1 : ℕ) < d then .inl ⟨⟨p.1, h⟩, p.2⟩ else .inr p.2
  left_inv
    | .inl ⟨i, v⟩ => by simp [i.isLt]
    | .inr v => by simp
  right_inv p := by
    by_cases h : (p.1 : ℕ) < d
    · simp [h]
    · have hl : p.1 = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
      simp only [h, ↓reduceDIte]
      exact Prod.ext hl.symm rfl

private theorem tournamentJoin_copies_equiv {V : Type*} (d : ℕ) (D : Digraph V)
    (x y : (Fin d × V) ⊕ V) :
    (tournamentJoin (tournamentCopies d D) D).Adj x y ↔
      (tournamentCopies (d + 1) D).Adj (finSuccProdEquiv d V x) (finSuccProdEquiv d V y) := by
  rcases x with ⟨i, u⟩ | u <;> rcases y with ⟨j, v⟩ | v
  · simp only [tournamentJoin_adj_inl_inl, tournamentCopies_adj, finSuccProdEquiv,
      Equiv.coe_fn_mk, Fin.val_fin_lt.symm, Fin.val_castSucc, Fin.ext_iff]
  · simp only [finSuccProdEquiv, Equiv.coe_fn_mk, tournamentJoin_adj_inl_inr, tournamentCopies_adj,
      false_iff, not_or, not_and]
    have hi : (i : ℕ) < d := i.isLt
    refine ⟨?_, fun h _ ↦ ?_⟩
    · change ¬ ((Fin.last d : ℕ) < (i.castSucc : ℕ))
      simp [Fin.val_last, Fin.val_castSucc, Nat.not_lt.mpr hi.le]
    · have hv := congrArg Fin.val h
      simp [Fin.val_castSucc, Fin.val_last] at hv
      omega
  · simp only [finSuccProdEquiv, Equiv.coe_fn_mk, tournamentJoin_adj_inr_inl, tournamentCopies_adj,
      true_iff]
    left
    change (j.castSucc : ℕ) < (Fin.last d : ℕ)
    simp [Fin.val_castSucc, Fin.val_last, j.isLt]
  · simp [finSuccProdEquiv]

/-- Characteristic polynomial of `tournamentCopies d D` equals `(D.adjMatrix ℤ).charpoly ^ d`. -/
theorem charpoly_tournamentCopies {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (D : Digraph V) :
    ((tournamentCopies d D).adjMatrix ℤ).charpoly = (D.adjMatrix ℤ).charpoly ^ d := by
  induction d with
  | zero =>
    simp [Matrix.charpoly_isEmpty]
  | succ d ih =>
    rw [← charpoly_eq_of_digraphEquiv (finSuccProdEquiv d V)
      (tournamentJoin (tournamentCopies d D) D) (tournamentCopies (d + 1) D)
      (tournamentJoin_copies_equiv d D),
      charpoly_adjMatrix_tournamentJoin, ih, pow_succ]

private theorem walkPoly_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (D : Digraph V) (d : ℕ) : walkPoly D d = X ^ d := by
  rw [walkPoly_def]
  have h0 : ∑ i ∈ Icc 1 d, C (walkSum (D.adjMatrix ℤ) (i - 1)) * X ^ (d - i) = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne (i - 1) 0 with h | h
    · simp [h, walkSum_zero]
    · simp [walkSum_eq_sum]
  rw [h0, add_zero]

private theorem intPolyPowerSum_X_pow (d k : ℕ) (hk : 1 ≤ k) :
    intPolyPowerSum (X ^ d : ℤ[X]) k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k _ =>
    rw [intPolyPowerSum_monic_newton (monic_X_pow d) hk]
    have htop : ∀ r : ℕ, 1 ≤ r → polyTopCoeff (X ^ d : ℤ[X]) r = 0 := fun r hr ↦ by
      by_cases hrd : r ≤ d
      · rw [polyTopCoeff_of_le (by simp [hrd]), natDegree_X_pow, coeff_X_pow,
          ite_eq_right_iff.mpr (by omega)]
      · exact polyTopCoeff_of_gt (by rw [natDegree_X_pow]; omega)
    have hsum0 : ∑ i ∈ Icc 1 (k - 1),
        polyTopCoeff (X ^ d : ℤ[X]) i * intPolyPowerSum (X ^ d : ℤ[X]) (k - i) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [htop i (mem_Icc.mp hi).1, zero_mul]
    rw [hsum0, htop k hk, mul_zero, add_zero, neg_zero]

/-- Walk polynomial power sum of `tournamentCopies a D` for $1 \le k \le d$. -/
theorem intPolyPowerSum_walkPoly_tournamentCopies {V : Type*} [Fintype V] [DecidableEq V]
    (a : ℕ) (D : Digraph V) {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    intPolyPowerSum (walkPoly (tournamentCopies a D) d) k =
      (a : ℤ) * intPolyPowerSum (walkPoly D d) k := by
  induction a with
  | zero =>
    rw [walkPoly_of_isEmpty, intPolyPowerSum_X_pow d k hk1, Nat.cast_zero, zero_mul]
  | succ a ih =>
    rw [← walkPoly_eq_of_digraphEquiv (finSuccProdEquiv a V)
      (tournamentJoin (tournamentCopies a D) D) (tournamentCopies (a + 1) D)
      (tournamentJoin_copies_equiv a D) d,
      intPolyPowerSum_walkPoly_tournamentJoin_any (tournamentCopies a D) D hk1 hkd, ih]
    push_cast; ring

private noncomputable def sigmaFinSuccEquiv {m : ℕ} {V : Fin (m + 1) → Type*}
    (a : Fin (m + 1) → ℕ) :
    (Σ t : Fin m, Fin (a t.castSucc) × V t.castSucc) ⊕
      (Fin (a (Fin.last m)) × V (Fin.last m)) ≃
      Σ t : Fin (m + 1), Fin (a t) × V t where
  toFun
    | .inl ⟨t, p⟩ => ⟨t.castSucc, p⟩
    | .inr p => ⟨Fin.last m, p⟩
  invFun p :=
    Fin.lastCases (motive := fun t ↦ (Fin (a t) × V t) →
      (Σ t : Fin m, Fin (a t.castSucc) × V t.castSucc) ⊕
        (Fin (a (Fin.last m)) × V (Fin.last m)))
      (fun q ↦ .inr q) (fun i q ↦ .inl ⟨i, q⟩) p.1 p.2
  left_inv x := by
    rcases x with ⟨t, p⟩ | p <;> simp
  right_inv p := by
    rcases p with ⟨t, p⟩
    induction t using Fin.lastCases with
    | last => simp
    | cast i => simp

private theorem tournamentJoin_indexed_equiv {m : ℕ} {V : Fin (m + 1) → Type*}
    (a : Fin (m + 1) → ℕ) (D : ∀ t : Fin (m + 1), Digraph (V t))
    (x y : (Σ t : Fin m, Fin (a t.castSucc) × V t.castSucc) ⊕
      (Fin (a (Fin.last m)) × V (Fin.last m))) :
    (tournamentJoin (tournamentIndexedJoin (fun t : Fin m ↦ a t.castSucc)
      (fun t : Fin m ↦ D t.castSucc))
      (tournamentCopies (a (Fin.last m)) (D (Fin.last m)))).Adj x y ↔
      (tournamentIndexedJoin a D).Adj (sigmaFinSuccEquiv a x) (sigmaFinSuccEquiv a y) := by
  rcases x with ⟨t₁, r₁, u₁⟩ | ⟨r₁, u₁⟩ <;> rcases y with ⟨t₂, r₂, u₂⟩ | ⟨r₂, u₂⟩
  · simp only [tournamentJoin_adj_inl_inl, sigmaFinSuccEquiv, Equiv.coe_fn_mk,
      tournamentIndexedJoin_def, gt_iff_lt]
    constructor
    · rintro (hlt | ⟨h, hrest⟩)
      · exact Or.inl hlt
      · refine Or.inr ⟨congrArg Fin.castSucc h, ?_⟩
        subst h; exact hrest
    · rintro (hlt | ⟨h, hrest⟩)
      · exact Or.inl hlt
      · have h' : t₁ = t₂ := Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
        refine Or.inr ⟨h', ?_⟩
        subst h'; exact hrest
  · simp only [tournamentJoin_adj_inl_inr, sigmaFinSuccEquiv, Equiv.coe_fn_mk,
      tournamentIndexedJoin_def, gt_iff_lt, false_iff, not_or, not_exists]
    refine ⟨?_, fun h ↦ ?_⟩
    · change ¬ ((Fin.last m : ℕ) < (t₁.castSucc : ℕ))
      simp [Fin.val_last, Fin.val_castSucc, Nat.not_lt.mpr t₁.isLt.le]
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      omega
  · simp only [tournamentJoin_adj_inr_inl, sigmaFinSuccEquiv, Equiv.coe_fn_mk,
      tournamentIndexedJoin_def, true_iff]
    left
    change (t₂.castSucc : ℕ) < (Fin.last m : ℕ)
    simp [Fin.val_castSucc, Fin.val_last, t₂.isLt]
  · simp [sigmaFinSuccEquiv, tournamentIndexedJoin_def]

/-- Characteristic polynomial of `tournamentIndexedJoin a D` equals
$\prod_t \mathrm{Char}_{A(D_t)}^{a_t}$. -/
theorem charpoly_tournamentIndexedJoin {m : ℕ} {V : Fin m → Type*}
    [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
    (a : Fin m → ℕ) (D : ∀ t : Fin m, Digraph (V t)) :
    ((tournamentIndexedJoin a D).adjMatrix ℤ).charpoly =
      ∏ t : Fin m, ((D t).adjMatrix ℤ).charpoly ^ (a t) := by
  induction m with
  | zero => simp [Matrix.charpoly_isEmpty]
  | succ m ih =>
    rw [← charpoly_eq_of_digraphEquiv (sigmaFinSuccEquiv a) _ (tournamentIndexedJoin a D)
      (tournamentJoin_indexed_equiv a D), charpoly_adjMatrix_tournamentJoin,
      ih (fun t ↦ a t.castSucc) (fun t ↦ D t.castSucc), charpoly_tournamentCopies,
      Fin.prod_univ_castSucc]

private theorem intPolyPowerSum_one (k : ℕ) : intPolyPowerSum (1 : ℤ[X]) k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · apply Int.cast_injective (α := ℚ)
    rw [cast_intPolyPowerSum_monic monic_one, Polynomial.map_one,
      polyPowerSum_zero_right one_ne_zero, natDegree_one]
    simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    induction k using Nat.strong_induction_on with
    | ind k _ =>
      rw [intPolyPowerSum_monic_newton monic_one hk1]
      have htop : ∀ i : ℕ, 1 ≤ i → polyTopCoeff (1 : ℤ[X]) i = 0 := fun i hi ↦
        polyTopCoeff_of_gt (by simp; omega)
      have hsum0 : ∑ i ∈ Icc 1 (k - 1),
          polyTopCoeff (1 : ℤ[X]) i * intPolyPowerSum (1 : ℤ[X]) (k - i) = 0 :=
        sum_eq_zero fun i hi ↦ by rw [htop i (mem_Icc.mp hi).1, zero_mul]
      rw [hsum0, htop k hk1, mul_zero, add_zero, neg_zero]

/-- Iterated join additivity for characteristic-polynomial power sums (`paper.tex:1492`). -/
theorem intPolyPowerSum_charpoly_tournamentIndexedJoin {m : ℕ} {V : Fin m → Type*}
    [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
    (a : Fin m → ℕ) (D : ∀ t : Fin m, Digraph (V t)) (k : ℕ) :
    intPolyPowerSum ((tournamentIndexedJoin a D).adjMatrix ℤ).charpoly k =
      ∑ t : Fin m, (a t : ℤ) * intPolyPowerSum ((D t).adjMatrix ℤ).charpoly k := by
  induction m with
  | zero => simp [Matrix.charpoly_isEmpty, intPolyPowerSum_one]
  | succ m ih =>
    rw [← charpoly_eq_of_digraphEquiv (sigmaFinSuccEquiv a) _ (tournamentIndexedJoin a D)
      (tournamentJoin_indexed_equiv a D), charpoly_adjMatrix_tournamentJoin,
      intPolyPowerSum_monic_mul (Matrix.charpoly_monic _) (Matrix.charpoly_monic _),
      ih (fun t ↦ a t.castSucc) (fun t ↦ D t.castSucc), Fin.sum_univ_castSucc]
    congr 1
    rw [charpoly_tournamentCopies]
    induction a (Fin.last m) with
    | zero => simp [intPolyPowerSum_one]
    | succ r ihr =>
      rw [pow_succ, intPolyPowerSum_monic_mul ((Matrix.charpoly_monic _).pow r)
        (Matrix.charpoly_monic _), ihr]
      push_cast; ring

/-- Iterated join additivity for walk-polynomial power sums (`paper.tex:1496`). -/
theorem intPolyPowerSum_walkPoly_tournamentIndexedJoin {m : ℕ} {V : Fin m → Type*}
    [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
    (a : Fin m → ℕ) (D : ∀ t : Fin m, Digraph (V t)) {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    intPolyPowerSum (walkPoly (tournamentIndexedJoin a D) d) k =
      ∑ t : Fin m, (a t : ℤ) * intPolyPowerSum (walkPoly (D t) d) k := by
  induction m with
  | zero => rw [walkPoly_of_isEmpty, intPolyPowerSum_X_pow d k hk1, Fin.sum_univ_zero]
  | succ m ih =>
    rw [← walkPoly_eq_of_digraphEquiv (sigmaFinSuccEquiv a) _ (tournamentIndexedJoin a D)
      (tournamentJoin_indexed_equiv a D) d,
      intPolyPowerSum_walkPoly_tournamentJoin_any _ _ hk1 hkd,
      ih (fun t ↦ a t.castSucc) (fun t ↦ D t.castSucc),
      intPolyPowerSum_walkPoly_tournamentCopies (a (Fin.last m)) (D (Fin.last m)) hk1 hkd,
      Fin.sum_univ_castSucc]

/-- Genuine-carrier counterexample to the literal equality
$\mathrm{Walk}_{\Gamma_1 \oplus \Gamma_2, d} = \mathrm{Walk}_{\Gamma_1, d} \cdot
\mathrm{Walk}_{\Gamma_2, d}$ in Corollary 6.2 (`paper.tex:1192`): at $d = 1$ and
$\Gamma_1 = \Gamma_2 = T_0$, the left-hand side has degree $1$ while the right-hand side has
degree $2$. -/
theorem walkPoly_tournamentJoin_ne_mul_counterexample :
    (almostTransitiveTournament 0).IsTournament ∧
      walkPoly (tournamentJoin (almostTransitiveTournament 0) (almostTransitiveTournament 0)) 1 ≠
        walkPoly (almostTransitiveTournament 0) 1 * walkPoly (almostTransitiveTournament 0) 1 := by
  refine ⟨isTournament_almostTransitiveTournament 0, fun heq ↦ ?_⟩
  have hdeg := congrArg Polynomial.natDegree heq
  rw [natDegree_walkPoly, (monic_walkPoly _ 1).natDegree_mul (monic_walkPoly _ 1),
    natDegree_walkPoly] at hdeg
  omega

end Papers.arxiv_2511_08333
