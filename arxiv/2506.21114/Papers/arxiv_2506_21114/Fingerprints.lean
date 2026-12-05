module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Prunescu, "Polynomial fingerprinting for trees and formulas", arXiv:2506.21114
(EPTCS 427, 2025, pp. 33-43, DOI: 10.4204/EPTCS.427.3), https://arxiv.org/abs/2506.21114.
Original paper copyright (c) 2025 Mihai Prunescu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2506_21114.ElementaryMatrices
public import Papers.arxiv_2506_21114.Trees

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Fingerprints and Homomorphic Modus Ponens / Substitution

This module formalizes Sections 2 and 5 of Mihai Prunescu, *Polynomial fingerprinting for trees
and formulas* (`arXiv:2506.21114`):

1. **Schwartz–Zippel soundness bound** (`schwartzZippel_finiteField`, `matrix_eval_eq_bound`):
   root-fraction bound $\le d / |\mathbb{F}|$ for nonzero polynomials and $2 \times 2$ polynomial
   matrices over finite fields $\mathbb{F}$.
2. **Prefix matrices $[T]_x$ and homomorphic substitution** (`RankedTree.substPrefixMatrix`,
   `RankedTree.fingerprint_substLeaf`, `PropFormula.subst_fingerprint`,
   `PropFormula.evalFingerprint_subst`): main and auxiliary prefix matrix updates for general
   ranked trees (terms and formulas) and propositional formulas.
3. **Homomorphic Modus Ponens** (`PropFormula.modusPonens_fingerprintRat`,
   `PropFormula.modusPonens_fingerprint_field`, `PropFormula.modusPonens_fingerprint_eval`):
   symbolic recovery over $\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$ and evaluated
   recovery over fields and commutative rings.
4. **Worked example & full-fingerprint collision** (`exampleFormula_encodeMatrix`,
   `exampleFormula_substPrefix`, `propFullFingerprintCollision_eq`,
   `not_propFormula_fingerprint_injective`).

## Main declarations

- `Papers.arxiv_2506_21114.schwartzZippel_finiteField`,
  `Papers.arxiv_2506_21114.matrix_eval_eq_bound`.
- `Papers.arxiv_2506_21114.PropFingerprint`,
  `Papers.arxiv_2506_21114.PropFingerprint.modusPonens`,
  `Papers.arxiv_2506_21114.PropFingerprint.substOp`.
- `Papers.arxiv_2506_21114.RankedTree.substLeaf`,
  `Papers.arxiv_2506_21114.RankedTree.substPrefixMatrix`,
  `Papers.arxiv_2506_21114.RankedTree.substPrefixMatrix_mul_node_eq_sum_leafPaths`,
  `Papers.arxiv_2506_21114.RankedTree.fingerprint`,
  `Papers.arxiv_2506_21114.RankedTree.encodeMatrix_substLeaf`,
  `Papers.arxiv_2506_21114.RankedTree.substPrefixMatrix_substLeaf_ne`,
  `Papers.arxiv_2506_21114.RankedTree.substPrefixMatrix_substLeaf_self`,
  `Papers.arxiv_2506_21114.RankedTree.fingerprint_substLeaf`.
- `Papers.arxiv_2506_21114.PropFormula.subst`,
  `Papers.arxiv_2506_21114.PropFormula.substPrefix`,
  `Papers.arxiv_2506_21114.PropFormula.substPrefix_eq_toRankedTree`,
  `Papers.arxiv_2506_21114.PropFormula.fingerprint`,
  `Papers.arxiv_2506_21114.PropFormula.evalFingerprint`,
  `Papers.arxiv_2506_21114.PropFormula.encodeMatrixRat`,
  `Papers.arxiv_2506_21114.PropFormula.substPrefixRat`,
  `Papers.arxiv_2506_21114.PropFormula.fingerprintRat`.
- `Papers.arxiv_2506_21114.PropFormula.modusPonens_encodeMatrixRat`,
  `Papers.arxiv_2506_21114.PropFormula.modusPonens_substPrefixRat`,
  `Papers.arxiv_2506_21114.PropFormula.modusPonens_fingerprintRat`,
  `Papers.arxiv_2506_21114.PropFormula.modusPonens_fingerprint_field`,
  `Papers.arxiv_2506_21114.PropFormula.modusPonens_fingerprint_eval`.
- `Papers.arxiv_2506_21114.PropFormula.subst_encodeMatrix`,
  `Papers.arxiv_2506_21114.PropFormula.subst_substPrefix_ne`,
  `Papers.arxiv_2506_21114.PropFormula.subst_substPrefix_self`,
  `Papers.arxiv_2506_21114.PropFormula.subst_fingerprint`,
  `Papers.arxiv_2506_21114.PropFormula.evalFingerprint_subst`.
- `Papers.arxiv_2506_21114.exampleFormula_encodeMatrix`,
  `Papers.arxiv_2506_21114.exampleFormula_substPrefix`,
  `Papers.arxiv_2506_21114.propFullFingerprintCollision_eq`,
  `Papers.arxiv_2506_21114.not_propFormula_fingerprint_injective`.

## Source correspondence

- `fingerprinting.tex`:
  - Section 2, Theorem 2.1 (lines 134–137): `schwartzZippel_finiteField`, `matrix_eval_eq_bound`.
  - Section 5, Definition 5.1 (`\label{deffingerprint}`, lines 329–343): `PropFingerprint`,
    `PropFormula.substPrefix`, `PropFormula.fingerprint`, `PropFormula.evalFingerprint`,
    `RankedTree.substPrefixMatrix`,
    `RankedTree.substPrefixMatrix_mul_node_eq_sum_leafPaths` (line 334, leaf-path expansion
    $[T]_x A(X_c) = \sum_{c=x} A(X_{i_1}) \cdots A(X_{i_n}) A(X_c)$),
    `RankedTree.fingerprint`.
  - Section 5, Theorem 5.1 (lines 349–358): `PropFormula.modusPonens_encodeMatrixRat`,
    `PropFormula.modusPonens_substPrefixRat`, `PropFormula.modusPonens_fingerprintRat`,
    `PropFormula.modusPonens_fingerprint_field`, `PropFormula.modusPonens_fingerprint_eval`.
  - Section 5, Theorem 5.2 (lines 360–373): `RankedTree.fingerprint_substLeaf`,
    `PropFormula.subst_fingerprint`, `PropFormula.evalFingerprint_subst`.
  - Section 5 worked example (lines 375–386): `exampleFormula_encodeMatrix`,
    `exampleFormula_substPrefix`.
  - Section 4–5 full-fingerprint collision: `propFullFingerprintCollision_eq`,
    `not_propFormula_fingerprint_injective`.

## Formalization Notes

- Extending Theorem 4.1 (Section 4, lines 250–310 of `fingerprinting.tex`, `arXiv:2506.21114`;
  see `README.md#formalization-notes`), the distinct formulas $\Phi_1$ and $\Phi_2$ share
  the exact same full symbolic fingerprint (`propFullFingerprintCollision_eq`), yielding the
  formal non-injectivity theorem
  `Papers.arxiv_2506_21114.not_propFormula_fingerprint_injective`.
-/

@[expose] public section

namespace Papers.arxiv_2506_21114

open Matrix MvPolynomial

/-! ### 1. Schwartz–Zippel Bound Over Finite Fields -/

section SchwartzZippel

/-- **Schwartz–Zippel root bound over finite fields**: For any finite field $\mathbb{F}$ and any
nonzero multivariate polynomial $f \in \mathbb{F}[x_1, \dots, x_n]$ of total degree $d$, the
fraction of roots of $f$ in $\mathbb{F}^n$ satisfies
$$\frac{|\{r \in \mathbb{F}^n : f(r) = 0\}|}{|\mathbb{F}|^n} \le \frac{d}{|\mathbb{F}|}.$$ -/
theorem schwartzZippel_finiteField {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    (Nat.card {r : Fin n → F // MvPolynomial.eval r f = 0} : ℚ≥0) /
        ((Fintype.card F : ℚ≥0) ^ n) ≤
      (f.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hf (Finset.univ : Finset F)
  have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset F)) = Finset.univ := by
    ext r; simp
  rw [hpi] at hsz
  simpa [Finset.card_univ] using hsz

/-- **Matrix identity testing via Schwartz–Zippel**: If two $2 \times 2$ polynomial matrices
$M_1, M_2 \in M_{2 \times 2}(\mathbb{F}[x_1, \dots, x_n])$ are distinct and every entry difference
$M_1(i, j) - M_2(i, j)$ has total degree $\le d$, then the fraction of evaluation points
$r \in \mathbb{F}^n$ on which their evaluations coincide is at most $d / |\mathbb{F}|$. -/
theorem matrix_eval_eq_bound {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {M₁ M₂ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F)}
    (hne : M₁ ≠ M₂) {d : ℕ}
    (hdeg : ∀ i j : Fin 2, (M₁ i j - M₂ i j).totalDegree ≤ d) :
    (Nat.card {r : Fin n → F //
        M₁.map (MvPolynomial.eval r) = M₂.map (MvPolynomial.eval r)} : ℚ≥0) /
        ((Fintype.card F : ℚ≥0) ^ n) ≤
      (d : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  classical
  have hex : ∃ i j : Fin 2, M₁ i j - M₂ i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j m
    have h0 := sub_eq_zero.mp (hall i j)
    rw [h0]
  rcases hex with ⟨i, j, hij⟩
  have hsub :
      Finset.univ.filter (fun r : Fin n → F ↦
          M₁.map (MvPolynomial.eval r) = M₂.map (MvPolynomial.eval r)) ⊆
        Finset.univ.filter (fun r : Fin n → F ↦ MvPolynomial.eval r (M₁ i j - M₂ i j) = 0) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M i j) hr
    simp only [Matrix.map_apply] at h0
    rw [map_sub, sub_eq_zero]
    exact h0
  have hcard :
      (Nat.card {r : Fin n → F //
          M₁.map (MvPolynomial.eval r) = M₂.map (MvPolynomial.eval r)} : ℚ≥0) ≤
        (Nat.card {r : Fin n → F //
          MvPolynomial.eval r (M₁ i j - M₂ i j) = 0} : ℚ≥0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast Finset.card_le_card hsub
  calc
    (Nat.card {r : Fin n → F //
          M₁.map (MvPolynomial.eval r) = M₂.map (MvPolynomial.eval r)} : ℚ≥0) /
        ((Fintype.card F : ℚ≥0) ^ n)
      ≤ (Nat.card {r : Fin n → F //
          MvPolynomial.eval r (M₁ i j - M₂ i j) = 0} : ℚ≥0) /
          ((Fintype.card F : ℚ≥0) ^ n) := by gcongr
    _ ≤ ((M₁ i j - M₂ i j).totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
          schwartzZippel_finiteField hij
    _ ≤ (d : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
          gcongr; exact hdeg i j

end SchwartzZippel

/-! ### 2. Fingerprint Tuples and General Ranked-Tree Substitution -/

/-- Fingerprint tuple $([T], [T]_{x_1}, \dots, [T]_{x_k})$ consisting of a main $2 \times 2$
encoding matrix `mat` together with $k$ auxiliary substitution-prefix matrices `prefixMat` over a
ring `R`. -/
@[ext]
structure PropFingerprint (R : Type*) (k : ℕ) where
  /-- Main matrix encoding $[T]$. -/
  mat : Matrix (Fin 2) (Fin 2) R
  /-- Auxiliary substitution-prefix matrices $[T]_{x_1}, \dots, [T]_{x_k}$. -/
  prefixMat : Fin k → Matrix (Fin 2) (Fin 2) R

/-- Homomorphic Modus Ponens operation `MP(a, b)` on fingerprints over a commutative ring `F`
given connective parameters `aI, aI1, aI2inv : F` (with `aI2inv` representing $i_2^{-1}$). -/
def PropFingerprint.modusPonens {F : Type*} [CommRing F] {k : ℕ}
    (aI aI1 aI2inv : F) (fpPhi fpImp : PropFingerprint F k) : PropFingerprint F k where
  mat := elemMatrixInvOf aI2inv * (fpImp.mat - elemMatrix aI - elemMatrix aI1 * fpPhi.mat)
  prefixMat := fun i ↦
    elemMatrixInvOf aI2inv * (fpImp.prefixMat i - elemMatrix aI1 * fpPhi.prefixMat i)

/-- Homomorphic substitution operation `Subst_i(a, b)` on fingerprints over a commutative ring `F`
given the matrix `aXi` associated with $x_i$-nodes. -/
def PropFingerprint.substOp {F : Type*} [CommRing F] {k : ℕ}
    (i : Fin k) (aXi : Matrix (Fin 2) (Fin 2) F)
    (fpPhi fpPsi : PropFingerprint F k) : PropFingerprint F k where
  mat := fpPhi.mat - fpPhi.prefixMat i * aXi + fpPhi.prefixMat i * fpPsi.mat
  prefixMat := fun j ↦
    if j = i then fpPhi.prefixMat i * fpPsi.prefixMat i
    else fpPhi.prefixMat j + fpPhi.prefixMat i * fpPsi.prefixMat j

section TreeSubstitution

/-- Replace every occurrence of leaf symbol `x` (of arity `0`) in a ranked tree `T` with `U`.
Non-leaf symbols (or arity-0 symbols different from `x`) are preserved. -/
def RankedTree.substLeaf {S : RankedSignature} [DecidableEq S.Sym] :
    RankedTree S → S.Sym → RankedTree S → RankedTree S
  | .node c ch, x, U =>
    if _hc : c = x ∧ S.arity c = 0 then U
    else .node c (fun k ↦ substLeaf (ch k) x U)

/-- Sum of edge-variable path products leading to all leaf occurrences of `x` (with `S.arity x = 0`)
in `T`: $[T]_x$. -/
noncomputable def RankedTree.substPrefixMatrix {S : RankedSignature} [DecidableEq S.Sym]
    {R : Type*} [CommRing R] (x : S.Sym) :
    RankedTree S → Matrix (Fin 2) (Fin 2) (MvPolynomial (EdgeVar S) R)
  | .node c ch =>
    if _hc : c = x ∧ S.arity c = 0 then 1
    else ∑ k : Fin (S.arity c), elemMatrixVar (EdgeVar.child c k) * substPrefixMatrix x (ch k)

/-- Definitional expansion of `RankedTree.substLeaf` at a `node`. -/
lemma RankedTree.substLeaf_node {S : RankedSignature} [DecidableEq S.Sym]
    (x : S.Sym) (U : RankedTree S) (c : S.Sym) (ch : Fin (S.arity c) → RankedTree S) :
    (RankedTree.node c ch).substLeaf x U =
      if c = x ∧ S.arity c = 0 then U else RankedTree.node c (fun k ↦ (ch k).substLeaf x U) :=
  rfl

/-- Definitional expansion of `RankedTree.substPrefixMatrix` at a `node`. -/
lemma RankedTree.substPrefixMatrix_node {S : RankedSignature} [DecidableEq S.Sym]
    {R : Type*} [CommRing R] (x : S.Sym) (c : S.Sym) (ch : Fin (S.arity c) → RankedTree S) :
    (RankedTree.node c ch).substPrefixMatrix (R := R) x =
      if c = x ∧ S.arity c = 0 then 1
      else ∑ k : Fin (S.arity c),
        elemMatrixVar (EdgeVar.child c k) * (ch k).substPrefixMatrix x := rfl

/-- Symbolic fingerprint $F(T) = ([T], [T]_{x_1}, \dots, [T]_{x_k})$ of a ranked tree $T$ (term or
formula) with respect to leaf symbols `xs : Fin k → S.Sym`. -/
noncomputable def RankedTree.fingerprint {S : RankedSignature} [DecidableEq S.Sym]
    {R : Type*} [CommRing R] {k : ℕ} (xs : Fin k → S.Sym) (T : RankedTree S) :
    PropFingerprint (MvPolynomial (EdgeVar S) R) k where
  mat := T.encodeMatrix
  prefixMat := fun i ↦ T.substPrefixMatrix (xs i)

/-- **Homomorphic tree substitution (main matrix)**:
$$[T(x / U)] = [T] - [T]_x \cdot [x] + [T]_x \cdot [U]$$
for any arity-0 leaf symbol `x` (`S.arity x = 0`) and ranked trees `T, U`. -/
theorem RankedTree.encodeMatrix_substLeaf {S : RankedSignature} [DecidableEq S.Sym]
    {R : Type*} [CommRing R] (x : S.Sym) (hx : S.arity x = 0)
    (T U : RankedTree S) :
    (T.substLeaf x U).encodeMatrix (R := R) =
      T.encodeMatrix (R := R) -
        T.substPrefixMatrix (R := R) x *
          (RankedTree.node x (fun k ↦ Fin.elim0 (hx ▸ k))).encodeMatrix (R := R) +
        T.substPrefixMatrix (R := R) x * U.encodeMatrix (R := R) := by
  induction T with
  | node c ch ih =>
    by_cases hc : c = x ∧ S.arity c = 0
    · rcases hc with ⟨rfl, har⟩
      have hleaf : RankedTree.node c ch = RankedTree.node c (fun k ↦ Fin.elim0 (hx ▸ k)) := by
        congr 1; funext k; exact Fin.elim0 (har ▸ k)
      rw [RankedTree.substLeaf_node, RankedTree.substPrefixMatrix_node]
      simp only [har, and_self, ↓reduceIte, hleaf, one_mul, sub_self, zero_add]
    · rw [RankedTree.substLeaf_node, RankedTree.substPrefixMatrix_node]
      simp only [hc, ↓reduceIte, RankedTree.encodeMatrix_def, ih, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
      abel

/-- **Homomorphic tree substitution (prefix matrix for $y \neq x$)**:
$$[T(x / U)]_y = [T]_y + [T]_x [U]_y.$$ -/
theorem RankedTree.substPrefixMatrix_substLeaf_ne {S : RankedSignature} [DecidableEq S.Sym]
    {R : Type*} [CommRing R] {x y : S.Sym} (hne : y ≠ x) (T U : RankedTree S) :
    (T.substLeaf x U).substPrefixMatrix (R := R) y =
      T.substPrefixMatrix (R := R) y +
        T.substPrefixMatrix (R := R) x * U.substPrefixMatrix (R := R) y := by
  induction T with
  | node c ch ih =>
    by_cases hcx : c = x ∧ S.arity c = 0
    · rcases hcx with ⟨rfl, har⟩
      have hne_cy : c ≠ y := Ne.symm hne
      rw [RankedTree.substLeaf_node]
      simp only [har, and_self, ↓reduceIte]
      rw [RankedTree.substPrefixMatrix_node, RankedTree.substPrefixMatrix_node]
      simp only [har, and_self, hne_cy, false_and, ↓reduceIte, one_mul]
      have hsum0 : (∑ k : Fin (S.arity c),
          elemMatrixVar (R := R) (EdgeVar.child c k) * (ch k).substPrefixMatrix y) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (har ▸ k)
      rw [hsum0, zero_add]
    · rw [RankedTree.substLeaf_node]
      simp only [hcx, ↓reduceIte]
      rw [RankedTree.substPrefixMatrix_node, RankedTree.substPrefixMatrix_node,
        RankedTree.substPrefixMatrix_node]
      simp only [hcx, ↓reduceIte]
      by_cases hcy : c = y ∧ S.arity c = 0
      · rcases hcy with ⟨rfl, har⟩
        simp only [har, and_self, ↓reduceIte]
        have hsum0 : (∑ k : Fin (S.arity c),
            elemMatrixVar (R := R) (EdgeVar.child c k) * (ch k).substPrefixMatrix x) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (har ▸ k)
        rw [hsum0, zero_mul, add_zero]
      · simp only [hcy, ↓reduceIte, ih, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
          mul_assoc]

/-- **Homomorphic tree substitution (prefix matrix for the substituted leaf $x$)**:
$$[T(x / U)]_x = [T]_x [U]_x.$$ -/
theorem RankedTree.substPrefixMatrix_substLeaf_self {S : RankedSignature} [DecidableEq S.Sym]
    {R : Type*} [CommRing R] (x : S.Sym) (T U : RankedTree S) :
    (T.substLeaf x U).substPrefixMatrix (R := R) x =
      T.substPrefixMatrix (R := R) x * U.substPrefixMatrix (R := R) x := by
  induction T with
  | node c ch ih =>
    by_cases hcx : c = x ∧ S.arity c = 0
    · rcases hcx with ⟨rfl, har⟩
      rw [RankedTree.substLeaf_node]
      simp only [har, and_self, ↓reduceIte]
      rw [RankedTree.substPrefixMatrix_node]
      simp only [har, and_self, ↓reduceIte, one_mul]
    · rw [RankedTree.substLeaf_node]
      simp only [hcx, ↓reduceIte]
      rw [RankedTree.substPrefixMatrix_node, RankedTree.substPrefixMatrix_node]
      simp only [hcx, ↓reduceIte, ih, Finset.sum_mul, mul_assoc]

/-- **Full symbolic fingerprint substitution for general ranked trees (terms or formulas)**:
for pairwise distinct symbols `xs : Fin k → S.Sym` with `S.arity (xs i) = 0`,
$$F(T(x_i / U)) = \mathrm{Subst}_i(F(T), F(U)).$$ -/
theorem RankedTree.fingerprint_substLeaf {S : RankedSignature} [DecidableEq S.Sym]
    {R : Type*} [CommRing R] {k : ℕ} {xs : Fin k → S.Sym}
    (hxs : Function.Injective xs) (i : Fin k) (hx : S.arity (xs i) = 0)
    (T U : RankedTree S) :
    (T.substLeaf (xs i) U).fingerprint (R := R) xs =
      PropFingerprint.substOp i (elemMatrixVar (EdgeVar.node (xs i)))
        (T.fingerprint xs) (U.fingerprint xs) := by
  ext1
  · simp only [RankedTree.fingerprint, PropFingerprint.substOp]
    rw [RankedTree.encodeMatrix_substLeaf (xs i) hx T U]
    have hleaf : (RankedTree.node (xs i) (fun k ↦ Fin.elim0 (hx ▸ k))).encodeMatrix (R := R) =
        elemMatrixVar (EdgeVar.node (xs i)) := by
      rw [RankedTree.encodeMatrix_def]
      have hsum : (∑ k : Fin (S.arity (xs i)),
          elemMatrixVar (R := R) (EdgeVar.child (xs i) k) *
            (Fin.elim0 (hx ▸ k) : RankedTree S).encodeMatrix) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hx ▸ k)
      rw [hsum, add_zero]
    rw [hleaf]
  · funext j
    by_cases hji : j = i
    · subst hji
      simp [RankedTree.fingerprint, PropFingerprint.substOp,
        RankedTree.substPrefixMatrix_substLeaf_self]
    · have hne : xs j ≠ xs i := fun h ↦ hji (hxs h)
      simp [RankedTree.fingerprint, PropFingerprint.substOp, hji,
        RankedTree.substPrefixMatrix_substLeaf_ne hne]

private lemma list_sum_map_mul_left' {α : Type*} {M : Type*} [NonUnitalNonAssocSemiring M]
    (a : M) (l : List α) (f : α → M) :
    (l.map fun x ↦ a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma sum_univ_eq_list_sum_finRange' {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin n → M) :
    (∑ k : Fin n, f k) = ((List.finRange n).map f).sum := by
  rw [Fin.sum_univ_def]

private lemma list_sum_flatMap' {α M : Type*} [AddCommMonoid M] (l : List α)
    (f : α → List M) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

/-- **Leaf-path expansion of the substitution-prefix matrix**: for any arity-0 symbol `x`
(`S.arity x = 0`) and ranked tree `T`, multiplying `[T]_x` on the right by $A(X)$ equals the sum
of full root-to-leaf path products over all occurrences of `x` in `T`:
$$[T]_x \cdot A(X) = \sum_{\text{leaf } c = x} A(X_{i_1}) \cdots A(X_{i_n}) A(X).$$ -/
theorem RankedTree.substPrefixMatrix_mul_node_eq_sum_leafPaths
    {S : RankedSignature} [DecidableEq S.Sym] {R : Type*} [CommRing R]
    (x : S.Sym) (hx : S.arity x = 0) (T : RankedTree S) :
    T.substPrefixMatrix (R := R) x * elemMatrixVar (EdgeVar.node x) =
      ((T.pathWords.filter fun w ↦ w.getLast? = some (EdgeVar.node x)).map
        (elemMatrixVarProd (R := R))).sum := by
  induction T with
  | node c children ih =>
    by_cases hcx : c = x
    · subst hcx
      have hnil : List.finRange (S.arity c) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun k _ ↦ Fin.elim0 (hx ▸ k)
      rw [RankedTree.substPrefixMatrix_node, RankedTree.pathWords_def, hnil, List.flatMap_nil]
      simp [hx]
    · have hnot : ¬ (c = x ∧ S.arity c = 0) := fun h ↦ hcx h.1
      rw [RankedTree.substPrefixMatrix_node, RankedTree.pathWords_def]
      simp only [hnot, ↓reduceIte, Finset.sum_mul, mul_assoc, ih]
      rw [List.filter_cons_of_neg (by simp [hcx]), List.filter_flatMap,
        sum_univ_eq_list_sum_finRange', List.map_flatMap, list_sum_flatMap']
      congr 1
      apply List.map_congr_left
      intro k _
      rw [List.filter_map, List.map_map]
      have hfilt :
          ((children k).pathWords.filter
              ((fun w : List (EdgeVar S) ↦ w.getLast? = some (EdgeVar.node x)) ∘
                fun w ↦ EdgeVar.child c k :: w)) =
            ((children k).pathWords.filter fun w ↦ w.getLast? = some (EdgeVar.node x)) := by
        apply List.filter_congr
        intro w hw
        have hne_nil : w ≠ [] := fun h ↦ RankedTree.nil_notMem_pathWords (children k) (h ▸ hw)
        cases w with
        | nil => exact absurd rfl hne_nil
        | cons a ws => rfl
      rw [hfilt, ← list_sum_map_mul_left']
      rfl

end TreeSubstitution

/-! ### 3. Propositional Fingerprints, Homomorphic Modus Ponens & Substitution -/

section PropositionalFingerprints

variable {V : Type*}

/-- Syntactic substitution $\varphi(v / \psi)$ replacing every occurrence of propositional
variable `v` in `φ` with `ψ`. -/
def PropFormula.subst [DecidableEq V] :
    PropFormula V → V → PropFormula V → PropFormula V
  | .var w, v, ψ => if w = v then ψ else .var w
  | .neg φ, v, ψ => .neg (subst φ v ψ)
  | .imp φ₁ φ₂, v, ψ => .imp (subst φ₁ v ψ) (subst φ₂ v ψ)

@[simp, grind =] lemma PropFormula.subst_var [DecidableEq V] (v w : V) (ψ : PropFormula V) :
    (PropFormula.var w).subst v ψ = if w = v then ψ else .var w := rfl

@[simp, grind =] lemma PropFormula.subst_neg [DecidableEq V] (v : V) (ψ φ : PropFormula V) :
    φ.neg.subst v ψ = (φ.subst v ψ).neg := rfl

@[simp, grind =] lemma PropFormula.subst_imp [DecidableEq V] (v : V) (ψ φ₁ φ₂ : PropFormula V) :
    (φ₁.imp φ₂).subst v ψ = (φ₁.subst v ψ).imp (φ₂.subst v ψ) := rfl

/-- The substitution-prefix matrix $[\varphi]_x \in M_{2 \times 2}(R[\mathrm{PropEdgeVar}\,V])$
for a propositional formula $\varphi$ and variable $x \in V$, summing the path products from the
root to all occurrences of `x` in `φ`:
- $[x]_x = 1$, $[w]_x = 0$ for $w \neq x$,
- $[\neg \alpha]_x = A(N_1) [\alpha]_x$,
- $[\alpha \to \beta]_x = A(I_1) [\alpha]_x + A(I_2) [\beta]_x$. -/
noncomputable def PropFormula.substPrefix [DecidableEq V] {R : Type*} [CommRing R] (v : V) :
    PropFormula V → Matrix (Fin 2) (Fin 2) (MvPolynomial (PropEdgeVar V) R)
  | .var w => if w = v then 1 else 0
  | .neg φ => elemMatrixVar .negChild * substPrefix v φ
  | .imp φ₁ φ₂ =>
    elemMatrixVar .impLeft * substPrefix v φ₁ + elemMatrixVar .impRight * substPrefix v φ₂

@[simp, grind =] lemma PropFormula.substPrefix_var [DecidableEq V] {R : Type*} [CommRing R]
    (v w : V) :
    (PropFormula.var w).substPrefix (R := R) v = if w = v then 1 else 0 := rfl

@[simp, grind =] lemma PropFormula.substPrefix_neg [DecidableEq V] {R : Type*} [CommRing R]
    (v : V) (φ : PropFormula V) :
    φ.neg.substPrefix (R := R) v = elemMatrixVar .negChild * φ.substPrefix v := rfl

@[simp, grind =] lemma PropFormula.substPrefix_imp [DecidableEq V] {R : Type*} [CommRing R]
    (v : V) (φ₁ φ₂ : PropFormula V) :
    (φ₁.imp φ₂).substPrefix (R := R) v =
      elemMatrixVar .impLeft * φ₁.substPrefix v + elemMatrixVar .impRight * φ₂.substPrefix v := rfl

private lemma map_rename_propEdgeVarEquiv_elemMatrixVar' {R : Type*} [CommRing R]
    (e : EdgeVar (propSignature V)) :
    (elemMatrixVar (R := R) e).map (MvPolynomial.rename (propEdgeVarEquiv V)).toRingHom =
      elemMatrixVar (propEdgeVarEquiv V e) := by
  rw [elemMatrixVar_def, map_elemMatrix]
  simp [elemMatrixVar_def]

/-- `PropFormula.substPrefix` coincides with `RankedTree.substPrefixMatrix` of `φ.toRankedTree`
under `propEdgeVarEquiv`. -/
theorem PropFormula.substPrefix_eq_toRankedTree [DecidableEq V] {R : Type*} [CommRing R]
    (v : V) (φ : PropFormula V) :
    φ.substPrefix (R := R) v =
      (φ.toRankedTree.substPrefixMatrix (R := R) (PropSym.atom v)).map
        (MvPolynomial.rename (propEdgeVarEquiv V)) := by
  let f : MvPolynomial (EdgeVar (propSignature V)) R →+* MvPolynomial (PropEdgeVar V) R :=
    (MvPolynomial.rename (propEdgeVarEquiv V)).toRingHom
  change φ.substPrefix (R := R) v =
    (φ.toRankedTree.substPrefixMatrix (R := R) (PropSym.atom v)).map f
  induction φ with
  | var w =>
    rw [PropFormula.substPrefix_var, PropFormula.toRankedTree_var,
      RankedTree.substPrefixMatrix_node]
    by_cases hwv : w = v
    · subst hwv
      simp only [and_self, ↓reduceIte]
      ext a b; fin_cases a <;> fin_cases b <;> simp
    · have hne_sym : PropSym.atom w ≠ PropSym.atom v := fun h ↦ hwv (PropSym.atom.inj h)
      simp only [hwv, hne_sym, false_and, ↓reduceIte]
      have hsum : (∑ k : Fin ((propSignature V).arity (PropSym.atom w)),
          elemMatrixVar (R := R) (EdgeVar.child (S := propSignature V) (PropSym.atom w) k) *
            (Fin.elim0 k : RankedTree (propSignature V)).substPrefixMatrix (PropSym.atom v)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k
      rw [hsum]
      ext a b; fin_cases a <;> fin_cases b <;> simp
  | neg α ih =>
    rw [PropFormula.substPrefix_neg, PropFormula.toRankedTree_neg,
      RankedTree.substPrefixMatrix_node]
    have hne_sym : (PropSym.neg : PropSym V) ≠ PropSym.atom v := fun h ↦ by cases h
    simp only [hne_sym, false_and, ↓reduceIte]
    have hsum : (∑ k : Fin ((propSignature V).arity PropSym.neg),
        elemMatrixVar (R := R) (EdgeVar.child (S := propSignature V) PropSym.neg k) *
          α.toRankedTree.substPrefixMatrix (PropSym.atom v)) =
        elemMatrixVar (EdgeVar.child (S := propSignature V) PropSym.neg ⟨0, Nat.zero_lt_one⟩) *
          α.toRankedTree.substPrefixMatrix (PropSym.atom v) :=
      Fin.sum_univ_one _
    rw [hsum, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, map_rename_propEdgeVarEquiv_elemMatrixVar',
      propEdgeVarEquiv_child_neg, ← ih]
  | imp α β ihα ihβ =>
    rw [PropFormula.substPrefix_imp, PropFormula.toRankedTree_imp,
      RankedTree.substPrefixMatrix_node]
    have hne_sym : (PropSym.imp : PropSym V) ≠ PropSym.atom v := fun h ↦ by cases h
    simp only [hne_sym, false_and, ↓reduceIte]
    have hsum : (∑ k : Fin ((propSignature V).arity PropSym.imp),
        elemMatrixVar (R := R) (EdgeVar.child (S := propSignature V) PropSym.imp k) *
          ((Fin.cases α.toRankedTree (fun _ : Fin 1 ↦ β.toRankedTree) k :
            RankedTree (propSignature V)).substPrefixMatrix (PropSym.atom v))) =
        elemMatrixVar (EdgeVar.child (S := propSignature V) PropSym.imp (0 : Fin 2)) *
            α.toRankedTree.substPrefixMatrix (PropSym.atom v) +
          elemMatrixVar (EdgeVar.child (S := propSignature V) PropSym.imp (1 : Fin 2)) *
            β.toRankedTree.substPrefixMatrix (PropSym.atom v) :=
      Fin.sum_univ_two _
    rw [hsum, ← RingHom.mapMatrix_apply, map_add, map_mul, map_mul,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, map_rename_propEdgeVarEquiv_elemMatrixVar',
      map_rename_propEdgeVarEquiv_elemMatrixVar', propEdgeVarEquiv_child_imp_zero,
      propEdgeVarEquiv_child_imp_one, ← ihα, ← ihβ]

/-- Symbolic fingerprint $F(\varphi)$ of $\varphi$ with respect to variables `xs : Fin k → V`
over a commutative ring $R$. -/
noncomputable def PropFormula.fingerprint [DecidableEq V] {R : Type*} [CommRing R]
    {k : ℕ} (xs : Fin k → V) (φ : PropFormula V) :
    PropFingerprint (MvPolynomial (PropEdgeVar V) R) k where
  mat := φ.encodeMatrix
  prefixMat := fun i ↦ φ.substPrefix (xs i)

/-- Evaluated fingerprint $V_r(\varphi)$ obtained by evaluating the polynomial entries of
$F(\varphi)$ at an assignment `r : PropEdgeVar V → F`. -/
noncomputable def PropFormula.evalFingerprint [DecidableEq V] {R F : Type*} [CommRing R]
    [CommRing F] (f : R →+* F) (r : PropEdgeVar V → F) {k : ℕ} (xs : Fin k → V)
    (φ : PropFormula V) : PropFingerprint F k where
  mat := φ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r)
  prefixMat := fun i ↦ (φ.substPrefix (R := R) (xs i)).map (MvPolynomial.eval₂ f r)

@[simp, grind =] lemma PropFormula.evalFingerprint_mat [DecidableEq V] {R F : Type*}
    [CommRing R] [CommRing F] (f : R →+* F) (r : PropEdgeVar V → F) {k : ℕ}
    (xs : Fin k → V) (φ : PropFormula V) :
    (φ.evalFingerprint (R := R) f r xs).mat =
      φ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) := rfl

@[simp, grind =] lemma PropFormula.evalFingerprint_prefixMat [DecidableEq V] {R F : Type*}
    [CommRing R] [CommRing F] (f : R →+* F) (r : PropEdgeVar V → F) {k : ℕ}
    (xs : Fin k → V) (φ : PropFormula V) (i : Fin k) :
    (φ.evalFingerprint (R := R) f r xs).prefixMat i =
      (φ.substPrefix (R := R) (xs i)).map (MvPolynomial.eval₂ f r) := rfl

/-- Canonical image of `φ.encodeMatrix` in $2 \times 2$ matrices over the rational function field
$\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$. -/
noncomputable def PropFormula.encodeMatrixRat {R : Type*} [CommRing R] (φ : PropFormula V) :
    Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (PropEdgeVar V) R)) :=
  φ.encodeMatrix (R := R).map
    (algebraMap (MvPolynomial (PropEdgeVar V) R) (FractionRing (MvPolynomial (PropEdgeVar V) R)))

/-- Canonical image of `φ.substPrefix v` in $2 \times 2$ matrices over the rational function field
$\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$. -/
noncomputable def PropFormula.substPrefixRat [DecidableEq V] {R : Type*} [CommRing R]
    (v : V) (φ : PropFormula V) :
    Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (PropEdgeVar V) R)) :=
  (φ.substPrefix (R := R) v).map
    (algebraMap (MvPolynomial (PropEdgeVar V) R) (FractionRing (MvPolynomial (PropEdgeVar V) R)))

/-- Symbolic fingerprint of `φ` viewed over the rational function field
$\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$, where $A(I_2)^{-1}$ exists canonically. -/
noncomputable def PropFormula.fingerprintRat [DecidableEq V] {R : Type*} [CommRing R]
    {k : ℕ} (xs : Fin k → V) (φ : PropFormula V) :
    PropFingerprint (FractionRing (MvPolynomial (PropEdgeVar V) R)) k where
  mat := φ.encodeMatrixRat
  prefixMat := fun i ↦ φ.substPrefixRat (xs i)

/-- `eval₂` maps `elemMatrixVar e` entrywise to `elemMatrix (r e)`. -/
lemma map_eval₂_elemMatrixVar {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (r : PropEdgeVar V → F) (e : PropEdgeVar V) :
    (elemMatrixVar (R := R) e).map (MvPolynomial.eval₂ f r) = elemMatrix (r e) := by
  change (elemMatrix (MvPolynomial.X e : MvPolynomial (PropEdgeVar V) R)).map
    (MvPolynomial.eval₂Hom f r) = elemMatrix (r e)
  rw [map_elemMatrix]
  simp

/-- `eval₂` commutes entrywise with matrix addition. -/
lemma map_eval₂_add {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (r : PropEdgeVar V → F)
    (A B : Matrix (Fin 2) (Fin 2) (MvPolynomial (PropEdgeVar V) R)) :
    (A + B).map (MvPolynomial.eval₂ f r) =
      A.map (MvPolynomial.eval₂ f r) + B.map (MvPolynomial.eval₂ f r) := by
  ext i j
  simp

/-- `eval₂` commutes entrywise with matrix subtraction. -/
lemma map_eval₂_sub {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (r : PropEdgeVar V → F)
    (A B : Matrix (Fin 2) (Fin 2) (MvPolynomial (PropEdgeVar V) R)) :
    (A - B).map (MvPolynomial.eval₂ f r) =
      A.map (MvPolynomial.eval₂ f r) - B.map (MvPolynomial.eval₂ f r) := by
  ext i j
  simp

/-- `eval₂` commutes with $2 \times 2$ matrix multiplication. -/
lemma map_eval₂_mul {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (r : PropEdgeVar V → F)
    (A B : Matrix (Fin 2) (Fin 2) (MvPolynomial (PropEdgeVar V) R)) :
    (A * B).map (MvPolynomial.eval₂ f r) =
      A.map (MvPolynomial.eval₂ f r) * B.map (MvPolynomial.eval₂ f r) := by
  change RingHom.mapMatrix (MvPolynomial.eval₂Hom f r) (A * B) =
    RingHom.mapMatrix (MvPolynomial.eval₂Hom f r) A *
      RingHom.mapMatrix (MvPolynomial.eval₂Hom f r) B
  exact map_mul (RingHom.mapMatrix (MvPolynomial.eval₂Hom f r)) A B

/-- **Homomorphic Modus Ponens (main matrix, general ring evaluation)**:
under any ring evaluation where `aI2inv * r .impRight = 1`, $[\psi]$ is recovered from $[\varphi]$
and $[\varphi \to \psi]$ by
$$[\psi] = A(I_2)^{-1} \bigl([\varphi \to \psi] - A(I) - A(I_1)[\varphi]\bigr).$$ -/
theorem PropFormula.modusPonens_encodeMatrix_eval {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (r : PropEdgeVar V → F) {aI2inv : F}
    (hinv : aI2inv * r .impRight = 1) (φ ψ : PropFormula V) :
    ψ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) =
      elemMatrixInvOf aI2inv *
        ((φ.imp ψ).encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) -
          elemMatrix (r .impNode) -
          elemMatrix (r .impLeft) * φ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r)) := by
  have h1 :
      (φ.imp ψ).encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) =
        elemMatrix (r .impNode) +
          elemMatrix (r .impLeft) * φ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) +
          elemMatrix (r .impRight) * ψ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) := by
    rw [PropFormula.encodeMatrix_imp, map_eval₂_add, map_eval₂_add,
      map_eval₂_mul, map_eval₂_mul, map_eval₂_elemMatrixVar, map_eval₂_elemMatrixVar,
      map_eval₂_elemMatrixVar]
  rw [h1]
  have hdiff :
      elemMatrix (r .impNode) +
          elemMatrix (r .impLeft) * φ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) +
          elemMatrix (r .impRight) * ψ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) -
          elemMatrix (r .impNode) -
          elemMatrix (r .impLeft) * φ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) =
        elemMatrix (r .impRight) * ψ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) := by
    noncomm_ring
  rw [hdiff, ← Matrix.mul_assoc, elemMatrixInvOf_mul_elemMatrix hinv, Matrix.one_mul]

/-- **Homomorphic Modus Ponens (substitution-prefix entries, general ring evaluation)**:
$$[\psi]_{x_i} = A(I_2)^{-1} \bigl([\varphi \to \psi]_{x_i} - A(I_1)[\varphi]_{x_i}\bigr).$$ -/
theorem PropFormula.modusPonens_substPrefix_eval [DecidableEq V] {R F : Type*} [CommRing R]
    [CommRing F] (f : R →+* F) (r : PropEdgeVar V → F) {aI2inv : F}
    (hinv : aI2inv * r .impRight = 1) (x : V) (φ ψ : PropFormula V) :
    (ψ.substPrefix (R := R) x).map (MvPolynomial.eval₂ f r) =
      elemMatrixInvOf aI2inv *
        (((φ.imp ψ).substPrefix (R := R) x).map (MvPolynomial.eval₂ f r) -
          elemMatrix (r .impLeft) * (φ.substPrefix (R := R) x).map (MvPolynomial.eval₂ f r)) := by
  have h1 :
      ((φ.imp ψ).substPrefix (R := R) x).map (MvPolynomial.eval₂ f r) =
        elemMatrix (r .impLeft) * (φ.substPrefix (R := R) x).map (MvPolynomial.eval₂ f r) +
          elemMatrix (r .impRight) * (ψ.substPrefix (R := R) x).map (MvPolynomial.eval₂ f r) := by
    rw [PropFormula.substPrefix_imp, map_eval₂_add, map_eval₂_mul, map_eval₂_mul,
      map_eval₂_elemMatrixVar, map_eval₂_elemMatrixVar]
  rw [h1, add_sub_cancel_left, ← Matrix.mul_assoc, elemMatrixInvOf_mul_elemMatrix hinv,
    Matrix.one_mul]

/-- **Full fingerprint Modus Ponens (general ring evaluation)**:
over any ring evaluation with $a_{I_2}^{-1} r(I_2) = 1$,
$$V_r(\psi) = \mathrm{MP}(V_r(\varphi), V_r(\varphi \to \psi)).$$ -/
theorem PropFormula.modusPonens_fingerprint_eval [DecidableEq V] {R F : Type*} [CommRing R]
    [CommRing F] (f : R →+* F) (r : PropEdgeVar V → F) {aI2inv : F}
    (hinv : aI2inv * r .impRight = 1) {k : ℕ} (xs : Fin k → V) (φ ψ : PropFormula V) :
    ψ.evalFingerprint (R := R) f r xs =
      PropFingerprint.modusPonens (r .impNode) (r .impLeft) aI2inv
        (φ.evalFingerprint (R := R) f r xs) ((φ.imp ψ).evalFingerprint (R := R) f r xs) := by
  ext1
  · exact PropFormula.modusPonens_encodeMatrix_eval f r hinv φ ψ
  · funext i
    exact PropFormula.modusPonens_substPrefix_eval f r hinv (xs i) φ ψ

/-- **Homomorphic Modus Ponens over a field (main matrix)** using the canonical matrix inverse
`(elemMatrix (r .impRight))⁻¹`: whenever $r(I_2) \ne 0$,
$$[\psi]_r = A(r(I_2))^{-1} \bigl([\varphi \to \psi]_r - A(r(I)) - A(r(I_1))[\varphi]_r\bigr).$$ -/
theorem PropFormula.modusPonens_encodeMatrix_field {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (r : PropEdgeVar V → F) (hr : r .impRight ≠ 0) (φ ψ : PropFormula V) :
    ψ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) =
      (elemMatrix (r .impRight))⁻¹ *
        ((φ.imp ψ).encodeMatrix (R := R).map (MvPolynomial.eval₂ f r) -
          elemMatrix (r .impNode) -
          elemMatrix (r .impLeft) * φ.encodeMatrix (R := R).map (MvPolynomial.eval₂ f r)) := by
  rw [inv_elemMatrix hr, elemMatrixInv_def]
  exact PropFormula.modusPonens_encodeMatrix_eval f r (inv_mul_cancel₀ hr) φ ψ

/-- **Homomorphic Modus Ponens over a field (substitution-prefix entries)** using the canonical
matrix inverse `(elemMatrix (r .impRight))⁻¹` whenever $r(I_2) \ne 0$. -/
theorem PropFormula.modusPonens_substPrefix_field [DecidableEq V] {R F : Type*} [CommRing R]
    [Field F] (f : R →+* F) (r : PropEdgeVar V → F) (hr : r .impRight ≠ 0)
    (x : V) (φ ψ : PropFormula V) :
    (ψ.substPrefix (R := R) x).map (MvPolynomial.eval₂ f r) =
      (elemMatrix (r .impRight))⁻¹ *
        (((φ.imp ψ).substPrefix (R := R) x).map (MvPolynomial.eval₂ f r) -
          elemMatrix (r .impLeft) * (φ.substPrefix (R := R) x).map (MvPolynomial.eval₂ f r)) := by
  rw [inv_elemMatrix hr, elemMatrixInv_def]
  exact PropFormula.modusPonens_substPrefix_eval f r (inv_mul_cancel₀ hr) x φ ψ

/-- **Full fingerprint Modus Ponens over a field** whenever $r(I_2) \ne 0$. -/
theorem PropFormula.modusPonens_fingerprint_field [DecidableEq V] {R F : Type*} [CommRing R]
    [Field F] (f : R →+* F) (r : PropEdgeVar V → F) (hr : r .impRight ≠ 0)
    {k : ℕ} (xs : Fin k → V) (φ ψ : PropFormula V) :
    ψ.evalFingerprint (R := R) f r xs =
      PropFingerprint.modusPonens (r .impNode) (r .impLeft) (r .impRight)⁻¹
        (φ.evalFingerprint (R := R) f r xs) ((φ.imp ψ).evalFingerprint (R := R) f r xs) :=
  PropFormula.modusPonens_fingerprint_eval f r (inv_mul_cancel₀ hr) xs φ ψ

private lemma algebraMap_X_impRight_ne_zero {R : Type*} [CommRing R] [IsDomain R] :
    (algebraMap (MvPolynomial (PropEdgeVar V) R)
        (FractionRing (MvPolynomial (PropEdgeVar V) R))
        (MvPolynomial.X (PropEdgeVar.impRight (V := V))) :
        FractionRing (MvPolynomial (PropEdgeVar V) R)) ≠
      (0 : FractionRing (MvPolynomial (PropEdgeVar V) R)) := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (PropEdgeVar V) R)
    (FractionRing (MvPolynomial (PropEdgeVar V) R))
  have hx0 : (MvPolynomial.X (PropEdgeVar.impRight (V := V)) :
      MvPolynomial (PropEdgeVar V) R) = 0 :=
    hinj (h.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero PropEdgeVar.impRight hx0

private lemma inv_elemMatrix_rat_eq_invOf {R : Type*} [CommRing R] [IsDomain R] :
    (elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
        (FractionRing (MvPolynomial (PropEdgeVar V) R))
        (MvPolynomial.X (PropEdgeVar.impRight (V := V)))))⁻¹ =
      elemMatrixInvOf ((algebraMap (MvPolynomial (PropEdgeVar V) R)
        (FractionRing (MvPolynomial (PropEdgeVar V) R))
        (MvPolynomial.X (PropEdgeVar.impRight (V := V))))⁻¹) := by
  let r : FractionRing (MvPolynomial (PropEdgeVar V) R) :=
    algebraMap (MvPolynomial (PropEdgeVar V) R)
      (FractionRing (MvPolynomial (PropEdgeVar V) R))
      (MvPolynomial.X (PropEdgeVar.impRight (V := V)))
  have hr : r ≠ (0 : FractionRing (MvPolynomial (PropEdgeVar V) R)) :=
    algebraMap_X_impRight_ne_zero (V := V) (R := R)
  change (elemMatrix r)⁻¹ = elemMatrixInvOf r⁻¹
  rw [inv_elemMatrix (K := FractionRing (MvPolynomial (PropEdgeVar V) R)) hr, elemMatrixInv_def]

private lemma inv_elemMatrix_rat_mul {R : Type*} [CommRing R] [IsDomain R] :
    (elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
        (FractionRing (MvPolynomial (PropEdgeVar V) R))
        (MvPolynomial.X (PropEdgeVar.impRight (V := V)))))⁻¹ *
      elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
        (FractionRing (MvPolynomial (PropEdgeVar V) R))
        (MvPolynomial.X (PropEdgeVar.impRight (V := V)))) = 1 := by
  let r : FractionRing (MvPolynomial (PropEdgeVar V) R) :=
    algebraMap (MvPolynomial (PropEdgeVar V) R)
      (FractionRing (MvPolynomial (PropEdgeVar V) R))
      (MvPolynomial.X (PropEdgeVar.impRight (V := V)))
  have hr : r ≠ (0 : FractionRing (MvPolynomial (PropEdgeVar V) R)) :=
    algebraMap_X_impRight_ne_zero (V := V) (R := R)
  change (elemMatrix r)⁻¹ * elemMatrix r = 1
  rw [inv_elemMatrix (K := FractionRing (MvPolynomial (PropEdgeVar V) R)) hr,
    elemMatrixInv_mul_elemMatrix (K := FractionRing (MvPolynomial (PropEdgeVar V) R)) hr]

/-- **Symbolic Homomorphic Modus Ponens (main matrix)** over the rational function field
$\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$ for any integral domain $R$ (including
$R = \mathbb{Z}$), using the genuine matrix inverse `⁻¹`:
$$[\psi] = A(I_2)^{-1}\bigl([\varphi \to \psi] - A(I) - A(I_1)[\varphi]\bigr).$$ -/
theorem PropFormula.modusPonens_encodeMatrixRat {R : Type*} [CommRing R] [IsDomain R]
    (φ ψ : PropFormula V) :
    ψ.encodeMatrixRat (R := R) =
      (elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
          (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impRight)))⁻¹ *
        ((φ.imp ψ).encodeMatrixRat (R := R) -
          elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
            (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impNode)) -
          elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
            (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impLeft)) *
            φ.encodeMatrixRat (R := R)) := by
  let g := algebraMap (MvPolynomial (PropEdgeVar V) R)
    (FractionRing (MvPolynomial (PropEdgeVar V) R))
  have himp : (φ.imp ψ).encodeMatrixRat (R := R) =
      elemMatrix (g (MvPolynomial.X .impNode)) +
        elemMatrix (g (MvPolynomial.X .impLeft)) * φ.encodeMatrixRat (R := R) +
        elemMatrix (g (MvPolynomial.X .impRight)) * ψ.encodeMatrixRat (R := R) := by
    simp only [PropFormula.encodeMatrixRat, PropFormula.encodeMatrix_imp]
    rw [← RingHom.mapMatrix_apply, map_add, map_add, map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply, elemMatrixVar_def, map_elemMatrix, g]
  have hdiff :
      (φ.imp ψ).encodeMatrixRat (R := R) -
          elemMatrix (g (MvPolynomial.X .impNode)) -
          elemMatrix (g (MvPolynomial.X .impLeft)) * φ.encodeMatrixRat (R := R) =
        elemMatrix (g (MvPolynomial.X .impRight)) * ψ.encodeMatrixRat (R := R) := by
    rw [himp]
    noncomm_ring
  change ψ.encodeMatrixRat (R := R) =
    (elemMatrix (g (MvPolynomial.X .impRight)))⁻¹ *
      ((φ.imp ψ).encodeMatrixRat (R := R) -
        elemMatrix (g (MvPolynomial.X .impNode)) -
        elemMatrix (g (MvPolynomial.X .impLeft)) * φ.encodeMatrixRat (R := R))
  rw [hdiff, ← Matrix.mul_assoc, inv_elemMatrix_rat_mul (V := V) (R := R), Matrix.one_mul]

/-- **Symbolic Homomorphic Modus Ponens (substitution-prefix entries)** over the rational function
field $\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$ for any integral domain $R$:
$$[\psi]_{x_i} = A(I_2)^{-1}\bigl([\varphi \to \psi]_{x_i} - A(I_1)[\varphi]_{x_i}\bigr).$$ -/
theorem PropFormula.modusPonens_substPrefixRat [DecidableEq V] {R : Type*} [CommRing R]
    [IsDomain R] (x : V) (φ ψ : PropFormula V) :
    ψ.substPrefixRat (R := R) x =
      (elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
          (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impRight)))⁻¹ *
        ((φ.imp ψ).substPrefixRat (R := R) x -
          elemMatrix (algebraMap (MvPolynomial (PropEdgeVar V) R)
            (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impLeft)) *
            φ.substPrefixRat (R := R) x) := by
  let g := algebraMap (MvPolynomial (PropEdgeVar V) R)
    (FractionRing (MvPolynomial (PropEdgeVar V) R))
  have himp : (φ.imp ψ).substPrefixRat (R := R) x =
      elemMatrix (g (MvPolynomial.X .impLeft)) * φ.substPrefixRat (R := R) x +
        elemMatrix (g (MvPolynomial.X .impRight)) * ψ.substPrefixRat (R := R) x := by
    simp only [PropFormula.substPrefixRat, PropFormula.substPrefix_imp]
    rw [← RingHom.mapMatrix_apply, map_add, map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply, elemMatrixVar_def, map_elemMatrix, g]
  change ψ.substPrefixRat (R := R) x =
    (elemMatrix (g (MvPolynomial.X .impRight)))⁻¹ *
      ((φ.imp ψ).substPrefixRat (R := R) x -
        elemMatrix (g (MvPolynomial.X .impLeft)) * φ.substPrefixRat (R := R) x)
  rw [himp, add_sub_cancel_left, ← Matrix.mul_assoc,
    inv_elemMatrix_rat_mul (V := V) (R := R), Matrix.one_mul]

/-- **Symbolic Full Fingerprint Modus Ponens** over the rational function field
$\mathrm{FractionRing}(R[\mathrm{PropEdgeVar}\,V])$ for any integral domain $R$ (including
$R = \mathbb{Z}$):
$$F(\psi) = \mathrm{MP}(F(\varphi), F(\varphi \to \psi)).$$ -/
theorem PropFormula.modusPonens_fingerprintRat [DecidableEq V] {R : Type*} [CommRing R]
    [IsDomain R] {k : ℕ} (xs : Fin k → V) (φ ψ : PropFormula V) :
    ψ.fingerprintRat (R := R) xs =
      PropFingerprint.modusPonens
        (algebraMap (MvPolynomial (PropEdgeVar V) R)
          (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impNode))
        (algebraMap (MvPolynomial (PropEdgeVar V) R)
          (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impLeft))
        (algebraMap (MvPolynomial (PropEdgeVar V) R)
          (FractionRing (MvPolynomial (PropEdgeVar V) R)) (MvPolynomial.X .impRight))⁻¹
        (φ.fingerprintRat (R := R) xs) ((φ.imp ψ).fingerprintRat (R := R) xs) := by
  ext1
  · simp only [PropFormula.fingerprintRat, PropFingerprint.modusPonens]
    rw [← inv_elemMatrix_rat_eq_invOf (V := V) (R := R)]
    exact PropFormula.modusPonens_encodeMatrixRat φ ψ
  · funext i
    simp only [PropFormula.fingerprintRat, PropFingerprint.modusPonens]
    rw [← inv_elemMatrix_rat_eq_invOf (V := V) (R := R)]
    exact PropFormula.modusPonens_substPrefixRat (xs i) φ ψ

/-- **Homomorphic substitution (main matrix)** for propositional formulas:
$$[\varphi(x_i / \psi)] = [\varphi] - [\varphi]_{x_i} \cdot A(X_i) + [\varphi]_{x_i} \cdot [\psi]$$
in $M_{2 \times 2}(R[\mathrm{PropEdgeVar}\,V])$. -/
theorem PropFormula.subst_encodeMatrix [DecidableEq V] {R : Type*} [CommRing R]
    (v : V) (φ ψ : PropFormula V) :
    (φ.subst v ψ).encodeMatrix (R := R) =
      φ.encodeMatrix (R := R) - φ.substPrefix v * elemMatrixVar (.atomVar v) +
        φ.substPrefix v * ψ.encodeMatrix (R := R) := by
  induction φ with
  | var w =>
    by_cases hwv : w = v
    · subst hwv
      simp
    · simp [hwv]
  | neg α ih =>
    rw [PropFormula.subst_neg, PropFormula.encodeMatrix_neg, PropFormula.substPrefix_neg,
      PropFormula.encodeMatrix_neg, ih]
    noncomm_ring
  | imp α β ihα ihβ =>
    rw [PropFormula.subst_imp, PropFormula.encodeMatrix_imp, PropFormula.substPrefix_imp,
      PropFormula.encodeMatrix_imp, ihα, ihβ]
    noncomm_ring

/-- **Homomorphic substitution (prefix matrix for $x_j \neq x_i$)**:
$$[\varphi(x_i / \psi)]_{x_j} = [\varphi]_{x_j} + [\varphi]_{x_i} [\psi]_{x_j}.$$ -/
theorem PropFormula.subst_substPrefix_ne [DecidableEq V] {R : Type*} [CommRing R]
    {x y : V} (hne : y ≠ x) (φ ψ : PropFormula V) :
    (φ.subst x ψ).substPrefix (R := R) y =
      φ.substPrefix y + φ.substPrefix x * ψ.substPrefix y := by
  induction φ with
  | var w =>
    by_cases hwx : w = x
    · subst hwx
      simp [Ne.symm hne]
    · simp [hwx]
  | neg α ih =>
    rw [PropFormula.subst_neg, PropFormula.substPrefix_neg, PropFormula.substPrefix_neg,
      PropFormula.substPrefix_neg, ih]
    noncomm_ring
  | imp α β ihα ihβ =>
    rw [PropFormula.subst_imp, PropFormula.substPrefix_imp, PropFormula.substPrefix_imp,
      PropFormula.substPrefix_imp, ihα, ihβ]
    noncomm_ring

/-- **Homomorphic substitution (prefix matrix for the substituted variable $x_i$)**:
$$[\varphi(x_i / \psi)]_{x_i} = [\varphi]_{x_i} [\psi]_{x_i}.$$ -/
theorem PropFormula.subst_substPrefix_self [DecidableEq V] {R : Type*} [CommRing R]
    (x : V) (φ ψ : PropFormula V) :
    (φ.subst x ψ).substPrefix (R := R) x = φ.substPrefix x * ψ.substPrefix x := by
  induction φ with
  | var w =>
    by_cases hwx : w = x
    · subst hwx
      simp
    · simp [hwx]
  | neg α ih =>
    rw [PropFormula.subst_neg, PropFormula.substPrefix_neg, PropFormula.substPrefix_neg, ih]
    noncomm_ring
  | imp α β ihα ihβ =>
    rw [PropFormula.subst_imp, PropFormula.substPrefix_imp, PropFormula.substPrefix_imp,
      ihα, ihβ]
    noncomm_ring

/-- **Full symbolic fingerprint substitution** for pairwise distinct tracked variables
`xs : Fin k → V` (`Function.Injective xs`):
$$F(\varphi(x_i / \psi)) = \mathrm{Subst}_i(F(\varphi), F(\psi)).$$ -/
theorem PropFormula.subst_fingerprint [DecidableEq V] {R : Type*} [CommRing R]
    {k : ℕ} {xs : Fin k → V} (hxs : Function.Injective xs) (i : Fin k)
    (φ ψ : PropFormula V) :
    (φ.subst (xs i) ψ).fingerprint (R := R) xs =
      PropFingerprint.substOp i (elemMatrixVar (.atomVar (xs i)))
        (φ.fingerprint xs) (ψ.fingerprint xs) := by
  ext1
  · exact PropFormula.subst_encodeMatrix (xs i) φ ψ
  · funext j
    by_cases hji : j = i
    · subst hji
      simp [PropFormula.fingerprint, PropFingerprint.substOp, PropFormula.subst_substPrefix_self]
    · have hne : xs j ≠ xs i := fun h ↦ hji (hxs h)
      simp [PropFormula.fingerprint, PropFingerprint.substOp, hji,
        PropFormula.subst_substPrefix_ne hne]

/-- **Evaluated fingerprint substitution**: substitution commutes with polynomial evaluation in any
target commutative ring `F`, so
$$V_r(\varphi(x_i / \psi)) = \mathrm{Subst}_i(V_r(\varphi), V_r(\psi)).$$ -/
theorem PropFormula.evalFingerprint_subst [DecidableEq V] {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (r : PropEdgeVar V → F) {k : ℕ} {xs : Fin k → V}
    (hxs : Function.Injective xs) (i : Fin k) (φ ψ : PropFormula V) :
    (φ.subst (xs i) ψ).evalFingerprint (R := R) f r xs =
      PropFingerprint.substOp i (elemMatrix (r (.atomVar (xs i))))
        (φ.evalFingerprint (R := R) f r xs) (ψ.evalFingerprint (R := R) f r xs) := by
  ext1
  · simp only [PropFormula.evalFingerprint, PropFingerprint.substOp,
      PropFormula.subst_encodeMatrix, map_eval₂_add, map_eval₂_sub, map_eval₂_mul,
      map_eval₂_elemMatrixVar]
  · funext j
    by_cases hji : j = i
    · subst hji
      simp only [PropFormula.evalFingerprint, PropFingerprint.substOp, ↓reduceIte,
        PropFormula.subst_substPrefix_self, map_eval₂_mul]
    · have hne : xs j ≠ xs i := fun h ↦ hji (hxs h)
      simp only [PropFormula.evalFingerprint, PropFingerprint.substOp, hji, ↓reduceIte,
        PropFormula.subst_substPrefix_ne hne, map_eval₂_add, map_eval₂_mul]

/-! ### 4. Worked Example of a Fingerprint -/

/-- Worked example formula $\varphi = (x \to y) \to (x \to z)$ over `{x, y, z}`. -/
def exampleFormula : PropFormula PropVar3 :=
  PropFormula.imp (PropFormula.imp (.var .x) (.var .y))
    (PropFormula.imp (.var .x) (.var .z))

/-- Expanded polynomial matrix $[\varphi]$ for `exampleFormula = (x → y) → (x → z)`. -/
theorem exampleFormula_encodeMatrix {R : Type*} [CommRing R] :
    exampleFormula.encodeMatrix (R := R) =
      elemMatrixVar .impNode +
        elemMatrixVar .impLeft * elemMatrixVar .impNode +
        elemMatrixVar .impLeft ^ 2 * elemMatrixVar (.atomVar .x) +
        elemMatrixVar .impLeft * elemMatrixVar .impRight * elemMatrixVar (.atomVar .y) +
        elemMatrixVar .impRight * elemMatrixVar .impNode +
        elemMatrixVar .impRight * elemMatrixVar .impLeft * elemMatrixVar (.atomVar .x) +
        elemMatrixVar .impRight ^ 2 * elemMatrixVar (.atomVar .z) := by
  simp only [exampleFormula, PropFormula.encodeMatrix_imp, PropFormula.encodeMatrix_var, sq]
  noncomm_ring

/-- Auxiliary substitution-prefix matrices $[\varphi]_x$, $[\varphi]_y$, $[\varphi]_z$ for
`exampleFormula = (x → y) → (x → z)`. -/
theorem exampleFormula_substPrefix {R : Type*} [CommRing R] :
    exampleFormula.substPrefix (R := R) .x =
      elemMatrixVar .impLeft ^ 2 + elemMatrixVar .impRight * elemMatrixVar .impLeft ∧
    exampleFormula.substPrefix (R := R) .y =
      elemMatrixVar .impLeft * elemMatrixVar .impRight ∧
    exampleFormula.substPrefix (R := R) .z = elemMatrixVar .impRight ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [exampleFormula, PropFormula.substPrefix_imp, PropFormula.substPrefix_var,
        sq, reduceCtorEq, ↓reduceIte]
      noncomm_ring

/-- First formula $\Phi_1 = ((x \to y) \to (x \to y)) \to ((y \to x) \to (x \to y))$. -/
def propFullFingerprintCollision₁ : PropFormula PropVar3 :=
  let txy := PropFormula.imp (.var .x) (.var .y)
  PropFormula.imp (PropFormula.imp txy txy) (PropFormula.imp (.imp (.var .y) (.var .x)) txy)

/-- Second formula $\Phi_2 = ((x \to y) \to (y \to x)) \to ((x \to y) \to (x \to y))$. -/
def propFullFingerprintCollision₂ : PropFormula PropVar3 :=
  let txy := PropFormula.imp (.var .x) (.var .y)
  PropFormula.imp (PropFormula.imp txy (.imp (.var .y) (.var .x))) (PropFormula.imp txy txy)

/-- $\Phi_1$ and $\Phi_2$ are syntactically distinct propositional formulas. -/
theorem propFullFingerprintCollision_ne :
    propFullFingerprintCollision₁ ≠ propFullFingerprintCollision₂ := by
  intro h
  cases (PropFormula.imp.inj (PropFormula.imp.inj (PropFormula.imp.inj h).1).2).1

/-- Over any commutative ring `R`, `propFullFingerprintCollision₁` and
`propFullFingerprintCollision₂` have identical full symbolic fingerprints $F(\Phi_1) = F(\Phi_2)$
for any tracked variable tuple `xs`. -/
theorem propFullFingerprintCollision_eq {R : Type*} [CommRing R] {k : ℕ}
    (xs : Fin k → PropVar3) :
    propFullFingerprintCollision₁.fingerprint (R := R) xs =
      propFullFingerprintCollision₂.fingerprint (R := R) xs := by
  let txy : PropFormula PropVar3 := PropFormula.imp (.var .x) (.var .y)
  let tyx : PropFormula PropVar3 := PropFormula.imp (.var .y) (.var .x)
  have hmat11 : txy.encodeMatrix (R := R) 1 1 = tyx.encodeMatrix (R := R) 1 1 := by
    simp [txy, tyx, Matrix.mul_apply, Fin.sum_univ_two]
  have hmat10_1 : txy.encodeMatrix (R := R) 1 0 = 0 := by
    simp [txy, Matrix.mul_apply, Fin.sum_univ_two]
  have hmat10_2 : tyx.encodeMatrix (R := R) 1 0 = 0 := by
    simp [tyx, Matrix.mul_apply, Fin.sum_univ_two]
  have hcomm_mat :
      (elemMatrixVar (R := R) (PropEdgeVar.impLeft (V := PropVar3)) * elemMatrixVar .impRight -
        elemMatrixVar .impRight * elemMatrixVar .impLeft) *
        (txy.encodeMatrix (R := R) - tyx.encodeMatrix (R := R)) = 0 := by
    rw [elemMatrixVar_def, elemMatrixVar_def, commutator_elemMatrix_mul]
    ext a b; fin_cases a <;> fin_cases b <;> simp [hmat11, hmat10_1, hmat10_2]
  ext1
  · have hdiff : propFullFingerprintCollision₁.encodeMatrix (R := R) -
        propFullFingerprintCollision₂.encodeMatrix (R := R) =
        (elemMatrixVar (R := R) (PropEdgeVar.impLeft (V := PropVar3)) * elemMatrixVar .impRight -
          elemMatrixVar .impRight * elemMatrixVar .impLeft) *
          (txy.encodeMatrix (R := R) - tyx.encodeMatrix (R := R)) := by
      simp only [propFullFingerprintCollision₁, propFullFingerprintCollision₂, txy, tyx,
        PropFormula.encodeMatrix_imp]; noncomm_ring
    exact sub_eq_zero.mp (hdiff.trans hcomm_mat)
  · funext j
    have hpref : ∀ v : PropVar3,
        (txy.substPrefix (R := R) v) 1 1 = (tyx.substPrefix (R := R) v) 1 1 ∧
        (txy.substPrefix (R := R) v) 1 0 = 0 ∧ (tyx.substPrefix (R := R) v) 1 0 = 0 := by
      intro v; cases v <;> simp [txy, tyx, PropFormula.substPrefix_imp, PropFormula.substPrefix_var]
    have hcomm_pref :
        (elemMatrixVar (R := R) (PropEdgeVar.impLeft (V := PropVar3)) * elemMatrixVar .impRight -
          elemMatrixVar .impRight * elemMatrixVar .impLeft) *
          (txy.substPrefix (R := R) (xs j) - tyx.substPrefix (R := R) (xs j)) = 0 := by
      rcases hpref (xs j) with ⟨h11, h10a, h10b⟩
      rw [elemMatrixVar_def, elemMatrixVar_def, commutator_elemMatrix_mul]
      ext a b; fin_cases a <;> fin_cases b <;> simp [h11, h10a, h10b]
    have hdiff_pref :
        (propFullFingerprintCollision₁.fingerprint (R := R) xs).prefixMat j -
          (propFullFingerprintCollision₂.fingerprint (R := R) xs).prefixMat j =
          (elemMatrixVar (R := R) (PropEdgeVar.impLeft (V := PropVar3)) * elemMatrixVar .impRight -
            elemMatrixVar .impRight * elemMatrixVar .impLeft) *
            (txy.substPrefix (R := R) (xs j) - tyx.substPrefix (R := R) (xs j)) := by
      simp only [PropFormula.fingerprint, propFullFingerprintCollision₁,
        propFullFingerprintCollision₂, txy, tyx, PropFormula.substPrefix_imp]; noncomm_ring
    exact sub_eq_zero.mp (hdiff_pref.trans hcomm_pref)

/-- **Non-injectivity of full propositional fingerprints over commutative polynomial rings**:
for any commutative ring `R` and tracked variable tuple `xs`, `PropFormula.fingerprint xs` is not
injective on `PropFormula PropVar3`. -/
theorem not_propFormula_fingerprint_injective {R : Type*} [CommRing R] {k : ℕ}
    (xs : Fin k → PropVar3) :
    ¬ Function.Injective (PropFormula.fingerprint (V := PropVar3) (R := R) xs) := by
  intro hinj
  exact propFullFingerprintCollision_ne (hinj (propFullFingerprintCollision_eq xs))

end PropositionalFingerprints
end Papers.arxiv_2506_21114
