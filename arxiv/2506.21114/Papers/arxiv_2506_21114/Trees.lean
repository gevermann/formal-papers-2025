module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Prunescu, "Polynomial fingerprinting for trees and formulas", arXiv:2506.21114
(EPTCS 427, 2025, pp. 33-43, DOI: 10.4204/EPTCS.427.3), https://arxiv.org/abs/2506.21114.
Original paper copyright (c) 2025 Mihai Prunescu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2506_21114.ElementaryMatrices

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Polynomial Matrix Encoding of Ranked Trees and Formulas

This module formalizes Section 4 of Mihai Prunescu, *Polynomial
fingerprinting for trees and formulas* (`arXiv:2506.21114`), covering:

1. Arbitrary ranked signatures `(Sym, arity)` and finite ranked trees `RankedTree S`, with edge
   variables `EdgeVar S` assigning $d(c) + 1$ pairwise distinct variables
   $C, C_1, \dots, C_{d(c)}$ to every symbol $c$ of arity $d(c)$.
2. The recursive $2 \times 2$ polynomial matrix encoding
   $$[c(T_1, \dots, T_d)] = A(C) + \sum_{k=1}^{d} A(C_k) [T_k]
     \in M_{2 \times 2}(R[\mathrm{EdgeVar}\,S])$$
   (`Definition 4.1`, `RankedTree.encodeMatrix`), together with the concrete propositional formula
   type `PropFormula V` over $\{x, y, z, \neg, \rightarrow\}$ and its 8-variable encoding
   `PropFormula.encodeMatrix`.
3. **Positive unique-encoding results**:
   - The **non-commutative (free-algebra) encoding** `RankedTree.encodeFree` into
     $\mathbb{Z}\langle \mathrm{EdgeVar}\,S \rangle$ (whose monomials are exact path words of
     elementary matrices) is unconditionally **injective for every ranked signature**
     (`RankedTree.encodeFree_injective`).
   - For **unary signatures** (all symbols of arity $\le 1$), the $2 \times 2$ commutative
     polynomial matrix encoding `RankedTree.encodeMatrix` is unconditionally **injective**
     (`RankedTree.encodeMatrix_injective_of_arity_le_one`).
   - `RankedTree.root_eq_of_encodeMatrix_eq` recovers the root symbol unconditionally from `[T]`.
4. **Sharp counterexample to Theorem 4.1 for binary trees over $M_{2 \times 2}(\mathbb{Z}[X])$**:
   The paper's Theorem 4.1 (*"A matrix represents at most one formula"*, proved via the
   propositional grammar $\{x, y, z, \neg, \rightarrow\}$) fails in general over the commutative
   matrix ring $M_{2 \times 2}(\mathbb{Z}[X_1, X_2, \dots])$ for trees of nesting depth $\ge 2$
   with binary connectives, because the commutator identity
   $(A(I_1) A(I_2) - A(I_2) A(I_1))(M - N) = 0$ holds whenever $M_{1,0} = N_{1,0}$ and
   $M_{1,1} = N_{1,1}$. Specifically:
   - For distinct propositional formulas $\varphi_1 = (x \to y) \to (z \to x)$ and
     $\varphi_2 = (x \to z) \to (y \to x)$ over $\{x, y, z, \neg, \rightarrow\}$
     (`propCollisionPhi₁`, `propCollisionPhi₂`), $\varphi_1 \ne \varphi_2$ yet
     $[\varphi_1] = [\varphi_2]$ in $M_{2 \times 2}(\mathbb{Z}[X, Y, Z, N, N_1, I, I_1, I_2])$.
   - Even with a **single** propositional variable $x$ and $\to$, the distinct formulas
     `singleVarCollision₁` and `singleVarCollision₂` share the exact same encoding matrix.

## Main declarations

- `Papers.arxiv_2506_21114.RankedSignature`, `Papers.arxiv_2506_21114.RankedTree`,
  `Papers.arxiv_2506_21114.EdgeVar`.
- `Papers.arxiv_2506_21114.RankedTree.encodeMatrix`,
  `Papers.arxiv_2506_21114.RankedTree.encodeMatrix_eq_sum_pathWords`,
  `Papers.arxiv_2506_21114.RankedTree.root_eq_of_encodeMatrix_eq`,
  `Papers.arxiv_2506_21114.RankedTree.encodeMatrix_injective_of_arity_le_one`.
- `Papers.arxiv_2506_21114.RankedTree.encodeFree`,
  `Papers.arxiv_2506_21114.RankedTree.encodeFree_injective`.
- `Papers.arxiv_2506_21114.PropFormula`, `Papers.arxiv_2506_21114.PropVar3`,
  `Papers.arxiv_2506_21114.propEdgeVarEquiv`,
  `Papers.arxiv_2506_21114.PropFormula.toRankedTree`,
  `Papers.arxiv_2506_21114.PropFormula.toRankedTree_injective`,
  `Papers.arxiv_2506_21114.PropFormula.encodeMatrix`,
  `Papers.arxiv_2506_21114.PropFormula.encodeMatrix_eq_toRankedTree`.
- `Papers.arxiv_2506_21114.propCollisionPhi₁`,
  `Papers.arxiv_2506_21114.propCollisionPhi₂`,
  `Papers.arxiv_2506_21114.propCollision_encodeMatrix_eq`,
  `Papers.arxiv_2506_21114.singleVarCollision₁`,
  `Papers.arxiv_2506_21114.singleVarCollision₂`,
  `Papers.arxiv_2506_21114.singleVarCollision_encodeMatrix_eq`.
- `Papers.arxiv_2506_21114.not_propFormula_encodeMatrix_injective`,
  `Papers.arxiv_2506_21114.not_rankedTree_encodeMatrix_injective`,
  `Papers.arxiv_2506_21114.propFormula_encoding_nonvacuous`.

## Source correspondence

- `fingerprinting.tex`, Section 4:
  - Edge variables and recursive tree matrix $[T] = A(C) + \sum_{k=1}^d A(C_k)[T_k]$
    (lines 234–248, Definition 4.1): `EdgeVar`, `RankedTree.encodeMatrix`,
    `PropFormula.toRankedTree`, `PropFormula.encodeMatrix`,
    `PropFormula.encodeMatrix_eq_toRankedTree`.
  - Theorem 4.1 ("A matrix represents at most one formula", lines 250–310): counterexample
    `propCollision_encodeMatrix_eq`, formal refutations
    `not_propFormula_encodeMatrix_injective` and `not_rankedTree_encodeMatrix_injective`,
    non-vacuity witness `propFormula_encoding_nonvacuous`, together with the positive repaired
    theorems `RankedTree.encodeFree_injective` and
    `RankedTree.encodeMatrix_injective_of_arity_le_one`.

## Formalization Notes

- Theorem 4.1 (Section 4, lines 250–310 of `fingerprinting.tex`, `arXiv:2506.21114`):
  in the commutative matrix ring $M_{2 \times 2}(\mathbb{Z}[X_1, X_2, \dots])$, the distinct
  formulas $\varphi_1 = (x \to y) \to (z \to x)$ and $\varphi_2 = (x \to z) \to (y \to x)$ satisfy
  $[\varphi_1] = [\varphi_2]$ (see `README.md#formalization-notes`), yielding direct refutations
  `Papers.arxiv_2506_21114.not_propFormula_encodeMatrix_injective` and
  `Papers.arxiv_2506_21114.not_rankedTree_encodeMatrix_injective` alongside the non-vacuity
  witness `Papers.arxiv_2506_21114.propFormula_encoding_nonvacuous`.
-/

@[expose] public section

namespace Papers.arxiv_2506_21114

open Matrix MvPolynomial

/-! ### 1. General Ranked Signatures, Trees, and Edge Variables -/

/-- A ranked signature consists of a type of symbols `Sym` equipped with an arity function
`arity : Sym → ℕ`. Symbols of arity `0` represent leaves (variables or constants), while symbols
of positive arity represent term-building operations or logical connectives. -/
structure RankedSignature where
  /-- Type of function, connective, constant, or variable symbols. -/
  Sym : Type*
  /-- Arity $d(c) \in \mathbb{N}$ of each symbol $c$. -/
  arity : Sym → ℕ

/-- Finite ranked trees over a ranked signature `S`: a tree consists of a root symbol `c : S.Sym`
and an indexed tuple `children : Fin (S.arity c) → RankedTree S` of subtrees. -/
inductive RankedTree (S : RankedSignature) : Type _
  | node (c : S.Sym) (children : Fin (S.arity c) → RankedTree S) : RankedTree S

/-- Root symbol of a ranked tree. -/
def RankedTree.root {S : RankedSignature} : RankedTree S → S.Sym
  | .node c _ => c

@[simp, grind =] lemma RankedTree.root_node {S : RankedSignature} (c : S.Sym)
    (children : Fin (S.arity c) → RankedTree S) :
    (RankedTree.node c children).root = c := rfl

/-- Number of vertices (nodes) in a ranked tree `T`. -/
def RankedTree.nodeCount {S : RankedSignature} : RankedTree S → ℕ
  | .node c children => 1 + ∑ k : Fin (S.arity c), nodeCount (children k)

@[simp, grind =] lemma RankedTree.nodeCount_node {S : RankedSignature} (c : S.Sym)
    (children : Fin (S.arity c) → RankedTree S) :
    (RankedTree.node c children).nodeCount =
      1 + ∑ k : Fin (S.arity c), (children k).nodeCount := rfl

/-- Edge variables associated with a ranked signature `S`: for every symbol `c` of arity `d`,
there are $d + 1$ pairwise distinct indeterminates: `node c` ($C$) for the vertex itself, and
`child c k` ($C_k$) for each child edge $k \in \mathrm{Fin}\,d$. -/
inductive EdgeVar (S : RankedSignature) : Type _
  | node (c : S.Sym) : EdgeVar S
  | child (c : S.Sym) (k : Fin (S.arity c)) : EdgeVar S

/-- Decidable equality on `EdgeVar S` whenever `S.Sym` has decidable equality. -/
instance instDecidableEqEdgeVar {S : RankedSignature} [DecidableEq S.Sym] :
    DecidableEq (EdgeVar S)
  | .node c₁, .node c₂ =>
    if h : c₁ = c₂ then isTrue (congrArg EdgeVar.node h)
    else isFalse fun heq ↦ h (EdgeVar.node.inj heq)
  | .child c₁ k₁, .child c₂ k₂ =>
    if hc : c₁ = c₂ then by
      subst hc
      exact if hk : k₁ = k₂ then isTrue (congrArg (EdgeVar.child c₁) hk)
      else isFalse fun heq ↦ hk (eq_of_heq (EdgeVar.child.inj heq).2)
    else isFalse fun heq ↦ hc (EdgeVar.child.inj heq).1
  | .node _, .child _ _ => isFalse fun h ↦ by cases h
  | .child _ _, .node _ => isFalse fun h ↦ by cases h

/-- Path-word representation of a tree: the list of all root-to-node edge-variable words
`[C_{k_1}, ..., C_{k_m}, C_v]` across every node `v` of `T`. -/
def RankedTree.pathWords {S : RankedSignature} : RankedTree S → List (List (EdgeVar S))
  | .node c children =>
    [EdgeVar.node c] ::
      (List.finRange (S.arity c)).flatMap fun k ↦
        (pathWords (children k)).map (fun w ↦ EdgeVar.child c k :: w)

/-- Definitional expansion of `RankedTree.pathWords`. -/
lemma RankedTree.pathWords_def {S : RankedSignature} (c : S.Sym)
    (children : Fin (S.arity c) → RankedTree S) :
    (RankedTree.node c children).pathWords =
      [EdgeVar.node c] ::
        (List.finRange (S.arity c)).flatMap fun k ↦
          ((children k).pathWords).map (fun w ↦ EdgeVar.child c k :: w) := rfl

/-- No path word of a ranked tree is empty. -/
lemma RankedTree.nil_notMem_pathWords {S : RankedSignature} (T : RankedTree S) :
    [] ∉ T.pathWords := by
  cases T with
  | node c ch =>
    rw [RankedTree.pathWords_def, List.mem_cons]
    rintro (h | h)
    · exact absurd h (by simp)
    · rw [List.mem_flatMap] at h
      rcases h with ⟨k, _, h⟩
      rw [List.mem_map] at h
      rcases h with ⟨u, _, heq⟩
      exact absurd heq (by simp)

/-- The length of `T.pathWords` equals `T.nodeCount`. -/
lemma RankedTree.pathWords_length {S : RankedSignature} (T : RankedTree S) :
    T.pathWords.length = T.nodeCount := by
  induction T with
  | node c children ih =>
    rw [RankedTree.pathWords_def, List.length_cons, RankedTree.nodeCount_node, add_comm]
    congr 1
    rw [List.length_flatMap]
    have hmap : (List.finRange (S.arity c)).map
        (fun a ↦ ((children a).pathWords.map (fun w ↦ EdgeVar.child c a :: w)).length) =
        (List.finRange (S.arity c)).map (fun k ↦ (children k).nodeCount) := by
      apply List.map_congr_left
      intro k _
      rw [List.length_map, ih k]
    rw [hmap, ← Fin.sum_univ_def]

/-- The polynomial matrix encoding $[T] \in M_{2 \times 2}(R[\mathrm{EdgeVar}\,S])$ of a ranked
tree $T$, defined recursively by
$$[c(T_1, \dots, T_d)] = A(C) + \sum_{k=1}^{d} A(C_k) [T_k].$$ -/
noncomputable def RankedTree.encodeMatrix {S : RankedSignature} {R : Type*} [CommRing R] :
    RankedTree S → Matrix (Fin 2) (Fin 2) (MvPolynomial (EdgeVar S) R)
  | .node c children =>
    elemMatrixVar (EdgeVar.node c) +
      ∑ k : Fin (S.arity c), elemMatrixVar (EdgeVar.child c k) * encodeMatrix (children k)

/-- Definitional expansion of `RankedTree.encodeMatrix`. -/
lemma RankedTree.encodeMatrix_def {S : RankedSignature} {R : Type*} [CommRing R]
    (c : S.Sym) (children : Fin (S.arity c) → RankedTree S) :
    (RankedTree.node c children).encodeMatrix (R := R) =
      elemMatrixVar (EdgeVar.node c) +
        ∑ k : Fin (S.arity c),
          elemMatrixVar (EdgeVar.child c k) * (children k).encodeMatrix := rfl

private lemma list_sum_map_mul_left {α : Type*} {M : Type*} [NonUnitalNonAssocSemiring M]
    (a : M) (l : List α) (f : α → M) :
    (l.map fun x ↦ a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma sum_univ_eq_list_sum_finRange {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin n → M) :
    (∑ k : Fin n, f k) = ((List.finRange n).map f).sum := by
  rw [Fin.sum_univ_def]

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α)
    (f : α → List M) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

/-- Path-sum expansion of `RankedTree.encodeMatrix`:
$$[T] = \sum_{w \in \mathrm{pathWords}(T)} A(w_1) \cdots A(w_m).$$ -/
theorem RankedTree.encodeMatrix_eq_sum_pathWords {S : RankedSignature} {R : Type*} [CommRing R]
    (T : RankedTree S) :
    T.encodeMatrix (R := R) = (T.pathWords.map (elemMatrixVarProd (R := R))).sum := by
  induction T with
  | node c children ih =>
    rw [RankedTree.encodeMatrix_def, RankedTree.pathWords_def, List.map_cons, List.sum_cons,
      elemMatrixVarProd_singleton]
    congr 1
    rw [sum_univ_eq_list_sum_finRange, List.map_flatMap, list_sum_flatMap]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [List.map_map]
    have hmul : (List.map (elemMatrixVarProd (R := R) ∘ fun w ↦ EdgeVar.child c k :: w)
        (children k).pathWords).sum =
        elemMatrixVar (EdgeVar.child c k) *
          ((children k).pathWords.map (elemMatrixVarProd (R := R))).sum := by
      rw [← list_sum_map_mul_left]
      rfl
    rw [hmul, ← ih k]

/-- The bottom-left `(1, 0)` entry of `T.encodeMatrix` is always `0`. -/
@[simp, grind =] lemma RankedTree.encodeMatrix_one_zero {S : RankedSignature} {R : Type*}
    [CommRing R] (T : RankedTree S) :
    T.encodeMatrix (R := R) 1 0 = 0 := by
  induction T with
  | node c children ih =>
    rw [RankedTree.encodeMatrix_def]
    simp [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, ih]

/-- The bottom-right `(1, 1)` entry of `T.encodeMatrix` is the constant polynomial `T.nodeCount`.
-/
@[simp, grind =] lemma RankedTree.encodeMatrix_one_one {S : RankedSignature} {R : Type*}
    [CommRing R] (T : RankedTree S) :
    T.encodeMatrix (R := R) 1 1 = (T.nodeCount : MvPolynomial (EdgeVar S) R) := by
  induction T with
  | node c children ih =>
    rw [RankedTree.encodeMatrix_def, RankedTree.nodeCount_node, Nat.cast_add, Nat.cast_one]
    simp [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, ih]

/-- For every ranked tree `T` and symbol `c`, the coefficient of the degree-1 monomial
`X (EdgeVar.node c)` in `T.encodeMatrix 0 0` is `1` if `T.root = c` and `0` otherwise. -/
lemma RankedTree.coeff_node_encodeMatrix_zero_zero {S : RankedSignature} {R : Type*} [CommRing R]
    [DecidableEq S.Sym] (T : RankedTree S) (c : S.Sym) :
    (T.encodeMatrix (R := R) 0 0).coeff (Finsupp.single (EdgeVar.node c) 1) =
      if T.root = c then 1 else 0 := by
  classical
  cases T with
  | node c' children =>
    rw [RankedTree.encodeMatrix_def, RankedTree.root_node, Matrix.add_apply,
      elemMatrixVar_zero_zero, Matrix.sum_apply]
    have hcoeff_add : ∀ (p q : MvPolynomial (EdgeVar S) R) (m : EdgeVar S →₀ ℕ),
        (p + q).coeff m = p.coeff m + q.coeff m := fun p q m ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    rw [hcoeff_add]
    have hsum0 : (∑ k : Fin (S.arity c'),
        ((elemMatrixVar (R := R) (EdgeVar.child c' k) *
          (children k).encodeMatrix) :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (EdgeVar S) R)) 0 0).coeff
        (Finsupp.single (EdgeVar.node c) 1) = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hmul : ((elemMatrixVar (R := R) (EdgeVar.child c' k) *
          (children k).encodeMatrix) :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (EdgeVar S) R)) 0 0 =
          MvPolynomial.X (EdgeVar.child c' k) * (children k).encodeMatrix 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul, MvPolynomial.coeff_X_mul']
      simp
    rw [hsum0, add_zero, MvPolynomial.coeff_single_X]
    by_cases hcc' : c' = c
    · subst hcc'; simp
    · simp [hcc']

/-- The encoding matrix `[T]` unconditionally determines the root symbol of `T` over any
nontrivial commutative ring `R`. -/
theorem RankedTree.root_eq_of_encodeMatrix_eq {S : RankedSignature} {R : Type*} [CommRing R]
    [Nontrivial R] {T₁ T₂ : RankedTree S}
    (h : T₁.encodeMatrix (R := R) = T₂.encodeMatrix (R := R)) :
    T₁.root = T₂.root := by
  classical
  have hc := congrArg
    (fun M ↦ (M 0 0).coeff (Finsupp.single (EdgeVar.node T₁.root) 1)) h
  rw [T₁.coeff_node_encodeMatrix_zero_zero, T₂.coeff_node_encodeMatrix_zero_zero] at hc
  simp only [↓reduceIte] at hc
  by_contra hne
  have hne' : T₂.root ≠ T₁.root := Ne.symm hne
  simp [hne'] at hc

/-! ### 2. Positive Unique-Encoding Theorems (Unary Signatures & Non-Commutative Free Algebra) -/

/-- **Unique tree encoding for unary signatures**:
if every symbol of `S` has arity `≤ 1` (e.g. unary term algebras or chains), then the $2 \times 2$
commutative polynomial matrix encoding `RankedTree.encodeMatrix` is **injective** over every
nontrivial commutative ring `R`. -/
theorem RankedTree.encodeMatrix_injective_of_arity_le_one {S : RankedSignature}
    (har : ∀ c : S.Sym, S.arity c ≤ 1) {R : Type*} [CommRing R] [Nontrivial R] :
    Function.Injective (RankedTree.encodeMatrix (S := S) (R := R)) := by
  classical
  intro T₁
  induction T₁ with
  | node c₁ ch₁ ih =>
    intro T₂ h
    have hroot : c₁ = T₂.root := RankedTree.root_eq_of_encodeMatrix_eq h
    cases T₂ with
    | node c₂ ch₂ =>
      simp only [RankedTree.root_node] at hroot
      subst hroot
      have har1 := har c₁
      cases hcase : S.arity c₁ with
      | zero =>
        congr 1
        funext k
        exact Fin.elim0 (hcase ▸ k)
      | succ d =>
        have hd0 : d = 0 := by omega
        subst hd0
        congr 1
        let k0 : Fin (S.arity c₁) := ⟨0, by omega⟩
        have hch : ch₁ k0 = ch₂ k0 := by
          apply ih k0
          have hsub : elemMatrixVar (R := R) (EdgeVar.child c₁ k0) * (ch₁ k0).encodeMatrix =
              elemMatrixVar (R := R) (EdgeVar.child c₁ k0) * (ch₂ k0).encodeMatrix := by
            have h' := h
            rw [RankedTree.encodeMatrix_def, RankedTree.encodeMatrix_def] at h'
            have hsum1 : ∀ f : Fin (S.arity c₁) →
                Matrix (Fin 2) (Fin 2) (MvPolynomial (EdgeVar S) R),
                (∑ k : Fin (S.arity c₁), f k) = f k0 := by
              intro f
              rw [Finset.sum_eq_single k0]
              · intro k _ hk
                exfalso
                exact hk (Fin.ext (by omega))
              · simp
            rw [hsum1, hsum1] at h'
            exact add_left_cancel h'
          apply elemMatrix_mul_left_cancel (r := MvPolynomial.X (EdgeVar.child c₁ k0))
          · intro p hp
            ext m
            have hm := congrArg
              (fun q : MvPolynomial (EdgeVar S) R ↦
                q.coeff (Finsupp.single (EdgeVar.child c₁ k0) 1 + m)) hp
            simpa [MvPolynomial.coeff_X_mul] using hm
          · simpa [elemMatrixVar_def] using hsub
        funext k
        have hkk : k = k0 := Fin.ext (by omega)
        subst hkk
        exact hch

/-- **Non-commutative polynomial encoding** of a ranked tree `T` in the free associative
$R$-algebra $R\langle \mathrm{EdgeVar}\,S \rangle$, mapping each path word
$w = [e_1, \dots, e_m]$ to the free monomial $\iota(e_1) \cdots \iota(e_m)$:
$$[T]_{\mathrm{free}} = \iota(\mathrm{node}\,c)
  + \sum_{k=1}^{d(c)} \iota(\mathrm{child}\,c\,k) \cdot [T_k]_{\mathrm{free}}.$$
Unlike $M_{2 \times 2}(\mathbb{Z}[X])$ (whose entries commute), `encodeFree` is injective for
*every* ranked signature without restriction on arity or depth. -/
noncomputable def RankedTree.encodeFree {S : RankedSignature} {R : Type*} [CommRing R] :
    RankedTree S → FreeAlgebra R (EdgeVar S)
  | .node c children =>
    FreeAlgebra.ι R (EdgeVar.node c) +
      ∑ k : Fin (S.arity c), FreeAlgebra.ι R (EdgeVar.child c k) * encodeFree (children k)

/-- Definitional expansion of `RankedTree.encodeFree`. -/
lemma RankedTree.encodeFree_def {S : RankedSignature} {R : Type*} [CommRing R]
    (c : S.Sym) (children : Fin (S.arity c) → RankedTree S) :
    (RankedTree.node c children).encodeFree (R := R) =
      FreeAlgebra.ι R (EdgeVar.node c) +
        ∑ k : Fin (S.arity c),
          FreeAlgebra.ι R (EdgeVar.child c k) * (children k).encodeFree := rfl

private lemma equivMonoidAlgebraFreeMonoid_ι {R X : Type*} [CommRing R] (x : X) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)) (FreeAlgebra.ι R x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of]

/-- Word-sum expansion of `RankedTree.encodeFree` in the free monoid algebra
$\mathrm{MonoidAlgebra}\,R\,(\mathrm{FreeMonoid}\,(\mathrm{EdgeVar}\,S))$ via
`FreeAlgebra.equivMonoidAlgebraFreeMonoid`: each path word $w$ maps to the distinct basis element
$\mathrm{FreeMonoid.ofList}\,w$. -/
theorem RankedTree.equivMonoidAlgebra_encodeFree {S : RankedSignature} {R : Type*} [CommRing R]
    (T : RankedTree S) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (T.encodeFree (R := R)) =
      (T.pathWords.map fun w ↦
        (MonoidAlgebra.single (FreeMonoid.ofList w) (1 : R))).sum := by
  induction T with
  | node c children ih =>
    rw [RankedTree.encodeFree_def, RankedTree.pathWords_def, map_add, map_sum, List.map_cons,
      List.sum_cons, equivMonoidAlgebraFreeMonoid_ι]
    congr 1
    rw [sum_univ_eq_list_sum_finRange, List.map_flatMap, list_sum_flatMap]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [List.map_map, map_mul, equivMonoidAlgebraFreeMonoid_ι, ih k]
    rw [← list_sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply, MonoidAlgebra.single_mul_single, one_mul]
    rfl

/-- `T.pathWords` has no duplicate words. -/
lemma RankedTree.pathWords_nodup {S : RankedSignature} (T : RankedTree S) :
    T.pathWords.Nodup := by
  induction T with
  | node c children ih =>
    rw [RankedTree.pathWords_def, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨k, _, hmem⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨w, _, heq⟩
      exact absurd (List.cons.inj heq).1 (by simp)
    · rw [List.nodup_flatMap]
      refine ⟨fun k _ ↦ (ih k).map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      change List.Disjoint
        ((children (List.finRange (S.arity c))[a]).pathWords.map
          fun w ↦ EdgeVar.child c (List.finRange (S.arity c))[a] :: w)
        ((children (List.finRange (S.arity c))[b]).pathWords.map
          fun w ↦ EdgeVar.child c (List.finRange (S.arity c))[b] :: w)
      rw [List.disjoint_left]
      intro w hwa hwb
      rw [List.mem_map] at hwa hwb
      rcases hwa with ⟨u, _, rfl⟩
      rcases hwb with ⟨v, _, heq⟩
      have hfin : (List.finRange (S.arity c))[a] = (List.finRange (S.arity c))[b] :=
        (eq_of_heq (EdgeVar.child.inj (List.cons.inj heq).1).2).symm
      simp only [List.getElem_finRange] at hfin
      have : a = b := Fin.ext_iff.mp hfin
      omega

private lemma mem_pathWords_iff_of_encodeFree_eq {S : RankedSignature} {R : Type*} [CommRing R]
    [Nontrivial R] {T₁ T₂ : RankedTree S} (h : T₁.encodeFree (R := R) = T₂.encodeFree (R := R))
    (w : List (EdgeVar S)) :
    w ∈ T₁.pathWords ↔ w ∈ T₂.pathWords := by
  classical
  have hcoeff : ∀ (T : RankedTree S),
      ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (T.encodeFree (R := R))).coeff
        (FreeMonoid.ofList w) ≠ 0 ↔ w ∈ T.pathWords) := by
    intro T
    rw [T.equivMonoidAlgebra_encodeFree]
    have hl : ∀ (L : List (List (EdgeVar S))), L.Nodup →
        ((L.map fun u ↦ MonoidAlgebra.single (FreeMonoid.ofList u) (1 : R)).sum).coeff
          (FreeMonoid.ofList w) = if w ∈ L then 1 else 0 := by
      intro L hnd
      induction L with
      | nil => simp
      | cons u us ihL =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply, ihL hnd.2, MonoidAlgebra.coeff_single]
        by_cases hwu : w = u
        · subst hwu
          simp [hnd.1]
        · have hne : FreeMonoid.ofList u ≠ FreeMonoid.ofList w := by
            intro heq
            exact hwu (congrArg FreeMonoid.toList heq).symm
          simp [hwu]
    rw [hl T.pathWords T.pathWords_nodup]
    by_cases hw : w ∈ T.pathWords <;> simp [hw]
  rw [← hcoeff T₁, ← hcoeff T₂, h]

private lemma rankedTree_eq_of_forall_mem_pathWords {S : RankedSignature} :
    ∀ {T₁ T₂ : RankedTree S}, (∀ w, w ∈ T₁.pathWords ↔ w ∈ T₂.pathWords) → T₁ = T₂
  | .node c₁ ch₁, .node c₂ ch₂, h => by
    have hroot_mem : [EdgeVar.node c₁] ∈ (RankedTree.node c₂ ch₂).pathWords :=
      (h [EdgeVar.node c₁]).mp (by simp [RankedTree.pathWords_def])
    rw [RankedTree.pathWords_def, List.mem_cons] at hroot_mem
    have hc : c₁ = c₂ := by
      rcases hroot_mem with heq | htail
      · exact (EdgeVar.node.inj (List.cons.inj heq).1)
      · exfalso
        rw [List.mem_flatMap] at htail
        rcases htail with ⟨k, _, hk⟩
        rw [List.mem_map] at hk
        rcases hk with ⟨u, _, heq⟩
        exact absurd (List.cons.inj heq).1 (by simp)
    subst hc
    congr 1
    funext k
    apply rankedTree_eq_of_forall_mem_pathWords
    intro w
    have hmem := h (EdgeVar.child c₁ k :: w)
    rw [RankedTree.pathWords_def, RankedTree.pathWords_def] at hmem
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hmem
    constructor
    · intro hw
      have hr : (∃ j ∈ List.finRange (S.arity c₁), ∃ u ∈ (ch₂ j).pathWords,
          EdgeVar.child c₁ j :: u = EdgeVar.child c₁ k :: w) := by
        rcases hmem.mp (Or.inr ⟨k, List.mem_finRange k, w, hw, rfl⟩) with heq | hex
        · exact absurd (List.cons.inj heq).1 (by simp)
        · exact hex
      rcases hr with ⟨j, _, u, hu, heq⟩
      have hjk : j = k := eq_of_heq (EdgeVar.child.inj (List.cons.inj heq).1).2
      subst hjk
      exact (List.cons.inj heq).2 ▸ hu
    · intro hw
      have hl : (∃ j ∈ List.finRange (S.arity c₁), ∃ u ∈ (ch₁ j).pathWords,
          EdgeVar.child c₁ j :: u = EdgeVar.child c₁ k :: w) := by
        rcases hmem.mpr (Or.inr ⟨k, List.mem_finRange k, w, hw, rfl⟩) with heq | hex
        · exact absurd (List.cons.inj heq).1 (by simp)
        · exact hex
      rcases hl with ⟨j, _, u, hu, heq⟩
      have hjk : j = k := eq_of_heq (EdgeVar.child.inj (List.cons.inj heq).1).2
      subst hjk
      exact (List.cons.inj heq).2 ▸ hu

/-- **Unique tree encoding in the non-commutative free algebra**:
for *every* ranked signature `S` and every nontrivial commutative ring `R`, the free-algebra
encoding `RankedTree.encodeFree` is injective: `[T₁]_free = [T₂]_free → T₁ = T₂`. -/
theorem RankedTree.encodeFree_injective {S : RankedSignature} {R : Type*} [CommRing R]
    [Nontrivial R] :
    Function.Injective (RankedTree.encodeFree (S := S) (R := R)) := by
  intro T₁ T₂ h
  exact rankedTree_eq_of_forall_mem_pathWords (mem_pathWords_iff_of_encodeFree_eq h)

/-! ### 3. Propositional Formulas, Tree-Encoding Bridge, and Counterexamples -/

/-- Propositional formulas built from atomic variables `V`, unary negation `¬`, and binary
implication `→`. -/
inductive PropFormula (V : Type*) : Type _
  | var (v : V) : PropFormula V
  | neg (φ : PropFormula V) : PropFormula V
  | imp (φ ψ : PropFormula V) : PropFormula V

/-- Structural decidable equality for propositional formulas over a decidable variable type `V`. -/
def PropFormula.decEq {V : Type*} [DecidableEq V] :
    (φ ψ : PropFormula V) → Decidable (φ = ψ)
  | .var a, .var b =>
    if h : a = b then isTrue (congrArg PropFormula.var h)
    else isFalse fun heq ↦ h (PropFormula.var.inj heq)
  | .neg φ, .neg ψ =>
    match PropFormula.decEq φ ψ with
    | isTrue h => isTrue (congrArg PropFormula.neg h)
    | isFalse h => isFalse fun heq ↦ h (PropFormula.neg.inj heq)
  | .imp φ₁ φ₂, .imp ψ₁ ψ₂ =>
    match PropFormula.decEq φ₁ ψ₁, PropFormula.decEq φ₂ ψ₂ with
    | isTrue h₁, isTrue h₂ => isTrue (congrArg₂ PropFormula.imp h₁ h₂)
    | isFalse h₁, _ => isFalse fun heq ↦ h₁ (PropFormula.imp.inj heq).1
    | _, isFalse h₂ => isFalse fun heq ↦ h₂ (PropFormula.imp.inj heq).2
  | .var _, .neg _ => isFalse fun h ↦ by cases h
  | .var _, .imp _ _ => isFalse fun h ↦ by cases h
  | .neg _, .var _ => isFalse fun h ↦ by cases h
  | .neg _, .imp _ _ => isFalse fun h ↦ by cases h
  | .imp _ _, .var _ => isFalse fun h ↦ by cases h
  | .imp _ _, .neg _ => isFalse fun h ↦ by cases h

/-- `DecidableEq` instance on `PropFormula V` when `V` has decidable equality. -/
instance instDecidableEqPropFormula {V : Type*} [DecidableEq V] : DecidableEq (PropFormula V) :=
  PropFormula.decEq

/-- The three-variable propositional alphabet $\{x, y, z\}$. -/
inductive PropVar3 : Type
  | x | y | z
  deriving DecidableEq

/-- Symbol set for propositional formulas over `V`: atomic variables `V`, `neg`, and `imp`. -/
inductive PropSym (V : Type*) : Type _
  | atom (v : V) : PropSym V
  | neg : PropSym V
  | imp : PropSym V
  deriving DecidableEq

/-- Ranked signature for propositional formulas over `V`. -/
@[reducible] def propSignature (V : Type*) : RankedSignature where
  Sym := PropSym V
  arity
    | .atom _ => 0
    | .neg => 1
    | .imp => 2

lemma propSignature_arity_atom {V : Type*} (v : V) :
    (propSignature V).arity (.atom v) = 0 := rfl

lemma propSignature_arity_neg {V : Type*} :
    (propSignature V).arity .neg = 1 := rfl

lemma propSignature_arity_imp {V : Type*} :
    (propSignature V).arity .imp = 2 := rfl

/-- Conversion of a `PropFormula V` to its syntax tree in `RankedTree (propSignature V)`. -/
def PropFormula.toRankedTree {V : Type*} : PropFormula V → RankedTree (propSignature V)
  | .var v => RankedTree.node (.atom v) Fin.elim0
  | .neg φ => RankedTree.node .neg (fun _ ↦ φ.toRankedTree)
  | .imp φ ψ => RankedTree.node .imp (Fin.cases φ.toRankedTree (fun _ ↦ ψ.toRankedTree))

@[simp, grind =] lemma PropFormula.toRankedTree_var {V : Type*} (v : V) :
    (PropFormula.var v).toRankedTree =
      RankedTree.node (S := propSignature V) (.atom v) Fin.elim0 := rfl

@[simp, grind =] lemma PropFormula.toRankedTree_neg {V : Type*} (φ : PropFormula V) :
    φ.neg.toRankedTree =
      RankedTree.node (S := propSignature V) .neg (fun _ ↦ φ.toRankedTree) := rfl

@[simp, grind =] lemma PropFormula.toRankedTree_imp {V : Type*} (φ ψ : PropFormula V) :
    (φ.imp ψ).toRankedTree =
      RankedTree.node (S := propSignature V) .imp
        (Fin.cases φ.toRankedTree (fun _ : Fin 1 ↦ ψ.toRankedTree)) := rfl

/-- Conversion `PropFormula.toRankedTree` into `RankedTree (propSignature V)` is injective. -/
theorem PropFormula.toRankedTree_injective {V : Type*} :
    Function.Injective (PropFormula.toRankedTree (V := V)) := by
  intro φ
  induction φ with
  | var v =>
    intro ψ h
    cases ψ with
    | var w =>
      have hv := (RankedTree.node.inj h).1
      exact congrArg PropFormula.var (PropSym.atom.inj hv)
    | neg _ => cases h
    | imp _ _ => cases h
  | neg α ih =>
    intro ψ h
    cases ψ with
    | var _ => cases h
    | neg β =>
      have hch := eq_of_heq (RankedTree.node.inj h).2
      have h0 := congrFun hch ⟨0, Nat.zero_lt_one⟩
      exact congrArg PropFormula.neg (ih h0)
    | imp _ _ => cases h
  | imp α₁ α₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | var _ => cases h
    | neg _ => cases h
    | imp β₁ β₂ =>
      have hch := eq_of_heq (RankedTree.node.inj h).2
      have h0 : α₁.toRankedTree = β₁.toRankedTree := congrFun hch ⟨0, Nat.zero_lt_two⟩
      have h1 : α₂.toRankedTree = β₂.toRankedTree := congrFun hch ⟨1, Nat.one_lt_two⟩
      exact congrArg₂ PropFormula.imp (ih₁ h0) (ih₂ h1)

/-- Edge variables for the propositional formula encoding:
`atomVar v` ($X_v$), `negNode` ($N$), `negChild` ($N_1$), `impNode` ($I$),
`impLeft` ($I_1$), and `impRight` ($I_2$). Over `PropVar3`, these are the $8$ pairwise distinct
variables $X, Y, Z, N, N_1, I, I_1, I_2$. -/
inductive PropEdgeVar (V : Type*) : Type _
  | atomVar (v : V) : PropEdgeVar V
  | negNode : PropEdgeVar V
  | negChild : PropEdgeVar V
  | impNode : PropEdgeVar V
  | impLeft : PropEdgeVar V
  | impRight : PropEdgeVar V
  deriving DecidableEq

/-- Canonical equivalence between `EdgeVar (propSignature V)` and `PropEdgeVar V`. -/
def propEdgeVarEquiv (V : Type*) : EdgeVar (propSignature V) ≃ PropEdgeVar V where
  toFun
    | .node (.atom v) => .atomVar v
    | .node .neg => .negNode
    | .node .imp => .impNode
    | .child (.atom _) k => k.elim0
    | .child .neg _ => .negChild
    | .child .imp k => if k.1 = 0 then .impLeft else .impRight
  invFun
    | .atomVar v => .node (.atom v)
    | .negNode => .node .neg
    | .negChild => .child .neg ⟨0, Nat.zero_lt_one⟩
    | .impNode => .node .imp
    | .impLeft => .child .imp ⟨0, Nat.zero_lt_two⟩
    | .impRight => .child .imp ⟨1, Nat.one_lt_two⟩
  left_inv e := by
    rcases e with (_ | _ | _) | ⟨_ | _ | _, ⟨k, hk⟩⟩
    · rfl
    · rfl
    · rfl
    · exact Fin.elim0 ⟨k, hk⟩
    · have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0; rfl
    · have hk2 : k = 0 ∨ k = 1 := by change k < 2 at hk; omega
      rcases hk2 with rfl | rfl <;> rfl
  right_inv e := by
    cases e <;> rfl

@[simp, grind =] lemma propEdgeVarEquiv_node_atom {V : Type*} (v : V) :
    propEdgeVarEquiv V (.node (.atom v)) = .atomVar v := rfl

@[simp, grind =] lemma propEdgeVarEquiv_node_neg {V : Type*} :
    propEdgeVarEquiv V (.node .neg) = .negNode := rfl

@[simp, grind =] lemma propEdgeVarEquiv_node_imp {V : Type*} :
    propEdgeVarEquiv V (.node .imp) = .impNode := rfl

@[simp, grind =] lemma propEdgeVarEquiv_child_neg {V : Type*} (k : Fin 1) :
    propEdgeVarEquiv V (.child .neg k) = .negChild := rfl

@[simp, grind =] lemma propEdgeVarEquiv_child_imp_zero {V : Type*} :
    propEdgeVarEquiv V (.child .imp (0 : Fin 2)) = .impLeft := rfl

@[simp, grind =] lemma propEdgeVarEquiv_child_imp_one {V : Type*} :
    propEdgeVarEquiv V (.child .imp (1 : Fin 2)) = .impRight := rfl

@[simp, grind =] lemma propEdgeVarEquiv_symm_atomVar {V : Type*} (v : V) :
    (propEdgeVarEquiv V).symm (.atomVar v) = .node (.atom v) := rfl

@[simp, grind =] lemma propEdgeVarEquiv_symm_negNode {V : Type*} :
    (propEdgeVarEquiv V).symm .negNode = .node .neg := rfl

@[simp, grind =] lemma propEdgeVarEquiv_symm_negChild {V : Type*} :
    (propEdgeVarEquiv V).symm .negChild = .child .neg ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp, grind =] lemma propEdgeVarEquiv_symm_impNode {V : Type*} :
    (propEdgeVarEquiv V).symm .impNode = .node .imp := rfl

@[simp, grind =] lemma propEdgeVarEquiv_symm_impLeft {V : Type*} :
    (propEdgeVarEquiv V).symm .impLeft = .child .imp ⟨0, Nat.zero_lt_two⟩ := rfl

@[simp, grind =] lemma propEdgeVarEquiv_symm_impRight {V : Type*} :
    (propEdgeVarEquiv V).symm .impRight = .child .imp ⟨1, Nat.one_lt_two⟩ := rfl

/-- Recursive $2 \times 2$ polynomial matrix encoding $[\varphi]$ of a propositional formula
$\varphi$:
- $[v] = A(X_v)$,
- $[\neg \alpha] = A(N) + A(N_1) [\alpha]$,
- $[\alpha \to \beta] = A(I) + A(I_1) [\alpha] + A(I_2) [\beta]$. -/
noncomputable def PropFormula.encodeMatrix {V R : Type*} [CommRing R] :
    PropFormula V → Matrix (Fin 2) (Fin 2) (MvPolynomial (PropEdgeVar V) R)
  | .var v => elemMatrixVar (.atomVar v)
  | .neg φ => elemMatrixVar .negNode + elemMatrixVar .negChild * encodeMatrix φ
  | .imp φ ψ =>
    elemMatrixVar .impNode + elemMatrixVar .impLeft * encodeMatrix φ +
      elemMatrixVar .impRight * encodeMatrix ψ

@[simp, grind =] lemma PropFormula.encodeMatrix_var {V R : Type*} [CommRing R] (v : V) :
    (PropFormula.var v).encodeMatrix (R := R) = elemMatrixVar (.atomVar v) := rfl

@[simp, grind =] lemma PropFormula.encodeMatrix_neg {V R : Type*} [CommRing R]
    (φ : PropFormula V) :
    φ.neg.encodeMatrix (R := R) =
      elemMatrixVar .negNode + elemMatrixVar .negChild * φ.encodeMatrix := rfl

@[simp, grind =] lemma PropFormula.encodeMatrix_imp {V R : Type*} [CommRing R]
    (φ ψ : PropFormula V) :
    (φ.imp ψ).encodeMatrix (R := R) =
      elemMatrixVar .impNode + elemMatrixVar .impLeft * φ.encodeMatrix +
        elemMatrixVar .impRight * ψ.encodeMatrix := rfl

private lemma map_rename_propEdgeVarEquiv_elemMatrixVar {V R : Type*} [CommRing R]
    (e : EdgeVar (propSignature V)) :
    (elemMatrixVar (R := R) e).map (MvPolynomial.rename (propEdgeVarEquiv V)).toRingHom =
      elemMatrixVar (propEdgeVarEquiv V e) := by
  rw [elemMatrixVar_def, map_elemMatrix]
  simp [elemMatrixVar_def]

/-- `PropFormula.encodeMatrix` coincides with the general ranked-tree matrix encoding
`RankedTree.encodeMatrix` of `φ.toRankedTree` under `propEdgeVarEquiv`. -/
theorem PropFormula.encodeMatrix_eq_toRankedTree {V R : Type*} [CommRing R]
    (φ : PropFormula V) :
    φ.encodeMatrix (R := R) =
      (φ.toRankedTree.encodeMatrix (R := R)).map (MvPolynomial.rename (propEdgeVarEquiv V)) := by
  let f : MvPolynomial (EdgeVar (propSignature V)) R →+* MvPolynomial (PropEdgeVar V) R :=
    (MvPolynomial.rename (propEdgeVarEquiv V)).toRingHom
  change φ.encodeMatrix (R := R) = (φ.toRankedTree.encodeMatrix (R := R)).map f
  induction φ with
  | var v =>
    rw [PropFormula.encodeMatrix_var, PropFormula.toRankedTree_var, RankedTree.encodeMatrix_def]
    have hsum : (∑ k : Fin ((propSignature V).arity (.atom v)),
        elemMatrixVar (R := R) (EdgeVar.child (S := propSignature V) (.atom v) k) *
          (Fin.elim0 k : RankedTree (propSignature V)).encodeMatrix) = 0 := by
      exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k
    rw [hsum, add_zero, map_rename_propEdgeVarEquiv_elemMatrixVar, propEdgeVarEquiv_node_atom]
  | neg α ih =>
    rw [PropFormula.encodeMatrix_neg, PropFormula.toRankedTree_neg, RankedTree.encodeMatrix_def]
    have hsum : (∑ k : Fin ((propSignature V).arity .neg),
        elemMatrixVar (R := R) (EdgeVar.child (S := propSignature V) .neg k) *
          α.toRankedTree.encodeMatrix) =
        elemMatrixVar (EdgeVar.child (S := propSignature V) .neg ⟨0, Nat.zero_lt_one⟩) *
          α.toRankedTree.encodeMatrix := by
      exact Fin.sum_univ_one _
    rw [hsum, ← RingHom.mapMatrix_apply, map_add, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      map_rename_propEdgeVarEquiv_elemMatrixVar, map_rename_propEdgeVarEquiv_elemMatrixVar,
      propEdgeVarEquiv_node_neg, propEdgeVarEquiv_child_neg, ← ih]
  | imp α β ihα ihβ =>
    rw [PropFormula.encodeMatrix_imp, PropFormula.toRankedTree_imp, RankedTree.encodeMatrix_def]
    have hsum : (∑ k : Fin ((propSignature V).arity .imp),
        elemMatrixVar (R := R) (EdgeVar.child (S := propSignature V) .imp k) *
          ((Fin.cases α.toRankedTree (fun _ : Fin 1 ↦ β.toRankedTree) k :
            RankedTree (propSignature V)).encodeMatrix)) =
        elemMatrixVar (EdgeVar.child (S := propSignature V) .imp (0 : Fin 2)) *
            α.toRankedTree.encodeMatrix +
          elemMatrixVar (EdgeVar.child (S := propSignature V) .imp (1 : Fin 2)) *
            β.toRankedTree.encodeMatrix := by
      exact Fin.sum_univ_two _
    rw [hsum, ← add_assoc, ← RingHom.mapMatrix_apply, map_add, map_add, map_mul, map_mul,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      map_rename_propEdgeVarEquiv_elemMatrixVar, map_rename_propEdgeVarEquiv_elemMatrixVar,
      map_rename_propEdgeVarEquiv_elemMatrixVar,
      propEdgeVarEquiv_node_imp, propEdgeVarEquiv_child_imp_zero, propEdgeVarEquiv_child_imp_one,
      ← ihα, ← ihβ]

/-- First concrete counterexample formula over $\{x, y, z, \neg, \rightarrow\}$:
$\varphi_1 = (x \to y) \to (z \to x)$. -/
def propCollisionPhi₁ : PropFormula PropVar3 :=
  PropFormula.imp (PropFormula.imp (.var .x) (.var .y))
    (PropFormula.imp (.var .z) (.var .x))

/-- Second concrete counterexample formula over $\{x, y, z, \neg, \rightarrow\}$:
$\varphi_2 = (x \to z) \to (y \to x)$. -/
def propCollisionPhi₂ : PropFormula PropVar3 :=
  PropFormula.imp (PropFormula.imp (.var .x) (.var .z))
    (PropFormula.imp (.var .y) (.var .x))

/-- $\varphi_1$ and $\varphi_2$ are syntactically distinct propositional formulas. -/
theorem propCollisionPhi_ne : propCollisionPhi₁ ≠ propCollisionPhi₂ := by
  intro h
  have h1 := (PropFormula.imp.inj h).1
  have h2 := (PropFormula.imp.inj h1).2
  have h3 := PropFormula.var.inj h2
  cases h3

/-- **Collision of $2 \times 2$ commutative polynomial matrix encodings** over
$M_{2 \times 2}(R[X, Y, Z, N, N_1, I, I_1, I_2])$ for any commutative ring $R$ (in particular
$R = \mathbb{Z}$): the distinct propositional formulas $\varphi_1 = (x \to y) \to (z \to x)$ and
$\varphi_2 = (x \to z) \to (y \to x)$ produce the exact same polynomial matrix
$[\varphi_1] = [\varphi_2]$.

Reason: subtracting $[\varphi_2]$ from $[\varphi_1]$ leaves
$(A(I_1) A(I_2) - A(I_2) A(I_1))([y] - [z]) = 0$, because $[y]_{1,0} = [z]_{1,0} = 0$,
$[y]_{1,1} = [z]_{1,1} = 1$, and $(A(I_1) A(I_2) - A(I_2) A(I_1))(M - N) = 0$ for all $M, N$
with $M_{1,0} = N_{1,0}$ and $M_{1,1} = N_{1,1}$. -/
theorem propCollision_encodeMatrix_eq {R : Type*} [CommRing R] :
    propCollisionPhi₁.encodeMatrix (R := R) = propCollisionPhi₂.encodeMatrix (R := R) := by
  simp only [propCollisionPhi₁, propCollisionPhi₂, PropFormula.encodeMatrix_imp,
    PropFormula.encodeMatrix_var]
  have hcomm :
      (elemMatrixVar (R := R) (PropEdgeVar.impLeft (V := PropVar3)) *
        elemMatrixVar .impRight -
       elemMatrixVar .impRight * elemMatrixVar .impLeft) *
        (elemMatrixVar (.atomVar .y) - elemMatrixVar (.atomVar .z)) = 0 := by
    rw [elemMatrixVar_def, elemMatrixVar_def, commutator_elemMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdiff :
      (elemMatrixVar (R := R) (PropEdgeVar.impNode (V := PropVar3)) +
        elemMatrixVar .impLeft * (elemMatrixVar .impNode +
          elemMatrixVar .impLeft * elemMatrixVar (.atomVar .x) +
          elemMatrixVar .impRight * elemMatrixVar (.atomVar .y)) +
        elemMatrixVar .impRight * (elemMatrixVar .impNode +
          elemMatrixVar .impLeft * elemMatrixVar (.atomVar .z) +
          elemMatrixVar .impRight * elemMatrixVar (.atomVar .x))) -
      (elemMatrixVar (R := R) (PropEdgeVar.impNode (V := PropVar3)) +
        elemMatrixVar .impLeft * (elemMatrixVar .impNode +
          elemMatrixVar .impLeft * elemMatrixVar (.atomVar .x) +
          elemMatrixVar .impRight * elemMatrixVar (.atomVar .z)) +
        elemMatrixVar .impRight * (elemMatrixVar .impNode +
          elemMatrixVar .impLeft * elemMatrixVar (.atomVar .y) +
          elemMatrixVar .impRight * elemMatrixVar (.atomVar .x))) =
      (elemMatrixVar .impLeft * elemMatrixVar .impRight -
       elemMatrixVar .impRight * elemMatrixVar .impLeft) *
        (elemMatrixVar (.atomVar .y) - elemMatrixVar (.atomVar .z)) := by
    noncomm_ring
  exact sub_eq_zero.mp (hdiff.trans hcomm)

/-- Left auxiliary subformula $U = (x \to x) \to x$ of node count $5$. -/
def singleVarU : PropFormula Unit :=
  PropFormula.imp (PropFormula.imp (.var ()) (.var ())) (.var ())

/-- Right auxiliary subformula $V = x \to (x \to x)$ of node count $5$. -/
def singleVarV : PropFormula Unit :=
  PropFormula.imp (.var ()) (PropFormula.imp (.var ()) (.var ()))

/-- First single-variable counterexample formula $(x \to U) \to (V \to x)$. -/
def singleVarCollision₁ : PropFormula Unit :=
  PropFormula.imp (PropFormula.imp (.var ()) singleVarU)
    (PropFormula.imp singleVarV (.var ()))

/-- Second single-variable counterexample formula $(x \to V) \to (U \to x)$. -/
def singleVarCollision₂ : PropFormula Unit :=
  PropFormula.imp (PropFormula.imp (.var ()) singleVarV)
    (PropFormula.imp singleVarU (.var ()))

/-- The two single-variable collision formulas are syntactically distinct. -/
theorem singleVarCollision_ne : singleVarCollision₁ ≠ singleVarCollision₂ := by
  intro h
  have h1 := (PropFormula.imp.inj h).1
  have h2 := (PropFormula.imp.inj h1).2
  cases h2

/-- Even for a single propositional variable `x` and a single binary connective `→`,
`singleVarCollision₁` and `singleVarCollision₂` are distinct formulas with identical $2 \times 2$
polynomial matrix encodings. -/
theorem singleVarCollision_encodeMatrix_eq {R : Type*} [CommRing R] :
    singleVarCollision₁.encodeMatrix (R := R) = singleVarCollision₂.encodeMatrix (R := R) := by
  have h11 : singleVarU.encodeMatrix (R := R) 1 1 = singleVarV.encodeMatrix (R := R) 1 1 := by
    simp only [singleVarU, singleVarV, PropFormula.encodeMatrix_imp, PropFormula.encodeMatrix_var]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hcomm :
      (elemMatrixVar (R := R) (PropEdgeVar.impLeft (V := Unit)) *
        elemMatrixVar .impRight -
       elemMatrixVar .impRight * elemMatrixVar .impLeft) *
        (singleVarU.encodeMatrix (R := R) - singleVarV.encodeMatrix (R := R)) = 0 := by
    rw [elemMatrixVar_def, elemMatrixVar_def, commutator_elemMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
    have h10u : singleVarU.encodeMatrix (R := R) 1 0 = 0 := by
      simp [singleVarU, Matrix.mul_apply, Fin.sum_univ_two]
    have h10v : singleVarV.encodeMatrix (R := R) 1 0 = 0 := by
      simp [singleVarV, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h10u, h10v]
  have hdiff :
      singleVarCollision₁.encodeMatrix (R := R) - singleVarCollision₂.encodeMatrix (R := R) =
        (elemMatrixVar (R := R) (PropEdgeVar.impLeft (V := Unit)) *
          elemMatrixVar .impRight -
         elemMatrixVar .impRight * elemMatrixVar .impLeft) *
          (singleVarU.encodeMatrix (R := R) - singleVarV.encodeMatrix (R := R)) := by
    simp only [singleVarCollision₁, singleVarCollision₂, PropFormula.encodeMatrix_imp,
      PropFormula.encodeMatrix_var]
    noncomm_ring
  exact sub_eq_zero.mp (hdiff.trans hcomm)

/-- **Refutation of Theorem 4.1 for propositional formulas**: over any commutative ring `R`
(in particular `ℤ`), `PropFormula.encodeMatrix` is not injective on `PropFormula PropVar3`. -/
theorem not_propFormula_encodeMatrix_injective {R : Type*} [CommRing R] :
    ¬ Function.Injective (PropFormula.encodeMatrix (V := PropVar3) (R := R)) :=
  fun hinj ↦ propCollisionPhi_ne (hinj (propCollision_encodeMatrix_eq (R := R)))

/-- **Refutation of Theorem 4.1 for general ranked trees**: over any commutative ring `R`
(in particular `ℤ`), `RankedTree.encodeMatrix` is not injective on
`RankedTree (propSignature PropVar3)`. -/
theorem not_rankedTree_encodeMatrix_injective {R : Type*} [CommRing R] :
    ¬ Function.Injective (RankedTree.encodeMatrix (S := propSignature PropVar3) (R := R)) := by
  intro hinj
  apply not_propFormula_encodeMatrix_injective (R := R)
  intro φ ψ h
  apply PropFormula.toRankedTree_injective
  apply hinj
  have hmap :
      (φ.toRankedTree.encodeMatrix (R := R)).map
        (MvPolynomial.rename (propEdgeVarEquiv PropVar3)) =
      (ψ.toRankedTree.encodeMatrix (R := R)).map
        (MvPolynomial.rename (propEdgeVarEquiv PropVar3)) := by
    rw [← PropFormula.encodeMatrix_eq_toRankedTree, ← PropFormula.encodeMatrix_eq_toRankedTree, h]
  ext1 i j
  have hij := congrArg (fun M ↦ M i j) hmap
  simp only [Matrix.map_apply] at hij
  exact MvPolynomial.rename_injective _ (propEdgeVarEquiv PropVar3).injective hij

/-- **Standing-hypothesis non-vacuity witness** for the propositional tree/formula encoding over
`PropVar3`: `(propSignature PropVar3).arity` attains `0`, `1`, and `2`; distinct atomic variables
`x` and `y` have distinct encoding matrices over `ℤ`; and the eight propositional edge variables
$X, Y, Z, N, N_1, I, I_1, I_2$ are pairwise distinct (`List.Nodup`). -/
theorem propFormula_encoding_nonvacuous :
    (∃ c₀ : (propSignature PropVar3).Sym, (propSignature PropVar3).arity c₀ = 0) ∧
    (∃ c₁ : (propSignature PropVar3).Sym, (propSignature PropVar3).arity c₁ = 1) ∧
    (∃ c₂ : (propSignature PropVar3).Sym, (propSignature PropVar3).arity c₂ = 2) ∧
    ((PropFormula.var PropVar3.x).encodeMatrix (R := ℤ) ≠
      (PropFormula.var PropVar3.y).encodeMatrix (R := ℤ)) ∧
    ([PropEdgeVar.atomVar PropVar3.x, .atomVar .y, .atomVar .z, .negNode, .negChild,
      .impNode, .impLeft, .impRight] : List (PropEdgeVar PropVar3)).Nodup := by
  refine ⟨⟨.atom .x, rfl⟩, ⟨.neg, rfl⟩, ⟨.imp, rfl⟩, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M ↦ M 0 0) h
    simp only [PropFormula.encodeMatrix_var, elemMatrixVar_zero_zero] at h00
    cases PropEdgeVar.atomVar.inj (MvPolynomial.X_injective h00)
  · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, PropEdgeVar.atomVar.injEq, not_false_eq_true, and_self]

end Papers.arxiv_2506_21114
