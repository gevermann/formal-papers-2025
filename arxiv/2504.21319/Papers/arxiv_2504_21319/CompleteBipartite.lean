/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, Chanchal Kumar,
   "Combinatorial Identities Using the Matrix Tree Theorem", arXiv:2504.21319,
   https://arxiv.org/abs/2504.21319. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Papers.arxiv_2504_21319.Preliminaries
public import Mathlib.Order.Sum.Order

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spanning Trees and Uprooted Enumeration on Complete Bipartite Graphs (Section 3)

Formalizes the complete bipartite graph results from Section 1 ($K_{m,n}$) and Section 3
of Deepthi–Kumar (`arXiv:2504.21319`):
1. Spanning tree count $|\mathrm{SPT}(K_{m,n})| = m^{n-1} n^{m-1}$ via Schur complement of the
   reduced Laplacian (`det_reducedLapMatrix_completeBipartiteLex`,
   `spanningTreeCount_completeBipartiteLex`, Equation (3.2)).
2. The edge-deleted bipartite subgraphs $G_{m+n}^k = K_{m,n} \setminus \{e_{m+n,i} : m+2-k \le i
   \le m\}$ (`graphKmnSub`) and the bijection $\mathfrak{T}_{m+n}^k \simeq \mathrm{SPT}(G_{m+n}^k;
   \{m+1-k, m+n\})$ (`uprootedSpanningTreeWithMaxChildKmnEquivWithEdge`, Equation (3.3)).
3. Theorem 3.1 (`card_uprootedSpanningTreeWithMaxChild_kmn`):
   $|\mathfrak{T}_{m+n}^k| = m^{n-2} n^{m-k-1} (n-1)^{k-1} (m+n-k)$ for $1 \le k \le m$ and
   $n \ge 1$.
4. The bipartite identity (`sum_uprootedSpanningTreeWithMaxChild_kmn_eq`, Equations (3.1) and
   (3.4)): $m^{n-1} n^{m-1} = \sum_{k=1}^m m^{n-2} n^{m-k-1} (n-1)^{k-1} (m+n-k)$.

## Main declarations

- `completeBipartiteLex`, `det_reducedLapMatrix_completeBipartiteLex`,
  `spanningTreeCount_completeBipartiteLex`
- `graphKmnSub`, `uprootedSpanningTreeWithMaxChildKmnEquivWithEdge`,
  `card_uprootedSpanningTreeWithMaxChild_kmn`, `card_uprootedSpanningTreeWithMaxChild_kmn_nat`
- `sum_uprootedSpanningTreeWithMaxChild_kmn_eq`

## Source correspondence

Corresponds to Section 1 ($K_{m,n}$) and Section 3 of `main.tex`:
- Section 1 ($K_{m,n}$) & Equation (3.2): `completeBipartiteLex`,
  `det_reducedLapMatrix_completeBipartiteLex`, `spanningTreeCount_completeBipartiteLex`.
- Equation (3.3): `graphKmnSub`, `uprootedSpanningTreeWithMaxChildKmnEquivWithEdge`.
- Theorem 3.1: `card_uprootedSpanningTreeWithMaxChild_kmn`,
  `card_uprootedSpanningTreeWithMaxChild_kmn_nat`.
- Equations (3.1) and (3.4): `sum_uprootedSpanningTreeWithMaxChild_kmn_eq`.
-/

public section

open Finset Matrix SimpleGraph Polynomial
open scoped BigOperators

namespace Papers.arxiv_2504_21319

/-! ### 1. Complete Bipartite Graph $K_{m,n}$ on Ordered Vertices (Section 1) -/

section CompleteBipartiteCount

/-- Complete bipartite graph $K_{m,n}$ on the lexicographically ordered vertex set
`Fin m ⊕ₗ Fin n`, where `toLex (Sum.inl i)` ($0 \le i < m$) is ordered before
`toLex (Sum.inr j)` ($0 \le j < n$). -/
@[expose]
def completeBipartiteLex (m n : ℕ) : SimpleGraph (Fin m ⊕ₗ Fin n) :=
  (completeBipartiteGraph (Fin m) (Fin n)).comap ofLex

@[simp]
lemma completeBipartiteLex_adj (m n : ℕ) (u v : Fin m ⊕ₗ Fin n) :
    (completeBipartiteLex m n).Adj u v ↔
      (ofLex u).isLeft ∧ (ofLex v).isRight ∨
        (ofLex u).isRight ∧ (ofLex v).isLeft :=
  Iff.rfl

/-- Computable decidability instance for adjacency in `completeBipartiteLex m n`. -/
scoped instance instDecidableRelCompleteBipartiteLexAdj (m n : ℕ) :
    DecidableRel (completeBipartiteLex m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((ofLex u).isLeft ∧ (ofLex v).isRight ∨
    (ofLex u).isRight ∧ (ofLex v).isLeft))

private lemma completeBipartiteLex_sum_adj_inl (m n : ℕ) (i : Fin m) :
    (∑ v : Fin m ⊕ₗ Fin n, if (completeBipartiteLex m n).Adj (toLex (Sum.inl i)) v then 1 else 0) =
      n := by
  have hnb : (Finset.univ.filter fun v : Fin m ⊕ₗ Fin n ↦
        (completeBipartiteLex m n).Adj (toLex (Sum.inl i)) v) =
      Finset.univ.image (fun j : Fin n ↦ toLex (Sum.inr j)) := by
    ext v
    rcases hv : ofLex v with i' | j'
    · have hv' : v = toLex (Sum.inl i') := by rw [← toLex_ofLex v, hv]
      subst hv'
      simp
    · have hv' : v = toLex (Sum.inr j') := by rw [← toLex_ofLex v, hv]
      subst hv'
      simp
  rw [← Finset.card_filter, hnb,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (toLex.injective h)),
    Finset.card_univ, Fintype.card_fin]

private lemma completeBipartiteLex_sum_adj_inr (m n : ℕ) (j : Fin n) :
    (∑ v : Fin m ⊕ₗ Fin n, if (completeBipartiteLex m n).Adj (toLex (Sum.inr j)) v then 1 else 0) =
      m := by
  have hnb : (Finset.univ.filter fun v : Fin m ⊕ₗ Fin n ↦
        (completeBipartiteLex m n).Adj (toLex (Sum.inr j)) v) =
      Finset.univ.image (fun i : Fin m ↦ toLex (Sum.inl i)) := by
    ext v
    rcases hv : ofLex v with i' | j'
    · have hv' : v = toLex (Sum.inl i') := by rw [← toLex_ofLex v, hv]
      subst hv'
      simp
    · have hv' : v = toLex (Sum.inr j') := by rw [← toLex_ofLex v, hv]
      subst hv'
      simp
  rw [← Finset.card_filter, hnb,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (toLex.injective h)),
    Finset.card_univ, Fintype.card_fin]

private noncomputable def kmnBlockEquiv (m n : ℕ) (hn : 1 ≤ n) :
    Fin m ⊕ Fin (n - 1) ≃ Fin (Fintype.card (Fin m ⊕ₗ Fin n) - 1) :=
  let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
  let f : Fin m ⊕ Fin (n - 1) → Fin m ⊕ₗ Fin n :=
    Sum.elim (fun i ↦ toLex (Sum.inl i)) (fun j ↦ toLex (Sum.inr ⟨j.1, by omega⟩))
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases a with i | j <;> rcases b with i' | j'
    · exact congrArg Sum.inl (Sum.inl.inj (toLex.injective hab))
    · simp [f] at hab
    · simp [f] at hab
    · have hj : (⟨j.1, by omega⟩ : Fin n) = ⟨j'.1, by omega⟩ :=
        Sum.inr.inj (toLex.injective hab)
      exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val (n := n)) hj))
  have hrange_emb : ∀ y : Fin m ⊕ₗ Fin n,
      y ∈ Set.range (SimpleGraph.eraseOrderEmb r) ↔ y ≠ r := by
    intro y
    constructor
    · rintro ⟨k, rfl⟩
      exact SimpleGraph.eraseOrderEmb_ne r k
    · intro hy
      have himg : Finset.univ.image (SimpleGraph.eraseOrderEmb r) = Finset.univ.erase r := by
        convert SimpleGraph.image_eraseOrderEmb r
      have hmem : y ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
      rw [← himg] at hmem
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨k, rfl⟩
  have hf_mem : ∀ x : Fin m ⊕ Fin (n - 1), f x ∈ Set.range (SimpleGraph.eraseOrderEmb r) := by
    intro x
    rw [hrange_emb]
    rcases x with i | j
    · simp [f, r]
    · intro h
      have hj := congrArg (Fin.val (n := n)) (Sum.inr.inj (toLex.injective h))
      dsimp at hj
      omega
  let emb := SimpleGraph.eraseOrderEmb r
  let e_emb := Equiv.ofInjective emb emb.injective
  let g : Fin m ⊕ Fin (n - 1) → Fin (Fintype.card (Fin m ⊕ₗ Fin n) - 1) :=
    fun x ↦ e_emb.symm ⟨f x, hf_mem x⟩
  have hg_apply : ∀ x, emb (g x) = f x := fun x ↦
    Equiv.apply_ofInjective_symm emb.injective ⟨f x, hf_mem x⟩
  Equiv.ofBijective g
    ⟨fun a b hab ↦ hf_inj (by rw [← hg_apply a, ← hg_apply b, hab]),
     fun k ↦ by
      have hne : emb k ≠ r := SimpleGraph.eraseOrderEmb_ne r k
      rcases hy' : ofLex (emb k) with i | j
      · have hfk : f (Sum.inl i) = emb k := by
          dsimp [f]
          exact (congrArg toLex hy').symm.trans (toLex_ofLex (emb k))
        exact ⟨Sum.inl i, emb.injective (by rw [hg_apply, hfk])⟩
      · have hj : j.1 < n - 1 := by
          have hne' : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ hne (by
            exact (toLex_ofLex (emb k)).symm.trans
              (congrArg toLex (hy'.trans (congrArg Sum.inr h))))
          have hval : j.1 ≠ n - 1 := fun h ↦ hne' (Fin.ext h)
          omega
        have hfk : f (Sum.inr ⟨j.1, hj⟩) = emb k := by
          dsimp [f]
          exact (congrArg toLex (hy'.trans (congrArg Sum.inr (Fin.ext rfl)))).symm.trans
            (toLex_ofLex (emb k))
        exact ⟨Sum.inr ⟨j.1, hj⟩, emb.injective (by rw [hg_apply, hfk])⟩⟩

private lemma eraseOrderEmb_kmnBlockEquiv_inl (m n : ℕ) (hn : 1 ≤ n) (i : Fin m) :
    SimpleGraph.eraseOrderEmb (toLex (Sum.inr ⟨n - 1, by omega⟩ : Fin m ⊕ₗ Fin n))
      (kmnBlockEquiv m n hn (Sum.inl i)) = toLex (Sum.inl i) := by
  let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
  change SimpleGraph.eraseOrderEmb r (kmnBlockEquiv m n hn (Sum.inl i)) = toLex (Sum.inl i)
  dsimp only [kmnBlockEquiv, Equiv.ofBijective_apply]
  exact Equiv.apply_ofInjective_symm (SimpleGraph.eraseOrderEmb r).injective _

private lemma eraseOrderEmb_kmnBlockEquiv_inr (m n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    SimpleGraph.eraseOrderEmb (toLex (Sum.inr ⟨n - 1, by omega⟩ : Fin m ⊕ₗ Fin n))
      (kmnBlockEquiv m n hn (Sum.inr j)) = toLex (Sum.inr ⟨j.1, by omega⟩) := by
  let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
  change SimpleGraph.eraseOrderEmb r (kmnBlockEquiv m n hn (Sum.inr j)) =
    toLex (Sum.inr ⟨j.1, by omega⟩)
  dsimp only [kmnBlockEquiv, Equiv.ofBijective_apply]
  exact Equiv.apply_ofInjective_symm (SimpleGraph.eraseOrderEmb r).injective _

private lemma reducedLapMatrix_completeBipartiteLex_submatrix (m n : ℕ) (hn : 1 ≤ n) :
    (reducedLapMatrix ℚ (completeBipartiteLex m n)
        (toLex (Sum.inr ⟨n - 1, by omega⟩))).submatrix
      (kmnBlockEquiv m n hn) (kmnBlockEquiv m n hn) =
      Matrix.fromBlocks
        (Matrix.diagonal (fun _ : Fin m ↦ (n : ℚ)))
        (fun (_ : Fin m) (_ : Fin (n - 1)) ↦ (-1 : ℚ))
        (fun (_ : Fin (n - 1)) (_ : Fin m) ↦ (-1 : ℚ))
        (Matrix.diagonal (fun _ : Fin (n - 1) ↦ (m : ℚ))) := by
  refine Matrix.ext fun a b ↦ ?_
  rcases a with i | j <;> rcases b with i' | j'
  · rw [Matrix.submatrix_apply, reducedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inl, eraseOrderEmb_kmnBlockEquiv_inl]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    by_cases h : i = i'
    · subst h
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix, Matrix.of_apply, SimpleGraph.loopless,
        irrefl, ↓reduceIte, sub_zero, SimpleGraph.degree_eq_sum_if_adj]
      exact_mod_cast completeBipartiteLex_sum_adj_inl m n i
    · have hlex : (toLex (Sum.inl i) : Fin m ⊕ₗ Fin n) ≠ toLex (Sum.inl i') :=
        fun heq ↦ h (Sum.inl.inj (toLex.injective heq))
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, h, hlex]
  · rw [Matrix.submatrix_apply, reducedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inl, eraseOrderEmb_kmnBlockEquiv_inr]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · rw [Matrix.submatrix_apply, reducedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inr, eraseOrderEmb_kmnBlockEquiv_inl]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · rw [Matrix.submatrix_apply, reducedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inr, eraseOrderEmb_kmnBlockEquiv_inr]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    by_cases h : j = j'
    · subst h
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix, Matrix.of_apply, SimpleGraph.loopless,
        irrefl, ↓reduceIte, sub_zero, SimpleGraph.degree_eq_sum_if_adj]
      exact_mod_cast completeBipartiteLex_sum_adj_inr m n ⟨j.1, by omega⟩
    · have hlex : (toLex (Sum.inr ⟨j.1, by omega⟩) : Fin m ⊕ₗ Fin n) ≠
          toLex (Sum.inr ⟨j'.1, by omega⟩) := by
        intro heq
        exact h (Fin.ext (congrArg (Fin.val (n := n))
          (Sum.inr.inj (Equiv.injective (toLex (α := Fin m ⊕ Fin n)) heq))))
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, h, hlex]

/-- **Complete bipartite determinant (Section 1)**: for $m, n \ge 1$ and the top root $r = m + n$,
$\det(\widetilde{L}(K_{m,n})) = m^{n-1} n^{m-1}$. -/
theorem det_reducedLapMatrix_completeBipartiteLex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (reducedLapMatrix ℚ (completeBipartiteLex m n)
      (toLex (Sum.inr ⟨n - 1, by omega⟩))).det =
      (m : ℚ) ^ (n - 1) * (n : ℚ) ^ (m - 1) := by
  let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
  rw [← Matrix.det_submatrix_equiv_self (kmnBlockEquiv m n hn),
    reducedLapMatrix_completeBipartiteLex_submatrix m n hn]
  set D : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ := Matrix.diagonal (fun _ ↦ (m : ℚ))
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  let hinvD : Invertible D :=
    ⟨Matrix.diagonal (fun _ ↦ (m : ℚ)⁻¹),
      by ext j j'; simp [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        inv_mul_cancel₀ hm0],
      by ext j j'; simp [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        mul_inv_cancel₀ hm0]⟩
  let B : Matrix (Fin m) (Fin (n - 1)) ℚ := fun _ _ ↦ -1
  let C' : Matrix (Fin (n - 1)) (Fin m) ℚ := fun _ _ ↦ -1
  change (Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin m ↦ (n : ℚ))) B C' D).det = _
  rw [@Matrix.det_fromBlocks₂₂ _ _ _ _ _ _ _ _
    (Matrix.diagonal (fun _ : Fin m ↦ (n : ℚ))) B C' D hinvD]
  have hdetD : D.det = (m : ℚ) ^ (n - 1) := by
    simp [D]
  have hinv_eq : ⅟D = Matrix.diagonal (fun _ : Fin (n - 1) ↦ (m : ℚ)⁻¹) := rfl
  have hschur : Matrix.diagonal (fun _ : Fin m ↦ (n : ℚ)) -
      B * Matrix.diagonal (fun _ : Fin (n - 1) ↦ (m : ℚ)⁻¹) * C' =
      Matrix.diagonal (fun _ : Fin m ↦ (n : ℚ)) +
        Matrix.vecMulVec (fun _ : Fin m ↦ -(((n - 1 : ℕ) : ℚ) / (m : ℚ)))
          (fun _ : Fin m ↦ (1 : ℚ)) := by
    refine Matrix.ext fun i i' ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [B, C']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hdetD, hinv_eq, hschur, det_diagonal_add_vecMulVec]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ x : Fin m, -(((n - 1 : ℕ) : ℚ) / (m : ℚ)) * 1 *
      (n : ℚ) ^ (Finset.univ.erase x).card) =
      -((n : ℚ) - 1) * (n : ℚ) ^ (m - 1) := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin m)),
        -(((n - 1 : ℕ) : ℚ) / (m : ℚ)) * 1 * (n : ℚ) ^ (Finset.univ.erase x).card =
          -(((n - 1 : ℕ) : ℚ) / (m : ℚ)) * (n : ℚ) ^ (m - 1) := by
      intro x _
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    field_simp [hm0]
  rw [hsum]
  have hpow : (n : ℚ) ^ m = (n : ℚ) * (n : ℚ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [hpow]
  ring

/-- **Spanning tree count of $K_{m,n}$ (Equation (3.2))**:
$|\mathrm{SPT}(K_{m,n})| = m^{n-1} n^{m-1}$ for $m, n \ge 1$. -/
theorem spanningTreeCount_completeBipartiteLex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteLex m n).spanningTreeCount = m ^ (n - 1) * n ^ (m - 1) := by
  have hq : ((completeBipartiteLex m n).spanningTreeCount : ℚ) =
      ((m ^ (n - 1) * n ^ (m - 1) : ℕ) : ℚ) := by
    rw [← det_reducedLapMatrix_eq_spanningTreeCount ℚ (completeBipartiteLex m n)
        (toLex (Sum.inr ⟨n - 1, by omega⟩)),
      det_reducedLapMatrix_completeBipartiteLex hm hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  exact_mod_cast hq

end CompleteBipartiteCount

/-! ### 2. Highest-Child Enumeration on $K_{m,n}$ (Section 3) -/

section RootedKmn

/-- The subgraph $G_{m+n}^k = K_{m,n} \setminus \{e_{m+n, i} : m+2-k \le i \le m\}$ of Section 3
(0-indexed: deleting edges between the top root `toLex (Sum.inr ⟨n - 1, _⟩)` and
`toLex (Sum.inl i)` with `m + 1 - k ≤ i.1`). -/
@[expose]
def graphKmnSub (m n k : ℕ) (hn : 1 ≤ n) : SimpleGraph (Fin m ⊕ₗ Fin n) :=
  (completeBipartiteLex m n).deleteEdges
    {s(toLex (Sum.inr ⟨n - 1, by omega⟩), toLex (Sum.inl i)) |
      (i : Fin m) (_ : m + 1 - k ≤ i.1)}

/-- **Equation (3.3)**: for $1 \le k \le m$ and $n \ge 1$, uprooted spanning trees of
$K_{m,n}$ rooted at $m + n$ whose highest child is $m + 1 - k$ (0-indexed `toLex (Sum.inl
⟨m - k, _⟩)`) correspond bijectively to spanning trees of $G_{m+n}^k$ containing the edge
$e = \{m+1-k, m+n\}$. -/
def uprootedSpanningTreeWithMaxChildKmnEquivWithEdge (m n k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hn : 1 ≤ n) :
    UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n)
        (toLex (Sum.inr ⟨n - 1, by omega⟩)) (toLex (Sum.inl ⟨m - k, by omega⟩)) ≃
      spanningTreesWithEdge (graphKmnSub m n k hn)
        s(toLex (Sum.inl ⟨m - k, by omega⟩), toLex (Sum.inr ⟨n - 1, by omega⟩)) :=
  have hG : (completeBipartiteLex m n).deleteEdges
      {e : Sym2 (Fin m ⊕ₗ Fin n) | ∃ v : Fin m ⊕ₗ Fin n,
        (toLex (Sum.inl ⟨m - k, by omega⟩) : Fin m ⊕ₗ Fin n) < v ∧
          v ≠ toLex (Sum.inr ⟨n - 1, by omega⟩) ∧
          e = s(toLex (Sum.inr ⟨n - 1, by omega⟩), v)} =
      graphKmnSub m n k hn := by
    ext u v
    simp only [graphKmnSub, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
      Sym2.eq_iff, and_congr_right_iff, not_exists, not_and]
    intro hadj
    constructor
    · rintro h i hi (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h (toLex (Sum.inl i)) (Sum.Lex.inl_lt_inl_iff.mpr (Fin.mk_lt_mk.mpr (by omega)))
          (by simp) (Or.inl ⟨rfl, rfl⟩)
      · exact h (toLex (Sum.inl i)) (Sum.Lex.inl_lt_inl_iff.mpr (Fin.mk_lt_mk.mpr (by omega)))
          (by simp) (Or.inr ⟨rfl, rfl⟩)
    · rintro h w hlt hne heq
      rcases hw : ofLex w with i | j
      · have hw' : w = toLex (Sum.inl i) := by rw [← toLex_ofLex w, hw]
        subst hw'
        have hilt : (⟨m - k, by omega⟩ : Fin m) < i := Sum.Lex.inl_lt_inl_iff.mp hlt
        rw [Fin.lt_def] at hilt
        dsimp only at hilt
        exact h i (by omega)
          (heq.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩))
      · have hw' : w = toLex (Sum.inr j) := by rw [← toLex_ofLex w, hw]
        subst hw'
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp at hadj
        · simp at hadj
  have he : s((toLex (Sum.inr ⟨n - 1, by omega⟩) : Fin m ⊕ₗ Fin n),
      toLex (Sum.inl ⟨m - k, by omega⟩)) =
      s(toLex (Sum.inl ⟨m - k, by omega⟩), toLex (Sum.inr ⟨n - 1, by omega⟩)) :=
    Sym2.eq_swap
  (uprootedSpanningTreeWithMaxChildEquivWithEdge (completeBipartiteLex m n)
    (r := toLex (Sum.inr ⟨n - 1, by omega⟩)) (c₀ := toLex (Sum.inl ⟨m - k, by omega⟩))
    (by simp)).trans (Equiv.cast (by rw [hG, he]))

private lemma graphKmnSub_degree_inl (m n k : ℕ) (hkm : k ≤ m) (hn : 1 ≤ n)
    (i : Fin m) [DecidableRel (graphKmnSub m n k hn).Adj] :
    (graphKmnSub m n k hn).degree (toLex (Sum.inl i)) =
      if i.1 ≤ m - k then n else n - 1 := by
  let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
  have hdeg_g : (graphKmnSub m n k hn).degree (toLex (Sum.inl i)) =
      ∑ v : Fin m ⊕ₗ Fin n, if (graphKmnSub m n k hn).Adj (toLex (Sum.inl i)) v then 1 else 0 := by
    convert SimpleGraph.degree_eq_sum_if_adj (graphKmnSub m n k hn) (toLex (Sum.inl i))
  by_cases hi : i.1 ≤ m - k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    calc (graphKmnSub m n k hn).degree (toLex (Sum.inl i))
        = ∑ v : Fin m ⊕ₗ Fin n,
            if (graphKmnSub m n k hn).Adj (toLex (Sum.inl i)) v then 1 else 0 := hdeg_g
      _ = ∑ v : Fin m ⊕ₗ Fin n,
            if (completeBipartiteLex m n).Adj (toLex (Sum.inl i)) v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ if_congr ?_ rfl rfl
          simp only [graphKmnSub, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
            Sym2.eq_iff, and_iff_left_iff_imp]
          rintro hadj ⟨i', hi', ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · simp at h1
          · have hieq : i = i' := Sum.inl.inj (toLex.injective h2.symm)
            subst hieq
            omega
      _ = n := completeBipartiteLex_sum_adj_inl m n i
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hdeg_g,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hfull : ∑ v : Fin m ⊕ₗ Fin n,
        (if (completeBipartiteLex m n).Adj (toLex (Sum.inl i)) v then 1 else 0) = n :=
      completeBipartiteLex_sum_adj_inl m n i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hfull
    have hr1 : ¬(graphKmnSub m n k hn).Adj (toLex (Sum.inl i)) r := by
      simp only [graphKmnSub, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
        Sym2.eq_iff, not_and, not_not, r]
      intro _
      exact ⟨i, by omega, Or.inr ⟨trivial, rfl⟩⟩
    have hr2 : (completeBipartiteLex m n).Adj (toLex (Sum.inl i)) r := by
      simp [r]
    have hrest : ∑ v ∈ Finset.univ.erase r,
        (if (graphKmnSub m n k hn).Adj (toLex (Sum.inl i)) v then 1 else 0) =
        ∑ v ∈ Finset.univ.erase r,
          (if (completeBipartiteLex m n).Adj (toLex (Sum.inl i)) v then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ if_congr ?_ rfl rfl
      have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
      simp only [graphKmnSub, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
        Sym2.eq_iff, and_iff_left_iff_imp]
      rintro _ ⟨i', _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · simp at h1
      · exact hvr h1.symm
    simp only [hr1, hr2, ↓reduceIte, hrest, zero_add] at hfull ⊢
    omega

private lemma graphKmnSub_degree_inr (m n k : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1))
    [DecidableRel (graphKmnSub m n k hn).Adj] :
    (graphKmnSub m n k hn).degree (toLex (Sum.inr ⟨j.1, by omega⟩)) = m := by
  have hdeg_g : (graphKmnSub m n k hn).degree (toLex (Sum.inr ⟨j.1, by omega⟩)) =
      ∑ v : Fin m ⊕ₗ Fin n,
        if (graphKmnSub m n k hn).Adj (toLex (Sum.inr ⟨j.1, by omega⟩)) v then 1 else 0 := by
    convert SimpleGraph.degree_eq_sum_if_adj
      (graphKmnSub m n k hn) (toLex (Sum.inr ⟨j.1, by omega⟩))
  calc (graphKmnSub m n k hn).degree (toLex (Sum.inr ⟨j.1, by omega⟩))
      = ∑ v : Fin m ⊕ₗ Fin n,
          if (graphKmnSub m n k hn).Adj (toLex (Sum.inr ⟨j.1, by omega⟩)) v then 1 else 0 := hdeg_g
    _ = ∑ v : Fin m ⊕ₗ Fin n,
          if (completeBipartiteLex m n).Adj (toLex (Sum.inr ⟨j.1, by omega⟩)) v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ if_congr ?_ rfl rfl
        simp only [graphKmnSub, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
          Sym2.eq_iff, and_iff_left_iff_imp]
        rintro hadj ⟨i', _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · have hj := congrArg Fin.val (Sum.inr.inj (toLex.injective h1))
          dsimp at hj
          omega
        · simp at h2
    _ = m := completeBipartiteLex_sum_adj_inr m n ⟨j.1, by omega⟩

private lemma reducedEdgeWeightedLapMatrix_graphKmnSub_submatrix
    (m n k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hn : 1 ≤ n) :
    let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
    let i₀ : Fin m := ⟨m - k, by omega⟩
    let d : Fin m → ℚ := fun i ↦ if i.1 < m - k then (n : ℚ) else (n : ℚ) - 1
    let dX : Fin m → ℚ[X] := fun i ↦ C (d i) + if i = i₀ then X else 0
    (reducedEdgeWeightedLapMatrix ℚ[X] (graphKmnSub m n k hn)
        (toLex (Sum.inl i₀)) r Polynomial.X r).submatrix
      (kmnBlockEquiv m n hn) (kmnBlockEquiv m n hn) =
      Matrix.fromBlocks
        (Matrix.diagonal dX)
        (fun (_ : Fin m) (_ : Fin (n - 1)) ↦ (-1 : ℚ[X]))
        (fun (_ : Fin (n - 1)) (_ : Fin m) ↦ (-1 : ℚ[X]))
        (Matrix.diagonal (fun _ : Fin (n - 1) ↦ C (m : ℚ))) := by
  classical
  intro r i₀ d dX
  have hadj_e : (graphKmnSub m n k hn).Adj (toLex (Sum.inl i₀)) r := by
    simp only [graphKmnSub, SimpleGraph.deleteEdges_adj, completeBipartiteLex_adj, ofLex_toLex,
      Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isRight_inl, Sum.isLeft_inr,
      Set.mem_ofPred_eq, Sym2.eq_iff, not_exists, true_and, r, i₀]
    refine ⟨Or.inl trivial, fun i' hi' h ↦ ?_⟩
    rcases h with ⟨h1, _⟩ | h2
    · simp at h1
    · have hieq := congrArg (Fin.val (n := m)) (Sum.inl.inj (toLex.injective h2))
      dsimp at hieq
      omega
  have hlap_one := edgeWeightedLapMatrix_one ℚ[X] (graphKmnSub m n k hn) hadj_e
  rw [edgeWeightedLapMatrix_def] at hlap_one
  simp only [one_smul] at hlap_one
  have hdel_lap : ((graphKmnSub m n k hn).deleteEdges {s(toLex (Sum.inl i₀), r)}).lapMatrix ℚ[X] =
      (graphKmnSub m n k hn).lapMatrix ℚ[X] -
        (SimpleGraph.fromEdgeSet {s(toLex (Sum.inl i₀), r)}).lapMatrix ℚ[X] :=
    eq_sub_of_add_eq hlap_one
  have hentry : ∀ u v : Fin m ⊕ₗ Fin n, u ≠ r → v ≠ r →
      edgeWeightedLapMatrix ℚ[X] (graphKmnSub m n k hn) (toLex (Sum.inl i₀)) r Polynomial.X u v =
        (graphKmnSub m n k hn).lapMatrix ℚ[X] u v +
          (if u = toLex (Sum.inl i₀) ∧ v = toLex (Sum.inl i₀) then Polynomial.X - 1 else 0) := by
    intro u v hur hvr
    rw [edgeWeightedLapMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hdel_lap, Matrix.sub_apply]
    have hfrom : (SimpleGraph.fromEdgeSet {s(toLex (Sum.inl i₀), r)}).lapMatrix ℚ[X] u v =
        if u = toLex (Sum.inl i₀) ∧ v = toLex (Sum.inl i₀) then 1 else 0 := by
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      have hadj_f : ∀ x y : Fin m ⊕ₗ Fin n,
          (SimpleGraph.fromEdgeSet {s(toLex (Sum.inl i₀), r)}).Adj x y ↔
            (x = toLex (Sum.inl i₀) ∧ y = r) ∨ (x = r ∧ y = toLex (Sum.inl i₀)) := by
        intro x y
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
        constructor
        · exact fun h ↦ h.1
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨Or.inl ⟨rfl, rfl⟩, by simp [r]⟩
          · exact ⟨Or.inr ⟨rfl, rfl⟩, by simp [r]⟩
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), SimpleGraph.degree_eq_sum_if_adj]
        simp only [hadj_f, hvr, and_false]
        by_cases hu0 : u = toLex (Sum.inl i₀)
        · subst hu0
          simp
        · simp [hu0]
      · simp only [huv, ↓reduceIte, zero_sub, hadj_f, hur, hvr, and_false]
        by_cases hu0 : u = toLex (Sum.inl i₀)
        · subst hu0
          simp [Ne.symm huv]
        · simp [hu0]
    rw [hfrom]
    split_ifs <;> ring
  refine Matrix.ext fun a b ↦ ?_
  rcases a with i | j <;> rcases b with i' | j'
  · rw [Matrix.submatrix_apply, reducedEdgeWeightedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inl, eraseOrderEmb_kmnBlockEquiv_inl,
      hentry _ _ (by simp [r]) (by simp [r])]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, toLex.injective.eq_iff, Sum.inl.injEq]
    by_cases h : i = i'
    · subst h
      simp only [↓reduceIte, and_self, SimpleGraph.loopless, irrefl, sub_zero]
      rw [graphKmnSub_degree_inl m n k hkm hn i]
      dsimp only [dX, d, i₀]
      by_cases hi0 : i = ⟨m - k, by omega⟩
      · subst hi0
        simp only [le_refl, ↓reduceIte, lt_self_iff_false, map_sub, map_natCast, map_one]
        ring
      · have hval : i.1 ≠ m - k := fun hv ↦ hi0 (Fin.ext hv)
        simp only [hi0, ↓reduceIte, add_zero]
        split_ifs with hle hlt
        · simp
        · omega
        · omega
        · simp [Nat.cast_sub hn]
    · have hadj_ff : ¬(graphKmnSub m n k hn).Adj (toLex (Sum.inl i)) (toLex (Sum.inl i')) := by
        simp [graphKmnSub]
      have hand : ¬(i = i₀ ∧ i' = i₀) := fun ⟨h1, h2⟩ ↦ h (h1.trans h2.symm)
      simp [h, hand, hadj_ff]
  · rw [Matrix.submatrix_apply, reducedEdgeWeightedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inl, eraseOrderEmb_kmnBlockEquiv_inr,
      hentry _ _ (by simp [r])
        (by simp only [r, ne_eq, toLex.injective.eq_iff, Sum.inr.injEq, Fin.ext_iff]; omega)]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hne : (toLex (Sum.inl i) : Fin m ⊕ₗ Fin n) ≠ toLex (Sum.inr ⟨j'.1, by omega⟩) := by
      simp
    have hadj_tt : (graphKmnSub m n k hn).Adj
        (toLex (Sum.inl i)) (toLex (Sum.inr ⟨j'.1, by omega⟩)) := by
      rw [graphKmnSub, SimpleGraph.deleteEdges_adj]
      refine ⟨by simp, ?_⟩
      rintro ⟨i'', _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
      · simp at h1
      · have hj := congrArg (Fin.val (n := n)) (Sum.inr.inj (toLex.injective h2))
        dsimp at hj
        omega
    simp [hne, hadj_tt]
  · rw [Matrix.submatrix_apply, reducedEdgeWeightedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inr, eraseOrderEmb_kmnBlockEquiv_inl,
      hentry _ _
        (by simp only [r, ne_eq, toLex.injective.eq_iff, Sum.inr.injEq, Fin.ext_iff]; omega)
        (by simp [r])]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hne : (toLex (Sum.inr ⟨j.1, by omega⟩) : Fin m ⊕ₗ Fin n) ≠ toLex (Sum.inl i') := by
      simp
    have hadj_tt : (graphKmnSub m n k hn).Adj
        (toLex (Sum.inr ⟨j.1, by omega⟩)) (toLex (Sum.inl i')) := by
      rw [graphKmnSub, SimpleGraph.deleteEdges_adj]
      refine ⟨by simp, ?_⟩
      rintro ⟨i'', _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hj := congrArg (Fin.val (n := n)) (Sum.inr.inj (toLex.injective h1))
        dsimp at hj
        omega
      · simp at h2
    simp [hne, hadj_tt]
  · rw [Matrix.submatrix_apply, reducedEdgeWeightedLapMatrix_def, Matrix.submatrix_apply,
      eraseOrderEmb_kmnBlockEquiv_inr, eraseOrderEmb_kmnBlockEquiv_inr,
      hentry _ _
        (by simp only [r, ne_eq, toLex.injective.eq_iff, Sum.inr.injEq, Fin.ext_iff]; omega)
        (by simp only [r, ne_eq, toLex.injective.eq_iff, Sum.inr.injEq, Fin.ext_iff]; omega)]
    dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, toLex.injective.eq_iff, reduceCtorEq,
      and_self, ↓reduceIte, add_zero]
    by_cases h : j = j'
    · subst h
      simp [graphKmnSub_degree_inr]
    · have hjne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨j'.1, by omega⟩ := fun heq ↦
        h (Fin.ext (congrArg (Fin.val (n := n)) heq))
      have hadj_ff : ¬(graphKmnSub m n k hn).Adj
          (toLex (Sum.inr ⟨j.1, by omega⟩)) (toLex (Sum.inr ⟨j'.1, by omega⟩)) := by
        simp [graphKmnSub]
      simp [h, hjne, hadj_ff]

/-- **Theorem 3.1**: for $m \ge 1$, $n \ge 1$, and $1 \le k \le m$, the
number of uprooted spanning trees of $K_{m,n}$ with root $m + n$ and highest child $m + 1 - k$
satisfies
$|\mathfrak{T}_{m+n}^k| = m^{n-2} n^{m-k-1} (n-1)^{k-1} (m+n-k)$. -/
theorem card_uprootedSpanningTreeWithMaxChild_kmn {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hn : 1 ≤ n) :
    (Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n)
        (toLex (Sum.inr ⟨n - 1, by omega⟩)) (toLex (Sum.inl ⟨m - k, by omega⟩))) : ℚ) =
      (m : ℚ) ^ ((n : ℤ) - 2) * (n : ℚ) ^ ((m : ℤ) - (k : ℤ) - 1) *
        ((n : ℚ) - 1) ^ ((k : ℤ) - 1) * ((m : ℚ) + (n : ℚ) - (k : ℚ)) := by
  let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
  let i₀ : Fin m := ⟨m - k, by omega⟩
  have hadj_e : (graphKmnSub m n k (by omega)).Adj (toLex (Sum.inl i₀)) r := by
    simp only [graphKmnSub, SimpleGraph.deleteEdges_adj, completeBipartiteLex_adj, ofLex_toLex,
      Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isRight_inl, Sum.isLeft_inr,
      Set.mem_ofPred_eq, Sym2.eq_iff, not_exists, true_and, r, i₀]
    refine ⟨Or.inl trivial, fun i' hi' h ↦ ?_⟩
    rcases h with ⟨h1, _⟩ | h2
    · simp at h1
    · have hieq := congrArg (Fin.val (n := m)) (Sum.inl.inj (toLex.injective h2))
      dsimp at hieq
      omega
  have hcard_eq : (Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r
      (toLex (Sum.inl i₀))) : ℚ) =
      (reducedEdgeWeightedLapMatrix ℚ[X] (graphKmnSub m n k (by omega))
        (toLex (Sum.inl i₀)) r Polynomial.X r).det.coeff 1 := by
    have hcongr : Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r
        (toLex (Sum.inl i₀))) =
        Nat.card (spanningTreesWithEdge (graphKmnSub m n k (by omega))
          s(toLex (Sum.inl i₀), r)) :=
      Nat.card_congr (uprootedSpanningTreeWithMaxChildKmnEquivWithEdge m n k hk1 hkm (by omega))
    have hint := coeff_one_det_reducedEdgeWeightedLapMatrix
      (graphKmnSub m n k (by omega)) hadj_e r
    have hq_int : (Nat.card (spanningTreesWithEdge (graphKmnSub m n k (by omega))
        s(toLex (Sum.inl i₀), r)) : ℚ) =
        (((reducedEdgeWeightedLapMatrix ℤ[X] (graphKmnSub m n k (by omega))
          (toLex (Sum.inl i₀)) r Polynomial.X r).det.coeff 1 : ℤ) : ℚ) := by
      exact_mod_cast hint.symm
    let φ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
    have hmap : RingHom.mapMatrix φ
        (reducedEdgeWeightedLapMatrix ℤ[X] (graphKmnSub m n k (by omega))
          (toLex (Sum.inl i₀)) r Polynomial.X r) =
        reducedEdgeWeightedLapMatrix ℚ[X] (graphKmnSub m n k (by omega))
          (toLex (Sum.inl i₀)) r Polynomial.X r := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, reducedEdgeWeightedLapMatrix_def,
        edgeWeightedLapMatrix_def, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, φ, Polynomial.coe_mapRingHom, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp [Polynomial.map_X]
    rw [hcongr, hq_int, ← hmap, ← RingHom.map_det φ]
    dsimp only [φ]
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Int.coe_castRingHom]
  rw [hcard_eq, ← Matrix.det_submatrix_equiv_self (kmnBlockEquiv m n (by omega)),
    reducedEdgeWeightedLapMatrix_graphKmnSub_submatrix m n k hk1 hkm (by omega)]
  set d : Fin m → ℚ := fun i ↦ if i.1 < m - k then (n : ℚ) else (n : ℚ) - 1
  set dX : Fin m → ℚ[X] := fun i ↦ C (d i) + if i = i₀ then X else 0
  set D : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ[X] := Matrix.diagonal (fun _ ↦ C (m : ℚ))
  have hm1 : 1 ≤ m := by omega
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  let hinvD : Invertible D :=
    ⟨Matrix.diagonal (fun _ ↦ C (m : ℚ)⁻¹),
      by
        refine Matrix.ext fun j j' ↦ ?_
        simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
          mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases h : j = j'
        · subst h
          simp only [↓reduceIte, ← map_mul, inv_mul_cancel₀ hm0, map_one]
        · simp only [h, ↓reduceIte],
      by
        refine Matrix.ext fun j j' ↦ ?_
        simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
          mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases h : j = j'
        · subst h
          simp only [↓reduceIte, ← map_mul, mul_inv_cancel₀ hm0, map_one]
        · simp only [h, ↓reduceIte]⟩
  let B : Matrix (Fin m) (Fin (n - 1)) ℚ[X] := fun _ _ ↦ -1
  let C' : Matrix (Fin (n - 1)) (Fin m) ℚ[X] := fun _ _ ↦ -1
  change (Matrix.fromBlocks (Matrix.diagonal dX) B C' D).det.coeff 1 = _
  rw [@Matrix.det_fromBlocks₂₂ _ _ _ _ _ _ _ _ (Matrix.diagonal dX) B C' D hinvD]
  have hdetD : D.det = C ((m : ℚ) ^ (n - 1)) := by
    simp [D]
  set c : ℚ := ((n : ℚ) - 1) / (m : ℚ)
  have hschur : Matrix.diagonal dX -
      B * Matrix.diagonal (fun _ : Fin (n - 1) ↦ C (m : ℚ)⁻¹) * C' =
      Matrix.diagonal dX - Matrix.vecMulVec (fun _ : Fin m ↦ C c) (fun _ : Fin m ↦ (1 : ℚ[X])) := by
    refine Matrix.ext fun i i' ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [B, C', c]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : C (((n - 1 : ℕ) : ℚ) / (m : ℚ)) = C (((n : ℚ) - 1) / (m : ℚ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← hcast, div_eq_mul_inv, map_mul, map_natCast]
    ring
  change (D.det * (Matrix.diagonal dX -
      B * Matrix.diagonal (fun _ : Fin (n - 1) ↦ C (m : ℚ)⁻¹) * C').det).coeff 1 = _
  rw [hdetD, hschur, Polynomial.coeff_C_mul, coeff_one_det_diagonal_add_single_X_sub_const]
  let s₁ : Finset (Fin m) := (Finset.univ.erase i₀).filter (fun j ↦ j.1 < m - k)
  let s₂ : Finset (Fin m) := (Finset.univ.erase i₀).filter (fun j ↦ ¬j.1 < m - k)
  have hs_union : s₁ ∪ s₂ = Finset.univ.erase i₀ := Finset.filter_union_filter_not_eq _ _
  have hs_disj : Disjoint s₁ s₂ := Finset.disjoint_filter_filter_not _ _ _
  have hs1_card : s₁.card = m - k := by
    have hbij : s₁ = Finset.univ.image
        (fun t : Fin (m - k) ↦ (⟨t.1, by omega⟩ : Fin m)) := by
      ext j
      simp only [s₁, i₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_image]
      constructor
      · rintro ⟨_, hlt⟩
        exact ⟨⟨j.1, hlt⟩, trivial, Fin.ext rfl⟩
      · rintro ⟨t, _, rfl⟩
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, t.2⟩
    rw [hbij]
    exact (Finset.card_image_of_injective
        (f := fun t : Fin (m - k) ↦ (⟨t.1, by omega⟩ : Fin m)) Finset.univ
        (fun a b h ↦ by dsimp only at h; exact Fin.ext (congrArg (Fin.val (n := m)) h))).trans
      (Finset.card_fin (m - k))
  have hs2_card : s₂.card = k - 1 := by
    have htot := Finset.card_union_of_disjoint hs_disj
    rw [hs_union, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, hs1_card] at htot
    omega
  have hd_s1 : ∀ j ∈ s₁, d j = (n : ℚ) := by
    intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    simp [d, hlt]
  have hd_s2 : ∀ j ∈ s₂, d j = (n : ℚ) - 1 := by
    intro j hj
    have hnlt := (Finset.mem_filter.mp hj).2
    simp [d, hnlt]
  have hP0 : (∏ j ∈ Finset.univ.erase i₀, d j) =
      (n : ℚ) ^ (m - k) * ((n : ℚ) - 1) ^ (k - 1) := by
    rw [← hs_union, Finset.prod_union hs_disj, Finset.prod_congr rfl hd_s1,
      Finset.prod_congr rfl hd_s2, Finset.prod_const, Finset.prod_const, hs1_card, hs2_card]
  by_cases hn2 : 2 ≤ n
  · have hn1 : (n : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
      linarith
    set P : ℚ := (n : ℚ) ^ ((m : ℤ) - (k : ℤ) - 1)
    set Q : ℚ := ((n : ℚ) - 1) ^ ((k : ℤ) - 2)
    have hpow_n0 : (n : ℚ) ^ (m - k) = (n : ℚ) * P := by
      dsimp only [P]
      rw [← zpow_natCast (n : ℚ) (m - k),
        show ((m - k : ℕ) : ℤ) = ((m : ℤ) - (k : ℤ) - 1) + 1 by zify [hkm]; omega,
        zpow_add_one₀ hn0]
      ring
    have hpow_q1 : ((n : ℚ) - 1) ^ (k - 1) = ((n : ℚ) - 1) * Q := by
      dsimp only [Q]
      rw [← zpow_natCast ((n : ℚ) - 1) (k - 1),
        show ((k - 1 : ℕ) : ℤ) = ((k : ℤ) - 2) + 1 by zify [hk1]; omega,
        zpow_add_one₀ hn1]
      ring
    have hpow_qz : ((n : ℚ) - 1) ^ ((k : ℤ) - 1) = ((n : ℚ) - 1) * Q := by
      dsimp only [Q]
      rw [show ((k : ℤ) - 1) = ((k : ℤ) - 2) + 1 by omega, zpow_add_one₀ hn1]
      ring
    have hpow_m : (m : ℚ) ^ (n - 1) = (m : ℚ) * (m : ℚ) ^ ((n : ℤ) - 2) := by
      rw [← zpow_natCast (m : ℚ) (n - 1),
        show ((n - 1 : ℕ) : ℤ) = ((n : ℤ) - 2) + 1 by zify [(by omega : 1 ≤ n)]; omega,
        zpow_add_one₀ hm0]
      ring
    have hS1 : (∑ i ∈ s₁, ∏ j ∈ (Finset.univ.erase i₀).erase i, d j) =
        ((m : ℚ) - (k : ℚ)) * P * ((n : ℚ) - 1) ^ (k - 1) := by
      by_cases hmk : m = k
      · subst hmk
        have hs1_empty : s₁ = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [hs1_empty]
      · have herase_s1 : ∀ i ∈ s₁, (∏ j ∈ (Finset.univ.erase i₀).erase i, d j) =
            P * ((n : ℚ) - 1) ^ (k - 1) := by
          intro i hi
          have hdisj' : Disjoint (s₁.erase i) s₂ := hs_disj.mono_left (Finset.erase_subset _ _)
          have hunion' : (s₁.erase i) ∪ s₂ = (Finset.univ.erase i₀).erase i := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_union, ← hs_union]
            by_cases hxi : x = i
            · subst x
              have hnot : i ∉ s₂ := Finset.disjoint_left.mp hs_disj hi
              simp [hi, hnot]
            · simp [hxi]
          rw [← hunion', Finset.prod_union hdisj',
            Finset.prod_congr rfl (fun j hj ↦ hd_s1 j (Finset.mem_of_mem_erase hj)),
            Finset.prod_congr rfl hd_s2, Finset.prod_const, Finset.prod_const,
            Finset.card_erase_of_mem hi, hs1_card, hs2_card]
          congr 1
          dsimp only [P]
          rw [← zpow_natCast (n : ℚ) (m - k - 1)]
          congr 1
          have h1 : 1 ≤ m - k := by omega
          zify [hkm, h1]
        rw [Finset.sum_congr rfl herase_s1, Finset.sum_const, hs1_card, nsmul_eq_mul,
          Nat.cast_sub hkm]
        ring
    have hS2 : (∑ i ∈ s₂, ∏ j ∈ (Finset.univ.erase i₀).erase i, d j) =
        ((k : ℚ) - 1) * (n : ℚ) ^ (m - k) * Q := by
      by_cases hk_one : k = 1
      · subst hk_one
        have hs2_empty : s₂ = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [hs2_empty]
      · have herase_s2 : ∀ i ∈ s₂, (∏ j ∈ (Finset.univ.erase i₀).erase i, d j) =
            (n : ℚ) ^ (m - k) * Q := by
          intro i hi
          have hdisj' : Disjoint s₁ (s₂.erase i) := hs_disj.mono_right (Finset.erase_subset _ _)
          have hunion' : s₁ ∪ (s₂.erase i) = (Finset.univ.erase i₀).erase i := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_union, ← hs_union]
            by_cases hxi : x = i
            · subst x
              have hnot : i ∉ s₁ := Finset.disjoint_right.mp hs_disj hi
              simp [hi, hnot]
            · simp [hxi]
          rw [← hunion', Finset.prod_union hdisj',
            Finset.prod_congr rfl hd_s1,
            Finset.prod_congr rfl (fun j hj ↦ hd_s2 j (Finset.mem_of_mem_erase hj)),
            Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem hi, hs1_card, hs2_card]
          congr 1
          dsimp only [Q]
          rw [← zpow_natCast ((n : ℚ) - 1) (k - 1 - 1)]
          congr 1
          have h1 : 1 ≤ k - 1 := by omega
          zify [hk1, h1]
          omega
        rw [Finset.sum_congr rfl herase_s2, Finset.sum_const, hs2_card, nsmul_eq_mul,
          Nat.cast_sub hk1, Nat.cast_one]
        ring
    have hS0 : (∑ i ∈ Finset.univ.erase i₀, ∏ j ∈ (Finset.univ.erase i₀).erase i, d j) =
        ((m : ℚ) - (k : ℚ)) * P * ((n : ℚ) - 1) ^ (k - 1) +
          ((k : ℚ) - 1) * (n : ℚ) ^ (m - k) * Q := by
      rw [← hs_union, Finset.sum_union hs_disj, hs_union, hS1, hS2]
    rw [hP0, hS0, hpow_n0, hpow_q1, hpow_qz, hpow_m]
    dsimp only [c]
    generalize P = p, Q = q, (m : ℚ) ^ ((n : ℤ) - 2) = rm
    field_simp [hm0]
    ring
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    rw [hP0, Nat.sub_self, pow_zero, one_mul]
    dsimp only [c]
    simp only [Nat.cast_one, sub_self, zero_div, zero_mul, sub_zero, one_pow, _root_.one_zpow,
      one_mul]
    by_cases hk_eq : k = 1
    · subst hk_eq
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, sub_self, zpow_zero, mul_one,
        add_sub_cancel_right]
      rw [show (1 : ℤ) - 2 = -1 by ring, _root_.zpow_neg_one, inv_mul_cancel₀ hm0]
    · have hk2 : 2 ≤ k := by omega
      have hpow1 : (0 : ℚ) ^ (k - 1) = 0 := zero_pow (by omega)
      have hpow2 : (0 : ℚ) ^ ((k : ℤ) - 1) = 0 := zero_zpow _ (by omega)
      rw [hpow1, hpow2]
      ring

/-- Natural-number form of **Theorem 3.1** in the interior range $1 \le k < m$ and $n \ge 2$
(where all exponents $n - 2$, $m - k - 1$, and $k - 1$ are non-negative as natural numbers;
for $n = 1$ or $k = m$ where $n - 2$ or $m - k - 1$ becomes negative, see
`card_uprootedSpanningTreeWithMaxChild_kmn`). -/
theorem card_uprootedSpanningTreeWithMaxChild_kmn_nat {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (hn : 2 ≤ n) :
    Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n)
        (toLex (Sum.inr ⟨n - 1, by omega⟩)) (toLex (Sum.inl ⟨m - k, by omega⟩))) =
      m ^ (n - 2) * n ^ (m - k - 1) * (n - 1) ^ (k - 1) * (m + n - k) := by
  have hq := card_uprootedSpanningTreeWithMaxChild_kmn (m := m) (n := n) (k := k) hk1 (by omega)
    (by omega)
  rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega,
      show ((m : ℤ) - (k : ℤ) - 1) = ((m - k - 1 : ℕ) : ℤ) by omega,
      show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast, zpow_natCast,
      show ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one],
      show ((m : ℚ) + (n : ℚ) - (k : ℚ)) = ((m + n - k : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : k ≤ m + n), Nat.cast_add]] at hq
  exact_mod_cast hq

/-- **Complete bipartite identity (Equations (3.1) and (3.4))**: for $m \ge 1$ and
$n \ge 1$, decomposing $\mathfrak{T}_{m+n} = \coprod_{k=1}^m \mathfrak{T}_{m+n}^k$ yields
$m^{n-1} n^{m-1} = \sum_{k=1}^m m^{n-2} n^{m-k-1} (n-1)^{k-1} (m+n-k)$. -/
theorem sum_uprootedSpanningTreeWithMaxChild_kmn_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m : ℚ) ^ (n - 1) * (n : ℚ) ^ (m - 1) =
      ∑ k ∈ Finset.Icc 1 m,
        (m : ℚ) ^ ((n : ℤ) - 2) * (n : ℚ) ^ ((m : ℤ) - (k : ℤ) - 1) *
          ((n : ℚ) - 1) ^ ((k : ℤ) - 1) * ((m : ℚ) + (n : ℚ) - (k : ℚ)) := by
  let r : Fin m ⊕ₗ Fin n := toLex (Sum.inr ⟨n - 1, by omega⟩)
  have htop : Nat.card (UprootedSpanningTreeAt (completeBipartiteLex m n) r) =
      m ^ (n - 1) * n ^ (m - 1) := by
    rw [← spanningTreeCount_completeBipartiteLex hm (by omega : 1 ≤ n),
      SimpleGraph.spanningTreeCount_eq_fintype_card, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun T ↦ T.1, fun T ↦ ⟨T, fun d hd ↦ ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rcases hd' : ofLex d with i | j
    · have hd'' : d = toLex (Sum.inl i) := by rw [← toLex_ofLex d, hd']
      subst hd''
      simp [r]
    · have hd'' : d = toLex (Sum.inr j) := by rw [← toLex_ofLex d, hd']
      subst hd''
      have hadj := T.le hd
      rw [completeBipartiteLex_adj] at hadj
      simp [r] at hadj
  let g : ℕ → ℕ := fun k ↦
    if hk : 1 ≤ k ∧ k ≤ m then
      Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r
        (toLex (Sum.inl ⟨m - k, by omega⟩)))
    else 0
  have hpart : Nat.card (UprootedSpanningTreeAt (completeBipartiteLex m n) r) =
      ∑ k ∈ Finset.Icc 1 m, g k := by
    classical
    have : Nontrivial (Fin m ⊕ₗ Fin n) :=
      ⟨⟨toLex (Sum.inl ⟨0, by omega⟩), toLex (Sum.inr ⟨0, by omega⟩), by simp⟩⟩
    have : ∀ a : {c : Fin m ⊕ₗ Fin n // c < r},
        Finite (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r a.1) :=
      fun _ ↦ Subtype.finite
    rw [Nat.card_congr (uprootedSpanningTreeAtEquivSigmaMaxChild (completeBipartiteLex m n) r),
      Nat.card_sigma]
    let e : {c : Fin m ⊕ₗ Fin n // (completeBipartiteLex m n).Adj r c ∧ c < r} ≃
        Finset.Icc 1 m :=
      { toFun := fun c ↦
          match hv : ofLex c.1 with
          | Sum.inl i => ⟨m - i.1, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩⟩
          | Sum.inr j =>
              absurd (by
                have hv' : c.1 = toLex (Sum.inr j) := by rw [← toLex_ofLex c.1, hv]
                have hadj := c.2.1
                rw [hv'] at hadj
                simp [r] at hadj) id
        invFun := fun k ↦
          ⟨toLex (Sum.inl ⟨m - k.1, by have := (Finset.mem_Icc.mp k.2).1; omega⟩),
           by
             have hk := Finset.mem_Icc.mp k.2
             exact ⟨by simp [r], by simp [r]⟩⟩
        left_inv := fun c ↦ by
          rcases c with ⟨v, hadj, hlt⟩
          rcases hv : ofLex v with i | j
          · have hv' : v = toLex (Sum.inl i) := by rw [← toLex_ofLex v, hv]
            subst hv'
            apply Subtype.ext
            dsimp only [ofLex_toLex]
            exact congrArg (toLex ∘ Sum.inl) (Fin.ext (by dsimp; omega))
          · have hv' : v = toLex (Sum.inr j) := by rw [← toLex_ofLex v, hv]
            subst hv'
            simp [r] at hadj
        right_inv := fun k ↦ by
          have hk := Finset.mem_Icc.mp k.2
          apply Subtype.ext
          dsimp only [ofLex_toLex]
          omega }
    let incl : {c : Fin m ⊕ₗ Fin n // (completeBipartiteLex m n).Adj r c ∧ c < r} →
        {c : Fin m ⊕ₗ Fin n // c < r} := fun c ↦ ⟨c.1, c.2.2⟩
    have hincl : Function.Injective incl :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := fun c ↦ c < r)) h)
    have hsum_incl :
        (∑ a : {c : Fin m ⊕ₗ Fin n // c < r},
          Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r a.1)) =
        ∑ c : {c : Fin m ⊕ₗ Fin n // (completeBipartiteLex m n).Adj r c ∧ c < r},
          Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r c.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : {c : Fin m ⊕ₗ Fin n // c < r} ↦ (completeBipartiteLex m n).Adj r a.1)]
      have hzero : (∑ a ∈ Finset.univ.filter
          (fun a : {c : Fin m ⊕ₗ Fin n // c < r} ↦ ¬(completeBipartiteLex m n).Adj r a.1),
          Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r a.1)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hnot_adj : ¬(completeBipartiteLex m n).Adj r a.1 := (Finset.mem_filter.mp ha).2
        have : IsEmpty (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r a.1) :=
          ⟨fun T ↦ hnot_adj (T.1.le T.2.2.1)⟩
        exact Nat.card_of_isEmpty
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun c _ ↦ incl c)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2.1⟩)
        (fun _ _ _ _ h ↦ hincl h)
        (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2, a.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_incl]
    refine (Fintype.sum_equiv e
      (fun c ↦ Nat.card (UprootedSpanningTreeWithMaxChild (completeBipartiteLex m n) r c.1))
      (fun k ↦ g k.1)
      (fun c ↦ by
        rcases c with ⟨v, hadj, hlt⟩
        rcases hv : ofLex v with i | j
        · have hv' : v = toLex (Sum.inl i) := by rw [← toLex_ofLex v, hv]
          subst hv'
          have hk : 1 ≤ m - i.1 ∧ m - i.1 ≤ m := ⟨by omega, Nat.sub_le _ _⟩
          have he : (e ⟨toLex (Sum.inl i), hadj, hlt⟩).1 = m - i.1 := by
            simp only [e, Equiv.coe_fn_mk, ofLex_toLex]
          dsimp only [g]
          rw [he, dite_eq_left_of_eq_true (eq_true hk)]
          congr 4
          ext
          dsimp
          omega
        · have hv' : v = toLex (Sum.inr j) := by rw [← toLex_ofLex v, hv]
          subst hv'
          simp [r] at hadj)).trans (Finset.sum_coe_sort (Finset.Icc 1 m) g)
  have hq : (Nat.card (UprootedSpanningTreeAt (completeBipartiteLex m n) r) : ℚ) =
      ∑ k ∈ Finset.Icc 1 m,
        (m : ℚ) ^ ((n : ℤ) - 2) * (n : ℚ) ^ ((m : ℤ) - (k : ℤ) - 1) *
          ((n : ℚ) - 1) ^ ((k : ℤ) - 1) * ((m : ℚ) + (n : ℚ) - (k : ℚ)) := by
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hk')]
    exact card_uprootedSpanningTreeWithMaxChild_kmn hk'.1 hk'.2 hn
  rw [← hq, htop, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

end RootedKmn

end Papers.arxiv_2504_21319
