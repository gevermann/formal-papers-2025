/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, Chanchal Kumar,
   "Combinatorial Identities Using the Matrix Tree Theorem", arXiv:2504.21319,
   https://arxiv.org/abs/2504.21319. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_21319/README.md.
-/
module

public import Papers.arxiv_2504_21319.Preliminaries

/-!
# Uprooted Spanning Trees of $K_n \setminus \{e_{1,n}\}$ and Identities

Formalizes Section 4 of Deepthi–Kumar (`arXiv:2504.21319`):
1. The single-edge-deleted complete graph $K_n \setminus \{e_{1,n}\}$ (`knDeleteEdge`), the top-root
   bijection $\mathcal{T}'_n \simeq \mathrm{SPT}(K_n \setminus \{e_{1,n}\})$
   (`uprootedSpanningTreeAtTopEquivKnDeleteEdge`), and the reduced Laplacian
   determinant $\det(\widetilde{L}(K_n \setminus \{e_{1,n}\})) = n^{n-3}(n-2)$
   (`det_reducedLapMatrix_knDeleteEdge`).
2. The rooted subgraphs $G'_{n-k} = K_n \setminus \{e_{1,n}, e_{n-k,i} : n-k+1 \le i \le n\}$
   (`graphKnDeleteEdgeSub`), the bijection $\mathcal{T}'_{n-k} \simeq \mathrm{SPT}(G'_{n-k})$
   (`uprootedSpanningTreeAtKnDeleteEdgeEquivSub`), and the reduced Laplacian
   determinant formula (`det_reducedLapMatrix_graphKnDeleteEdgeSub`).
3. **Theorem 4.1**: formulas for $|\mathcal{T}'_n|$
   (`card_uprootedSpanningTreeAt_knDeleteEdge_top`) and $|\mathcal{T}'_{n-k}|$ for $1 \le k \le n-2$
   (`card_uprootedSpanningTreeAt_knDeleteEdge`).
4. Root decomposition $\mathcal{U}'_{K_n} = \coprod_{k=0}^{n-2} \mathcal{T}'_{n-k}$
   (`isEmpty_uprootedSpanningTreeAt_knDeleteEdge_zero`,
   `card_uprootedSpanningTree_knDeleteEdge_eq_sum`).
5. The parametric identity (`parametric_identity_knDeleteEdge`),
   **Proposition 4.2** (`identity_knDeleteEdge_divided`), the expanded identity
   (`identity_knDeleteEdge_expanded`), and the Kumar–Roy–Saha enumeration formula
   $|\mathcal{U}'_{K_n}| = (n-1)^{n-3}(n-2)^2$ (`card_uprootedSpanningTree_knDeleteEdge`).

## Main declarations

- `knDeleteEdge`, `uprootedSpanningTreeAtTopEquivKnDeleteEdge`,
  `card_uprootedSpanningTreeAt_knDeleteEdge_last`
- `det_reducedLapMatrix_knDeleteEdge`, `spanningTreeCount_knDeleteEdge`
- `graphKnDeleteEdgeSub`, `uprootedSpanningTreeAtKnDeleteEdgeEquivSub`,
  `card_uprootedSpanningTreeAt_knDeleteEdge_eq_spanningTreeCount`
- `det_reducedLapMatrix_graphKnDeleteEdgeSub`
- `card_uprootedSpanningTreeAt_knDeleteEdge_top`, `card_uprootedSpanningTreeAt_knDeleteEdge`
- `isEmpty_uprootedSpanningTreeAt_knDeleteEdge_zero`,
  `card_uprootedSpanningTree_knDeleteEdge_eq_sum`
- `parametric_identity_knDeleteEdge`, `identity_knDeleteEdge_divided`,
  `identity_knDeleteEdge_expanded`, `card_uprootedSpanningTree_knDeleteEdge`

## Source correspondence

Corresponds to Section 4 of
`main.tex`:
- `\label{eq:sec5a}`: `uprootedSpanningTreeAtTopEquivKnDeleteEdge`,
  `card_uprootedSpanningTreeAt_knDeleteEdge_last`.
- `\label{eq:sec5b}`: `det_reducedLapMatrix_knDeleteEdge`, `spanningTreeCount_knDeleteEdge`.
- `\label{eq:sec5c}`: `graphKnDeleteEdgeSub`, `uprootedSpanningTreeAtKnDeleteEdgeEquivSub`,
  `card_uprootedSpanningTreeAt_knDeleteEdge_eq_spanningTreeCount`.
- `\label{eq:sec5d}`: `det_reducedLapMatrix_graphKnDeleteEdgeSub`.
- Theorem 4.1: `card_uprootedSpanningTreeAt_knDeleteEdge_top`,
  `card_uprootedSpanningTreeAt_knDeleteEdge`.
- `\label{eq:sec5_sum}` and `\label{eq:prop_sec05}`:
  `isEmpty_uprootedSpanningTreeAt_knDeleteEdge_zero`,
  `card_uprootedSpanningTree_knDeleteEdge_eq_sum`.
- `\label{eq:induction_a1}` and Proposition 4.2:
  `parametric_identity_knDeleteEdge`, `identity_knDeleteEdge_divided`.
- `\label{eq:identity_final5}` and `\label{eq:kn-e}`: `identity_knDeleteEdge_expanded`,
  `card_uprootedSpanningTree_knDeleteEdge`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2504_21319

private instance instFiniteSpanningTreeEdgeDel {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.SpanningTree :=
  Finite.of_injective (fun T : G.SpanningTree ↦ T.toSimpleGraph) fun T₁ T₂ h ↦ by
    cases T₁; cases T₂; simp_all

private instance instFiniteUprootedEdgeDel {V : Type*} [Finite V] [Preorder V]
    (G : SimpleGraph V) : Finite (UprootedSpanningTree G) :=
  Finite.of_injective Subtype.val Subtype.val_injective

private instance instFiniteUprootedAtEdgeDel {V : Type*} [Finite V] [Preorder V]
    (G : SimpleGraph V) (r : V) : Finite (UprootedSpanningTreeAt G r) :=
  Finite.of_injective Subtype.val Subtype.val_injective

private lemma reducedLapMatrix_entry {V : Type*} (R : Type*) [Fintype V] [LinearOrder V]
    [AddGroupWithOne R] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (i j : Fin (Fintype.card V - 1)) :
    reducedLapMatrix R G r i j =
      (G.lapMatrix R) (SimpleGraph.eraseOrderEmb r i) (SimpleGraph.eraseOrderEmb r j) := rfl

/-! ### 1. Top-Root Spanning Trees and Reduced Laplacian of $K_n \setminus \{e_{1,n}\}$ -/

section KnDeleteEdgeTop

/-- The graph $K_n \setminus \{e_{1,n}\}$ obtained from the complete graph on `Fin n` by deleting
the edge $\{0, n - 1\}$ (1-indexed $\{1, n\}$). -/
def knDeleteEdge (n : ℕ) (hn : 2 ≤ n) : SimpleGraph (Fin n) :=
  (⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)}

private lemma knDeleteEdge_adj_iff (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (knDeleteEdge n hn).Adj u v ↔
      u ≠ v ∧ ¬(u.1 = 0 ∧ v.1 = n - 1) ∧ ¬(u.1 = n - 1 ∧ v.1 = 0) := by
  simp only [knDeleteEdge, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, Fin.ext_iff]
  tauto

private lemma knDeleteEdge_degree_of_zero {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (knDeleteEdge n hn).Adj] {u : Fin n} (hu : u.1 = 0) :
    (knDeleteEdge n hn).degree u = n - 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hnb : (knDeleteEdge n hn).neighborFinset u = (Finset.univ.erase u).erase last := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      knDeleteEdge_adj_iff]
    constructor
    · rintro ⟨hne, h1, _⟩
      refine ⟨fun hv ↦ h1 ⟨hu, by rw [hv]⟩, hne.symm⟩
    · rintro ⟨hv, hne⟩
      refine ⟨hne.symm, fun h ↦ hv (Fin.ext h.2), fun h ↦ by omega⟩
  have hmem : last ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega,
      Finset.mem_univ last⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

private lemma knDeleteEdge_degree_of_interior {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (knDeleteEdge n hn).Adj] {u : Fin n} (hu0 : 0 < u.1) (hun : u.1 < n - 1) :
    (knDeleteEdge n hn).degree u = n - 1 := by
  have hnb : (knDeleteEdge n hn).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      knDeleteEdge_adj_iff]
    constructor
    · exact fun h ↦ h.1.symm
    · intro hne
      exact ⟨hne.symm, fun h ↦ by omega, fun h ↦ by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

/-- **Top-root bijection**: for $n \ge 3$, uprooted spanning trees of
$K_n \setminus \{e_{1,n}\}$ rooted at the top vertex $n$ (0-indexed `n - 1`) are in bijection with
all spanning trees of $K_n \setminus \{e_{1,n}\}$. -/
def uprootedSpanningTreeAtTopEquivKnDeleteEdge (n : ℕ) (hn : 3 ≤ n) :
    UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨n - 1, by omega⟩ ≃
      (knDeleteEdge n (by omega)).SpanningTree :=
  (uprootedSpanningTreeAtEquivDeleteEdges (knDeleteEdge n (by omega)) ⟨n - 1, by omega⟩).trans
    (Equiv.cast (by
      have hempty : ({e : Sym2 (Fin n) | ∃ v : Fin n, (⟨n - 1, by omega⟩ : Fin n) < v ∧
          e = s(⟨n - 1, by omega⟩, v)}) = ∅ := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro v hv _
        have : v.1 ≤ n - 1 := Nat.le_sub_one_of_lt v.2
        exact absurd hv (not_lt_of_ge this)
      rw [hempty, SimpleGraph.deleteEdges_empty]))

/-- Cardinality form of `\label{eq:sec5a}`:
$|\mathcal{T}'_n| = |\mathrm{SPT}(K_n \setminus \{e_{1,n}\})|$. -/
theorem card_uprootedSpanningTreeAt_knDeleteEdge_last {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨n - 1, by omega⟩) =
      (knDeleteEdge n (by omega)).spanningTreeCount := by
  rw [Nat.card_congr (uprootedSpanningTreeAtTopEquivKnDeleteEdge n hn),
    SimpleGraph.spanningTreeCount_def]

private lemma eraseOrderEmb_last_val {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (Fintype.card (Fin n) - 1)) :
    (SimpleGraph.eraseOrderEmb (⟨n - 1, by omega⟩ : Fin n) i).1 = i.1 := by
  let r : Fin n := ⟨n - 1, by omega⟩
  have hlt : SimpleGraph.eraseOrderEmb r i < r := by
    have hne := SimpleGraph.eraseOrderEmb_ne r i
    have hle : (SimpleGraph.eraseOrderEmb r i).1 ≤ n - 1 :=
      Nat.le_sub_one_of_lt (SimpleGraph.eraseOrderEmb r i).2
    exact lt_of_le_of_ne (Fin.le_def.mpr hle) hne
  have hcard :
      (Finset.Iio i).card =
        (Finset.univ.filter fun x : Fin n ↦ x < SimpleGraph.eraseOrderEmb r i ∧ x ≠ r).card := by
    refine Finset.card_bij (fun a _ ↦ SimpleGraph.eraseOrderEmb r a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Iio] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(SimpleGraph.eraseOrderEmb r).strictMono ha, SimpleGraph.eraseOrderEmb_ne r a⟩
    · intro a _ b _ hab
      exact (SimpleGraph.eraseOrderEmb r).injective hab
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx_mem : x ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hx.2, Finset.mem_univ x⟩
      rw [← SimpleGraph.image_eraseOrderEmb r, Finset.mem_image] at hx_mem
      obtain ⟨a, _, rfl⟩ := hx_mem
      refine ⟨a, Finset.mem_Iio.mpr ?_, rfl⟩
      by_contra hge
      rw [not_lt] at hge
      exact not_lt_of_ge ((SimpleGraph.eraseOrderEmb r).monotone hge) hx.1
  have hfilt : (Finset.univ.filter fun x : Fin n ↦ x < SimpleGraph.eraseOrderEmb r i ∧ x ≠ r) =
      Finset.Iio (SimpleGraph.eraseOrderEmb r i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, and_iff_left_iff_imp]
    intro hxr
    exact (hxr.trans hlt).ne
  rw [hfilt, Fin.card_Iio, Fin.card_Iio] at hcard
  exact hcard.symm

private lemma reducedLapMatrix_knDeleteEdge_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (knDeleteEdge n (by omega)).Adj] :
    let d : Fin (Fintype.card (Fin n) - 1) → R :=
      fun i ↦ if i.1 = 0 then (n : R) - 1 else (n : R)
    reducedLapMatrix R (knDeleteEdge n _) ⟨n - 1, by omega⟩ =
      Matrix.diagonal d +
        Matrix.vecMulVec (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (-1 : R))
          (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (1 : R)) := by
  intro d
  let r : Fin n := ⟨n - 1, by omega⟩
  refine Matrix.ext fun i j ↦ ?_
  have hinj := (SimpleGraph.eraseOrderEmb r).injective
  have hi_val : (SimpleGraph.eraseOrderEmb r i).1 = i.1 := eraseOrderEmb_last_val (by omega) i
  have hj_val : (SimpleGraph.eraseOrderEmb r j).1 = j.1 := eraseOrderEmb_last_val (by omega) j
  have hi_lt : i.1 < n - 1 := by have h := i.2; simp only [Fintype.card_fin] at h; omega
  have hj_lt : j.1 < n - 1 := by have h := j.2; simp only [Fintype.card_fin] at h; omega
  rw [reducedLapMatrix_entry]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, d]
    by_cases hi0 : i.1 = 0
    · have hdeg : ((knDeleteEdge n (by omega)).degree (SimpleGraph.eraseOrderEmb r i) : R) =
          ((n - 2 : ℕ) : R) := by
        congr 1
        convert knDeleteEdge_degree_of_zero _ (hi_val.trans hi0)
      dsimp only [r] at hdeg
      simp only [hi0, ↓reduceIte, hdeg, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      ring
    · have hdeg : ((knDeleteEdge n (by omega)).degree (SimpleGraph.eraseOrderEmb r i) : R) =
          ((n - 1 : ℕ) : R) := by
        congr 1
        have hdeg0 := knDeleteEdge_degree_of_interior
          (u := SimpleGraph.eraseOrderEmb r i) _ (by omega) (by omega)
        convert hdeg0
      dsimp only [r] at hdeg
      simp only [hi0, ↓reduceIte, hdeg, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
  · have hne : SimpleGraph.eraseOrderEmb r i ≠ SimpleGraph.eraseOrderEmb r j := fun h ↦ hij (hinj h)
    have hadj : (knDeleteEdge n (by omega)).Adj
        (SimpleGraph.eraseOrderEmb r i) (SimpleGraph.eraseOrderEmb r j) := by
      simp only [knDeleteEdge_adj_iff]
      exact ⟨hne, fun h ↦ by omega, fun h ↦ by omega⟩
    dsimp only [r] at hne hadj
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
    simp [hij]

/-- **Reduced Laplacian determinant of $K_n \setminus \{e_{1,n}\}$**:
for $n \ge 3$, $\det(\widetilde{L}(K_n \setminus \{e_{1,n}\})) = n^{n-3}(n-2)$. -/
theorem det_reducedLapMatrix_knDeleteEdge (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (knDeleteEdge n (by omega)).Adj] :
    (reducedLapMatrix R (knDeleteEdge n (by omega)) ⟨n - 1, by omega⟩).det =
      (n : R) ^ (n - 3) * ((n : R) - 2) := by
  rw [reducedLapMatrix_knDeleteEdge_eq R hn, det_diagonal_add_vecMulVec]
  set m : ℕ := Fintype.card (Fin n) - 1
  have hm_eq : m = n - 1 := by simp [m]
  let i₀ : Fin m := ⟨0, by omega⟩
  let d : Fin m → R := fun i ↦ if i.1 = 0 then (n : R) - 1 else (n : R)
  have herase_i0 : (∏ j ∈ Finset.univ.erase i₀, d j) = (n : R) ^ (n - 2) := by
    have hcard : (Finset.univ.erase i₀).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [d, hj0]
  have hprod_all : (∏ i : Fin m, d i) = ((n : R) - 1) * (n : R) ^ (n - 2) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), show d i₀ = (n : R) - 1 by simp [d, i₀],
      herase_i0]
  have herase_ne : ∀ i ∈ Finset.univ.erase i₀,
      (∏ j ∈ Finset.univ.erase i, d j) = ((n : R) - 1) * (n : R) ^ (n - 3) := by
    intro i hi
    have hi_ne : i₀ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ i₀⟩
    rw [← Finset.mul_prod_erase _ _ hi_ne]
    have hdi0 : d i₀ = (n : R) - 1 := by simp [d, i₀]
    have hrest : (∏ j ∈ (Finset.univ.erase i).erase i₀, d j) = (n : R) ^ (n - 3) := by
      have hcard : ((Finset.univ.erase i).erase i₀).card = n - 3 := by
        rw [Finset.card_erase_of_mem hi_ne, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [d, hj0]
    rw [hdi0, hrest]
  have hsum : (∑ i : Fin m, (-1 : R) * 1 * ∏ j ∈ Finset.univ.erase i, d j) =
      -(n : R) ^ (n - 2) - ((n : R) - 2) * (((n : R) - 1) * (n : R) ^ (n - 3)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [mul_one, neg_mul, one_mul, herase_i0]
    have hrest : (∑ i ∈ Finset.univ.erase i₀, -(∏ j ∈ Finset.univ.erase i, d j)) =
        -((n : R) - 2) * (((n : R) - 1) * (n : R) ^ (n - 3)) := by
      rw [Finset.sum_neg_distrib,
        Finset.sum_congr rfl fun i hi ↦ herase_ne i hi,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show m - 1 = n - 2 by omega,
        Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      ring
    rw [hrest]
    ring
  rw [hprod_all, hsum]
  have hpow : (n : R) ^ (n - 2) = (n : R) * (n : R) ^ (n - 3) := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  rw [hpow]
  ring

/-- **Spanning tree count of $K_n \setminus \{e_{1,n}\}$**:
$|\mathrm{SPT}(K_n \setminus \{e_{1,n}\})| = n^{n-3}(n-2)$ for $n \ge 3$. -/
theorem spanningTreeCount_knDeleteEdge {n : ℕ} (hn : 3 ≤ n) :
    (knDeleteEdge n (by omega)).spanningTreeCount = n ^ (n - 3) * (n - 2) := by
  classical
  have hdet := det_reducedLapMatrix_eq_spanningTreeCount ℤ
    (knDeleteEdge n (by omega)) ⟨n - 1, by omega⟩
  have hsub : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  rw [det_reducedLapMatrix_knDeleteEdge ℤ hn, ← hsub] at hdet
  exact_mod_cast hdet.symm

end KnDeleteEdgeTop

/-! ### 2. Rooted Subgraphs $G'_{n-k}$ and Theorem 4.1 -/

section RootedKnDeleteEdge

/-- The subgraph $G'_{n-k} = K_n \setminus \{e_{1,n}, e_{n-k,i} : n-k+1 \le i \le n\}$ (0-indexed
with root `r = ⟨n - 1 - k, _⟩ : Fin n`). -/
def graphKnDeleteEdgeSub (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) : SimpleGraph (Fin n) :=
  (knDeleteEdge n hn).deleteEdges
    {e : Sym2 (Fin n) | ∃ v : Fin n, (⟨n - 1 - k, by omega⟩ : Fin n) < v ∧
      e = s(⟨n - 1 - k, by omega⟩, v)}

/-- **Bijection**: $\mathcal{T}'_{n-k} \simeq \mathrm{SPT}(G'_{n-k})$. -/
def uprootedSpanningTreeAtKnDeleteEdgeEquivSub (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    UprootedSpanningTreeAt (knDeleteEdge n hn) ⟨n - 1 - k, by omega⟩ ≃
      (graphKnDeleteEdgeSub n k hn hk).SpanningTree :=
  uprootedSpanningTreeAtEquivDeleteEdges (knDeleteEdge n hn) ⟨n - 1 - k, by omega⟩

/-- Cardinality form of `\label{eq:sec5c}`: $|\mathcal{T}'_{n-k}| = |\mathrm{SPT}(G'_{n-k})|$. -/
theorem card_uprootedSpanningTreeAt_knDeleteEdge_eq_spanningTreeCount
    (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    Nat.card (UprootedSpanningTreeAt (knDeleteEdge n hn) ⟨n - 1 - k, by omega⟩) =
      (graphKnDeleteEdgeSub n k hn hk).spanningTreeCount := by
  rw [Nat.card_congr (uprootedSpanningTreeAtKnDeleteEdgeEquivSub n k hn hk),
    SimpleGraph.spanningTreeCount_def]

private lemma graphKnDeleteEdgeSub_adj_iff (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) (u v : Fin n) :
    (graphKnDeleteEdgeSub n k hn hk).Adj u v ↔
      u ≠ v ∧ ¬(u.1 = 0 ∧ v.1 = n - 1) ∧ ¬(u.1 = n - 1 ∧ v.1 = 0) ∧
        ¬(u = ⟨n - 1 - k, by omega⟩ ∧ (⟨n - 1 - k, by omega⟩ : Fin n) < v) ∧
        ¬(v = ⟨n - 1 - k, by omega⟩ ∧ (⟨n - 1 - k, by omega⟩ : Fin n) < u) := by
  simp only [graphKnDeleteEdgeSub, SimpleGraph.deleteEdges_adj, knDeleteEdge_adj_iff,
    Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · rintro ⟨⟨hne, h01, h10⟩, hdel⟩
    refine ⟨hne, h01, h10, ?_, ?_⟩
    · intro hu hv
      exact hdel v hv (Sym2.eq_iff.mpr (Or.inl ⟨hu, rfl⟩))
    · intro hv hu
      exact hdel u hu (Sym2.eq_iff.mpr (Or.inr ⟨rfl, hv⟩))
  · rintro ⟨hne, h01, h10, h1, h2⟩
    refine ⟨⟨hne, h01, h10⟩, fun w hw heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst hv; exact h1 hu hw
    · subst hu; exact h2 hv hw

private lemma graphKnDeleteEdgeSub_degree_zero {n k : ℕ} (hn : 3 ≤ n) (_hk1 : 1 ≤ k)
    (hk2 : k + 2 ≤ n) [DecidableRel (graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj]
    {u : Fin n} (hu : u.1 = 0) :
    (graphKnDeleteEdgeSub n k (by omega) (by omega)).degree u = n - 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hnb : (graphKnDeleteEdgeSub n k (by omega) (by omega)).neighborFinset u =
      (Finset.univ.erase u).erase last := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      graphKnDeleteEdgeSub_adj_iff]
    constructor
    · rintro ⟨hne, h01, _, _, _⟩
      refine ⟨fun hv ↦ h01 ⟨hu, by rw [hv]⟩, hne.symm⟩
    · rintro ⟨hv, hne⟩
      refine ⟨hne.symm, fun h ↦ hv (Fin.ext h.2), fun h ↦ by omega,
        fun h ↦ by have := congrArg Fin.val h.1; dsimp at this; omega,
        fun h ↦ by have : u.1 > n - 1 - k := h.2; omega⟩
  have hmem : last ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega,
      Finset.mem_univ last⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

private lemma graphKnDeleteEdgeSub_degree_lt {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k + 2 ≤ n) [DecidableRel (graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj]
    {u : Fin n} (hu0 : 0 < u.1) (hur : u.1 < n - 1 - k) :
    (graphKnDeleteEdgeSub n k (by omega) (by omega)).degree u = n - 1 := by
  have hnb : (graphKnDeleteEdgeSub n k (by omega) (by omega)).neighborFinset u =
      Finset.univ.erase u := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      graphKnDeleteEdgeSub_adj_iff]
    constructor
    · exact fun h ↦ h.1.symm
    · intro hne
      refine ⟨hne.symm, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by have := congrArg Fin.val h.1; dsimp at this; omega,
        fun h ↦ by have : u.1 > n - 1 - k := h.2; omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private lemma graphKnDeleteEdgeSub_degree_gt {n k : ℕ} (hn : 3 ≤ n) (_hk1 : 1 ≤ k)
    (hk2 : k + 2 ≤ n) [DecidableRel (graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj]
    {u : Fin n} (hur : n - 1 - k < u.1) (hun : u.1 < n - 1) :
    (graphKnDeleteEdgeSub n k (by omega) (by omega)).degree u = n - 2 := by
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  have hnb : (graphKnDeleteEdgeSub n k (by omega) (by omega)).neighborFinset u =
      (Finset.univ.erase u).erase r := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      graphKnDeleteEdgeSub_adj_iff]
    constructor
    · rintro ⟨hne, _, _, _, h2⟩
      refine ⟨fun hv ↦ h2 ⟨hv, by change n - 1 - k < u.1; omega⟩, hne.symm⟩
    · rintro ⟨hv, hne⟩
      refine ⟨hne.symm, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by have := congrArg Fin.val h.1; dsimp at this; omega,
        fun h ↦ hv h.1⟩
  have hmem : r ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega,
      Finset.mem_univ r⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

private lemma graphKnDeleteEdgeSub_degree_last {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k + 2 ≤ n) [DecidableRel (graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj]
    {u : Fin n} (hu : u.1 = n - 1) :
    (graphKnDeleteEdgeSub n k (by omega) (by omega)).degree u = n - 3 := by
  let zero : Fin n := ⟨0, by omega⟩
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  have hnb : (graphKnDeleteEdgeSub n k (by omega) (by omega)).neighborFinset u =
      ((Finset.univ.erase u).erase r).erase zero := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      graphKnDeleteEdgeSub_adj_iff]
    constructor
    · rintro ⟨hne, _, h10, _, h2⟩
      refine ⟨fun hv ↦ h10 ⟨hu, by rw [hv]⟩,
        fun hv ↦ h2 ⟨hv, by change n - 1 - k < u.1; omega⟩, hne.symm⟩
    · rintro ⟨hv0, hvr, hne⟩
      refine ⟨hne.symm, fun h ↦ by omega, fun h ↦ hv0 (Fin.ext h.2),
        fun h ↦ by have := congrArg Fin.val h.1; dsimp at this; omega,
        fun h ↦ hvr h.1⟩
  have hr_mem : r ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega,
      Finset.mem_univ r⟩
  have hz_mem : zero ∈ (Finset.univ.erase u).erase r :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [zero, r] at this; omega,
      Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [zero] at this; omega,
        Finset.mem_univ zero⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hz_mem,
    Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma eraseOrderEmb_fin_props {n : ℕ} (r : Fin n)
    (i : Fin (Fintype.card (Fin n) - 1)) :
    (SimpleGraph.eraseOrderEmb r i < r ↔ i.1 < r.1) ∧
      (r < SimpleGraph.eraseOrderEmb r i ↔ r.1 ≤ i.1) := by
  have hne : SimpleGraph.eraseOrderEmb r i ≠ r := SimpleGraph.eraseOrderEmb_ne r i
  have hlt_lt : ∀ a b : Fin (Fintype.card (Fin n) - 1), a < b →
      SimpleGraph.eraseOrderEmb r a < SimpleGraph.eraseOrderEmb r b :=
    fun a b hab ↦ (SimpleGraph.eraseOrderEmb r).strictMono hab
  have h1 : SimpleGraph.eraseOrderEmb r i < r → i.1 < r.1 := by
    intro hlt
    by_contra hge
    rw [not_lt] at hge
    have hcard_le : (Finset.Iic i).card ≤
        (Finset.univ.filter fun x : Fin n ↦ x ≤ SimpleGraph.eraseOrderEmb r i ∧ x ≠ r).card := by
      refine Finset.card_le_card_of_injOn (fun a ↦ SimpleGraph.eraseOrderEmb r a) ?_ ?_
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_Iic] at ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, SimpleGraph.eraseOrderEmb_ne r a⟩
        rcases eq_or_lt_of_le ha with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (hlt_lt a i hlt')
      · intro a _ b _ hab
        exact (SimpleGraph.eraseOrderEmb r).injective hab
    have hsub : (Finset.univ.filter fun x : Fin n ↦
        x ≤ SimpleGraph.eraseOrderEmb r i ∧ x ≠ r) ⊆
        Finset.Iio (SimpleGraph.eraseOrderEmb r i) ∪ {SimpleGraph.eraseOrderEmb r i} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton]
      exact lt_or_eq_of_le hx.1
    have hcard_rhs : (Finset.Iio (SimpleGraph.eraseOrderEmb r i) ∪
        {SimpleGraph.eraseOrderEmb r i}).card ≤ (SimpleGraph.eraseOrderEmb r i).1 + 1 := by
      calc
        (Finset.Iio (SimpleGraph.eraseOrderEmb r i) ∪ {SimpleGraph.eraseOrderEmb r i}).card
            ≤ (Finset.Iio (SimpleGraph.eraseOrderEmb r i)).card +
                ({SimpleGraph.eraseOrderEmb r i} : Finset (Fin n)).card := Finset.card_union_le _ _
        _ = (SimpleGraph.eraseOrderEmb r i).1 + 1 := by
          rw [Fin.card_Iio, Finset.card_singleton]
    have hle' := hcard_le.trans ((Finset.card_le_card hsub).trans hcard_rhs)
    rw [Fin.card_Iic] at hle'
    have hlt_val : (SimpleGraph.eraseOrderEmb r i).1 < r.1 := hlt
    omega
  have h2 : i.1 < r.1 → SimpleGraph.eraseOrderEmb r i < r := by
    intro hilt
    by_contra hnotlt
    rw [not_lt] at hnotlt
    have hrgt : r < SimpleGraph.eraseOrderEmb r i := lt_of_le_of_ne hnotlt hne.symm
    have hex_pre : ∀ x : Fin n, x ≠ r →
        ∃ a : Fin (Fintype.card (Fin n) - 1), SimpleGraph.eraseOrderEmb r a = x := by
      intro x hxr
      have hx_mem : x ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩
      rw [← SimpleGraph.image_eraseOrderEmb r, Finset.mem_image] at hx_mem
      obtain ⟨a, _, ha⟩ := hx_mem
      exact ⟨a, ha⟩
    have hcard_le :
        (Finset.univ.filter fun x : Fin n ↦ x < SimpleGraph.eraseOrderEmb r i ∧ x ≠ r).card ≤
          (Finset.Iio i).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ if hxr : x ≠ r then (hex_pre x hxr).choose else i) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hx.2), Finset.mem_coe, Finset.mem_Iio]
        by_contra hge
        rw [not_lt] at hge
        have hle_emb : SimpleGraph.eraseOrderEmb r i ≤
            SimpleGraph.eraseOrderEmb r (hex_pre x hx.2).choose :=
          (SimpleGraph.eraseOrderEmb r).monotone hge
        rw [(hex_pre x hx.2).choose_spec] at hle_emb
        exact not_lt_of_ge hle_emb hx.1
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        dsimp only at hxy
        rw [dite_eq_left_of_eq_true (eq_true hx.2),
          dite_eq_left_of_eq_true (eq_true hy.2)] at hxy
        have h := congrArg (SimpleGraph.eraseOrderEmb r) hxy
        rwa [(hex_pre x hx.2).choose_spec, (hex_pre y hy.2).choose_spec] at h
    have hsub : Finset.Iio r ⊆
        Finset.univ.filter fun x : Fin n ↦ x < SimpleGraph.eraseOrderEmb r i ∧ x ≠ r := by
      intro x hx
      rw [Finset.mem_Iio] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.trans hrgt, hx.ne⟩
    have hcard_sub := (Finset.card_le_card hsub).trans hcard_le
    rw [Fin.card_Iio, Fin.card_Iio] at hcard_sub
    omega
  refine ⟨⟨h1, h2⟩, ?_⟩
  constructor
  · intro hgt
    by_contra hlt'
    rw [not_le] at hlt'
    exact lt_asymm hgt (h2 hlt')
  · intro hge
    have hnotlt : ¬SimpleGraph.eraseOrderEmb r i < r := fun hlt ↦ absurd (h1 hlt) (not_lt_of_ge hge)
    exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm

private lemma eraseOrderEmb_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) {r : Fin n} (hr0 : 0 < r.1)
    (i : Fin (Fintype.card (Fin n) - 1)) :
    (SimpleGraph.eraseOrderEmb r i).1 = 0 ↔ i.1 = 0 := by
  have hm : 1 ≤ Fintype.card (Fin n) - 1 := by simp; omega
  let i₀ : Fin (Fintype.card (Fin n) - 1) := ⟨0, hm⟩
  have hzero_mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.erase r :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
      Finset.mem_univ _⟩
  rw [← SimpleGraph.image_eraseOrderEmb r, Finset.mem_image] at hzero_mem
  obtain ⟨a, _, ha⟩ := hzero_mem
  have ha0 : a = i₀ := by
    by_contra hne
    have hlt : i₀ < a := lt_of_le_of_ne (Nat.zero_le a.1) (Ne.symm hne)
    have hlt' := (SimpleGraph.eraseOrderEmb r).strictMono hlt
    rw [ha] at hlt'
    exact Nat.not_lt_zero _ hlt'
  subst ha0
  constructor
  · intro hi
    exact congrArg Fin.val
      ((SimpleGraph.eraseOrderEmb r).injective (Fin.ext (hi.trans (congrArg Fin.val ha).symm)))
  · intro hi
    have heq : i = i₀ := Fin.ext hi
    rw [heq, ha]

private lemma eraseOrderEmb_eq_last_iff {n : ℕ} (hn : 3 ≤ n) {r : Fin n} (hrn : r.1 < n - 1)
    (i : Fin (Fintype.card (Fin n) - 1)) :
    (SimpleGraph.eraseOrderEmb r i).1 = n - 1 ↔ i.1 = n - 2 := by
  have hm : Fintype.card (Fin n) - 1 = n - 1 := by simp
  let i_last : Fin (Fintype.card (Fin n) - 1) := ⟨n - 2, by omega⟩
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.erase r :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
      Finset.mem_univ _⟩
  rw [← SimpleGraph.image_eraseOrderEmb r, Finset.mem_image] at hlast_mem
  obtain ⟨a, _, ha⟩ := hlast_mem
  have halast : a = i_last := by
    by_contra hne
    have ha_le : a.1 ≤ n - 2 := by omega
    have hlt : a < i_last := lt_of_le_of_ne ha_le hne
    have hlt' := (SimpleGraph.eraseOrderEmb r).strictMono hlt
    rw [ha] at hlt'
    have hle : (SimpleGraph.eraseOrderEmb r i_last).1 ≤ n - 1 :=
      Nat.le_sub_one_of_lt (SimpleGraph.eraseOrderEmb r i_last).2
    exact not_lt_of_ge hle hlt'
  subst halast
  constructor
  · intro hi
    exact congrArg Fin.val
      ((SimpleGraph.eraseOrderEmb r).injective (Fin.ext (hi.trans (congrArg Fin.val ha).symm)))
  · intro hi
    have heq : i = i_last := Fin.ext hi
    rw [heq, ha]

private lemma reducedLapMatrix_graphKnDeleteEdgeSub_entry {n k : ℕ} (hn : 3 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n)
    [DecidableRel (graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj]
    (a b : Fin (Fintype.card (Fin n) - 1)) :
    reducedLapMatrix ℚ (graphKnDeleteEdgeSub n k _ _)
      ⟨n - 1 - k, by omega⟩ a b =
      if a = b then
        if a.1 = 0 then (n : ℚ) - 2
        else if a.1 < n - 1 - k then (n : ℚ) - 1
        else if a.1 < n - 2 then (n : ℚ) - 2
        else (n : ℚ) - 3
      else if (a.1 = 0 ∧ b.1 = n - 2) ∨ (a.1 = n - 2 ∧ b.1 = 0) then 0
      else -1 := by
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  have hr0 : 0 < r.1 := by dsimp [r]; omega
  have hrn : r.1 < n - 1 := by dsimp [r]; omega
  have hinj := (SimpleGraph.eraseOrderEmb r).injective
  have hne_ar : SimpleGraph.eraseOrderEmb r a ≠ r := SimpleGraph.eraseOrderEmb_ne r a
  have hne_br : SimpleGraph.eraseOrderEmb r b ≠ r := SimpleGraph.eraseOrderEmb_ne r b
  have ha_lt_m : a.1 ≤ n - 2 := by have h := a.2; simp only [Fintype.card_fin] at h; omega
  have hb_lt_m : b.1 ≤ n - 2 := by have h := b.2; simp only [Fintype.card_fin] at h; omega
  rw [reducedLapMatrix_entry]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
    by_cases ha0 : a.1 = 0
    · have hua0 : (SimpleGraph.eraseOrderEmb r a).1 = 0 :=
        (eraseOrderEmb_eq_zero_iff hn hr0 a).2 ha0
      have hdeg : ((graphKnDeleteEdgeSub n k (by omega) (by omega)).degree
          (SimpleGraph.eraseOrderEmb r a) : ℚ) = ((n - 2 : ℕ) : ℚ) := by
        congr 1
        convert graphKnDeleteEdgeSub_degree_zero hn hk1 hk2 hua0
      dsimp only [r] at hdeg
      simp only [ha0, ↓reduceIte, hdeg]
      rw [Nat.cast_sub (R := ℚ) (by omega : 2 ≤ n)]; norm_num
    · simp only [ha0, ↓reduceIte]
      by_cases har : a.1 < n - 1 - k
      · have hlt_r : SimpleGraph.eraseOrderEmb r a < r :=
          (eraseOrderEmb_fin_props r a).1.2 har
        have hua0 : 0 < (SimpleGraph.eraseOrderEmb r a).1 := by
          have hne0 : (SimpleGraph.eraseOrderEmb r a).1 ≠ 0 :=
            fun h ↦ ha0 ((eraseOrderEmb_eq_zero_iff hn hr0 a).1 h)
          omega
        have hdeg : ((graphKnDeleteEdgeSub n k (by omega) (by omega)).degree
            (SimpleGraph.eraseOrderEmb r a) : ℚ) = ((n - 1 : ℕ) : ℚ) := by
          congr 1
          convert graphKnDeleteEdgeSub_degree_lt hn hk1 hk2 hua0 hlt_r
        dsimp only [r] at hdeg
        simp only [har, ↓reduceIte, hdeg]
        rw [Nat.cast_sub (R := ℚ) (by omega : 1 ≤ n)]; norm_num
      · simp only [har, ↓reduceIte]
        have hgt_r : r < SimpleGraph.eraseOrderEmb r a :=
          (eraseOrderEmb_fin_props r a).2.2 (le_of_not_gt har)
        by_cases halast : a.1 < n - 2
        · have huan : (SimpleGraph.eraseOrderEmb r a).1 < n - 1 := by
            have hne_last : (SimpleGraph.eraseOrderEmb r a).1 ≠ n - 1 :=
              fun h ↦ by have := (eraseOrderEmb_eq_last_iff hn hrn a).1 h; omega
            have hle : (SimpleGraph.eraseOrderEmb r a).1 ≤ n - 1 :=
              Nat.le_sub_one_of_lt (SimpleGraph.eraseOrderEmb r a).2
            omega
          have hdeg : ((graphKnDeleteEdgeSub n k (by omega) (by omega)).degree
              (SimpleGraph.eraseOrderEmb r a) : ℚ) = ((n - 2 : ℕ) : ℚ) := by
            congr 1
            convert graphKnDeleteEdgeSub_degree_gt hn hk1 hk2 hgt_r huan
          dsimp only [r] at hdeg
          simp only [halast, ↓reduceIte, hdeg]
          rw [Nat.cast_sub (R := ℚ) (by omega : 2 ≤ n)]; norm_num
        · have ha_eq : a.1 = n - 2 := by omega
          have huan : (SimpleGraph.eraseOrderEmb r a).1 = n - 1 :=
            (eraseOrderEmb_eq_last_iff hn hrn a).2 ha_eq
          have hdeg : ((graphKnDeleteEdgeSub n k (by omega) (by omega)).degree
              (SimpleGraph.eraseOrderEmb r a) : ℚ) = ((n - 3 : ℕ) : ℚ) := by
            congr 1
            convert graphKnDeleteEdgeSub_degree_last hn hk1 hk2 huan
          dsimp only [r] at hdeg
          simp only [halast, ↓reduceIte, hdeg]
          rw [Nat.cast_sub (R := ℚ) (by omega : 3 ≤ n)]; norm_num
  · have hne : SimpleGraph.eraseOrderEmb r a ≠ SimpleGraph.eraseOrderEmb r b := fun h ↦ hab (hinj h)
    have h0_iff : ((SimpleGraph.eraseOrderEmb r a).1 = 0 ∧
        (SimpleGraph.eraseOrderEmb r b).1 = n - 1) ∨
        ((SimpleGraph.eraseOrderEmb r a).1 = n - 1 ∧
        (SimpleGraph.eraseOrderEmb r b).1 = 0) ↔
        (a.1 = 0 ∧ b.1 = n - 2) ∨ (a.1 = n - 2 ∧ b.1 = 0) := by
      rw [eraseOrderEmb_eq_zero_iff hn hr0 a, eraseOrderEmb_eq_last_iff hn hrn b,
        eraseOrderEmb_eq_last_iff hn hrn a, eraseOrderEmb_eq_zero_iff hn hr0 b]
    by_cases h0 : (a.1 = 0 ∧ b.1 = n - 2) ∨ (a.1 = n - 2 ∧ b.1 = 0)
    · have hnot_adj : ¬(graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj
          (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) := by
        rw [graphKnDeleteEdgeSub_adj_iff]
        rcases h0_iff.2 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun hadj_e ↦ hadj_e.2.1 ⟨h1, h2⟩
        · exact fun hadj_e ↦ hadj_e.2.2.1 ⟨h1, h2⟩
      dsimp only [r] at hne hnot_adj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_adj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
        ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      ring
    · have hadj : (graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj
          (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) := by
        have h0' : ¬(((SimpleGraph.eraseOrderEmb r a).1 = 0 ∧
              (SimpleGraph.eraseOrderEmb r b).1 = n - 1) ∨
              ((SimpleGraph.eraseOrderEmb r a).1 = n - 1 ∧
              (SimpleGraph.eraseOrderEmb r b).1 = 0)) := fun h ↦ h0 (h0_iff.1 h)
        dsimp only [r] at hne_ar hne_br
        rw [graphKnDeleteEdgeSub_adj_iff]
        exact ⟨hne, fun h ↦ h0' (Or.inl h), fun h ↦ h0' (Or.inr h),
          fun h ↦ hne_ar h.1, fun h ↦ hne_br h.1⟩
      dsimp only [r] at hne hadj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
      ring

/-! ### 3. Bordered Diagonal (Arrowhead) Determinant and Row/Column Operations -/

private def arrowMatrix {p : ℕ} {R : Type*} [Zero R] (d c r : Fin p → R) (z : R) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
  Matrix.of fun i j ↦
    if hi : i.1 < p then
      if _hj : j.1 < p then
        if i.1 = j.1 then d ⟨i.1, hi⟩ else 0
      else c ⟨i.1, hi⟩
    else
      if hj : j.1 < p then r ⟨j.1, hj⟩ else z

private lemma arrowMatrix_det {p : ℕ} {R : Type*} [CommRing R]
    (d c r : Fin p → R) (z : R) :
    (arrowMatrix d c r z).det =
      z * (∏ i : Fin p, d i) -
        ∑ i : Fin p, c i * r i * ∏ j ∈ Finset.univ.erase i, d j := by
  induction p with
  | zero =>
    rw [Matrix.det_fin_one]
    simp [arrowMatrix]
  | succ q ih =>
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h0 : (-1 : R) ^ (0 : Fin (q + 2)).1 * arrowMatrix d c r z 0 0 *
        ((arrowMatrix d c r z).submatrix (0 : Fin (q + 2)).succAbove Fin.succ).det =
        d 0 * (arrowMatrix (d ∘ Fin.succ) (c ∘ Fin.succ) (r ∘ Fin.succ) z).det := by
      have hsub : (arrowMatrix d c r z).submatrix (0 : Fin (q + 2)).succAbove Fin.succ =
          arrowMatrix (d ∘ Fin.succ) (c ∘ Fin.succ) (r ∘ Fin.succ) z := by
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, arrowMatrix, Matrix.of_apply,
          Fin.val_succ, Function.comp_apply]
        split_ifs <;> first | rfl | exfalso; omega
      have ha00 : arrowMatrix d c r z 0 0 = d 0 := by simp [arrowMatrix]
      rw [hsub, ha00]
      simp
    have htail : (∑ i : Fin (q + 1),
        (-1 : R) ^ i.succ.1 * arrowMatrix d c r z i.succ 0 *
          ((arrowMatrix d c r z).submatrix i.succ.succAbove Fin.succ).det) =
        -(c 0 * r 0 * ∏ j : Fin q, d j.succ) := by
      rw [Finset.sum_eq_single (Fin.last q)]
      · set B : Matrix (Fin (q + 1)) (Fin (q + 1)) R :=
          (arrowMatrix d c r z).submatrix (Fin.last q).succ.succAbove Fin.succ
        have hB_det : B.det = (-1 : R) ^ q * c 0 * ∏ j : Fin q, d j.succ := by
          rw [Matrix.det_succ_row_zero B, Finset.sum_eq_single (Fin.last q)]
          · have hB0 : B 0 (Fin.last q) = c 0 := by
              simp [B, arrowMatrix, Fin.succ_last, Fin.succAbove_last]
            have hBsub : B.submatrix Fin.succ (Fin.last q).succAbove =
                Matrix.diagonal (d ∘ Fin.succ) := by
              refine Matrix.ext fun a b ↦ ?_
              simp only [B, Matrix.submatrix_apply, Fin.succ_last, Fin.succAbove_last,
                Matrix.diagonal_apply, Function.comp_apply, arrowMatrix, Matrix.of_apply,
                Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
              split_ifs <;> first | rfl | exfalso; omega
            rw [hB0, hBsub, Matrix.det_diagonal]
            simp [mul_assoc]
          · intro b _ hb
            have hblt : b.1 < q := lt_of_le_of_ne (Nat.le_of_lt_succ b.2) (Fin.val_ne_of_ne hb)
            have hB0b : B 0 b = 0 := by
              simp [B, arrowMatrix, Fin.succ_last, Fin.succAbove_last, hblt]
            simp [hB0b]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrlast : arrowMatrix d c r z (Fin.last q).succ 0 = r 0 := by simp [arrowMatrix]
        rw [hrlast, hB_det]
        change (-1 : R) ^ (q + 1) * r 0 * ((-1 : R) ^ q * c 0 * ∏ j : Fin q, d j.succ) =
          -(c 0 * r 0 * ∏ j : Fin q, d j.succ)
        have hneg1 : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        calc (-1 : R) ^ (q + 1) * r 0 * ((-1 : R) ^ q * c 0 * ∏ j : Fin q, d j.succ)
            = -1 * ((-1 : R) ^ q * (-1 : R) ^ q) * (c 0 * r 0 * ∏ j : Fin q, d j.succ) := by
                rw [pow_succ']; ring
          _ = -(c 0 * r 0 * ∏ j : Fin q, d j.succ) := by rw [hneg1]; ring
      · intro i _ hi
        have hilt : i.1 < q := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (Fin.val_ne_of_ne hi)
        have hai0 : arrowMatrix d c r z i.succ 0 = 0 := by simp [arrowMatrix, hilt]
        simp [hai0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, htail, ih, Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Function.comp_apply]
    have herase0 : (Finset.univ : Finset (Fin q)).image Fin.succ =
        Finset.univ.erase (0 : Fin (q + 1)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Fin.succ_ne_zero j, fun hx0 ↦ Fin.exists_succ_eq.mpr hx0⟩
    have hprod0 : (∏ j ∈ Finset.univ.erase (0 : Fin (q + 1)), d j) = ∏ j : Fin q, d j.succ := by
      rw [← herase0, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
    have hsum_erase : (∑ x : Fin q, c x.succ * r x.succ *
        (d 0 * ∏ j ∈ Finset.univ.erase x, d j.succ)) =
        ∑ x : Fin q, c x.succ * r x.succ * ∏ j ∈ Finset.univ.erase x.succ, d j := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h0mem : (0 : Fin (q + 1)) ∈ Finset.univ.erase x.succ :=
        Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero x).symm, Finset.mem_univ 0⟩
      have himg : ((Finset.univ.erase x.succ).erase (0 : Fin (q + 1))) =
          (Finset.univ.erase x).image Fin.succ := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · rintro ⟨hy0, hyx⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hy0
          exact ⟨j, fun h ↦ hyx (congrArg Fin.succ h), rfl⟩
        · rintro ⟨j, hjx, rfl⟩
          exact ⟨Fin.succ_ne_zero j, fun h ↦ hjx (Fin.succ_injective _ h)⟩
      have hprod_x : (∏ j ∈ Finset.univ.erase x.succ, d j) =
          d 0 * ∏ j ∈ Finset.univ.erase x, d j.succ := by
        rw [← Finset.mul_prod_erase _ _ h0mem, himg,
          Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
      rw [← hprod_x]
    have hsum_dist : d 0 * (∑ x : Fin q, c x.succ * r x.succ *
        ∏ j ∈ Finset.univ.erase x, d j.succ) =
        ∑ x : Fin q, c x.succ * r x.succ * ∏ j ∈ Finset.univ.erase x.succ, d j := by
      rw [Finset.mul_sum, ← hsum_erase]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hprod0, mul_sub, hsum_dist, sub_add_eq_sub_sub, sub_sub]
    ring

private lemma det_add_cols_to_zero {p : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) R) :
    (Matrix.of fun i j : Fin (p + 1) ↦ if j = 0 then ∑ b : Fin (p + 1), A i b else A i j).det =
      A.det := by
  suffices ∀ s : Finset (Fin (p + 1)), (0 : Fin (p + 1)) ∉ s →
      (Matrix.of fun i j : Fin (p + 1) ↦
        if j = 0 then A i 0 + ∑ b ∈ s, A i b else A i j).det = A.det by
    have heq : (Matrix.of fun i j : Fin (p + 1) ↦
        if j = 0 then ∑ b : Fin (p + 1), A i b else A i j) =
        Matrix.of fun i j : Fin (p + 1) ↦
          if j = 0 then A i 0 + ∑ b ∈ Finset.univ.erase 0, A i b else A i j := by
      ext i j; by_cases hj : j = 0
      · subst hj
        simp only [Matrix.of_apply, ↓reduceIte,
          Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (p + 1)))]
      · simp [hj]
    rw [heq]; exact this _ (Finset.notMem_erase 0 _)
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    have heq : (Matrix.of fun i j : Fin (p + 1) ↦
        if j = 0 then A i 0 + ∑ b ∈ (∅ : Finset (Fin (p + 1))), A i b else A i j) = A := by
      ext i j; by_cases hj : j = 0 <;> simp [hj]
    rw [heq]
  | insert b₀ s hb₀ ih =>
    have hb0_ne : (0 : Fin (p + 1)) ≠ b₀ := fun h ↦ hs (Finset.mem_insert.mpr (Or.inl h))
    let M := Matrix.of fun i j : Fin (p + 1) ↦
      if j = 0 then A i 0 + ∑ b ∈ s, A i b else A i j
    have hupd : (Matrix.of fun i j : Fin (p + 1) ↦
        if j = 0 then A i 0 + ∑ b ∈ insert b₀ s, A i b else A i j) =
        M.updateCol 0 (fun i ↦ M i 0 + (1 : R) • M i b₀) := by
      ext i j; by_cases hj : j = 0
      · subst hj; simp [M, hb₀, hb0_ne.symm]; ring
      · simp [M, hj]
    rw [hupd, Matrix.det_updateCol_add_smul_self M hb0_ne 1,
      ih fun h ↦ hs (Finset.mem_insert.mpr (Or.inr h))]

private lemma det_add_smul_row_to_set {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (s : Finset ι) (r₀ : ι) (hr₀ : r₀ ∉ s) (c : R) :
    (Matrix.of fun i j : ι ↦ if i ∈ s then A i j + c * A r₀ j else A i j).det = A.det := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : (Matrix.of fun i j : ι ↦
        if i ∈ (∅ : Finset ι) then A i j + c * A r₀ j else A i j) = A := by ext i j; simp
    rw [heq]
  | insert i₀ s hi₀ ih =>
    have hi0_ne : i₀ ≠ r₀ := fun h ↦ hr₀ (Finset.mem_insert.mpr (Or.inl h.symm))
    have hr₀' : r₀ ∉ s := fun h ↦ hr₀ (Finset.mem_insert.mpr (Or.inr h))
    let M := Matrix.of fun i j : ι ↦ if i ∈ s then A i j + c * A r₀ j else A i j
    have hupd : (Matrix.of fun i j : ι ↦
        if i ∈ insert i₀ s then A i j + c * A r₀ j else A i j) =
        M.updateRow i₀ (M i₀ + c • M r₀) := by
      ext i j; by_cases hi : i = i₀
      · subst hi; simp [M, hi₀, hr₀']
      · simp [M, hi]
    rw [hupd, Matrix.det_updateRow_add_smul_self M hi0_ne c, ih hr₀']

private lemma det_add_smul_col_to_set {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (s : Finset ι) (c₀ : ι) (hc₀ : c₀ ∉ s) (c : R) :
    (Matrix.of fun i j : ι ↦ if j ∈ s then A i j + c * A i c₀ else A i j).det = A.det := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : (Matrix.of fun i j : ι ↦
        if j ∈ (∅ : Finset ι) then A i j + c * A i c₀ else A i j) = A := by ext i j; simp
    rw [heq]
  | insert j₀ s hj₀ ih =>
    have hj0_ne : j₀ ≠ c₀ := fun h ↦ hc₀ (Finset.mem_insert.mpr (Or.inl h.symm))
    have hc₀' : c₀ ∉ s := fun h ↦ hc₀ (Finset.mem_insert.mpr (Or.inr h))
    let M := Matrix.of fun i j : ι ↦ if j ∈ s then A i j + c * A i c₀ else A i j
    have hupd : (Matrix.of fun i j : ι ↦
        if j ∈ insert j₀ s then A i j + c * A i c₀ else A i j) =
        M.updateCol j₀ (fun i ↦ M i j₀ + c • M i c₀) := by
      ext i j; by_cases hj : j = j₀
      · subst hj; simp [M, hj₀, hc₀']
      · simp [M, hj]
    rw [hupd, Matrix.det_updateCol_add_smul_self M hj0_ne c, ih hc₀']

/-- **Reduced Laplacian determinant of $G'_{n-k}$**: for $n \ge 3$ and
$1 \le k \le n - 2$,
$\det(\widetilde{L}(G'_{n-k})) = n^{n-2-k}(n-1)^{k-1}\left((n - 3 - k) +
\frac{2nk + n - k - 2}{n(n-1)}\right)$. -/
theorem det_reducedLapMatrix_graphKnDeleteEdgeSub {n k : ℕ} (hn : 3 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n)
    [DecidableRel (graphKnDeleteEdgeSub n k (by omega) (by omega)).Adj] :
    (reducedLapMatrix ℚ (graphKnDeleteEdgeSub n k (by omega) (by omega))
      ⟨n - 1 - k, by omega⟩).det =
      (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) * ((n : ℚ) - 1) ^ ((k : ℤ) - 1) *
        (((n : ℚ) - 3 - (k : ℚ)) +
          (2 * (n : ℚ) * (k : ℚ) + (n : ℚ) - (k : ℚ) - 2) / ((n : ℚ) * ((n : ℚ) - 1))) := by
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  set m : ℕ := Fintype.card (Fin n) - 1
  have hm_eq : m = n - 1 := by simp [m]
  have hm2 : 2 ≤ m := by omega
  let e : Fin ((n - 2) + 1) ≃ Fin m := finCongr (by omega)
  let M : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) ℚ :=
    (reducedLapMatrix ℚ (graphKnDeleteEdgeSub n k _ _) r).submatrix e e
  have hdet_M : (reducedLapMatrix ℚ (graphKnDeleteEdgeSub n k _ _) r).det =
      M.det := (Matrix.det_submatrix_equiv_self e _).symm
  have hM_entry : ∀ a b : Fin ((n - 2) + 1),
      M a b =
        if a = b then
          if a.1 = 0 then (n : ℚ) - 2
          else if a.1 < n - 1 - k then (n : ℚ) - 1
          else if a.1 < n - 2 then (n : ℚ) - 2
          else (n : ℚ) - 3
        else if (a.1 = 0 ∧ b.1 = n - 2) ∨ (a.1 = n - 2 ∧ b.1 = 0) then 0
        else -1 := by
    intro a b
    dsimp only [M, Matrix.submatrix_apply]
    rw [reducedLapMatrix_graphKnDeleteEdgeSub_entry hn hk1 hk2]
    simp only [e, finCongr_apply, Fin.ext_iff, Fin.val_cast]
  let M₁ : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) ℚ :=
    Matrix.of fun a b ↦ if b = 0 then ∑ j : Fin ((n - 2) + 1), M a j else M a b
  have hM₁_entry : ∀ a b : Fin ((n - 2) + 1),
      M₁ a b =
        if b = 0 then
          if a.1 < n - 1 - k then 1 else 0
        else M a b := by
    intro a b
    simp only [M₁, Matrix.of_apply]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [↓reduceIte]
      have ha_le : a.1 ≤ n - 2 := by omega
      have hsum_all : (∑ j : Fin ((n - 2) + 1), M a j) =
          M a a + ∑ j ∈ Finset.univ.erase a, M a j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      rw [hsum_all]
      by_cases ha0 : a.1 = 0
      · have ha_eq : a = 0 := Fin.ext ha0; subst ha_eq
        let last : Fin ((n - 2) + 1) := ⟨n - 2, by omega⟩
        have hlast_mem : last ∈ Finset.univ.erase (0 : Fin ((n - 2) + 1)) :=
          Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega,
            Finset.mem_univ last⟩
        rw [← Finset.add_sum_erase _ _ hlast_mem]
        have hM00 : M 0 0 = (n : ℚ) - 2 := by simp [hM_entry]
        have hM0last : M 0 last = 0 := by
          have hne : (0 : Fin ((n - 2) + 1)) ≠ last :=
            fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
          simp [hM_entry, hne, last]
        have hrest : (∑ j ∈ (Finset.univ.erase (0 : Fin ((n - 2) + 1))).erase last, M 0 j) =
            -((n : ℚ) - 3) := by
          have hcard : ((Finset.univ.erase (0 : Fin ((n - 2) + 1))).erase last).card = n - 3 := by
            rw [Finset.card_erase_of_mem hlast_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]; omega
          rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℚ)) fun j hj ↦ ?_,
            Finset.sum_const, hcard, nsmul_eq_mul]
          · rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
          · have hj1 := Finset.mem_erase.mp hj; have hj2 := Finset.mem_erase.mp hj1.2
            have hne0 : (0 : Fin ((n - 2) + 1)) ≠ j := hj2.1.symm
            have hnel : j.1 ≠ n - 2 := fun h ↦ hj1.1 (Fin.ext h)
            simp only [hM_entry, hne0, ↓reduceIte, hnel, Fin.val_zero, and_false, false_or]
            split_ifs <;> first | (exfalso; omega) | rfl
        rw [hM00, hM0last, hrest]
        have hlt : (0 : Fin ((n - 2) + 1)).1 < n - 1 - k := by dsimp; omega
        simp only [hlt, ↓reduceIte]; ring
      · by_cases halast : a.1 = n - 2
        · let zero : Fin ((n - 2) + 1) := 0
          have hzero_mem : zero ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨fun h ↦ ha0 (congrArg Fin.val h).symm, Finset.mem_univ zero⟩
          rw [← Finset.add_sum_erase _ _ hzero_mem]
          have hMaa : M a a = (n : ℚ) - 3 := by
            simp only [hM_entry, ↓reduceIte, halast]; split_ifs <;> first | (exfalso; omega) | rfl
          have hMaz : M a zero = 0 := by
            have hne : a ≠ zero := fun h ↦ ha0 (congrArg Fin.val h)
            simp [hM_entry, hne, halast, zero]
          have hrest : (∑ j ∈ (Finset.univ.erase a).erase zero, M a j) = -((n : ℚ) - 3) := by
            have hcard : ((Finset.univ.erase a).erase zero).card = n - 3 := by
              rw [Finset.card_erase_of_mem hzero_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]; omega
            rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℚ)) fun j hj ↦ ?_,
              Finset.sum_const, hcard, nsmul_eq_mul]
            · rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
            · have hj1 := Finset.mem_erase.mp hj; have hj2 := Finset.mem_erase.mp hj1.2
              have hnea : a ≠ j := hj2.1.symm
              have hj0 : j.1 ≠ 0 := fun h ↦ hj1.1 (Fin.ext h)
              simp only [hM_entry, hnea, ↓reduceIte, ha0, hj0, false_and, and_false, or_false]
          rw [hMaa, hMaz, hrest]
          have hnlt : ¬a.1 < n - 1 - k := by omega
          simp only [hnlt, ↓reduceIte]; ring
        · have hrest : (∑ j ∈ Finset.univ.erase a, M a j) = -((n : ℚ) - 2) := by
            have hcard : (Finset.univ.erase a).card = n - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℚ)) fun j hj ↦ ?_,
              Finset.sum_const, hcard, nsmul_eq_mul]
            · rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
            · have hnea : a ≠ j := (Finset.mem_erase.mp hj).1.symm
              simp only [hM_entry, hnea, ↓reduceIte, ha0, halast, false_and, or_false]
          rw [hrest]
          by_cases har : a.1 < n - 1 - k
          · have hMaa : M a a = (n : ℚ) - 1 := by simp [hM_entry, ha0, har]
            rw [hMaa]; simp only [har, ↓reduceIte]; ring
          · have hMaa : M a a = (n : ℚ) - 2 := by
              have halt : a.1 < n - 2 := by omega
              simp [hM_entry, ha0, har, halt]
            rw [hMaa]; simp only [har, ↓reduceIte]; ring
    · simp [hb0]
  let s_top : Finset (Fin ((n - 2) + 1)) :=
    Finset.univ.filter fun a : Fin ((n - 2) + 1) ↦ 0 < a.1 ∧ a.1 < n - 1 - k
  have h0_not_top : (0 : Fin ((n - 2) + 1)) ∉ s_top := by simp [s_top]
  let M₂ : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) ℚ :=
    Matrix.of fun a b ↦ if a ∈ s_top then M₁ a b + (-1 : ℚ) * M₁ 0 b else M₁ a b
  have hM₂_entry : ∀ a b : Fin ((n - 2) + 1),
      M₂ a b =
        if b = 0 then if a = 0 then 1 else 0
        else if a ∈ s_top then M a b - M 0 b
        else M a b := by
    intro a b
    simp only [M₂, Matrix.of_apply, hM₁_entry]
    by_cases hb0 : b = 0
    · subst hb0
      have ha_le : a.1 ≤ n - 2 := by omega
      have hnk : 0 < n - 1 - k := by omega
      simp only [↓reduceIte, s_top, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, Fin.val_zero, hnk]
      split_ifs <;> first | (exfalso; omega) | ring
    · simp only [hb0, ↓reduceIte]; split_ifs <;> ring
  let s_cols : Finset (Fin ((n - 2) + 1)) :=
    Finset.univ.filter fun b : Fin ((n - 2) + 1) ↦ 0 < b.1 ∧ b.1 < n - 2
  have h0_not_cols : (0 : Fin ((n - 2) + 1)) ∉ s_cols := by simp [s_cols]
  let M₃ : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) ℚ :=
    Matrix.of fun a b ↦ if b ∈ s_cols then M₂ a b + (1 : ℚ) * M₂ a 0 else M₂ a b
  have hM₃_det : M₃.det = M.det := by
    rw [det_add_smul_col_to_set M₂ s_cols 0 h0_not_cols 1,
      det_add_smul_row_to_set M₁ s_top 0 h0_not_top (-1),
      det_add_cols_to_zero M]
  have hM₃_row0 : ∀ b : Fin ((n - 2) + 1), M₃ 0 b = if b = 0 then 1 else 0 := by
    intro b; have hb_le : b.1 ≤ n - 2 := by omega
    simp only [M₃, Matrix.of_apply, hM₂_entry, h0_not_top, ↓reduceIte, hM_entry, s_cols,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | (exfalso; omega) | ring
  have hM₃_succ : ∀ a' b' : Fin (n - 2),
      M₃ a'.succ b'.succ =
        if a' = b' then
          if a'.1 < n - 2 - k then (n : ℚ)
          else if a'.1 < n - 3 then (n : ℚ) - 2
          else (n : ℚ) - 3
        else if a'.1 < n - 2 - k then
          if b'.1 = n - 3 then -1 else 0
        else -1 := by
    intro a' b'
    have ha_le : a'.1 ≤ n - 3 := by omega
    have hb_le : b'.1 ≤ n - 3 := by omega
    have hcol0 : M₂ a'.succ 0 = 0 := by simp [hM₂_entry, Fin.succ_ne_zero a']
    have hstep : M₃ a'.succ b'.succ = M₂ a'.succ b'.succ := by
      simp only [M₃, Matrix.of_apply, hcol0, mul_zero, add_zero, ite_self]
    rw [hstep]
    simp only [hM₂_entry, Fin.succ_ne_zero b', ↓reduceIte, hM_entry, s_top,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
    split_ifs <;> (try simp only [false_and, and_false, or_false] at *) <;>
      first | (exfalso; omega) | ring
  have hM₃_sub : M₃.det = (M₃.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero M₃]
    rw [Finset.sum_eq_single (0 : Fin ((n - 2) + 1))]
    · simp [hM₃_row0]
    · intro b _ hb
      simp [hM₃_row0, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  let N : Matrix (Fin ((n - 3) + 1)) (Fin ((n - 3) + 1)) ℚ :=
    (M₃.submatrix Fin.succ Fin.succ).submatrix (finCongr (by omega)) (finCongr (by omega))
  have hN_det : (M₃.submatrix Fin.succ Fin.succ).det = N.det :=
    (Matrix.det_submatrix_equiv_self (finCongr (by omega)) _).symm
  let s_bot : Finset (Fin ((n - 3) + 1)) :=
    Finset.univ.filter fun a' : Fin ((n - 3) + 1) ↦ n - 2 - k ≤ a'.1 ∧ a'.1 < n - 3
  have hlast_not_bot : Fin.last (n - 3) ∉ s_bot := by simp [s_bot]
  let N' : Matrix (Fin ((n - 3) + 1)) (Fin ((n - 3) + 1)) ℚ :=
    Matrix.of fun a' b' ↦
      if a' ∈ s_bot then N a' b' + (-1 : ℚ) * N (Fin.last (n - 3)) b' else N a' b'
  have hN'_det : N'.det = N.det :=
    det_add_smul_row_to_set N s_bot (Fin.last (n - 3)) hlast_not_bot (-1)
  let d : Fin (n - 3) → ℚ := fun i ↦ if i.1 < n - 2 - k then (n : ℚ) else (n : ℚ) - 1
  let c : Fin (n - 3) → ℚ := fun i ↦ if i.1 < n - 2 - k then -1 else -((n : ℚ) - 2)
  let rv : Fin (n - 3) → ℚ := fun _ ↦ -1
  have hN_entry : ∀ a' b' : Fin ((n - 3) + 1),
      N a' b' =
        if a' = b' then
          if a'.1 < n - 2 - k then (n : ℚ)
          else if a'.1 < n - 3 then (n : ℚ) - 2
          else (n : ℚ) - 3
        else if a'.1 < n - 2 - k then
          if b'.1 = n - 3 then -1 else 0
        else -1 := by
    intro a' b'
    simp only [N, Matrix.submatrix_apply, finCongr_apply, hM₃_succ,
      Fin.ext_iff, Fin.val_cast]
  have hN_last_lt : ∀ b' : Fin ((n - 3) + 1), b'.1 < n - 3 → N (Fin.last (n - 3)) b' = -1 := by
    intro b' hb; simp only [hN_entry, Fin.ext_iff, Fin.val_last]
    split_ifs <;> first | (exfalso; omega) | rfl
  have hN_last_last : N (Fin.last (n - 3)) (Fin.last (n - 3)) = (n : ℚ) - 3 := by
    simp only [hN_entry, Fin.val_last]; split_ifs <;> first | (exfalso; omega) | rfl
  have hN'_eq : N' = arrowMatrix d c rv ((n : ℚ) - 3) := by
    refine Matrix.ext fun a' b' ↦ ?_
    have ha_le : a'.1 ≤ n - 3 := by omega
    have hb_le : b'.1 ≤ n - 3 := by omega
    by_cases ha_lt : a'.1 < n - 3
    · by_cases hb_lt : b'.1 < n - 3
      · simp only [N', Matrix.of_apply, arrowMatrix, ha_lt, hb_lt, ↓reduceDIte, d, s_bot,
          Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          hN_entry, Fin.ext_iff, Fin.val_last]
        split_ifs <;> first | (exfalso; omega) | ring
      · simp only [N', Matrix.of_apply, arrowMatrix, ha_lt, hb_lt, ↓reduceDIte, c, s_bot,
          Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        have hb_eq : b' = Fin.last (n - 3) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hb_eq
        simp only [hN_last_last, hN_entry, Fin.ext_iff, Fin.val_last]
        split_ifs <;> first | (exfalso; omega) | ring
    · have ha_eq : a' = Fin.last (n - 3) := Fin.ext (by simp only [Fin.val_last]; omega)
      subst ha_eq
      by_cases hb_lt : b'.1 < n - 3
      · simp only [N', Matrix.of_apply, hlast_not_bot, ↓reduceIte, hN_last_lt b' hb_lt,
          arrowMatrix, hb_lt, ↓reduceDIte, rv, Fin.val_last, lt_irrefl]
      · have hb_eq : b' = Fin.last (n - 3) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hb_eq
        simp only [N', Matrix.of_apply, hlast_not_bot, ↓reduceIte, hN_last_last,
          arrowMatrix, Fin.val_last, lt_irrefl, ↓reduceDIte]
  rw [hdet_M, ← hM₃_det, hM₃_sub, hN_det, ← hN'_det, hN'_eq, arrowMatrix_det]
  let s₁ : Finset (Fin (n - 3)) := Finset.univ.filter fun i : Fin (n - 3) ↦ i.1 < n - 2 - k
  let s₂ : Finset (Fin (n - 3)) := Finset.univ.filter fun i : Fin (n - 3) ↦ ¬i.1 < n - 2 - k
  have hs_disj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hs_union : s₁ ∪ s₂ = Finset.univ := by
    ext i
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.1 < n - 2 - k <;> simp [h]
  have hs1_card : s₁.card = n - 2 - k := by
    have hbij : s₁ =
        Finset.univ.image (fun j : Fin (n - 2 - k) ↦ (⟨j.1, by omega⟩ : Fin (n - 3))) := by
      ext i
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hs2_card : s₂.card = k - 1 := by
    have hcard := Finset.card_union_of_disjoint hs_disj
    rw [hs_union, Finset.card_univ, Fintype.card_fin, hs1_card] at hcard; omega
  have hprod_all : (∏ i : Fin (n - 3), d i) =
      (n : ℚ) ^ (n - 2 - k) * ((n : ℚ) - 1) ^ (k - 1) := by
    rw [← hs_union, Finset.prod_union hs_disj,
      Finset.prod_congr rfl (fun i hi ↦ show d i = (n : ℚ) by
        simp [d, (Finset.mem_filter.mp hi).2]),
      Finset.prod_congr rfl (fun i hi ↦ show d i = (n : ℚ) - 1 by
        simp [d, (Finset.mem_filter.mp hi).2]),
      Finset.prod_const, hs1_card, Finset.prod_const, hs2_card]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have herase_s1 : ∀ i ∈ s₁,
      (∏ j ∈ Finset.univ.erase i, d j) =
        (n : ℚ) ^ ((n : ℤ) - 3 - (k : ℤ)) * ((n : ℚ) - 1) ^ (k - 1) := by
    intro i hi
    have hmul := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
    have hdi : d i = (n : ℚ) := by simp [d, (Finset.mem_filter.mp hi).2]
    rw [hprod_all, hdi, mul_comm] at hmul
    rw [eq_div_of_mul_eq hn0 hmul, ← zpow_natCast (n : ℚ) (n - 2 - k),
      show ((n - 2 - k : ℕ) : ℤ) = (n : ℤ) - 2 - (k : ℤ) by omega,
      mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ hn0,
      show (n : ℤ) - 2 - (k : ℤ) - 1 = (n : ℤ) - 3 - (k : ℤ) by ring]
  have herase_s2 : ∀ i ∈ s₂,
      (∏ j ∈ Finset.univ.erase i, d j) =
        (n : ℚ) ^ (n - 2 - k) * ((n : ℚ) - 1) ^ ((k : ℤ) - 2) := by
    intro i hi
    have hmul := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
    have hdi : d i = (n : ℚ) - 1 := by simp [d, (Finset.mem_filter.mp hi).2]
    rw [hprod_all, hdi, mul_comm] at hmul
    rw [eq_div_of_mul_eq hn1 hmul, ← zpow_natCast ((n : ℚ) - 1) (k - 1),
      show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
      mul_div_assoc, div_eq_mul_inv, ← zpow_sub_one₀ hn1,
      show (k : ℤ) - 1 - 1 = (k : ℤ) - 2 by ring]
  have hsum : (∑ i : Fin (n - 3), c i * rv i * ∏ j ∈ Finset.univ.erase i, d j) =
      ((n : ℚ) - 2 - (k : ℚ)) * (n : ℚ) ^ ((n : ℤ) - 3 - (k : ℤ)) * ((n : ℚ) - 1) ^ (k - 1) +
        ((k : ℚ) - 1) * ((n : ℚ) - 2) * (n : ℚ) ^ (n - 2 - k) * ((n : ℚ) - 1) ^ ((k : ℤ) - 2) := by
    conv_lhs => arg 1; rw [← hs_union]
    rw [Finset.sum_union hs_disj,
      Finset.sum_congr rfl (fun i hi ↦ show c i * rv i * ∏ j ∈ Finset.univ.erase i, d j =
        (n : ℚ) ^ ((n : ℤ) - 3 - (k : ℤ)) * ((n : ℚ) - 1) ^ (k - 1) by
        rw [herase_s1 i hi]; simp [c, rv, (Finset.mem_filter.mp hi).2]),
      Finset.sum_congr rfl (fun i hi ↦ show c i * rv i * ∏ j ∈ Finset.univ.erase i, d j =
        ((n : ℚ) - 2) * (n : ℚ) ^ (n - 2 - k) * ((n : ℚ) - 1) ^ ((k : ℤ) - 2) by
        rw [herase_s2 i hi]; simp [c, rv, (Finset.mem_filter.mp hi).2]; ring),
      Finset.sum_const, hs1_card, nsmul_eq_mul,
      Nat.cast_sub (by omega : k ≤ n - 2), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
      Finset.sum_const, hs2_card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  rw [hprod_all, hsum]
  set P : ℚ := (n : ℚ) ^ ((n : ℤ) - 3 - (k : ℤ))
  set Q : ℚ := ((n : ℚ) - 1) ^ ((k : ℤ) - 2)
  have hPn : (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) = (n : ℚ) * P := by
    dsimp only [P]
    rw [show (n : ℤ) - 2 - (k : ℤ) = ((n : ℤ) - 3 - (k : ℤ)) + 1 by ring, zpow_add_one₀ hn0]
    ring
  have hPn_nat : (n : ℚ) ^ (n - 2 - k) = (n : ℚ) * P := by
    rw [← zpow_natCast (n : ℚ) (n - 2 - k),
      show ((n - 2 - k : ℕ) : ℤ) = (n : ℤ) - 2 - (k : ℤ) by omega, hPn]
  have hQn1 : ((n : ℚ) - 1) ^ ((k : ℤ) - 1) = ((n : ℚ) - 1) * Q := by
    dsimp only [Q]
    rw [show (k : ℤ) - 1 = ((k : ℤ) - 2) + 1 by ring, zpow_add_one₀ hn1]
    ring
  have hQn1_nat : ((n : ℚ) - 1) ^ (k - 1) = ((n : ℚ) - 1) * Q := by
    rw [← zpow_natCast ((n : ℚ) - 1) (k - 1),
      show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega, hQn1]
  rw [hPn, hPn_nat, hQn1, hQn1_nat]
  generalize P = p, Q = q
  field_simp [hn0, hn1]
  ring

/-- **Theorem 4.1(1)**: for $n \ge 3$, $|\mathcal{T}'_n| = n^{n-3}(n-2)$. -/
theorem card_uprootedSpanningTreeAt_knDeleteEdge_top {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨n - 1, by omega⟩) =
      n ^ (n - 3) * (n - 2) := by
  rw [card_uprootedSpanningTreeAt_knDeleteEdge_last hn, spanningTreeCount_knDeleteEdge hn]

/-- **Theorem 4.1(2)**: for $n \ge 3$ and $1 \le k \le n - 2$,
$|\mathcal{T}'_{n-k}| = n^{n-2-k}(n-1)^{k-1}\left((n - 3 - k) +
\frac{2nk + n - k - 2}{n(n-1)}\right)$. -/
theorem card_uprootedSpanningTreeAt_knDeleteEdge {n k : ℕ} (hn : 3 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n) :
    (Nat.card (UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨n - 1 - k, by omega⟩) : ℚ) =
      (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) * ((n : ℚ) - 1) ^ ((k : ℤ) - 1) *
        (((n : ℚ) - 3 - (k : ℚ)) +
          (2 * (n : ℚ) * (k : ℚ) + (n : ℚ) - (k : ℚ) - 2) / ((n : ℚ) * ((n : ℚ) - 1))) := by
  classical
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  rw [card_uprootedSpanningTreeAt_knDeleteEdge_eq_spanningTreeCount n k (by omega) (by omega),
    ← det_reducedLapMatrix_eq_spanningTreeCount ℚ
      (graphKnDeleteEdgeSub n k (by omega) (by omega)) r]
  exact det_reducedLapMatrix_graphKnDeleteEdgeSub hn hk1 hk2

end RootedKnDeleteEdge

/-! ### 4. Root Decomposition and Combinatorial Identities
(`\label{eq:sec5_sum}`–`\label{eq:kn-e}`) -/

section IdentitiesKnDeleteEdge

/-- For $n \ge 3$, no spanning tree of $K_n \setminus \{e_{1,n}\}$ is uprooted at vertex $1$
(0-indexed `0`), since `0` is the minimum element of `Fin n`. -/
theorem isEmpty_uprootedSpanningTreeAt_knDeleteEdge_zero {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨0, by omega⟩) := by
  refine ⟨fun T ↦ ?_⟩
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  obtain ⟨p⟩ := T.1.isTree.connected.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  have hlt := T.2 p.snd (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne.symm))
  exact Nat.not_lt_zero p.snd.1 hlt

/-- **Decomposition (`\label{eq:sec5_sum}` and `\label{eq:prop_sec05}`)**: for $n \ge 3$,
$|\mathcal{U}'_{K_n}| = \sum_{k=0}^{n-2} |\mathcal{T}'_{n-k}| = n^{n-3}(n-2) +
\sum_{k=1}^{n-2} n^{n-2-k}(n-1)^{k-1}\left((n - 3 - k) + \frac{2nk + n - k - 2}{n(n-1)}\right)$. -/
theorem card_uprootedSpanningTree_knDeleteEdge_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    (Nat.card (UprootedSpanningTree (knDeleteEdge n (by omega))) : ℚ) =
      (n : ℚ) ^ (n - 3) * ((n : ℚ) - 2) +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) * ((n : ℚ) - 1) ^ ((k : ℤ) - 1) *
            (((n : ℚ) - 3 - (k : ℚ)) +
              (2 * (n : ℚ) * (k : ℚ) + (n : ℚ) - (k : ℚ) - 2) /
                ((n : ℚ) * ((n : ℚ) - 1))) := by
  have : IsEmpty (UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨0, by omega⟩) :=
    isEmpty_uprootedSpanningTreeAt_knDeleteEdge_zero hn
  have hpart : Nat.card (UprootedSpanningTree (knDeleteEdge n (by omega))) =
      ∑ k ∈ Finset.range (n - 1),
        Nat.card (UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨n - 1 - k, by omega⟩) := by
    rw [Nat.card_congr (uprootedSpanningTreeEquivSigma (knDeleteEdge n (by omega))), Nat.card_sigma]
    let rev : Fin n ≃ Fin n :=
      ⟨fun i ↦ ⟨n - 1 - i.1, by omega⟩, fun i ↦ ⟨n - 1 - i.1, by omega⟩,
       fun i ↦ Fin.ext (by dsimp; omega), fun i ↦ Fin.ext (by dsimp; omega)⟩
    let g : ℕ → ℕ := fun k ↦ if hk : k < n then
      Nat.card (UprootedSpanningTreeAt (knDeleteEdge n (by omega)) ⟨n - 1 - k, by omega⟩) else 0
    rw [Fintype.sum_equiv rev (fun i ↦ Nat.card (UprootedSpanningTreeAt _ i)) (fun i ↦ g i.1)
      (fun i ↦ by
        dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true (rev i).2)]
        exact congrArg (fun x ↦ Nat.card (UprootedSpanningTreeAt _ x)) (rev.left_inv i).symm),
      Fin.sum_univ_eq_sum_range]
    have hsplit : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]; rw [Finset.range_add_one]
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
    have hzero : g (n - 1) = 0 := by
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true (by omega : n - 1 < n))]
      have hr0 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [hr0]; exact Nat.card_of_isEmpty
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [g, show k < n by have := Finset.mem_range.mp hk; omega]
  have hrange : Finset.range (n - 1) = insert 0 (Finset.Icc 1 (n - 2)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hpart, hrange, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_sum]
  congr 1
  · have htop : Nat.card (UprootedSpanningTreeAt (knDeleteEdge n (by omega))
        ⟨n - 1 - 0, by omega⟩) = n ^ (n - 3) * (n - 2) := by
      simpa using card_uprootedSpanningTreeAt_knDeleteEdge_top hn
    rw [htop]
    push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    exact card_uprootedSpanningTreeAt_knDeleteEdge hn hk_mem.1 (by omega)

/-- **Parametric identity**: for every integer $n \ge 3$ and every
element $a \notin \{0, 1, 2\}$ of a field,
$\left(\frac{a}{a-1}\right)^{n-3} + \sum_{k=1}^{n-2} \left(\frac{a}{a-1}\right)^{n-2-k}
\left(\frac{a-3-k}{a-2} + \frac{2ak + a - k - 2}{a(a-1)(a-2)}\right) =
(n - 2) + \left(1 + \frac{n - (n - 1)a}{a(a - 2)}\right)$. -/
theorem parametric_identity_knDeleteEdge {F : Type*} [Field F] {a : F}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2) {n : ℕ} (hn : 3 ≤ n) :
    (a / (a - 1)) ^ (n - 3) +
      ∑ k ∈ Finset.Icc 1 (n - 2),
        (a / (a - 1)) ^ (n - 2 - k) *
          ((a - 3 - (k : F)) / (a - 2) +
            (2 * a * (k : F) + a - (k : F) - 2) / (a * (a - 1) * (a - 2))) =
      ((n : F) - 2) + (1 + ((n : F) - ((n : F) - 1) * a) / (a * (a - 2))) := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have ha2' : a - 2 ≠ 0 := sub_ne_zero.mpr ha2
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, show 3 - 2 = 1 by omega, Finset.Icc_self,
      Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat]
    field_simp [ha0, ha1', ha2']; ring
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 ((m + 1) - 2) = insert (m - 1) (Finset.Icc 1 (m - 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m - 1 ∉ Finset.Icc 1 (m - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hpow_first : (a / (a - 1)) ^ ((m + 1) - 3) = (a / (a - 1)) * (a / (a - 1)) ^ (m - 3) := by
      rw [show (m + 1) - 3 = (m - 3) + 1 by omega, pow_succ']
    have hshift :
        (∑ k ∈ Finset.Icc 1 (m - 2), (a / (a - 1)) ^ ((m + 1) - 2 - k) *
          ((a - 3 - (k : F)) / (a - 2) +
            (2 * a * (k : F) + a - (k : F) - 2) / (a * (a - 1) * (a - 2)))) =
        (a / (a - 1)) * ∑ k ∈ Finset.Icc 1 (m - 2), (a / (a - 1)) ^ (m - 2 - k) *
          ((a - 3 - (k : F)) / (a - 2) +
            (2 * a * (k : F) + a - (k : F) - 2) / (a * (a - 1) * (a - 2))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      rw [show (m + 1) - 2 - k = (m - 2 - k) + 1 by omega, pow_succ']; ring
    have hlast_pow : (a / (a - 1)) ^ ((m + 1) - 2 - (m - 1)) = 1 := by
      rw [show (m + 1) - 2 - (m - 1) = 0 by omega, pow_zero]
    rw [hpow_first, hshift, hlast_pow, one_mul, ← add_assoc, add_right_comm, ← mul_add, ih]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [ha0, ha1', ha2']; ring

/-- **Proposition 4.2**: for $n \ge 3$,
$n - 2 = \left(\frac{n}{n-1}\right)^{n-3} + \sum_{k=1}^{n-2} \left(\frac{n}{n-1}\right)^{n-2-k}
\left(\frac{n-3-k}{n-2} + \frac{2nk + n - k - 2}{n(n-1)(n-2)}\right)$. -/
theorem identity_knDeleteEdge_divided {n : ℕ} (hn : 3 ≤ n) :
    (n : ℚ) - 2 =
      ((n : ℚ) / ((n : ℚ) - 1)) ^ (n - 3) +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          ((n : ℚ) / ((n : ℚ) - 1)) ^ (n - 2 - k) *
            (((n : ℚ) - 3 - (k : ℚ)) / ((n : ℚ) - 2) +
              (2 * (n : ℚ) * (k : ℚ) + (n : ℚ) - (k : ℚ) - 2) /
                ((n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2))) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) ≠ 1 := by have : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); linarith
  have hn2 : (n : ℚ) ≠ 2 := by have : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); linarith
  have hn2' : (n : ℚ) - 2 ≠ 0 := sub_ne_zero.mpr hn2
  rw [parametric_identity_knDeleteEdge hn0 hn1 hn2 hn]
  field_simp [hn0, hn2']; ring

/-- **Final identity**: for $n \ge 3$,
$(n-1)^{n-3}(n-2)^2 = n^{n-3}(n-2) + \sum_{k=1}^{n-2} n^{n-2-k}(n-1)^{k-1}
\left((n - 3 - k) + \frac{2nk + n - k - 2}{n(n-1)}\right)$. -/
theorem identity_knDeleteEdge_expanded {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℚ) - 1) ^ (n - 3) * ((n : ℚ) - 2) ^ 2 =
      (n : ℚ) ^ (n - 3) * ((n : ℚ) - 2) +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) * ((n : ℚ) - 1) ^ ((k : ℤ) - 1) *
            (((n : ℚ) - 3 - (k : ℚ)) +
              (2 * (n : ℚ) * (k : ℚ) + (n : ℚ) - (k : ℚ) - 2) /
                ((n : ℚ) * ((n : ℚ) - 1))) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) - 1 ≠ 0 := by have : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); linarith
  have hn2 : (n : ℚ) - 2 ≠ 0 := by have : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); linarith
  have hmul := congrArg (fun x : ℚ ↦ x * (((n : ℚ) - 1) ^ (n - 3) * ((n : ℚ) - 2)))
    (identity_knDeleteEdge_divided hn)
  rw [add_mul, Finset.sum_mul] at hmul
  have hlhs : ((n : ℚ) - 2) * (((n : ℚ) - 1) ^ (n - 3) * ((n : ℚ) - 2)) =
      ((n : ℚ) - 1) ^ (n - 3) * ((n : ℚ) - 2) ^ 2 := by ring
  have hfirst : ((n : ℚ) / ((n : ℚ) - 1)) ^ (n - 3) *
      (((n : ℚ) - 1) ^ (n - 3) * ((n : ℚ) - 2)) = (n : ℚ) ^ (n - 3) * ((n : ℚ) - 2) := by
    rw [div_pow]; field_simp [hn1]
  rw [hlhs, hfirst] at hmul
  rw [hmul]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.mp hk
  rw [div_pow,
    show ((n : ℤ) - 2 - (k : ℤ)) = ((n - 2 - k : ℕ) : ℤ) by omega, zpow_natCast,
    show ((n : ℚ) - 1) ^ (n - 3) = ((n : ℚ) - 1) ^ (n - 2 - k) * ((n : ℚ) - 1) ^ (k - 1) by
      rw [← pow_add, show (n - 2 - k) + (k - 1) = n - 3 by omega],
    show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hp1 : ((n : ℚ) - 1) ^ (n - 2 - k) ≠ 0 := pow_ne_zero _ hn1
  field_simp [hn0, hn1, hn2, hp1]

/-- **Kumar–Roy–Saha enumeration formula**: for $n \ge 3$, the number of
uprooted spanning trees of $K_n \setminus \{e_{1,n}\}$ is
$|\mathcal{U}'_{K_n}| = (n - 1)^{n - 3}(n - 2)^2$. -/
theorem card_uprootedSpanningTree_knDeleteEdge {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (UprootedSpanningTree (knDeleteEdge n (by omega))) =
      (n - 1) ^ (n - 3) * (n - 2) ^ 2 := by
  have hq : (Nat.card (UprootedSpanningTree (knDeleteEdge n (by omega))) : ℚ) =
      (((n - 1) ^ (n - 3) * (n - 2) ^ 2 : ℕ) : ℚ) := by
    rw [card_uprootedSpanningTree_knDeleteEdge_eq_sum hn, ← identity_knDeleteEdge_expanded hn]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  exact_mod_cast hq

end IdentitiesKnDeleteEdge

end Papers.arxiv_2504_21319
