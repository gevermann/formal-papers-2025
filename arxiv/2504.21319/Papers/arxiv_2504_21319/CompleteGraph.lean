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
# Uprooted Spanning Trees of Complete Graphs

Formalizes the complete-graph results from Sections 1 and 2 of Deepthi–Kumar
(`arXiv:2504.21319`):
1. Cayley's formula $|\mathrm{SPT}(K_n)| = \det(\widetilde{L}(K_n)) = n^{n-2}$
   (`spanningTreeCount_top`) and the top-root count $|\mathcal{T}_n| = n^{n-2}$
   (`card_uprootedSpanningTreeAt_top_last`).
2. The edge-deleted complete graphs $G_{n-k} = K_n \setminus \{e_{n-k,i} : n-k+1 \le i \le n\}$
   (`graphKnSub`) and the bijection $\mathcal{T}_{n-k} \simeq \mathrm{SPT}(G_{n-k})$
   (`uprootedSpanningTreeAtTopEquivGraphKnSub`).
3. The reduced Laplacian determinant $\det(\widetilde{L}(G_{n-k})) =
   n^{n-k-2}(n-k-1)(n-1)^{k-1}$ (`det_reducedLapMatrix_graphKnSub`) and
   Theorem 2.1 (`card_uprootedSpanningTreeAt_top`).

## Main declarations

- `det_reducedLapMatrix_top`, `spanningTreeCount_top`, `card_uprootedSpanningTreeAt_top_last`
- `graphKnSub`, `uprootedSpanningTreeAtTopEquivGraphKnSub`,
  `card_uprootedSpanningTreeAt_top_eq_spanningTreeCount`
- `det_reducedLapMatrix_graphKnSub`, `card_uprootedSpanningTreeAt_top`,
  `card_uprootedSpanningTreeAt_top_nat`

## Source correspondence

Corresponds to Section 1 (Cayley's formula) and Section 2 of
`main.tex`:
- Section 1 ($K_n$): `det_reducedLapMatrix_top`, `spanningTreeCount_top`.
- `\label{eq:01}`: `graphKnSub`, `uprootedSpanningTreeAtTopEquivGraphKnSub`,
  `card_uprootedSpanningTreeAt_top_eq_spanningTreeCount`.
- `\label{eq:02}`: `det_reducedLapMatrix_graphKnSub`.
- Theorem 2.1: `card_uprootedSpanningTreeAt_top`,
  `card_uprootedSpanningTreeAt_top_nat`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2504_21319

/-! ### 1. Spanning Trees of the Complete Graph $K_n$ (Section 1) -/

section CompleteGraphCayley

private lemma top_fin_degree (n : ℕ) (u : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree u = n - 1 := by
  classical
  have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset u = Finset.univ.erase u := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase]
    simp [ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private lemma reducedLapMatrix_top_eq (R : Type*) [CommRing R] (n : ℕ) (r : Fin n) :
    reducedLapMatrix R (⊤ : SimpleGraph (Fin n)) r =
      Matrix.diagonal (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (n : R)) +
        Matrix.vecMulVec (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (-1 : R))
          (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (1 : R)) := by
  classical
  refine Matrix.ext fun i j ↦ ?_
  have hinj := (SimpleGraph.eraseOrderEmb r).injective
  rw [reducedLapMatrix_def]
  simp only [Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, mul_one, SimpleGraph.top_adj, ne_eq]
  by_cases hij : i = j
  · subst hij
    have hn1 : 1 ≤ n := by have := r.2; omega
    have hdeg : ((⊤ : SimpleGraph (Fin n)).degree (SimpleGraph.eraseOrderEmb r i) : R) =
        (n : R) - 1 := by
      rw [top_fin_degree, Nat.cast_sub hn1, Nat.cast_one]
    simp only [↓reduceIte, not_true_eq_false, sub_zero, hdeg]
    ring
  · have hne : SimpleGraph.eraseOrderEmb r i ≠ SimpleGraph.eraseOrderEmb r j := fun h ↦ hij (hinj h)
    simp only [hij, ↓reduceIte, hne, not_false_eq_true, zero_sub, zero_add]

/-- **Cayley's formula via the Matrix-Tree Theorem (Section 1)**: for $n \ge 2$ and any root
`r : Fin n`, $\det(\widetilde{L}(K_n)) = n^{n-2}$. -/
theorem det_reducedLapMatrix_top (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    (reducedLapMatrix R (⊤ : SimpleGraph (Fin n)) r).det = (n : R) ^ (n - 2) := by
  rw [reducedLapMatrix_top_eq, det_diagonal_add_vecMulVec]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_mul, one_mul,
    Finset.sum_neg_distrib]
  have hsum : (∑ x : Fin (Fintype.card (Fin n) - 1), (n : R) ^ (Finset.univ.erase x).card) =
      ((n : R) - 1) * (n : R) ^ (n - 2) := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin (Fintype.card (Fin n) - 1))),
        (n : R) ^ (Finset.univ.erase x).card = (n : R) ^ (n - 2) := by
      intro x _
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin, show n - 1 - 1 = n - 2 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsum]
  have hpow : (n : R) ^ (n - 1) = (n : R) * (n : R) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [hpow]
  ring

/-- **Cayley's formula (Section 1)**: $|\mathrm{SPT}(K_n)| = n^{n-2}$ for $n \ge 2$. -/
theorem spanningTreeCount_top {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).spanningTreeCount = n ^ (n - 2) := by
  classical
  have hdet := det_reducedLapMatrix_eq_spanningTreeCount ℤ (⊤ : SimpleGraph (Fin n)) ⟨0, by omega⟩
  rw [det_reducedLapMatrix_top ℤ hn] at hdet
  exact_mod_cast hdet.symm

/-- For $n \ge 2$, the number of uprooted spanning trees of $K_n$ with maximum root $n$
(0-indexed `n - 1`) is $|\mathcal{T}_n| = |\mathrm{SPT}(K_n)| = n^{n-2}$. -/
theorem card_uprootedSpanningTreeAt_top_last {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1, by omega⟩) =
      n ^ (n - 2) := by
  have hempty : ({e : Sym2 (Fin n) | ∃ v : Fin n, (⟨n - 1, by omega⟩ : Fin n) < v ∧
      e = s(⟨n - 1, by omega⟩, v)}) = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro v hv _
    have : v.1 ≤ n - 1 := Nat.le_sub_one_of_lt v.2
    exact absurd hv (not_lt_of_ge this)
  have heq : Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1, by omega⟩) =
      (⊤ : SimpleGraph (Fin n)).spanningTreeCount := by
    rw [Nat.card_congr
      (uprootedSpanningTreeAtEquivDeleteEdges (⊤ : SimpleGraph (Fin n)) ⟨n - 1, by omega⟩),
      hempty, SimpleGraph.deleteEdges_empty, SimpleGraph.spanningTreeCount_def]
  rw [heq, spanningTreeCount_top hn]

end CompleteGraphCayley

/-! ### 2. Rooted Subgraphs $G_{n-k}$ and Theorem 2.1 -/

section RootedKn

/-- The subgraph $G_{n-k} = K_n \setminus \{e_{n-k,i} : n-k+1 \le i \le n\}$ (0-indexed with root
`r = ⟨n - 1 - k, hk⟩ : Fin n` for $0 \le k \le n - 1$). -/
def graphKnSub (n k : ℕ) (hk : k < n) : SimpleGraph (Fin n) :=
  (⊤ : SimpleGraph (Fin n)).deleteEdges
    {e : Sym2 (Fin n) | ∃ v : Fin n, (⟨n - 1 - k, by omega⟩ : Fin n) < v ∧
      e = s(⟨n - 1 - k, by omega⟩, v)}

/-- **Bijection**: $\mathcal{T}_{n-k} \simeq \mathrm{SPT}(G_{n-k})$ for
$0 \le k \le n - 1$. -/
def uprootedSpanningTreeAtTopEquivGraphKnSub (n k : ℕ) (hk : k < n) :
    UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩ ≃
      (graphKnSub n k hk).SpanningTree :=
  uprootedSpanningTreeAtEquivDeleteEdges (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩

/-- Cardinality form of `\label{eq:01}`: $|\mathcal{T}_{n-k}| = |\mathrm{SPT}(G_{n-k})|$. -/
theorem card_uprootedSpanningTreeAt_top_eq_spanningTreeCount (n k : ℕ) (hk : k < n) :
    Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩) =
      (graphKnSub n k hk).spanningTreeCount := by
  rw [Nat.card_congr (uprootedSpanningTreeAtTopEquivGraphKnSub n k hk),
    SimpleGraph.spanningTreeCount_def]

private lemma graphKnSub_adj_iff (n k : ℕ) (hk : k < n) (u v : Fin n) :
    (graphKnSub n k hk).Adj u v ↔
      u ≠ v ∧ ¬(u = ⟨n - 1 - k, by omega⟩ ∧ (⟨n - 1 - k, by omega⟩ : Fin n) < v) ∧
        ¬(v = ⟨n - 1 - k, by omega⟩ ∧ (⟨n - 1 - k, by omega⟩ : Fin n) < u) := by
  simp only [graphKnSub, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_ofPred_eq,
    not_exists, not_and]
  constructor
  · rintro ⟨hne, hdel⟩
    refine ⟨hne, ?_, ?_⟩
    · intro hu hv
      exact hdel v hv (Sym2.eq_iff.mpr (Or.inl ⟨hu, rfl⟩))
    · intro hv hu
      exact hdel u hu (Sym2.eq_iff.mpr (Or.inr ⟨rfl, hv⟩))
  · rintro ⟨hne, h1, h2⟩
    refine ⟨hne, fun w hw heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst hv; exact h1 hu hw
    · subst hu; exact h2 hv hw

private lemma graphKnSub_degree_of_lt {n k : ℕ} (hk : k < n)
    [DecidableRel (graphKnSub n k hk).Adj] {u : Fin n} (hu : u < ⟨n - 1 - k, by omega⟩) :
    (graphKnSub n k hk).degree u = n - 1 := by
  have hnb : (graphKnSub n k hk).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, graphKnSub_adj_iff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · exact fun h ↦ h.1.symm
    · intro hne
      refine ⟨hne.symm, fun h ↦ absurd h.1 hu.ne, fun h ↦ ?_⟩
      exact absurd (h.1 ▸ hu) (lt_asymm h.2)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private lemma graphKnSub_degree_of_gt {n k : ℕ} (hk : k < n)
    [DecidableRel (graphKnSub n k hk).Adj] {u : Fin n}
    (hu : (⟨n - 1 - k, by omega⟩ : Fin n) < u) :
    (graphKnSub n k hk).degree u = n - 2 := by
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  have hnb : (graphKnSub n k hk).neighborFinset u = (Finset.univ.erase u).erase r := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      graphKnSub_adj_iff]
    constructor
    · rintro ⟨hne, _, h2⟩
      refine ⟨fun hvr ↦ h2 ⟨hvr, hu⟩, hne.symm⟩
    · rintro ⟨hvr, hne⟩
      refine ⟨hne.symm, fun h ↦ absurd h.1 hu.ne', fun h ↦ hvr h.1⟩
  have hrmem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hu.ne, Finset.mem_univ r⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hrmem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

private lemma eraseOrderEmb_fin_lt_iff {n : ℕ} (r : Fin n) (i : Fin (Fintype.card (Fin n) - 1)) :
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

private lemma reducedLapMatrix_graphKnSub_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    [DecidableRel (graphKnSub n k hk).Adj] :
    let r : Fin n := ⟨n - 1 - k, by omega⟩
    let d : Fin (Fintype.card (Fin n) - 1) → ℚ :=
      fun i ↦ if i.1 < n - 1 - k then (n : ℚ) else (n : ℚ) - 1
    reducedLapMatrix ℚ (graphKnSub n k hk) r =
      Matrix.diagonal d +
        Matrix.vecMulVec (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (-1 : ℚ))
          (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (1 : ℚ)) := by
  intro r d
  refine Matrix.ext fun i j ↦ ?_
  have hinj := (SimpleGraph.eraseOrderEmb r).injective
  have hne_ir : SimpleGraph.eraseOrderEmb r i ≠ r := SimpleGraph.eraseOrderEmb_ne r i
  have hne_jr : SimpleGraph.eraseOrderEmb r j ≠ r := SimpleGraph.eraseOrderEmb_ne r j
  rw [reducedLapMatrix_def]
  simp only [Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, d]
    by_cases hilt : i.1 < n - 1 - k
    · have hlt_r : SimpleGraph.eraseOrderEmb r i < r := (eraseOrderEmb_fin_lt_iff r i).1.mpr hilt
      simp only [hilt, ↓reduceIte]
      rw [graphKnSub_degree_of_lt hk hlt_r, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    · have hgt_r : r < SimpleGraph.eraseOrderEmb r i :=
        (eraseOrderEmb_fin_lt_iff r i).2.mpr (le_of_not_gt hilt)
      simp only [hilt, ↓reduceIte]
      rw [graphKnSub_degree_of_gt hk hgt_r, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      ring
  · have hne : SimpleGraph.eraseOrderEmb r i ≠ SimpleGraph.eraseOrderEmb r j := fun h ↦ hij (hinj h)
    have hadj : (graphKnSub n k hk).Adj
        (SimpleGraph.eraseOrderEmb r i) (SimpleGraph.eraseOrderEmb r j) := by
      rw [graphKnSub_adj_iff]
      exact ⟨hne, fun h ↦ hne_ir h.1, fun h ↦ hne_jr h.1⟩
    simp only [hij, hne, ↓reduceIte, hadj, zero_sub, zero_add]

/-- **Reduced Laplacian determinant of $G_{n-k}$**: for $n \ge 2$ and
$0 \le k \le n - 1$,
$\det(\widetilde{L}(G_{n-k})) = (n - 1 - k)\, n^{n - 2 - k}\, (n - 1)^{k - 1}$. -/
theorem det_reducedLapMatrix_graphKnSub {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    [DecidableRel (graphKnSub n k hk).Adj] :
    (reducedLapMatrix ℚ (graphKnSub n k hk) ⟨n - 1 - k, by omega⟩).det =
      ((n : ℚ) - 1 - (k : ℚ)) * (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) *
        ((n : ℚ) - 1) ^ ((k : ℤ) - 1) := by
  rw [reducedLapMatrix_graphKnSub_eq hn hk, det_diagonal_add_vecMulVec]
  set m : ℕ := Fintype.card (Fin n) - 1
  have hm_eq : m = n - 1 := by simp [m]
  let d : Fin m → ℚ := fun i ↦ if i.1 < n - 1 - k then (n : ℚ) else (n : ℚ) - 1
  let s₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < n - 1 - k
  let s₂ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ¬i.1 < n - 1 - k
  have hs_disj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hs_union : s₁ ∪ s₂ = Finset.univ := by
    ext i
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.1 < n - 1 - k <;> simp [h]
  have hs1_card : s₁.card = n - 1 - k := by
    have hbij : s₁ = Finset.univ.image (fun j : Fin (n - 1 - k) ↦ (⟨j.1, by omega⟩ : Fin m)) := by
      ext i
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      refine ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, ?_⟩
      rintro ⟨j, hj⟩
      rw [← hj]
      exact j.2
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hs2_card : s₂.card = k := by
    have hcard := Finset.card_union_of_disjoint hs_disj
    rw [hs_union, Finset.card_univ, Fintype.card_fin, hs1_card] at hcard
    omega
  have hprod_all : (∏ i : Fin m, d i) = (n : ℚ) ^ (n - 1 - k) * ((n : ℚ) - 1) ^ k := by
    rw [← hs_union, Finset.prod_union hs_disj]
    have hp1 : (∏ i ∈ s₁, d i) = (n : ℚ) ^ (n - 1 - k) := by
      rw [← hs1_card, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hlt : i.1 < n - 1 - k := (Finset.mem_filter.mp hi).2
      simp [d, hlt]
    have hp2 : (∏ i ∈ s₂, d i) = ((n : ℚ) - 1) ^ k := by
      rw [← hs2_card, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnlt : ¬i.1 < n - 1 - k := (Finset.mem_filter.mp hi).2
      simp [d, hnlt]
    rw [hp1, hp2]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have herase_s1 : ∀ i ∈ s₁,
      (∏ j ∈ Finset.univ.erase i, d j) =
        (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) * ((n : ℚ) - 1) ^ k := by
    intro i hi
    have hmul := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
    have hlt : i.1 < n - 1 - k := (Finset.mem_filter.mp hi).2
    have hdi : d i = (n : ℚ) := by simp [d, hlt]
    rw [hprod_all, hdi, mul_comm] at hmul
    have hdiv : (∏ j ∈ Finset.univ.erase i, d j) =
        ((n : ℚ) ^ (n - 1 - k) * ((n : ℚ) - 1) ^ k) / (n : ℚ) :=
      eq_div_of_mul_eq hn0 hmul
    rw [hdiv, ← zpow_natCast (n : ℚ) (n - 1 - k),
      show ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) by omega,
      mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ hn0,
      show (n : ℤ) - 1 - (k : ℤ) - 1 = (n : ℤ) - 2 - (k : ℤ) by ring]
  have herase_s2 : ∀ i ∈ s₂,
      (∏ j ∈ Finset.univ.erase i, d j) =
        (n : ℚ) ^ (n - 1 - k) * ((n : ℚ) - 1) ^ ((k : ℤ) - 1) := by
    intro i hi
    have hmul := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
    have hnlt : ¬i.1 < n - 1 - k := (Finset.mem_filter.mp hi).2
    have hdi : d i = (n : ℚ) - 1 := by simp [d, hnlt]
    rw [hprod_all, hdi, mul_comm] at hmul
    have hdiv : (∏ j ∈ Finset.univ.erase i, d j) =
        ((n : ℚ) ^ (n - 1 - k) * ((n : ℚ) - 1) ^ k) / ((n : ℚ) - 1) :=
      eq_div_of_mul_eq hn1 hmul
    rw [hdiv, ← zpow_natCast ((n : ℚ) - 1) k, mul_div_assoc, div_eq_mul_inv, ← zpow_sub_one₀ hn1]
  have hsum : (∑ i : Fin m, (-1 : ℚ) * 1 * ∏ j ∈ Finset.univ.erase i, d j) =
      -((n : ℚ) - 1 - (k : ℚ)) * (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) * ((n : ℚ) - 1) ^ k -
        (k : ℚ) * (n : ℚ) ^ (n - 1 - k) * ((n : ℚ) - 1) ^ ((k : ℤ) - 1) := by
    conv_lhs => arg 1; rw [← hs_union]
    rw [Finset.sum_union hs_disj]
    have hsum1 : (∑ i ∈ s₁, (-1 : ℚ) * 1 * ∏ j ∈ Finset.univ.erase i, d j) =
        -((n : ℚ) - 1 - (k : ℚ)) * (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) * ((n : ℚ) - 1) ^ k := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [herase_s1 i hi], Finset.sum_const, hs1_card,
        nsmul_eq_mul, Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one]
      ring
    have hsum2 : (∑ i ∈ s₂, (-1 : ℚ) * 1 * ∏ j ∈ Finset.univ.erase i, d j) =
        -(k : ℚ) * (n : ℚ) ^ (n - 1 - k) * ((n : ℚ) - 1) ^ ((k : ℤ) - 1) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [herase_s2 i hi], Finset.sum_const, hs2_card,
        nsmul_eq_mul]
      ring
    rw [hsum1, hsum2]
    ring
  rw [hprod_all, hsum]
  set P : ℚ := (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ))
  set Q : ℚ := ((n : ℚ) - 1) ^ ((k : ℤ) - 1)
  have hpow_n : (n : ℚ) ^ (n - 1 - k) = (n : ℚ) * P := by
    dsimp only [P]
    rw [← zpow_natCast (n : ℚ) (n - 1 - k),
      show ((n - 1 - k : ℕ) : ℤ) = ((n : ℤ) - 2 - (k : ℤ)) + 1 by omega, zpow_add_one₀ hn0]
    ring
  have hpow_n1 : ((n : ℚ) - 1) ^ k = ((n : ℚ) - 1) * Q := by
    dsimp only [Q]
    rw [← zpow_natCast ((n : ℚ) - 1) k,
      show (k : ℤ) = ((k : ℤ) - 1) + 1 by ring, zpow_add_one₀ hn1]
    ring
  rw [hpow_n, hpow_n1]
  generalize P = p, Q = q
  ring_nf

/-- **Theorem 2.1 (`\label{thm:Kn}`, Chauve–Dulucq–Guibert formula via Matrix-Tree Theorem)**:
for $n \ge 2$ and $0 \le k \le n - 1$, the number of uprooted spanning trees of $K_n$ with root
$n - k$ (0-indexed `n - 1 - k`) satisfies
$|\mathcal{T}_{n-k}| = (n - 1 - k)\, n^{n - 2 - k}\, (n - 1)^{k - 1}$. -/
theorem card_uprootedSpanningTreeAt_top {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    (Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩) : ℚ) =
      ((n : ℚ) - 1 - (k : ℚ)) * (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) *
        ((n : ℚ) - 1) ^ ((k : ℤ) - 1) := by
  classical
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  rw [card_uprootedSpanningTreeAt_top_eq_spanningTreeCount n k hk,
    ← det_reducedLapMatrix_eq_spanningTreeCount ℚ (graphKnSub n k hk) r]
  exact det_reducedLapMatrix_graphKnSub hn hk

/-- Natural-number form of **Theorem 2.1** for interior roots
$1 \le k \le n - 2$. -/
theorem card_uprootedSpanningTreeAt_top_nat {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n) :
    Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩) =
      (n - 1 - k) * n ^ (n - 2 - k) * (n - 1) ^ (k - 1) := by
  have hq := card_uprootedSpanningTreeAt_top (n := n) (k := k) (by omega) (by omega)
  rw [show (n : ℚ) - 1 - (k : ℚ) = ((n - 1 - k : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one],
      show ((n : ℤ) - 2 - (k : ℤ)) = ((n - 2 - k : ℕ) : ℤ) by omega,
      show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast,
      show ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]] at hq
  exact_mod_cast hq

end RootedKn

end Papers.arxiv_2504_21319
