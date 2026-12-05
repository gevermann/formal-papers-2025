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

public import Papers.arxiv_2504_21319.CompleteGraph

/-!
# Refined Enumeration of Uprooted Spanning Trees in $K_n$ and Identities

Formalizes Section 3.2 of Deepthi–Kumar (`arXiv:2504.21319`), together
with the resulting identities from Section 2 and Remark 3.3:
1. Partition $\mathcal{T}_{n-k} = \coprod_{j=1}^{n-k-1} \mathcal{T}_{n-k}^j$ by highest child
   (`card_uprootedSpanningTreeAt_top_eq_sum_maxChild`).
2. Subgraphs $G_{n-k}^j = K_n \setminus \{e_{n-k,v} : n-k-j+1 \le v \le n, v \ne n-k\}$
   (`graphKnRefined`), bijection $\mathcal{T}_{n-k}^j \simeq \mathrm{SPT}(G_{n-k}^j; e)$
   (`uprootedSpanningTreeWithMaxChildTopEquivWithEdge`), and Theorem 3.2
   (`card_uprootedSpanningTreeWithMaxChild_top`).
3. Proposition 3.3 (`sum_refined_uprooted_kn`, `\label{prop:refinement}` / `\label{eq:prop5.2}`),
   double-sum identity (`double_sum_refined_uprooted_kn`), divided
   identities (`\label{eq:rmrk1}`–`\label{eq:rmrk3}`), parametric identity
   (`parametric_identity_kn`), Proposition 3.4
   (`identity_kn_divided`, `identity_kmn_divided`), and Remark 3.3
   (`card_uprootedSpanningTree_top` giving $|\mathcal{U}_{K_n}| = (n-1)^{n-1}$).

## Main declarations

- `card_uprootedSpanningTreeAt_top_eq_sum_maxChild`
- `graphKnRefined`, `uprootedSpanningTreeWithMaxChildTopEquivWithEdge`
- `card_uprootedSpanningTreeWithMaxChild_top`, `card_uprootedSpanningTreeWithMaxChild_top_nat`
  (Theorem 3.2)
- `sum_refined_uprooted_kn` (Proposition 3.3)
- `double_sum_refined_uprooted_kn`
- `parametric_identity_kn`
- `identity_kn_divided`, `identity_kmn_divided` (Proposition 3.4)
- `identity_refined_divided`
- `sum_uprootedSpanningTreeAt_top_eq`, `card_uprootedSpanningTree_top`

## Source correspondence

Corresponds to Section 3.2 and `\label{eq:identity1}` of
`main.tex`:
- `\label{eq:Tj}`: `card_uprootedSpanningTreeAt_top_eq_sum_maxChild`.
- `\label{eq:SPTj}`: `graphKnRefined`, `uprootedSpanningTreeWithMaxChildTopEquivWithEdge`.
- Theorem 3.2: `card_uprootedSpanningTreeWithMaxChild_top`,
  `card_uprootedSpanningTreeWithMaxChild_top_nat`.
- Proposition 3.3: `sum_refined_uprooted_kn`.
- `\label{eq:sumrefine}`: `double_sum_refined_uprooted_kn`.
- `\label{eq:rmrk1}`–`\label{eq:rmrk3}`: `identity_kn_divided`, `identity_kmn_divided`,
  `identity_refined_divided`.
- `\label{eq:induction_a}` and Proposition 3.4:
  `parametric_identity_kn`, `identity_kn_divided`, `identity_kmn_divided`.
- `\label{eq:identity1}` and Remark 3.3: `sum_uprootedSpanningTreeAt_top_eq`,
  `card_uprootedSpanningTree_top`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2504_21319

private instance instFiniteSpanningTree {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.SpanningTree :=
  Finite.of_injective (fun T : G.SpanningTree ↦ T.toSimpleGraph) fun T₁ T₂ h ↦ by
    cases T₁; cases T₂; simp_all

private instance instFiniteUprootedAt {V : Type*} [Finite V] [Preorder V]
    (G : SimpleGraph V) (r : V) : Finite (UprootedSpanningTreeAt G r) :=
  Finite.of_injective Subtype.val Subtype.val_injective

private instance instFiniteUprootedMaxChild {V : Type*} [Finite V] [Preorder V]
    (G : SimpleGraph V) (r c₀ : V) : Finite (UprootedSpanningTreeWithMaxChild G r c₀) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-! ### 1. Highest-Child Decomposition and Theorem 3.2 -/

section RefinedKn

/-- **Highest-child decomposition**: for $n \ge 2$ and $0 \le k \le n - 1$,
$|\mathcal{T}_{n-k}| = \sum_{j=1}^{n-k-1} |\mathcal{T}_{n-k}^j|$. -/
theorem card_uprootedSpanningTreeAt_top_eq_sum_maxChild {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩) =
      ∑ j ∈ Finset.Icc 1 (n - 1 - k),
        Nat.card (UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n))
          ⟨n - 1 - k, by omega⟩ ⟨n - 1 - k - j, by omega⟩) := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  rw [Nat.card_congr (uprootedSpanningTreeAtEquivSigmaMaxChild (⊤ : SimpleGraph (Fin n)) r),
    Nat.card_sigma]
  let emb : Finset.Icc 1 (n - 1 - k) ↪ {c : Fin n // c < r} :=
    ⟨fun j ↦ ⟨⟨n - 1 - k - j.1, by omega⟩, by
      have hj1 := (Finset.mem_Icc.mp j.2).1
      have hj2 := (Finset.mem_Icc.mp j.2).2
      change n - 1 - k - j.1 < n - 1 - k
      omega⟩,
     fun a b h ↦ by
      have hval := congrArg (fun x : {c : Fin n // c < r} ↦ x.1.1) h
      dsimp only at hval
      have ha := Finset.mem_Icc.mp a.2
      have hb := Finset.mem_Icc.mp b.2
      exact Subtype.ext (by omega)⟩
  have hsurj : ∀ c : {c : Fin n // c < r}, ∃ j : Finset.Icc 1 (n - 1 - k), emb j = c := by
    intro c
    have hc : c.1.1 < n - 1 - k := c.2
    refine ⟨⟨n - 1 - k - c.1.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    change n - 1 - k - (n - 1 - k - c.1.1) = c.1.1
    omega
  rw [← Finset.sum_coe_sort (Finset.Icc 1 (n - 1 - k))
    (fun j ↦ Nat.card (UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n))
      r ⟨n - 1 - k - j, by omega⟩))]
  exact (Fintype.sum_bijective emb ⟨emb.injective, hsurj⟩
    (fun j : Finset.Icc 1 (n - 1 - k) ↦
      Nat.card (UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n))
        r ⟨n - 1 - k - j.1, by omega⟩))
    (fun c : {c : Fin n // c < r} ↦
      Nat.card (UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n)) r c.1))
    (fun _ ↦ rfl)).symm

/-- The subgraph $G_{n-k}^j = K_n \setminus \{e_{n-k,v} : n-k-j+1 \le v \le n, v \ne n-k\}$
(0-indexed with root `r = ⟨n - 1 - k, _⟩` and highest child `c₀ = ⟨n - 1 - k - j, _⟩`). -/
def graphKnRefined (n k j : ℕ) (hkj : k + j < n) : SimpleGraph (Fin n) :=
  (⊤ : SimpleGraph (Fin n)).deleteEdges
    {e : Sym2 (Fin n) | ∃ v : Fin n,
      (⟨n - 1 - k - j, by omega⟩ : Fin n) < v ∧ v ≠ ⟨n - 1 - k, by omega⟩ ∧
        e = s(⟨n - 1 - k, by omega⟩, v)}

/-- **Bijection**: $\mathcal{T}_{n-k}^j \simeq \mathrm{SPT}(G_{n-k}^j; e)$
where $e = \{n - k - j, n - k\}$. -/
def uprootedSpanningTreeWithMaxChildTopEquivWithEdge (n k j : ℕ) (hj : 1 ≤ j) (hkj : k + j < n) :
    UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n))
      ⟨n - 1 - k, by omega⟩ ⟨n - 1 - k - j, by omega⟩ ≃
    spanningTreesWithEdge (graphKnRefined n k j hkj)
      s(⟨n - 1 - k, by omega⟩, ⟨n - 1 - k - j, by omega⟩) :=
  uprootedSpanningTreeWithMaxChildEquivWithEdge (⊤ : SimpleGraph (Fin n))
    (r := ⟨n - 1 - k, by omega⟩) (c₀ := ⟨n - 1 - k - j, by omega⟩)
    (by change n - 1 - k - j < n - 1 - k; omega)

private lemma graphKnRefined_adj_iff (n k j : ℕ) (hkj : k + j < n) (u v : Fin n) :
    (graphKnRefined n k j hkj).Adj u v ↔
      u ≠ v ∧
        ¬(u = ⟨n - 1 - k, by omega⟩ ∧
          (⟨n - 1 - k - j, by omega⟩ : Fin n) < v ∧ v ≠ ⟨n - 1 - k, by omega⟩) ∧
        ¬(v = ⟨n - 1 - k, by omega⟩ ∧
          (⟨n - 1 - k - j, by omega⟩ : Fin n) < u ∧ u ≠ ⟨n - 1 - k, by omega⟩) := by
  simp only [graphKnRefined, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_ofPred_eq,
    not_exists, not_and]
  constructor
  · rintro ⟨hne, hdel⟩
    refine ⟨hne, ?_, ?_⟩
    · intro hu hv1 hv2
      exact hdel v hv1 hv2 (Sym2.eq_iff.mpr (Or.inl ⟨hu, rfl⟩))
    · intro hv hu1 hu2
      exact hdel u hu1 hu2 (Sym2.eq_iff.mpr (Or.inr ⟨rfl, hv⟩))
  · rintro ⟨hne, h1, h2⟩
    refine ⟨hne, fun w hw1 hw2 heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst hv; exact h1 hu hw1 hw2
    · subst hu; exact h2 hv hw1 hw2

private lemma graphKnRefined_adj_edge {n k j : ℕ} (hj : 1 ≤ j) (hkj : k + j < n) :
    (graphKnRefined n k j hkj).Adj ⟨n - 1 - k - j, by omega⟩ ⟨n - 1 - k, by omega⟩ := by
  rw [graphKnRefined_adj_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  · rintro ⟨h, _, _⟩
    have := congrArg Fin.val h
    dsimp at this
    omega
  · rintro ⟨_, hgt, _⟩
    change n - 1 - k - j < n - 1 - k - j at hgt
    omega

private lemma eraseOrderEmb_fin_lt_iff_ref {n : ℕ} (r : Fin n)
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

private lemma eraseOrderEmb_val_lt_of_lt {n : ℕ} (r : Fin n)
    (i : Fin (Fintype.card (Fin n) - 1)) (hi : i.1 < r.1) :
    (SimpleGraph.eraseOrderEmb r i).1 = i.1 := by
  have hlt : SimpleGraph.eraseOrderEmb r i < r := (eraseOrderEmb_fin_lt_iff_ref r i).1.mpr hi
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

private lemma graphKnRefined_degree_of_le {n k j : ℕ} (hj : 1 ≤ j) (hkj : k + j < n)
    [DecidableRel (graphKnRefined n k j hkj).Adj] {u : Fin n}
    (hu : u ≤ ⟨n - 1 - k - j, by omega⟩) :
    (graphKnRefined n k j hkj).degree u = n - 1 := by
  have hnb : (graphKnRefined n k j hkj).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, graphKnRefined_adj_iff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · exact fun h ↦ h.1.symm
    · intro hne
      refine ⟨hne.symm, ?_, ?_⟩
      · rintro ⟨h, _, _⟩
        have hle : u.1 ≤ n - 1 - k - j := hu
        have heq : u.1 = n - 1 - k := congrArg Fin.val h
        omega
      · rintro ⟨_, hu1, _⟩
        exact not_le_of_gt hu1 hu
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private lemma graphKnRefined_degree_of_gt {n k j : ℕ} (hkj : k + j < n)
    [DecidableRel (graphKnRefined n k j hkj).Adj] {u : Fin n}
    (hu1 : (⟨n - 1 - k - j, by omega⟩ : Fin n) < u)
    (hu2 : u ≠ ⟨n - 1 - k, by omega⟩) :
    (graphKnRefined n k j hkj).degree u = n - 2 := by
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  have hnb : (graphKnRefined n k j hkj).neighborFinset u = (Finset.univ.erase u).erase r := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      graphKnRefined_adj_iff]
    constructor
    · rintro ⟨hne, _, h2⟩
      refine ⟨fun hvr ↦ h2 ⟨hvr, hu1, hu2⟩, hne.symm⟩
    · rintro ⟨hvr, hne⟩
      refine ⟨hne.symm, fun hur ↦ hu2 hur.1, fun hvr' ↦ hvr hvr'.1⟩
  have hrmem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hu2.symm, Finset.mem_univ r⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hrmem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

private lemma reducedEdgeWeightedLapMatrix_graphKnRefined_eq {n k j : ℕ} (hj : 1 ≤ j)
    (hkj : k + j < n) :
    let r : Fin n := ⟨n - 1 - k, by omega⟩
    let i₀ : Fin (Fintype.card (Fin n) - 1) := ⟨n - 1 - k - j, by simp; omega⟩
    let d : Fin (Fintype.card (Fin n) - 1) → ℚ :=
      fun a ↦ if a.1 < n - 1 - k - j then (n : ℚ) else (n : ℚ) - 1
    let dX : Fin (Fintype.card (Fin n) - 1) → ℚ[X] :=
      fun a ↦ Polynomial.C (d a) + if a = i₀ then Polynomial.X else 0
    reducedEdgeWeightedLapMatrix ℚ[X] (graphKnRefined n k j hkj)
      ⟨n - 1 - k - j, by omega⟩ r Polynomial.X r =
      Matrix.diagonal dX -
        Matrix.vecMulVec (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ Polynomial.C (1 : ℚ))
          (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (1 : ℚ[X])) := by
  classical
  intro r i₀ d dX
  have hi0_emb : SimpleGraph.eraseOrderEmb r i₀ = ⟨n - 1 - k - j, by omega⟩ := by
    apply Fin.ext
    exact eraseOrderEmb_val_lt_of_lt r i₀ (by dsimp [i₀, r]; omega)
  refine Matrix.ext fun a b ↦ ?_
  have hinj := (SimpleGraph.eraseOrderEmb r).injective
  have hne_ar : SimpleGraph.eraseOrderEmb r a ≠ r := SimpleGraph.eraseOrderEmb_ne r a
  have hne_br : SimpleGraph.eraseOrderEmb r b ≠ r := SimpleGraph.eraseOrderEmb_ne r b
  have hadj_e : (graphKnRefined n k j hkj).Adj ⟨n - 1 - k - j, by omega⟩ r :=
    graphKnRefined_adj_edge hj hkj
  have h0_eq :
      ((graphKnRefined n k j hkj).deleteEdges {s(⟨n - 1 - k - j, by omega⟩, r)}).lapMatrix ℚ[X]
        (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) =
      (graphKnRefined n k j hkj).lapMatrix ℚ[X]
        (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) -
      (SimpleGraph.fromEdgeSet {s(⟨n - 1 - k - j, by omega⟩, r)}).lapMatrix ℚ[X]
        (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) := by
    have h1 := congrFun (congrFun (edgeWeightedLapMatrix_one ℚ[X] (graphKnRefined n k j hkj) hadj_e)
      (SimpleGraph.eraseOrderEmb r a)) (SimpleGraph.eraseOrderEmb r b)
    rw [edgeWeightedLapMatrix_def] at h1
    simp only [one_smul, Matrix.add_apply] at h1
    exact eq_sub_of_add_eq h1
  rw [reducedEdgeWeightedLapMatrix_def, edgeWeightedLapMatrix_def]
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, map_one, mul_one, h0_eq]
  have hfrom_zero :
      (SimpleGraph.fromEdgeSet {s(⟨n - 1 - k - j, by omega⟩, r)}).lapMatrix ℚ[X]
        (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) =
      if a = i₀ ∧ b = i₀ then 1 else 0 := by
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hadj_f : ∀ x y : Fin n,
        (SimpleGraph.fromEdgeSet {s(⟨n - 1 - k - j, by omega⟩, r)}).Adj x y ↔
          (x = ⟨n - 1 - k - j, by omega⟩ ∧ y = r) ∨
            (x = r ∧ y = ⟨n - 1 - k - j, by omega⟩) := by
      intro x y
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
      constructor
      · exact fun h ↦ h.1
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> simp [hx, hy, hadj_e.ne, hadj_e.ne']
    have hnot_ab : ¬(SimpleGraph.fromEdgeSet {s(⟨n - 1 - k - j, by omega⟩, r)}).Adj
        (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) := by
      rw [hadj_f]
      rintro (⟨_, hb⟩ | ⟨ha, _⟩)
      · exact hne_br hb
      · exact hne_ar ha
    by_cases hab : a = b
    · subst hab
      have hdeg_f : ((SimpleGraph.fromEdgeSet {s(⟨n - 1 - k - j, by omega⟩, r)}).degree
          (SimpleGraph.eraseOrderEmb r a) : ℚ[X]) = if a = i₀ then 1 else 0 := by
        rw [SimpleGraph.degree_eq_sum_if_adj]
        simp only [hadj_f, hne_ar, false_and, or_false]
        by_cases hai : a = i₀
        · subst hai
          simp [hi0_emb]
        · have hne_emb : SimpleGraph.eraseOrderEmb r a ≠ ⟨n - 1 - k - j, by omega⟩ := by
            rw [← hi0_emb]
            exact fun h ↦ hai (hinj h)
          simp [hai, hne_emb]
      simp only [↓reduceIte, hnot_ab, sub_zero, hdeg_f, and_self]
    · have hne_ab : SimpleGraph.eraseOrderEmb r a ≠ SimpleGraph.eraseOrderEmb r b :=
        fun h ↦ hab (hinj h)
      have hand_false : ¬(a = i₀ ∧ b = i₀) := fun h ↦ hab (h.1.trans h.2.symm)
      simp only [hne_ab, hand_false, ↓reduceIte, hnot_ab, sub_zero]
  rw [hfrom_zero]
  have hCn : (Polynomial.C (n : ℚ) : ℚ[X]) = (n : ℚ[X]) := by simp
  have hC1 : (Polynomial.C (1 : ℚ) : ℚ[X]) = (1 : ℚ[X]) := by simp
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, and_self, dX, d]
    by_cases hai : a = i₀
    · rw [hai]
      have hle_c0 : SimpleGraph.eraseOrderEmb r i₀ ≤ ⟨n - 1 - k - j, by omega⟩ := by
        rw [hi0_emb]
      have hilt_false : ¬i₀.1 < n - 1 - k - j := by dsimp [i₀]; omega
      simp only [↓reduceIte, hilt_false, graphKnRefined_degree_of_le hj hkj hle_c0,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, map_sub, hCn, hC1]
      ring
    · simp only [hai, ↓reduceIte, sub_zero, add_zero]
      by_cases hilt : a.1 < n - 1 - k - j
      · have hle_c0 : SimpleGraph.eraseOrderEmb r a ≤ ⟨n - 1 - k - j, by omega⟩ := by
          rw [← hi0_emb]
          exact (SimpleGraph.eraseOrderEmb r).monotone (le_of_lt hilt)
        simp only [hilt, ↓reduceIte, graphKnRefined_degree_of_le hj hkj hle_c0,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hCn]
        ring
      · have hgt_c0 : (⟨n - 1 - k - j, by omega⟩ : Fin n) < SimpleGraph.eraseOrderEmb r a := by
          rw [← hi0_emb]
          refine (SimpleGraph.eraseOrderEmb r).strictMono ?_
          have hne_val : a.1 ≠ n - 1 - k - j := fun h ↦ hai (Fin.ext h)
          apply Fin.lt_def.mpr
          dsimp [i₀]
          omega
        simp only [hilt, ↓reduceIte, graphKnRefined_degree_of_gt hkj hgt_c0 hne_ar,
          Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, map_sub, hCn, hC1]
        ring
  · have hne : SimpleGraph.eraseOrderEmb r a ≠ SimpleGraph.eraseOrderEmb r b := fun h ↦ hab (hinj h)
    have hand_false : ¬(a = i₀ ∧ b = i₀) := fun h ↦ hab (h.1.trans h.2.symm)
    have hadj_g : (graphKnRefined n k j hkj).Adj
        (SimpleGraph.eraseOrderEmb r a) (SimpleGraph.eraseOrderEmb r b) := by
      rw [graphKnRefined_adj_iff]
      exact ⟨hne, fun h ↦ hne_ar h.1, fun h ↦ hne_br h.1⟩
    simp only [hne, hab, hand_false, ↓reduceIte, hadj_g]
    ring

/-- **Theorem 3.2**: for $n \ge 3$, $0 \le k \le n - 2$, and
$1 \le j \le n - k - 1$, the number of uprooted spanning trees of $K_n$ with root $n - k$ and
highest child $n - k - j$ satisfies
$|\mathcal{T}_{n-k}^j| = n^{n - k - j - 2}\, (n - 1)^{k + j - 2}\, (2n - k - j - 1)$. -/
theorem card_uprootedSpanningTreeWithMaxChild_top {n k j : ℕ} (hj : 1 ≤ j) (hkj : k + j < n) :
    (Nat.card (UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n))
      ⟨n - 1 - k, by omega⟩ ⟨n - 1 - k - j, by omega⟩) : ℚ) =
      (n : ℚ) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) *
        ((n : ℚ) - 1) ^ ((k : ℤ) + (j : ℤ) - 2) *
        (2 * (n : ℚ) - (k : ℚ) - (j : ℚ) - 1) := by
  classical
  let r : Fin n := ⟨n - 1 - k, by omega⟩
  let c₀ : Fin n := ⟨n - 1 - k - j, by omega⟩
  have hadj_e : (graphKnRefined n k j hkj).Adj c₀ r := graphKnRefined_adj_edge hj hkj
  have hcard_eq : Nat.card (UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n)) r c₀) =
      Nat.card (spanningTreesWithEdge (graphKnRefined n k j hkj) s(c₀, r)) := by
    have heq := Nat.card_congr (uprootedSpanningTreeWithMaxChildTopEquivWithEdge n k j hj hkj)
    rwa [Sym2.eq_swap] at heq
  have hmtt := coeff_one_det_reducedEdgeWeightedLapMatrix (graphKnRefined n k j hkj) hadj_e r
  have hmtt_q : (Nat.card (spanningTreesWithEdge (graphKnRefined n k j hkj) s(c₀, r)) : ℚ) =
      ((reducedEdgeWeightedLapMatrix ℚ[X] (graphKnRefined n k j hkj) c₀ r Polynomial.X r).det.coeff
        1 : ℚ) := by
    have hmap : (reducedEdgeWeightedLapMatrix ℚ[X] (graphKnRefined n k j hkj)
        c₀ r Polynomial.X r).det =
        ((reducedEdgeWeightedLapMatrix ℤ[X] (graphKnRefined n k j hkj)
          c₀ r Polynomial.X r).det).map (Int.castRingHom ℚ) := by
      have hmat_map : reducedEdgeWeightedLapMatrix ℚ[X] (graphKnRefined n k j hkj)
          c₀ r Polynomial.X r =
          (reducedEdgeWeightedLapMatrix ℤ[X] (graphKnRefined n k j hkj)
            c₀ r Polynomial.X r).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
        refine Matrix.ext fun a b ↦ ?_
        simp only [reducedEdgeWeightedLapMatrix_def, edgeWeightedLapMatrix_def,
          Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.map_apply, Polynomial.coe_mapRingHom, SimpleGraph.lapMatrix, Matrix.sub_apply,
          SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
        split_ifs <;> simp
      rw [hmat_map]
      exact (RingHom.map_det (Polynomial.mapRingHom (Int.castRingHom ℚ)) _).symm
    rw [hmap, Polynomial.coeff_map, hmtt]
    simp
  rw [hcard_eq, hmtt_q, reducedEdgeWeightedLapMatrix_graphKnRefined_eq hj hkj,
    coeff_one_det_diagonal_add_single_X_sub_const]
  set m : ℕ := Fintype.card (Fin n) - 1
  have hm_eq : m = n - 1 := by simp [m]
  let i₀ : Fin m := ⟨n - 1 - k - j, by simp [m]; omega⟩
  let d : Fin m → ℚ := fun a ↦ if a.1 < n - 1 - k - j then (n : ℚ) else (n : ℚ) - 1
  let s₁ : Finset (Fin m) := (Finset.univ.erase i₀).filter fun a : Fin m ↦ a.1 < n - 1 - k - j
  let s₂ : Finset (Fin m) := (Finset.univ.erase i₀).filter fun a : Fin m ↦ ¬a.1 < n - 1 - k - j
  have hs_disj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hs_union : s₁ ∪ s₂ = Finset.univ.erase i₀ := by
    ext a
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ha
      by_cases h : a.1 < n - 1 - k - j
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, h⟩
  have hs1_card : s₁.card = n - 1 - k - j := by
    have hbij : s₁ =
        Finset.univ.image (fun t : Fin (n - 1 - k - j) ↦ (⟨t.1, by omega⟩ : Fin m)) := by
      ext a
      simp only [s₁, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_image, Fin.ext_iff]
      refine ⟨fun ⟨_, hlt⟩ ↦ ⟨⟨a.1, hlt⟩, trivial, rfl⟩, ?_⟩
      rintro ⟨t, _, ht⟩
      have hlt : a.1 < n - 1 - k - j := by rw [← ht]; exact t.2
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega, hlt⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hs2_card : s₂.card = k + j - 1 := by
    have hcard := Finset.card_union_of_disjoint hs_disj
    rw [hs_union, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, hs1_card] at hcard
    omega
  have hP0 : (∏ a ∈ Finset.univ.erase i₀, d a) =
      (n : ℚ) ^ (n - 1 - k - j) * ((n : ℚ) - 1) ^ (k + j - 1) := by
    rw [← hs_union, Finset.prod_union hs_disj]
    have hp1 : (∏ a ∈ s₁, d a) = (n : ℚ) ^ (n - 1 - k - j) := by
      rw [← hs1_card, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hlt : a.1 < n - 1 - k - j := (Finset.mem_filter.mp ha).2
      simp [d, hlt]
    have hp2 : (∏ a ∈ s₂, d a) = ((n : ℚ) - 1) ^ (k + j - 1) := by
      rw [← hs2_card, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hnlt : ¬a.1 < n - 1 - k - j := (Finset.mem_filter.mp ha).2
      simp [d, hnlt]
    rw [hp1, hp2]
  have hn2 : 2 ≤ n := by omega
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    linarith
  have herase_s1 : ∀ a ∈ s₁,
      (∏ b ∈ (Finset.univ.erase i₀).erase a, d b) =
        (n : ℚ) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) * ((n : ℚ) - 1) ^ (k + j - 1) := by
    intro a ha
    have ha_mem : a ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp ha).1
    have hmul := Finset.mul_prod_erase (Finset.univ.erase i₀) d ha_mem
    have hlt : a.1 < n - 1 - k - j := (Finset.mem_filter.mp ha).2
    have hda : d a = (n : ℚ) := by simp [d, hlt]
    rw [hP0, hda, mul_comm] at hmul
    have hdiv : (∏ b ∈ (Finset.univ.erase i₀).erase a, d b) =
        ((n : ℚ) ^ (n - 1 - k - j) * ((n : ℚ) - 1) ^ (k + j - 1)) / (n : ℚ) :=
      eq_div_of_mul_eq hn0 hmul
    rw [hdiv, ← zpow_natCast (n : ℚ) (n - 1 - k - j),
      show ((n - 1 - k - j : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) - (j : ℤ) by omega,
      mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ hn0,
      show (n : ℤ) - 1 - (k : ℤ) - (j : ℤ) - 1 = (n : ℤ) - (k : ℤ) - (j : ℤ) - 2 by ring]
  have herase_s2 : ∀ a ∈ s₂,
      (∏ b ∈ (Finset.univ.erase i₀).erase a, d b) =
        (n : ℚ) ^ (n - 1 - k - j) * ((n : ℚ) - 1) ^ ((k : ℤ) + (j : ℤ) - 2) := by
    intro a ha
    have ha_mem : a ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp ha).1
    have hmul := Finset.mul_prod_erase (Finset.univ.erase i₀) d ha_mem
    have hnlt : ¬a.1 < n - 1 - k - j := (Finset.mem_filter.mp ha).2
    have hda : d a = (n : ℚ) - 1 := by simp [d, hnlt]
    rw [hP0, hda, mul_comm] at hmul
    have hdiv : (∏ b ∈ (Finset.univ.erase i₀).erase a, d b) =
        ((n : ℚ) ^ (n - 1 - k - j) * ((n : ℚ) - 1) ^ (k + j - 1)) / ((n : ℚ) - 1) :=
      eq_div_of_mul_eq hn1 hmul
    rw [hdiv, ← zpow_natCast ((n : ℚ) - 1) (k + j - 1),
      show ((k + j - 1 : ℕ) : ℤ) = (k : ℤ) + (j : ℤ) - 1 by omega,
      mul_div_assoc, div_eq_mul_inv, ← zpow_sub_one₀ hn1,
      show (k : ℤ) + (j : ℤ) - 1 - 1 = (k : ℤ) + (j : ℤ) - 2 by ring]
  have hS0 : (∑ a ∈ Finset.univ.erase i₀, ∏ b ∈ (Finset.univ.erase i₀).erase a, d b) =
      ((n : ℚ) - 1 - (k : ℚ) - (j : ℚ)) *
        (n : ℚ) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) * ((n : ℚ) - 1) ^ (k + j - 1) +
      ((k : ℚ) + (j : ℚ) - 1) *
        (n : ℚ) ^ (n - 1 - k - j) * ((n : ℚ) - 1) ^ ((k : ℤ) + (j : ℤ) - 2) := by
    conv_lhs => arg 1; rw [← hs_union]
    rw [Finset.sum_union hs_disj]
    have hsum1 : (∑ a ∈ s₁, ∏ b ∈ (Finset.univ.erase i₀).erase a, d b) =
        ((n : ℚ) - 1 - (k : ℚ) - (j : ℚ)) *
          (n : ℚ) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) * ((n : ℚ) - 1) ^ (k + j - 1) := by
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [herase_s1 a ha], Finset.sum_const, hs1_card,
        nsmul_eq_mul, Nat.cast_sub (by omega : j ≤ n - 1 - k),
        Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    have hsum2 : (∑ a ∈ s₂, ∏ b ∈ (Finset.univ.erase i₀).erase a, d b) =
        ((k : ℚ) + (j : ℚ) - 1) *
          (n : ℚ) ^ (n - 1 - k - j) * ((n : ℚ) - 1) ^ ((k : ℤ) + (j : ℤ) - 2) := by
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [herase_s2 a ha], Finset.sum_const, hs2_card,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k + j), Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum1, hsum2]
  rw [hP0, hS0]
  set P : ℚ := (n : ℚ) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2)
  set Q : ℚ := ((n : ℚ) - 1) ^ ((k : ℤ) + (j : ℤ) - 2)
  have hpow_n : (n : ℚ) ^ (n - 1 - k - j) = (n : ℚ) * P := by
    dsimp only [P]
    rw [← zpow_natCast (n : ℚ) (n - 1 - k - j),
      show ((n - 1 - k - j : ℕ) : ℤ) = ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) + 1 by omega,
      zpow_add_one₀ hn0]
    ring
  have hpow_n1 : ((n : ℚ) - 1) ^ (k + j - 1) = ((n : ℚ) - 1) * Q := by
    dsimp only [Q]
    rw [← zpow_natCast ((n : ℚ) - 1) (k + j - 1),
      show ((k + j - 1 : ℕ) : ℤ) = ((k : ℤ) + (j : ℤ) - 2) + 1 by omega,
      zpow_add_one₀ hn1]
    ring
  rw [hpow_n, hpow_n1]
  generalize P = p, Q = q
  ring_nf

/-- Natural-number form of **Theorem 3.2** in the interior range
$k + j \ge 2$ and $k + j + 2 \le n$. -/
theorem card_uprootedSpanningTreeWithMaxChild_top_nat {n k j : ℕ} (hj : 1 ≤ j)
    (hkj1 : 2 ≤ k + j) (hkj2 : k + j + 2 ≤ n) :
    Nat.card (UprootedSpanningTreeWithMaxChild (⊤ : SimpleGraph (Fin n))
      ⟨n - 1 - k, by omega⟩ ⟨n - 1 - k - j, by omega⟩) =
      n ^ (n - k - j - 2) * (n - 1) ^ (k + j - 2) * (2 * n - k - j - 1) := by
  have hq := card_uprootedSpanningTreeWithMaxChild_top (n := n) (k := k) (j := j) hj (by omega)
  rw [show ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) = ((n - k - j - 2 : ℕ) : ℤ) by omega,
      show ((k : ℤ) + (j : ℤ) - 2) = ((k + j - 2 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast,
      show ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one],
      show 2 * (n : ℚ) - (k : ℚ) - (j : ℚ) - 1 = ((2 * n - k - j - 1 : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n - k - j),
          Nat.cast_sub (by omega : j ≤ 2 * n - k),
          Nat.cast_sub (by omega : k ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]]
    at hq
  exact_mod_cast hq

end RefinedKn

/-! ### 2. Combinatorial Identities (Propositions 3.3–3.4 and Remark 3.3) -/

section Identities

/-- **Proposition 3.3**: for $n \ge 2$ and
$0 \le k \le n - 1$,
$(n - 1 - k)\, n^{n - 2 - k}\, (n - 1)^{k - 1} =
\sum_{j=1}^{n - k - 1} n^{n - k - j - 2}\, (n - 1)^{k + j - 2}\, (2n - k - j - 1)$. -/
theorem sum_refined_uprooted_kn {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    ((n : ℚ) - 1 - (k : ℚ)) * (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) *
        ((n : ℚ) - 1) ^ ((k : ℤ) - 1) =
      ∑ j ∈ Finset.Icc 1 (n - 1 - k),
        (n : ℚ) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) *
          ((n : ℚ) - 1) ^ ((k : ℤ) + (j : ℤ) - 2) *
          (2 * (n : ℚ) - (k : ℚ) - (j : ℚ) - 1) := by
  rw [← card_uprootedSpanningTreeAt_top hn hk,
    card_uprootedSpanningTreeAt_top_eq_sum_maxChild hn hk, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  exact card_uprootedSpanningTreeWithMaxChild_top hj_mem.1 (by omega)

/-- **Parametric identity**: for every integer $n \ge 1$ and every
element $a \notin \{0, 1\}$ of a characteristic-zero field,
$\sum_{k=0}^{n-1} \left(\frac{a}{a - 1}\right)^{n - 2 - k}\left(1 - \frac{k}{a - 1}\right) =
(n - 1) + \frac{a - n}{a}$. -/
theorem parametric_identity_kn {F : Type*} [Field F] [CharZero F] {a : F}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
      (a / (a - 1)) ^ ((n : ℤ) - 2 - (k : ℤ)) * (1 - (k : F) / (a - 1)) =
      ((n : F) - 1) + (a - (n : F)) / a := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hq0 : a / (a - 1) ≠ 0 := div_ne_zero ha0 ha1'
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, sub_self,
      zero_div, sub_zero, mul_one]
    have hexp : (1 : ℤ) - 2 = -1 := by norm_num
    rw [hexp, _root_.zpow_neg_one, inv_div]
    ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        (∑ k ∈ Finset.range m,
          (a / (a - 1)) ^ (((m + 1 : ℕ) : ℤ) - 2 - (k : ℤ)) * (1 - (k : F) / (a - 1))) =
        (a / (a - 1)) *
          ∑ k ∈ Finset.range m,
            (a / (a - 1)) ^ ((m : ℤ) - 2 - (k : ℤ)) * (1 - (k : F) / (a - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : (((m + 1 : ℕ) : ℤ) - 2 - (k : ℤ)) = ((m : ℤ) - 2 - (k : ℤ)) + 1 := by
        push_cast
        ring
      rw [hexp, zpow_add_one₀ hq0]
      ring
    have hlast :
        (a / (a - 1)) ^ (((m + 1 : ℕ) : ℤ) - 2 - (m : ℤ)) * (1 - (m : F) / (a - 1)) =
        ((a - 1) / a) * (1 - (m : F) / (a - 1)) := by
      have hexp : (((m + 1 : ℕ) : ℤ) - 2 - (m : ℤ)) = -1 := by
        push_cast
        ring
      rw [hexp, _root_.zpow_neg_one, inv_div]
    rw [hshift, ih, hlast]
    push_cast
    field_simp [ha0, ha1']
    ring

/-- **Proposition 3.4(1)**: for $n \ge 2$,
$n - 1 = \sum_{k=0}^{n-1} \left(\frac{n}{n - 1}\right)^{n - 2 - k}
\left(1 - \frac{k}{n - 1}\right)$. -/
theorem identity_kn_divided {n : ℕ} (hn : 2 ≤ n) :
    (n : ℚ) - 1 = ∑ k ∈ Finset.range n,
      ((n : ℚ) / ((n : ℚ) - 1)) ^ ((n : ℤ) - 2 - (k : ℤ)) *
        (1 - (k : ℚ) / ((n : ℚ) - 1)) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) ≠ 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h := parametric_identity_kn hn0 hn1 (by omega : 1 ≤ n)
  simpa using h.symm

/-- **Identity**: for $n \ge 2$,
$(n - 1)^{n - 1} = \sum_{k=0}^{n-1} (n - 1 - k)\, n^{n - 2 - k}\, (n - 1)^{k - 1}$. -/
theorem sum_uprootedSpanningTreeAt_top_eq {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1) ^ (n - 1) = ∑ k ∈ Finset.range n,
      ((n : ℚ) - 1 - (k : ℚ)) * (n : ℚ) ^ ((n : ℤ) - 2 - (k : ℤ)) *
        ((n : ℚ) - 1) ^ ((k : ℤ) - 1) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hdiv := identity_kn_divided hn
  have hmul := congrArg (fun x : ℚ ↦ x * ((n : ℚ) - 1) ^ (n - 2)) hdiv
  rw [Finset.sum_mul] at hmul
  have hlhs : ((n : ℚ) - 1) * ((n : ℚ) - 1) ^ (n - 2) = ((n : ℚ) - 1) ^ (n - 1) := by
    conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [hlhs] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  rw [div_zpow, zpow_sub₀ hn0, zpow_sub₀ hn1,
    show (1 - (k : ℚ) / ((n : ℚ) - 1)) = ((n : ℚ) - 1 - (k : ℚ)) / ((n : ℚ) - 1) by
      field_simp [hn1],
    ← zpow_natCast ((n : ℚ) - 1) (n - 2),
    show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]
  have hz1 : ((n : ℚ) - 1) ^ ((n : ℤ) - 2) ≠ 0 := zpow_ne_zero _ hn1
  have hz2 : ((n : ℚ) - 1) ^ (k : ℤ) ≠ 0 := zpow_ne_zero _ hn1
  have hz3 : ((n : ℚ) - 1) ^ ((k : ℤ) - 1) =
      ((n : ℚ) - 1) ^ (k : ℤ) / ((n : ℚ) - 1) := by
    rw [zpow_sub_one₀ hn1, div_eq_mul_inv]
  rw [hz3]
  field_simp [hn0, hn1, hz1, hz2]

/-- **Double-sum identity**: for $n \ge 2$,
$(n - 1)^{n - 1} = \sum_{k=0}^{n-1} \sum_{j=1}^{n-k-1}
n^{n - k - j - 2}\, (n - 1)^{k + j - 2}\, (2n - k - j - 1)$. -/
theorem double_sum_refined_uprooted_kn {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1) ^ (n - 1) = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 (n - 1 - k),
      (n : ℚ) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ) - 2) *
        ((n : ℚ) - 1) ^ ((k : ℤ) + (j : ℤ) - 2) *
        (2 * (n : ℚ) - (k : ℚ) - (j : ℚ) - 1) := by
  rw [sum_uprootedSpanningTreeAt_top_eq hn]
  exact Finset.sum_congr rfl fun k hk ↦ sum_refined_uprooted_kn hn (Finset.mem_range.mp hk)

/-- **Remark 3.3 (Uprooted spanning trees of $K_n$ via the Matrix-Tree Theorem)**: for $n \ge 2$,
$|\mathcal{U}_{K_n}| = (n - 1)^{n - 1}$. -/
theorem card_uprootedSpanningTree_top {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (UprootedSpanningTree (⊤ : SimpleGraph (Fin n))) = (n - 1) ^ (n - 1) := by
  have hpart : Nat.card (UprootedSpanningTree (⊤ : SimpleGraph (Fin n))) =
      ∑ k ∈ Finset.range n,
        Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩) := by
    rw [Nat.card_congr (uprootedSpanningTreeEquivSigma (⊤ : SimpleGraph (Fin n))),
      Nat.card_sigma]
    let rev : Fin n ≃ Fin n :=
      ⟨fun i ↦ ⟨n - 1 - i.1, by omega⟩, fun i ↦ ⟨n - 1 - i.1, by omega⟩,
       fun i ↦ Fin.ext (by dsimp; omega), fun i ↦ Fin.ext (by dsimp; omega)⟩
    let g : ℕ → ℕ := fun k ↦
      if hk : k < n then
        Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) ⟨n - 1 - k, by omega⟩)
      else 0
    rw [Fintype.sum_equiv rev
      (fun i ↦ Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) i))
      (fun i ↦ g i.1)
      (fun i ↦ by
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true (rev i).2)]
        exact congrArg (fun x ↦ Nat.card (UprootedSpanningTreeAt (⊤ : SimpleGraph (Fin n)) x))
          (rev.left_inv i).symm),
      Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [g, Finset.mem_range.mp hk]
  have hq : (Nat.card (UprootedSpanningTree (⊤ : SimpleGraph (Fin n))) : ℚ) =
      (((n - 1) ^ (n - 1) : ℕ) : ℚ) := by
    rw [hpart, Nat.cast_sum, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      sum_uprootedSpanningTreeAt_top_eq hn]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact card_uprootedSpanningTreeAt_top hn (Finset.mem_range.mp hk)
  exact_mod_cast hq

/-- **Proposition 3.4(2)**: for $n \ge 2$ and
$m \ge 1$,
$m = \sum_{j=1}^m \left(\frac{n - 1}{n}\right)^{j - 1} \left(\frac{m + n - j}{n}\right)$. -/
theorem identity_kmn_divided {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (m : ℚ) = ∑ j ∈ Finset.Icc 1 m,
      (((n : ℚ) - 1) / (n : ℚ)) ^ (j - 1) * (((m : ℚ) + (n : ℚ) - (j : ℚ)) / (n : ℚ)) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    field_simp [hn0]
    ring
  | succ r hr ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (r + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hshift :
        (∑ j ∈ Finset.Icc 2 (r + 1),
          (((n : ℚ) - 1) / (n : ℚ)) ^ (j - 1) *
            ((((r + 1 : ℕ) : ℚ) + (n : ℚ) - (j : ℚ)) / (n : ℚ))) =
        (((n : ℚ) - 1) / (n : ℚ)) *
          ∑ j ∈ Finset.Icc 1 r,
            (((n : ℚ) - 1) / (n : ℚ)) ^ (j - 1) * (((r : ℚ) + (n : ℚ) - (j : ℚ)) / (n : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have := Finset.mem_Icc.mp ha
        have := Finset.mem_Icc.mp hb
        omega
      · intro j hj
        have := Finset.mem_Icc.mp hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj_mem := Finset.mem_Icc.mp hj
        rw [show j - 1 = (j - 1 - 1) + 1 by omega, pow_succ']
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ j - 1), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        field_simp [hn0]
        ring
    rw [hshift, ← ih]
    simp only [Nat.cast_one]
    push_cast
    field_simp [hn0]
    ring

/-- **Divided refinement identity**: for $n \ge 2$ and $0 \le k \le n - 1$,
$n - 1 - k = \sum_{j=1}^{n - k - 1} \left(\frac{n - 1}{n}\right)^{j - 1}
\left(\frac{2n - k - j - 1}{n}\right)$. -/
theorem identity_refined_divided {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    (n : ℚ) - 1 - (k : ℚ) = ∑ j ∈ Finset.Icc 1 (n - 1 - k),
      (((n : ℚ) - 1) / (n : ℚ)) ^ (j - 1) *
        ((2 * (n : ℚ) - (k : ℚ) - (j : ℚ) - 1) / (n : ℚ)) := by
  by_cases hkn : k = n - 1
  · subst hkn
    have : n - 1 - (n - 1) = 0 := by omega
    rw [this, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  · have hm : 1 ≤ n - 1 - k := by omega
    have h := identity_kmn_divided hm hn
    rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring

end Identities

end Papers.arxiv_2504_21319
