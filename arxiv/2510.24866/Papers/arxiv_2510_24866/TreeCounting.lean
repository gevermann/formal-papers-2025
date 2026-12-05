module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.TreeSymmetry
public import PaperLib.Combinatorics.Enumerative.WardPolynomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ward Number Tree Enumeration and Homogeneous Valence Recursion (Section 3.3)

Formalization of tree-diagram Ward enumeration and homogeneous `r`-valent vertex insertion
(`counting.tex:562-806`) of Mohammad Alminawi, *Covariance of Scattering Amplitudes from Counting
Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`, `counting.tex`),
building on `Papers.arxiv_2510_24866.TreeSymmetry`.

## Main declarations

- `card_treeFeynmanGraph_zero_right`, `card_treeFeynmanGraph_three_one`,
  `card_treeFeynmanGraph_three_of_two_le`, `card_treeFeynmanGraph_eq`,
  `card_leafLabeledDiagram_eq_wardNumber`, `card_leafLabeledDiagram_succ_succ`,
  `sum_card_leafLabeledDiagram_eq_totalWardNumber`,
  `table1_leafLabeledDiagram_totals`, `table2_leafLabeledDiagram_entries`:
  Ward deletion-smoothing bijection and exact Ward number enumeration (`counting.tex:562-603`).
- `IsHomogeneousValence`, `IsHomogeneousValenceDiagram`, `homogeneousInsertCount`,
  `homogeneousInsertCount_step_of_two_le`, `homogeneousInsertCount_eq_factorial_div`,
  `homogeneousInsertCount_three_eq_doubleFactorial`, `wardPoly_single_valence`,
  `card_homogeneous_three_leafLabeledDiagram`: homogeneous `r`-valent vertex insertion
  recursion (`counting.tex:638-806`, Fig. 6 `650-796`), closed forms for `r = 3` and `r = 4`, and
  multinomial / Ward-polynomial specialization.
-/

public section

namespace Papers.arxiv_2510_24866

open SimpleGraph
open scoped Papers.arxiv_2510_24866

/-! ### 1. Ward Recursion and Exact Enumeration (`counting.tex:562-603`) -/

section WardRecursion

private lemma ncard_neighborSet_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := by
  rw [← φ.image_neighborSet (v := v), Set.ncard_image_of_injective _ φ.injective]

/-- For `3 ≤ n`, no series-reduced tree diagram has `k = 0` internal vertices (a single edge
`K₂` has only `2` leaves). -/
theorem isEmpty_treeFeynmanGraph_zero_right {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (TreeFeynmanGraph n 0) := by
  refine ⟨fun T ↦ ?_⟩; classical
  have hhand := T.1.sum_degrees_eq_twice_card_edges
  have hinl : ∑ i : Fin n, T.1.degree (.inl i) = n := by
    simpa using Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ T.degree_inl i
  rw [Fintype.sum_sum_type, T.card_edgeFinset, hinl, Fintype.sum_empty, add_zero] at hhand
  omega

/-- For `3 ≤ n`, `Fintype.card (TreeFeynmanGraph n 0) = 0`. -/
theorem card_treeFeynmanGraph_zero_right {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (TreeFeynmanGraph n 0) = 0 := by
  have := isEmpty_treeFeynmanGraph_zero_right hn; exact Fintype.card_eq_zero

/-- For `3 ≤ n`, `starGraphFeynman n hn` is the unique diagram in `TreeFeynmanGraph n 1`. -/
theorem treeFeynmanGraph_one_eq_star {n : ℕ} (hn : 3 ≤ n) (T : TreeFeynmanGraph n 1) :
    T = starGraphFeynman n hn := by
  ext x y; rcases x with i | u <;> rcases y with j | v
  · simp [T.not_adj_inl_inl (by decide) i j]
  · obtain rfl := Fin.eq_zero v
    simpa [Subsingleton.elim (T.leafAnchor (by decide) i) 0] using
      T.adj_inl_leafAnchor (by decide) i
  · obtain rfl := Fin.eq_zero u
    simpa [Subsingleton.elim (T.leafAnchor (by decide) j) 0] using
      (T.adj_inl_leafAnchor (by decide) j).symm
  · obtain rfl := Fin.eq_zero u; obtain rfl := Fin.eq_zero v; simp

/-- For `3 ≤ n`, `Fintype.card (TreeFeynmanGraph n 1) = 1`. -/
theorem card_treeFeynmanGraph_one_right {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (TreeFeynmanGraph n 1) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨starGraphFeynman n hn, treeFeynmanGraph_one_eq_star hn⟩

/-- Base case `(n, k) = (3, 1)`: `star3` is the unique 3-point tree diagram. -/
theorem card_treeFeynmanGraph_three_one : Fintype.card (TreeFeynmanGraph 3 1) = 1 :=
  card_treeFeynmanGraph_one_right (by decide)

/-- Upper vanishing: for `3 ≤ n` and `n - 2 < k`, no series-reduced tree exists
(`3 * k > n + 2 * (k - 1)`). -/
theorem isEmpty_treeFeynmanGraph_of_lt {n k : ℕ} (hn : 3 ≤ n) (hkn : n - 2 < k) :
    IsEmpty (TreeFeynmanGraph n k) := by
  refine ⟨fun T ↦ ?_⟩; classical
  have hsum := T.sum_degree_inr (by omega : 1 ≤ k)
  have hle : k * 3 ≤ ∑ u : Fin k, T.1.degree (.inr u) := by
    simpa [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun (u : Fin k) _ ↦ T.three_le_degree_inr u
  omega

/-- Base case `n = 3, 2 ≤ k`: no 3-point diagram has `2` or more internal vertices. -/
theorem card_treeFeynmanGraph_three_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (TreeFeynmanGraph 3 k) = 0 := by
  have := isEmpty_treeFeynmanGraph_of_lt (n := 3) (by decide) (by omega : 3 - 2 < k)
  exact Fintype.card_eq_zero

private lemma eq_inr_leafAnchor_of_adj {n k : ℕ} (T : TreeFeynmanGraph n k) (hk : 0 < k)
    {i : Fin n} {w : Fin n ⊕ Fin k} (hadj : T.1.Adj (.inl i) w) :
    w = .inr (T.leafAnchor hk i) := by
  rcases w with j | v
  · exact absurd hadj (T.not_adj_inl_inl hk i j)
  · exact congrArg Sum.inr (Sum.inr.inj (T.eq_leafAnchor_of_adj hk hadj))

private def insertLastEquiv (n k : ℕ) : Fin (n + 1) ⊕ Fin k ≃ (Fin n ⊕ Fin k) ⊕ Unit where
  toFun
    | .inl i => if h : i.val < n then .inl (.inl ⟨i.val, h⟩) else .inr ()
    | .inr u => .inl (.inr u)
  invFun
    | .inl (.inl j) => .inl j.castSucc | .inl (.inr u) => .inr u | .inr () => .inl (Fin.last n)
  left_inv
    | .inl i => by
      dsimp only; split_ifs with hi
      · simp
      · exact congrArg Sum.inl (Fin.ext (by have := i.isLt; simp [Fin.last]; omega))
    | .inr _ => rfl
  right_inv
    | .inl (.inl j) => by simp [j.isLt]
    | .inl (.inr _) => rfl
    | .inr () => by simp

private lemma ncard_neighborSet_comap_last {n k : ℕ} (T : TreeFeynmanGraph (n + 1) (k + 1))
    (x : Fin n ⊕ Fin (k + 1)) :
    ((T.1.comap (Sum.map Fin.castSucc id)).neighborSet x).ncard =
      if x = .inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)) then
        (T.1.neighborSet (Sum.map Fin.castSucc id x)).ncard - 1
      else (T.1.neighborSet (Sum.map Fin.castSucc id x)).ncard := by
  classical
  have himg : Sum.map Fin.castSucc id ''
      (T.1.comap (Sum.map Fin.castSucc id)).neighborSet x =
      T.1.neighborSet (Sum.map Fin.castSucc id x) \ {.inl (Fin.last n)} := by
    ext y; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨hy, hne⟩ ↦ ?_⟩
    · rintro ⟨i | u, hz, rfl⟩
      · exact ⟨hz, fun h ↦ (Fin.castSucc_lt_last i).ne
          (Fin.ext (congrArg Fin.val (Sum.inl.inj h)))⟩
      · exact ⟨hz, by simp⟩
    · rcases y with j | v
      · have hvn : j.val ≠ n := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
        exact ⟨.inl ⟨j.val, by have := j.isLt; omega⟩, by simpa using hy⟩
      · exact ⟨.inr v, hy, rfl⟩
  rw [← Set.ncard_image_of_injective _
    (Sum.map_injective.mpr ⟨Fin.castSucc_injective n, Function.injective_id⟩), himg]
  by_cases hx : x = .inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n))
  · have hmem : .inl (Fin.last n) ∈ T.1.neighborSet (Sum.map Fin.castSucc id x) := by
      rw [hx]; exact (T.adj_inl_leafAnchor (Nat.succ_pos k) (Fin.last n)).symm
    have := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
    simp only [hx, ↓reduceIte] at this ⊢; omega
  · have hnot : .inl (Fin.last n) ∉ T.1.neighborSet (Sum.map Fin.castSucc id x) := fun h ↦ by
      have hfx := T.eq_leafAnchor_of_adj (Nat.succ_pos k) h.symm
      rcases x with i | u <;> [simp at hfx; exact hx (congrArg Sum.inr (Sum.inr.inj hfx))]
    simp only [hx, ↓reduceIte, Set.sdiff_singleton_eq_self hnot]

private noncomputable def deleteLastLeaf {n k : ℕ} (T : TreeFeynmanGraph (n + 1) (k + 1))
    (hdeg : 4 ≤ (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard) :
    TreeFeynmanGraph n (k + 1) :=
  ⟨T.1.comap (Sum.map Fin.castSucc id), by
    classical
    let s : Set (Fin (n + 1) ⊕ Fin (k + 1)) := {(.inl (Fin.last n))}ᶜ
    let e : Fin n ⊕ Fin (k + 1) ≃ s :=
      { toFun := fun z ↦ ⟨Sum.map Fin.castSucc id z, by
          rcases z with i | u
          · exact fun h ↦ (Fin.castSucc_lt_last i).ne (Fin.ext (congrArg Fin.val (Sum.inl.inj h)))
          · simp [s]⟩
        invFun := fun ⟨y, hy⟩ ↦ match y with
          | .inl j => .inl ⟨j.val, by
              have hvn : j.val ≠ n := fun h ↦ hy (congrArg Sum.inl (Fin.ext h))
              have := j.isLt; omega⟩
          | .inr u => .inr u
        left_inv := fun z ↦ by rcases z with i | u <;> simp
        right_inv := fun ⟨y, _⟩ ↦ by rcases y with j | u <;> [exact Subtype.ext rfl; rfl] }
    let hiso : T.1.comap (Sum.map Fin.castSucc id) ≃g T.1.induce s :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    have htree : (T.1.induce s).IsTree :=
      ⟨T.isTree.connected.induce_compl_singleton_of_degree_eq_one (T.degree_inl _),
        T.isTree.isAcyclic.induce _⟩
    rw [isSeriesReduced_def]; refine ⟨hiso.isTree_iff.mpr htree, fun i ↦ ?_, fun u ↦ ?_⟩
    · rw [ncard_neighborSet_comap_last T (.inl i)]
      simp [SimpleGraph.ncard_neighborSet, T.degree_inl]
    · rw [ncard_neighborSet_comap_last T (.inr u)]; simp only [Sum.map_inr, id_eq]
      by_cases hu : u = T.leafAnchor (Nat.succ_pos k) (Fin.last n)
      · subst hu; simp only [↓reduceIte]; omega
      · simp only [Sum.inr.injEq, hu, ↓reduceIte, SimpleGraph.ncard_neighborSet]
        exact T.three_le_degree_inr u⟩

private noncomputable def insertLastLeaf {n k : ℕ} (T' : TreeFeynmanGraph n (k + 1))
    (u₀ : Fin (k + 1)) : TreeFeynmanGraph (n + 1) (k + 1) :=
  let Graw : SimpleGraph ((Fin n ⊕ Fin (k + 1)) ⊕ Unit) :=
    (T'.1 ⊕g (⊥ : SimpleGraph Unit)) ⊔ SimpleGraph.edge (.inl (.inr u₀)) (.inr ())
  ⟨Graw.comap (insertLastEquiv n (k + 1)), by
    classical
    let hiso := SimpleGraph.Iso.comap (insertLastEquiv n (k + 1)) Graw
    have hnc_inl : ∀ z : Fin n ⊕ Fin (k + 1), (Graw.neighborSet (.inl z)).ncard =
        if z = .inr u₀ then (T'.1.neighborSet z).ncard + 1 else (T'.1.neighborSet z).ncard := by
      intro z
      have himg : Graw.neighborSet (.inl z) =
          if z = .inr u₀ then insert (.inr ()) (Sum.inl '' T'.1.neighborSet z)
          else Sum.inl '' T'.1.neighborSet z := by
        ext w; rw [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        by_cases hz : z = .inr u₀
        · subst hz; simp only [↓reduceIte]; rcases w with z' | ⟨⟩ <;> simp [eq_comm]
        · simp only [hz, ↓reduceIte]; rcases w with z' | ⟨⟩ <;> simp [hz]
      rw [himg]; split_ifs
      · rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
          Set.ncard_image_of_injective _ Sum.inl_injective]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    have hs_inr : Graw.neighborSet (.inr ()) = {.inl (.inr u₀)} := by
      ext w; rcases w with z | ⟨⟩ <;> simp [Graw, SimpleGraph.edge_adj, eq_comm]
    have hnc_edge : Graw.edgeSet.ncard = T'.1.edgeSet.ncard + 1 := by
      have hhand := Graw.sum_degrees_eq_twice_card_edges
      have hsum_inl : ∑ z : Fin n ⊕ Fin (k + 1), Graw.degree (.inl z) =
          (∑ z : Fin n ⊕ Fin (k + 1), T'.1.degree z) + 1 := by
        have h1 : ∀ z, Graw.degree (.inl z) = T'.1.degree z + if z = .inr u₀ then 1 else 0 := by
          intro z; rw [← SimpleGraph.ncard_neighborSet, hnc_inl, SimpleGraph.ncard_neighborSet]
          split_ifs <;> omega
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      have hsum_r : ∑ u : Unit, Graw.degree (.inr u) = 1 := by
        simp [← SimpleGraph.ncard_neighborSet, hs_inr]
      rw [Fintype.sum_sum_type, hsum_inl, hsum_r, T'.1.sum_degrees_eq_twice_card_edges,
        ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
        ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hhand; omega
    have htree_raw : Graw.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, hnc_edge,
        ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, T'.card_edgeFinset,
        Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin, Fintype.card_fin]
      exact ⟨T'.isTree.connected.sum_sup_edge IsTree.of_subsingleton.connected,
        by have := T'.one_le_add; omega⟩
    rw [isSeriesReduced_def]; refine ⟨hiso.isTree_iff.mpr htree_raw, fun i ↦ ?_, fun u ↦ ?_⟩
    · rw [ncard_neighborSet_iso' hiso (.inl i)]
      by_cases hi : i.val < n
      · rw [show hiso (.inl i) = .inl (.inl ⟨i.val, hi⟩) by
          change insertLastEquiv n (k + 1) (.inl i) = _; simp [insertLastEquiv, hi], hnc_inl]
        simp [SimpleGraph.ncard_neighborSet, T'.degree_inl]
      · rw [show hiso (.inl i) = .inr () by
          change insertLastEquiv n (k + 1) (.inl i) = _; simp [insertLastEquiv, hi],
          hs_inr, Set.ncard_singleton]
    · rw [ncard_neighborSet_iso' hiso (.inr u), show hiso (.inr u) = .inl (.inr u) from rfl,
        hnc_inl, SimpleGraph.ncard_neighborSet]
      have := T'.three_le_degree_inr u; split_ifs <;> omega⟩

private lemma insertLastLeaf_adj_last {n k : ℕ} (T' : TreeFeynmanGraph n (k + 1))
    (u₀ : Fin (k + 1)) : (insertLastLeaf T' u₀).1.Adj (.inl (Fin.last n)) (.inr u₀) := by
  change ((T'.1 ⊕g (⊥ : SimpleGraph Unit)) ⊔ SimpleGraph.edge (.inl (.inr u₀)) (.inr ())).Adj
    (insertLastEquiv n (k + 1) (.inl (Fin.last n))) (insertLastEquiv n (k + 1) (.inr u₀))
  simp [insertLastEquiv, SimpleGraph.edge_adj]

private lemma insertLastLeaf_leafAnchor {n k : ℕ} (T' : TreeFeynmanGraph n (k + 1))
    (u₀ : Fin (k + 1)) : (insertLastLeaf T' u₀).leafAnchor (Nat.succ_pos k) (Fin.last n) = u₀ :=
  Sum.inr.inj ((insertLastLeaf T' u₀).eq_leafAnchor_of_adj (Nat.succ_pos k)
    (insertLastLeaf_adj_last T' u₀)).symm

private lemma insertLastLeaf_comap_eq {n k : ℕ} (T' : TreeFeynmanGraph n (k + 1))
    (u₀ : Fin (k + 1)) : (insertLastLeaf T' u₀).1.comap (Sum.map Fin.castSucc id) = T'.1 := by
  ext x y; rcases x with i | u <;> rcases y with j | v <;>
    simp [insertLastLeaf, insertLastEquiv, SimpleGraph.edge_adj]

private lemma insertLastLeaf_ncard_ge_four {n k : ℕ} (T' : TreeFeynmanGraph n (k + 1))
    (u₀ : Fin (k + 1)) :
    4 ≤ ((insertLastLeaf T' u₀).1.neighborSet
      (.inr ((insertLastLeaf T' u₀).leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard := by
  classical
  have hcom := ncard_neighborSet_comap_last (insertLastLeaf T' u₀) (.inr u₀)
  rw [insertLastLeaf_comap_eq, insertLastLeaf_leafAnchor] at hcom
  simp only [Sum.map_inr, id_eq, ↓reduceIte] at hcom
  have hdeg : 3 ≤ (T'.1.neighborSet (.inr u₀)).ncard := by
    rw [SimpleGraph.ncard_neighborSet]; exact T'.three_le_degree_inr u₀
  rw [insertLastLeaf_leafAnchor]; omega

private lemma insertLastLeaf_deleteLastLeaf_adj {n k : ℕ}
    (T : TreeFeynmanGraph (n + 1) (k + 1))
    (hdeg : 4 ≤ (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard)
    (i : Fin (n + 1)) (v : Fin (k + 1)) :
    (insertLastLeaf (deleteLastLeaf T hdeg) (T.leafAnchor (Nat.succ_pos k) (Fin.last n))).1.Adj
      (.inl i) (.inr v) ↔ T.1.Adj (.inl i) (.inr v) := by
  by_cases hi : i.val < n
  · rw [show i = Fin.castSucc ⟨i.val, hi⟩ from Fin.ext rfl]
    change ((insertLastLeaf _ _).1.comap (Sum.map Fin.castSucc id)).Adj (.inl _) (.inr v) ↔
      T.1.Adj (.inl (Fin.castSucc _)) (.inr v)
    rw [insertLastLeaf_comap_eq]; rfl
  · have hi' : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    subst hi'; refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · have hv := (insertLastLeaf _ _).eq_leafAnchor_of_adj (Nat.succ_pos k) hadj
      rw [insertLastLeaf_leafAnchor] at hv
      rw [Sum.inr.inj hv]; exact T.adj_inl_leafAnchor (Nat.succ_pos k) (Fin.last n)
    · rw [Sum.inr.inj (T.eq_leafAnchor_of_adj (Nat.succ_pos k) hadj)]
      exact insertLastLeaf_adj_last _ _

private noncomputable def wardCaseAEquiv (n k : ℕ) :
    {T : TreeFeynmanGraph (n + 1) (k + 1) //
      4 ≤ (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard} ≃
      TreeFeynmanGraph n (k + 1) × Fin (k + 1) where
  toFun T := (deleteLastLeaf T.1 T.2, T.1.leafAnchor (Nat.succ_pos k) (Fin.last n))
  invFun p := ⟨insertLastLeaf p.1 p.2, insertLastLeaf_ncard_ge_four p.1 p.2⟩
  left_inv T := by
    apply Subtype.ext; ext x y; rcases x with i | u <;> rcases y with j | v
    · simp [T.1.not_adj_inl_inl (Nat.succ_pos k), (insertLastLeaf _ _).not_adj_inl_inl]
    · exact insertLastLeaf_deleteLastLeaf_adj T.1 T.2 i v
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm T.1.1]
      exact insertLastLeaf_deleteLastLeaf_adj T.1 T.2 j u
    · change ((insertLastLeaf _ _).1.comap (Sum.map Fin.castSucc id)).Adj (.inr u) (.inr v) ↔
        T.1.1.Adj (.inr u) (.inr v)
      rw [insertLastLeaf_comap_eq]; rfl
  right_inv p := Prod.ext (by
    ext x y
    change ((insertLastLeaf p.1 p.2).1.comap (Sum.map Fin.castSucc id)).Adj x y ↔ p.1.1.Adj x y
    rw [insertLastLeaf_comap_eq]) (insertLastLeaf_leafAnchor p.1 p.2)

private def smoothMap₀ (n k : ℕ) (u₀ : Fin (k + 1)) :
    Fin n ⊕ Fin k → Fin (n + 1) ⊕ Fin (k + 1) := Sum.map Fin.castSucc u₀.succAbove

private lemma smoothMap₀_injective (n k : ℕ) (u₀ : Fin (k + 1)) :
    Function.Injective (smoothMap₀ n k u₀) :=
  Sum.map_injective.mpr ⟨Fin.castSucc_injective n, Fin.succAbove_right_injective⟩

private lemma smoothMap₀_ne_last (n k : ℕ) (u₀ : Fin (k + 1)) :
    ∀ z : Fin n ⊕ Fin k, smoothMap₀ n k u₀ z ≠ .inl (Fin.last n)
  | .inl i => fun h ↦ (Fin.castSucc_lt_last i).ne (Fin.ext (congrArg Fin.val (Sum.inl.inj h)))
  | .inr _ => by simp [smoothMap₀]

private lemma smoothMap₀_ne_inr (n k : ℕ) (u₀ : Fin (k + 1)) :
    ∀ z : Fin n ⊕ Fin k, smoothMap₀ n k u₀ z ≠ .inr u₀
  | .inl _ => by simp [smoothMap₀]
  | .inr v => fun h ↦ Fin.succAbove_ne u₀ v (Sum.inr.inj h)

private noncomputable def insertVertEquiv (n k : ℕ) (u₀ : Fin (k + 1)) :
    Fin (n + 1) ⊕ Fin (k + 1) ≃ (Fin n ⊕ Fin k) ⊕ Fin 2 :=
  let fwd : (Fin n ⊕ Fin k) ⊕ Fin 2 → Fin (n + 1) ⊕ Fin (k + 1)
    | .inl z => smoothMap₀ n k u₀ z | .inr 0 => .inl (Fin.last n) | .inr 1 => .inr u₀
  have hbij : Function.Bijective fwd := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun w ↦ ?_⟩
    · rcases x₁ with z₁ | r₁ <;> rcases x₂ with z₂ | r₂
      · exact congrArg Sum.inl (smoothMap₀_injective n k u₀ h)
      · fin_cases r₂ <;> [exact absurd h (smoothMap₀_ne_last n k u₀ z₁);
          exact absurd h (smoothMap₀_ne_inr n k u₀ z₁)]
      · fin_cases r₁ <;> [exact absurd h.symm (smoothMap₀_ne_last n k u₀ z₂);
          exact absurd h.symm (smoothMap₀_ne_inr n k u₀ z₂)]
      · fin_cases r₁ <;> fin_cases r₂ <;> simp_all [fwd]
    · rcases w with i | u
      · rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · exact ⟨.inr 0, rfl⟩
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi)
          rw [Fin.succAbove_last] at hj; exact ⟨.inl (.inl j), congrArg Sum.inl hj⟩
      · by_cases hu : u = u₀
        · subst hu; exact ⟨.inr 1, rfl⟩
        · obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hu; exact ⟨.inl (.inr v), congrArg Sum.inr hv⟩
  (Equiv.ofBijective fwd hbij).symm

@[simp]
private lemma insertVertEquiv_smoothMap₀ (n k : ℕ) (u₀ : Fin (k + 1)) (z : Fin n ⊕ Fin k) :
    insertVertEquiv n k u₀ (smoothMap₀ n k u₀ z) = .inl z :=
  (insertVertEquiv n k u₀).apply_symm_apply (.inl z)

private lemma insertVertEquiv_last (n k : ℕ) (u₀ : Fin (k + 1)) :
    insertVertEquiv n k u₀ (.inl (Fin.last n)) = .inr 0 :=
  (insertVertEquiv n k u₀).apply_symm_apply (.inr 0)

private lemma insertVertEquiv_inr (n k : ℕ) (u₀ : Fin (k + 1)) :
    insertVertEquiv n k u₀ (.inr u₀) = .inr 1 :=
  (insertVertEquiv n k u₀).apply_symm_apply (.inr 1)

@[simp] private lemma insertVertEquiv_symm_inl (n k : ℕ) (u₀ : Fin (k + 1)) (z : Fin n ⊕ Fin k) :
    (insertVertEquiv n k u₀).symm (.inl z) = smoothMap₀ n k u₀ z :=
  (insertVertEquiv n k u₀).symm_apply_eq.mpr (insertVertEquiv_smoothMap₀ n k u₀ z).symm

@[simp] private lemma insertVertEquiv_symm_zero (n k : ℕ) (u₀ : Fin (k + 1)) :
    (insertVertEquiv n k u₀).symm (.inr 0) = .inl (Fin.last n) :=
  (insertVertEquiv n k u₀).symm_apply_eq.mpr (insertVertEquiv_last n k u₀).symm

@[simp] private lemma insertVertEquiv_symm_one (n k : ℕ) (u₀ : Fin (k + 1)) :
    (insertVertEquiv n k u₀).symm (.inr 1) = .inr u₀ :=
  (insertVertEquiv n k u₀).symm_apply_eq.mpr (insertVertEquiv_inr n k u₀).symm

private lemma exists_smoothMap₀_eq {n k : ℕ} {u₀ : Fin (k + 1)} {w : Fin (n + 1) ⊕ Fin (k + 1)}
    (hw1 : w ≠ .inl (Fin.last n)) (hw2 : w ≠ .inr u₀) :
    ∃ z : Fin n ⊕ Fin k, smoothMap₀ n k u₀ z = w := by
  rcases h : insertVertEquiv n k u₀ w with z | r
  · exact ⟨z, ((insertVertEquiv n k u₀).symm_apply_apply w).symm.trans
      (congrArg (insertVertEquiv n k u₀).symm h) |>.symm⟩
  · fin_cases r <;> exact absurd (((insertVertEquiv n k u₀).symm_apply_apply w).symm.trans
      (congrArg (insertVertEquiv n k u₀).symm h)) (by assumption)

private lemma edge_eq_of_mem_iff {α : Type*} {e₁ e₂ : Sym2 α}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (h : ∀ z, z ∈ e₁ ↔ z ∈ e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  rw [Sym2.mk_isDiag_iff] at h₁ h₂
  have ha1 := (h a₁).mp (by simp); have hb1 := (h b₁).mp (by simp)
  simp only [Sym2.mem_iff] at ha1 hb1
  rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    first | exact absurd rfl h₁ | rfl | rw [Sym2.eq_swap]

private noncomputable def smoothPair {n k : ℕ} (T : TreeFeynmanGraph (n + 1) (k + 1))
    (hdeg : (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard = 3) :
    {p : (Fin n ⊕ Fin k) × (Fin n ⊕ Fin k) // p.1 ≠ p.2 ∧
      (∀ z, z ∈ s(p.1, p.2) ↔
        T.1.Adj (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))
          (smoothMap₀ n k (T.leafAnchor (Nat.succ_pos k) (Fin.last n)) z))} := by
  classical
  let u₀ := T.leafAnchor (Nat.succ_pos k) (Fin.last n)
  let S : Finset (Fin n ⊕ Fin k) :=
    Finset.univ.filter fun z ↦ T.1.Adj (.inr u₀) (smoothMap₀ n k u₀ z)
  have hS_card : S.card = 2 := by
    have hfin : (T.1.neighborFinset (.inr u₀) \ {.inl (Fin.last n)}).card = 2 := by
      have hmem : .inl (Fin.last n) ∈ T.1.neighborFinset (.inr u₀) := by
        rw [SimpleGraph.mem_neighborFinset]; exact (T.adj_inl_leafAnchor (Nat.succ_pos k) _).symm
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem),
        Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.ncard_neighborSet, hdeg]
    rw [← hfin]; refine Finset.card_bij (fun z _ ↦ smoothMap₀ n k u₀ z) (fun z hz ↦ ?_)
      (fun _ _ _ _ h ↦ smoothMap₀_injective n k u₀ h) (fun y hy ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hz,
        Finset.notMem_singleton.mpr (smoothMap₀_ne_last n k u₀ z)⟩
    · rw [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hy
      obtain ⟨z, hz⟩ := exists_smoothMap₀_eq hy.2 (T.1.ne_of_adj hy.1).symm
      exact ⟨z, by simpa [S] using hz.symm ▸ hy.1, hz⟩
  let htwo := Finset.card_eq_two.mp hS_card
  refine ⟨(htwo.choose, htwo.choose_spec.choose), htwo.choose_spec.choose_spec.1, fun z ↦ ?_⟩
  have hz : z ∈ {htwo.choose, htwo.choose_spec.choose} ↔ z ∈ S :=
    (congrArg (z ∈ ·) htwo.choose_spec.choose_spec.2.symm).to_iff
  simpa [S, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] using hz

private lemma not_adj_of_smooth_pair {n k : ℕ} (T : TreeFeynmanGraph (n + 1) (k + 1))
    {u₀ : Fin (k + 1)} {a b : Fin n ⊕ Fin k} (hab : a ≠ b)
    (ha : T.1.Adj (.inr u₀) (smoothMap₀ n k u₀ a))
    (hb : T.1.Adj (.inr u₀) (smoothMap₀ n k u₀ b)) :
    ¬ T.1.Adj (smoothMap₀ n k u₀ a) (smoothMap₀ n k u₀ b) := by
  intro hadj
  let p : T.1.Walk (smoothMap₀ n k u₀ a) (smoothMap₀ n k u₀ b) := .cons ha.symm (.cons hb .nil)
  have hp : p.IsPath := Walk.IsPath.mk' (by
    simp [p, smoothMap₀_ne_inr, (smoothMap₀_ne_inr n k u₀ b).symm,
      (smoothMap₀_injective n k u₀).ne hab])
  have heq : p = hadj.toWalk := Subtype.ext_iff.mp <|
    T.isTree.isAcyclic.subsingleton_path _ _ |>.elim ⟨p, hp⟩ ⟨_, hadj.isPath_toWalk⟩
  have := congrArg Walk.length heq; simp [p] at this

private lemma comap_reachable_of_walk {n k : ℕ} (T : TreeFeynmanGraph (n + 1) (k + 1))
    (u₀ : Fin (k + 1)) {v w : Fin (n + 1) ⊕ Fin (k + 1)}
    (q : T.1.Walk v w) (h1 : .inl (Fin.last n) ∉ q.support) (h2 : .inr u₀ ∉ q.support) :
    ∀ x' y' : Fin n ⊕ Fin k, smoothMap₀ n k u₀ x' = v → smoothMap₀ n k u₀ y' = w →
      (T.1.comap (smoothMap₀ n k u₀)).Reachable x' y' := by
  induction q with
  | nil => intro x' y' hx hy; rw [smoothMap₀_injective n k u₀ (hx.trans hy.symm)]
  | @cons u m w hadj tail ih =>
    intro x' y' hx hy
    have hm1 : .inl (Fin.last n) ∉ tail.support := fun h ↦ h1 (List.mem_cons_of_mem _ h)
    have hm2 : .inr u₀ ∉ tail.support := fun h ↦ h2 (List.mem_cons_of_mem _ h)
    obtain ⟨m', hm'⟩ := exists_smoothMap₀_eq
      (fun h ↦ hm1 (h ▸ tail.start_mem_support)) (fun h ↦ hm2 (h ▸ tail.start_mem_support))
    exact (show (T.1.comap (smoothMap₀ n k u₀)).Adj x' m' by
      rw [SimpleGraph.comap_adj, hx, hm']; exact hadj).reachable.trans
      (ih hm1 hm2 m' y' hm' hy)

private lemma not_last_mem_support_of_isPath {n k : ℕ} (T : TreeFeynmanGraph (n + 1) (k + 1))
    {x' y' : Fin n ⊕ Fin k}
    {p : T.1.Walk (smoothMap₀ n k (T.leafAnchor (Nat.succ_pos k) (Fin.last n)) x')
      (smoothMap₀ n k (T.leafAnchor (Nat.succ_pos k) (Fin.last n)) y')} (hp : p.IsPath) :
    .inl (Fin.last n) ∉ p.support := by
  intro hmem; obtain ⟨q₁, q₂, _, _, happ⟩ := hp.mem_support_iff_exists_append.mp hmem
  have h1 : ¬ q₁.Nil := Walk.not_nil_of_ne (smoothMap₀_ne_last n k _ x')
  have h2 : ¬ q₂.Nil := Walk.not_nil_of_ne (smoothMap₀_ne_last n k _ y').symm
  have hpen := eq_inr_leafAnchor_of_adj T (Nat.succ_pos k) (q₁.adj_penultimate h1).symm
  have hsnd := eq_inr_leafAnchor_of_adj T (Nat.succ_pos k) (q₂.adj_snd h2)
  have hnodup := hp.support_nodup; rw [happ, Walk.support_append] at hnodup
  exact List.disjoint_of_nodup_append hnodup
    (hpen ▸ q₁.getVert_mem_support (q₁.length - 1)) (hsnd ▸ q₂.snd_mem_tail_support h2)

private lemma reachable_pair_of_path_from_anchor {n k : ℕ}
    (T : TreeFeynmanGraph (n + 1) (k + 1)) {u₀ : Fin (k + 1)} {a b y' : Fin n ⊕ Fin k}
    (hmem_iff : ∀ z, z ∈ s(a, b) ↔ T.1.Adj (.inr u₀) (smoothMap₀ n k u₀ z))
    {w : Fin (n + 1) ⊕ Fin (k + 1)} (hw : w = smoothMap₀ n k u₀ y')
    (q : T.1.Walk (.inr u₀) w) (hq : q.IsPath) (hl : .inl (Fin.last n) ∉ q.support) :
    (T.1.comap (smoothMap₀ n k u₀)).Reachable a y' ∨
      (T.1.comap (smoothMap₀ n k u₀)).Reachable b y' := by
  cases q with
  | nil => exact absurd hw (smoothMap₀_ne_inr n k u₀ y').symm
  | @cons _ v _ hadj tail =>
    have hpath := (Walk.cons_isPath_iff hadj tail).mp hq
    have hl' : .inl (Fin.last n) ∉ tail.support := fun h ↦ hl (List.mem_cons_of_mem _ h)
    obtain ⟨z, hz⟩ := exists_smoothMap₀_eq
      (fun h ↦ hl' (h ▸ tail.start_mem_support)) (fun h ↦ hpath.2 (h ▸ tail.start_mem_support))
    have hr := comap_reachable_of_walk T u₀ tail hl' hpath.2 z y' hz hw.symm
    rcases Sym2.mem_iff.mp ((hmem_iff z).mpr (hz.symm ▸ hadj)) with rfl | rfl <;>
      [exact Or.inl hr; exact Or.inr hr]

private noncomputable def contractLastLeaf {n k : ℕ} (T : TreeFeynmanGraph (n + 1) (k + 1))
    (hdeg : (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard = 3) :
    Σ T' : TreeFeynmanGraph n k,
      {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T'.1.edgeSet} × Fin (k + 1) := by
  classical
  let u₀ := T.leafAnchor (Nat.succ_pos k) (Fin.last n)
  let sp := smoothPair T hdeg; let a := sp.1.1; let b := sp.1.2
  have hab : a ≠ b := sp.2.1; have hmem_iff := sp.2.2
  let G₀ : SimpleGraph (Fin n ⊕ Fin k) := T.1.comap (smoothMap₀ n k u₀)
  let G' : SimpleGraph (Fin n ⊕ Fin k) := G₀ ⊔ SimpleGraph.edge a b
  have hnot_ab : ¬ G₀.Adj a b := not_adj_of_smooth_pair T hab
    ((hmem_iff a).mp (Sym2.mem_mk_left a b)) ((hmem_iff b).mp (Sym2.mem_mk_right a b))
  have hconn : G'.Connected := by
    have : Nonempty (Fin n ⊕ Fin k) := ⟨a⟩
    refine SimpleGraph.Connected.mk fun x' y' ↦ ?_
    obtain ⟨p, hp⟩ :=
      T.isTree.connected.exists_isPath (smoothMap₀ n k u₀ x') (smoothMap₀ n k u₀ y')
    have hnl := not_last_mem_support_of_isPath T hp
    by_cases hu₀ : .inr u₀ ∈ p.support
    · obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := hp.mem_support_iff_exists_append.mp hu₀
      have h1 := reachable_pair_of_path_from_anchor T hmem_iff rfl p₁.reverse hp₁.reverse
        fun h ↦ hnl <| happ ▸ Walk.support_subset_support_append_left _ _
          (by simpa [Walk.support_reverse] using h)
      have h2 := reachable_pair_of_path_from_anchor T hmem_iff rfl p₂ hp₂
        fun h ↦ hnl <| happ ▸ Walk.support_subset_support_append_right _ _ h
      have hab' : G'.Adj a b :=
        Or.inr ((SimpleGraph.edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (h1.symm.mono le_sup_left).trans (h2.mono le_sup_left)
      · exact (h1.symm.mono le_sup_left).trans (hab'.reachable.trans (h2.mono le_sup_left))
      · exact (h1.symm.mono le_sup_left).trans (hab'.symm.reachable.trans (h2.mono le_sup_left))
      · exact (h1.symm.mono le_sup_left).trans (h2.mono le_sup_left)
    · exact (comap_reachable_of_walk T u₀ p hnl hu₀ x' y' rfl rfl).mono le_sup_left
  have hnc_eq : ∀ z : Fin n ⊕ Fin k,
      (G'.neighborSet z).ncard = (T.1.neighborSet (smoothMap₀ n k u₀ z)).ncard := fun z ↦ by
    have hG0_img : smoothMap₀ n k u₀ '' G₀.neighborSet z =
        T.1.neighborSet (smoothMap₀ n k u₀ z) \ {.inr u₀} := by
      ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, G₀, SimpleGraph.comap_adj,
        Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨hvw ▸ hv, hvw ▸ smoothMap₀_ne_inr n k u₀ v⟩, fun ⟨hw, hwu⟩ ↦ ?_⟩
      obtain ⟨v, hv⟩ := exists_smoothMap₀_eq (fun h ↦ by
        rw [h] at hw; exact smoothMap₀_ne_inr n k u₀ z
          (eq_inr_leafAnchor_of_adj T (Nat.succ_pos k) hw.symm)) hwu
      exact ⟨v, hv.symm ▸ hw, hv⟩
    have hG0_nc : (G₀.neighborSet z).ncard =
        if z ∈ s(a, b) then (T.1.neighborSet (smoothMap₀ n k u₀ z)).ncard - 1
        else (T.1.neighborSet (smoothMap₀ n k u₀ z)).ncard := by
      rw [← Set.ncard_image_of_injective _ (smoothMap₀_injective n k u₀), hG0_img]
      split_ifs with hzab
      · have hmem : .inr u₀ ∈ T.1.neighborSet (smoothMap₀ n k u₀ z) :=
          (SimpleGraph.mem_neighborSet _ _ _).mpr ((hmem_iff z).mp hzab).symm
        have := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _); omega
      · have hnot : .inr u₀ ∉ T.1.neighborSet (smoothMap₀ n k u₀ z) := fun h ↦
          hzab ((hmem_iff z).mpr ((SimpleGraph.mem_neighborSet _ _ _).mp h).symm)
        rw [Set.sdiff_singleton_eq_self hnot]
    have hpair : ∀ x y : Fin n ⊕ Fin k, x ≠ y → ¬ G₀.Adj x y → G' = G₀ ⊔ SimpleGraph.edge x y →
        (G'.neighborSet x).ncard = (G₀.neighborSet x).ncard + 1 := fun x y hxy hnot hG' ↦ by
      have hns : G'.neighborSet x = insert y (G₀.neighborSet x) := by
        ext w; rw [hG']
        simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
          Set.mem_insert_iff]
        refine ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦ Or.inl ?_,
          fun h ↦ h.elim (fun hw ↦ Or.inr (by simp [hw, hxy])) Or.inl⟩
        rcases h1 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact absurd rfl hxy]
      rw [hns, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    have hedge_symm : SimpleGraph.edge a b = SimpleGraph.edge b a := by
      ext u v; simp only [SimpleGraph.edge_adj]; tauto
    by_cases hzab : z ∈ s(a, b)
    · have hpos : 0 < (T.1.neighborSet (smoothMap₀ n k u₀ z)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, ((hmem_iff z).mp hzab).symm⟩
      rcases Sym2.mem_iff.mp hzab with rfl | rfl
      · rw [hpair a b hab hnot_ab rfl, hG0_nc, ite_eq_left_iff.mpr fun h ↦ absurd hzab h]; omega
      · rw [hpair b a hab.symm (fun h ↦ hnot_ab h.symm) (by simp only [G', hedge_symm]),
          hG0_nc, ite_eq_left_iff.mpr fun h ↦ absurd hzab h]; omega
    · have hns : G'.neighborSet z = G₀.neighborSet z := by
        ext w; simp only [SimpleGraph.mem_neighborSet, G', SimpleGraph.sup_adj,
          SimpleGraph.edge_adj, show z ≠ a from fun h ↦ hzab (by simp [h]),
          show z ≠ b from fun h ↦ hzab (by simp [h]), false_and, or_self, or_false]
      rw [hns, hG0_nc, ite_eq_right_iff.mpr fun h ↦ absurd h hzab]
  have h2le : 2 ≤ n + k := by
    have hsub := Finset.card_le_univ ({a, b} : Finset (Fin n ⊕ Fin k))
    rwa [Finset.card_pair hab, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hsub
  have hcard_G' : G'.edgeSet.ncard = n + k - 1 := by
    have hhandT := T.1.sum_degrees_eq_twice_card_edges
    have hhandG' := G'.sum_degrees_eq_twice_card_edges
    have heq := Fintype.sum_equiv (insertVertEquiv n k u₀) (fun w ↦ (T.1.neighborSet w).ncard)
      (fun y ↦ (T.1.neighborSet ((insertVertEquiv n k u₀).symm y)).ncard)
      fun w ↦ by rw [Equiv.symm_apply_apply]
    conv_rhs at heq => rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [insertVertEquiv_symm_inl, insertVertEquiv_symm_zero,
      insertVertEquiv_symm_one] at heq
    have hd1 : (T.1.neighborSet (.inl (Fin.last n))).ncard = 1 := by
      rw [SimpleGraph.ncard_neighborSet]; exact T.degree_inl _
    have hTe := T.card_edgeFinset
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hTe
    rw [Finset.sum_congr rfl (fun w _ ↦ (SimpleGraph.ncard_neighborSet T.1 w).symm), heq, hd1,
      hdeg, ← Finset.sum_congr rfl (fun z _ ↦ hnc_eq z),
      ← Finset.sum_congr rfl (fun z _ ↦ (SimpleGraph.ncard_neighborSet G' z).symm), hhandG',
      ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
      ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, hTe] at hhandT; omega
  have htree : G'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, hcard_G',
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact ⟨hconn, by omega⟩
  let T' : TreeFeynmanGraph n k := ⟨G', by
    rw [isSeriesReduced_def]; refine ⟨htree, fun i ↦ ?_, fun v ↦ ?_⟩
    · rw [hnc_eq (.inl i), SimpleGraph.ncard_neighborSet]; exact T.degree_inl _
    · rw [hnc_eq (.inr v), SimpleGraph.ncard_neighborSet]; exact T.three_le_degree_inr _⟩
  exact ⟨T', ⟨s(a, b), Or.inr ((SimpleGraph.edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)⟩, u₀⟩

private def rawSubdivideGraph {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    SimpleGraph (V ⊕ Fin 2) where
  Adj
    | .inl x, .inl y => G.Adj x y ∧ s(x, y) ≠ e
    | .inl x, .inr 1 => x ∈ e | .inr 1, .inl x => x ∈ e
    | .inr 0, .inr 1 => True | .inr 1, .inr 0 => True | _, _ => False
  symm := ⟨by
    rintro (x | r) (y | s) h
    · exact ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
    · fin_cases s <;> exact h
    · fin_cases r <;> exact h
    · fin_cases r <;> fin_cases s <;> exact h⟩
  loopless := ⟨by
    rintro (x | r) h
    · exact G.loopless.irrefl x h.1
    · fin_cases r <;> exact h⟩

private lemma rawSubdivideGraph_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (rawSubdivideGraph G e).Connected := by
  induction e using Sym2.ind with | _ a b =>
  have hinl : ∀ x y : V, (rawSubdivideGraph G s(a, b)).Reachable (.inl x) (.inl y) := fun x y ↦ by
    obtain ⟨p⟩ := hG x y
    induction p with
    | nil => exact .refl _
    | @cons u v w huv _ ih =>
      refine (?_ : (rawSubdivideGraph G s(a, b)).Reachable (.inl u) (.inl v)).trans ih
      by_cases hsuv : s(u, v) = s(a, b)
      · exact (Adj.reachable (show (rawSubdivideGraph G s(a, b)).Adj (.inl u) (.inr 1) from
          hsuv ▸ Sym2.mem_mk_left u v)).trans (Adj.reachable
            (show (rawSubdivideGraph G s(a, b)).Adj (.inr 1) (.inl v) from
              hsuv ▸ Sym2.mem_mk_right u v))
      · exact Adj.reachable ⟨huv, hsuv⟩
  have : Nonempty (V ⊕ Fin 2) := ⟨.inr 0⟩
  refine SimpleGraph.Connected.mk fun p q ↦ ?_
  have hto : ∀ z : V ⊕ Fin 2, (rawSubdivideGraph G s(a, b)).Reachable z (.inr 1) := by
    rintro (x | r)
    · exact (hinl x a).trans (Adj.reachable (Sym2.mem_mk_left a b))
    · fin_cases r <;> [exact Adj.reachable trivial; exact .refl _]
  exact (hto p).trans (hto q).symm

private lemma rawSubdivideGraph_ncard_neighborSet_zero {V : Type*} {G : SimpleGraph V}
    (e : Sym2 V) : ((rawSubdivideGraph G e).neighborSet (.inr 0)).ncard = 1 := by
  have hs : (rawSubdivideGraph G e).neighborSet (.inr 0) = {.inr 1} := by
    ext w; rcases w with z | s
    · simp [rawSubdivideGraph]
    · fin_cases s <;> simp [rawSubdivideGraph]
  rw [hs, Set.ncard_singleton]

private lemma rawSubdivideGraph_ncard_neighborSet_one {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ((rawSubdivideGraph G e).neighborSet (.inr 1)).ncard = 3 := by
  induction e using Sym2.ind with | _ a b =>
  have hs : (rawSubdivideGraph G s(a, b)).neighborSet (.inr 1) = {.inr 0, .inl a, .inl b} := by
    ext w; rcases w with z | s <;>
      [simp [rawSubdivideGraph, Sym2.mem_iff]; fin_cases s <;> simp [rawSubdivideGraph]]
  rw [hs, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_pair (Sum.inl_injective.ne (G.ne_of_adj he))]

private lemma rawSubdivideGraph_ncard_neighborSet_inl {V : Type*} [Finite V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) (x : V) :
    ((rawSubdivideGraph G e).neighborSet (.inl x)).ncard = (G.neighborSet x).ncard := by
  induction e using Sym2.ind with | _ a b =>
  have hleft : ∀ a' b' : V, G.Adj a' b' →
      ((rawSubdivideGraph G s(a', b')).neighborSet (.inl a')).ncard =
        (G.neighborSet a').ncard := fun a' b' h ↦ by
    have hns : (rawSubdivideGraph G s(a', b')).neighborSet (.inl a') =
        insert (.inr 1) (Sum.inl '' (G.neighborSet a' \ {b'})) := by
      ext w; rcases w with y | r
      · simp [SimpleGraph.mem_neighborSet, rawSubdivideGraph, G.ne_of_adj h, eq_comm]
      · fin_cases r <;> simp [SimpleGraph.mem_neighborSet, rawSubdivideGraph]
    have := Set.ncard_sdiff_singleton_add_one
      ((SimpleGraph.mem_neighborSet G a' b').mpr h) (Set.toFinite _)
    rw [hns, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective]; omega
  by_cases hxa : x = a
  · subst hxa; exact hleft x b he
  · by_cases hxb : x = b
    · subst hxb; rw [Sym2.eq_swap]; exact hleft x a he.symm
    · have hns : (rawSubdivideGraph G s(a, b)).neighborSet (.inl x) =
          Sum.inl '' G.neighborSet x := by
        ext w; rcases w with y | r <;>
          [simp [SimpleGraph.mem_neighborSet, rawSubdivideGraph, hxa, hxb];
           (fin_cases r <;> simp [SimpleGraph.mem_neighborSet, rawSubdivideGraph, hxa, hxb])]
      rw [hns, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma rawSubdivideGraph_ncard_edgeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (rawSubdivideGraph G e).edgeSet.ncard = G.edgeSet.ncard + 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hhand := (rawSubdivideGraph G e).sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (fun v _ ↦ (SimpleGraph.ncard_neighborSet _ v).symm),
    Fintype.sum_sum_type, Fin.sum_univ_two,
    Finset.sum_congr rfl (fun x _ ↦ rawSubdivideGraph_ncard_neighborSet_inl he x),
    rawSubdivideGraph_ncard_neighborSet_zero e, rawSubdivideGraph_ncard_neighborSet_one he,
    ← Finset.sum_congr rfl (fun x _ ↦ (SimpleGraph.ncard_neighborSet G x).symm),
    G.sum_degrees_eq_twice_card_edges] at hhand
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega

private noncomputable def subdivideLastLeaf {n k : ℕ} (T' : TreeFeynmanGraph n k)
    (e : {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T'.1.edgeSet}) (u₀ : Fin (k + 1)) :
    TreeFeynmanGraph (n + 1) (k + 1) :=
  let ψ := insertVertEquiv n k u₀; let Graw := rawSubdivideGraph T'.1 e.1
  ⟨Graw.comap ψ, by
    classical
    let hiso := SimpleGraph.Iso.comap ψ Graw
    have htree : Graw.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq,
        rawSubdivideGraph_ncard_edgeSet e.2, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        T'.card_edgeFinset, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact ⟨rawSubdivideGraph_connected T'.isTree.connected e.2, by have := T'.one_le_add; omega⟩
    rw [isSeriesReduced_def]; refine ⟨hiso.isTree_iff.mpr htree, fun i ↦ ?_, fun u ↦ ?_⟩
    · rw [ncard_neighborSet_iso' hiso (.inl i)]
      rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · rw [show hiso (.inl (Fin.last n)) = .inr 0 from insertVertEquiv_last n k u₀]
        exact rawSubdivideGraph_ncard_neighborSet_zero e.1
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi); rw [Fin.succAbove_last] at hj
        rw [show hiso (.inl i) = .inl (.inl j) by
          change ψ (.inl i) = _; rw [← hj]; exact insertVertEquiv_smoothMap₀ n k u₀ (.inl j),
          rawSubdivideGraph_ncard_neighborSet_inl e.2 (.inl j),
          SimpleGraph.ncard_neighborSet, T'.degree_inl]
    · rw [ncard_neighborSet_iso' hiso (.inr u)]
      by_cases hu : u = u₀
      · subst hu; rw [show hiso (.inr u) = .inr 1 from insertVertEquiv_inr n k u,
          rawSubdivideGraph_ncard_neighborSet_one e.2]
      · obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hu
        rw [show hiso (.inr u) = .inl (.inr v) by
          change ψ (.inr u) = _; rw [← hv]; exact insertVertEquiv_smoothMap₀ n k u₀ (.inr v),
          rawSubdivideGraph_ncard_neighborSet_inl e.2 (.inr v), SimpleGraph.ncard_neighborSet]
        exact T'.three_le_degree_inr v⟩

private lemma subdivideLastLeaf_leafAnchor {n k : ℕ} (T' : TreeFeynmanGraph n k)
    (e : {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T'.1.edgeSet}) (u₀ : Fin (k + 1)) :
    (subdivideLastLeaf T' e u₀).leafAnchor (Nat.succ_pos k) (Fin.last n) = u₀ := by
  refine Sum.inr.inj ((subdivideLastLeaf T' e u₀).eq_leafAnchor_of_adj (Nat.succ_pos k) ?_).symm
  change (rawSubdivideGraph T'.1 e.1).Adj
    (insertVertEquiv n k u₀ (.inl (Fin.last n))) (insertVertEquiv n k u₀ (.inr u₀))
  rw [insertVertEquiv_last, insertVertEquiv_inr]; trivial

private lemma subdivideLastLeaf_ncard_eq_three {n k : ℕ} (T' : TreeFeynmanGraph n k)
    (e : {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T'.1.edgeSet}) (u₀ : Fin (k + 1)) :
    ((subdivideLastLeaf T' e u₀).1.neighborSet
      (.inr ((subdivideLastLeaf T' e u₀).leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard =
      3 := by
  rw [subdivideLastLeaf_leafAnchor]
  let hiso := SimpleGraph.Iso.comap (insertVertEquiv n k u₀) (rawSubdivideGraph T'.1 e.1)
  rw [show (subdivideLastLeaf T' e u₀).1 =
      (rawSubdivideGraph T'.1 e.1).comap (insertVertEquiv n k u₀) from rfl,
    ncard_neighborSet_iso' hiso (.inr u₀),
    show hiso (.inr u₀) = .inr 1 from insertVertEquiv_inr n k u₀]
  exact rawSubdivideGraph_ncard_neighborSet_one e.2

private lemma sigma_edge_ext {n k : ℕ} {T₁ T₂ : TreeFeynmanGraph n k} (hT : T₁ = T₂)
    {e₁ : {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T₁.1.edgeSet}}
    {e₂ : {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T₂.1.edgeSet}} (he : e₁.1 = e₂.1)
    {u₁ u₂ : Fin (k + 1)} (hu : u₁ = u₂) :
    (⟨T₁, (e₁, u₁)⟩ : Σ T' : TreeFeynmanGraph n k,
      {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T'.1.edgeSet} × Fin (k + 1)) = ⟨T₂, (e₂, u₂)⟩ := by
  subst hT; subst hu; congr 2; exact Subtype.ext he

private noncomputable def wardCaseBEquiv (n k : ℕ) :
    {T : TreeFeynmanGraph (n + 1) (k + 1) //
      (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard = 3} ≃
      Σ T' : TreeFeynmanGraph n k,
        {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T'.1.edgeSet} × Fin (k + 1) where
  toFun T := contractLastLeaf T.1 T.2
  invFun p :=
    ⟨subdivideLastLeaf p.1 p.2.1 p.2.2, subdivideLastLeaf_ncard_eq_three p.1 p.2.1 p.2.2⟩
  left_inv T := by
    classical
    apply Subtype.ext; ext x y
    let u₀ := T.1.leafAnchor (Nat.succ_pos k) (Fin.last n); let ψ := insertVertEquiv n k u₀
    let sp := smoothPair T.1 T.2; let a := sp.1.1; let b := sp.1.2; have hmem_iff := sp.2.2
    have hnot_ab := not_adj_of_smooth_pair T.1 sp.2.1
      ((hmem_iff a).mp (Sym2.mem_mk_left a b)) ((hmem_iff b).mp (Sym2.mem_mk_right a b))
    have hnot_last : ∀ z : Fin n ⊕ Fin k, ¬ T.1.1.Adj (smoothMap₀ n k u₀ z) (.inl (Fin.last n)) :=
      fun z h ↦ smoothMap₀_ne_inr n k u₀ z (eq_inr_leafAnchor_of_adj T.1 (Nat.succ_pos k) h.symm)
    rw [← ψ.symm_apply_apply x, ← ψ.symm_apply_apply y]
    change (rawSubdivideGraph _ s(a, b)).Adj (ψ (ψ.symm (ψ x))) (ψ (ψ.symm (ψ y))) ↔
      T.1.1.Adj (ψ.symm (ψ x)) (ψ.symm (ψ y))
    simp only [Equiv.apply_symm_apply]
    rcases ψ x with x' | r <;> rcases ψ y with y' | s
    · simp only [rawSubdivideGraph, ne_eq, ψ, insertVertEquiv_symm_inl]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨Or.inl h, fun hs ↦ ?_⟩⟩
      · rcases h with ⟨h1 | h2, hne⟩
        · exact h1
        · rw [SimpleGraph.edge_adj] at h2
          rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hne
          · exact absurd (Sym2.eq_swap : s(b, a) = s(a, b)) hne
      · rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [rw [hx, hy] at h; rw [hx, hy] at h]
        · exact hnot_ab h
        · exact hnot_ab h.symm
    · fin_cases s
      · simp only [ψ, insertVertEquiv_symm_inl]
        change False ↔ T.1.1.Adj (smoothMap₀ n k u₀ x') (.inl (Fin.last n)); simp [hnot_last x']
      · simp only [ψ, insertVertEquiv_symm_inl]
        change x' ∈ s(a, b) ↔ T.1.1.Adj (smoothMap₀ n k u₀ x') (.inr u₀)
        rw [SimpleGraph.adj_comm]; exact hmem_iff x'
    · fin_cases r
      · simp only [ψ, insertVertEquiv_symm_inl]
        change False ↔ T.1.1.Adj (.inl (Fin.last n)) (smoothMap₀ n k u₀ y')
        rw [SimpleGraph.adj_comm]; simp [hnot_last y']
      · simp only [ψ, insertVertEquiv_symm_inl]
        change y' ∈ s(a, b) ↔ T.1.1.Adj (.inr u₀) (smoothMap₀ n k u₀ y'); exact hmem_iff y'
    · fin_cases r <;> fin_cases s
      · simp [rawSubdivideGraph]
      · exact iff_of_true trivial (T.1.adj_inl_leafAnchor (Nat.succ_pos k) (Fin.last n))
      · exact iff_of_true trivial (T.1.adj_inl_leafAnchor (Nat.succ_pos k) (Fin.last n)).symm
      · simp [rawSubdivideGraph]
  right_inv p := by
    classical
    rcases p with ⟨T', ⟨e, he⟩, u₀⟩; let T := subdivideLastLeaf T' ⟨e, he⟩ u₀
    have hanc : T.leafAnchor (Nat.succ_pos k) (Fin.last n) = u₀ :=
      subdivideLastLeaf_leafAnchor T' ⟨e, he⟩ u₀
    let sp := smoothPair T (subdivideLastLeaf_ncard_eq_three T' ⟨e, he⟩ u₀)
    let a := sp.1.1; let b := sp.1.2
    have hmem_e : ∀ z : Fin n ⊕ Fin k, z ∈ s(a, b) ↔ z ∈ e := fun z ↦ by
      have hadj : T.1.Adj (.inr u₀) (smoothMap₀ n k u₀ z) ↔ z ∈ e := by
        change (rawSubdivideGraph T'.1 e).Adj (insertVertEquiv n k u₀ (.inr u₀))
          (insertVertEquiv n k u₀ (smoothMap₀ n k u₀ z)) ↔ z ∈ e
        rw [insertVertEquiv_inr, insertVertEquiv_smoothMap₀]; rfl
      have hsp := sp.2.2 z; change z ∈ s(a, b) ↔ _ at hsp; rwa [hsp, hanc]
    have he_eq : s(a, b) = e := edge_eq_of_mem_iff
      (mt Sym2.mk_isDiag_iff.mp sp.2.1) (T'.1.not_isDiag_of_mem_edgeSet he) hmem_e
    have hab_adj : T'.1.Adj a b := by simpa [← he_eq] using he
    have hG_eq : (T.1.comap (smoothMap₀ n k (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))) ⊔
        SimpleGraph.edge a b = T'.1 := by
      ext x' y'
      have hcom : (T.1.comap (smoothMap₀ n k u₀)).Adj x' y' ↔ T'.1.Adj x' y' ∧ s(x', y') ≠ e := by
        change (rawSubdivideGraph T'.1 e).Adj (insertVertEquiv n k u₀ (smoothMap₀ n k u₀ x'))
          (insertVertEquiv n k u₀ (smoothMap₀ n k u₀ y')) ↔ _
        rw [insertVertEquiv_smoothMap₀, insertVertEquiv_smoothMap₀]; rfl
      rw [hanc, SimpleGraph.sup_adj, hcom, SimpleGraph.edge_adj, ← he_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨h1, _⟩ | ⟨hxy, _⟩
        · exact h1
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab_adj; exact hab_adj.symm]
      · by_cases hs : s(x', y') = s(a, b)
        · exact Or.inr ⟨Sym2.eq_iff.mp hs, fun h ↦ by
            subst h; exact sp.2.1 (Sym2.mk_isDiag_iff.mp (by rw [← hs]; simp))⟩
        · exact Or.inl ⟨h, hs⟩
    exact sigma_edge_ext (Subtype.ext hG_eq) he_eq hanc

private noncomputable def wardPartitionEquiv (n k : ℕ) :
    TreeFeynmanGraph (n + 1) (k + 1) ≃
      TreeFeynmanGraph n (k + 1) × Fin (k + 1) ⊕
        Σ T' : TreeFeynmanGraph n k,
          {e : Sym2 (Fin n ⊕ Fin k) // e ∈ T'.1.edgeSet} × Fin (k + 1) := by
  classical
  let P : TreeFeynmanGraph (n + 1) (k + 1) → Prop := fun T ↦
    4 ≤ (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard
  let eNeg : {T // ¬ P T} ≃
      {T : TreeFeynmanGraph (n + 1) (k + 1) //
        (T.1.neighborSet (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard = 3} :=
    { toFun := fun ⟨T, h⟩ ↦ ⟨T, by
        have h3 : 3 ≤ (T.1.neighborSet
            (.inr (T.leafAnchor (Nat.succ_pos k) (Fin.last n)))).ncard := by
          rw [SimpleGraph.ncard_neighborSet]; exact T.three_le_degree_inr _
        dsimp only [P] at h; omega⟩
      invFun := fun ⟨T, h⟩ ↦ ⟨T, by dsimp only [P]; omega⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (Equiv.sumCompl P).symm.trans
    (Equiv.sumCongr (wardCaseAEquiv n k) (eNeg.trans (wardCaseBEquiv n k)))

/-- Exact number of internal-labeled tree Feynman diagrams (`counting.tex:567-569`,
Ward recurrence): for `3 ≤ n` and `1 ≤ k`, `|TreeFeynmanGraph n k| = k! * W(n - 2, k)`. -/
theorem card_treeFeynmanGraph_eq (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (TreeFeynmanGraph n k) = k.factorial * Nat.wardNumber (n - 2) k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rw [card_treeFeynmanGraph_three_one, Nat.factorial_one, one_mul,
        show (3 - 2 : ℕ) = 1 from rfl, Nat.wardNumber_one_one]
    · rw [card_treeFeynmanGraph_three_of_two_le hk2,
        Nat.wardNumber_eq_zero_of_lt (by omega : 3 - 2 < k), mul_zero]
  | succ n hn ih =>
    classical
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Fintype.card_congr (wardPartitionEquiv n k'), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_sigma, Fintype.card_fin]
    have hA : Fintype.card (TreeFeynmanGraph n (k' + 1)) * (k' + 1) =
        (k' + 1).factorial * ((k' + 1) * Nat.wardNumber (n - 2) (k' + 1)) := by
      rw [ih (k' + 1) (Nat.succ_pos k')]; ring
    have hEdge : ∀ T' : TreeFeynmanGraph n k',
        Fintype.card ({e : Sym2 (Fin n ⊕ Fin k') // e ∈ T'.1.edgeSet} × Fin (k' + 1)) =
          (n + k' - 1) * (k' + 1) := fun T' ↦ by
      rw [Fintype.card_prod, Fintype.card_fin,
        show Fintype.card {e : Sym2 (Fin n ⊕ Fin k') // e ∈ T'.1.edgeSet} =
          T'.1.edgeFinset.card from by
            simpa [SimpleGraph.coe_edgeFinset] using Fintype.card_coe T'.1.edgeFinset,
        T'.card_edgeFinset]
    simp_rw [hEdge, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hB : Fintype.card (TreeFeynmanGraph n k') * ((n + k' - 1) * (k' + 1)) =
        (k' + 1).factorial * ((n - 2 + k' + 1) * Nat.wardNumber (n - 2) k') := by
      rcases eq_or_ne k' 0 with rfl | hk'0
      · have := isEmpty_treeFeynmanGraph_zero_right hn
        rw [Fintype.card_eq_zero, zero_mul, show n - 2 = (n - 3) + 1 by omega,
          Nat.wardNumber_succ_zero, mul_zero, mul_zero]
      · rw [ih k' (Nat.pos_of_ne_zero hk'0), Nat.factorial_succ,
          show n - 2 + k' + 1 = n + k' - 1 by omega]; ring
    rw [hA, hB, ← mul_add, ← Nat.wardNumber_succ_succ (n - 2) k',
      show n + 1 - 2 = n - 2 + 1 by omega]

/-- Exact number of leaf-labeled tree Feynman diagrams (`counting.tex:567-569`, Table 2):
for `3 ≤ n` and `1 ≤ k`, `|LeafLabeledDiagram n k| = W(n - 2, k)`. -/
theorem card_leafLabeledDiagram_eq_wardNumber (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (LeafLabeledDiagram n k) = Nat.wardNumber (n - 2) k := by
  have h := card_treeFeynmanGraph_eq n k hn hk
  rw [card_treeFeynmanGraph_eq_factorial_mul_card_leafLabeledDiagram] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) h

/-- Ward recursion directly on leaf-labeled diagrams (`counting.tex:567-569`):
for `3 ≤ n` and `1 ≤ k`,
`|LeafLabeledDiagram (n + 1) (k + 1)| = (k + 1) * |LeafLabeledDiagram n (k + 1)| +`
`(n + k - 1) * |LeafLabeledDiagram n k|`. -/
theorem card_leafLabeledDiagram_succ_succ (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (LeafLabeledDiagram (n + 1) (k + 1)) =
      (k + 1) * Fintype.card (LeafLabeledDiagram n (k + 1)) +
        (n + k - 1) * Fintype.card (LeafLabeledDiagram n k) := by
  rw [card_leafLabeledDiagram_eq_wardNumber (n + 1) (k + 1) (by omega) (Nat.succ_pos k),
    card_leafLabeledDiagram_eq_wardNumber n (k + 1) hn (Nat.succ_pos k),
    card_leafLabeledDiagram_eq_wardNumber n k hn hk,
    show n + 1 - 2 = n - 2 + 1 by omega, Nat.wardNumber_succ_succ,
    show n - 2 + k + 1 = n + k - 1 by omega]

/-- Total number of leaf-labeled `n`-point tree diagrams (`counting.tex:572-584`, OEIS A000311):
`∑ k ∈ Icc 1 (n - 2), |LeafLabeledDiagram n k| = totalWardNumber (n - 2)`. -/
theorem sum_card_leafLabeledDiagram_eq_totalWardNumber (n : ℕ) (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 2), Fintype.card (LeafLabeledDiagram n k) =
      Nat.totalWardNumber (n - 2) := by
  rw [Nat.totalWardNumber_def]
  exact Finset.sum_congr rfl fun k hk ↦
    card_leafLabeledDiagram_eq_wardNumber n k hn (Finset.mem_Icc.mp hk).1

/-- Total leaf-labeled diagram counts for `n = 3..8` (`1, 4, 26, 236, 2752, 39208`), matching
Table 1 (`counting.tex:574-584`) for `n = 3..7` (`n - 2 = 1..5`) and extending to `n = 8`
(`n - 2 = 6`). -/
theorem table1_leafLabeledDiagram_totals :
    (∑ k ∈ Finset.Icc 1 1, Fintype.card (LeafLabeledDiagram 3 k)) = 1 ∧
    (∑ k ∈ Finset.Icc 1 2, Fintype.card (LeafLabeledDiagram 4 k)) = 4 ∧
    (∑ k ∈ Finset.Icc 1 3, Fintype.card (LeafLabeledDiagram 5 k)) = 26 ∧
    (∑ k ∈ Finset.Icc 1 4, Fintype.card (LeafLabeledDiagram 6 k)) = 236 ∧
    (∑ k ∈ Finset.Icc 1 5, Fintype.card (LeafLabeledDiagram 7 k)) = 2752 ∧
    (∑ k ∈ Finset.Icc 1 6, Fintype.card (LeafLabeledDiagram 8 k)) = 39208 :=
  ⟨(sum_card_leafLabeledDiagram_eq_totalWardNumber 3 (by decide)).trans Nat.totalWardNumber_one,
   (sum_card_leafLabeledDiagram_eq_totalWardNumber 4 (by decide)).trans Nat.totalWardNumber_two,
   (sum_card_leafLabeledDiagram_eq_totalWardNumber 5 (by decide)).trans Nat.totalWardNumber_three,
   (sum_card_leafLabeledDiagram_eq_totalWardNumber 6 (by decide)).trans Nat.totalWardNumber_four,
   (sum_card_leafLabeledDiagram_eq_totalWardNumber 7 (by decide)).trans Nat.totalWardNumber_five,
   (sum_card_leafLabeledDiagram_eq_totalWardNumber 8 (by decide)).trans Nat.totalWardNumber_six⟩

/-- Selected Table 2 (`counting.tex:588-602`) Ward triangle entries for `n = 4, 5, 6`. -/
theorem table2_leafLabeledDiagram_entries :
    Fintype.card (LeafLabeledDiagram 4 2) = 3 ∧
    Fintype.card (LeafLabeledDiagram 5 2) = 10 ∧
    Fintype.card (LeafLabeledDiagram 5 3) = 15 ∧
    Fintype.card (LeafLabeledDiagram 6 2) = 25 ∧
    Fintype.card (LeafLabeledDiagram 6 3) = 105 ∧
    Fintype.card (LeafLabeledDiagram 6 4) = 105 :=
  ⟨(card_leafLabeledDiagram_eq_wardNumber 4 2 (by decide) (by decide)).trans
     Nat.wardNumber_two_two,
   (card_leafLabeledDiagram_eq_wardNumber 5 2 (by decide) (by decide)).trans
     Nat.wardNumber_three_two,
   (card_leafLabeledDiagram_eq_wardNumber 5 3 (by decide) (by decide)).trans
     Nat.wardNumber_three_three,
   (card_leafLabeledDiagram_eq_wardNumber 6 2 (by decide) (by decide)).trans
     Nat.wardNumber_four_two,
   (card_leafLabeledDiagram_eq_wardNumber 6 3 (by decide) (by decide)).trans
     Nat.wardNumber_four_three,
   (card_leafLabeledDiagram_eq_wardNumber 6 4 (by decide) (by decide)).trans
     Nat.wardNumber_four_four⟩

end WardRecursion

/-! ### 2. Homogeneous `r`-Valent Vertex Insertion Recursion (`counting.tex:638-806`) -/

section HomogeneousValence

open scoped Nat

/-- A tree Feynman diagram `T` has **homogeneous `r`-valent** internal vertices if every internal
vertex `.inr u` has degree `r`. -/
def IsHomogeneousValence (r : ℕ) {n k : ℕ} (T : TreeFeynmanGraph n k) : Prop := by
  classical exact ∀ u : Fin k, T.1.degree (.inr u) = r

/-- Defining formula for `IsHomogeneousValence` in terms of neighborhood cardinalities. -/
theorem isHomogeneousValence_def (r : ℕ) {n k : ℕ} (T : TreeFeynmanGraph n k) :
    IsHomogeneousValence r T = ∀ u : Fin k, (T.1.neighborSet (.inr u)).ncard = r := by
  classical simp only [IsHomogeneousValence, SimpleGraph.ncard_neighborSet]

/-- Characterization of `IsHomogeneousValence` for any neighborhood `Fintype` instance. -/
theorem isHomogeneousValence_iff (r : ℕ) {n k : ℕ} (T : TreeFeynmanGraph n k)
    [∀ u : Fin k, Fintype (T.1.neighborSet (.inr u))] :
    IsHomogeneousValence r T ↔ ∀ u : Fin k, T.1.degree (.inr u) = r := by
  rw [isHomogeneousValence_def]; simp_rw [SimpleGraph.ncard_neighborSet]

@[simp]
theorem isHomogeneousValence_relabelInternal (r : ℕ) {n k : ℕ} (τ : Equiv.Perm (Fin k))
    (T : TreeFeynmanGraph n k) :
    IsHomogeneousValence r (relabelInternal τ T) ↔ IsHomogeneousValence r T := by
  classical
  let hiso := SimpleGraph.Iso.comap (Equiv.sumCongr (Equiv.refl (Fin n)) τ.symm) T.1
  rw [isHomogeneousValence_def, isHomogeneousValence_def]
  exact τ.symm.forall_congr fun u ↦ by
    rw [relabelInternal_def, ncard_neighborSet_iso' hiso (.inr u)]; rfl

/-- Homogeneous `r`-valence predicate descended to `LeafLabeledDiagram n k`. -/
def IsHomogeneousValenceDiagram (r : ℕ) {n k : ℕ} (d : LeafLabeledDiagram n k) : Prop :=
  Quotient.liftOn d (IsHomogeneousValence r) fun _ _ h ↦ propext <| by
    obtain ⟨τ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    rw [smul_treeFeynmanGraph_def, isHomogeneousValence_relabelInternal]

theorem isHomogeneousValenceDiagram_def (r : ℕ) {n k : ℕ} (T : TreeFeynmanGraph n k) :
    IsHomogeneousValenceDiagram r (⟦T⟧ : LeafLabeledDiagram n k) = IsHomogeneousValence r T := by
  rfl

@[simp]
theorem isHomogeneousValenceDiagram_mk (r : ℕ) {n k : ℕ} (T : TreeFeynmanGraph n k) :
    IsHomogeneousValenceDiagram r (⟦T⟧ : LeafLabeledDiagram n k) ↔ IsHomogeneousValence r T := by
  rw [isHomogeneousValenceDiagram_def]

/-- Scoped `Fintype` instance on homogeneous `r`-valent leaf-labeled diagrams. -/
noncomputable scoped instance instFintypeHomogeneousValenceDiagram (r n k : ℕ) :
    Fintype {d : LeafLabeledDiagram n k // IsHomogeneousValenceDiagram r d} := by
  classical exact Subtype.fintype _

/-- Any nonempty homogeneous `r`-valent tree diagram satisfies `3 ≤ r`. -/
theorem three_le_of_isHomogeneousValence {r n k : ℕ} (hk : 1 ≤ k)
    {T : TreeFeynmanGraph n k} (hT : IsHomogeneousValence r T) : 3 ≤ r := by
  classical
  rw [isHomogeneousValence_iff] at hT
  have h0 := T.three_le_degree_inr ⟨0, hk⟩; rwa [hT ⟨0, hk⟩] at h0

/-- External leg count of a homogeneous `r`-valent tree (`counting.tex:638-806`):
`n = (r - 2) * k + 2`. -/
theorem card_leaves_of_isHomogeneousValence {r n k : ℕ} (hk : 1 ≤ k)
    {T : TreeFeynmanGraph n k} (hT : IsHomogeneousValence r T) : n = (r - 2) * k + 2 := by
  classical
  have hr : 3 ≤ r := three_le_of_isHomogeneousValence hk hT
  have hsum := T.sum_degree_inr hk; rw [isHomogeneousValence_iff] at hT
  have hkr : ∑ u : Fin k, T.1.degree (.inr u) = k * r := by simp [hT]
  rw [hkr] at hsum; zify [hk, show 2 ≤ r by omega] at hsum ⊢; linarith

/-- Edge count of a homogeneous `r`-valent tree (`counting.tex:638-806`):
`m = (r - 1) * k + 1`. -/
theorem card_edges_of_isHomogeneousValence {r n k : ℕ} (hk : 1 ≤ k)
    {T : TreeFeynmanGraph n k} [Fintype T.1.edgeSet] (hT : IsHomogeneousValence r T) :
    T.1.edgeFinset.card = (r - 1) * k + 1 := by
  have hr : 3 ≤ r := three_le_of_isHomogeneousValence hk hT
  rw [T.card_edgeFinset, card_leaves_of_isHomogeneousValence hk hT,
    show r - 1 = (r - 2) + 1 by omega, add_mul, one_mul]; omega

/-- Homogeneous `r`-valent vertex insertion recursion (`counting.tex:644, 648, 800, 804-806`):
inserting the `(k + 1)`-th `r`-valent vertex into a diagram with `m = (r - 1) * k + 1` edges
attaches `r - 2` new external legs across `m, m + 1, ..., m + r - 3` slots modulo `(r - 2)!`,
giving factor `((m + r - 3).choose (r - 2)) = (((r - 1) * k + r - 2).choose (r - 2))`. -/
def homogeneousInsertCount (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (((r - 1) * k + r - 2).choose (r - 2)) * homogeneousInsertCount r k

@[simp]
theorem homogeneousInsertCount_zero (r : ℕ) : homogeneousInsertCount r 0 = 1 := by
  rw [homogeneousInsertCount.eq_1]

@[simp]
theorem homogeneousInsertCount_succ (r k : ℕ) :
    homogeneousInsertCount r (k + 1) =
      (((r - 1) * k + r - 2).choose (r - 2)) * homogeneousInsertCount r k := by
  rw [homogeneousInsertCount.eq_2]

/-- Base value `homogeneousInsertCount r 1 = 1` for one `r`-valent vertex. -/
theorem homogeneousInsertCount_one (r : ℕ) : homogeneousInsertCount r 1 = 1 := by
  rw [homogeneousInsertCount_succ, homogeneousInsertCount_zero, mul_zero, zero_add,
    Nat.choose_self, mul_one]

/-- Vertex insertion recursion in terms of the edge count `m = (r - 1) * (k - 1) + 1` before
insertion (`counting.tex:644, 648, 800, 804-806`): for `3 ≤ r` and `2 ≤ k`,
`f_k = binom(m + r - 3, r - 2) * f_{k - 1}`. -/
theorem homogeneousInsertCount_step_of_two_le {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    homogeneousInsertCount r k =
      let m := (r - 1) * (k - 1) + 1
      ((m + r - 3).choose (r - 2)) * homogeneousInsertCount r (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; dsimp only
  rw [show k' + 2 - 1 = k' + 1 by omega, homogeneousInsertCount_succ,
    show (r - 1) * (k' + 1) + 1 + r - 3 = (r - 1) * (k' + 1) + r - 2 by omega]

/-- Exact factorial product identity for `homogeneousInsertCount` (`2 ≤ r`):
`f_k * ((r - 1)! ^ k * k!) = ((r - 1) * k)!`. -/
theorem homogeneousInsertCount_mul_denom (r k : ℕ) (hr : 2 ≤ r) :
    homogeneousInsertCount r k * ((r - 1).factorial ^ k * k.factorial) =
      ((r - 1) * k).factorial := by
  let s := r - 2; have hrs : r - 1 = s + 1 := by omega
  have hr2 : r = s + 2 := by omega
  rw [hrs]; induction k with
  | zero => simp
  | succ k ih =>
    have hch := Nat.choose_mul_factorial_mul_factorial
      (show s ≤ (s + 1) * k + s from Nat.le_add_left s _)
    rw [show (s + 1) * k + s - s = (s + 1) * k by omega] at hch
    have hstep : homogeneousInsertCount r (k + 1) =
        ((s + 1) * k + s).choose s * homogeneousInsertCount r k := by
      rw [homogeneousInsertCount_succ, hr2, show s + 2 - 1 = s + 1 by omega,
        show s + 2 - 2 = s by omega, show (s + 1) * k + (s + 2) - 2 = (s + 1) * k + s by omega]
    calc homogeneousInsertCount r (k + 1) * ((s + 1).factorial ^ (k + 1) * (k + 1).factorial)
        = ((s + 1) * k + s).choose s * homogeneousInsertCount r k *
            (((s + 1) * s.factorial) * (s + 1).factorial ^ k * ((k + 1) * k.factorial)) := by
            rw [hstep, pow_succ, Nat.factorial_succ k, Nat.factorial_succ s]; ring
      _ = ((s + 1) * (k + 1)) * ((((s + 1) * k + s).choose s * s.factorial) *
            (homogeneousInsertCount r k * ((s + 1).factorial ^ k * k.factorial))) := by ring
      _ = ((s + 1) * (k + 1)) * ((s + 1) * k + s).factorial := by rw [ih, hch]
      _ = ((s + 1) * (k + 1)).factorial := by
            rw [show (s + 1) * (k + 1) = ((s + 1) * k + s) + 1 by ring, Nat.factorial_succ]

/-- Closed factorial ratio formula (`2 ≤ r`):
`homogeneousInsertCount r k = ((r - 1) * k)! / ((r - 1)! ^ k * k!)`. -/
theorem homogeneousInsertCount_eq_factorial_div (r k : ℕ) (hr : 2 ≤ r) :
    homogeneousInsertCount r k =
      ((r - 1) * k).factorial / ((r - 1).factorial ^ k * k.factorial) :=
  Nat.eq_div_of_mul_eq_left
    (Nat.mul_pos (pow_pos (Nat.factorial_pos _) k) (Nat.factorial_pos k)).ne'
    (homogeneousInsertCount_mul_denom r k hr)

/-- Cubic (`r = 3`) double-factorial closed form (`counting.tex:640-645`):
`homogeneousInsertCount 3 k = (2 * k - 1)‼`. -/
theorem homogeneousInsertCount_three_eq_doubleFactorial (k : ℕ) :
    homogeneousInsertCount 3 k = (2 * k - 1)‼ := by
  cases k with
  | zero => simp
  | succ k =>
    have hmul := homogeneousInsertCount_mul_denom 3 (k + 1) (by decide)
    have hfac := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul (k + 1)] at hfac
    have hpos : 0 < 2 ^ (k + 1) * (k + 1).factorial :=
      Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)
    simp only [show 3 - 1 = 2 by decide, Nat.factorial_two,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hmul ⊢
    exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans (hfac.trans (mul_comm _ _)))

/-- Cubic (`r = 3`) diagram counts for `k = 1..5`: `1, 3, 15, 105, 945`
(`counting.tex:640-645`). -/
theorem homogeneousInsertCount_three_values :
    homogeneousInsertCount 3 1 = 1 ∧ homogeneousInsertCount 3 2 = 3 ∧
    homogeneousInsertCount 3 3 = 15 ∧ homogeneousInsertCount 3 4 = 105 ∧
    homogeneousInsertCount 3 5 = 945 := by
  simp only [homogeneousInsertCount_succ, homogeneousInsertCount_zero]
  norm_num [Nat.choose_one_right]

/-- Quartic (`r = 4`) diagram counts for `k = 1..5`: `1, 10, 280, 15400, 1401400`
(`counting.tex:646-649`). -/
theorem homogeneousInsertCount_four_values :
    homogeneousInsertCount 4 1 = 1 ∧ homogeneousInsertCount 4 2 = 10 ∧
    homogeneousInsertCount 4 3 = 280 ∧ homogeneousInsertCount 4 4 = 15400 ∧
    homogeneousInsertCount 4 5 = 1401400 := by
  simp only [homogeneousInsertCount_succ, homogeneousInsertCount_zero]
  norm_num [Nat.choose_two_right, Nat.choose_self]

/-- Single-valence specialization of the multivariate Ward polynomial
(`counting.tex:606-635, 640-649`): for `3 ≤ r`,
`W_{(r - 2) * k, k}(δ_{r - 2} x) = homogeneousInsertCount r k * x ^ k`. -/
theorem wardPoly_single_valence {R : Type*} [CommRing R] [Algebra ℚ R]
    (r k : ℕ) (hr : 3 ≤ r) (x : R) :
    Combinatorics.wardPoly ((r - 2) * k) k (fun m ↦ if m = r - 2 then x else 0) =
      (homogeneousInsertCount r k : R) * x ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let s := r - 2; have hs1 : 1 ≤ s := by omega
  have hsk : k ≤ s * k := Nat.le_mul_of_pos_left k hs1
  let S := Finset.Icc 1 (s * k - k + 1); let l₀ : ℕ → ℕ := fun i ↦ if i = s then k else 0
  have hsM : s ≤ s * k - k + 1 := by
    have hsub : s - 1 ≤ (s - 1) * k := Nat.le_mul_of_pos_right _ hk
    have hmul : (s - 1) * k + k = s * k := by zify [hs1]; ring
    omega
  have hsS : s ∈ S := Finset.mem_Icc.mpr ⟨hs1, hsM⟩
  let a : ℕ → R := fun m ↦ if m = s then x else 0
  rw [Combinatorics.wardPoly_eq_sum_piAntidiag_Icc hsk a]
  have hl₀_mem : l₀ ∈ (Finset.piAntidiag S k).filter (fun l ↦ ∑ i ∈ S, i * l i = s * k) := by
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [Finset.sum_eq_single s (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
        (fun h ↦ absurd hsS h)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · by_cases his : i = s
      · exact his ▸ hsS
      · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h his) hi
    · rw [Finset.sum_eq_single s (fun j _ hj ↦ by simp [l₀, hj]) (fun h ↦ absurd hsS h)]
      simp [l₀]
  rw [Finset.sum_eq_single l₀]
  · have hden : ∏ i ∈ S, ((l₀ i).factorial : ℚ) = (k.factorial : ℚ) := by
      rw [Finset.prod_eq_single s (fun j _ hj ↦ by simp [l₀, hj]) (fun h ↦ absurd hsS h)]
      simp [l₀]
    have hprod : ∏ i ∈ S, (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * a i) ^ l₀ i =
        algebraMap ℚ R (((r - 1).factorial : ℚ)⁻¹ ^ k) * x ^ k := by
      rw [Finset.prod_eq_single s (fun j _ hj ↦ by simp [l₀, hj]) (fun h ↦ absurd hsS h)]
      simp only [l₀, a, ↓reduceIte, mul_pow, ← map_pow, show s + 1 = r - 1 by omega]
    rw [hden, hprod, ← mul_assoc, ← map_mul]; congr 1
    have hq : (((s * k + k).factorial : ℚ) / (k.factorial : ℚ)) *
        ((r - 1).factorial : ℚ)⁻¹ ^ k = (homogeneousInsertCount r k : ℚ) := by
      have hmul : (homogeneousInsertCount r k : ℚ) *
          (((r - 1).factorial : ℚ) ^ k * (k.factorial : ℚ)) = (((r - 1) * k).factorial : ℚ) := by
        exact_mod_cast homogeneousInsertCount_mul_denom r k (by omega)
      have hsk_eq : s * k + k = (r - 1) * k := by
        rw [show r - 1 = s + 1 by omega, add_mul, one_mul]
      have hfac1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac2 : ((r - 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
      rw [hsk_eq, inv_pow, ← hmul]; field_simp
    rw [hq, map_natCast]
  · intro l hl hne; rw [Finset.mem_filter, Finset.mem_piAntidiag] at hl
    have hex : ∃ i ∈ S, i ≠ s ∧ l i ≠ 0 := by
      by_contra! hall
      have hls : l s = k := by
        rw [← hl.1.1, Finset.sum_eq_single s (fun j hj hjs ↦ hall j hj hjs)
          (fun h ↦ absurd hsS h)]
      apply hne; ext i
      by_cases his : i = s
      · simp [l₀, his, hls]
      · by_cases hiS : i ∈ S
        · simp [l₀, his, hall i hiS his]
        · have hi0 : l i = 0 := by by_contra h0; exact hiS (hl.1.2 i h0)
          simp [l₀, his, hi0]
    obtain ⟨i, hiS, his, hli⟩ := hex
    have hprod0 : ∏ j ∈ S, (algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹) * a j) ^ l j = 0 :=
      Finset.prod_eq_zero hiS (by simp [a, his, zero_pow hli])
    rw [hprod0, mul_zero]
  · exact fun h ↦ absurd hl₀_mem h

/-- Every `n`-point tree diagram with `k` internal vertices (`1 ≤ k`) and `n = k + 2` is
automatically homogeneous cubic (`r = 3`). -/
theorem isHomogeneousValence_three_of_eq_add_two {n k : ℕ} (hk : 1 ≤ k) (hn : n = k + 2)
    (T : TreeFeynmanGraph n k) : IsHomogeneousValence 3 T := by
  classical
  subst hn; rw [isHomogeneousValence_iff]
  have hsum := T.sum_degree_inr hk; rw [show k + 2 + 2 * (k - 1) = k * 3 by omega] at hsum
  have hle : ∀ u : Fin k, 3 ≤ T.1.degree (.inr u) := fun u ↦ T.three_le_degree_inr u
  intro u; by_contra hne; have hgt : 4 ≤ T.1.degree (.inr u) := by have := hle u; omega
  have hsplit := Finset.add_sum_erase Finset.univ (fun v : Fin k ↦ T.1.degree (.inr v))
    (Finset.mem_univ u)
  have hrest : (k - 1) * 3 ≤ ∑ v ∈ Finset.univ.erase u, T.1.degree (.inr v) := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ u), smul_eq_mul] using
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ.erase u) ↦ hle v
  omega

/-- Every `(k + 2)`-point tree diagram with `k` internal vertices (`1 ≤ k`) is automatically
homogeneous cubic (`r = 3`). -/
theorem isHomogeneousValence_three_of_add_two {k : ℕ} (hk : 1 ≤ k)
    (T : TreeFeynmanGraph (k + 2) k) : IsHomogeneousValence 3 T :=
  isHomogeneousValence_three_of_eq_add_two hk rfl T

/-- For all `k : ℕ`, `homogeneousInsertCount 3 k = Nat.wardNumber k k`. -/
theorem homogeneousInsertCount_three_eq_wardNumber (k : ℕ) :
    homogeneousInsertCount 3 k = Nat.wardNumber k k := by
  rw [homogeneousInsertCount_eq_factorial_div 3 k (by decide), Nat.wardNumber_self]
  simp [show 3 - 1 = 2 by decide]

/-- Leaf-labeled homogeneous cubic (`r = 3`) diagram count equals `Nat.wardNumber k k`,
`homogeneousInsertCount 3 k`, and `(2 * k - 1)‼` (`counting.tex:640-645`). -/
theorem card_homogeneous_three_leafLabeledDiagram {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card {d : LeafLabeledDiagram ((3 - 2) * k + 2) k //
        IsHomogeneousValenceDiagram 3 d} = Nat.wardNumber k k ∧
      Fintype.card {d : LeafLabeledDiagram ((3 - 2) * k + 2) k //
        IsHomogeneousValenceDiagram 3 d} = homogeneousInsertCount 3 k ∧
      Fintype.card {d : LeafLabeledDiagram ((3 - 2) * k + 2) k //
        IsHomogeneousValenceDiagram 3 d} = (2 * k - 1)‼ := by
  have hall : ∀ d : LeafLabeledDiagram ((3 - 2) * k + 2) k,
      IsHomogeneousValenceDiagram 3 d := fun d ↦ Quotient.inductionOn d fun T ↦ by
    rw [isHomogeneousValenceDiagram_mk]
    exact isHomogeneousValence_three_of_eq_add_two hk (by omega) T
  have hcard : Fintype.card {d : LeafLabeledDiagram ((3 - 2) * k + 2) k //
      IsHomogeneousValenceDiagram 3 d} = Nat.wardNumber k k := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall),
      card_leafLabeledDiagram_eq_wardNumber ((3 - 2) * k + 2) k (by omega) hk,
      show (3 - 2) * k + 2 - 2 = k by omega]
  exact ⟨hcard, hcard.trans (homogeneousInsertCount_three_eq_wardNumber k).symm,
    hcard.trans ((homogeneousInsertCount_three_eq_wardNumber k).symm.trans
      (homogeneousInsertCount_three_eq_doubleFactorial k))⟩

end HomogeneousValence

end Papers.arxiv_2510_24866
