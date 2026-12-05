module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_20896.Defs
public import Papers.arxiv_2502_20896.Gaps
public import Papers.arxiv_2502_20896.DummyOrdering
public import Papers.arxiv_2502_20896.SideGaps
public import Papers.arxiv_2502_20896.KGapsDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gap Contraction and Approximation Ratio for OSCM-kG — Theorem 2 (`thm:oscmkg`)

Formalization of the gap-contraction argument and Theorem 2 (`thm:oscmkg`, Section 4,
`main.tex:252-272`) of `arXiv:2502.20896`, its simple-graph specialization under distinct dummy
neighbors, and the formalization-note witness showing that naive simple-graph contraction
undercounts crossings when dummy nodes share a bottom-layer neighbor (`main.tex:271`).

## Main definitions

- `contractedEdgeMult`, `contractedGraph`: multigraph `G'` obtained by contracting each dummy
  gap into a single layer-2 vertex with additive edge multiplicities (`main.tex:271`).
- `expandBlockVertex`, `expandContractedPerm`: inverse expansion replacing each contracted gap
  vertex by its original sorted dummy block.

## Main results

- `crossings_expandContractedPerm_eq`: exact crossing preservation under multigraph contraction
  and expansion (`main.tex:271`).
- `kGapsAlg_hasApproxRatio`, `thm_oscmkg`: **Theorem 2** (`thm:oscmkg`, `main.tex:252-272`).
- `kGapsAlg_hasSimpleApproxRatio_distinctDummyNeighbors`: simple-graph specialization when dummy
  nodes have pairwise distinct neighbors in `V₁`.
- `simple_contraction_fails_crossing_preservation`: witness showing simple-graph gap contraction
  without edge multiplicities strictly undercounts crossings when dummy nodes share a neighbor.
-/

public section

namespace Papers.arxiv_2502_20896

open Cslib.Algorithms.Lean

/-! ### Gap Contraction and Expansion Proof of Theorem 2 (`main.tex:271`) -/

section GapContraction

/-- Helper: given a list of disjoint nonempty dummy blocks `blocks` (each sorted ascending by
neighbor position in `π₁`) covering all dummy vertices of `Fin n₂`, build the contracted graph
`G' : TwoLayerGraph (Fin n₁) (Fin (realCount n₂ isDummy + blocks.length))` where the first
`realCount` vertices are the real nodes and the last `blocks.length` vertices represent the
contracted gaps (`main.tex:271`). -/
def contractedEdgeMult {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (blocks : List (List (Fin n₂))) (u : Fin n₁) (t : Fin blocks.length) : ℕ :=
  ((blocks[t.1]'t.2).map (fun d ↦ G.edgeMult u d)).sum

/-- The contracted two-layer graph `G'` obtained by collapsing each gap in `blocks` into a single
vertex (`main.tex:271`). -/
def contractedGraph {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (blocks : List (List (Fin n₂))) :
    TwoLayerGraph (Fin n₁) (Fin (realCount n₂ isDummy + blocks.length)) :=
  (realSubgraph G isDummy).extendRight (contractedEdgeMult G blocks)

/-- Expand a vertex of the contracted graph back into either a singleton real vertex or its
original dummy block. -/
def expandBlockVertex {n₂ : ℕ} (isDummy : Fin n₂ → Bool) (blocks : List (List (Fin n₂)))
    (v : Fin (realCount n₂ isDummy + blocks.length)) : List (Fin n₂) :=
  if h : v.1 < realCount n₂ isDummy then
    [((realEquiv n₂ isDummy).symm ⟨v.1, h⟩).1]
  else
    blocks[v.1 - realCount n₂ isDummy]'(by omega)

/-- Revert the contraction: replace each contracted gap vertex in `τ` with its original dummy
block (`main.tex:271`). -/
def expandContractedPerm {n₂ : ℕ} (isDummy : Fin n₂ → Bool) (blocks : List (List (Fin n₂)))
    (hblocks_dum : ∀ b ∈ blocks, ∀ d ∈ b, isDummy d = true)
    (hblocks_nd : blocks.flatten.Nodup)
    (hblocks_comp : ∀ d : Fin n₂, isDummy d = true → d ∈ blocks.flatten)
    (τ : PermList (Fin (realCount n₂ isDummy + blocks.length))) : PermList (Fin n₂) where
  toList := (τ.toList.map (expandBlockVertex isDummy blocks)).flatten
  nodup := by
    let nr := realCount n₂ isDummy
    have hdisj_v : ∀ u v : Fin (nr + blocks.length), u ≠ v →
        (expandBlockVertex isDummy blocks u).Disjoint (expandBlockVertex isDummy blocks v) := by
      intro u v huv a ha hb
      unfold expandBlockVertex at ha hb
      split_ifs at ha with hu
      · split_ifs at hb with hv
        · simp only [List.mem_singleton] at ha hb
          have heq' : (⟨u.1, hu⟩ : Fin (realCount n₂ isDummy)) = ⟨v.1, hv⟩ :=
            (realEquiv n₂ isDummy).symm.injective (Subtype.ext (ha.symm.trans hb))
          have hval : u.1 = v.1 := congrArg (Fin.val (n := realCount n₂ isDummy)) heq'
          exact huv (Fin.ext hval)
        · simp only [List.mem_singleton] at ha
          have h1 : isDummy a = false := by
            rw [ha]; exact ((realEquiv n₂ isDummy).symm ⟨u.1, hu⟩).2
          have h2 : isDummy a = true := hblocks_dum _ (List.getElem_mem _) a hb
          rw [h1] at h2
          exact Bool.noConfusion h2
      · split_ifs at hb with hv
        · simp only [List.mem_singleton] at hb
          have h1 : isDummy a = false := by
            rw [hb]; exact ((realEquiv n₂ isDummy).symm ⟨v.1, hv⟩).2
          have h2 : isDummy a = true := hblocks_dum _ (List.getElem_mem _) a ha
          rw [h1] at h2
          exact Bool.noConfusion h2
        · have hne_idx : u.1 - realCount n₂ isDummy ≠ v.1 - realCount n₂ isDummy := by
            intro h
            exact huv (Fin.ext (by omega))
          have hpair : blocks.Pairwise List.Disjoint := (List.nodup_flatten.mp hblocks_nd).2
          rcases lt_or_gt_of_ne hne_idx with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hpair _ _ (by omega) (by omega) hlt ha hb
          · exact List.pairwise_iff_getElem.mp hpair _ _ (by omega) (by omega) hgt hb ha
    have hnd_each : ∀ v : Fin (nr + blocks.length), (expandBlockVertex isDummy blocks v).Nodup := by
      intro v
      unfold expandBlockVertex
      split_ifs with hv
      · exact List.nodup_singleton _
      · exact (List.nodup_flatten.mp hblocks_nd).1 _ (List.getElem_mem _)
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_map.mp hl with ⟨v, _, rfl⟩
      exact hnd_each v
    · rw [List.pairwise_map]
      exact τ.nodup.imp_of_mem fun {u v} _ _ huv ↦ hdisj_v u v huv
  complete x := by
    rw [List.mem_flatten]
    cases hd : isDummy x
    · let i := realEquiv n₂ isDummy ⟨x, hd⟩
      let v : Fin (realCount n₂ isDummy + blocks.length) := Fin.castAdd blocks.length i
      refine ⟨expandBlockVertex isDummy blocks v,
        List.mem_map.mpr ⟨v, τ.complete v, rfl⟩, ?_⟩
      simp [expandBlockVertex, v, i, i.2]
    · have hx_flat : x ∈ blocks.flatten := hblocks_comp x hd
      rcases List.mem_flatten.mp hx_flat with ⟨b, hb, hxb⟩
      rcases List.getElem_of_mem hb with ⟨t, ht, rfl⟩
      let v : Fin (realCount n₂ isDummy + blocks.length) :=
        Fin.natAdd (realCount n₂ isDummy) ⟨t, ht⟩
      refine ⟨expandBlockVertex isDummy blocks v,
        List.mem_map.mpr ⟨v, τ.complete v, rfl⟩, ?_⟩
      simp [expandBlockVertex, v, hxb]

/-- Expanding a contracted permutation preserves the real ordering induced by `τ` on
`Fin.castAdd blocks.length`. -/
theorem expandContractedPerm_real_before_iff {n₂ : ℕ} (isDummy : Fin n₂ → Bool)
    (blocks : List (List (Fin n₂)))
    (hblocks_dum : ∀ b ∈ blocks, ∀ d ∈ b, isDummy d = true)
    (hblocks_nd : blocks.flatten.Nodup)
    (hblocks_comp : ∀ d : Fin n₂, isDummy d = true → d ∈ blocks.flatten)
    (τ : PermList (Fin (realCount n₂ isDummy + blocks.length)))
    (i j : Fin (realCount n₂ isDummy)) :
    (expandContractedPerm isDummy blocks hblocks_dum hblocks_nd hblocks_comp τ).Before
      ((realEquiv n₂ isDummy).symm i).1 ((realEquiv n₂ isDummy).symm j).1 ↔
      τ.Before (Fin.castAdd blocks.length i) (Fin.castAdd blocks.length j) := by
  let nr := realCount n₂ isDummy
  let π := expandContractedPerm isDummy blocks hblocks_dum hblocks_nd hblocks_comp τ
  -- Filter `π.toList` for real nodes: equals `(τ.toList.filter (< nr)).map realEquiv.symm`!
  have hfilt_real :
      π.toList.filter (fun v ↦ !isDummy v) =
      (τ.toList.filter (fun v ↦ decide (v.1 < nr))).map
        (fun v ↦ if h : v.1 < nr then ((realEquiv n₂ isDummy).symm ⟨v.1, h⟩).1
          else ((realEquiv n₂ isDummy).symm i).1) := by
    have hgen : ∀ l : List (Fin (nr + blocks.length)),
        (l.map (expandBlockVertex isDummy blocks)).flatten.filter (fun v ↦ !isDummy v) =
        (l.filter (fun v ↦ decide (v.1 < nr))).map
          (fun v ↦ if h : v.1 < nr then ((realEquiv n₂ isDummy).symm ⟨v.1, h⟩).1
            else ((realEquiv n₂ isDummy).symm i).1) := by
      intro l
      induction l with
      | nil => simp
      | cons v tl ih =>
        simp only [List.map_cons, List.flatten_cons, List.filter_append, List.filter_cons, ih]
        by_cases hv : v.1 < nr
        · have hreal : isDummy ((realEquiv n₂ isDummy).symm ⟨v.1, hv⟩).1 = false :=
            ((realEquiv n₂ isDummy).symm ⟨v.1, hv⟩).2
          have hv' : v.1 < realCount n₂ isDummy := hv
          simp [expandBlockVertex, hv, hv', hreal]
        · have hfb : (blocks[v.1 - realCount n₂ isDummy]'(by omega)).filter
              (fun x ↦ !isDummy x) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx ↦ by
              simp [hblocks_dum _ (List.getElem_mem _) x hx]
          have hv' : ¬v.1 < realCount n₂ isDummy := hv
          simp [expandBlockVertex, hv, hv', hfb]
    exact hgen τ.toList
  have hcast_before :
      π.Before ((realEquiv n₂ isDummy).symm i).1 ((realEquiv n₂ isDummy).symm j).1 ↔
      (π.induced (fun v ↦ isDummy v = false)).Before
        ((realEquiv n₂ isDummy).symm i) ((realEquiv n₂ isDummy).symm j) :=
    (π.induced_before_iff (fun v ↦ isDummy v = false) _ _).symm
  rw [hcast_before]
  -- Compare `π.induced real` with `τ.induced (< nr)` via `toList`
  let e : {v : Fin (nr + blocks.length) // v.1 < nr} ≃ {v : Fin n₂ // isDummy v = false} :=
    { toFun := fun v ↦ (realEquiv n₂ isDummy).symm ⟨v.1.1, v.2⟩
      invFun := fun x ↦
        ⟨Fin.castAdd blocks.length (realEquiv n₂ isDummy x), (realEquiv n₂ isDummy x).2⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        ext
        simp
      right_inv := fun x ↦ by
        simp }
  have hind_eq : π.induced (fun v ↦ isDummy v = false) =
      (τ.induced (fun v ↦ v.1 < nr)).mapEquiv e := by
    apply PermList.ext
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [PermList.induced_toList_map_val, PermList.mapEquiv_toList, List.map_map]
    have hpred : (fun v : Fin n₂ ↦ decide (isDummy v = false)) = (fun v : Fin n₂ ↦ !isDummy v) := by
      funext v; cases isDummy v <;> rfl
    rw [hpred, hfilt_real, ← PermList.induced_toList_map_val, List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    simp [e, x.2]
  rw [hind_eq]
  have hi_eq : (realEquiv n₂ isDummy).symm i = e ⟨Fin.castAdd blocks.length i, i.2⟩ := rfl
  have hj_eq : (realEquiv n₂ isDummy).symm j = e ⟨Fin.castAdd blocks.length j, j.2⟩ := rfl
  rw [hi_eq, hj_eq, PermList.mapEquiv_before_iff, PermList.induced_before_iff]

/-- Expanding a contracted permutation produces at most `blocks.length` gaps. -/
theorem gapCount_expandContractedPerm_le {n₂ : ℕ} (isDummy : Fin n₂ → Bool)
    (blocks : List (List (Fin n₂)))
    (hblocks_dum : ∀ b ∈ blocks, ∀ d ∈ b, isDummy d = true)
    (hblocks_nd : blocks.flatten.Nodup)
    (hblocks_comp : ∀ d : Fin n₂, isDummy d = true → d ∈ blocks.flatten)
    (τ : PermList (Fin (realCount n₂ isDummy + blocks.length))) :
    gapCount isDummy (expandContractedPerm isDummy blocks hblocks_dum hblocks_nd hblocks_comp τ) ≤
      blocks.length := by
  let nr := realCount n₂ isDummy
  rw [gapCount_eq]
  change countTrueRuns ((τ.toList.map (expandBlockVertex isDummy blocks)).flatten.map isDummy) ≤
    blocks.length
  have hsubadd : ∀ l : List (Fin (nr + blocks.length)),
      countTrueRuns ((l.map (expandBlockVertex isDummy blocks)).flatten.map isDummy) ≤
      (l.map (fun v ↦ if v.1 < nr then 0 else 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_cons]
      have hle := countTrueRuns_append_le
        ((expandBlockVertex isDummy blocks v).map isDummy)
        ((tl.map (expandBlockVertex isDummy blocks)).flatten.map isDummy)
      have hv_bound :
          countTrueRuns ((expandBlockVertex isDummy blocks v).map isDummy) ≤
          if v.1 < nr then 0 else 1 := by
        unfold expandBlockVertex
        split_ifs with hv
        · have hreal := ((realEquiv n₂ isDummy).symm ⟨v.1, hv⟩).2
          simp [hreal]
        · have hall : (blocks[v.1 - nr]'(by omega)).map isDummy =
              List.replicate (blocks[v.1 - nr]'(by omega)).length true :=
            List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ by
              rcases List.mem_map.mp hb with ⟨d, hd, rfl⟩
              exact hblocks_dum _ (List.getElem_mem _) d hd⟩
          rw [hall, countTrueRuns_replicate_true]
          split_ifs <;> omega
      omega
  have hsum_eq : (τ.toList.map (fun v ↦ if v.1 < nr then 0 else 1)).sum = blocks.length := by
    have hfin : τ.toList.toFinset = Finset.univ := by
      ext v; simp [τ.complete v]
    rw [← List.sum_toFinset _ τ.nodup, hfin]
    have hcard : (∑ v : Fin (nr + blocks.length), if v.1 < nr then 0 else 1) =
        (Finset.univ.filter (fun v : Fin (nr + blocks.length) ↦ ¬v.1 < nr)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    rw [hcard]
    refine Finset.card_eq_of_bijective
      (fun t ht ↦ Fin.natAdd nr ⟨t, ht⟩) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      refine ⟨v.1 - nr, by omega, ?_⟩
      ext
      simp only [Fin.val_natAdd]
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd]
      omega
    · intro t₁ t₂ h₁ h₂ heq
      have := congrArg Fin.val heq
      simp only [Fin.val_natAdd] at this
      omega
  exact (hsubadd τ.toList).trans (le_of_eq hsum_eq)

/-- **Exact crossing identity under contraction/expansion** (`main.tex:271`): if every dummy block
in `blocks` is sorted ascending by neighbor position in `π₁`, then expanding ANY permutation `τ`
of the contracted graph `G'` produces a permutation of `G` with the **exact same** crossing count
as `τ` in `G'`. -/
theorem crossings_expandContractedPerm_eq {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList (Fin n₁))
    (blocks : List (List (Fin n₂)))
    (hblocks_dum : ∀ b ∈ blocks, ∀ d ∈ b, isDummy d = true)
    (hblocks_nd : blocks.flatten.Nodup)
    (hblocks_comp : ∀ d : Fin n₂, isDummy d = true → d ∈ blocks.flatten)
    (hblocks_sorted : ∀ b ∈ blocks, ∀ i j (hi : i < b.length) (hj : j < b.length),
      i < j →
      ∀ (hdi : G.degreeV₂ (b[i]'hi) = 1) (hdj : G.degreeV₂ (b[j]'hj) = 1),
        π₁.pos (G.uniqueNeighbor hdi) ≤ π₁.pos (G.uniqueNeighbor hdj))
    (τ : PermList (Fin (realCount n₂ isDummy + blocks.length))) :
    crossings G π₁ (expandContractedPerm isDummy blocks hblocks_dum hblocks_nd hblocks_comp τ) =
      crossings (contractedGraph G isDummy blocks) π₁ τ := by
  let nr := realCount n₂ isDummy
  let π := expandContractedPerm isDummy blocks hblocks_dum hblocks_nd hblocks_comp τ
  let G' := contractedGraph G isDummy blocks
  let exp := expandBlockVertex isDummy blocks
  -- Every vertex `a : Fin n₂` belongs to a unique `owner a : Fin (nr + blocks.length)`
  have hdisj : ∀ u v : Fin (nr + blocks.length), u ≠ v →
      ∀ a ∈ exp u, a ∉ exp v := by
    intro u v huv a hau hav
    have hnd_flat := π.nodup
    change (τ.toList.map exp).flatten.Nodup at hnd_flat
    have hpair := (List.nodup_flatten.mp hnd_flat).2
    rw [List.pairwise_map] at hpair
    rcases τ.before_trichotomous huv with h | h
    · have hget := List.pairwise_iff_getElem.mp hpair (τ.pos u) (τ.pos v)
        (τ.pos_lt_length u) (τ.pos_lt_length v) ((τ.before_iff_pos_lt u v).mp h)
      simp only [PermList.getElem_pos] at hget
      exact hget hau hav
    · have hget := List.pairwise_iff_getElem.mp hpair (τ.pos v) (τ.pos u)
        (τ.pos_lt_length v) (τ.pos_lt_length u) ((τ.before_iff_pos_lt v u).mp h)
      simp only [PermList.getElem_pos] at hget
      exact hget hav hau
  -- Order between vertices in distinct expanded blocks agrees with `τ.Before`
  have hbef_distinct : ∀ u v : Fin (nr + blocks.length), u ≠ v →
      ∀ a ∈ exp u, ∀ b ∈ exp v, (π.Before a b ↔ τ.Before u v) := by
    intro u v huv a ha b hb
    have hidx_lt : ∀ {x y : Fin (nr + blocks.length)} {p q : Fin n₂},
        τ.Before x y → p ∈ exp x → q ∈ exp y → π.Before p q := by
      intro x y p q hxy hp hq
      -- Split `τ.toList` around `x` and `y`
      have hx_lt : τ.pos x < τ.pos y := (τ.before_iff_pos_lt x y).mp hxy
      let pre := τ.toList.take (τ.pos x + 1)
      let suf := τ.toList.drop (τ.pos x + 1)
      have htau_eq : τ.toList = pre ++ suf := (List.take_append_drop _ _).symm
      have hx_pre : x ∈ pre := by
        have hlt : τ.pos x < pre.length := by
          have := τ.pos_lt_card x
          simp only [pre, List.length_take, PermList.length_toList, Fintype.card_fin] at this ⊢
          omega
        have hget : pre[τ.pos x]'hlt = x := by simp [pre]
        rw [← hget]
        exact List.getElem_mem hlt
      have hy_suf : y ∈ suf := by
        have hlt : τ.pos y - (τ.pos x + 1) < suf.length := by
          simp only [suf, List.length_drop]
          have := τ.pos_lt_length y
          omega
        have hget : suf[τ.pos y - (τ.pos x + 1)]'hlt = y := by
          simp only [suf, List.getElem_drop]
          have heq : τ.pos x + 1 + (τ.pos y - (τ.pos x + 1)) = τ.pos y := by omega
          simp [heq]
        rw [← hget]
        exact List.getElem_mem hlt
      have hp_pre : p ∈ (pre.map exp).flatten :=
        List.mem_flatten.mpr ⟨exp x, List.mem_map.mpr ⟨x, hx_pre, rfl⟩, hp⟩
      have hq_not_pre : q ∉ (pre.map exp).flatten := by
        intro hqp
        rcases List.mem_flatten.mp hqp with ⟨l, hl, hql⟩
        rcases List.mem_map.mp hl with ⟨z, hz, rfl⟩
        have hzy : z ≠ y := by
          intro heq
          subst heq
          have hnd := τ.nodup
          rw [htau_eq, List.nodup_append] at hnd
          exact hnd.2.2 z hz z hy_suf rfl
        exact hdisj z y hzy q hql hq
      rw [PermList.before_iff_pos_lt, PermList.pos_eq_idxOf, PermList.pos_eq_idxOf]
      have hpi_eq : π.toList = (pre.map exp).flatten ++ (suf.map exp).flatten := by
        change (τ.toList.map exp).flatten = _
        rw [htau_eq, List.map_append, List.flatten_append]
      rw [hpi_eq, List.idxOf_append_of_mem hp_pre, List.idxOf_append_of_notMem hq_not_pre]
      have hlt_p := List.idxOf_lt_length_of_mem hp_pre
      omega
    constructor
    · intro hab
      by_contra hnot
      have hvu : τ.Before v u := (τ.not_before_iff huv).mp hnot
      exact π.before_asymm hab (hidx_lt hvu hb ha)
    · intro huv_bef
      exact hidx_lt huv_bef ha hb
  -- Within a single expanded block `exp u`, there are ZERO internal crossings!
  have hzero_same : ∀ u : Fin (nr + blocks.length),
      ∀ a ∈ exp u, ∀ b ∈ exp u, π.Before a b → vertexPairCrossings G π₁ a b = 0 := by
    intro u a ha b hb hab
    unfold exp expandBlockVertex at ha hb
    split_ifs at ha hb with hu
    · simp only [List.mem_singleton] at ha hb
      subst ha hb
      exact absurd hab (π.before_irrefl _)
    · let blk := blocks[u.1 - nr]'(by omega)
      have ha_blk : a ∈ blk := ha
      have hb_blk : b ∈ blk := hb
      have hblk_nd : blk.Nodup := (List.nodup_flatten.mp hblocks_nd).1 blk (List.getElem_mem _)
      have ha_dum : isDummy a = true := hblocks_dum blk (List.getElem_mem _) a ha_blk
      have hb_dum : isDummy b = true := hblocks_dum blk (List.getElem_mem _) b hb_blk
      have ha_deg : G.degreeV₂ a = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit a ha_dum
      have hb_deg : G.degreeV₂ b = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit b hb_dum
      -- Since `blk` is a contiguous sublist of `π.toList`, `π.Before a b` implies
      -- `blk.idxOf a < blk.idxOf b`!
      have hidx_blk : blk.idxOf a < blk.idxOf b := by
        rcases List.append_of_mem (τ.complete u) with ⟨l₁, l₂, hl⟩
        have hpi_eq : π.toList = (l₁.map exp).flatten ++ (blk ++ (l₂.map exp).flatten) := by
          change (τ.toList.map exp).flatten = _
          rw [hl, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
          simp [exp, expandBlockVertex, hu, blk, nr]
        have ha_not_l1 : a ∉ (l₁.map exp).flatten := by
          intro hmem
          rcases List.mem_flatten.mp hmem with ⟨c, hc, hac⟩
          rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
          have hzu : z ≠ u := by
            intro heq; subst heq
            have hnd := τ.nodup
            rw [hl, List.nodup_append] at hnd
            exact hnd.2.2 z hz z List.mem_cons_self rfl
          exact hdisj z u hzu a hac (by simpa [exp, expandBlockVertex, hu, blk] using ha_blk)
        have hb_not_l1 : b ∉ (l₁.map exp).flatten := by
          intro hmem
          rcases List.mem_flatten.mp hmem with ⟨c, hc, hbc⟩
          rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
          have hzu : z ≠ u := by
            intro heq; subst heq
            have hnd := τ.nodup
            rw [hl, List.nodup_append] at hnd
            exact hnd.2.2 z hz z List.mem_cons_self rfl
          exact hdisj z u hzu b hbc (by simpa [exp, expandBlockVertex, hu, blk] using hb_blk)
        rw [PermList.before_iff_pos_lt, PermList.pos_eq_idxOf, PermList.pos_eq_idxOf, hpi_eq,
          List.idxOf_append_of_notMem ha_not_l1, List.idxOf_append_of_notMem hb_not_l1,
          List.idxOf_append_of_mem ha_blk, List.idxOf_append_of_mem hb_blk] at hab
        omega
      have hi_lt : blk.idxOf a < blk.length := List.idxOf_lt_length_of_mem ha_blk
      have hj_lt : blk.idxOf b < blk.length := List.idxOf_lt_length_of_mem hb_blk
      have hgi : blk[blk.idxOf a]'hi_lt = a := List.getElem_idxOf hi_lt
      have hgj : blk[blk.idxOf b]'hj_lt = b := List.getElem_idxOf hj_lt
      have hle_pos := hblocks_sorted blk (List.getElem_mem _) (blk.idxOf a) (blk.idxOf b)
        hi_lt hj_lt hidx_blk (by simpa [hgi] using ha_deg) (by simpa [hgj] using hb_deg)
      have hle_pos' : π₁.pos (G.uniqueNeighbor ha_deg) ≤ π₁.pos (G.uniqueNeighbor hb_deg) := by
        simpa [hgi, hgj] using hle_pos
      rw [vertexPairCrossings_of_unitDegree_both G π₁ ha_deg hb_deg]
      have hnot : ¬π₁.Before (G.uniqueNeighbor hb_deg) (G.uniqueNeighbor ha_deg) := by
        rw [PermList.before_iff_pos_lt]; omega
      simp [hnot]
  -- Linearity of `vertexPairCrossings` across expanded blocks!
  have hvp_block : ∀ u v : Fin (nr + blocks.length),
      ((exp u).map (fun a ↦ ((exp v).map (fun b ↦ vertexPairCrossings G π₁ a b)).sum)).sum =
      vertexPairCrossings G' π₁ u v := by
    intro u v
    have hmult : ∀ (x : Fin n₁) (w : Fin (nr + blocks.length)),
        ((exp w).map (fun a ↦ G.edgeMult x a)).sum = G'.edgeMult x w := by
      intro x w
      unfold exp expandBlockVertex G' contractedGraph
      rw [TwoLayerGraph.extendRight_edgeMult]
      split_ifs with hw
      · simp [realSubgraph_edgeMult]
      · rfl
    -- Expand `vertexPairCrossings` and commute finite sums with list sums
    have hlist_sum_fin : ∀ (l : List (Fin n₂)) (f : Fin n₂ → Fin n₁ → ℕ),
        (l.map (fun a ↦ ∑ x : Fin n₁, f a x)).sum = ∑ x : Fin n₁, (l.map (fun a ↦ f a x)).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp [ih, Finset.sum_add_distrib]
    have hlist_sum_mul_left : ∀ (l : List (Fin n₂)) (c : ℕ) (f : Fin n₂ → ℕ),
        (l.map (fun b ↦ c * f b)).sum = c * (l.map f).sum := by
      intro l c f
      induction l with
      | nil => simp
      | cons b tl ih => simp [ih, Nat.mul_add]
    have hlist_sum_mul_right : ∀ (l : List (Fin n₂)) (f : Fin n₂ → ℕ) (c : ℕ),
        (l.map (fun a ↦ f a * c)).sum = (l.map f).sum * c := by
      intro l f c
      induction l with
      | nil => simp
      | cons a tl ih => simp [ih, Nat.add_mul]
    simp_rw [vertexPairCrossings_eq_sum]
    conv_lhs =>
      arg 1; arg 1; ext a
      rw [hlist_sum_fin]
    rw [hlist_sum_fin]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs =>
      arg 1; arg 1; ext a
      rw [hlist_sum_fin]
    rw [hlist_sum_fin]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyx : π₁.Before y x
    · simp only [hyx, ↓reduceIte]
      simp_rw [hlist_sum_mul_left, hlist_sum_mul_right, hmult]
    · simp [hyx]
  -- Partition `∑ a : Fin n₂` as `∑ u : Fin (nr + blocks.length), ((exp u).map f).sum`!
  have hsum_part : ∀ f : Fin n₂ → ℕ,
      ∑ a : Fin n₂, f a = ∑ u : Fin (nr + blocks.length), ((exp u).map f).sum := by
    intro f
    have hfin : π.toList.toFinset = Finset.univ := by ext a; simp [π.complete a]
    have htau_fin : τ.toList.toFinset = Finset.univ := by ext u; simp [τ.complete u]
    rw [← hfin, List.sum_toFinset _ π.nodup, ← htau_fin, List.sum_toFinset _ τ.nodup]
    change ((τ.toList.map exp).flatten.map f).sum = _
    induction τ.toList with
    | nil => simp
    | cons u tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.sum_cons, ih]
  rw [crossings_eq_sum, crossings_eq_sum, hsum_part]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinner :
      ((exp u).map (fun a ↦ ∑ b : Fin n₂,
        if π.Before a b then vertexPairCrossings G π₁ a b else 0)).sum =
      ∑ v : Fin (nr + blocks.length),
        ((exp u).map (fun a ↦ ((exp v).map (fun b ↦
          if π.Before a b then vertexPairCrossings G π₁ a b else 0)).sum)).sum := by
    have h1 : ∀ a, (∑ b : Fin n₂,
        if π.Before a b then vertexPairCrossings G π₁ a b else 0) =
        ∑ v : Fin (nr + blocks.length),
          ((exp v).map (fun b ↦ if π.Before a b then vertexPairCrossings G π₁ a b else 0)).sum :=
      fun a ↦ hsum_part _
    simp_rw [h1]
    have hcomm : ∀ (l : List (Fin n₂)) (g : Fin n₂ → Fin (nr + blocks.length) → ℕ),
        (l.map (fun a ↦ ∑ v, g a v)).sum = ∑ v, (l.map (fun a ↦ g a v)).sum := by
      intro l g
      induction l with
      | nil => simp
      | cons a tl ih => simp [ih, Finset.sum_add_distrib]
    exact hcomm (exp u) _
  rw [hinner]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv
    simp only [PermList.before_irrefl, ↓reduceIte]
    have hzero : ∀ a ∈ exp u,
        ((exp u).map
          (fun b ↦ if π.Before a b then vertexPairCrossings G π₁ a b else 0)).sum = 0 := by
      intro a ha
      have : ∀ b ∈ exp u, (if π.Before a b then vertexPairCrossings G π₁ a b else 0) = 0 := by
        intro b hb
        split_ifs with hab
        · exact hzero_same u a ha b hb hab
        · rfl
      rw [List.sum_eq_zero_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact this b hb
    rw [List.sum_eq_zero_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact hzero a ha
  · by_cases hbef : τ.Before u v
    · simp only [hbef, ↓reduceIte]
      rw [← hvp_block u v]
      refine congrArg List.sum (List.map_congr_left fun a ha ↦ ?_)
      refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
      have hab : π.Before a b := (hbef_distinct u v huv a ha b hb).mpr hbef
      simp [hab]
    · simp only [hbef, ↓reduceIte]
      rw [List.sum_eq_zero_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rw [List.sum_eq_zero_iff]
      intro y hy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hnab : ¬π.Before a b := mt (hbef_distinct u v huv a ha b hb).mp hbef
      simp [hnab]

/-- Map each slot of `bs` to `[]` if empty or `[Fin.natAdd nr ⟨idx, _⟩]` if nonempty. -/
private def tagSlots {n₂ : ℕ} (nr m k : ℕ) : (bs : List (List (Fin n₂))) →
    (k + (bs.filter (fun b ↦ !b.isEmpty)).length = m) →
    List (List (Fin (nr + m)))
  | [], _ => []
  | b :: rest, hsum =>
      if hb : b.isEmpty then
        [] :: tagSlots nr m k rest (by simpa [hb] using hsum)
      else
        have hlt : k < m := by
          simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte, List.length_cons] at hsum
          omega
        [Fin.natAdd nr ⟨k, hlt⟩] ::
          tagSlots nr m (k + 1) rest (by
            simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte,
              List.length_cons] at hsum
            omega)

/-- Helper: given any permutation `π_s` with sorted dummy order `π_dm` and `r = gapCount ≤ k`,
construct the contracted graph `G'` and contracted permutation `τ_s` such that
`expandContractedPerm ... τ_s = π_s` (`main.tex:271`). -/
private theorem exists_gap_contraction {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList (Fin n₁))
    (π_s : PermList (Fin n₂))
    (hsort : IsDummySorted G isDummy hunit π₁ (π_s.induced (fun v ↦ isDummy v = true))) :
    ∃ (blocks : List (List (Fin n₂)))
      (hblocks_dum : ∀ b ∈ blocks, ∀ d ∈ b, isDummy d = true)
      (hblocks_nd : blocks.flatten.Nodup)
      (hblocks_comp : ∀ d : Fin n₂, isDummy d = true → d ∈ blocks.flatten)
      (_ : ∀ b ∈ blocks, ∀ i j (hi : i < b.length) (hj : j < b.length),
        i < j →
        ∀ (hdi : G.degreeV₂ (b[i]'hi) = 1) (hdj : G.degreeV₂ (b[j]'hj) = 1),
          π₁.pos (G.uniqueNeighbor hdi) ≤ π₁.pos (G.uniqueNeighbor hdj))
      (τ_s : PermList (Fin (realCount n₂ isDummy + blocks.length))),
      blocks.length = gapCount isDummy π_s ∧
      expandContractedPerm isDummy blocks hblocks_dum hblocks_nd hblocks_comp τ_s = π_s := by
  let rawBlocks := splitByReal isDummy π_s.toList
  let blocks := rawBlocks.filter (fun b ↦ !b.isEmpty)
  have hblocks_len : blocks.length = gapCount isDummy π_s := by
    rw [gapCount_eq]
    exact (countTrueRuns_eq_card_nonempty_splitByReal isDummy π_s.toList).symm
  have hblocks_dum : ∀ b ∈ blocks, ∀ d ∈ b, isDummy d = true := fun b hb ↦
    splitByReal_mem_dummy isDummy π_s.toList b (List.mem_filter.mp hb).1
  have hblocks_flat : blocks.flatten = rawBlocks.flatten := by
    dsimp only [blocks]
    clear hblocks_len hblocks_dum
    induction rawBlocks with
    | nil => simp
    | cons b bs ih =>
      cases b <;> simp [ih]
  have hblocks_nd : blocks.flatten.Nodup := by
    rw [hblocks_flat, splitByReal_flatten]
    exact π_s.nodup.filter _
  have hblocks_comp : ∀ d : Fin n₂, isDummy d = true → d ∈ blocks.flatten := by
    intro d hd
    rw [hblocks_flat, splitByReal_flatten]
    exact List.mem_filter.mpr ⟨π_s.complete d, hd⟩
  -- Every block is a contiguous sublist of `blocks.flatten = π_s.toList.filter isDummy`,
  -- so it inherits `IsDummySorted` from `hsort`!
  have hblocks_sorted : ∀ b ∈ blocks, ∀ i j (hi : i < b.length) (hj : j < b.length),
      i < j →
      ∀ (hdi : G.degreeV₂ (b[i]'hi) = 1) (hdj : G.degreeV₂ (b[j]'hj) = 1),
        π₁.pos (G.uniqueNeighbor hdi) ≤ π₁.pos (G.uniqueNeighbor hdj) := by
    intro b hb i j hi hj hij hdi hdj
    let di : {v : Fin n₂ // isDummy v = true} := ⟨b[i]'hi, hblocks_dum b hb _ (List.getElem_mem hi)⟩
    let dj : {v : Fin n₂ // isDummy v = true} := ⟨b[j]'hj, hblocks_dum b hb _ (List.getElem_mem hj)⟩
    have hbef : (π_s.induced (fun v ↦ isDummy v = true)).Before di dj := by
      rcases List.append_of_mem hb with ⟨l₁, l₂, hl⟩
      have hflat_eq : π_s.toList.filter isDummy = l₁.flatten ++ (b ++ l₂.flatten) := by
        rw [← splitByReal_flatten, ← hblocks_flat, hl, List.flatten_append, List.flatten_cons]
      have hflat_nd : (l₁.flatten ++ (b ++ l₂.flatten)).Nodup := by
        rw [← hflat_eq]; exact π_s.nodup.filter _
      rw [List.nodup_append] at hflat_nd
      have hdi_not : di.1 ∉ l₁.flatten := fun h ↦
        hflat_nd.2.2 di.1 h di.1 (List.mem_append_left _ (List.getElem_mem hi)) rfl
      have hdj_not : dj.1 ∉ l₁.flatten := fun h ↦
        hflat_nd.2.2 dj.1 h dj.1 (List.mem_append_left _ (List.getElem_mem hj)) rfl
      have hb_nd : b.Nodup := (List.nodup_append.mp hflat_nd.2.1).1
      have hidx_filt :
          (π_s.toList.filter isDummy).idxOf di.1 < (π_s.toList.filter isDummy).idxOf dj.1 := by
        rw [hflat_eq, List.idxOf_append_of_notMem hdi_not, List.idxOf_append_of_notMem hdj_not,
          List.idxOf_append_of_mem (List.getElem_mem hi),
          List.idxOf_append_of_mem (List.getElem_mem hj),
          List.Nodup.idxOf_getElem hb_nd i hi, List.Nodup.idxOf_getElem hb_nd j hj]
        omega
      -- Relate `idxOf` in `(π_s.induced dummy).toList` to `idxOf` in `π_s.toList.filter isDummy`
      have hmap_val : (π_s.induced (fun v ↦ isDummy v = true)).toList.map Subtype.val =
          π_s.toList.filter isDummy := by
        rw [PermList.induced_toList_map_val]
        congr 1
      have hpos_eq : ∀ z : {v : Fin n₂ // isDummy v = true},
          (π_s.induced (fun v ↦ isDummy v = true)).pos z =
            (π_s.toList.filter isDummy).idxOf z.1 := by
        intro z
        let idx := (π_s.induced (fun v ↦ isDummy v = true)).pos z
        have hlt_ind : idx < (π_s.induced (fun v ↦ isDummy v = true)).toList.length :=
          PermList.pos_lt_length _ z
        have hlt_z : idx < (π_s.toList.filter isDummy).length := by
          rw [← hmap_val, List.length_map]; exact hlt_ind
        have hget_z : (π_s.toList.filter isDummy)[idx]'hlt_z = z.1 := by
          have h1 : ((π_s.induced (fun v ↦ isDummy v = true)).toList.map Subtype.val)[idx]'(by
              rw [List.length_map]; exact hlt_ind) = z.1 := by
            simp [idx, PermList.getElem_pos]
          simpa [hmap_val] using h1
        have hidx_z := List.Nodup.idxOf_getElem (π_s.nodup.filter isDummy) idx hlt_z
        rw [hget_z] at hidx_z
        exact hidx_z.symm
      rw [PermList.before_iff_pos_lt, hpos_eq di, hpos_eq dj]
      exact hidx_filt
    have hle := (isDummySorted_iff G isDummy hunit π₁ _).mp hsort di dj hbef
    simpa [di, dj] using hle
  -- Now construct `τ_s` directly by interleaving the real indices of `π_s` with the gap indices
  -- corresponding to the nonempty entries of `rawBlocks`!
  let nr := realCount n₂ isDummy
  let realIdxList : List (Fin (nr + blocks.length)) :=
    (π_s.induced (fun v ↦ isDummy v = false)).toList.map
      (fun v ↦ Fin.castAdd blocks.length (realEquiv n₂ isDummy v))
  let tagged := tagSlots nr blocks.length 0 rawBlocks (by simp [blocks])
  -- Prove `tagSlots` has length `rawBlocks.length` and flattens to `Fin.natAdd nr <$> finRange`
  have htag_len : ∀ k (bs : List (List (Fin n₂))) hsum,
      (tagSlots nr blocks.length k bs hsum).length = bs.length := by
    intro k bs hsum
    induction bs generalizing k with
    | nil => simp [tagSlots]
    | cons b rest ih =>
      simp only [tagSlots]
      split_ifs <;> simp [ih]
  have htag_flat : ∀ k (bs : List (List (Fin n₂))) hsum,
      (tagSlots nr blocks.length k bs hsum).flatten.map Fin.val =
        (List.range (bs.filter (fun b ↦ !b.isEmpty)).length).map (fun j ↦ nr + (k + j)) := by
    intro k bs hsum
    induction bs generalizing k with
    | nil => simp [tagSlots]
    | cons b rest ih =>
      simp only [tagSlots]
      split_ifs with hb
      · simp only [List.flatten_cons, List.nil_append, List.filter_cons, hb, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact ih k (by simpa [hb] using hsum)
      · have hnb : b.isEmpty = false := Bool.eq_false_iff.mpr hb
        simp only [List.flatten_cons, List.singleton_append, List.map_cons, Fin.val_natAdd,
          List.filter_cons, hnb, Bool.not_false, ↓reduceIte, List.length_cons,
          List.range_succ_eq_map, List.map_map]
        rw [ih (k + 1) _]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        simp only [Function.comp_apply]
        omega
  have htag_expand : ∀ k (bs : List (List (Fin n₂))) hsum
      (hsuf : bs.filter (fun b ↦ !b.isEmpty) = blocks.drop k)
      (Rs : List (Fin (nr + blocks.length)))
      (Rs_real : List (Fin n₂))
      (hRs_len : bs.length = Rs.length + 1)
      (hRs_eq : Rs.map (expandBlockVertex isDummy blocks) = Rs_real.map (fun v ↦ [v])),
      ((interleaveSlots Rs (tagSlots nr blocks.length k bs hsum)).map
          (expandBlockVertex isDummy blocks)).flatten =
        interleaveSlots Rs_real bs := by
    intro k bs hsum hsuf Rs Rs_real hRs_len hRs_eq
    induction Rs generalizing k bs Rs_real with
    | nil =>
      cases Rs_real with
      | cons _ _ => simp at hRs_eq
      | nil =>
        cases bs with
        | nil => simp at hRs_len
        | cons b rest =>
          cases rest with
          | cons _ _ => simp at hRs_len
          | nil =>
            simp only [tagSlots]
            split_ifs with hb
            · have hbnil : b = [] := List.isEmpty_iff.mp hb
              simp [hbnil]
            · simp only [interleaveSlots_nil_cons, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil, expandBlockVertex,
                Fin.val_natAdd, nr, Nat.not_lt_of_ge (Nat.le_add_right _ _),
                ↓reduceDIte, Nat.add_sub_cancel_left]
              have h1 := congrArg List.head? hsuf
              simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte, List.head?_cons,
                List.head?_drop] at h1
              have hlt : k < blocks.length := by
                simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte,
                  List.length_cons] at hsum
                omega
              rw [List.getElem?_eq_getElem hlt] at h1
              simpa using h1.symm
    | cons r₀ rs ih =>
      cases Rs_real with
      | nil => simp at hRs_eq
      | cons r₀' rs' =>
        simp only [List.map_cons, List.cons.injEq] at hRs_eq
        cases bs with
        | nil => simp at hRs_len
        | cons b rest =>
          simp only [tagSlots]
          split_ifs with hb
          · have hbnil : b = [] := List.isEmpty_iff.mp hb
            simp only [interleaveSlots_cons_cons, List.nil_append, List.map_cons,
              List.flatten_cons, hRs_eq.1, List.singleton_append, hbnil]
            congr 1
            exact ih k rest (by simpa [hb] using hsum) (by simpa [hb] using hsuf) rs'
              (by simpa using hRs_len) hRs_eq.2
          · rw [interleaveSlots_cons_cons, interleaveSlots_cons_cons, List.singleton_append,
              List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons, hRs_eq.1,
              List.singleton_append]
            have hexp_nat : expandBlockVertex isDummy blocks
                (Fin.natAdd nr ⟨k, by
                  simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte,
                    List.length_cons] at hsum
                  omega⟩) = b := by
              have hlt : k < blocks.length := by
                simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte,
                  List.length_cons] at hsum
                omega
              have hb_eq : blocks[k]'hlt = b := by
                have h1 := congrArg List.head? hsuf
                simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte, List.head?_cons,
                  List.head?_drop, List.getElem?_eq_getElem hlt] at h1
                simpa using h1.symm
              simp only [expandBlockVertex, Fin.val_natAdd, nr,
                Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceDIte, Nat.add_sub_cancel_left]
              exact hb_eq
            have hsuf' : rest.filter (fun b ↦ !b.isEmpty) = blocks.drop (k + 1) := by
              have h1 := congrArg List.tail hsuf
              simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte, List.tail_cons,
                List.tail_drop] at h1
              exact h1
            rw [hexp_nat]
            congr 1
            congr 1
            exact ih (k + 1) rest _ hsuf' rs' (by simpa using hRs_len) hRs_eq.2
  let τ_list := interleaveSlots realIdxList tagged
  have hR_len_eq : rawBlocks.length = realIdxList.length + 1 := by
    rw [splitByReal_length]
    dsimp only [realIdxList]
    rw [List.length_map, ← List.length_map Subtype.val, PermList.induced_toList_map_val]
    have hpred : (fun v : Fin n₂ ↦ decide (isDummy v = false)) = (fun v : Fin n₂ ↦ !isDummy v) := by
      funext v; cases isDummy v <;> rfl
    rw [hpred]
  have htagged_len : tagged.length = realIdxList.length + 1 := by
    rw [htag_len, hR_len_eq]
  have hτ_pred : ∀ v ∈ realIdxList, decide (nr ≤ v.1) = false := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
    simp
  have hτ_tag : ∀ c ∈ tagged, ∀ v ∈ c, decide (nr ≤ v.1) = true := by
    intro c hc v hv
    have hv_val : v.1 ∈ tagged.flatten.map Fin.val :=
      List.mem_map.mpr ⟨v, List.mem_flatten.mpr ⟨c, hc, hv⟩, rfl⟩
    rw [htag_flat] at hv_val
    rcases List.mem_map.mp hv_val with ⟨j, _, hj⟩
    simp only [decide_eq_true_eq]
    omega
  have hτ_nd : τ_list.Nodup := by
    refine interleaveSlots_nodup (fun v : Fin (nr + blocks.length) ↦ decide (nr ≤ v.1))
      realIdxList tagged htagged_len hτ_pred hτ_tag ?_ ?_
    · exact (π_s.induced (fun v ↦ isDummy v = false)).nodup.map
        ((Fin.castAdd_injective nr blocks.length).comp (realEquiv n₂ isDummy).injective)
    · apply List.Nodup.of_map Fin.val
      rw [htag_flat]
      refine List.nodup_range.map fun a b heq ↦ by omega
  have hτ_comp : ∀ v : Fin (nr + blocks.length), v ∈ τ_list := by
    intro v
    by_cases hv : v.1 < nr
    · have hv_in : v ∈ realIdxList := by
        refine List.mem_map.mpr
          ⟨(realEquiv n₂ isDummy).symm ⟨v.1, hv⟩,
            (π_s.induced (fun x ↦ isDummy x = false)).complete _, ?_⟩
        ext
        simp
      rw [← interleaveSlots_filter_real (fun x : Fin (nr + blocks.length) ↦ decide (nr ≤ x.1))
        realIdxList tagged htagged_len hτ_pred hτ_tag] at hv_in
      exact (List.mem_filter.mp hv_in).1
    · have hv_in : v ∈ tagged.flatten := by
        have hv_val : v.1 ∈ tagged.flatten.map Fin.val := by
          rw [htag_flat]
          have hlt_v : v.1 - nr < (rawBlocks.filter (fun b ↦ !b.isEmpty)).length := by
            have := v.2
            dsimp only [blocks] at this
            omega
          refine List.mem_map.mpr ⟨v.1 - nr, List.mem_range.mpr hlt_v, ?_⟩
          omega
        rcases List.mem_map.mp hv_val with ⟨w, hw, hweq⟩
        exact (Fin.ext hweq) ▸ hw
      rw [← interleaveSlots_filter_dummy (fun x : Fin (nr + blocks.length) ↦ decide (nr ≤ x.1))
        realIdxList tagged htagged_len hτ_pred hτ_tag] at hv_in
      exact (List.mem_filter.mp hv_in).1
  let τ_s : PermList (Fin (nr + blocks.length)) := ⟨τ_list, hτ_nd, hτ_comp⟩
  refine ⟨blocks, hblocks_dum, hblocks_nd, hblocks_comp, hblocks_sorted, τ_s, hblocks_len, ?_⟩
  apply PermList.ext
  change (τ_list.map (expandBlockVertex isDummy blocks)).flatten = π_s.toList
  have hRs_map : realIdxList.map (expandBlockVertex isDummy blocks) =
      (π_s.toList.filter (fun v ↦ !isDummy v)).map (fun v ↦ [v]) := by
    have hpred : (fun v : Fin n₂ ↦ decide (isDummy v = false)) = (fun v : Fin n₂ ↦ !isDummy v) := by
      funext v; cases isDummy v <;> rfl
    rw [← hpred, ← PermList.induced_toList_map_val]
    dsimp only [realIdxList]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    simp [expandBlockVertex, (realEquiv n₂ isDummy x).2]
  rw [htag_expand 0 rawBlocks (by simp [blocks]) (by simp [blocks]) realIdxList
    (π_s.toList.filter (fun v ↦ !isDummy v)) hR_len_eq hRs_map]
  exact interleaveSlots_splitByReal isDummy π_s.toList

end GapContraction

/-! ### Theorem 2 (`thm:oscmkg`) and Specializations -/

/-- Core approximation proof for `kGapsAlg A` (`main.tex:252-272`): works whenever `A` satisfies
approximation ratio `α` and dummy-independence on the contracted graph `G'`. -/
private theorem kGapsAlg_approx_core (A : OSCMAlgorithm) {α : ℝ} (hα_nonneg : 0 ≤ α)
    {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList (Fin n₁)) (k : ℕ)
    (hfeas : HasFeasibleKGaps isDummy k)
    (hA_on_blocks : ∀ (blocks : List (List (Fin n₂))),
      (∀ b ∈ blocks, ∀ d ∈ b, isDummy d = true) →
      blocks.flatten.Nodup →
      (∀ τ : PermList (Fin (realCount n₂ isDummy + blocks.length)),
        (crossings (contractedGraph G isDummy blocks) π₁
          (A.run n₁ (realCount n₂ isDummy + blocks.length)
            (contractedGraph G isDummy blocks) π₁).ret : ℝ) ≤
          α * (crossings (contractedGraph G isDummy blocks) π₁ τ : ℝ)) ∧
      (∀ u v : Fin (realCount n₂ isDummy),
        (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).ret.Before u v ↔
          (A.run n₁ (realCount n₂ isDummy + blocks.length)
            (contractedGraph G isDummy blocks) π₁).ret.Before
              (Fin.castAdd blocks.length u) (Fin.castAdd blocks.length v))) :
    gapCount isDummy ((kGapsAlg A).run n₁ n₂ G isDummy π₁ k).ret ≤ k ∧
    ∀ π₂ : PermList (Fin n₂), gapCount isDummy π₂ ≤ k →
      (crossings G π₁ ((kGapsAlg A).run n₁ n₂ G isDummy π₁ k).ret : ℝ) ≤
        α * (crossings G π₁ π₂ : ℝ) := by
  rw [kGapsAlg_ret_eq]
  let π_r := (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).ret
  let π_dm := canonicalDummyPerm G isDummy π₁
  have hsort_dm := canonicalDummyPerm_isDummySorted G isDummy hunit π₁
  -- First prove the per-`π₂` bound; feasibility gives `gapCount ≤ k` directly from any `π₂`!
  have hstep : ∀ π₂ : PermList (Fin n₂), gapCount isDummy π₂ ≤ k →
      gapCount isDummy (buildKGapsPerm G isDummy π₁ π_r k) ≤ k ∧
      (crossings G π₁ (buildKGapsPerm G isDummy π₁ π_r k) : ℝ) ≤
        α * (crossings G π₁ π₂ : ℝ) := by
    intro π₂ hgaps₂
    -- Step 1: Sort dummy nodes in `π₂` via Lemma 1 (`exists_sortedDummy_le`)
    obtain ⟨π_s, hdm_s, _, hcr_s, hgap_s, _⟩ :=
      exists_sortedDummy_le G isDummy hunit π₁ π₂ π_dm hsort_dm
    have hsort_s : IsDummySorted G isDummy hunit π₁ (π_s.induced (fun v ↦ isDummy v = true)) := by
      rw [hdm_s]; exact hsort_dm
    -- Step 2: Contract the maximal dummy gaps of `π_s` into `G'`
    obtain ⟨blocks, hbdum, hbnd, hbcomp, hbsort, τ_s, hblen, hexp_s⟩ :=
      exists_gap_contraction G isDummy hunit π₁ π_s hsort_s
    have ⟨hA_approx, hA_di⟩ := hA_on_blocks blocks hbdum hbnd
    -- Step 3: Apply `A` to `(G', π₁)` and expand back to `π_exp`
    let τ' := (A.run n₁ (realCount n₂ isDummy + blocks.length)
      (contractedGraph G isDummy blocks) π₁).ret
    let π_exp := expandContractedPerm isDummy blocks hbdum hbnd hbcomp τ'
    have hcr_exp : crossings G π₁ π_exp = crossings (contractedGraph G isDummy blocks) π₁ τ' :=
      crossings_expandContractedPerm_eq G isDummy hunit π₁ blocks hbdum hbnd hbcomp hbsort τ'
    have hcr_s' : crossings G π₁ π_s = crossings (contractedGraph G isDummy blocks) π₁ τ_s := by
      rw [← hexp_s]
      exact crossings_expandContractedPerm_eq G isDummy hunit π₁ blocks hbdum hbnd hbcomp hbsort τ_s
    have hgap_exp : gapCount isDummy π_exp ≤ k :=
      (gapCount_expandContractedPerm_le isDummy blocks hbdum hbnd hbcomp τ').trans
        (by rw [hblen, hgap_s]; exact hgaps₂)
    have hreal_exp : π_exp.induced (fun v ↦ isDummy v = false) =
        π_r.mapEquiv (realEquiv n₂ isDummy).symm := by
      apply PermList.ext_before
      intro x y
      rw [PermList.induced_before_iff]
      let ix := realEquiv n₂ isDummy x
      let iy := realEquiv n₂ isDummy y
      have hx : x = (realEquiv n₂ isDummy).symm ix := by simp [ix]
      have hy : y = (realEquiv n₂ isDummy).symm iy := by simp [iy]
      rw [hx, hy, PermList.mapEquiv_before_iff,
        expandContractedPerm_real_before_iff isDummy blocks hbdum hbnd hbcomp τ' ix iy]
      exact (hA_di ix iy).symm
    -- Step 4: Re-sort dummy nodes of `π_exp` in-place via Lemma 1 to enter the DP search space
    obtain ⟨π_hat, hdm_hat, hreal_hat, hcr_hat, hgap_hat, _⟩ :=
      exists_sortedDummy_le G isDummy hunit π₁ π_exp π_dm hsort_dm
    have hreal_hat' : π_hat.induced (fun v ↦ isDummy v = false) =
        π_r.mapEquiv (realEquiv n₂ isDummy).symm := hreal_hat.trans hreal_exp
    have hgap_hat' : gapCount isDummy π_hat ≤ k := by rw [hgap_hat]; exact hgap_exp
    -- Step 5: DP optimality beats `π_hat`
    obtain ⟨hdp_gap, hdp_cr⟩ :=
      buildKGapsPerm_le_of_same_orders G isDummy π₁ π_r k π_hat hreal_hat' hdm_hat hgap_hat'
    refine ⟨hdp_gap, ?_⟩
    have h1 : (crossings G π₁ (buildKGapsPerm G isDummy π₁ π_r k) : ℝ) ≤
        (crossings G π₁ π_exp : ℝ) := by
      exact_mod_cast le_trans hdp_cr hcr_hat
    have h2 : (crossings G π₁ π_exp : ℝ) ≤ α * (crossings G π₁ π_s : ℝ) := by
      rw [hcr_exp, hcr_s']
      exact hA_approx τ_s
    have h3 : α * (crossings G π₁ π_s : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcr_s) hα_nonneg
    linarith
  obtain ⟨π₀, hπ₀, _⟩ := exists_optOSCMKGaps G isDummy π₁ k hfeas
  exact ⟨(hstep π₀ hπ₀).1, fun π₂ hπ₂ ↦ (hstep π₂ hπ₂).2⟩

/-- `kGapsAlg A` preserves approximation ratio `α` for any dummy-independent `α`-approximation
algorithm `A` on two-layer (multi)graphs (`main.tex:252-272`). -/
theorem kGapsAlg_hasApproxRatio (A : OSCMAlgorithm) {α : ℝ}
    (hA_approx : A.HasApproxRatio α) (hA_di : A.IsDummyIndependent) :
    (kGapsAlg A).HasApproxRatio α := by
  rw [OSCMKGapsAlgorithm.hasApproxRatio_iff]
  intro n₁ n₂ G isDummy hunit π₁ k hfeas
  exact kGapsAlg_approx_core A (by linarith [A.one_le_of_hasApproxRatio hA_approx])
    G isDummy hunit π₁ k hfeas fun blocks _ _ ↦
    ⟨fun τ ↦ (A.hasApproxRatio_iff α).mp hA_approx n₁ _ (contractedGraph G isDummy blocks) π₁ τ,
     fun u v ↦ (A.isDummyIndependent_iff).mp hA_di n₁ _ _ (realSubgraph G isDummy) π₁
       (contractedEdgeMult G blocks) u v⟩

/-- **Theorem 2** (`thm:oscmkg`, `main.tex:252-254`): given a dummy-independent `α`-approximation
algorithm `A` for OSCM running in time `O(f(n, m))` (with `f` monotone in `(n, m)` and
`n + m ≤ f(n, m)`), there exists an `α`-approximation algorithm `B` for OSCM-kG running in time
`O(f(n, m) + |V₂^r| · |V₂^dm|² · k)` (for nontrivial instances `|V₂^r| ≥ 1, |V₂^dm| ≥ 1, k ≥ 1`;
and unconditionally in time `A_time + (n + m) + (|V₂^r| + 1)(|V₂^dm| + 1)²(k + 1)`). -/
theorem thm_oscmkg (A : OSCMAlgorithm) {α : ℝ} {f : ℕ → ℕ → ℕ}
    (hA_approx : A.HasApproxRatio α)
    (hA_di : A.IsDummyIndependent)
    (hA_time : A.HasRuntime f)
    (hf_mono : ∀ n₁ n₂ m₁ m₂, n₁ ≤ n₂ → m₁ ≤ m₂ → f n₁ m₁ ≤ f n₂ m₂)
    (hf_lin : ∀ n m, n + m ≤ f n m) :
    ∃ B : OSCMKGapsAlgorithm,
      B.HasApproxRatio α ∧
      ∃ C : ℕ, ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool)
        (π₁ : PermList (Fin n₁)) (k : ℕ),
        1 ≤ realCount n₂ isDummy → 1 ≤ dummyCount n₂ isDummy → 1 ≤ k →
        (B.run n₁ n₂ G isDummy π₁ k).time ≤
          C * (f (n₁ + n₂) G.numEdges +
            realCount n₂ isDummy * dummyCount n₂ isDummy ^ 2 * k) + C := by
  refine ⟨kGapsAlg A, kGapsAlg_hasApproxRatio A hA_approx hA_di, ?_⟩
  rcases (A.hasRuntime_iff f).mp hA_time with ⟨C, hC⟩
  refine ⟨C + 16, fun n₁ n₂ G isDummy π₁ k hnr hnd hk ↦ ?_⟩
  rw [kGapsAlg_time_eq]
  have hsub := hC n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁
  have hf_le : f (n₁ + realCount n₂ isDummy) (realSubgraph G isDummy).numEdges ≤
      f (n₁ + n₂) G.numEdges :=
    hf_mono _ _ _ _ (Nat.add_le_add_left (realCount_le n₂ isDummy) n₁)
      (numEdges_realSubgraph_le G isDummy)
  have hlin := hf_lin (n₁ + n₂) G.numEdges
  have hdp_bound :
      (realCount n₂ isDummy + 1) * (dummyCount n₂ isDummy + 1) *
        (dummyCount n₂ isDummy + 1) * (k + 1) ≤
      16 * (realCount n₂ isDummy * dummyCount n₂ isDummy ^ 2 * k) := by
    have h1 : realCount n₂ isDummy + 1 ≤ 2 * realCount n₂ isDummy := by omega
    have h2 : dummyCount n₂ isDummy + 1 ≤ 2 * dummyCount n₂ isDummy := by omega
    have h3 : k + 1 ≤ 2 * k := by omega
    calc
      (realCount n₂ isDummy + 1) * (dummyCount n₂ isDummy + 1) *
          (dummyCount n₂ isDummy + 1) * (k + 1)
        ≤ (2 * realCount n₂ isDummy) * (2 * dummyCount n₂ isDummy) *
            (2 * dummyCount n₂ isDummy) * (2 * k) := by gcongr
      _ = 16 * (realCount n₂ isDummy * dummyCount n₂ isDummy ^ 2 * k) := by ring
  have hmul : C * f (n₁ + realCount n₂ isDummy) (realSubgraph G isDummy).numEdges ≤
      C * f (n₁ + n₂) G.numEdges := Nat.mul_le_mul_left C hf_le
  have hscale_f : (C + 1) * f (n₁ + n₂) G.numEdges ≤ (C + 16) * f (n₁ + n₂) G.numEdges :=
    Nat.mul_le_mul_right _ (by omega)
  have hscale_dp : 16 * (realCount n₂ isDummy * dummyCount n₂ isDummy ^ 2 * k) ≤
      (C + 16) * (realCount n₂ isDummy * dummyCount n₂ isDummy ^ 2 * k) :=
    Nat.mul_le_mul_right _ (by omega)
  linarith

/-- Simple-graph specialization of Theorem 2: if `A` is only assumed to be a simple-graph
dummy-independent `α`-approximation and all dummy nodes in `G` have pairwise distinct bottom-layer
neighbors, then gap contraction preserves simplicity and `kGapsAlg A` achieves approximation ratio
`α` on `(G, isDummy, π₁, k)`. -/
theorem kGapsAlg_hasSimpleApproxRatio_distinctDummyNeighbors (A : OSCMAlgorithm) {α : ℝ}
    (hA_approx : A.HasSimpleApproxRatio α) (hA_di : A.IsSimpleDummyIndependent)
    {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool)
    (hsimple : G.IsSimple) (hunit : G.HasUnitDummyDegree isDummy)
    (hdist : ∀ (d₁ d₂ : Fin n₂) (hd₁ : isDummy d₁ = true) (hd₂ : isDummy d₂ = true),
      d₁ ≠ d₂ →
      G.uniqueNeighbor ((G.hasUnitDummyDegree_iff isDummy).mp hunit d₁ hd₁) ≠
      G.uniqueNeighbor ((G.hasUnitDummyDegree_iff isDummy).mp hunit d₂ hd₂))
    (π₁ : PermList (Fin n₁)) (k : ℕ) (hfeas : HasFeasibleKGaps isDummy k) :
    gapCount isDummy ((kGapsAlg A).run n₁ n₂ G isDummy π₁ k).ret ≤ k ∧
    ∀ π₂ : PermList (Fin n₂), gapCount isDummy π₂ ≤ k →
      (crossings G π₁ ((kGapsAlg A).run n₁ n₂ G isDummy π₁ k).ret : ℝ) ≤
        α * (crossings G π₁ π₂ : ℝ) := by
  exact kGapsAlg_approx_core A (by linarith [A.one_le_of_hasSimpleApproxRatio hA_approx])
    G isDummy hunit π₁ k hfeas fun blocks hbdum hbnd ↦ by
    have hE_simple : ∀ u t, contractedEdgeMult G blocks u t ≤ 1 := by
      intro u t
      unfold contractedEdgeMult
      let blk := blocks[t.1]'t.2
      have hblk_nd : blk.Nodup := (List.nodup_flatten.mp hbnd).1 blk (List.getElem_mem t.2)
      have hblk_dum : ∀ d ∈ blk, isDummy d = true := hbdum blk (List.getElem_mem t.2)
      -- At most one `d ∈ blk` has `G.edgeMult u d > 0`, and its multiplicity is 1
      have hgen : ∀ l : List (Fin n₂), l.Nodup → (∀ d ∈ l, isDummy d = true) →
          (l.map (fun d ↦ G.edgeMult u d)).sum ≤ 1 := by
        intro l hnd hl
        induction l with
        | nil => simp
        | cons d tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          have hd_dum : isDummy d = true := hl d List.mem_cons_self
          have hd_deg : G.degreeV₂ d = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit d hd_dum
          by_cases hpos : 0 < G.edgeMult u d
          · have hu_eq : u = G.uniqueNeighbor hd_deg := G.eq_uniqueNeighbor_of_pos hd_deg hpos
            have hud_le : G.edgeMult u d ≤ 1 := (G.isSimple_iff).mp hsimple u d
            have hrest_zero : (tl.map (fun d' ↦ G.edgeMult u d')).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro x hx
              rcases List.mem_map.mp hx with ⟨d', hd', rfl⟩
              have hd'_dum : isDummy d' = true := hl d' (List.mem_cons_of_mem _ hd')
              have hd'_deg : G.degreeV₂ d' = 1 :=
                (G.hasUnitDummyDegree_iff isDummy).mp hunit d' hd'_dum
              have hne : d ≠ d' := fun heq ↦ hnd.1 (heq ▸ hd')
              have hne_u : u ≠ G.uniqueNeighbor hd'_deg := by
                rw [hu_eq]
                exact hdist d d' hd_dum hd'_dum hne
              exact G.edgeMult_eq_zero_of_ne_uniqueNeighbor hd'_deg hne_u
            omega
          · have hud0 : G.edgeMult u d = 0 := by omega
            rw [hud0, zero_add]
            exact ih hnd.2 (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      exact hgen blk hblk_nd hblk_dum
    have hG'_simple : (contractedGraph G isDummy blocks).IsSimple := by
      rw [TwoLayerGraph.isSimple_iff]
      intro u v
      unfold contractedGraph
      by_cases hv : v.1 < realCount n₂ isDummy
      · have hv_eq : v = Fin.castAdd blocks.length ⟨v.1, hv⟩ := Fin.ext rfl
        rw [hv_eq, TwoLayerGraph.extendRight_castAdd]
        exact (TwoLayerGraph.isSimple_iff _).mp (realSubgraph_isSimple hsimple isDummy) u _
      · have hv_eq : v = Fin.natAdd (realCount n₂ isDummy)
            ⟨v.1 - realCount n₂ isDummy, by omega⟩ := by
          ext; simp only [Fin.val_natAdd]; omega
        rw [hv_eq, TwoLayerGraph.extendRight_natAdd]
        exact hE_simple u _
    exact ⟨fun τ ↦ (A.hasSimpleApproxRatio_iff α).mp hA_approx n₁ _
        (contractedGraph G isDummy blocks) hG'_simple π₁ τ,
      fun u v ↦ (A.isSimpleDummyIndependent_iff).mp hA_di n₁ _ _ (realSubgraph G isDummy)
        (realSubgraph_isSimple hsimple isDummy) π₁ (contractedEdgeMult G blocks) hE_simple u v⟩

/-! ### Formalization-Note Counterexample (`main.tex:271`) -/

/-- **Formalization note (`main.tex:271`)**: when two dummy nodes in the same gap share a common
bottom-layer neighbor `u ∈ V₁`, simple-graph contraction (capping edge multiplicities at 1)
strictly undercounts crossings (`1 < 2`), whereas multigraph contraction preserves the exact
crossing count (`2`). -/
theorem simple_contraction_fails_crossing_preservation :
    ∃ (G : TwoLayerGraph (Fin 2) (Fin 3)) (isDummy : Fin 3 → Bool) (π₁ : PermList (Fin 2))
      (π₂ : PermList (Fin 3)),
      G.IsSimple ∧ G.HasUnitDummyDegree isDummy ∧
      gapCount isDummy π₂ = 1 ∧
      crossings G π₁ π₂ = 2 ∧
      (let blocks : List (List (Fin 3)) := [[(1 : Fin 3), 2]]
       let G_c := contractedGraph G isDummy blocks
       let G_simple_c : TwoLayerGraph (Fin 2) (Fin (realCount 3 isDummy + blocks.length)) :=
         ⟨fun u v ↦ min 1 (G_c.edgeMult u v)⟩
       let τ : PermList (Fin (realCount 3 isDummy + blocks.length)) :=
         PermList.finRange (realCount 3 isDummy + blocks.length)
       crossings G_simple_c π₁ τ = 1 ∧ crossings G_c π₁ τ = 2) := by
  -- Real node `0` connects to `1 ∈ Fin 2`; two dummy nodes `1, 2` both connect to `0 ∈ Fin 2`.
  -- Placing `π₂ = [0, 1, 2]` (real node before the single gap `[1, 2]`) creates 2 crossings.
  let G : TwoLayerGraph (Fin 2) (Fin 3) :=
    ⟨fun u v ↦ if (u = 1 ∧ v = 0) ∨ (u = 0 ∧ (v = 1 ∨ v = 2)) then 1 else 0⟩
  let isDummy : Fin 3 → Bool := fun v ↦ v != 0
  let π₁ : PermList (Fin 2) := PermList.finRange 2
  let π₂ : PermList (Fin 3) := PermList.finRange 3
  refine ⟨G, isDummy, π₁, π₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TwoLayerGraph.isSimple_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · rw [TwoLayerGraph.hasUnitDummyDegree_iff]
    intro v hv
    fin_cases v
    · simp [isDummy] at hv
    · rw [TwoLayerGraph.degreeV₂_eq_sum]; decide
    · rw [TwoLayerGraph.degreeV₂_eq_sum]; decide
  · rw [gapCount_eq]
    have hmask : π₂.toList.map isDummy = [false, true, true] := by
      simp only [π₂, PermList.finRange_toList, isDummy]; decide
    rw [hmask]
    simp
  · rw [crossings_eq_sum]
    simp only [vertexPairCrossings_eq_sum, π₁, π₂, PermList.finRange_before_iff]
    decide
  · dsimp only
    have hrc : realCount 3 isDummy = 1 := by rw [realCount_eq]; decide
    have hlen : realCount 3 isDummy + ([[(1 : Fin 3), 2]] : List (List (Fin 3))).length = 2 := by
      simp only [hrc, List.length_singleton]
    let e : Fin (realCount 3 isDummy + ([[(1 : Fin 3), 2]] : List (List (Fin 3))).length) ≃ Fin 2 :=
      finCongr hlen
    have hmult_c : ∀ (u : Fin 2)
        (v : Fin (realCount 3 isDummy + ([[(1 : Fin 3), 2]] : List (List (Fin 3))).length)),
        (contractedGraph G isDummy [[(1 : Fin 3), 2]]).edgeMult u v =
          if (u = 1 ∧ v.1 = 0) then 1 else if (u = 0 ∧ v.1 = 1) then 2 else 0 := by
      intro u v
      unfold contractedGraph
      rw [TwoLayerGraph.extendRight_edgeMult]
      by_cases hv : v.1 < realCount 3 isDummy
      · simp only [hv, ↓reduceDIte]
        have h0 : ((realEquiv 3 isDummy).symm ⟨v.1, hv⟩).1 = 0 := by
          have hreal := ((realEquiv 3 isDummy).symm ⟨v.1, hv⟩).2
          have hval := ((realEquiv 3 isDummy).symm ⟨v.1, hv⟩).1
          fin_cases hval <;> simp_all [isDummy]
        have hv0 : v.1 = 0 := by omega
        rw [realSubgraph_edgeMult, h0, hv0]
        fin_cases u <;> decide
      · simp only [hv, ↓reduceDIte]
        have hv2 : v.1 < 2 := by have := v.2; simp only [List.length_singleton] at this; omega
        have hv1 : v.1 = 1 := by omega
        unfold contractedEdgeMult
        simp only [hv1, hrc, Nat.sub_self, List.getElem_cons_zero, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        fin_cases u <;> decide
    constructor
    · rw [crossings_eq_sum]
      refine (Fintype.sum_equiv e _ (fun a : Fin 2 ↦ ∑ b : Fin 2,
        if a.1 < b.1 then ∑ x : Fin 2, ∑ y : Fin 2,
          if y.1 < x.1 then
            min 1 (if x = 1 ∧ a.1 = 0 then 1 else if x = 0 ∧ a.1 = 1 then 2 else 0) *
            min 1 (if y = 1 ∧ b.1 = 0 then 1 else if y = 0 ∧ b.1 = 1 then 2 else 0)
          else 0 else 0) fun a ↦ ?_).trans (by decide)
      refine Fintype.sum_equiv e _ _ fun b ↦ ?_
      simp only [PermList.finRange_before_iff, vertexPairCrossings_eq_sum, π₁, hmult_c,
        e, finCongr_apply, Fin.val_cast]
    · rw [crossings_eq_sum]
      refine (Fintype.sum_equiv e _ (fun a : Fin 2 ↦ ∑ b : Fin 2,
        if a.1 < b.1 then ∑ x : Fin 2, ∑ y : Fin 2,
          if y.1 < x.1 then
            (if x = 1 ∧ a.1 = 0 then 1 else if x = 0 ∧ a.1 = 1 then 2 else 0) *
            (if y = 1 ∧ b.1 = 0 then 1 else if y = 0 ∧ b.1 = 1 then 2 else 0)
          else 0 else 0) fun a ↦ ?_).trans (by decide)
      refine Fintype.sum_equiv e _ _ fun b ↦ ?_
      simp only [PermList.finRange_before_iff, vertexPairCrossings_eq_sum, π₁, hmult_c,
        e, finCongr_apply, Fin.val_cast]

end Papers.arxiv_2502_20896
