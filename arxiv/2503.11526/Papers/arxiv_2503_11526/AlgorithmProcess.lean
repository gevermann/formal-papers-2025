module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.AlgorithmOverWeight
public import Papers.arxiv_2503_11526.AlgorithmUpdateMaximal
import Mathlib.Tactic.Abel

/-!
# Sum-of-Max Chain Partition: Child-Processing Loop (`processChildren`)

This module implements and verifies the child-processing loop of **Algorithm 1 (`compute_F(v)`)**
(`main.tex:513-521`), which for each child `c ∈ Child(v)` inserts `c` into `S_v`, shifts `W^{(c)}`
by `w_v`, invokes `Over-weight(c)`, melds `W^{(c)}` into `W^{(v)}`, shifts `\overline{H}^{(c)}` by
`a - F[c]`, and melds `\overline{H}^{(c)}` into `\overline{H}^{(v)}`. It then bridges the completed
loop state into the initial invariant `UpdateMaximalInv` (`P = ∅`) of Algorithm 3.

## Main definitions

* `processChildren`: executable child-processing loop of Algorithm 1.
* `ProcChildrenInv`: loop invariant parameterized by `(done, todo)` partitioning `Child(v)`.

## Main results

* `processChildren_spec`: full correctness, frame preservation, phase-time, and Tarjan amortized
  disjoint-set potential bounds for `processChildren`.
* `procDone_to_updateMaximalInv`: bridge from completed `ProcChildrenInv` (`todo = ∅`) to the
  initial `UpdateMaximalInv` (`P = ∅`).

## References

* Ruixi Luo, Taikun Zhu, Kai Jin, *Sum-of-Max Chain Partition of a Tree*, `arXiv:2503.11526`.
-/

public section

namespace Papers.arxiv_2503_11526

open Cslib.Algorithms.Lean
open Cslib.DataStructure.DisjointSet
open BinomialHeap DisjointSetRep

section ProcessChildren

variable {n : ℕ} {W C R : Type*}
  [AddCommGroup W] [LinearOrder W]
  [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R]

/-- Child-processing loop of Algorithm 1 (`main.tex:513-521`). -/
def processChildren (w : Fin n → W) (w₀ : W) (rk : Fin n → R)
    (repr : RootedTreeRepr n) (v : Fin n) (a : C) :
    List (Fin n) → AlgState n W C R → TimeM ℕ (AlgState n W C R × TimeBreakdown)
  | [], st => mkAlgRes st 0
  | c :: cs, st =>
      let rInsS := BinomialHeap.insert st.heapS v c (rk c)
      let rAddW := st.heapW.addAll c (w v)
      let st₁ : AlgState n W C R := { st with heapS := rInsS.ret, heapW := rAddW.ret }
      let rOW := overWeight w₀ repr c st₁
      let st₂ := rOW.ret.1
      let rMeldW := st₂.heapW.meld v c
      let b := a - st₂.dp c
      let rAddBH := BinomialHeap.addAll st₂.heapBH c b
      let rMeldBH := BinomialHeap.meld rAddBH.ret v c
      let st₃ : AlgState n W C R := { st₂ with heapW := rMeldW.ret, heapBH := rMeldBH.ret }
      let childBd : TimeBreakdown :=
        { main := rInsS.time + rAddW.time + rMeldW.time + rAddBH.time + rMeldBH.time + 1 }
      let recRes := processChildren w w₀ rk repr v a cs st₃
      mkAlgRes recRes.ret.1 (childBd + rOW.ret.2 + recRes.ret.2)

private theorem ite_congr_iff' {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : α} (h : p ↔ q) : (@ite _ p dp a b) = (@ite _ q dq a b) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, show ¬q from fun hq ↦ hp (h.mpr hq)]

private theorem ite_eq_left' {α : Type*} {p : Prop} {dp : Decidable p} {a b : α} (h : p) :
    (@ite _ p dp a b) = a := by simp [h]

private theorem ite_eq_right' {α : Type*} {p : Prop} {dp : Decidable p} {a b : α} (h : ¬p) :
    (@ite _ p dp a b) = b := by simp [h]

private theorem option_or_ite_eq' {α : Type*} {p q r : Prop}
    {dp : Decidable p} {dq : Decidable q} {dr : Decidable r} {a b c : α}
    (hp : p → a = c) (hq : ¬p → q → b = c) (hiff : p ∨ q ↔ r) :
    (@ite _ p dp (some a) none).or (@ite _ q dq (some b) none) =
      @ite _ r dr (some c) none := by
  by_cases h1 : p
  · have h3 : r := hiff.mp (Or.inl h1)
    simp [h1, h3, hp h1]
  · by_cases h2 : q
    · have h3 : r := hiff.mp (Or.inr h2)
      simp [h1, h2, h3, hq h1 h2]
    · have h3 : ¬r := fun hr ↦ (hiff.mpr hr).elim h1 h2
      simp [h1, h2, h3]

/-- Intermediate invariant while running `processChildren` on `todo`, having already processed
`done` (`done ⊔ todo = Child(v)`). -/
structure ProcChildrenInv {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (w : Fin n → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) (s : Fin n → C) (rk : Fin n → R)
    (v : Fin n) (done todo : Finset (Fin n))
    (st₀ st : AlgState n W C R) (sp₀ sp : StateSpec n W C R) : Prop where
  /-- Concrete data structures match `sp`. -/
  matches_st : st.Matches sp
  /-- Processed children are a subset of `Child(v)`. -/
  done_sub : done ⊆ childrenOf hT r v
  /-- Remaining children are a subset of `Child(v)`. -/
  todo_sub : todo ⊆ childrenOf hT r v
  /-- Processed and remaining children are disjoint. -/
  disj : Disjoint done todo
  /-- Processed and remaining children cover `Child(v)`. -/
  union_eq : done ∪ todo = childrenOf hT r v
  /-- Unprocessed children still satisfy their full `SubtreePost`. -/
  todo_post : ∀ c ∈ todo, SubtreePost hT r w w₀ hw s rk c st sp
  /-- All children have exact DP values stored in `st.dp`. -/
  dp_children : ∀ c ∈ childrenOf hT r v, st.dp c = dpVal hT r w w₀ hw s rk c
  /-- `W^{(v)}` accumulates `win_c ∩ win_v` across `c ∈ done` with keys `chainWeight v u`. -/
  mW_v : ∀ u, sp.mW v u =
    @ite _ (∃ c ∈ done, u ∈ window hT r w w₀ c ∩ window hT r w w₀ v) (Classical.propDecidable _)
      (some (chainWeight hT r w v u)) none
  /-- Non-`v` heaps in `W` touching processed child subtrees are empty. -/
  mW_done : ∀ c ∈ done, ∀ h u, (h ∈ subtreeFinset hT r c ∨ u ∈ subtreeFinset hT r c) →
    h ≠ v → sp.mW h u = none
  /-- `S_v` contains processed children that remain inside `win_v`. -/
  mS_v : ∀ u, sp.mS v u =
    @ite _ (u ∈ done ∧ u ∈ window hT r w w₀ v) (Classical.propDecidable _) (some (rk u)) none
  /-- `S`-heaps inside processed child subtrees contain `win*_c ∩ win_v` links. -/
  mS_done : ∀ c ∈ done, ∀ h u, (h ∈ subtreeFinset hT r c ∨ u ∈ subtreeFinset hT r c) →
    h ≠ v →
      sp.mS h u =
        @ite _ (h ∈ winStar hT r w w₀ rk c ∧ u ∈ winStar hT r w w₀ rk c ∩ window hT r w w₀ v ∧
          u ≠ c ∧ nextRankMax hT r rk c u = h) (Classical.propDecidable _) (some (rk u)) none
  /-- `H_v` holds only `(v, cost(v, v))`. -/
  mH_v : ∀ u, sp.mH v u =
    @ite _ (u = v) (Classical.propDecidable _) (some (dpCost hT r w w₀ hw s rk v v)) none
  /-- `H`-heaps inside processed child subtrees hold buckets restricted to `win_v`. -/
  mH_done : ∀ c ∈ done, ∀ h u, (h ∈ subtreeFinset hT r c ∨ u ∈ subtreeFinset hT r c) →
    sp.mH h u =
      @ite _ (u ∈ window hT r w w₀ v ∧ InBucket hT r w w₀ rk c h u) (Classical.propDecidable _)
        (some (dpCost hT r w w₀ hw s rk h u)) none
  /-- Each `x ∈ win*_c ∩ win_v` (`c ∈ done`) has a bucket-minimizing `repBH x`. -/
  repBH_done_some : ∀ c ∈ done, ∀ x ∈ winStar hT r w w₀ rk c ∩ window hT r w w₀ v,
    ∃ z, st.repBH x = some z ∧ z ∈ window hT r w w₀ v ∧ InBucket hT r w w₀ rk c x z ∧
      ∀ i ∈ window hT r w w₀ v, InBucket hT r w w₀ rk c x i →
        dpCost hT r w w₀ hw s rk x z ≤ dpCost hT r w w₀ hw s rk x i
  /-- Vertices of processed child subtrees outside `win*_c ∩ win_v` have `repBH x = none`. -/
  repBH_done_none : ∀ c ∈ done, ∀ x ∈ subtreeFinset hT r c,
    x ∉ winStar hT r w w₀ rk c ∩ window hT r w w₀ v → st.repBH x = none
  /-- `v` itself has `repBH v = none` prior to Step 6. -/
  v_repBH_none : st.repBH v = none
  /-- `\overline{H}^{(v)}` accumulates shifted representatives from `done`. -/
  mBH_v : ∀ u, sp.mBH v u =
    @ite _ (∃ c ∈ done, ∃ x ∈ winStar hT r w w₀ rk c ∩ window hT r w w₀ v,
        st.repBH x = some u) (Classical.propDecidable _)
      (some (chainsum hT r w w₀ hw s rk v u + s (bucketOwner hT r rk (childAnc hT r v u) u))) none
  /-- Non-`v` heaps in `\overline{H}` touching processed child subtrees are empty. -/
  mBH_done : ∀ c ∈ done, ∀ h u, (h ∈ subtreeFinset hT r c ∨ u ∈ subtreeFinset hT r c) →
    h ≠ v → sp.mBH h u = none
  /-- `v` does not appear as an element in any non-`v` heap. -/
  v_as_u_empty : ∀ h, h ≠ v →
    sp.mW h v = none ∧ sp.mS h v = none ∧ sp.mH h v = none ∧ sp.mBH h v = none
  /-- `v` is its own disjoint-set representative. -/
  v_owner : sp.ownerDS v = v
  /-- Disjoint-set owners of vertices in processed child subtrees stay inside them. -/
  owner_done_mem : ∀ c ∈ done, ∀ u ∈ subtreeFinset hT r c, sp.ownerDS u ∈ subtreeFinset hT r c
  /-- Disjoint-set owners on `win_c` (`c ∈ done`) equal `bucketOwner c`. -/
  owner_done_win : ∀ c ∈ done, ∀ u ∈ window hT r w w₀ c, sp.ownerDS u = bucketOwner hT r rk c u
  /-- No vertex outside `T_v` has its representative inside `T_v`. -/
  owner_outside : ∀ u ∉ subtreeFinset hT r v, sp.ownerDS u ∉ subtreeFinset hT r v
  /-- Frame outside `T_v` is preserved relative to `(st₀, sp₀)`. -/
  frame : FramePreserved hT r v st₀ st sp₀ sp

/-- Full specification of the child-processing loop `processChildren` (`main.tex:513-521`). -/
theorem processChildren_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (st₀ : AlgState n W C R) (sp₀ : StateSpec n W C R)
    (a : C) (ha : a = chainsum hT r w w₀ hw s rk v v) :
    ∀ (cs : List (Fin n)) (done : Finset (Fin n))
      (st : AlgState n W C R) (sp : StateSpec n W C R),
      cs.Nodup →
      ProcChildrenInv hT r w w₀ hw s rk v done cs.toFinset st₀ st sp₀ sp →
      let res := processChildren w w₀ rk repr v a cs st
      ∃ sp' : StateSpec n W C R,
        ProcChildrenInv hT r w w₀ hw s rk v (childrenOf hT r v) ∅ st₀ res.ret.1 sp₀ sp' ∧
        res.ret.2.owHeap ≤
          80 * (∑ c ∈ cs.toFinset, (window hT r w w₀ c \ window hT r w w₀ v).card) *
              (Nat.log 2 n + 1) +
            4 * cs.length * (Nat.log 2 n + 1) ∧
        res.ret.2.owDs ≤
          8 * (∑ c ∈ cs.toFinset, (window hT r w w₀ c \ window hT r w w₀ v).card) *
            (Nat.log 2 n + 1) ∧
        res.ret.2.umHeap = 0 ∧ res.ret.2.umDs = 0 ∧
        res.ret.2.main ≤ 27 * cs.length * (Nat.log 2 n + 1) ∧
        res.ret.2.owDs + res.ret.1.ds.potential sp'.pDS ≤
          st.ds.potential sp.pDS +
            (∑ c ∈ cs.toFinset, (window hT r w w₀ c \ window hT r w w₀ v).card) *
              (10 * Nat.inverseAckermann n + 6) := by
  classical
  intro cs
  induction cs with
  | nil =>
    intro done st sp _ hinv
    have hdone : done = childrenOf hT r v := by simpa using hinv.union_eq
    simp only [processChildren, mkAlgRes_ret, List.toFinset_nil, Finset.sum_empty, List.length_nil]
    refine ⟨sp, hdone ▸ hinv, by simp, by simp, by rfl, by rfl, by simp, by simp⟩
  | cons c cs ih =>
    intro done st sp hnd hinv
    rw [List.nodup_cons] at hnd
    obtain ⟨hc_not_cs, hnd_cs⟩ := hnd
    have hc_todo : c ∈ (c :: cs).toFinset := by simp
    have hc_child : hT.IsChild r v c := mem_childrenOf.mp (hinv.todo_sub hc_todo)
    have hvc_ne : v ≠ c := hc_child.ne
    have hc_not_done : c ∉ done := Finset.disjoint_right.mp hinv.disj hc_todo
    have hc_post := hinv.todo_post c hc_todo
    have hc_Tc : c ∈ subtreeFinset hT r c := mem_subtreeFinset.mpr (hT.isAncestor_refl r c)
    have hv_not_Tc : v ∉ subtreeFinset hT r c := notMem_subtreeFinset_child hc_child
    -- Step 1: insert c into S_v
    have hc_S_fresh : ∀ h', sp.mS h' c = none := by
      intro h'
      rw [hc_post.mS_eq h' c (Or.inr hc_Tc)]
      simp
    obtain ⟨hinsS_val, hinsS_t⟩ :=
      BinomialHeap.insert_spec hinv.matches_st.validS v c (rk c) hc_S_fresh
    -- Step 2: addAll w_v to W^{(c)}
    obtain ⟨haddW_val, haddW_t⟩ :=
      st.heapW.addAll_spec hinv.matches_st.validW c (w v)
    set st₁ : AlgState n W C R :=
      { st with
        heapS := (BinomialHeap.insert st.heapS v c (rk c)).ret
        heapW := (st.heapW.addAll c (w v)).ret }
    set sp₁ : StateSpec n W C R :=
      { sp with
        mS := fun h' u' ↦ if h' = v ∧ u' = c then some (rk c) else sp.mS h' u'
        mW := fun h' u' ↦ if h' = c then (sp.mW c u').map (· + w v) else sp.mW h' u' }
    -- Establish OverWeightInv for st₁, sp₁
    have how_inv : OverWeightInv hT r w w₀ hw s rk v c (window hT r w w₀ c) st₁ sp₁ := by
      refine ⟨⟨haddW_val, hinsS_val, hinv.matches_st.validH, hinv.matches_st.validBH,
          hinv.matches_st.validDS, hinv.matches_st.faithful⟩,
        Finset.Subset.refl _, Finset.inter_subset_left,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.v_owner, hc_post.ownerDS_win, hc_post.ownerDS_mem⟩
      · intro h' u' hmem
        dsimp only [sp₁]
        by_cases hh'c : h' = c
        · subst h'
          simp only [↓reduceIte]
          rw [hc_post.mW_eq c u' (Or.inl hc_Tc)]
          by_cases hu' : u' ∈ window hT r w w₀ c
          · simp only [hu', and_self, ↓reduceIte, Option.map_some]
            exact congrArg some
              ((add_comm _ _).trans (chainWeight_child hT w hc_child (mem_window.mp hu').1).symm)
          · simp [hu']
        · simp only [hh'c, false_and, ↓reduceIte]
          rw [hc_post.mW_eq h' u' hmem]
          simp [hh'c]
      · intro h' u' hu'_Tc
        dsimp only [sp₁]
        by_cases hu'c : u' = c
        · subst u'
          have hc_st : c ∈ winStar hT r w w₀ rk c := self_mem_winStar (hw c)
          have hc_w : c ∈ window hT r w w₀ c := (mem_winStar.mp hc_st).1
          by_cases hh'v : h' = v
          · subst h'
            simp [hc_w, hc_st]
          · simp only [hh'v, false_and, ↓reduceIte]
            rw [hc_post.mS_eq h' c (Or.inr hc_Tc)]
            rw [ite_eq_right' (fun h ↦ h.2.2.1 rfl), ite_eq_right' (fun h ↦ h.2.2)]
        · simp only [hu'c, and_false, ↓reduceIte]
          rw [hc_post.mS_eq h' u' (Or.inr hu'_Tc)]
          refine ite_congr_iff' ?_
          constructor
          · rintro ⟨_, hu'_st, _, hnext⟩
            exact ⟨(mem_winStar.mp hu'_st).1, hu'_st, hnext.symm⟩
          · rintro ⟨hu'_w, hu'_st, hh'eq⟩
            have hnext_st : nextRankMax hT r rk c u' ∈ winStar hT r w w₀ rk c := by
              have hprop := nextRankMax_mem_properChain rk (mem_window.mp hu'_w).1 hu'c
              exact mem_winStar.mpr
                ⟨mem_window_of_isAncestor_mem_window hT hw0 w₀
                  (mem_properChainVertices.mp hprop).2.1
                  (mem_properChainVertices.mp hprop).2.2 hu'_w,
                 nextRankMax_isRankMaximal rk (mem_window.mp hu'_w).1 hu'c⟩
            exact ⟨hh'eq ▸ hnext_st, hu'_st, hu'c, hh'eq.symm⟩
      · intro h' u' hh'_Tc hu'_not_Tc
        have hu'c : u' ≠ c := fun h ↦ hu'_not_Tc (h ▸ hc_Tc)
        dsimp only [sp₁]
        simp only [hu'c, and_false, ↓reduceIte]
        rw [hc_post.mS_eq h' u' (Or.inl hh'_Tc)]
        refine ite_eq_right' fun h ↦ ?_
        exact hu'_not_Tc (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp h.2.1).1).1)
      · intro h' u' hmem
        dsimp only [sp₁]
        rw [hc_post.mH_eq h' u' hmem]
        refine ite_congr_iff' ?_
        exact ⟨fun hB ↦ ⟨((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.1, hB⟩, fun h ↦ h.2⟩
      · intro x hx _
        obtain ⟨z, hz_r, hz_B, hz_m⟩ := hc_post.repBH_mem x hx
        exact ⟨z, hz_r, ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1, hz_B,
          fun i _ hiB ↦ hz_m i hiB⟩
      · intro x hx hall
        exact (hall x (mem_winStar.mp hx).1 (inBucket_iff.mpr ⟨hx, Or.inl rfl⟩)).elim
      · exact hc_post.repBH_none
      · exact hc_post.mBH_eq
    -- Step 3: Call overWeight w₀ repr c st₁
    obtain ⟨sp₂, how_post, how_fr, howH_le, howD_le, how_umH, how_umD, how_main, how_tar⟩ :=
      overWeight_spec hT hw0 w₀ hw s rk hrepr hc_child how_inv
    set rOW := overWeight w₀ repr c st₁
    set st₂ := rOW.ret.1
    -- Step 4: meld W^{(c)} into W^{(v)}, addAll bH^{(c)} by a - dp c, meld bH^{(c)} into bH^{(v)}
    obtain ⟨hmeldW_val, hmeldW_t⟩ :=
      st₂.heapW.meld_spec how_post.matches_st.validW hvc_ne
    set b := a - st₂.dp c
    have hb_eq : b = chainsum hT r w w₀ hw s rk v v - dpVal hT r w w₀ hw s rk c := by
      dsimp only [b]
      rw [ha, how_fr.ds_dp_eq.2.2]
      exact congrArg (chainsum hT r w w₀ hw s rk v v - ·)
        (hinv.dp_children c (mem_childrenOf.mpr hc_child))
    obtain ⟨haddBH_val, haddBH_t⟩ :=
      BinomialHeap.addAll_spec how_post.matches_st.validBH c b
    obtain ⟨hmeldBH_val, hmeldBH_t⟩ :=
      BinomialHeap.meld_spec haddBH_val hvc_ne
    set st₃ : AlgState n W C R :=
      { st₂ with
        heapW := (st₂.heapW.meld v c).ret
        heapBH := (BinomialHeap.meld (BinomialHeap.addAll st₂.heapBH c b).ret v c).ret }
    set sp₃ : StateSpec n W C R :=
      { sp₂ with
        mW := fun h' u' ↦ if h' = v then (sp₂.mW v u').or (sp₂.mW c u')
          else if h' = c then none else sp₂.mW h' u'
        mBH := fun h' u' ↦ if h' = v then (sp₂.mBH v u').or ((sp₂.mBH c u').map (· + b))
          else if h' = c then none else sp₂.mBH h' u' }
    have hmeldBH_val' : IsValidForest st₃.heapBH sp₃.mBH := by
      have hfun : (fun h' u' ↦
          if h' = v then
            (if v = c then (sp₂.mBH c u').map (· + b) else sp₂.mBH v u').or
              (if c = c then (sp₂.mBH c u').map (· + b) else sp₂.mBH c u')
          else if h' = c then none
          else if h' = c then (sp₂.mBH c u').map (· + b) else sp₂.mBH h' u') = sp₃.mBH := by
        funext h' u'
        dsimp only [sp₃]
        by_cases h1 : h' = v
        · simp [h1, hvc_ne]
        · by_cases h2 : h' = c <;> simp [h1, h2, hvc_ne.symm]
      rw [← hfun]
      exact hmeldBH_val
    -- Helper: sp₂ outside T_c equals sp₁ (hence sp!)
    have hsp₂_out : ∀ h' u', h' ∉ subtreeFinset hT r c → u' ∉ subtreeFinset hT r c →
        sp₂.mW h' u' = sp.mW h' u' ∧ sp₂.mH h' u' = sp.mH h' u' ∧
        sp₂.mBH h' u' = sp.mBH h' u' := by
      intro h' u' hh' hu'
      have hne : h' ≠ c := fun h ↦ hh' (h ▸ hc_Tc)
      have heq := how_fr.heaps_eq h' u' hh' hu'
      exact ⟨heq.1.trans (by simp [sp₁, hne]), heq.2.1, heq.2.2⟩
    have hsp₂_mS_out : ∀ h' u', u' ∉ subtreeFinset hT r c → sp₂.mS h' u' = sp.mS h' u' := by
      intro h' u' hu'
      have hne : u' ≠ c := fun h ↦ hu' (h ▸ hc_Tc)
      exact (how_fr.mS_outside h' u' hu').trans (by simp [sp₁, hne])
    have hsp₂_v_W : ∀ u', sp₂.mW v u' = sp.mW v u' := by
      intro u'
      by_cases hu'_Tc : u' ∈ subtreeFinset hT r c
      · rw [how_post.mW_eq v u' (Or.inr hu'_Tc), hinv.mW_v u']
        simp only [hvc_ne, false_and, ↓reduceIte]
        refine (ite_eq_right' fun h ↦ ?_).symm
        obtain ⟨c', hc'_d, hu'_w⟩ := h
        have hc'c : c' = c := isChild_unique_of_mem_subtree
          (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child
          (mem_subtreeFinset.mpr (mem_window.mp (Finset.mem_inter.mp hu'_w).1).1) hu'_Tc
        exact hc_not_done (hc'c ▸ hc'_d)
      · exact (hsp₂_out v u' hv_not_Tc hu'_Tc).1
    have hsp₂_v_BH : ∀ u', sp₂.mBH v u' = sp.mBH v u' := by
      intro u'
      by_cases hu'_Tc : u' ∈ subtreeFinset hT r c
      · rw [how_post.mBH_eq v u' (Or.inr hu'_Tc), hinv.mBH_v u']
        simp only [hvc_ne, false_and, ↓reduceIte]
        refine (ite_eq_right' fun h ↦ ?_).symm
        obtain ⟨c', hc'_d, x, hx, hrep⟩ := h
        obtain ⟨z, hz_r, _, hz_B, _⟩ := hinv.repBH_done_some c' hc'_d x hx
        have hzu : z = u' := Option.some.inj (hz_r.symm.trans hrep)
        have hu'_Tc' : u' ∈ subtreeFinset hT r c' :=
          hzu ▸ mem_subtreeFinset.mpr
            (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1
        have hc'c : c' = c := isChild_unique_of_mem_subtree
          (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hu'_Tc' hu'_Tc
        exact hc_not_done (hc'c ▸ hc'_d)
      · exact (hsp₂_out v u' hv_not_Tc hu'_Tc).2.2
    -- Establish ProcChildrenInv for (insert c done, cs.toFinset, st₃, sp₃)
    set done' := insert c done
    have hinv₃ : ProcChildrenInv hT r w w₀ hw s rk v done' cs.toFinset st₀ st₃ sp₀ sp₃ := by
      refine ⟨⟨hmeldW_val, how_post.matches_st.validS, how_post.matches_st.validH,
          hmeldBH_val', how_post.matches_st.validDS, how_post.matches_st.faithful⟩,
        Finset.insert_subset (mem_childrenOf.mpr hc_child) hinv.done_sub,
        fun c' hc' ↦ hinv.todo_sub (by simp [List.mem_toFinset.mp hc']),
        Finset.disjoint_insert_left.mpr ⟨by simpa [List.mem_toFinset] using hc_not_cs,
          Finset.disjoint_of_subset_right (fun x hx ↦ by simp [List.mem_toFinset.mp hx]) hinv.disj⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext x
        have := Finset.ext_iff.mp hinv.union_eq x
        simp only [done', Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at this ⊢
        tauto
      · -- todo_post for c' ∈ cs.toFinset
        intro c' hc'
        have hc'_old : c' ∈ (c :: cs).toFinset := by simp [List.mem_toFinset.mp hc']
        have hc'_ne : c' ≠ c := fun h ↦ hc_not_cs (h ▸ List.mem_toFinset.mp hc')
        have hc'_child : hT.IsChild r v c' := mem_childrenOf.mp (hinv.todo_sub hc'_old)
        have hdisj_cc' : Disjoint (subtreeFinset hT r c') (subtreeFinset hT r c) :=
          disjoint_subtreeFinset_of_isChild_ne hc'_child hc_child hc'_ne
        have hc'_post := hinv.todo_post c' hc'_old
        have hnot_v_Tc' : v ∉ subtreeFinset hT r c' := notMem_subtreeFinset_child hc'_child
        have hTc'_to_notTc : ∀ x ∈ subtreeFinset hT r c', x ∉ subtreeFinset hT r c :=
          fun x hx ↦ Finset.disjoint_left.mp hdisj_cc' hx
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h' u' hmem
          dsimp only [sp₃]
          by_cases hh'v : h' = v
          · subst h'
            have hu'_Tc' : u' ∈ subtreeFinset hT r c' := hmem.resolve_left hnot_v_Tc'
            simp only [↓reduceIte, hsp₂_v_W u']
            rw [hinv.mW_v u', how_post.mW_eq c u' (Or.inl hc_Tc)]
            have h1 : ¬∃ c'' ∈ done, u' ∈ window hT r w w₀ c'' ∩ window hT r w w₀ v := by
              rintro ⟨c'', hc''_d, hu''⟩
              have hc''_c' : c'' = c' := isChild_unique_of_mem_subtree
                (mem_childrenOf.mp (hinv.done_sub hc''_d)) hc'_child
                (mem_subtreeFinset.mpr (mem_window.mp (Finset.mem_inter.mp hu'').1).1) hu'_Tc'
              exact Finset.disjoint_left.mp hinv.disj (hc''_c' ▸ hc''_d) hc'_old
            have h2 : ¬(c = c ∧ u' ∈ window hT r w w₀ c ∩ window hT r w w₀ v) := by
              rintro ⟨_, hu''⟩
              exact hTc'_to_notTc u' hu'_Tc'
                (mem_subtreeFinset.mpr (mem_window.mp (Finset.mem_inter.mp hu'').1).1)
            rw [ite_eq_right' h1, ite_eq_right' h2]
            exact (ite_eq_right' fun h ↦ hc'_child.ne h.1).symm
          · by_cases hh'c : h' = c
            · subst h'
              simp only [hh'v, ↓reduceIte]
              exact (ite_eq_right' fun h ↦ hc'_ne.symm h.1).symm
            · simp only [hh'v, hh'c, ↓reduceIte]
              by_cases h_in_Tc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
              · rw [how_post.mW_eq h' u' h_in_Tc]
                simp only [hh'c, false_and, ↓reduceIte]
                refine (ite_eq_right' fun h ↦ ?_).symm
                rcases h_in_Tc with hh'_Tc | hu'_Tc
                · exact hTc'_to_notTc c' (mem_subtreeFinset.mpr (hT.isAncestor_refl r c'))
                    (h.1 ▸ hh'_Tc)
                · exact hTc'_to_notTc u' (mem_subtreeFinset.mpr (mem_window.mp h.2).1) hu'_Tc
              · push Not at h_in_Tc
                rw [(hsp₂_out h' u' h_in_Tc.1 h_in_Tc.2).1]
                exact hc'_post.mW_eq h' u' hmem
        · intro h' u' hmem
          dsimp only [sp₃]
          by_cases hu'_Tc : u' ∈ subtreeFinset hT r c
          · rw [how_post.mS_in h' u' hu'_Tc]
            have h1 : ¬(u' ∈ window hT r w w₀ c ∩ window hT r w w₀ v ∧
                u' ∈ winStar hT r w w₀ rk c ∧
                h' = if u' = c then v else nextRankMax hT r rk c u') := by
              rintro ⟨_, _, hh'eq⟩
              have hh'_Tc' : h' ∈ subtreeFinset hT r c' :=
                hmem.resolve_right (fun h ↦ hTc'_to_notTc u' h hu'_Tc)
              by_cases hu'c : u' = c
              · simp only [hu'c, ↓reduceIte] at hh'eq
                exact hnot_v_Tc' (hh'eq ▸ hh'_Tc')
              · simp only [hu'c, ↓reduceIte] at hh'eq
                have hnext_Tc : nextRankMax hT r rk c u' ∈ subtreeFinset hT r c :=
                  mem_subtreeFinset.mpr (mem_properChainVertices.mp
                    (nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hu'_Tc) hu'c)).2.1
                exact hTc'_to_notTc h' hh'_Tc' (hh'eq ▸ hnext_Tc)
            have h2 : ¬(h' ∈ winStar hT r w w₀ rk c' ∧ u' ∈ winStar hT r w w₀ rk c' ∧
                u' ≠ c' ∧ nextRankMax hT r rk c' u' = h') := fun h ↦
              hTc'_to_notTc u' (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp h.2.1).1).1)
                hu'_Tc
            rw [ite_eq_right' h1, ite_eq_right' h2]
          · rw [hsp₂_mS_out h' u' hu'_Tc]
            exact hc'_post.mS_eq h' u' hmem
        · intro h' u' hmem
          dsimp only [sp₃]
          by_cases h_in_Tc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
          · rw [how_post.mH_eq h' u' h_in_Tc]
            have h1 : ¬(u' ∈ window hT r w w₀ c ∩ window hT r w w₀ v ∧
                InBucket hT r w w₀ rk c h' u') := by
              rintro ⟨_, hB⟩
              have hh'_Tc : h' ∈ subtreeFinset hT r c :=
                mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp (inBucket_iff.mp hB).1).1).1
              have hu'_Tc : u' ∈ subtreeFinset hT r c :=
                mem_subtreeFinset.mpr
                  (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.1).1
              rcases hmem with hh' | hu'
              · exact hTc'_to_notTc h' hh' hh'_Tc
              · exact hTc'_to_notTc u' hu' hu'_Tc
            have h2 : ¬InBucket hT r w w₀ rk c' h' u' := by
              intro hB
              have hh'_Tc' : h' ∈ subtreeFinset hT r c' :=
                mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp (inBucket_iff.mp hB).1).1).1
              have hu'_Tc' : u' ∈ subtreeFinset hT r c' :=
                mem_subtreeFinset.mpr
                  (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.1).1
              rcases h_in_Tc with hh' | hu'
              · exact hTc'_to_notTc h' hh'_Tc' hh'
              · exact hTc'_to_notTc u' hu'_Tc' hu'
            rw [ite_eq_right' h1, ite_eq_right' h2]
          · push Not at h_in_Tc
            rw [(hsp₂_out h' u' h_in_Tc.1 h_in_Tc.2).2.1]
            exact hc'_post.mH_eq h' u' hmem
        · intro x hx
          have hx_not_Tc : x ∉ subtreeFinset hT r c :=
            hTc'_to_notTc x (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1)
          obtain ⟨z, hz_r, hz_B, hz_m⟩ := hc'_post.repBH_mem x hx
          exact ⟨z, (how_fr.repBH_outside x hx_not_Tc).trans hz_r, hz_B, hz_m⟩
        · intro x hx hx_nst
          exact (how_fr.repBH_outside x (hTc'_to_notTc x hx)).trans
            (hc'_post.repBH_none x hx hx_nst)
        · intro h' u' hmem
          dsimp only [sp₃, st₃]
          by_cases hh'v : h' = v
          · subst h'
            have hu'_Tc' : u' ∈ subtreeFinset hT r c' := hmem.resolve_left hnot_v_Tc'
            simp only [↓reduceIte, hsp₂_v_BH u']
            rw [hinv.mBH_v u', how_post.mBH_eq c u' (Or.inl hc_Tc)]
            have h1 : ¬∃ c'' ∈ done, ∃ x ∈ winStar hT r w w₀ rk c'' ∩ window hT r w w₀ v,
                st.repBH x = some u' := by
              rintro ⟨c'', hc''_d, x, hx, hrep⟩
              obtain ⟨z, hz_r, _, hz_B, _⟩ := hinv.repBH_done_some c'' hc''_d x hx
              have hzu : z = u' := Option.some.inj (hz_r.symm.trans hrep)
              have hu'_Tc'' : u' ∈ subtreeFinset hT r c'' :=
                hzu ▸ mem_subtreeFinset.mpr
                  (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1
              have hc''_c' : c'' = c' := isChild_unique_of_mem_subtree
                (mem_childrenOf.mp (hinv.done_sub hc''_d)) hc'_child hu'_Tc'' hu'_Tc'
              exact Finset.disjoint_left.mp hinv.disj (hc''_c' ▸ hc''_d) hc'_old
            have h2 : ¬(c = c ∧ ∃ x ∈ winStar hT r w w₀ rk c, st₂.repBH x = some u') := by
              rintro ⟨_, x, hx, hrep⟩
              have hne_x : ∃ u ∈ window hT r w w₀ c ∩ window hT r w w₀ v,
                  InBucket hT r w w₀ rk c x u := by
                by_contra hall; push Not at hall
                rw [how_post.repBH_none_empty x hx hall] at hrep; cases hrep
              obtain ⟨z, hz_r, _, hz_B, _⟩ := how_post.repBH_some x hx hne_x
              have hzu : z = u' := Option.some.inj (hz_r.symm.trans hrep)
              exact hTc'_to_notTc u' hu'_Tc' (hzu ▸ mem_subtreeFinset.mpr
                (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1)
            rw [ite_eq_right' h1, ite_eq_right' h2]
            exact (ite_eq_right' fun h ↦ hc'_child.ne h.1).symm
          · by_cases hh'c : h' = c
            · subst h'
              simp only [hh'v, ↓reduceIte]
              exact (ite_eq_right' fun h ↦ hc'_ne.symm h.1).symm
            · simp only [hh'v, hh'c, ↓reduceIte]
              by_cases h_in_Tc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
              · rw [how_post.mBH_eq h' u' h_in_Tc]
                simp only [hh'c, false_and, ↓reduceIte]
                refine (ite_eq_right' fun h ↦ ?_).symm
                rcases h_in_Tc with hh'_Tc | hu'_Tc
                · exact hTc'_to_notTc c' (mem_subtreeFinset.mpr (hT.isAncestor_refl r c'))
                    (h.1 ▸ hh'_Tc)
                · obtain ⟨_, x, hx, hrep⟩ := h
                  obtain ⟨z, hz_r, hz_B, _⟩ := hc'_post.repBH_mem x hx
                  have hzu : z = u' := Option.some.inj
                    ((how_fr.repBH_outside x (hTc'_to_notTc x
                      (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1))).trans hz_r
                      |>.symm.trans hrep)
                  exact hTc'_to_notTc u' (hzu ▸ mem_subtreeFinset.mpr
                    (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1)
                    hu'_Tc
              · push Not at h_in_Tc
                rw [(hsp₂_out h' u' h_in_Tc.1 h_in_Tc.2).2.2, hc'_post.mBH_eq h' u' hmem]
                refine ite_congr_iff' ?_
                constructor
                · rintro ⟨rfl, x, hx, hrep⟩
                  exact ⟨rfl, x, hx, (how_fr.repBH_outside x (hTc'_to_notTc x
                    (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1))).trans hrep⟩
                · rintro ⟨rfl, x, hx, hrep⟩
                  exact ⟨rfl, x, hx, (how_fr.repBH_outside x (hTc'_to_notTc x
                    (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1))).symm.trans
                    hrep⟩
        · intro u hu
          dsimp only [sp₃]; rw [how_fr.ds_dp_eq.2.1]; exact hc'_post.ownerDS_mem u hu
        · intro u hu
          dsimp only [sp₃]; rw [how_fr.ds_dp_eq.2.1]; exact hc'_post.ownerDS_win u hu
        · dsimp only [st₃]; rw [how_fr.ds_dp_eq.2.2]; exact hc'_post.dp_eq
      · -- dp_children
        intro c' hc'
        dsimp only [st₃]; rw [how_fr.ds_dp_eq.2.2]; exact hinv.dp_children c' hc'
      · -- mW_v
        intro u
        dsimp only [sp₃]
        simp only [↓reduceIte, hsp₂_v_W u]
        rw [hinv.mW_v u, how_post.mW_eq c u (Or.inl hc_Tc)]
        refine option_or_ite_eq' (fun _ ↦ rfl) (fun _ _ ↦ rfl) ?_
        constructor
        · rintro (⟨c', hc', hu'⟩ | ⟨_, hu'⟩)
          · exact ⟨c', Finset.mem_insert_of_mem hc', hu'⟩
          · exact ⟨c, Finset.mem_insert_self c done, hu'⟩
        · rintro ⟨c', hc', hu'⟩
          rcases Finset.mem_insert.mp hc' with rfl | hc'_d
          · exact Or.inr ⟨rfl, hu'⟩
          · exact Or.inl ⟨c', hc'_d, hu'⟩
      · -- mW_done
        intro c' hc' h' u' hmem hh'v
        dsimp only [sp₃]
        simp only [hh'v, ↓reduceIte]
        by_cases hh'c : h' = c
        · simp [hh'c]
        · simp only [hh'c, ↓reduceIte]
          rcases Finset.mem_insert.mp hc' with rfl | hc'_d
          · rw [how_post.mW_eq h' u' hmem]; simp [hh'c]
          · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
            have hdisj := disjoint_subtreeFinset_of_isChild_ne
              (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
            by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
            · rw [how_post.mW_eq h' u' hTc]; simp [hh'c]
            · push Not at hTc
              rw [(hsp₂_out h' u' hTc.1 hTc.2).1]
              exact hinv.mW_done c' hc'_d h' u' hmem hh'v
      · -- mS_v
        intro u
        dsimp only [sp₃]
        by_cases hu_Tc : u ∈ subtreeFinset hT r c
        · rw [how_post.mS_in v u hu_Tc]
          refine ite_congr_iff' ?_
          constructor
          · rintro ⟨hu_inter, _, hveq⟩
            by_cases huc : u = c
            · subst u
              exact ⟨Finset.mem_insert_self c done, (Finset.mem_inter.mp hu_inter).2⟩
            · exfalso
              simp only [huc, ↓reduceIte] at hveq
              have hnext_Tc : nextRankMax hT r rk c u ∈ subtreeFinset hT r c :=
                mem_subtreeFinset.mpr (mem_properChainVertices.mp
                  (nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hu_Tc) huc)).2.1
              exact hv_not_Tc (hveq.symm ▸ hnext_Tc)
          · rintro ⟨hu_d', hu_v⟩
            rcases Finset.mem_insert.mp hu_d' with huc | hu_d
            · subst u
              exact ⟨Finset.mem_inter.mpr ⟨(mem_winStar.mp (self_mem_winStar (rk := rk) (hw c))).1,
                  hu_v⟩, self_mem_winStar (hw c), by simp⟩
            · exfalso
              have hne : u ≠ c := fun h ↦ hc_not_done (h ▸ hu_d)
              exact Finset.disjoint_left.mp
                (disjoint_subtreeFinset_of_isChild_ne (mem_childrenOf.mp (hinv.done_sub hu_d))
                  hc_child hne)
                (mem_subtreeFinset.mpr (hT.isAncestor_refl r u)) hu_Tc
        · rw [hsp₂_mS_out v u hu_Tc, hinv.mS_v u]
          refine ite_congr_iff' ?_
          have huc : u ≠ c := fun h ↦ hu_Tc (h ▸ hc_Tc)
          simp [done', huc]
      · -- mS_done
        intro c' hc' h' u' hmem hh'v
        dsimp only [sp₃]
        rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
        · subst c'
          by_cases hu'_Tc : u' ∈ subtreeFinset hT r c
          · rw [how_post.mS_in h' u' hu'_Tc]
            refine ite_congr_iff' ?_
            constructor
            · rintro ⟨hu'_inter, hu'_st, hh'eq⟩
              have hu'c : u' ≠ c := by
                rintro rfl; simp only [↓reduceIte] at hh'eq; exact hh'v hh'eq
              simp only [hu'c, ↓reduceIte] at hh'eq
              have hh'_st : h' ∈ winStar hT r w w₀ rk c := by
                rw [hh'eq]
                have hprop := nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hu'_Tc) hu'c
                exact mem_winStar.mpr
                  ⟨mem_window_of_isAncestor_mem_window hT hw0 w₀
                    (mem_properChainVertices.mp hprop).2.1 (mem_properChainVertices.mp hprop).2.2
                    (Finset.mem_inter.mp hu'_inter).1,
                   nextRankMax_isRankMaximal rk (mem_subtreeFinset.mp hu'_Tc) hu'c⟩
              exact ⟨hh'_st, Finset.mem_inter.mpr ⟨hu'_st, (Finset.mem_inter.mp hu'_inter).2⟩,
                hu'c, hh'eq.symm⟩
            · rintro ⟨_, hu'_inter, hu'c, hnext⟩
              obtain ⟨hu'_st, hu'_v⟩ := Finset.mem_inter.mp hu'_inter
              exact ⟨Finset.mem_inter.mpr ⟨(mem_winStar.mp hu'_st).1, hu'_v⟩, hu'_st,
                by simp [hu'c, hnext]⟩
          · have hh'_Tc : h' ∈ subtreeFinset hT r c := hmem.resolve_right hu'_Tc
            rw [how_post.mS_cross h' u' hh'_Tc hu'_Tc]
            refine (ite_eq_right' fun h ↦ ?_).symm
            exact hu'_Tc (mem_subtreeFinset.mpr
              (mem_window.mp (mem_winStar.mp (Finset.mem_inter.mp h.2.1).1).1).1)
        · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
          have hdisj := disjoint_subtreeFinset_of_isChild_ne
            (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
          by_cases hu'_Tc : u' ∈ subtreeFinset hT r c
          · rw [how_post.mS_in h' u' hu'_Tc]
            have hh'_Tc' : h' ∈ subtreeFinset hT r c' :=
              hmem.resolve_right (fun h ↦ Finset.disjoint_left.mp hdisj h hu'_Tc)
            have h1 : ¬(u' ∈ window hT r w w₀ c ∩ window hT r w w₀ v ∧
                u' ∈ winStar hT r w w₀ rk c ∧
                h' = if u' = c then v else nextRankMax hT r rk c u') := by
              rintro ⟨_, _, hh'eq⟩
              by_cases hu'c : u' = c
              · simp only [hu'c, ↓reduceIte] at hh'eq; exact hh'v hh'eq
              · simp only [hu'c, ↓reduceIte] at hh'eq
                have hnext_Tc : nextRankMax hT r rk c u' ∈ subtreeFinset hT r c :=
                  mem_subtreeFinset.mpr (mem_properChainVertices.mp
                    (nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hu'_Tc) hu'c)).2.1
                exact Finset.disjoint_left.mp hdisj hh'_Tc' (hh'eq ▸ hnext_Tc)
            have h2 : ¬(h' ∈ winStar hT r w w₀ rk c' ∧
                u' ∈ winStar hT r w w₀ rk c' ∩ window hT r w w₀ v ∧
                u' ≠ c' ∧ nextRankMax hT r rk c' u' = h') := fun h ↦
              Finset.disjoint_left.mp hdisj
                (mem_subtreeFinset.mpr
                  (mem_window.mp (mem_winStar.mp (Finset.mem_inter.mp h.2.1).1).1).1) hu'_Tc
            rw [ite_eq_right' h1, ite_eq_right' h2]
          · rw [hsp₂_mS_out h' u' hu'_Tc]
            exact hinv.mS_done c' hc'_d h' u' hmem hh'v
      · -- mH_v
        intro u
        dsimp only [sp₃]
        by_cases hu_Tc : u ∈ subtreeFinset hT r c
        · rw [how_post.mH_eq v u (Or.inr hu_Tc)]
          have h1 : ¬(u ∈ window hT r w w₀ c ∩ window hT r w w₀ v ∧
              InBucket hT r w w₀ rk c v u) := fun h ↦
            hv_not_Tc (mem_subtreeFinset.mpr
              (mem_window.mp (mem_winStar.mp (inBucket_iff.mp h.2).1).1).1)
          have h2 : u ≠ v := fun h ↦ hv_not_Tc (h ▸ hu_Tc)
          rw [ite_eq_right' h1, ite_eq_right' h2]
        · rw [(hsp₂_out v u hv_not_Tc hu_Tc).2.1]
          exact hinv.mH_v u
      · -- mH_done
        intro c' hc' h' u' hmem
        dsimp only [sp₃]
        rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
        · subst c'
          rw [how_post.mH_eq h' u' hmem]
          refine ite_congr_iff' ?_
          constructor
          · rintro ⟨hu'_inter, hB⟩; exact ⟨(Finset.mem_inter.mp hu'_inter).2, hB⟩
          · rintro ⟨hu'_v, hB⟩
            exact ⟨Finset.mem_inter.mpr
              ⟨((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.1, hu'_v⟩, hB⟩
        · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
          have hdisj := disjoint_subtreeFinset_of_isChild_ne
            (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
          by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
          · rw [how_post.mH_eq h' u' hTc]
            have h1 : ¬(u' ∈ window hT r w w₀ c ∩ window hT r w w₀ v ∧
                InBucket hT r w w₀ rk c h' u') := by
              rintro ⟨_, hB⟩
              have hh'_Tc : h' ∈ subtreeFinset hT r c :=
                mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp (inBucket_iff.mp hB).1).1).1
              have hu'_Tc : u' ∈ subtreeFinset hT r c :=
                mem_subtreeFinset.mpr
                  (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.1).1
              rcases hmem with hh' | hu'
              · exact Finset.disjoint_left.mp hdisj hh' hh'_Tc
              · exact Finset.disjoint_left.mp hdisj hu' hu'_Tc
            have h2 : ¬(u' ∈ window hT r w w₀ v ∧ InBucket hT r w w₀ rk c' h' u') := by
              rintro ⟨_, hB⟩
              have hh'_Tc' : h' ∈ subtreeFinset hT r c' :=
                mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp (inBucket_iff.mp hB).1).1).1
              have hu'_Tc' : u' ∈ subtreeFinset hT r c' :=
                mem_subtreeFinset.mpr
                  (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.1).1
              rcases hTc with hh' | hu'
              · exact Finset.disjoint_left.mp hdisj hh'_Tc' hh'
              · exact Finset.disjoint_left.mp hdisj hu'_Tc' hu'
            rw [ite_eq_right' h1, ite_eq_right' h2]
          · push Not at hTc
            rw [(hsp₂_out h' u' hTc.1 hTc.2).2.1]
            exact hinv.mH_done c' hc'_d h' u' hmem
      · -- repBH_done_some
        intro c' hc' x hx
        rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
        · subst c'
          obtain ⟨hx_st, hx_v⟩ := Finset.mem_inter.mp hx
          have hne : ∃ u ∈ window hT r w w₀ c ∩ window hT r w w₀ v,
              InBucket hT r w w₀ rk c x u :=
            ⟨x, Finset.mem_inter.mpr ⟨(mem_winStar.mp hx_st).1, hx_v⟩,
              inBucket_iff.mpr ⟨hx_st, Or.inl rfl⟩⟩
          obtain ⟨z, hz_r, hz_inter, hz_B, hz_m⟩ := how_post.repBH_some x hx_st hne
          exact ⟨z, hz_r, (Finset.mem_inter.mp hz_inter).2, hz_B, fun i hi hiB ↦
            hz_m i (Finset.mem_inter.mpr
              ⟨((inBucket_iff_bucketOwner hT w w₀ rk).mp hiB).2.1, hi⟩) hiB⟩
        · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
          have hdisj := disjoint_subtreeFinset_of_isChild_ne
            (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
          have hx_not_Tc : x ∉ subtreeFinset hT r c := Finset.disjoint_left.mp hdisj
            (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp (Finset.mem_inter.mp hx).1).1).1)
          obtain ⟨z, hz_r, hz_v, hz_B, hz_m⟩ := hinv.repBH_done_some c' hc'_d x hx
          exact ⟨z, (how_fr.repBH_outside x hx_not_Tc).trans hz_r, hz_v, hz_B, hz_m⟩
      · -- repBH_done_none
        intro c' hc' x hx hx_not
        rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
        · subst c'
          by_cases hx_st : x ∈ winStar hT r w w₀ rk c
          · have hx_not_v : x ∉ window hT r w w₀ v := fun hv ↦
              hx_not (Finset.mem_inter.mpr ⟨hx_st, hv⟩)
            refine how_post.repBH_none_empty x hx_st fun u hu huB ↦ hx_not_v ?_
            have hxu : hT.IsAncestor r x u := by
              have hbo := ((inBucket_iff_bucketOwner hT w w₀ rk).mp huB).2.2
              rw [← hbo]
              exact (bucketOwner_isAncestor hT rk
                (mem_window.mp (Finset.mem_inter.mp hu).1).1).2
            exact mem_window_of_isAncestor_mem_window hT hw0 w₀
              (hT.isAncestor_trans hc_child.isAncestor (mem_subtreeFinset.mp hx)) hxu
              (Finset.mem_inter.mp hu).2
          · exact how_post.repBH_none_nonmax x hx hx_st
        · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
          have hdisj := disjoint_subtreeFinset_of_isChild_ne
            (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
          exact (how_fr.repBH_outside x (Finset.disjoint_left.mp hdisj hx)).trans
            (hinv.repBH_done_none c' hc'_d x hx hx_not)
      · -- v_repBH_none
        exact (how_fr.repBH_outside v hv_not_Tc).trans hinv.v_repBH_none
      · -- mBH_v
        intro u
        dsimp only [sp₃, st₃]
        simp only [↓reduceIte, hsp₂_v_BH u]
        rw [hinv.mBH_v u, how_post.mBH_eq c u (Or.inl hc_Tc)]
        have hmap_c :
            (@ite _ (c = c ∧ ∃ x ∈ winStar hT r w w₀ rk c, st₂.repBH x = some u)
              (Classical.propDecidable _) (some (dpCost hT r w w₀ hw s rk c u)) none).map (· + b) =
            @ite _ (∃ x ∈ winStar hT r w w₀ rk c ∩ window hT r w w₀ v, st₂.repBH x = some u)
              (Classical.propDecidable _)
              (some (dpCost hT r w w₀ hw s rk c u + b)) none := by
          have hiff_c : (c = c ∧ ∃ x ∈ winStar hT r w w₀ rk c, st₂.repBH x = some u) ↔
              (∃ x ∈ winStar hT r w w₀ rk c ∩ window hT r w w₀ v, st₂.repBH x = some u) := by
            constructor
            · rintro ⟨_, x, hx, hrep⟩
              have hne_x : ∃ u' ∈ window hT r w w₀ c ∩ window hT r w w₀ v,
                  InBucket hT r w w₀ rk c x u' := by
                by_contra hall; push Not at hall
                rw [how_post.repBH_none_empty x hx hall] at hrep; cases hrep
              obtain ⟨z, _, hz_inter, hz_B, _⟩ := how_post.repBH_some x hx hne_x
              have hxz : hT.IsAncestor r x z := by
                have hbo := ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.2
                rw [← hbo]
                exact (bucketOwner_isAncestor hT rk
                  (mem_window.mp (Finset.mem_inter.mp hz_inter).1).1).2
              have hx_v : x ∈ window hT r w w₀ v := mem_window_of_isAncestor_mem_window hT hw0 w₀
                (hT.isAncestor_trans hc_child.isAncestor (mem_window.mp (mem_winStar.mp hx).1).1)
                hxz (Finset.mem_inter.mp hz_inter).2
              exact ⟨x, Finset.mem_inter.mpr ⟨hx, hx_v⟩, hrep⟩
            · rintro ⟨x, hx, hrep⟩
              exact ⟨rfl, x, (Finset.mem_inter.mp hx).1, hrep⟩
          by_cases h : ∃ x ∈ winStar hT r w w₀ rk c ∩ window hT r w w₀ v, st₂.repBH x = some u
          · rw [ite_eq_left' (hiff_c.mpr h), ite_eq_left' h]; rfl
          · rw [ite_eq_right' (fun h' ↦ h (hiff_c.mp h')), ite_eq_right' h]; rfl
        rw [hmap_c]
        refine option_or_ite_eq' (fun _ ↦ rfl) (fun _ h2 ↦ ?_) ?_
        · obtain ⟨x, hx, hrep⟩ := h2
          obtain ⟨hx_st, hx_v⟩ := Finset.mem_inter.mp hx
          have hne_x : ∃ u' ∈ window hT r w w₀ c ∩ window hT r w w₀ v,
              InBucket hT r w w₀ rk c x u' :=
            ⟨x, Finset.mem_inter.mpr ⟨(mem_winStar.mp hx_st).1, hx_v⟩,
              inBucket_iff.mpr ⟨hx_st, Or.inl rfl⟩⟩
          obtain ⟨z, hz_r, _, hz_B, _⟩ := how_post.repBH_some x hx_st hne_x
          have hzu : z = u := Option.some.inj (hz_r.symm.trans hrep)
          subst hzu
          have hz_Tc : z ∈ subtreeFinset hT r c :=
            mem_subtreeFinset.mpr
              (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1
          have hz_child : childAnc hT r v z = c := childAnc_eq hc_child hz_Tc
          have hz_bo : bucketOwner hT r rk c z = x :=
            ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.2
          have hcz : dpCost hT r w w₀ hw s rk c z = chainsum hT r w w₀ hw s rk c z + s x := by
            rcases (inBucket_iff.mp hz_B).2 with rfl | ⟨hz_m, hnx⟩
            · exact dpCost_of_mem_winStar hw s rk hx_st
            · rw [dpCost_of_mem_winMinus hw s rk hz_m, hnx]
          rw [hcz, hb_eq, hz_child, hz_bo,
            chainsum_child_shift hT w w₀ hw s rk hc_child (mem_subtreeFinset.mp hz_Tc)]
          abel
        · constructor
          · rintro (⟨c', hc'_d, x, hx, hrep⟩ | ⟨x, hx, hrep⟩)
            · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
              have hdisj := disjoint_subtreeFinset_of_isChild_ne
                (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
              have hx_not_Tc : x ∉ subtreeFinset hT r c := Finset.disjoint_left.mp hdisj
                (mem_subtreeFinset.mpr
                  (mem_window.mp (mem_winStar.mp (Finset.mem_inter.mp hx).1).1).1)
              exact ⟨c', Finset.mem_insert_of_mem hc'_d, x, hx,
                (how_fr.repBH_outside x hx_not_Tc).trans hrep⟩
            · exact ⟨c, Finset.mem_insert_self c done, x, hx, hrep⟩
          · rintro ⟨c', hc'_d', x, hx, hrep⟩
            rcases Finset.mem_insert.mp hc'_d' with hcc' | hc'_d
            · subst c'; exact Or.inr ⟨x, hx, hrep⟩
            · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
              have hdisj := disjoint_subtreeFinset_of_isChild_ne
                (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
              have hx_not_Tc : x ∉ subtreeFinset hT r c := Finset.disjoint_left.mp hdisj
                (mem_subtreeFinset.mpr
                  (mem_window.mp (mem_winStar.mp (Finset.mem_inter.mp hx).1).1).1)
              exact Or.inl ⟨c', hc'_d, x, hx,
                (how_fr.repBH_outside x hx_not_Tc).symm.trans hrep⟩
      · -- mBH_done
        intro c' hc' h' u' hmem hh'v
        dsimp only [sp₃]
        simp only [hh'v, ↓reduceIte]
        by_cases hh'c : h' = c
        · simp [hh'c]
        · simp only [hh'c, ↓reduceIte]
          rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
          · subst c'; rw [how_post.mBH_eq h' u' hmem]; simp [hh'c]
          · by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
            · rw [how_post.mBH_eq h' u' hTc]; simp [hh'c]
            · push Not at hTc
              rw [(hsp₂_out h' u' hTc.1 hTc.2).2.2]
              exact hinv.mBH_done c' hc'_d h' u' hmem hh'v
      · -- v_as_u_empty
        intro h' hh'v
        dsimp only [sp₃]
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases hh'c : h' = c
          · simp only [hh'c, hvc_ne.symm, ↓reduceIte]
          · simp only [hh'v, hh'c, ↓reduceIte]
            by_cases hh'_Tc : h' ∈ subtreeFinset hT r c
            · rw [how_post.mW_eq h' v (Or.inl hh'_Tc)]; simp [hh'c]
            · rw [(hsp₂_out h' v hh'_Tc hv_not_Tc).1]; exact (hinv.v_as_u_empty h' hh'v).1
        · rw [hsp₂_mS_out h' v hv_not_Tc]; exact (hinv.v_as_u_empty h' hh'v).2.1
        · by_cases hh'_Tc : h' ∈ subtreeFinset hT r c
          · rw [how_post.mH_eq h' v (Or.inl hh'_Tc)]
            refine ite_eq_right' fun h ↦ ?_
            exact hv_not_Tc (mem_subtreeFinset.mpr (mem_window.mp (Finset.mem_inter.mp h.1).1).1)
          · rw [(hsp₂_out h' v hh'_Tc hv_not_Tc).2.1]; exact (hinv.v_as_u_empty h' hh'v).2.2.1
        · by_cases hh'c : h' = c
          · simp only [hh'c, hvc_ne.symm, ↓reduceIte]
          · simp only [hh'v, hh'c, ↓reduceIte]
            by_cases hh'_Tc : h' ∈ subtreeFinset hT r c
            · rw [how_post.mBH_eq h' v (Or.inl hh'_Tc)]; simp [hh'c]
            · rw [(hsp₂_out h' v hh'_Tc hv_not_Tc).2.2]; exact (hinv.v_as_u_empty h' hh'v).2.2.2
      · -- v_owner
        dsimp only [sp₃]; rw [how_fr.ds_dp_eq.2.1]; exact hinv.v_owner
      · -- owner_done_mem
        intro c' hc' u hu
        dsimp only [sp₃]; rw [how_fr.ds_dp_eq.2.1]
        rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
        · subst c'; exact hc_post.ownerDS_mem u hu
        · exact hinv.owner_done_mem c' hc'_d u hu
      · -- owner_done_win
        intro c' hc' u hu
        dsimp only [sp₃]; rw [how_fr.ds_dp_eq.2.1]
        rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
        · subst c'; exact hc_post.ownerDS_win u hu
        · exact hinv.owner_done_win c' hc'_d u hu
      · -- owner_outside
        intro u hu
        dsimp only [sp₃]; rw [how_fr.ds_dp_eq.2.1]; exact hinv.owner_outside u hu
      · -- frame
        refine ⟨fun h' u' hh' hu' ↦ ?_, fun u' hu' ↦ ?_⟩
        · have hh'v : h' ≠ v :=
            fun h ↦ hh' (h.symm ▸ mem_subtreeFinset.mpr (hT.isAncestor_refl r v))
          have hh'c : h' ≠ c := fun h ↦ hh' (h.symm ▸ subtreeFinset_child_subset hc_child hc_Tc)
          have hh'_not_Tc : h' ∉ subtreeFinset hT r c := fun h ↦
            hh' (subtreeFinset_child_subset hc_child h)
          have hu'_not_Tc : u' ∉ subtreeFinset hT r c := fun h ↦
            hu' (subtreeFinset_child_subset hc_child h)
          have hout := hsp₂_out h' u' hh'_not_Tc hu'_not_Tc
          have hfr := hinv.frame.heaps_eq h' u' hh' hu'
          dsimp only [sp₃]
          simp only [hh'v, hh'c, ↓reduceIte]
          exact ⟨hout.1.trans hfr.1, (hsp₂_mS_out h' u' hu'_not_Tc).trans hfr.2.1,
            hout.2.1.trans hfr.2.2.1, hout.2.2.trans hfr.2.2.2⟩
        · have hu'_not_Tc : u' ∉ subtreeFinset hT r c := fun h ↦
            hu' (subtreeFinset_child_subset hc_child h)
          have hfr := hinv.frame.outside_eq u' hu'
          exact ⟨(congrFun how_fr.ds_dp_eq.2.1 u').trans hfr.1,
            (congrFun how_fr.ds_dp_eq.2.2 u').trans hfr.2.1,
            (how_fr.repBH_outside u' hu'_not_Tc).trans hfr.2.2⟩
    -- Apply induction hypothesis to tail cs
    obtain ⟨sp', hinv', howH', howD', humH', humD', hmain', htar'⟩ :=
      ih done' st₃ sp₃ hnd_cs hinv₃
    have hc_not_toFin : c ∉ cs.toFinset := by simpa [List.mem_toFinset] using hc_not_cs
    simp only [processChildren, mkAlgRes_ret, TimeBreakdown.owHeap_add, TimeBreakdown.owDs_add,
      TimeBreakdown.umHeap_add, TimeBreakdown.umDs_add, TimeBreakdown.main_add,
      List.toFinset_cons, List.length_cons, Finset.sum_insert hc_not_toFin]
    refine ⟨sp', hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · set L := Nat.log 2 n + 1
      have hL : 1 ≤ L := by omega
      have h1 : 80 * ((window hT r w w₀ c \ window hT r w w₀ v).card +
          ∑ x ∈ cs.toFinset, (window hT r w w₀ x \ window hT r w w₀ v).card) * L =
          80 * (window hT r w w₀ c \ window hT r w w₀ v).card * L +
          80 * (∑ x ∈ cs.toFinset, (window hT r w w₀ x \ window hT r w w₀ v).card) * L := by
        simp only [Nat.mul_add, Nat.add_mul]
      have h2 : 4 * (cs.length + 1) * L = 4 * cs.length * L + 4 * L := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      dsimp only [rOW, st₁, st₂, st₃, b] at howH_le howH' ⊢
      omega
    · set L := Nat.log 2 n + 1
      have h1 : 8 * ((window hT r w w₀ c \ window hT r w w₀ v).card +
          ∑ x ∈ cs.toFinset, (window hT r w w₀ x \ window hT r w w₀ v).card) * L =
          8 * (window hT r w w₀ c \ window hT r w w₀ v).card * L +
          8 * (∑ x ∈ cs.toFinset, (window hT r w w₀ x \ window hT r w w₀ v).card) * L := by
        simp only [Nat.mul_add, Nat.add_mul]
      dsimp only [rOW, st₁, st₂, st₃, b] at howD_le howD' ⊢
      omega
    · dsimp only [rOW, st₁, st₂, st₃, b] at how_umH humH' ⊢; omega
    · dsimp only [rOW, st₁, st₂, st₃, b] at how_umD humD' ⊢; omega
    · set L := Nat.log 2 n + 1
      have hL : 1 ≤ L := by omega
      have hstep_m : (BinomialHeap.insert st.heapS v c (rk c)).time +
          (st.heapW.addAll c (w v)).time + (st₂.heapW.meld v c).time +
          (BinomialHeap.addAll st₂.heapBH c b).time +
          (BinomialHeap.meld (BinomialHeap.addAll st₂.heapBH c b).ret v c).time + 1 ≤
          27 * L := by
        have : (st.heapW.addAll c (w v)).time ≤ L + 1 := by omega
        have : (BinomialHeap.addAll st₂.heapBH c b).time ≤ L + 1 := by omega
        omega
      have h2 : 27 * (cs.length + 1) * L = 27 * cs.length * L + 27 * L := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      dsimp only [rOW, st₁, st₂, st₃, b] at how_main hmain' hstep_m ⊢
      omega
    · have hp_eq : sp₃.pDS = sp₂.pDS := rfl
      have hds_eq : st₃.ds = st₂.ds := rfl
      have hp₁_eq : sp₁.pDS = sp.pDS := rfl
      have hds₁_eq : st₁.ds = st.ds := rfl
      rw [hp_eq, hds_eq] at htar'
      rw [hp₁_eq, hds₁_eq] at how_tar
      have hmul : ((window hT r w w₀ c \ window hT r w w₀ v).card +
          ∑ x ∈ cs.toFinset, (window hT r w w₀ x \ window hT r w w₀ v).card) *
          (10 * Nat.inverseAckermann n + 6) =
          (window hT r w w₀ c \ window hT r w w₀ v).card * (10 * Nat.inverseAckermann n + 6) +
          (∑ x ∈ cs.toFinset, (window hT r w w₀ x \ window hT r w w₀ v).card) *
            (10 * Nat.inverseAckermann n + 6) := by
        rw [Nat.add_mul]
      dsimp only [rOW, st₁, st₂, st₃, b] at how_tar htar' ⊢
      omega

/-- Bridge from completed `ProcChildrenInv` (`done = Child(v), todo = ∅`) to the initial
`UpdateMaximalInv` (`P = ∅`). -/
theorem procDone_to_updateMaximalInv [IsOrderedAddMonoid W]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {st₀ st : AlgState n W C R} {sp₀ sp : StateSpec n W C R}
    (hinv : ProcChildrenInv hT r w w₀ hw s rk v (childrenOf hT r v) ∅ st₀ st sp₀ sp) :
    UpdateMaximalInv hT r w w₀ hw s rk v ∅ st sp := by
  classical
  have hv_Tv : v ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (hT.isAncestor_refl r v)
  refine ⟨hinv.matches_st, Finset.empty_subset _, (fun _ h _ ↦ (Finset.notMem_empty _ h).elim),
    ?_, ?_, ?_, ?_, ?_, hinv.v_owner, ?_, hinv.owner_outside, ?_⟩
  · -- mS_eq
    intro h' u' hmem
    by_cases hh'v : h' = v
    · subst h'
      rw [hinv.mS_v u']
      refine ite_congr_iff' ?_
      have hv_not_cand : v ∉ candMaxSet hT r w w₀ rk v := fun h ↦
        (mem_candMaxSet_iff_childAnc.mp h).2.1 rfl
      simp only [Finset.sdiff_empty, Finset.notMem_empty, or_false, hv_not_cand, false_and,
        or_false, true_and]
      constructor
      · rintro ⟨hu'_c, hu'_v⟩
        exact ⟨mem_candMaxSet.mpr ⟨u', hu'_c, self_mem_winStar (hw u'), hu'_v⟩, hu'_c⟩
      · rintro ⟨hu'_cand, hu'_c⟩
        exact ⟨hu'_c, (mem_candMaxSet_iff_childAnc.mp hu'_cand).1⟩
    · by_cases hu'v : u' = v
      · subst u'
        rw [(hinv.v_as_u_empty h' hh'v).2.1]
        have hv_not_cand : v ∉ candMaxSet hT r w w₀ rk v := fun h ↦
          (mem_candMaxSet_iff_childAnc.mp h).2.1 rfl
        simp [hv_not_cand]
      · have hex_c : ∃ c ∈ childrenOf hT r v,
            h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c := by
          rcases hmem with hh' | hu'
          · obtain ⟨c, hc, hh'_Tc⟩ :=
              (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hh' |>.resolve_left hh'v
            exact ⟨c, hc, Or.inl hh'_Tc⟩
          · obtain ⟨c, hc, hu'_Tc⟩ :=
              (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hu' |>.resolve_left hu'v
            exact ⟨c, hc, Or.inr hu'_Tc⟩
        obtain ⟨c, hc, hmem_c⟩ := hex_c
        rw [hinv.mS_done c hc h' u' hmem_c hh'v]
        refine ite_congr_iff' ?_
        simp only [Finset.sdiff_empty, Finset.notMem_empty, hh'v, false_and, false_or]
        constructor
        · rintro ⟨hh'_st, hu'_inter, hu'c, hnext⟩
          obtain ⟨hu'_st, hu'_v⟩ := Finset.mem_inter.mp hu'_inter
          have hu'_Tc : u' ∈ subtreeFinset hT r c :=
            mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hu'_st).1).1
          have hh'_v : h' ∈ window hT r w w₀ v := by
            have hprop := nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hu'_Tc) hu'c
            rw [← hnext]
            exact mem_window_of_isAncestor_mem_window hT hw0 w₀
              (hT.isAncestor_trans (mem_childrenOf.mp hc).isAncestor
                (mem_properChainVertices.mp hprop).2.1)
              (mem_properChainVertices.mp hprop).2.2 hu'_v
          have hu'_not_ch : u' ∉ childrenOf hT r v := fun hu'_ch ↦
            hu'c (isChild_unique_of_mem_subtree (mem_childrenOf.mp hu'_ch) (mem_childrenOf.mp hc)
              (mem_subtreeFinset.mpr (hT.isAncestor_refl r u')) hu'_Tc)
          rw [childAnc_eq (mem_childrenOf.mp hc) hu'_Tc]
          exact ⟨mem_candMaxSet.mpr ⟨c, hc, hu'_st, hu'_v⟩,
            mem_candMaxSet.mpr ⟨c, hc, hh'_st, hh'_v⟩, hu'_not_ch, hnext⟩
        · rintro ⟨hu'_cand, hh'_cand, hu'_not_ch, hnext⟩
          obtain ⟨hu'_v, hu'_ne_v, hu'_st⟩ := mem_candMaxSet_iff_childAnc.mp hu'_cand
          obtain ⟨hc_u, hu'_Tc_u⟩ :=
            childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp hu'_v).1) hu'_ne_v
          obtain ⟨hh'_v, hh'_ne_v, hh'_st⟩ := mem_candMaxSet_iff_childAnc.mp hh'_cand
          obtain ⟨hc_h, hh'_Tc_h⟩ :=
            childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp hh'_v).1) hh'_ne_v
          have hu'_ne_cu : u' ≠ childAnc hT r v u' :=
            fun h ↦ hu'_not_ch (h ▸ mem_childrenOf.mpr hc_u)
          have hnext_Tc : h' ∈ subtreeFinset hT r (childAnc hT r v u') := by
            rw [← hnext]
            exact mem_subtreeFinset.mpr (mem_properChainVertices.mp
              (nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hu'_Tc_u) hu'_ne_cu)).2.1
          have hch_eq : childAnc hT r v h' = childAnc hT r v u' :=
            isChild_unique_of_mem_subtree hc_h hc_u hh'_Tc_h hnext_Tc
          have hc_eq : childAnc hT r v u' = c := by
            rcases hmem_c with hh'_Tc | hu'_Tc
            · exact isChild_unique_of_mem_subtree hc_u (mem_childrenOf.mp hc) hnext_Tc hh'_Tc
            · exact isChild_unique_of_mem_subtree hc_u (mem_childrenOf.mp hc) hu'_Tc_u hu'_Tc
          rw [hc_eq] at hu'_st hu'_ne_cu hnext hch_eq
          rw [hch_eq] at hh'_st
          exact ⟨hh'_st, Finset.mem_inter.mpr ⟨hu'_st, hu'_v⟩, hu'_ne_cu, hnext⟩
  · -- mH_eq
    intro h' u' hmem
    by_cases hh'v : h' = v
    · subst h'
      rw [hinv.mH_v u']
      have hv_not_cand : v ∉ candMaxSet hT r w w₀ rk v := fun h ↦
        (mem_candMaxSet_iff_childAnc.mp h).2.1 rfl
      simp only [Finset.sdiff_empty, Finset.notMem_empty, and_false, or_false, hv_not_cand,
        false_and, ↓reduceIte, true_and]
      by_cases hu'v : u' = v <;> simp [hu'v]
    · by_cases hu'v : u' = v
      · subst u'
        rw [(hinv.v_as_u_empty h' hh'v).2.2.1]
        simp [hh'v]
      · have hex_c : ∃ c ∈ childrenOf hT r v,
            h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c := by
          rcases hmem with hh' | hu'
          · obtain ⟨c, hc, hh'_Tc⟩ :=
              (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hh' |>.resolve_left hh'v
            exact ⟨c, hc, Or.inl hh'_Tc⟩
          · obtain ⟨c, hc, hu'_Tc⟩ :=
              (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hu' |>.resolve_left hu'v
            exact ⟨c, hc, Or.inr hu'_Tc⟩
        obtain ⟨c, hc, hmem_c⟩ := hex_c
        rw [hinv.mH_done c hc h' u' hmem_c]
        simp only [hh'v, false_and, ↓reduceIte, Finset.sdiff_empty]
        refine ite_congr_iff' ?_
        constructor
        · rintro ⟨hu'_v, hB⟩
          obtain ⟨hh'_st, hu'_wc, hbo⟩ := (inBucket_iff_bucketOwner hT w w₀ rk).mp hB
          have hu'_Tc : u' ∈ subtreeFinset hT r c := mem_subtreeFinset.mpr (mem_window.mp hu'_wc).1
          have hh'_v : h' ∈ window hT r w w₀ v :=
            mem_window_of_isAncestor_mem_window hT hw0 w₀
              (hT.isAncestor_trans (mem_childrenOf.mp hc).isAncestor
                (mem_window.mp (mem_winStar.mp hh'_st).1).1)
              (hbo ▸ (bucketOwner_isAncestor hT rk (mem_subtreeFinset.mp hu'_Tc)).2) hu'_v
          rw [childAnc_eq (mem_childrenOf.mp hc) hu'_Tc]
          exact ⟨mem_candMaxSet.mpr ⟨c, hc, hh'_st, hh'_v⟩, hu'_v, hu'v, hbo⟩
        · rintro ⟨hh'_cand, hu'_v, _, hbo⟩
          obtain ⟨hc_u, hu'_Tc_u⟩ :=
            childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp hu'_v).1) hu'v
          have hh'_Tc_u : h' ∈ subtreeFinset hT r (childAnc hT r v u') := by
            rw [← hbo]
            exact mem_subtreeFinset.mpr
              (bucketOwner_isAncestor hT rk (mem_subtreeFinset.mp hu'_Tc_u)).1
          have hc_eq : childAnc hT r v u' = c := by
            rcases hmem_c with hh'_Tc | hu'_Tc
            · exact isChild_unique_of_mem_subtree hc_u (mem_childrenOf.mp hc) hh'_Tc_u hh'_Tc
            · exact isChild_unique_of_mem_subtree hc_u (mem_childrenOf.mp hc) hu'_Tc_u hu'_Tc
          have hu'_wc : u' ∈ window hT r w w₀ c :=
            mem_window_of_mem_window_ancestor hT hw0 w₀ (mem_childrenOf.mp hc).isAncestor
              (hc_eq ▸ mem_subtreeFinset.mp hu'_Tc_u) hu'_v
          obtain ⟨_, _, hh'_st⟩ := mem_candMaxSet_iff_childAnc.mp hh'_cand
          have hh'_ch : childAnc hT r v h' = c :=
            childAnc_eq (mem_childrenOf.mp hc) (hc_eq ▸ hh'_Tc_u)
          rw [hh'_ch] at hh'_st
          exact ⟨hu'_v, (inBucket_iff_bucketOwner hT w w₀ rk).mpr ⟨hh'_st, hu'_wc, hc_eq ▸ hbo⟩⟩
  · -- repBH_active
    intro x hx
    rw [Finset.sdiff_empty] at hx
    obtain ⟨hx_v, hxv, hx_st⟩ := mem_candMaxSet_iff_childAnc.mp hx
    obtain ⟨hc, _⟩ := childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp hx_v).1) hxv
    exact hinv.repBH_done_some (childAnc hT r v x) (mem_childrenOf.mpr hc) x
      (Finset.mem_inter.mpr ⟨hx_st, hx_v⟩)
  · -- repBH_inactive
    intro x hx hx_not
    rw [Finset.sdiff_empty] at hx_not
    by_cases hxv : x = v
    · subst x; exact hinv.v_repBH_none
    · obtain ⟨hc, hx_Tc⟩ := childAnc_spec hx hxv
      refine hinv.repBH_done_none (childAnc hT r v x) (mem_childrenOf.mpr hc) x hx_Tc ?_
      intro hmem
      obtain ⟨hx_st, hx_v⟩ := Finset.mem_inter.mp hmem
      exact hx_not (mem_candMaxSet.mpr ⟨childAnc hT r v x, mem_childrenOf.mpr hc, hx_st, hx_v⟩)
  · -- mBH_eq
    intro h' u' hmem
    by_cases hh'v : h' = v
    · subst h'
      rw [hinv.mBH_v u']
      simp only [Finset.sdiff_empty, true_and]
      refine ite_congr_iff' ?_
      constructor
      · rintro ⟨c, hc, x, hx, hrep⟩
        obtain ⟨hx_st, hx_v⟩ := Finset.mem_inter.mp hx
        exact ⟨x, mem_candMaxSet.mpr ⟨c, hc, hx_st, hx_v⟩, hrep⟩
      · rintro ⟨x, hx, hrep⟩
        obtain ⟨c, hc, hx_st, hx_v⟩ := mem_candMaxSet.mp hx
        exact ⟨c, hc, x, Finset.mem_inter.mpr ⟨hx_st, hx_v⟩, hrep⟩
    · by_cases hu'v : u' = v
      · subst u'
        rw [(hinv.v_as_u_empty h' hh'v).2.2.2]
        simp [hh'v]
      · have hex_c : ∃ c ∈ childrenOf hT r v,
            h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c := by
          rcases hmem with hh' | hu'
          · obtain ⟨c, hc, hh'_Tc⟩ :=
              (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hh' |>.resolve_left hh'v
            exact ⟨c, hc, Or.inl hh'_Tc⟩
          · obtain ⟨c, hc, hu'_Tc⟩ :=
              (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hu' |>.resolve_left hu'v
            exact ⟨c, hc, Or.inr hu'_Tc⟩
        obtain ⟨c, hc, hmem_c⟩ := hex_c
        rw [hinv.mBH_done c hc h' u' hmem_c hh'v]
        simp [hh'v]
  · -- ownerDS_mem
    intro u hu
    by_cases huv : u = v
    · subst u; rw [hinv.v_owner]; exact hv_Tv
    · obtain ⟨hc, hu_Tc⟩ := childAnc_spec hu huv
      exact subtreeFinset_child_subset hc
        (hinv.owner_done_mem (childAnc hT r v u) (mem_childrenOf.mpr hc) u hu_Tc)
  · -- ownerDS_win
    intro u hu huv
    simp only [Finset.notMem_empty, ↓reduceIte]
    obtain ⟨hc, hu_Tc⟩ := childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp hu).1) huv
    have hu_wc : u ∈ window hT r w w₀ (childAnc hT r v u) :=
      mem_window_of_mem_window_ancestor hT hw0 w₀ hc.isAncestor (mem_subtreeFinset.mp hu_Tc) hu
    exact hinv.owner_done_win (childAnc hT r v u) (mem_childrenOf.mpr hc) u hu_wc

end ProcessChildren

end Papers.arxiv_2503_11526
