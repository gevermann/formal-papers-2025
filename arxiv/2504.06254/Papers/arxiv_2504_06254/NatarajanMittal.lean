module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Amit Hasan Arovi, Ruslan Nikolaev,
   "Fixing Non-blocking Data Structures for Better Compatibility with Memory Reclamation
   Schemes", arXiv:2504.06254, https://arxiv.org/abs/2504.06254, DOI:
   https://doi.org/10.1145/3774934.3786455. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2504_06254.NatarajanMittalDefs
import Mathlib.Data.Finset.Card

/-!
# SCOT Memory Safety for the Natarajan-Mittal Tree

Proves memory safety and bounded unreclaimed memory for Safe Concurrent Optimistic Traversals
(SCOT) on the leaf-oriented Natarajan-Mittal external binary search tree (`arXiv:2504.06254`, §3,
Fig. 3 `fig:SCOTNM`, `main.tex:306-318`; §4.3, `main.tex:412-420`).

## Main results

* `Papers.arxiv_2504_06254.nmTree_scot_memory_safe`: every heap dereference in every reachable
  state of `nmLTS .scot` targets a `.live` or `.retired` slot (`NmSlot.IsLiveOrRetired`) under
  concurrent multi-edge tagged-chain unlinking, adversarial SMR reclamation, and ABA recycling.
* `Papers.arxiv_2504_06254.nmTree_scot_bounded_limbo`: at most `5 * Fintype.card P` retired
  tree nodes are pinned by hazard pointers at any time (no 6th HP required, `main.tex:414, 418`).
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

universe u

/-! ### Structural Live-Tree Invariant and SCOT Memory Safety Proof -/

private theorem NmSlot.IsLive.toLiveOrRetired {K : Type u} {slot : NmSlot K}
    (h : slot.IsLive) : slot.IsLiveOrRetired :=
  let ⟨nd, hnd⟩ := h; ⟨nd, Or.inl hnd⟩

private theorem retireNmSlot_isLiveOrRetired {K : Type u} {slot : NmSlot K}
    (h : slot.IsLiveOrRetired) : (retireNmSlot slot).IsLiveOrRetired := by
  rcases h with ⟨nd, hl | hr⟩
  · exact ⟨nd, Or.inr (retireNmSlot_status_of_live hl)⟩
  · exact ⟨nd, Or.inr (retireNmSlot_status_of_retired hr)⟩

private theorem setLiveChild_isLive {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (hl : slot.status = .live nd) (d : NmDir) (e : NmEdge) :
    (setLiveChild slot d e).IsLive :=
  ⟨nd.setChild d e, setLiveChild_status_of_live hl d e⟩

/-- Local inductive graph invariants of a live Natarajan-Mittal tree heap. -/
private structure LiveNmGraph {K : Type u} (heap : ℕ → NmSlot K) : Prop where
  root_live : (heap nmRootAddr).IsLive
  root_clean : ∀ d e, (heap nmRootAddr).child? d = some e → e.isClean = true
  live_child_live : ∀ u rk el er d,
    (heap u).status = .live (.internal rk el er) →
    (heap (childOf el er d).target).IsLive
  root_no_parent : ∀ u rk el er d,
    (heap u).status = .live (.internal rk el er) →
    (childOf el er d).target ≠ nmRootAddr
  unique_parent : ∀ u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂,
    (heap u₁).status = .live (.internal rk₁ el₁ er₁) →
    (heap u₂).status = .live (.internal rk₂ el₂ er₂) →
    (childOf el₁ er₁ d₁).target = (childOf el₂ er₂ d₂).target →
    u₁ = u₂ ∧ d₁ = d₂
  retired_edges_marked : ∀ u rk el er,
    (heap u).status = .retired (.internal rk el er) →
    el.isMarked = true ∧ er.isMarked = true

private theorem liveNmGraph_clean_source_live {K : Type u} {heap : ℕ → NmSlot K}
    (hg : LiveNmGraph heap) {u : ℕ} {d : NmDir} {e : NmEdge}
    (hch : (heap u).child? d = some e) (hclean : e.isClean = true) :
    ∃ rk el er, (heap u).status = .live (.internal rk el er) ∧ childOf el er d = e := by
  rcases hslot : heap u with ⟨st, v⟩
  rw [hslot] at hch
  cases st with
  | unallocated => simp at hch
  | freed => simp at hch
  | live nd =>
    cases nd with
    | leaf _ => simp at hch
    | internal rk el er =>
      simp only [NmSlot.child?_live, NmNode.child?_internal, Option.some.injEq] at hch
      exact ⟨rk, el, er, rfl, hch⟩
  | retired nd =>
    cases nd with
    | leaf _ => simp at hch
    | internal rk el er =>
      obtain ⟨hml, hmr⟩ := hg.retired_edges_marked u rk el er (by rw [hslot])
      simp only [NmSlot.child?_retired, NmNode.child?_internal, Option.some.injEq] at hch
      cases d with
      | left =>
        rw [childOf_left] at hch; rw [← hch] at hclean
        have h1 := (NmEdge.isClean_eq_true_iff el).mp hclean
        have h2 := (NmEdge.isMarked_eq_true_iff el).mp hml
        rcases h2 with h2 | h2 <;> simp [h1.1, h1.2] at h2
      | right =>
        rw [childOf_right] at hch; rw [← hch] at hclean
        have h1 := (NmEdge.isClean_eq_true_iff er).mp hclean
        have h2 := (NmEdge.isMarked_eq_true_iff er).mp hmr
        rcases h2 with h2 | h2 <;> simp [h1.1, h1.2] at h2

private theorem nmMarkedPath_target_live {K : Type u} {heap : ℕ → NmSlot K}
    (hg : LiveNmGraph heap) {u v : ℕ} (hu : (heap u).IsLive) (hp : NmMarkedPath heap u v) :
    (heap v).IsLive := by
  induction hp with
  | refl _ => exact hu
  | step rk el er d e hlive hchild _ htgt _ ih =>
    have hw : (heap _).IsLive := htgt ▸ hchild ▸ hg.live_child_live _ rk el er d hlive
    exact ih hw

private theorem nmTaggedChain_internal_marked {K : Type u} {heap : ℕ → NmSlot K}
    {first surv : ℕ} {cs ls : List ℕ} (hc : NmTaggedChain heap first cs ls surv) :
    ∀ a ∈ cs, ∃ rk el er,
      (heap a).status = .live (.internal rk el er) ∧ el.isMarked = true ∧ er.isMarked = true := by
  induction hc with
  | single u deadLeaf surv rk el er dTag hlive htag hflag _ =>
    intro a ha
    rw [List.mem_singleton.mp ha]
    refine ⟨rk, el, er, hlive, ?_⟩
    cases dTag <;> simp only [childOf_left, childOf_right, NmDir.other_left, NmDir.other_right]
        at htag hflag <;> simp [htag, hflag]
  | cons u v deadLeaf surv vs ls rk el er dTag hlive htag hflag _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · refine ⟨rk, el, er, hlive, ?_⟩
      cases dTag <;> simp only [childOf_left, childOf_right, NmDir.other_left, NmDir.other_right]
          at htag hflag <;> simp [htag, hflag]
    · exact ih a hmem

private theorem nmTaggedChain_leaves_live {K : Type u} {heap : ℕ → NmSlot K}
    {first surv : ℕ} {cs ls : List ℕ} (hc : NmTaggedChain heap first cs ls surv) :
    ∀ l ∈ ls, ∃ kv, (heap l).status = .live (.leaf kv) := by
  induction hc with
  | single _ _ _ _ _ _ _ _ _ _ hleaf =>
    intro l hl; rw [List.mem_singleton.mp hl]; exact hleaf
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ hleaf _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact hleaf
    · exact ih l hmem

private theorem nmTaggedChain_parent_of_mem {K : Type u} {heap : ℕ → NmSlot K}
    {first surv : ℕ} {cs ls : List ℕ} (hc : NmTaggedChain heap first cs ls surv) :
    (∀ w ∈ cs, w = first ∨ ∃ c ∈ cs, ∃ rk el er d,
      (heap c).status = .live (.internal rk el er) ∧ (childOf el er d).target = w) ∧
    (∀ l ∈ ls, ∃ c ∈ cs, ∃ rk el er d,
      (heap c).status = .live (.internal rk el er) ∧ (childOf el er d).target = l) ∧
    (∃ c ∈ cs, ∃ rk el er d,
      (heap c).status = .live (.internal rk el er) ∧ (childOf el er d).target = surv) := by
  induction hc with
  | single u deadLeaf surv rk el er dTag hlive htag hflag _ =>
    refine ⟨?_, ?_, ?_⟩
    · intro w hw; exact Or.inl (List.mem_singleton.mp hw)
    · intro l hl
      rw [List.mem_singleton.mp hl]
      exact ⟨u, List.mem_singleton_self u, rk, el, er, dTag.other, hlive, by rw [hflag]; rfl⟩
    · exact ⟨u, List.mem_singleton_self u, rk, el, er, dTag, hlive, by rw [htag]; rfl⟩
  | cons u v deadLeaf surv vs ls rk el er dTag hlive htag hflag _ _ ih =>
    rcases ih with ⟨ihc, ihl, ihs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact Or.inl rfl
      · rcases ihc w hmem with rfl | ⟨c, hc_mem, rk', el', er', d', hl', ht'⟩
        · exact Or.inr ⟨u, List.mem_cons_self, rk, el, er, dTag, hlive, by rw [htag]; rfl⟩
        · exact Or.inr ⟨c, List.mem_cons_of_mem u hc_mem, rk', el', er', d', hl', ht'⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact ⟨u, List.mem_cons_self, rk, el, er, dTag.other, hlive, by rw [hflag]; rfl⟩
      · obtain ⟨c, hc_mem, rk', el', er', d', hl', ht'⟩ := ihl l hmem
        exact ⟨c, List.mem_cons_of_mem u hc_mem, rk', el', er', d', hl', ht'⟩
    · obtain ⟨c, hc_mem, rk', el', er', d', hl', ht'⟩ := ihs
      exact ⟨c, List.mem_cons_of_mem u hc_mem, rk', el', er', d', hl', ht'⟩

private theorem nmTaggedChain_disjoint {K : Type u} {heap : ℕ → NmSlot K}
    (hg : LiveNmGraph heap) {first surv : ℕ} {cs ls : List ℕ}
    (hc : NmTaggedChain heap first cs ls surv) :
    ∀ px rk_p el_p er_p dx,
      (heap px).status = .live (.internal rk_p el_p er_p) →
      (childOf el_p er_p dx).target = first →
      px ∉ cs →
      surv ∉ cs ∧ surv ∉ ls := by
  induction hc with
  | single u deadLeaf surv rk el er dTag hlive htag hflag hleaf =>
    intro px rk_p el_p er_p dx hp_live hp_tgt hpx_notin
    have hpx_ne_u : px ≠ u := fun h => hpx_notin (h ▸ List.mem_singleton_self u)
    constructor
    · simp only [List.mem_singleton]
      intro hsu
      have h1 : (childOf el er dTag).target = u := by rw [htag, hsu]; rfl
      have heq := (hg.unique_parent u px rk rk_p el er el_p er_p dTag dx hlive hp_live
        (h1.trans hp_tgt.symm)).1
      exact hpx_ne_u heq.symm
    · simp only [List.mem_singleton]
      intro hsd
      have h1 : (childOf el er dTag).target = deadLeaf := by rw [htag, hsd]; rfl
      have h2 : (childOf el er dTag.other).target = deadLeaf := by rw [hflag]; rfl
      have hd_eq := (hg.unique_parent u u rk rk el er el er dTag dTag.other hlive hlive
        (h1.trans h2.symm)).2
      exact dTag.other_ne hd_eq.symm
  | cons u v deadLeaf surv vs ls rk el er dTag hlive htag hflag hleaf hrest ih =>
    intro px rk_p el_p er_p dx hp_live hp_tgt hpx_notin
    have hpx_ne_u : px ≠ u := fun h => hpx_notin (h ▸ List.mem_cons_self)
    have hu_notin_vs : u ∉ vs := by
      intro hu_vs
      rcases (nmTaggedChain_parent_of_mem hrest).1 u hu_vs with
          huv | ⟨c, hc_mem, rk', el', er', d', hl', ht'⟩
      · have h1 : (childOf el er dTag).target = u := by rw [htag, ← huv]; rfl
        have heq := (hg.unique_parent u px rk rk_p el er el_p er_p dTag dx hlive hp_live
          (h1.trans hp_tgt.symm)).1
        exact hpx_ne_u heq.symm
      · have heq := (hg.unique_parent c px rk' rk_p el' er' el_p er_p d' dx hl' hp_live
          (ht'.trans hp_tgt.symm)).1
        exact hpx_notin (heq ▸ List.mem_cons_of_mem u hc_mem)
    obtain ⟨hsurv_vs, hsurv_ls⟩ := ih u rk el er dTag hlive (by rw [htag]; rfl) hu_notin_vs
    obtain ⟨cl, hcl_mem, rkl, ell, erl, dl, hcl_live, hcl_tgt⟩ :=
      (nmTaggedChain_parent_of_mem hrest).2.2
    constructor
    · simp only [List.mem_cons, not_or]
      refine ⟨?_, hsurv_vs⟩
      intro hsu
      have heq := (hg.unique_parent cl px rkl rk_p ell erl el_p er_p dl dx hcl_live hp_live
        (hcl_tgt.trans (hsu.trans hp_tgt.symm))).1
      exact hpx_notin (heq ▸ List.mem_cons_of_mem u hcl_mem)
    · simp only [List.mem_cons, not_or]
      refine ⟨?_, hsurv_ls⟩
      intro hsd
      have hflag_t : (childOf el er dTag.other).target = deadLeaf := by rw [hflag]; rfl
      have heq := (hg.unique_parent cl u rkl rk ell erl el er dl dTag.other hcl_live hlive
        (hcl_tgt.trans (hsd.trans hflag_t.symm))).1
      exact hu_notin_vs (heq ▸ hcl_mem)

private theorem nmMarkedPath_preserve_unlink {K : Type u} {heap : ℕ → NmSlot K}
    (hg : LiveNmGraph heap) {anc first surv : ℕ} {dirA : NmDir} {cs ls : List ℕ}
    {ark : Option K} {ael aer : NmEdge}
    (hanc_live : (heap anc).status = .live (.internal ark ael aer))
    (hanc_child : childOf ael aer dirA = NmEdge.clean first)
    (hchain : NmTaggedChain heap first cs ls surv) :
    let R := cs ++ ls
    let heap' : ℕ → NmSlot K := fun a =>
      if a = anc then setLiveChild (heap anc) dirA (NmEdge.clean surv)
      else retireNmList heap R a
    ∀ u v, u ∉ R → NmMarkedPath heap u v → NmMarkedPath heap' u v := by
  intro R heap' u v hu hp
  induction hp with
  | refl _ => exact NmMarkedPath.refl _
  | @step u w v rk el er d e hlive hchild hmarked htgt hrest ih =>
    have hu_live' : ∃ el' er',
        (heap' u).status = .live (.internal rk el' er') ∧ childOf el' er' d = e := by
      simp only [heap']
      split_ifs with hua
      · subst hua
        rw [hanc_live] at hlive
        injection hlive with hnd
        injection hnd with hrk hel her
        subst hrk; subst hel; subst her
        have hd_ne : d ≠ dirA := by
          intro hdd
          subst hdd
          rw [hanc_child] at hchild
          rw [← hchild] at hmarked
          simp at hmarked
        exact ⟨_, _, by rw [setLiveChild_status_of_live hanc_live, NmNode.setChild_internal],
          by rw [childOf_setChildOf_ne _ _ hd_ne]; exact hchild⟩
      · rw [retireNmList_of_not_mem _ hu]
        exact ⟨el, er, hlive, hchild⟩
    have hw_notin : w ∉ R := by
      intro hwR
      rcases List.mem_append.mp hwR with hw_cs | hw_ls
      · rcases (nmTaggedChain_parent_of_mem hchain).1 w hw_cs with rfl |
          ⟨c, hc_mem, rkc, elc, erc, dc, hcl, hct⟩
        · have heq := hg.unique_parent u anc rk ark el er ael aer d dirA hlive hanc_live
            (by rw [hchild, htgt, hanc_child]; rfl)
          rcases heq with ⟨rfl, rfl⟩
          rw [hanc_live] at hlive
          injection hlive with hnd; injection hnd with _ hel her
          subst hel; subst her
          rw [hanc_child] at hchild
          rw [← hchild] at hmarked
          simp at hmarked
        · have heq := (hg.unique_parent u c rk rkc el er elc erc d dc hlive hcl
            (by rw [hchild, htgt, hct])).1
          exact hu (List.mem_append_left ls (heq ▸ hc_mem))
      · obtain ⟨c, hc_mem, rkc, elc, erc, dc, hcl, hct⟩ :=
          (nmTaggedChain_parent_of_mem hchain).2.1 w hw_ls
        have heq := (hg.unique_parent u c rk rkc el er elc erc d dc hlive hcl
          (by rw [hchild, htgt, hct])).1
        exact hu (List.mem_append_left ls (heq ▸ hc_mem))
    obtain ⟨el', er', hlive', hchild'⟩ := hu_live'
    exact NmMarkedPath.step rk el' er' d e hlive' hchild' hmarked htgt (ih hw_notin)

private def NmThreadSafe {P K : Type u} (s : NmState P K) (p : P) : Prop :=
  match s.threads p with
  | .idle => True
  | .atNode _ anc _ succ par curr =>
      s.hp p nmHpAncestor = some anc ∧
      s.hp p nmHpSuccessor = some succ ∧
      s.hp p nmHpParent = some par ∧
      s.hp p nmHpLeaf = some curr ∧
      (s.heap anc).IsLiveOrRetired ∧
      (s.heap succ).IsLiveOrRetired ∧
      (s.heap par).IsLiveOrRetired ∧
      (s.heap curr).IsLiveOrRetired ∧
      ((s.heap succ).IsLive → NmMarkedPath s.heap succ curr)
  | .validate _ anc _ succ par curr _ e =>
      s.hp p nmHpAncestor = some anc ∧
      s.hp p nmHpSuccessor = some succ ∧
      s.hp p nmHpParent = some par ∧
      s.hp p nmHpLeaf = some curr ∧
      (s.heap anc).IsLiveOrRetired ∧
      (s.heap succ).IsLiveOrRetired ∧
      (s.heap par).IsLiveOrRetired ∧
      (s.heap curr).IsLiveOrRetired ∧
      ((s.heap succ).IsLive → NmMarkedPath s.heap succ curr) ∧
      (e.isMarked = true → (s.heap succ).IsLive → NmMarkedPath s.heap succ e.target)

private structure NmScotInv {P K : Type u} (s : NmState P K) : Prop where
  graph : LiveNmGraph s.heap
  thread_safe : ∀ p, NmThreadSafe s p

private theorem nmScotInv_init (P K : Type u) : NmScotInv (nmInit P K) where
  graph := {
    root_live := ⟨.internal none (NmEdge.clean 1) (NmEdge.clean 2), rfl⟩
    root_clean := fun d e hch => by
      cases d <;>
        simp only [nmInit_heap, nmRootAddr_eq_zero, nmInitHeap_zero, NmSlot.child?_live,
          NmNode.child?_internal, childOf_left, childOf_right, Option.some.injEq] at hch <;>
        subst hch <;> rfl
    live_child_live := fun u rk el er d hu => by
      rcases u with _ | _ | _ | u
      · simp only [nmInit_heap, nmInitHeap_zero, NmSlotStatus.live.injEq,
          NmNode.internal.injEq] at hu
        rcases hu with ⟨_, rfl, rfl⟩
        cases d
        · exact ⟨.leaf none, by simp⟩
        · exact ⟨.leaf none, by simp⟩
      · simp at hu
      · simp at hu
      · rw [nmInit_heap, nmInitHeap_of_ge_three K (by omega)] at hu; cases hu
    root_no_parent := fun u rk el er d hu => by
      rcases u with _ | _ | _ | u
      · simp only [nmInit_heap, nmInitHeap_zero, NmSlotStatus.live.injEq,
          NmNode.internal.injEq] at hu
        rcases hu with ⟨_, rfl, rfl⟩
        cases d <;> decide
      · simp at hu
      · simp at hu
      · rw [nmInit_heap, nmInitHeap_of_ge_three K (by omega)] at hu; cases hu
    unique_parent := fun u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂ h1 h2 ht => by
      rcases u₁ with _ | _ | _ | u₁
      · rcases u₂ with _ | _ | _ | u₂
        · simp only [nmInit_heap, nmInitHeap_zero, NmSlotStatus.live.injEq,
            NmNode.internal.injEq] at h1 h2
          rcases h1 with ⟨_, rfl, rfl⟩; rcases h2 with ⟨_, rfl, rfl⟩
          cases d₁ <;> cases d₂ <;> simp at ht ⊢
        · simp at h2
        · simp at h2
        · rw [nmInit_heap, nmInitHeap_of_ge_three K (by omega)] at h2; cases h2
      · simp at h1
      · simp at h1
      · rw [nmInit_heap, nmInitHeap_of_ge_three K (by omega)] at h1; cases h1
    retired_edges_marked := fun u rk el er hu => by
      rcases u with _ | _ | _ | u
      · simp at hu
      · simp at hu
      · simp at hu
      · rw [nmInit_heap, nmInitHeap_of_ge_three K (by omega)] at hu; cases hu
  }
  thread_safe := fun p => by simp [NmThreadSafe]

private theorem nmThreadSafe_same_heap {P K : Type u} {s s' : NmState P K} {p : P}
    (h1 : s'.heap = s.heap) (h2 : s'.hp p = s.hp p) (h3 : s'.threads p = s.threads p)
    (hs : NmThreadSafe s p) : NmThreadSafe s' p := by
  unfold NmThreadSafe at hs ⊢
  rw [h1, h2, h3]; exact hs

private theorem nmThreadSafe_heap_step {P K : Type u} {s s' : NmState P K} {p : P}
    (h2 : s'.hp p = s.hp p) (h3 : s'.threads p = s.threads p)
    (hmono : ∀ a, (s.heap a).IsLiveOrRetired → (s'.heap a).IsLiveOrRetired)
    (hpath : ∀ succ v, (s.heap succ).IsLiveOrRetired → (s'.heap succ).IsLive →
      ((s.heap succ).IsLive → NmMarkedPath s.heap succ v) → NmMarkedPath s'.heap succ v)
    (hs : NmThreadSafe s p) : NmThreadSafe s' p := by
  unfold NmThreadSafe at hs ⊢
  rw [h2, h3]
  cases hth : s.threads p with
  | idle => trivial
  | atNode _ anc _ succ par curr =>
    rw [hth] at hs
    rcases hs with ⟨h1, h2', h3', h4, ha, hs', hp', hc, hmp⟩
    exact ⟨h1, h2', h3', h4, hmono _ ha, hmono _ hs', hmono _ hp', hmono _ hc,
      fun hsl => hpath succ curr hs' hsl hmp⟩
  | validate _ anc _ succ par curr _ e =>
    rw [hth] at hs
    rcases hs with ⟨h1, h2', h3', h4, ha, hs', hp', hc, hmp, hmpe⟩
    exact ⟨h1, h2', h3', h4, hmono _ ha, hmono _ hs', hmono _ hp', hmono _ hc,
      fun hsl => hpath succ curr hs' hsl hmp,
      fun hmk hsl => hpath succ e.target hs' hsl (hmpe hmk)⟩

private theorem nmResetRootHp_self {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P) :
    nmResetRootHp hp p p nmHpAncestor = some nmRootAddr ∧
    nmResetRootHp hp p p nmHpSuccessor = some nmRootAddr ∧
    nmResetRootHp hp p p nmHpParent = some nmRootAddr ∧
    nmResetRootHp hp p p nmHpLeaf = some nmRootAddr :=
  ⟨nmResetRootHp_self_ancestor hp p, nmResetRootHp_self_successor hp p,
   nmResetRootHp_self_parent hp p, nmResetRootHp_self_leaf hp p⟩

private theorem nmResetRootHp_other {P : Type u} [DecidableEq P] (hp : HpTable P 5) {p q : P}
    (hqp : q ≠ p) : nmResetRootHp hp p q = hp q := by
  funext i; exact nmResetRootHp_ne hp hqp i

private theorem nmScotInv_step {P K : Type u} [DecidableEq P]
    {s s' : NmState P K} {lbl : NmLabel P K}
    (inv : NmScotInv s) (hstep : nmStep .scot s lbl s') : NmScotInv s' := by
  rcases inv with ⟨hg, hts⟩
  cases hstep with
  | start hidle =>
    rename_i p key
    refine ⟨hg, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨h4, h3, h2, h1⟩ := nmResetRootHp_self s.hp q
      have hr := hg.root_live.toLiveOrRetired
      simp only [NmThreadSafe, Function.update_self]
      exact ⟨h4, h3, h2, h1, hr, hr, hr, hr, fun _ => NmMarkedPath.refl _⟩
    · exact nmThreadSafe_same_heap (s := s) rfl (nmResetRootHp_other s.hp hqp)
        (Function.update_of_ne hqp _ _) (hts q)
  | readChild_internal hth_p hchild =>
    rename_i p key anc succ par curr dirA dir e
    refine ⟨hg, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have hq := hts q
      simp only [NmThreadSafe, hth_p] at hq
      rcases hq with ⟨h4, h3, h2, h1, ha, hs', hp', hc, hmp⟩
      simp only [NmThreadSafe, Function.update_self]
      refine ⟨by rw [setHp5_ne_idx _ _ (by decide)]; exact h4,
        by rw [setHp5_ne_idx _ _ (by decide)]; exact h3,
        by rw [setHp5_ne_idx _ _ (by decide)]; exact h2,
        by rw [setHp5_ne_idx _ _ (by decide)]; exact h1,
        ha, hs', hp', hc, hmp, fun hmk hsl => ?_⟩
      have hpath_c := hmp hsl
      have hc_live := nmMarkedPath_target_live hg hsl hpath_c
      obtain ⟨ndc, hndc⟩ := hc_live
      cases ndc with
      | leaf _ =>
        rw [NmSlot.child?_of_live hndc, NmNode.child?_leaf] at hchild; cases hchild
      | internal rk el er =>
        rw [NmSlot.child?_of_live hndc, NmNode.child?_internal] at hchild
        have hchild := Option.some.inj hchild
        have hstep_path : NmMarkedPath s.heap curr e.target :=
          NmMarkedPath.step rk el er dir e hndc hchild hmk rfl (NmMarkedPath.refl _)
        have htrans : ∀ {a b c : ℕ},
            NmMarkedPath s.heap a b → NmMarkedPath s.heap b c → NmMarkedPath s.heap a c := by
          intro a b c hab hbc
          induction hab with
          | refl _ => exact hbc
          | step rk' el' er' d' e' hl' hc' hm' ht' _ ih =>
            exact NmMarkedPath.step rk' el' er' d' e' hl' hc' hm' ht' (ih hbc)
        exact htrans hpath_c hstep_path
    · exact nmThreadSafe_same_heap (s := s) rfl (by funext i; exact setHp5_ne _ hqp _ _ i)
        (Function.update_of_ne hqp _ _) (hts q)
  | readChild_leaf hth_p hnone =>
    rename_i p key anc succ par curr dirA dir
    refine ⟨hg, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [NmThreadSafe]
    · exact nmThreadSafe_same_heap (s := s) rfl (by funext i; exact clearHp5_ne _ hqp i)
        (Function.update_of_ne hqp _ _) (hts q)
  | validate_clean_ok hth_p hclean hval =>
    rename_i p key anc succ par curr dirA dir e
    refine ⟨hg, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨rk, el, er, hcurr_live, hch⟩ := liveNmGraph_clean_source_live hg hval hclean
      have htgt_live : (s.heap e.target).IsLive :=
        hch ▸ hg.live_child_live curr rk el er dir hcurr_live
      simp only [NmThreadSafe, Function.update_self]
      refine ⟨by simp, by simp, by simp, by simp,
        ⟨_, Or.inl hcurr_live⟩, htgt_live.toLiveOrRetired,
        ⟨_, Or.inl hcurr_live⟩, htgt_live.toLiveOrRetired,
        fun _ => NmMarkedPath.refl _⟩
    · exact nmThreadSafe_same_heap (s := s) rfl (by funext i; simp [hqp])
        (Function.update_of_ne hqp _ _) (hts q)
  | validate_marked_scot_ok hth_p hmk hscot_mode hscot =>
    rename_i p key anc succ par curr dirA dir e
    refine ⟨hg, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have hq := hts q
      simp only [NmThreadSafe, hth_p] at hq
      rcases hq with ⟨h4, h3, _, _, ha, hs', _, hc, _, hmpe⟩
      obtain ⟨rka, ela, era, hanc_live, hch_a⟩ :=
        liveNmGraph_clean_source_live hg hscot (by rfl)
      have hsucc_live : (s.heap succ).IsLive := by
        have h := hg.live_child_live anc rka ela era dirA hanc_live
        rw [hch_a] at h; exact h
      have hpath_t : NmMarkedPath s.heap succ e.target := hmpe hmk hsucc_live
      have htgt_live : (s.heap e.target).IsLive :=
        nmMarkedPath_target_live hg hsucc_live hpath_t
      simp only [NmThreadSafe, Function.update_self]
      refine ⟨by rw [setHp5_ne_idx _ _ (by decide), setHp5_ne_idx _ _ (by decide)]; exact h4,
        by rw [setHp5_ne_idx _ _ (by decide), setHp5_ne_idx _ _ (by decide)]; exact h3,
        by simp, by simp, ha, hs', hc, htgt_live.toLiveOrRetired, hmpe hmk⟩
    · exact nmThreadSafe_same_heap (s := s) rfl (by funext i; simp [hqp])
        (Function.update_of_ne hqp _ _) (hts q)
  | validate_marked_local_ok hth_p hmk hlocal_mode hval =>
    -- Impossible under `mode = .scot`: `e.isMarked = true` contradicts `usesScotCheck`.
    rw [NmValidationMode.usesScotCheck_scot] at hlocal_mode
    rcases (NmEdge.isMarked_eq_true_iff _).mp hmk with h | h <;> simp [h] at hlocal_mode
  | validate_fail hth_p hfail =>
    rename_i p key anc succ par curr dirA dir e
    refine ⟨hg, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨h4, h3, h2, h1⟩ := nmResetRootHp_self s.hp q
      have hr := hg.root_live.toLiveOrRetired
      simp only [NmThreadSafe, Function.update_self]
      exact ⟨h4, h3, h2, h1, hr, hr, hr, hr, fun _ => NmMarkedPath.refl _⟩
    · exact nmThreadSafe_same_heap (s := s) rfl (nmResetRootHp_other s.hp hqp)
        (Function.update_of_ne hqp _ _) (hts q)
  | finish hth_p =>
    rename_i p key anc succ par curr dirA
    refine ⟨hg, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [NmThreadSafe]
    · exact nmThreadSafe_same_heap (s := s) rfl (by funext i; exact clearHp5_ne _ hqp i)
        (Function.update_of_ne hqp _ _) (hts q)
  | insertLeaf hpar_live hchild hold_leaf hfree_int hfree_leaf hne_new =>
    rename_i p parent newInt newLeaf oldLeaf dir rk k prk el er
    have hni_nlive : ¬ (s.heap newInt).IsLive := by
      rintro ⟨nd, hnd⟩; rcases hfree_int with h | h <;> rw [h] at hnd <;> cases hnd
    have hnl_nlive : ¬ (s.heap newLeaf).IsLive := by
      rintro ⟨nd, hnd⟩; rcases hfree_leaf with h | h <;> rw [h] at hnd <;> cases hnd
    have hni_ne_root : newInt ≠ nmRootAddr := fun h => hni_nlive (h ▸ hg.root_live)
    have hnl_ne_root : newLeaf ≠ nmRootAddr := fun h => hnl_nlive (h ▸ hg.root_live)
    have hni_ne_par : newInt ≠ parent := fun h => hni_nlive (h ▸ ⟨_, hpar_live⟩)
    have hnl_ne_par : newLeaf ≠ parent := fun h => hnl_nlive (h ▸ ⟨_, hpar_live⟩)
    have hni_ne_old : newInt ≠ oldLeaf := by
      intro h; obtain ⟨kv, hkv⟩ := hold_leaf; exact hni_nlive (h ▸ ⟨_, hkv⟩)
    have hnl_ne_old : newLeaf ≠ oldLeaf := by
      intro h; obtain ⟨kv, hkv⟩ := hold_leaf; exact hnl_nlive (h ▸ ⟨_, hkv⟩)
    have hold_ne_root : oldLeaf ≠ nmRootAddr := by
      have h := hg.root_no_parent parent prk el er dir hpar_live
      rw [hchild] at h; exact h
    let heap' : ℕ → NmSlot K := fun a =>
      if a = newInt then
        { status := .live (.internal (some rk) (NmEdge.clean oldLeaf) (NmEdge.clean newLeaf))
          ver := (s.heap newInt).ver + 1 }
      else if a = newLeaf then
        { status := .live (.leaf (some k)), ver := (s.heap newLeaf).ver + 1 }
      else if a = parent then
        setLiveChild (s.heap parent) dir (NmEdge.clean newInt)
      else s.heap a
    have hgraph' : LiveNmGraph heap' := {
      root_live := by
        simp only [heap', hni_ne_root.symm, hnl_ne_root.symm, ↓reduceIte]
        split_ifs with hp
        · exact setLiveChild_isLive hpar_live dir _
        · exact hg.root_live
      root_clean := fun d e hch => by
        simp only [heap', hni_ne_root.symm, hnl_ne_root.symm, ↓reduceIte] at hch
        split_ifs at hch with hp
        · subst hp
          rw [NmSlot.child?_of_live (setLiveChild_status_of_live hpar_live dir _),
            NmNode.setChild_internal, NmNode.child?_internal] at hch
          have hch := Option.some.inj hch
          by_cases hd : d = dir
          · subst hd; rw [childOf_setChildOf_self] at hch; rw [← hch]; rfl
          · rw [childOf_setChildOf_ne _ _ hd] at hch
            exact hg.root_clean d e (by
              rw [NmSlot.child?_of_live hpar_live, NmNode.child?_internal, hch])
        · exact hg.root_clean d e hch
      live_child_live := fun u rku elu eru d hu => by
        simp only [heap'] at hu
        by_cases h1 : u = newInt
        · subst h1
          simp only [↓reduceIte, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
          rcases hu with ⟨_, rfl, rfl⟩
          cases d with
          | left =>
            simp only [childOf_left, NmEdge.clean_target, heap', hni_ne_old.symm, hnl_ne_old.symm,
              ↓reduceIte]
            split_ifs with hp
            · exact setLiveChild_isLive hpar_live dir _
            · obtain ⟨kv, hkv⟩ := hold_leaf; exact ⟨_, hkv⟩
          | right =>
            simp only [childOf_right, NmEdge.clean_target, heap', hne_new.symm, ↓reduceIte]
            exact ⟨_, rfl⟩
        · by_cases h2 : u = newLeaf
          · subst h2; simp [hne_new.symm] at hu
          · by_cases h3 : u = parent
            · subst h3
              simp only [h1, h2, ↓reduceIte, setLiveChild_status_of_live hpar_live,
                NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
              rcases hu with ⟨_, rfl, rfl⟩
              by_cases hd : d = dir
              · subst hd
                rw [childOf_setChildOf_self, NmEdge.clean_target]
                exact ⟨.internal (some rk) (NmEdge.clean oldLeaf) (NmEdge.clean newLeaf),
                  by simp [heap']⟩
              · rw [childOf_setChildOf_ne _ _ hd]
                have hl := hg.live_child_live u prk el er d hpar_live
                simp only [heap']
                split_ifs with ha1 ha2 ha3
                · exact ⟨_, rfl⟩
                · exact ⟨_, rfl⟩
                · exact setLiveChild_isLive hpar_live dir _
                · exact hl
            · simp only [h1, h2, h3, ↓reduceIte] at hu
              have hl := hg.live_child_live u rku elu eru d hu
              simp only [heap']
              split_ifs with ha1 ha2 ha3
              · exact ⟨_, rfl⟩
              · exact ⟨_, rfl⟩
              · exact setLiveChild_isLive hpar_live dir _
              · exact hl
      root_no_parent := fun u rku elu eru d hu => by
        simp only [heap'] at hu
        by_cases h1 : u = newInt
        · subst h1
          simp only [↓reduceIte, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
          rcases hu with ⟨_, rfl, rfl⟩
          cases d with
          | left => simpa using hold_ne_root
          | right => simpa using hnl_ne_root
        · by_cases h2 : u = newLeaf
          · subst h2; simp [hne_new.symm] at hu
          · by_cases h3 : u = parent
            · subst h3
              simp only [h1, h2, ↓reduceIte, setLiveChild_status_of_live hpar_live,
                NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
              rcases hu with ⟨_, rfl, rfl⟩
              by_cases hd : d = dir
              · subst hd; rw [childOf_setChildOf_self]; exact hni_ne_root
              · rw [childOf_setChildOf_ne _ _ hd]
                exact hg.root_no_parent u prk el er d hpar_live
            · simp only [h1, h2, h3, ↓reduceIte] at hu
              exact hg.root_no_parent u rku elu eru d hu
      unique_parent := fun u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂ h1 h2 ht => by
        -- Helper: characterize target of `(u, d)` in `heap'`
        have hchar : ∀ u rku elu eru d, (heap' u).status = .live (.internal rku elu eru) →
            (u = newInt ∧ d = .left ∧ (childOf elu eru d).target = oldLeaf) ∨
            (u = newInt ∧ d = .right ∧ (childOf elu eru d).target = newLeaf) ∨
            (u = parent ∧ d = dir ∧ (childOf elu eru d).target = newInt) ∨
            ((u ≠ parent ∨ d ≠ dir) ∧ u ≠ newInt ∧ u ≠ newLeaf ∧
              ∃ rko elo ero, (s.heap u).status = .live (.internal rko elo ero) ∧
                childOf elu eru d = childOf elo ero d ∧
                (childOf elo ero d).target ≠ oldLeaf) := by
          intro u rku elu eru d hu
          simp only [heap'] at hu
          by_cases hu1 : u = newInt
          · subst hu1
            simp only [↓reduceIte, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
            rcases hu with ⟨_, rfl, rfl⟩
            cases d
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · by_cases hu2 : u = newLeaf
            · subst hu2; simp [hne_new.symm] at hu
            · by_cases hu3 : u = parent
              · subst hu3
                simp only [hu1, hu2, ↓reduceIte, setLiveChild_status_of_live hpar_live,
                  NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
                rcases hu with ⟨_, rfl, rfl⟩
                by_cases hd : d = dir
                · subst hd
                  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [childOf_setChildOf_self]; rfl⟩))
                · refine Or.inr (Or.inr (Or.inr ⟨Or.inr hd, hu1, hu2, prk, el, er, hpar_live,
                    childOf_setChildOf_ne _ _ hd _, fun hto => ?_⟩))
                  have heq := hg.unique_parent u u prk prk el er el er d dir hpar_live hpar_live
                    (hto.trans (by rw [hchild]; rfl))
                  exact hd heq.2
              · simp only [hu1, hu2, hu3, ↓reduceIte] at hu
                refine Or.inr (Or.inr (Or.inr ⟨Or.inl hu3, hu1, hu2, rku, elu, eru, hu, rfl,
                  fun hto => ?_⟩))
                have heq := hg.unique_parent u parent rku prk elu eru el er d dir hu hpar_live
                  (hto.trans (by rw [hchild]; rfl))
                exact hu3 heq.1
        have hnot_nl : ∀ u rku elu eru d, (s.heap u).status = .live (.internal rku elu eru) →
            (childOf elu eru d).target ≠ newInt ∧ (childOf elu eru d).target ≠ newLeaf := by
          intro u rku elu eru d hu
          have hl := hg.live_child_live u rku elu eru d hu
          exact ⟨fun h => hni_nlive (h ▸ hl), fun h => hnl_nlive (h ▸ hl)⟩
        rcases hchar u₁ rk₁ el₁ er₁ d₁ h1 with
          ⟨rfl, rfl, ht1⟩ | ⟨rfl, rfl, ht1⟩ | ⟨rfl, rfl, ht1⟩ |
          ⟨_, _, _, r1, l1, r1', hl1, hc1, hno1⟩ <;>
        rcases hchar u₂ rk₂ el₂ er₂ d₂ h2 with
          ⟨rfl, rfl, ht2⟩ | ⟨rfl, rfl, ht2⟩ | ⟨rfl, rfl, ht2⟩ |
          ⟨_, _, _, r2, l2, r2', hl2, hc2, hno2⟩
        · exact ⟨rfl, rfl⟩
        · exfalso; exact hnl_ne_old (ht2.symm.trans (ht.symm.trans ht1))
        · exfalso; exact hni_ne_old (ht2.symm.trans (ht.symm.trans ht1))
        · exfalso; exact hno2 (hc2 ▸ ht.symm.trans ht1)
        · exfalso; exact hnl_ne_old (ht1.symm.trans (ht.trans ht2))
        · exact ⟨rfl, rfl⟩
        · exfalso; exact hne_new (ht2.symm.trans (ht.symm.trans ht1))
        · exfalso; exact (hnot_nl _ _ _ _ _ hl2).2 (hc2 ▸ ht.symm.trans ht1)
        · exfalso; exact hni_ne_old (ht1.symm.trans (ht.trans ht2))
        · exfalso; exact hne_new (ht1.symm.trans (ht.trans ht2))
        · exact ⟨rfl, rfl⟩
        · exfalso; exact (hnot_nl _ _ _ _ _ hl2).1 (hc2 ▸ ht.symm.trans ht1)
        · exfalso; exact hno1 (hc1 ▸ ht.trans ht2)
        · exfalso; exact (hnot_nl _ _ _ _ _ hl1).2 (hc1 ▸ ht.trans ht2)
        · exfalso; exact (hnot_nl _ _ _ _ _ hl1).1 (hc1 ▸ ht.trans ht2)
        · exact hg.unique_parent u₁ u₂ r1 r2 l1 r1' l2 r2' d₁ d₂ hl1 hl2 (by rw [← hc1, ← hc2, ht])
      retired_edges_marked := fun u rku elu eru hu => by
        simp only [heap'] at hu
        by_cases h1 : u = newInt
        · simp [h1] at hu
        · by_cases h2 : u = newLeaf
          · subst h2; simp [hne_new.symm] at hu
          · by_cases h3 : u = parent
            · subst h3; simp [h1, h2, setLiveChild_status_of_live hpar_live] at hu
            · simp only [h1, h2, h3, ↓reduceIte] at hu
              exact hg.retired_edges_marked u rku elu eru hu
    }
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired → (heap' a).IsLiveOrRetired := by
      intro a ha
      simp only [heap']
      split_ifs with h1 h2 h3
      · exact ⟨_, Or.inl rfl⟩
      · exact ⟨_, Or.inl rfl⟩
      · exact (setLiveChild_isLive hpar_live dir _).toLiveOrRetired
      · exact ha
    have hpath : ∀ succ v, (s.heap succ).IsLiveOrRetired → (heap' succ).IsLive →
        ((s.heap succ).IsLive → NmMarkedPath s.heap succ v) → NmMarkedPath heap' succ v := by
      intro succ v hsr hsl' hmp
      have hsl : (s.heap succ).IsLive := by
        have hne1 : succ ≠ newInt := by
          intro h; subst h; rcases hsr with ⟨nd, h1 | h1⟩ <;>
            rcases hfree_int with h2 | h2 <;> rw [h2] at h1 <;> cases h1
        have hne2 : succ ≠ newLeaf := by
          intro h; subst h; rcases hsr with ⟨nd, h1 | h1⟩ <;>
            rcases hfree_leaf with h2 | h2 <;> rw [h2] at h1 <;> cases h1
        by_cases h3 : succ = parent
        · subst h3; exact ⟨_, hpar_live⟩
        · simpa [heap', hne1, hne2, h3] using hsl'
      have hp_lift : ∀ a b, NmMarkedPath s.heap a b → NmMarkedPath heap' a b := by
        intro a b hp
        induction hp with
        | refl _ => exact NmMarkedPath.refl _
        | @step u w v' rku elu eru d e hlu hchu hmk htgt _ ih =>
          have hu1 : u ≠ newInt := fun h => hni_nlive (h ▸ ⟨_, hlu⟩)
          have hu2 : u ≠ newLeaf := fun h => hnl_nlive (h ▸ ⟨_, hlu⟩)
          have hu_step : ∃ el' er',
              (heap' u).status = .live (.internal rku el' er') ∧ childOf el' er' d = e := by
            simp only [heap', hu1, hu2, ↓reduceIte]
            split_ifs with hu3
            · subst hu3
              rw [hpar_live] at hlu
              injection hlu with hnd; injection hnd with hrk hel her
              subst hrk; subst hel; subst her
              have hd_ne : d ≠ dir := by
                intro hdd; subst hdd; rw [hchild] at hchu; rw [← hchu] at hmk
                simp at hmk
              exact ⟨_, _, by rw [setLiveChild_status_of_live hpar_live, NmNode.setChild_internal],
                by rw [childOf_setChildOf_ne _ _ hd_ne]; exact hchu⟩
            · exact ⟨elu, eru, hlu, hchu⟩
          obtain ⟨el', er', hlu', hchu'⟩ := hu_step
          exact NmMarkedPath.step rku el' er' d e hlu' hchu' hmk htgt ih
      exact hp_lift succ v (hmp hsl)
    refine ⟨hgraph', fun q => nmThreadSafe_heap_step (s := s) rfl rfl hmono hpath (hts q)⟩
  | flagLeaf hne_root hpar_live hchild hleaf =>
    rename_i p parent leafAddr dir prk el er
    let heap' : ℕ → NmSlot K :=
      Function.update s.heap parent (setLiveChild (s.heap parent) dir (NmEdge.mkFlagged leafAddr))
    have hgraph' : LiveNmGraph heap' := {
      root_live := by simpa [heap', Function.update_of_ne hne_root.symm] using hg.root_live
      root_clean := fun d e hch => by
        have hrc : heap' nmRootAddr = s.heap nmRootAddr :=
          Function.update_of_ne hne_root.symm _ _
        rw [hrc] at hch
        exact hg.root_clean d e hch
      live_child_live := fun u rku elu eru d hu => by
        have hlt_tgt : (s.heap (childOf elu eru d).target).IsLive := by
          by_cases hup : u = parent
          · subst hup
            simp only [heap', Function.update_self, setLiveChild_status_of_live hpar_live,
              NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
            rcases hu with ⟨_, rfl, rfl⟩
            by_cases hd : d = dir
            · subst hd; rw [childOf_setChildOf_self]
              obtain ⟨kv, hkv⟩ := hleaf; exact ⟨_, hkv⟩
            · rw [childOf_setChildOf_ne _ _ hd]
              exact hg.live_child_live u prk el er d hpar_live
          · simp only [heap', Function.update_of_ne hup] at hu
            exact hg.live_child_live u rku elu eru d hu
        by_cases ht : (childOf elu eru d).target = parent
        · rw [ht]
          simpa only [heap', Function.update_self] using setLiveChild_isLive hpar_live dir _
        · simpa [heap', Function.update_of_ne ht] using hlt_tgt
      root_no_parent := fun u rku elu eru d hu => by
        by_cases hup : u = parent
        · subst hup
          simp only [heap', Function.update_self, setLiveChild_status_of_live hpar_live,
            NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
          rcases hu with ⟨_, rfl, rfl⟩
          by_cases hd : d = dir
          · subst hd; rw [childOf_setChildOf_self]
            have h := hg.root_no_parent u prk el er d hpar_live
            rw [hchild] at h; exact h
          · rw [childOf_setChildOf_ne _ _ hd]
            exact hg.root_no_parent u prk el er d hpar_live
        · simp only [heap', Function.update_of_ne hup] at hu
          exact hg.root_no_parent u rku elu eru d hu
      unique_parent := fun u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂ h1 h2 ht => by
        have horig : ∀ u rku elu eru d, (heap' u).status = .live (.internal rku elu eru) →
            ∃ rko elo ero, (s.heap u).status = .live (.internal rko elo ero) ∧
              (childOf elu eru d).target = (childOf elo ero d).target := by
          intro u rku elu eru d hu
          by_cases hup : u = parent
          · subst hup
            simp only [heap', Function.update_self, setLiveChild_status_of_live hpar_live,
              NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
            rcases hu with ⟨_, rfl, rfl⟩
            refine ⟨prk, el, er, hpar_live, ?_⟩
            by_cases hd : d = dir
            · subst hd; rw [childOf_setChildOf_self, hchild]; rfl
            · rw [childOf_setChildOf_ne _ _ hd]
          · simp only [heap', Function.update_of_ne hup] at hu
            exact ⟨rku, elu, eru, hu, rfl⟩
        obtain ⟨r1, l1, r1', hl1, ht1⟩ := horig u₁ rk₁ el₁ er₁ d₁ h1
        obtain ⟨r2, l2, r2', hl2, ht2⟩ := horig u₂ rk₂ el₂ er₂ d₂ h2
        exact hg.unique_parent u₁ u₂ r1 r2 l1 r1' l2 r2' d₁ d₂ hl1 hl2
          (ht1.symm.trans (ht.trans ht2))
      retired_edges_marked := fun u rku elu eru hu => by
        by_cases hup : u = parent
        · subst hup; simp [heap', setLiveChild_status_of_live hpar_live] at hu
        · simp only [heap', Function.update_of_ne hup] at hu
          exact hg.retired_edges_marked u rku elu eru hu
    }
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired → (heap' a).IsLiveOrRetired := by
      intro a ha
      by_cases h : a = parent
      · subst h
        simpa only [heap', Function.update_self] using
          (setLiveChild_isLive hpar_live dir _).toLiveOrRetired
      · simpa [heap', Function.update_of_ne h] using ha
    have hpath : ∀ succ v, (s.heap succ).IsLiveOrRetired → (heap' succ).IsLive →
        ((s.heap succ).IsLive → NmMarkedPath s.heap succ v) → NmMarkedPath heap' succ v := by
      intro succ v _ hsl' hmp
      have hsl : (s.heap succ).IsLive := by
        by_cases h : succ = parent
        · subst h; exact ⟨_, hpar_live⟩
        · simpa [heap', Function.update_of_ne h] using hsl'
      have hp_lift : ∀ a b, NmMarkedPath s.heap a b → NmMarkedPath heap' a b := by
        intro a b hp
        induction hp with
        | refl _ => exact NmMarkedPath.refl _
        | @step u w v' rku elu eru d e hlu hchu hmk htgt _ ih =>
          by_cases hup : u = parent
          · subst hup
            rw [hpar_live] at hlu
            injection hlu with hnd; injection hnd with hrk hel her
            subst hrk; subst hel; subst her
            have hd_ne : d ≠ dir := by
              intro hdd; subst hdd; rw [hchild] at hchu; rw [← hchu] at hmk
              simp at hmk
            exact NmMarkedPath.step prk
              (setChildOf el er dir (NmEdge.mkFlagged leafAddr)).1
              (setChildOf el er dir (NmEdge.mkFlagged leafAddr)).2 d e
              (by simp [heap', setLiveChild_status_of_live hpar_live])
              (by rw [childOf_setChildOf_ne _ _ hd_ne]; exact hchu) hmk htgt ih
          · exact NmMarkedPath.step rku elu eru d e
              (by simpa [heap', Function.update_of_ne hup] using hlu) hchu hmk htgt ih
      exact hp_lift succ v (hmp hsl)
    refine ⟨hgraph', fun q => nmThreadSafe_heap_step (s := s) rfl rfl hmono hpath (hts q)⟩
  | tagSibling hne_root hpar_live hflag_other hclean_sib =>
    rename_i p parent sibAddr deadLeaf dir prk el er
    let heap' : ℕ → NmSlot K :=
      Function.update s.heap parent (setLiveChild (s.heap parent) dir (NmEdge.mkTagged sibAddr))
    have hgraph' : LiveNmGraph heap' := {
      root_live := by simpa [heap', Function.update_of_ne hne_root.symm] using hg.root_live
      root_clean := fun d e hch => by
        have hrc : heap' nmRootAddr = s.heap nmRootAddr :=
          Function.update_of_ne hne_root.symm _ _
        rw [hrc] at hch
        exact hg.root_clean d e hch
      live_child_live := fun u rku elu eru d hu => by
        have hlt_tgt : (s.heap (childOf elu eru d).target).IsLive := by
          by_cases hup : u = parent
          · subst hup
            simp only [heap', Function.update_self, setLiveChild_status_of_live hpar_live,
              NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
            rcases hu with ⟨_, rfl, rfl⟩
            by_cases hd : d = dir
            · subst hd; rw [childOf_setChildOf_self]
              have h := hg.live_child_live u prk el er d hpar_live
              rw [hclean_sib] at h; exact h
            · rw [childOf_setChildOf_ne _ _ hd]
              exact hg.live_child_live u prk el er d hpar_live
          · simp only [heap', Function.update_of_ne hup] at hu
            exact hg.live_child_live u rku elu eru d hu
        by_cases ht : (childOf elu eru d).target = parent
        · rw [ht]
          simpa only [heap', Function.update_self] using setLiveChild_isLive hpar_live dir _
        · simpa [heap', Function.update_of_ne ht] using hlt_tgt
      root_no_parent := fun u rku elu eru d hu => by
        by_cases hup : u = parent
        · subst hup
          simp only [heap', Function.update_self, setLiveChild_status_of_live hpar_live,
            NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
          rcases hu with ⟨_, rfl, rfl⟩
          by_cases hd : d = dir
          · subst hd; rw [childOf_setChildOf_self]
            have h := hg.root_no_parent u prk el er d hpar_live
            rw [hclean_sib] at h; exact h
          · rw [childOf_setChildOf_ne _ _ hd]
            exact hg.root_no_parent u prk el er d hpar_live
        · simp only [heap', Function.update_of_ne hup] at hu
          exact hg.root_no_parent u rku elu eru d hu
      unique_parent := fun u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂ h1 h2 ht => by
        have horig : ∀ u rku elu eru d, (heap' u).status = .live (.internal rku elu eru) →
            ∃ rko elo ero, (s.heap u).status = .live (.internal rko elo ero) ∧
              (childOf elu eru d).target = (childOf elo ero d).target := by
          intro u rku elu eru d hu
          by_cases hup : u = parent
          · subst hup
            simp only [heap', Function.update_self, setLiveChild_status_of_live hpar_live,
              NmNode.setChild_internal, NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
            rcases hu with ⟨_, rfl, rfl⟩
            refine ⟨prk, el, er, hpar_live, ?_⟩
            by_cases hd : d = dir
            · subst hd; rw [childOf_setChildOf_self, hclean_sib]; rfl
            · rw [childOf_setChildOf_ne _ _ hd]
          · simp only [heap', Function.update_of_ne hup] at hu
            exact ⟨rku, elu, eru, hu, rfl⟩
        obtain ⟨r1, l1, r1', hl1, ht1⟩ := horig u₁ rk₁ el₁ er₁ d₁ h1
        obtain ⟨r2, l2, r2', hl2, ht2⟩ := horig u₂ rk₂ el₂ er₂ d₂ h2
        exact hg.unique_parent u₁ u₂ r1 r2 l1 r1' l2 r2' d₁ d₂ hl1 hl2
          (ht1.symm.trans (ht.trans ht2))
      retired_edges_marked := fun u rku elu eru hu => by
        by_cases hup : u = parent
        · subst hup; simp [heap', setLiveChild_status_of_live hpar_live] at hu
        · simp only [heap', Function.update_of_ne hup] at hu
          exact hg.retired_edges_marked u rku elu eru hu
    }
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired → (heap' a).IsLiveOrRetired := by
      intro a ha
      by_cases h : a = parent
      · subst h
        simpa only [heap', Function.update_self] using
          (setLiveChild_isLive hpar_live dir _).toLiveOrRetired
      · simpa [heap', Function.update_of_ne h] using ha
    have hpath : ∀ succ v, (s.heap succ).IsLiveOrRetired → (heap' succ).IsLive →
        ((s.heap succ).IsLive → NmMarkedPath s.heap succ v) → NmMarkedPath heap' succ v := by
      intro succ v _ hsl' hmp
      have hsl : (s.heap succ).IsLive := by
        by_cases h : succ = parent
        · subst h; exact ⟨_, hpar_live⟩
        · simpa [heap', Function.update_of_ne h] using hsl'
      have hp_lift : ∀ a b, NmMarkedPath s.heap a b → NmMarkedPath heap' a b := by
        intro a b hp
        induction hp with
        | refl _ => exact NmMarkedPath.refl _
        | @step u w v' rku elu eru d e hlu hchu hmk htgt _ ih =>
          by_cases hup : u = parent
          · subst hup
            rw [hpar_live] at hlu
            injection hlu with hnd; injection hnd with hrk hel her
            subst hrk; subst hel; subst her
            have hd_ne : d ≠ dir := by
              intro hdd; subst hdd; rw [hclean_sib] at hchu; rw [← hchu] at hmk
              simp at hmk
            exact NmMarkedPath.step prk
              (setChildOf el er dir (NmEdge.mkTagged sibAddr)).1
              (setChildOf el er dir (NmEdge.mkTagged sibAddr)).2 d e
              (by simp [heap', setLiveChild_status_of_live hpar_live])
              (by rw [childOf_setChildOf_ne _ _ hd_ne]; exact hchu) hmk htgt ih
          · exact NmMarkedPath.step rku elu eru d e
              (by simpa [heap', Function.update_of_ne hup] using hlu) hchu hmk htgt ih
      exact hp_lift succ v (hmp hsl)
    refine ⟨hgraph', fun q => nmThreadSafe_heap_step (s := s) rfl rfl hmono hpath (hts q)⟩
  | unlinkTaggedChain hanc_live hanc_child hchain =>
    rename_i p anc first surv dirA rest deadLeaves ark el er
    let cs := first :: rest
    let R := cs ++ deadLeaves
    have hanc_notin_cs : anc ∉ cs := by
      intro hmem
      obtain ⟨rk', el', er', hl', hml, hmr⟩ := nmTaggedChain_internal_marked hchain anc hmem
      rw [hanc_live] at hl'
      injection hl' with hnd; injection hnd with _ hel her
      subst hel; subst her
      cases dirA with
      | left =>
        rw [childOf_left] at hanc_child; rw [hanc_child] at hml
        simp at hml
      | right =>
        rw [childOf_right] at hanc_child; rw [hanc_child] at hmr
        simp at hmr
    have hanc_notin_ls : anc ∉ deadLeaves := by
      intro hmem
      obtain ⟨kv, hkv⟩ := nmTaggedChain_leaves_live hchain anc hmem
      rw [hanc_live] at hkv; cases hkv
    have hanc_notin_R : anc ∉ R := by
      simp [R, hanc_notin_cs, hanc_notin_ls]
    have hroot_notin_R : nmRootAddr ∉ R := by
      intro hmem
      rcases List.mem_append.mp hmem with hcs | hls
      · rcases (nmTaggedChain_parent_of_mem hchain).1 nmRootAddr hcs with hrf |
          ⟨c, _, rkc, elc, erc, dc, hcl, hct⟩
        · have h := hg.root_no_parent anc ark el er dirA hanc_live
          rw [hanc_child, ← hrf] at h; exact h rfl
        · exact hg.root_no_parent c rkc elc erc dc hcl hct
      · obtain ⟨c, _, rkc, elc, erc, dc, hcl, hct⟩ :=
          (nmTaggedChain_parent_of_mem hchain).2.1 nmRootAddr hls
        exact hg.root_no_parent c rkc elc erc dc hcl hct
    obtain ⟨hsurv_ncs, hsurv_nls⟩ :=
      nmTaggedChain_disjoint hg hchain anc ark el er dirA hanc_live
        (by rw [hanc_child]; rfl) hanc_notin_cs
    have hsurv_notin_R : surv ∉ R := fun h => (List.mem_append.mp h).elim hsurv_ncs hsurv_nls
    have hsurv_live : (s.heap surv).IsLive := by
      obtain ⟨c, _, rkc, elc, erc, dc, hcl, hct⟩ := (nmTaggedChain_parent_of_mem hchain).2.2
      exact hct ▸ hg.live_child_live c rkc elc erc dc hcl
    have hsurv_ne_root : surv ≠ nmRootAddr := by
      obtain ⟨c, _, rkc, elc, erc, dc, hcl, hct⟩ := (nmTaggedChain_parent_of_mem hchain).2.2
      exact hct ▸ hg.root_no_parent c rkc elc erc dc hcl
    let heap' : ℕ → NmSlot K := fun a =>
      if a = anc then setLiveChild (s.heap anc) dirA (NmEdge.clean surv)
      else retireNmList s.heap R a
    have hgraph' : LiveNmGraph heap' := {
      root_live := by
        simp only [heap']
        split_ifs with ha
        · exact setLiveChild_isLive hanc_live dirA _
        · rw [retireNmList_of_not_mem _ hroot_notin_R]; exact hg.root_live
      root_clean := fun d e hch => by
        simp only [heap'] at hch
        split_ifs at hch with ha
        · subst ha
          rw [NmSlot.child?_of_live (setLiveChild_status_of_live hanc_live dirA _),
            NmNode.setChild_internal, NmNode.child?_internal] at hch
          have hch := Option.some.inj hch
          by_cases hd : d = dirA
          · subst hd; rw [childOf_setChildOf_self] at hch; rw [← hch]; rfl
          · rw [childOf_setChildOf_ne _ _ hd] at hch
            exact hg.root_clean d e (by
              rw [NmSlot.child?_of_live hanc_live, NmNode.child?_internal, hch])
        · rw [retireNmList_of_not_mem _ hroot_notin_R] at hch
          exact hg.root_clean d e hch
      live_child_live := fun u rku elu eru d hu => by
        simp only [heap'] at hu
        by_cases hua : u = anc
        · subst hua
          simp only [↓reduceIte, setLiveChild_status_of_live hanc_live, NmNode.setChild_internal,
            NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
          rcases hu with ⟨_, rfl, rfl⟩
          by_cases hd : d = dirA
          · subst hd
            rw [childOf_setChildOf_self, NmEdge.clean_target]
            simp only [heap']
            split_ifs with hsa
            · exact setLiveChild_isLive hanc_live d _
            · rw [retireNmList_of_not_mem _ hsurv_notin_R]; exact hsurv_live
          · rw [childOf_setChildOf_ne _ _ hd]
            have hl := hg.live_child_live u ark el er d hanc_live
            have ht_notin : (childOf el er d).target ∉ R := by
              intro hmem
              rcases List.mem_append.mp hmem with hcs | hls
              · rcases (nmTaggedChain_parent_of_mem hchain).1 _ hcs with hrf |
                  ⟨c, hc_mem, rkc, elc, erc, dc, hcl, hct⟩
                · have heq := hg.unique_parent u u ark ark el er el er d dirA hanc_live hanc_live
                    (by rw [hrf, hanc_child]; rfl)
                  exact hd heq.2
                · have heq := (hg.unique_parent u c ark rkc el er elc erc d dc hanc_live hcl
                    hct.symm).1
                  exact hanc_notin_cs (heq ▸ hc_mem)
              · obtain ⟨c, hc_mem, rkc, elc, erc, dc, hcl, hct⟩ :=
                  (nmTaggedChain_parent_of_mem hchain).2.1 _ hls
                have heq := (hg.unique_parent u c ark rkc el er elc erc d dc hanc_live hcl
                  hct.symm).1
                exact hanc_notin_cs (heq ▸ hc_mem)
            simp only [heap']
            split_ifs with ha
            · exact setLiveChild_isLive hanc_live dirA _
            · rw [retireNmList_of_not_mem _ ht_notin]; exact hl
        · simp only [hua, ↓reduceIte] at hu
          have hu_notin_R : u ∉ R := by
            intro hmem
            rw [retireNmList_of_mem _ hmem] at hu
            rcases List.mem_append.mp hmem with hcs | hls
            · obtain ⟨_, _, _, hl', _, _⟩ := nmTaggedChain_internal_marked hchain u hcs
              rw [retireNmSlot_status_of_live hl'] at hu; cases hu
            · obtain ⟨_, hkv⟩ := nmTaggedChain_leaves_live hchain u hls
              rw [retireNmSlot_status_of_live hkv] at hu; cases hu
          rw [retireNmList_of_not_mem _ hu_notin_R] at hu
          have hl := hg.live_child_live u rku elu eru d hu
          have ht_notin : (childOf elu eru d).target ∉ R := by
            intro hmem
            rcases List.mem_append.mp hmem with hcs | hls
            · rcases (nmTaggedChain_parent_of_mem hchain).1 _ hcs with hrf |
                ⟨c, hc_mem, rkc, elc, erc, dc, hcl, hct⟩
              · have heq := (hg.unique_parent u anc rku ark elu eru el er d dirA hu hanc_live
                  (by rw [hrf, hanc_child]; rfl)).1
                exact hua heq
              · have heq := (hg.unique_parent u c rku rkc elu eru elc erc d dc hu hcl
                  hct.symm).1
                exact hu_notin_R (List.mem_append_left deadLeaves (heq ▸ hc_mem))
            · obtain ⟨c, hc_mem, rkc, elc, erc, dc, hcl, hct⟩ :=
                (nmTaggedChain_parent_of_mem hchain).2.1 _ hls
              have heq := (hg.unique_parent u c rku rkc elu eru elc erc d dc hu hcl
                hct.symm).1
              exact hu_notin_R (List.mem_append_left deadLeaves (heq ▸ hc_mem))
          simp only [heap']
          split_ifs with ha
          · exact setLiveChild_isLive hanc_live dirA _
          · rw [retireNmList_of_not_mem _ ht_notin]; exact hl
      root_no_parent := fun u rku elu eru d hu => by
        simp only [heap'] at hu
        by_cases hua : u = anc
        · subst hua
          simp only [↓reduceIte, setLiveChild_status_of_live hanc_live, NmNode.setChild_internal,
            NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
          rcases hu with ⟨_, rfl, rfl⟩
          by_cases hd : d = dirA
          · subst hd; rw [childOf_setChildOf_self]; exact hsurv_ne_root
          · rw [childOf_setChildOf_ne _ _ hd]
            exact hg.root_no_parent u ark el er d hanc_live
        · simp only [hua, ↓reduceIte] at hu
          by_cases hmem : u ∈ R
          · rw [retireNmList_of_mem _ hmem] at hu
            rcases List.mem_append.mp hmem with hcs | hls
            · obtain ⟨_, _, _, hl', _, _⟩ := nmTaggedChain_internal_marked hchain u hcs
              rw [retireNmSlot_status_of_live hl'] at hu; cases hu
            · obtain ⟨_, hkv⟩ := nmTaggedChain_leaves_live hchain u hls
              rw [retireNmSlot_status_of_live hkv] at hu; cases hu
          · rw [retireNmList_of_not_mem _ hmem] at hu
            exact hg.root_no_parent u rku elu eru d hu
      unique_parent := fun u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂ h1 h2 ht => by
        have hchar : ∀ u rku elu eru d, (heap' u).status = .live (.internal rku elu eru) →
            (u = anc ∧ d = dirA ∧ (childOf elu eru d).target = surv) ∨
            (u ∉ R ∧ ∃ rko elo ero, (s.heap u).status = .live (.internal rko elo ero) ∧
              (childOf elu eru d).target = (childOf elo ero d).target ∧
              (childOf elo ero d).target ≠ surv) := by
          intro u rku elu eru d hu
          simp only [heap'] at hu
          by_cases hua : u = anc
          · subst hua
            simp only [↓reduceIte, setLiveChild_status_of_live hanc_live, NmNode.setChild_internal,
              NmSlotStatus.live.injEq, NmNode.internal.injEq] at hu
            rcases hu with ⟨_, rfl, rfl⟩
            by_cases hd : d = dirA
            · subst hd
              exact Or.inl ⟨rfl, rfl, by rw [childOf_setChildOf_self]; rfl⟩
            · refine Or.inr ⟨hanc_notin_R, ark, el, er, hanc_live,
                by rw [childOf_setChildOf_ne _ _ hd], fun hts' => ?_⟩
              obtain ⟨cl, hcl_mem, rkl, ell, erl, dl, hcl_live, hcl_tgt⟩ :=
                (nmTaggedChain_parent_of_mem hchain).2.2
              have heq := (hg.unique_parent u cl ark rkl el er ell erl d dl hanc_live hcl_live
                (hts'.trans hcl_tgt.symm)).1
              exact hanc_notin_cs (heq ▸ hcl_mem)
          · simp only [hua, ↓reduceIte] at hu
            have hu_nr : u ∉ R := by
              intro hmem
              rw [retireNmList_of_mem _ hmem] at hu
              rcases List.mem_append.mp hmem with hcs | hls
              · obtain ⟨_, _, _, hl', _, _⟩ := nmTaggedChain_internal_marked hchain u hcs
                rw [retireNmSlot_status_of_live hl'] at hu; cases hu
              · obtain ⟨_, hkv⟩ := nmTaggedChain_leaves_live hchain u hls
                rw [retireNmSlot_status_of_live hkv] at hu; cases hu
            rw [retireNmList_of_not_mem _ hu_nr] at hu
            refine Or.inr ⟨hu_nr, rku, elu, eru, hu, rfl, fun hts' => ?_⟩
            obtain ⟨cl, hcl_mem, rkl, ell, erl, dl, hcl_live, hcl_tgt⟩ :=
              (nmTaggedChain_parent_of_mem hchain).2.2
            have heq := (hg.unique_parent u cl rku rkl elu eru ell erl d dl hu hcl_live
              (hts'.trans hcl_tgt.symm)).1
            exact hu_nr (List.mem_append_left deadLeaves (heq ▸ hcl_mem))
        rcases hchar u₁ rk₁ el₁ er₁ d₁ h1 with
          ⟨rfl, rfl, ht1⟩ | ⟨_, r1, l1, r1', hl1, hc1, hns1⟩ <;>
        rcases hchar u₂ rk₂ el₂ er₂ d₂ h2 with
          ⟨rfl, rfl, ht2⟩ | ⟨_, r2, l2, r2', hl2, hc2, hns2⟩
        · exact ⟨rfl, rfl⟩
        · exfalso; exact hns2 (hc2 ▸ ht.symm.trans ht1)
        · exfalso; exact hns1 (hc1 ▸ ht.trans ht2)
        · exact hg.unique_parent u₁ u₂ r1 r2 l1 r1' l2 r2' d₁ d₂ hl1 hl2
            (hc1.symm.trans (ht.trans hc2))
      retired_edges_marked := fun u rku elu eru hu => by
        simp only [heap'] at hu
        by_cases hua : u = anc
        · subst hua; simp [setLiveChild_status_of_live hanc_live] at hu
        · simp only [hua, ↓reduceIte] at hu
          by_cases hmem : u ∈ R
          · rw [retireNmList_of_mem _ hmem] at hu
            rcases List.mem_append.mp hmem with hcs | hls
            · obtain ⟨rk', el', er', hl', hml, hmr⟩ := nmTaggedChain_internal_marked hchain u hcs
              rw [retireNmSlot_status_of_live hl'] at hu
              simp only [NmSlotStatus.retired.injEq, NmNode.internal.injEq] at hu
              rcases hu with ⟨_, rfl, rfl⟩
              exact ⟨hml, hmr⟩
            · obtain ⟨kv, hkv⟩ := nmTaggedChain_leaves_live hchain u hls
              rw [retireNmSlot_status_of_live hkv] at hu; cases hu
          · rw [retireNmList_of_not_mem _ hmem] at hu
            exact hg.retired_edges_marked u rku elu eru hu
    }
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired → (heap' a).IsLiveOrRetired := by
      intro a ha
      simp only [heap']
      split_ifs with h1
      · exact (setLiveChild_isLive hanc_live dirA _).toLiveOrRetired
      · by_cases hmem : a ∈ R
        · rw [retireNmList_of_mem _ hmem]; exact retireNmSlot_isLiveOrRetired ha
        · rw [retireNmList_of_not_mem _ hmem]; exact ha
    have hpath : ∀ succ v, (s.heap succ).IsLiveOrRetired → (heap' succ).IsLive →
        ((s.heap succ).IsLive → NmMarkedPath s.heap succ v) → NmMarkedPath heap' succ v := by
      intro succ v _ hsl' hmp
      have hsucc_notin_R : succ ∉ R := by
        intro hmem
        have hne_a : succ ≠ anc := fun h => hanc_notin_R (h ▸ hmem)
        simp only [heap', hne_a, ↓reduceIte, retireNmList_of_mem _ hmem] at hsl'
        rcases hsl' with ⟨nd, hnd⟩
        rcases List.mem_append.mp hmem with hcs | hls
        · obtain ⟨_, _, _, hl', _, _⟩ := nmTaggedChain_internal_marked hchain succ hcs
          rw [retireNmSlot_status_of_live hl'] at hnd; cases hnd
        · obtain ⟨_, hkv⟩ := nmTaggedChain_leaves_live hchain succ hls
          rw [retireNmSlot_status_of_live hkv] at hnd; cases hnd
      have hsl : (s.heap succ).IsLive := by
        by_cases h : succ = anc
        · subst h; exact ⟨_, hanc_live⟩
        · simpa [heap', h, retireNmList_of_not_mem _ hsucc_notin_R] using hsl'
      exact nmMarkedPath_preserve_unlink hg hanc_live hanc_child hchain succ v hsucc_notin_R
        (hmp hsl)
    refine ⟨hgraph', fun q => nmThreadSafe_heap_step (s := s) rfl rfl hmono hpath (hts q)⟩
  | reclaim hret hunprot =>
    rename_i addr nd
    have hne_root : addr ≠ nmRootAddr := by
      intro h; subst h; rcases hg.root_live with ⟨ndr, hndr⟩; rw [hndr] at hret; cases hret
    let heap' : ℕ → NmSlot K := Function.update s.heap addr { s.heap addr with status := .freed }
    have hgraph' : LiveNmGraph heap' := {
      root_live := by simpa [heap', Function.update_of_ne hne_root.symm] using hg.root_live
      root_clean := fun d e hch => by
        have hrc : heap' nmRootAddr = s.heap nmRootAddr :=
          Function.update_of_ne hne_root.symm _ _
        rw [hrc] at hch
        exact hg.root_clean d e hch
      live_child_live := fun u rku elu eru d hu => by
        have hua : u ≠ addr := fun h => by subst h; simp [heap'] at hu
        simp only [heap', Function.update_of_ne hua] at hu
        have hl := hg.live_child_live u rku elu eru d hu
        have hta : (childOf elu eru d).target ≠ addr := by
          intro h; rcases hl with ⟨ndl, hndl⟩; rw [h, hret] at hndl; cases hndl
        simpa [heap', Function.update_of_ne hta] using hl
      root_no_parent := fun u rku elu eru d hu => by
        have hua : u ≠ addr := fun h => by subst h; simp [heap'] at hu
        simp only [heap', Function.update_of_ne hua] at hu
        exact hg.root_no_parent u rku elu eru d hu
      unique_parent := fun u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂ h1 h2 ht => by
        have hne1 : u₁ ≠ addr := fun h => by subst h; simp [heap'] at h1
        have hne2 : u₂ ≠ addr := fun h => by subst h; simp [heap'] at h2
        simp only [heap', Function.update_of_ne hne1] at h1
        simp only [heap', Function.update_of_ne hne2] at h2
        exact hg.unique_parent u₁ u₂ rk₁ rk₂ el₁ er₁ el₂ er₂ d₁ d₂ h1 h2 ht
      retired_edges_marked := fun u rku elu eru hu => by
        by_cases h : u = addr
        · subst h; simp [heap'] at hu
        · simp only [heap', Function.update_of_ne h] at hu
          exact hg.retired_edges_marked u rku elu eru hu
    }
    have hpath : ∀ u v, NmMarkedPath s.heap u v → NmMarkedPath heap' u v := by
      intro u v hp
      induction hp with
      | refl _ => exact NmMarkedPath.refl _
      | @step u w v' rku elu eru d e hlu hchu hmk htgt _ ih =>
        have hua : u ≠ addr := fun h => by subst h; rw [hret] at hlu; cases hlu
        exact NmMarkedPath.step rku elu eru d e
          (by simpa [heap', Function.update_of_ne hua] using hlu) hchu hmk htgt ih
    refine ⟨hgraph', fun q => ?_⟩
    have hq := hts q
    unfold NmThreadSafe at hq ⊢
    cases hth : s.threads q with
    | idle => trivial
    | atNode _ anc _ succ par curr =>
      rw [hth] at hq
      rcases hq with ⟨h4, h3, h2, h1, ha, hs', hp', hc, hmp⟩
      have hna : anc ≠ addr := fun h => hunprot ⟨q, nmHpAncestor, h ▸ h4⟩
      have hns : succ ≠ addr := fun h => hunprot ⟨q, nmHpSuccessor, h ▸ h3⟩
      have hnp : par ≠ addr := fun h => hunprot ⟨q, nmHpParent, h ▸ h2⟩
      have hnc : curr ≠ addr := fun h => hunprot ⟨q, nmHpLeaf, h ▸ h1⟩
      exact ⟨h4, h3, h2, h1,
        by simpa [heap', Function.update_of_ne hna] using ha,
        by simpa [heap', Function.update_of_ne hns] using hs',
        by simpa [heap', Function.update_of_ne hnp] using hp',
        by simpa [heap', Function.update_of_ne hnc] using hc,
        fun hsl' => hpath _ _ (hmp (by simpa [heap', Function.update_of_ne hns] using hsl'))⟩
    | validate _ anc _ succ par curr _ e =>
      rw [hth] at hq
      rcases hq with ⟨h4, h3, h2, h1, ha, hs', hp', hc, hmp, hmpe⟩
      have hna : anc ≠ addr := fun h => hunprot ⟨q, nmHpAncestor, h ▸ h4⟩
      have hns : succ ≠ addr := fun h => hunprot ⟨q, nmHpSuccessor, h ▸ h3⟩
      have hnp : par ≠ addr := fun h => hunprot ⟨q, nmHpParent, h ▸ h2⟩
      have hnc : curr ≠ addr := fun h => hunprot ⟨q, nmHpLeaf, h ▸ h1⟩
      exact ⟨h4, h3, h2, h1,
        by simpa [heap', Function.update_of_ne hna] using ha,
        by simpa [heap', Function.update_of_ne hns] using hs',
        by simpa [heap', Function.update_of_ne hnp] using hp',
        by simpa [heap', Function.update_of_ne hnc] using hc,
        fun hsl' => hpath _ _ (hmp (by simpa [heap', Function.update_of_ne hns] using hsl')),
        fun hmk hsl' =>
          hpath _ _ (hmpe hmk (by simpa [heap', Function.update_of_ne hns] using hsl'))⟩

private theorem nmScotInv_mtr {P K : Type u} [DecidableEq P]
    {tr : List (NmLabel P K)} {s₀ s : NmState P K}
    (hreach : (nmLTS .scot P K).MTr s₀ tr s) (h0 : NmScotInv s₀) : NmScotInv s := by
  induction hreach with
  | refl => exact h0
  | stepL hstep _ ih => exact ih (nmScotInv_step h0 hstep)

private theorem nmScotInv_reachable {P K : Type u} [DecidableEq P]
    {tr : List (NmLabel P K)} {s : NmState P K}
    (hreach : (nmLTS .scot P K).MTr (nmInit P K) tr s) : NmScotInv s :=
  nmScotInv_mtr hreach (nmScotInv_init P K)

/-- **SCOT memory safety for the Natarajan-Mittal tree** (`main.tex:414-418`):
In every reachable state of `nmLTS .scot P K`, every heap address dereferenced by any transition
label is `.live` or `.retired` (`NmSlot.IsLiveOrRetired`), never `.freed` or `.unallocated`, under
arbitrary concurrent multi-edge tagged-chain unlinking, adversarial SMR reclamation, and ABA
address recycling. -/
theorem nmTree_scot_memory_safe {P K : Type u} [DecidableEq P]
    {tr : List (NmLabel P K)} {s : NmState P K} {lbl : NmLabel P K}
    (hreach : (nmLTS .scot P K).MTr (nmInit P K) tr s)
    {addr : ℕ} (hderef : addr ∈ NmDerefAddrs .scot s lbl) :
    (s.heap addr).IsLiveOrRetired := by
  have inv := nmScotInv_reachable hreach
  cases lbl with
  | readChild p dir =>
    have hq := inv.thread_safe p
    unfold NmThreadSafe at hq
    simp only [NmDerefAddrs_readChild] at hderef
    cases hth : s.threads p <;> rw [hth] at hq hderef
    · exact False.elim hderef
    · rw [Set.mem_singleton_iff.mp hderef]; exact hq.2.2.2.2.2.2.2.1
    · exact False.elim hderef
  | validateChild p =>
    have hq := inv.thread_safe p
    unfold NmThreadSafe at hq
    simp only [NmDerefAddrs_validateChild] at hderef
    cases hth : s.threads p <;> rw [hth] at hq hderef
    · exact False.elim hderef
    · exact False.elim hderef
    · dsimp only at hderef
      split_ifs at hderef
      · rw [Set.mem_singleton_iff.mp hderef]; exact hq.2.2.2.2.1
      · rw [Set.mem_singleton_iff.mp hderef]; exact hq.2.2.2.2.2.2.2.1
  | start _ _ | finish _ | insertLeaf _ _ _ _ _ _ _ | flagLeaf _ _ _ | tagSibling _ _ _
    | unlinkTaggedChain _ _ _ _ _ _ | reclaim _ =>
    exact False.elim hderef

/-- **SCOT bounded unreclaimed memory for Natarajan-Mittal (5 HPs, no 6th HP needed)**
(`main.tex:156, 414, 418`):
In any state of `nmLTS .scot P K`, at most `5 * Fintype.card P` tree addresses are pinned by hazard
pointers; every retired node outside that finite set is immediately eligible for `.reclaim`. -/
theorem nmTree_scot_bounded_limbo {P K : Type u} [DecidableEq P] [Fintype P]
    (s : NmState P K) :
    ∃ blocked : Finset ℕ, blocked.card ≤ 5 * Fintype.card P ∧
      ∀ a, (∃ nd, (s.heap a).status = .retired nd) → a ∉ blocked →
        ∃ s', (nmLTS .scot P K).Tr s (.reclaim a) s' := by
  refine ⟨protectedFinset s.hp, card_protectedFinset_le s.hp, fun a ⟨nd, hret⟩ hnot => ?_⟩
  exact ⟨_, nmStep.reclaim hret fun hprot => hnot ((mem_protectedFinset_iff s.hp a).2 hprot)⟩


end Papers.arxiv_2504_06254
