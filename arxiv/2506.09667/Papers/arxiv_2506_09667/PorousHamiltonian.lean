module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09667.Families
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian-Connectedness of the Porous-Spectrum Family $F_k$ (`arXiv:2506.09667`)

Formalizes Lemma 4 of Goedgebeur, Jooken, Provoost, and Zamfirescu,
*On a conjecture of Faudree and Schelp* (`arXiv:2506.09667v1`), proving under standard Lean axioms
that `FGraph k` is Hamiltonian-connected for all `k ≥ 2` via Part 1 (intra-gadget pairs, Figs. 5–6)
and Part 2 (inter-gadget pairs by induction from Fig. 7 via Cases 1–3, `revision.tex:629-1839`).

## Main declarations
* `Papers.arxiv_2506_09667.isHamiltonianConnected_fGraph`: Lemma 4.

## Source correspondence
* Section 3, Lemma 4 and Figures 5–7 (`revision.tex:629-1839`): `isHamiltonianConnected_fGraph`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2506_09667
open Finset Function SimpleGraph

/-! ### 1. Reusable List-Chain, Segment, Walk, and Edge-Splicing Infrastructure -/

private def consecPairs {α : Type*} : List α → List (Sym2 α)
  | [] | [_] => []
  | a :: b :: rest => s(a, b) :: consecPairs (b :: rest)
private def IsEdgeChain {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsEdgeChain G (b :: rest)
private instance instDecidableIsEdgeChain {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred (IsEdgeChain G)
  | [] | [_] => isTrue trivial
  | _ :: b :: rest => @instDecidableAnd _ _ _ (instDecidableIsEdgeChain G (b :: rest))
private lemma mem_of_mem_consecPairs {α : Type*} :
    ∀ {L : List α} {u v : α}, s(u, v) ∈ consecPairs L → u ∈ L ∧ v ∈ L
  | [], _, _, h | [_], _, _, h => by simp [consecPairs] at h
  | a :: _ :: _, _, _, h => (List.mem_cons.mp h).elim
      (fun heq ↦ by rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      fun hr ↦ ⟨List.mem_cons_of_mem a (mem_of_mem_consecPairs hr).1,
        List.mem_cons_of_mem a (mem_of_mem_consecPairs hr).2⟩
private lemma consecPairs_append_cons {α : Type*} : ∀ (l₁ : List α) (a b : α) (l₂ : List α),
    consecPairs (l₁ ++ a :: b :: l₂) = consecPairs (l₁ ++ [a]) ++ s(a, b) :: consecPairs (b :: l₂)
  | [], _, _, _ | [_], _, _, _ => rfl
  | x :: y :: xs, a, b, l₂ => congrArg (s(x, y) :: ·) (consecPairs_append_cons (y :: xs) a b l₂)
private lemma exists_append_singleton_of_getLast? {α : Type*} :
    ∀ {L : List α} {a : α}, L.getLast? = some a → ∃ l₁ : List α, L = l₁ ++ [a]
  | [], _, h => by simp at h
  | [_], _, h => ⟨[], by simp only [List.getLast?_singleton, Option.some.injEq] at h; rw [h]; rfl⟩
  | x :: y :: rest, _, h => by
    obtain ⟨l₁, hl₁⟩ := exists_append_singleton_of_getLast? (by rwa [List.getLast?_cons_cons] at h)
    exact ⟨x :: l₁, by simp [hl₁]⟩
private lemma exists_cons_of_head? {α : Type*} : ∀ {L : List α} {b : α},
    L.head? = some b → ∃ l₂ : List α, L = b :: l₂
  | [], _, h => by simp at h
  | _ :: rest, _, h => ⟨rest, by simp only [List.head?_cons, Option.some.injEq] at h; rw [h]⟩
private lemma consecPairs_append_of_last_head {α : Type*} {L₁ L₂ : List α} {a b : α}
    (h₁ : L₁.getLast? = some a) (h₂ : L₂.head? = some b) :
    consecPairs (L₁ ++ L₂) = consecPairs L₁ ++ s(a, b) :: consecPairs L₂ := by
  obtain ⟨l₁, rfl⟩ := exists_append_singleton_of_getLast? h₁
  obtain ⟨l₂, rfl⟩ := exists_cons_of_head? h₂
  simpa only [List.append_assoc, List.singleton_append] using consecPairs_append_cons l₁ a b l₂
private lemma mem_consecPairs_reverse {α : Type*} : ∀ {L : List α} {e : Sym2 α},
    e ∈ consecPairs L.reverse ↔ e ∈ consecPairs L
  | [], _ | [_], _ => by simp [consecPairs]
  | a :: b :: rest, _ => by
    rw [List.reverse_cons, consecPairs_append_of_last_head (a := b) (b := a) (by simp) rfl]
    simp only [consecPairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rw [mem_consecPairs_reverse (L := b :: rest), Sym2.eq_swap (a := b) (b := a)]; tauto
private lemma consecPairs_map {α β : Type*} (f : α → β) : ∀ L : List α,
    consecPairs (L.map f) = (consecPairs L).map (Sym2.map f)
  | [] | [_] => rfl
  | x :: y :: rest => congrArg (s(f x, f y) :: ·) (consecPairs_map f (y :: rest))
private lemma isEdgeChain_iff_consecPairs {V : Type*} {G : SimpleGraph V} : ∀ {L : List V},
    IsEdgeChain G L ↔ ∀ e ∈ consecPairs L, e ∈ G.edgeSet
  | [] | [_] => by simp [IsEdgeChain, consecPairs]
  | _ :: b :: rest => by
    simp only [IsEdgeChain, consecPairs, List.mem_cons, forall_eq_or_imp, mem_edgeSet]
    rw [isEdgeChain_iff_consecPairs (L := b :: rest)]
private lemma IsEdgeChain.reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (h : IsEdgeChain G L) : IsEdgeChain G L.reverse :=
  isEdgeChain_iff_consecPairs.mpr fun e he ↦ isEdgeChain_iff_consecPairs.mp h e
    (mem_consecPairs_reverse.mp he)
private lemma IsEdgeChain.append {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List V} {a b : V}
    (h₁ : IsEdgeChain G L₁) (h₂ : IsEdgeChain G L₂)
    (hlast : L₁.getLast? = some a) (hhead : L₂.head? = some b) (hadj : G.Adj a b) :
    IsEdgeChain G (L₁ ++ L₂) := by
  rw [isEdgeChain_iff_consecPairs] at h₁ h₂ ⊢; rw [consecPairs_append_of_last_head hlast hhead]
  intro e he; simp only [List.mem_append, List.mem_cons] at he
  exact he.elim (h₁ e) fun h ↦ h.elim (fun hr ↦ hr ▸ by simpa using hadj) (h₂ e)

/-- Duplicate-free simple-path segment in `G` from `u` to `w`. -/
private def Seg {V : Type*} (G : SimpleGraph V) (u w : V) (L : List V) : Prop :=
  L.head? = some u ∧ L.getLast? = some w ∧ IsEdgeChain G L ∧ L.Nodup
private lemma Seg.ne_nil {V : Type*} {G : SimpleGraph V} {u w : V} {L : List V}
    (h : Seg G u w L) : L ≠ [] := fun hnil ↦ by have := h.1; simp [hnil] at this
private lemma Seg.reverse {V : Type*} {G : SimpleGraph V} {u w : V} {L : List V} (h : Seg G u w L) :
    Seg G w u L.reverse :=
  ⟨by rw [List.head?_reverse]; exact h.2.1, by rw [List.getLast?_reverse]; exact h.1,
    h.2.2.1.reverse, List.nodup_reverse.mpr h.2.2.2⟩
private lemma Seg.append {V : Type*} {G : SimpleGraph V} {u v x w : V} {L₁ L₂ : List V}
    (h₁ : Seg G u v L₁) (h₂ : Seg G x w L₂) (hadj : G.Adj v x)
    (hdisj : ∀ z ∈ L₁, z ∉ L₂) : Seg G u w (L₁ ++ L₂) :=
  ⟨by rw [List.head?_append_of_ne_nil _ h₁.ne_nil]; exact h₁.1,
   by rw [List.getLast?_append_of_ne_nil _ h₂.ne_nil]; exact h₂.2.1,
   h₁.2.2.1.append h₂.2.2.1 h₁.2.1 h₂.1 hadj,
   List.nodup_append.mpr ⟨h₁.2.2.2, h₂.2.2.2, fun z₁ hz₁ _ hz₂ heq ↦ hdisj z₁ hz₁ (heq ▸ hz₂)⟩⟩
private def walkOfEdgeChain {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (l : List V), IsEdgeChain G (a :: l) →
      G.Walk a ((a :: l).getLast (List.cons_ne_nil a l))
  | _, [], _ => Walk.nil
  | _, b :: rest, h => (Walk.cons h.1 (walkOfEdgeChain b rest h.2)).copy rfl
      (List.getLast_cons (List.cons_ne_nil b rest)).symm
private lemma support_walkOfEdgeChain {V : Type*} {G : SimpleGraph V} :
    ∀ {a : V} (l : List V) (h : IsEdgeChain G (a :: l)),
      (walkOfEdgeChain a l h).support = a :: l
  | _, [], _ => rfl
  | _, _ :: _, h => by
    simp only [walkOfEdgeChain, Walk.support_copy, Walk.support_cons, support_walkOfEdgeChain _ h.2]
private lemma Seg.toWalk {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {u w : V} {L : List V} (h : Seg G u w L) (hlen : L.length = Fintype.card V) :
    ∃ p : G.Walk u w, p.IsHamiltonian := by
  obtain ⟨tail, rfl⟩ := exists_cons_of_head? h.1
  have hlast : (u :: tail).getLast (List.cons_ne_nil u tail) = w := by
    have := h.2.1
    rwa [List.getLast?_eq_some_getLast (List.cons_ne_nil u tail), Option.some.injEq] at this
  let p : G.Walk u w := (walkOfEdgeChain u tail h.2.2.1).copy rfl hlast
  have hsupp : p.support = u :: tail :=
    (Walk.support_copy _ _ _).trans (support_walkOfEdgeChain tail h.2.2.1)
  refine ⟨p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨by rw [Walk.isPath_def, hsupp]; exact h.2.2.2, ?_⟩⟩
  have h1 := p.length_support; rw [hsupp] at h1; omega
private lemma isEdgeChain_support {V : Type*} {G : SimpleGraph V} : ∀ {u w : V} (p : G.Walk u w),
    IsEdgeChain G p.support
  | _, _, Walk.nil => trivial
  | _, _, Walk.cons hadj q => by have ih := isEdgeChain_support q; cases q <;> exact ⟨hadj, ih⟩
private lemma getLast?_support {V : Type*} {G : SimpleGraph V} : ∀ {u w : V} (p : G.Walk u w),
    p.support.getLast? = some w
  | _, _, Walk.nil => rfl
  | _, _, .cons _ q => (List.getLast?_cons_of_ne_nil q.support_ne_nil).trans (getLast?_support q)
private lemma seg_of_isHamiltonian {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {u w : V} {p : G.Walk u w} (hp : p.IsHamiltonian) :
    Seg G u w p.support ∧ p.support.length = Fintype.card V :=
  ⟨⟨by cases p <;> rfl, getLast?_support p, isEdgeChain_support p, hp.isPath.support_nodup⟩,
    hp.length_support⟩
private lemma exists_prev_next_of_internal {α : Type*} :
    ∀ {L : List α} {x : α}, x ∈ L → L.head? ≠ some x → L.getLast? ≠ some x →
      ∃ l₁ prev next l₂, L = l₁ ++ prev :: x :: next :: l₂
  | [], _, hx, _, _ => by simp at hx
  | [_], _, hx, hhead, _ => (hhead (by simp at hx; simp [hx])).elim
  | a :: b :: rest, x, hx, hhead, hlast => by
    have hx_rest := (List.mem_cons.mp hx).resolve_left (fun h ↦ hhead (by simp [h]))
    by_cases hxb : x = b
    · subst hxb; rcases rest with _ | ⟨c, rest'⟩
      exacts [(hlast rfl).elim, ⟨[], a, c, rest', rfl⟩]
    · obtain ⟨l₁, prev, next, l₂, heq⟩ := exists_prev_next_of_internal hx_rest
        (by simp [Ne.symm hxb]) (by simpa using hlast)
      exact ⟨a :: l₁, prev, next, l₂, by simp [heq]⟩
private lemma internal_neighbors_of_seg {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u w x : V} {L : List V}
    (h : Seg G u w L) (hlen : L.length = Fintype.card V) (hxu : x ≠ u) (hxw : x ≠ w) :
    ∃ prev next : V, prev ≠ next ∧ G.Adj x prev ∧ G.Adj x next ∧
      s(x, prev) ∈ consecPairs L ∧ s(x, next) ∈ consecPairs L := by
  classical
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card L.toFinset
    (by rw [List.toFinset_card_of_nodup h.2.2.2, hlen])
  obtain ⟨l₁, prev, next, l₂, rfl⟩ := exists_prev_next_of_internal
    (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x))
    (by rw [h.1]; simp [Ne.symm hxu]) (by rw [h.2.1]; simp [Ne.symm hxw])
  have hnd_r := (List.nodup_cons.mp (List.nodup_append.mp h.2.2.2).2.1).1
  have hp_ne_n : prev ≠ next := fun heq ↦ hnd_r (List.mem_cons_of_mem x (heq ▸ List.mem_cons_self))
  have hmem1 : s(x, prev) ∈ consecPairs (l₁ ++ prev :: x :: next :: l₂) := by
    rw [Sym2.eq_swap, consecPairs_append_cons l₁ prev x (next :: l₂)]
    exact List.mem_append_right _ List.mem_cons_self
  have hmem2 : s(x, next) ∈ consecPairs (l₁ ++ prev :: x :: next :: l₂) := by
    rw [show l₁ ++ prev :: x :: next :: l₂ = (l₁ ++ [prev]) ++ x :: next :: l₂ by simp,
      consecPairs_append_cons (l₁ ++ [prev]) x next l₂]
    exact List.mem_append_right _ List.mem_cons_self
  have hedges := isEdgeChain_iff_consecPairs.mp h.2.2.1
  exact ⟨prev, next, hp_ne_n, by simpa using hedges _ hmem1, by simpa using hedges _ hmem2,
    hmem1, hmem2⟩
private lemma eq_append_of_mem_consecPairs {α : Type*} : ∀ {M : List α} {x y : α},
    s(x, y) ∈ consecPairs M →
      ∃ m₁ a b m₂, M = m₁ ++ a :: b :: m₂ ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))
  | [], _, _, h | [_], _, _, h => by simp [consecPairs] at h
  | u :: v :: rest, _, _, h => (List.mem_cons.mp h).elim
      (fun heq ↦ ⟨[], u, v, rest, rfl, Sym2.eq_iff.mp heq.symm⟩)
      fun hr ↦ let ⟨m₁, a, b, m₂, hm, hp⟩ := eq_append_of_mem_consecPairs hr
        ⟨u :: m₁, a, b, m₂, by simp [hm], hp⟩
private lemma splice_directed {V : Type*} {G : SimpleGraph V}
    {m₁ m₂ ins : List V} {a b ha hb : V}
    (hnodupM : (m₁ ++ a :: b :: m₂).Nodup) (hseg : Seg G ha hb ins)
    (hdisj : ∀ z ∈ ins, z ∉ m₁ ++ a :: b :: m₂) (hadj_a : G.Adj a ha) (hadj_b : G.Adj hb b) :
    let M := m₁ ++ a :: b :: m₂; let M' := (m₁ ++ [a]) ++ ins ++ (b :: m₂)
    M'.head? = M.head? ∧ M'.getLast? = M.getLast? ∧ M'.Nodup ∧
      M'.length = M.length + ins.length ∧ (∀ z, z ∈ M' ↔ z ∈ M ∨ z ∈ ins) ∧
      (∀ e ∈ consecPairs M', e ∈ G.edgeSet ∨ (e ∈ consecPairs M ∧ e ≠ s(a, b))) ∧
      (∀ e ∈ consecPairs M, e ≠ s(a, b) → e ∈ consecPairs M') := by
  intro M M'; have hM_split : m₁ ++ a :: b :: m₂ = (m₁ ++ [a]) ++ (b :: m₂) := by simp
  have hnd := List.nodup_append.mp (show ((m₁ ++ [a]) ++ (b :: m₂)).Nodup by simpa using hnodupM)
  have hnot_l : s(a, b) ∉ consecPairs (m₁ ++ [a]) := fun hm ↦
    hnd.2.2 b (mem_of_mem_consecPairs hm).2 b List.mem_cons_self rfl
  have hnot_r : s(a, b) ∉ consecPairs (b :: m₂) := fun hm ↦
    hnd.2.2 a (by simp) a (mem_of_mem_consecPairs hm).1 rfl
  have hcp_M := consecPairs_append_cons m₁ a b m₂
  have hlast_mid : ((m₁ ++ [a]) ++ ins).getLast? = some hb :=
    (List.getLast?_append_of_ne_nil _ hseg.ne_nil).trans hseg.2.1
  have hcp_M' : consecPairs M' = (consecPairs (m₁ ++ [a]) ++ s(a, ha) :: consecPairs ins) ++
      s(hb, b) :: consecPairs (b :: m₂) := by
    dsimp only [M']; rw [consecPairs_append_of_last_head hlast_mid rfl,
      consecPairs_append_of_last_head (a := a) (by simp) hseg.1]
  have hch := isEdgeChain_iff_consecPairs.mp hseg.2.2.1
  refine ⟨by cases m₁ <;> simp [M, M'], ?_, ?_, by simp [M, M']; omega,
    fun z ↦ by simp [M, M']; tauto, ?_, ?_⟩
  · dsimp only [M, M']; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b m₂),
      hM_split, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b m₂)]
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd.1, hseg.2.2.2,
      fun z₁ hz₁ _ hz₂ heq ↦ hdisj z₁ (heq ▸ hz₂) (hM_split ▸ List.mem_append_left _ hz₁)⟩,
      hnd.2.1, fun z₁ hz₁ _ hz₂ heq ↦ ?_⟩
    subst heq; exact (List.mem_append.mp hz₁).elim (fun hzL ↦ hnd.2.2 z₁ hzL z₁ hz₂ rfl)
      (fun hzI ↦ hdisj z₁ hzI (hM_split ▸ List.mem_append_right _ hz₂))
  · intro e he; rw [hcp_M'] at he; simp only [List.mem_append, List.mem_cons] at he
    rcases he with (heL | rfl | heI) | rfl | heR
    · exact .inr ⟨by rw [hcp_M]; exact List.mem_append_left _ heL, fun h ↦ hnot_l (h ▸ heL)⟩
    · exact .inl (by simpa using hadj_a)
    · exact .inl (hch e heI)
    · exact .inl (by simpa using hadj_b)
    · exact .inr ⟨by rw [hcp_M]; exact List.mem_append_right _ (List.mem_cons_of_mem _ heR),
        fun h ↦ hnot_r (h ▸ heR)⟩
  · intro e he hne; rw [hcp_M] at he; rw [hcp_M']; simp only [List.mem_append, List.mem_cons] at *
    exact he.elim (.inl ∘ .inl) fun h ↦ h.elim (fun h' ↦ (hne h').elim) (.inr ∘ .inr)
private lemma splice_consecPair {V : Type*} {G : SimpleGraph V}
    {M mid : List V} {x y hMid lMid : V}
    (hmem : s(x, y) ∈ consecPairs M) (hnodupM : M.Nodup) (hseg : Seg G hMid lMid mid)
    (hdisj : ∀ z ∈ mid, z ∉ M) (hadj_x : G.Adj x hMid) (hadj_y : G.Adj lMid y) :
    ∃ M' : List V, M'.head? = M.head? ∧ M'.getLast? = M.getLast? ∧ M'.Nodup ∧
      M'.length = M.length + mid.length ∧ (∀ z, z ∈ M' ↔ z ∈ M ∨ z ∈ mid) ∧
      (∀ e ∈ consecPairs M', e ∈ G.edgeSet ∨ (e ∈ consecPairs M ∧ e ≠ s(x, y))) ∧
      (∀ e ∈ consecPairs M, e ≠ s(x, y) → e ∈ consecPairs M') := by
  obtain ⟨m₁, a, b, m₂, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := eq_append_of_mem_consecPairs hmem
  · exact ⟨_, splice_directed hnodupM hseg hdisj hadj_x hadj_y⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := splice_directed hnodupM hseg.reverse
      (fun z hz ↦ hdisj z (List.mem_reverse.mp hz)) hadj_y.symm hadj_x.symm
    exact ⟨_, h1, h2, h3, by simpa using h4, fun z ↦ by simpa using h5 z,
      by simpa only [Sym2.eq_swap (a := b) (b := a)] using h6,
      by simpa only [Sym2.eq_swap (a := b) (b := a)] using h7⟩

/-! ### 2. Symmetry Reductions and Gadget Link Helpers on `FGraph k` -/

private lemma exists_isHamiltonian_symm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u w : V} (h : ∃ p : G.Walk u w, p.IsHamiltonian) : ∃ p : G.Walk w u, p.IsHamiltonian := by
  obtain ⟨p, hp⟩ := h; rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support] at hp
  exact ⟨p.reverse, Walk.isHamiltonian_iff_isPath_and_forall_mem_support.mpr
    ⟨hp.1.reverse, fun x ↦ by simpa using hp.2 x⟩⟩
private lemma exists_isHamiltonian_map_eq {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u w : V} {u' w' : W}
    (hu : e u = u') (hw : e w = w') (h : ∃ p : G.Walk u w, p.IsHamiltonian) :
    ∃ p : H.Walk u' w', p.IsHamiltonian := by
  subst hu; subst hw; obtain ⟨p, hp⟩ := h
  exact ⟨p.map e.toHom, (Walk.isHamiltonian_map e.bijective).mpr hp⟩
private def fShiftIterIso (k : ℕ) : ℕ → (FGraph k ≃g FGraph k)
  | 0 => SimpleGraph.Iso.refl
  | r + 1 => (fShiftIterIso k r).trans (fShiftIso k)
private lemma fShiftIterIso_apply (k r : ℕ) (i : Fin k) (j : Fin 6) :
    (fShiftIterIso k r (i, j)).1.val = (i.val + r) % k ∧ (fShiftIterIso k r (i, j)).2 = j := by
  induction r with
  | zero => exact ⟨(Nat.mod_eq_of_lt i.isLt).symm, rfl⟩
  | succ r ih =>
    let x := fShiftIterIso k r (i, j)
    have hx : fShiftIterIso k (r + 1) (i, j) = fShiftIso k (x.1, x.2) := rfl
    rw [hx, fShiftIso_apply]; exact ⟨by rw [val_fNext, ih.1, Nat.mod_add_mod, Nat.add_assoc], ih.2⟩
private lemma fShiftIterIso_zero_left {k : ℕ} (hk : 0 < k) (i : Fin k) (j : Fin 6) :
    fShiftIterIso k i.val (⟨0, hk⟩, j) = (i, j) := by
  obtain ⟨h1, h2⟩ := fShiftIterIso_apply k i.val ⟨0, hk⟩ j
  exact Prod.ext (Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt] using h1)) h2
private lemma fShiftIterIso_fst_injective (k r : ℕ) {i₁ i₂ : Fin k} {q₁ q₂ : Fin 6}
    (h : (fShiftIterIso k r (i₁, q₁)).1 = (fShiftIterIso k r (i₂, q₂)).1) : i₁ = i₂ := by
  have heq : fShiftIterIso k r (i₁, 0) = fShiftIterIso k r (i₂, 0) := Prod.ext (Fin.ext <| by
    rw [(fShiftIterIso_apply k r i₁ 0).1, ← (fShiftIterIso_apply k r i₁ q₁).1,
      congrArg Fin.val h, (fShiftIterIso_apply k r i₂ q₂).1, ← (fShiftIterIso_apply k r i₂ 0).1])
    (by rw [(fShiftIterIso_apply k r i₁ 0).2, (fShiftIterIso_apply k r i₂ 0).2])
  exact (Prod.mk.inj ((fShiftIterIso k r).injective (a₁ := (i₁, 0)) (a₂ := (i₂, 0)) heq)).1
private lemma isEdgeChain_copyMap (k : ℕ) (c : Fin k) :
    ∀ {l : List (Fin 6)}, IsEdgeChain gadgetGA l → IsEdgeChain (FGraph k) (l.map fun q ↦ (c, q))
  | [], _ | [_], _ => trivial
  | _ :: _ :: _, ⟨hab, hr⟩ => ⟨(fGraph_adj k _ _).mpr (.inl ⟨rfl, hab⟩), isEdgeChain_copyMap k c hr⟩
private lemma seg_copyMap (k : ℕ) (c : Fin k) (l : List (Fin 6)) (a b : Fin 6)
    (ha : l.head? = some a := by rfl) (hb : l.getLast? = some b := by rfl)
    (hc : IsEdgeChain gadgetGA l := by decide) (hnd : l.Nodup := by decide) :
    Seg (FGraph k) (c, a) (c, b) (l.map fun q ↦ (c, q)) :=
  ⟨by rw [List.head?_map, ha]; rfl, by rw [List.getLast?_map, hb]; rfl,
   isEdgeChain_copyMap k c hc, hnd.map (fun _ _ h ↦ (Prod.mk.inj h).2)⟩
private lemma copyMap_disjoint_of_ne {k : ℕ} {M : List (Fin k × Fin 6)} {c : Fin k}
    (hM : ∀ z ∈ M, z.1 ≠ c) (l : List (Fin 6)) : ∀ z ∈ l.map (fun q ↦ (c, q)), z ∉ M := by
  rintro _ hz hzm; rw [List.mem_map] at hz; obtain ⟨_, _, rfl⟩ := hz; exact hM _ hzm rfl
private lemma fin6_list_disjoint {l₁ l₂ : List (Fin 6)}
    (hd : ∀ q : Fin 6, ¬ (q ∈ l₁ ∧ q ∈ l₂)) {q : Fin 6} (h₁ : q ∈ l₁) (h₂ : q ∈ l₂) : False :=
  hd q ⟨h₁, h₂⟩
private lemma copyMap_disjoint_fin6 (k : ℕ) (c : Fin k) {l₁ l₂ : List (Fin 6)}
    (hd : ∀ q : Fin 6, ¬ (q ∈ l₁ ∧ q ∈ l₂)) :
    ∀ z ∈ l₁.map (fun q ↦ (c, q)), z ∉ l₂.map (fun q ↦ (c, q)) := by
  rintro _ hz₁ hz₂; rw [List.mem_map] at hz₁ hz₂; obtain ⟨q₁, hq₁, heq₁⟩ := hz₁
  obtain ⟨_, hq₂, heq₂⟩ := hz₂; exact hd q₁ ⟨hq₁, (Prod.mk.inj (heq₁.trans heq₂.symm)).2 ▸ hq₂⟩
private lemma fNext_of_lt {k r : ℕ} (hr : r + 1 < k) : fNext k ⟨r, by omega⟩ = ⟨r + 1, hr⟩ :=
  Fin.ext (by rw [val_fNext]; exact Nat.mod_eq_of_lt hr)
private lemma fNext_last (m : ℕ) : fNext (m + 1) ⟨m, lt_add_one m⟩ = ⟨0, Nat.zero_lt_succ m⟩ :=
  Fin.ext (by rw [val_fNext]; simp)
private lemma fGraph_adj_inter_top (k : ℕ) (i : Fin k) : (FGraph k).Adj (i, 2) (fNext k i, 0) :=
  (fGraph_adj k _ _).mpr (.inr (.inl ((fInterDir_iff k _ _).mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)))
private lemma fGraph_adj_inter_bot (k : ℕ) (i : Fin k) : (FGraph k).Adj (i, 5) (fNext k i, 3) :=
  (fGraph_adj k _ _).mpr (.inr (.inl ((fInterDir_iff k _ _).mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩)))
private lemma fGraph_adj_step_top {k r : ℕ} (hr : r + 1 < k) :
    (FGraph k).Adj (⟨r, by omega⟩, 2) (⟨r + 1, hr⟩, 0) := by
  simpa only [fNext_of_lt hr] using fGraph_adj_inter_top k ⟨r, by omega⟩
private lemma fGraph_adj_step_bot {k r : ℕ} (hr : r + 1 < k) :
    (FGraph k).Adj (⟨r, by omega⟩, 5) (⟨r + 1, hr⟩, 3) := by
  simpa only [fNext_of_lt hr] using fGraph_adj_inter_bot k ⟨r, by omega⟩
private lemma fGraph_adj_wrap_top (m : ℕ) :
    (FGraph (m + 1)).Adj (⟨m, lt_add_one m⟩, 2) (⟨0, Nat.zero_lt_succ m⟩, 0) := by
  simpa only [fNext_last m] using fGraph_adj_inter_top (m + 1) ⟨m, lt_add_one m⟩
private lemma fGraph_adj_wrap_bot (m : ℕ) :
    (FGraph (m + 1)).Adj (⟨m, lt_add_one m⟩, 5) (⟨0, Nat.zero_lt_succ m⟩, 3) := by
  simpa only [fNext_last m] using fGraph_adj_inter_bot (m + 1) ⟨m, lt_add_one m⟩

/-! ### 3. Part 1: Intra-Gadget Pairs (`revision.tex:637`, Figures 5 and 6) -/

private def copyRangeChain (m : ℕ) (blk : List (Fin 6)) :
    ∀ (n : ℕ), n ≤ m → List (Fin (m + 2) × Fin 6)
  | 0, _ => blk.map fun q ↦ (⟨1, by omega⟩, q)
  | n + 1, _ => copyRangeChain m blk n (by omega) ++ blk.map fun q ↦ (⟨n + 2, by omega⟩, q)
private lemma copyRangeChain_spec (m : ℕ) (blk : List (Fin 6)) (hq lq : Fin 6)
    (hlink : ∀ i : Fin (m + 2), (FGraph (m + 2)).Adj (i, lq) (fNext (m + 2) i, hq))
    (n : ℕ) (hn : n ≤ m)
    (hhead : blk.head? = some hq := by rfl) (hlast : blk.getLast? = some lq := by rfl)
    (hchain : IsEdgeChain gadgetGA blk := by decide) (hnodup : blk.Nodup := by decide) :
    Seg (FGraph (m + 2)) (⟨1, by omega⟩, hq) (⟨n + 1, by omega⟩, lq) (copyRangeChain m blk n hn) ∧
      (copyRangeChain m blk n hn).length = (n + 1) * blk.length ∧
      (∀ x, x ∈ copyRangeChain m blk n hn ↔ 1 ≤ x.1.val ∧ x.1.val ≤ n + 1 ∧ x.2 ∈ blk) := by
  induction n with
  | zero =>
    refine ⟨seg_copyMap _ _ blk hq lq hhead hlast hchain hnodup, by simp [copyRangeChain], ?_⟩
    rintro ⟨i, q⟩; simp only [copyRangeChain, List.mem_map, Prod.mk.injEq, Fin.ext_iff]
    exact ⟨fun ⟨a, ha, _, hq_eq⟩ ↦ ⟨by omega, by omega, Fin.ext hq_eq.symm ▸ ha⟩,
      fun ⟨_, _, hq_in⟩ ↦ ⟨q, hq_in, by omega, rfl⟩⟩
  | succ n ih =>
    obtain ⟨ihSeg, ihLen, ihMem⟩ := ih (by omega)
    have hadj_step : (FGraph (m + 2)).Adj (⟨n + 1, by omega⟩, lq) (⟨n + 2, by omega⟩, hq) := by
      simpa only [fNext_of_lt (by omega : n + 2 < m + 2)] using hlink ⟨n + 1, by omega⟩
    have hdisj : ∀ z ∈ copyRangeChain m blk n (by omega),
        z ∉ blk.map (fun q ↦ ((⟨n + 2, by omega⟩ : Fin (m + 2)), q)) := by
      intro z hz1 hz2; rw [List.mem_map] at hz2; obtain ⟨_, _, rfl⟩ := hz2
      have h1 := (ihMem _).mp hz1; dsimp only at h1; omega
    refine ⟨ihSeg.append (seg_copyMap _ _ blk hq lq hhead hlast hchain hnodup) hadj_step hdisj, by
      change (copyRangeChain m blk n (by omega) ++ _).length = _
      rw [List.length_append, ihLen]; simp [Nat.add_mul], ?_⟩
    rintro ⟨i, q⟩; change (i, q) ∈ copyRangeChain m blk n (by omega) ++ _ ↔ _
    rw [List.mem_append, ihMem]; simp only [List.mem_map, Prod.mk.injEq, Fin.ext_iff]
    refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦
      if hle : i.val ≤ n + 1 then .inl ⟨h1, hle, h3⟩ else .inr ⟨q, h3, by omega, rfl⟩⟩
    rintro (⟨h1, _, h3⟩ | ⟨a, ha, _, hq_eq⟩)
    · exact ⟨h1, by omega, h3⟩
    · exact ⟨by omega, by omega, Fin.ext hq_eq.symm ▸ ha⟩

/-- Unified constructor for the seven Figure 5 templates using the Figure 6a chain `[0,1,3,4,5,2]`
across copies `1 .. m + 1`. -/
private lemma exists_isHamiltonian_via_topChain (m : ℕ) (pre suf : List (Fin 6)) (a b : Fin 6)
    (hpreHead : pre.head? = some a := by rfl) (hpreLast : pre.getLast? = some 2 := by rfl)
    (hsufHead : suf.head? = some 0 := by rfl) (hsufLast : suf.getLast? = some b := by rfl)
    (hpreChain : IsEdgeChain gadgetGA pre := by decide)
    (hsufChain : IsEdgeChain gadgetGA suf := by decide)
    (hnodup0 : (pre ++ suf).Nodup := by decide) (hlen0 : (pre ++ suf).length = 6 := by rfl) :
    ∃ p : (FGraph (m + 2)).Walk (0, a) (0, b), p.IsHamiltonian := by
  obtain ⟨cSeg, cLen, cMem⟩ :=
    copyRangeChain_spec m [0, 1, 3, 4, 5, 2] 0 2 (fGraph_adj_inter_top (m + 2)) m le_rfl
  have hc_lt : ∀ z ∈ copyRangeChain m [0, 1, 3, 4, 5, 2] m le_rfl, z.1 ≠ 0 :=
    fun z hz h0 ↦ Nat.not_succ_le_zero 0 (h0 ▸ (cMem z).mp hz).1
  have hnd_ps := List.nodup_append.mp hnodup0
  have s01 := (seg_copyMap (m + 2) 0 pre a 2 hpreHead hpreLast hpreChain hnd_ps.1).append
    cSeg (fGraph_adj_step_top (by omega : 1 < m + 2)) (copyMap_disjoint_of_ne hc_lt pre)
  have s012 := s01.append (seg_copyMap (m + 2) 0 suf 0 b hsufHead hsufLast hsufChain hnd_ps.2.1)
    (fGraph_adj_wrap_top (m + 1)) fun z hz hzs ↦ (List.mem_append.mp hz).elim
      (copyMap_disjoint_fin6 _ _ (fun q ⟨h₁, h₂⟩ ↦ hnd_ps.2.2 q h₁ q h₂ rfl) z · hzs)
      (copyMap_disjoint_of_ne hc_lt suf z hzs)
  refine s012.toWalk ?_; rw [List.length_append] at hlen0
  simp only [List.length_append, List.length_map, cLen, List.length_cons, List.length_nil,
    Fintype.card_prod, Fintype.card_fin]; omega

/-- Figure 5c + Figure 6b/6c and Figure 5g +
Figure 6b: two-strand intra-gadget Hamiltonian paths for `(0, 0) → (0, 3)` and `(0, 1) → (0, 4)`. -/
private lemma exists_isHamiltonian_intra_two_strand (m : ℕ) :
    (∃ p : (FGraph (m + 2)).Walk (0, 0) (0, 3), p.IsHamiltonian) ∧
      (∃ p : (FGraph (m + 2)).Walk (0, 1) (0, 4), p.IsHamiltonian) := by
  obtain ⟨tSeg, tLen, tMem⟩ :=
    copyRangeChain_spec m [0, 1, 2] 0 2 (fGraph_adj_inter_top (m + 2)) m le_rfl
  obtain ⟨bSeg, bLen, bMem⟩ :=
    copyRangeChain_spec m [3, 4, 5] 3 5 (fGraph_adj_inter_bot (m + 2)) m le_rfl
  have ht_lt : ∀ z ∈ copyRangeChain m [0, 1, 2] m le_rfl, z.1 ≠ 0 :=
    fun z hz h0 ↦ Nat.not_succ_le_zero 0 (h0 ▸ (tMem z).mp hz).1
  have htr_lt : ∀ z ∈ (copyRangeChain m [0, 1, 2] m le_rfl).reverse, z.1 ≠ 0 :=
    fun z hz ↦ ht_lt z (List.mem_reverse.mp hz)
  have hb_lt : ∀ z ∈ copyRangeChain m [3, 4, 5] m le_rfl, z.1 ≠ 0 :=
    fun z hz h0 ↦ Nat.not_succ_le_zero 0 (h0 ▸ (bMem z).mp hz).1
  have hbr_lt : ∀ z ∈ (copyRangeChain m [3, 4, 5] m le_rfl).reverse, z.1 ≠ 0 :=
    fun z hz ↦ hb_lt z (List.mem_reverse.mp hz)
  have hstepT := fGraph_adj_step_top (by omega : 1 < m + 2)
  have hstepB := fGraph_adj_step_bot (by omega : 1 < m + 2)
  refine ⟨?_, ?_⟩
  · have s01 := (seg_copyMap (m + 2) 0 [0, 1, 2] 0 2).append
      tSeg hstepT (copyMap_disjoint_of_ne ht_lt [0, 1, 2])
    have s012 := s01.append bSeg.reverse
      ((fGraph_adj (m + 2) _ _).mpr (.inl ⟨rfl, (by decide : gadgetGA.Adj 2 5)⟩))
      fun z hz hzb ↦ (List.mem_append.mp hz).elim (copyMap_disjoint_of_ne hbr_lt [0, 1, 2] z · hzb)
        (fun hzt ↦ fin6_list_disjoint (by decide) ((tMem z).mp hzt).2.2
          ((bMem z).mp (List.mem_reverse.mp hzb)).2.2)
    have sAll := s012.append (seg_copyMap (m + 2) 0 [5, 4, 3] 5 3) hstepB.symm fun z hz hz3 ↦
      (List.mem_append.mp hz).elim
        (fun hz01 ↦ (List.mem_append.mp hz01).elim
          (copyMap_disjoint_fin6 _ _ (by decide) z · hz3) (copyMap_disjoint_of_ne ht_lt _ z hz3))
        (copyMap_disjoint_of_ne hbr_lt [5, 4, 3] z hz3)
    refine sAll.toWalk ?_; simp only [List.length_append, List.length_reverse, List.length_map,
      tLen, bLen, List.length_cons, List.length_nil, Fintype.card_prod, Fintype.card_fin]; omega
  · have s01 := (seg_copyMap (m + 2) 0 [1, 0] 1 0).append
      tSeg.reverse (fGraph_adj_wrap_top (m + 1)).symm (copyMap_disjoint_of_ne htr_lt [1, 0])
    have s012 := s01.append (seg_copyMap (m + 2) 0 [2, 5] 2 5) hstepT.symm fun z hz hz2 ↦
      (List.mem_append.mp hz).elim (copyMap_disjoint_fin6 _ _ (by decide) z · hz2)
        (copyMap_disjoint_of_ne htr_lt [2, 5] z hz2)
    have s0123 := s012.append bSeg hstepB fun z hz hzb ↦ (List.mem_append.mp hz).elim
      (fun hz01 ↦ (List.mem_append.mp hz01).elim (copyMap_disjoint_of_ne hb_lt [1, 0] z · hzb)
        (fun hzt ↦ fin6_list_disjoint (by decide)
          ((tMem z).mp (List.mem_reverse.mp hzt)).2.2 ((bMem z).mp hzb).2.2))
      (copyMap_disjoint_of_ne hb_lt [2, 5] z · hzb)
    have sAll := s0123.append (seg_copyMap (m + 2) 0 [3, 4] 3 4)
      (fGraph_adj_wrap_bot (m + 1)) fun z hz hz4 ↦ (List.mem_append.mp hz).elim
        (fun hz012 ↦ (List.mem_append.mp hz012).elim
          (fun hz01 ↦ (List.mem_append.mp hz01).elim (copyMap_disjoint_fin6 _ _ (by decide) z · hz4)
            (copyMap_disjoint_of_ne htr_lt [3, 4] z hz4))
          (copyMap_disjoint_fin6 _ _ (by decide) z · hz4))
        (copyMap_disjoint_of_ne hb_lt [3, 4] z hz4)
    refine sAll.toWalk ?_; simp only [List.length_append, List.length_reverse, List.length_map,
      tLen, bLen, List.length_cons, List.length_nil, Fintype.card_prod, Fintype.card_fin]; omega

private lemma exists_isHamiltonian_intra_zero_lt (m : ℕ) {p q : Fin 6} (hpq : p < q) :
    ∃ w : (FGraph (m + 2)).Walk (0, p) (0, q), w.IsHamiltonian := by
  have h10 := exists_isHamiltonian_via_topChain m [1, 3, 4, 5, 2] [0] 1 0
  have h35 := exists_isHamiltonian_via_topChain m [3, 1, 2] [0, 4, 5] 3 5
  have h31 := exists_isHamiltonian_via_topChain m [3, 4, 5, 2] [0, 1] 3 1
  have h50 := exists_isHamiltonian_via_topChain m [5, 4, 3, 1, 2] [0] 5 0
  have h54 := exists_isHamiltonian_via_topChain m [5, 2] [0, 1, 3, 4] 5 4
  have h51 := exists_isHamiltonian_via_topChain m [5, 2] [0, 4, 3, 1] 5 1
  have h25 := exists_isHamiltonian_via_topChain m [2] [0, 1, 3, 4, 5] 2 5
  obtain ⟨h03, h14⟩ := exists_isHamiltonian_intra_two_strand m
  fin_cases p <;> fin_cases q <;> try exact absurd hpq (by decide)
  · exact exists_isHamiltonian_symm h10
  · exact exists_isHamiltonian_map_eq (fRowSwapIso (m + 2)) (by simp) (by simp) h35
  · exact h03
  · exact exists_isHamiltonian_map_eq (fRowSwapIso (m + 2)) (by simp) (by simp) h31
  · exact exists_isHamiltonian_symm h50
  · exact exists_isHamiltonian_symm
      (exists_isHamiltonian_map_eq (fRowSwapIso (m + 2)) (by simp) (by simp) h54)
  · exact exists_isHamiltonian_symm h31
  · exact h14
  · exact exists_isHamiltonian_symm h51
  · exact exists_isHamiltonian_map_eq (fRowSwapIso (m + 2)) (by simp) (by simp) h50
  · exact exists_isHamiltonian_map_eq (fRowSwapIso (m + 2)) (by simp) (by simp) h51
  · exact h25
  · exact exists_isHamiltonian_symm
      (exists_isHamiltonian_map_eq (fRowSwapIso (m + 2)) (by simp) (by simp) h10)
  · exact h35
  · exact exists_isHamiltonian_symm h54
private lemma exists_isHamiltonian_intra {k : ℕ} (hk : 2 ≤ k) (i : Fin k) {p q : Fin 6}
    (hpq : p ≠ q) : ∃ w : (FGraph k).Walk (i, p) (i, q), w.IsHamiltonian := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have h0 : ∃ w : (FGraph (m + 2)).Walk (0, p) (0, q), w.IsHamiltonian :=
    (lt_trichotomy p q).elim (exists_isHamiltonian_intra_zero_lt m) fun h ↦
      h.elim (fun heq ↦ (hpq heq).elim)
        (fun hgt ↦ exists_isHamiltonian_symm (exists_isHamiltonian_intra_zero_lt m hgt))
  exact exists_isHamiltonian_map_eq (fShiftIterIso (m + 2) i.val)
    (fShiftIterIso_zero_left (Nat.zero_lt_succ _) i p)
    (fShiftIterIso_zero_left (Nat.zero_lt_succ _) i q) h0

/-! ### 4. Part 2: Inter-Gadget Pairs by Induction on `k ≥ 2` (`revision.tex:1109-1839`) -/

/-- The 12 Hamiltonian paths in `FGraph 2` depicted in Figure 7 (`\label{fig:intergadget}`,
`revision.tex:1111-1818`). -/
private def f2Fig7Case : Fin 12 → List (Fin 2 × Fin 6)
  | 0  => [(0,0),(1,2),(1,1),(1,3),(0,5),(0,4),(0,3),(0,1),(0,2),(1,0),(1,4),(1,5)]
  | 1  => [(0,5),(1,3),(1,4),(1,5),(0,3),(0,4),(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
  | 2  => [(0,0),(0,1),(0,3),(0,4),(0,5),(0,2),(1,0),(1,4),(1,5),(1,2),(1,1),(1,3)]
  | 3  => [(0,0),(0,4),(0,5),(1,3),(1,4),(1,5),(0,3),(0,1),(0,2),(1,0),(1,1),(1,2)]
  | 4  => [(0,0),(1,2),(1,5),(1,4),(1,0),(0,2),(0,1),(0,3),(0,4),(0,5),(1,3),(1,1)]
  | 5  => [(0,5),(0,4),(0,0),(1,2),(1,1),(1,3),(1,4),(1,0),(0,2),(0,1),(0,3),(1,5)]
  | 6  => [(0,0),(0,4),(0,5),(1,3),(1,1),(1,2),(1,5),(0,3),(0,1),(0,2),(1,0),(1,4)]
  | 7  => [(0,0),(0,4),(0,5),(0,2),(0,1),(0,3),(1,5),(1,2),(1,1),(1,3),(1,4),(1,0)]
  | 8  => [(0,4),(0,5),(0,2),(1,0),(1,4),(1,3),(1,1),(1,2),(0,0),(0,1),(0,3),(1,5)]
  | 9  => [(0,4),(0,3),(1,5),(1,4),(1,0),(1,1),(1,3),(0,5),(0,2),(0,1),(0,0),(1,2)]
  | 10 => [(0,4),(0,0),(0,1),(0,3),(1,5),(1,2),(1,1),(1,3),(0,5),(0,2),(1,0),(1,4)]
  | 11 => [(0,4),(0,3),(1,5),(1,2),(0,0),(0,1),(0,2),(0,5),(1,3),(1,4),(1,0),(1,1)]
private def f2SwapL (L : List (Fin 2 × Fin 6)) := L.map fun v ↦ (v.1, gaRowSwap v.2)
private def f2FlipL (L : List (Fin 2 × Fin 6)) := L.reverse.map fun v ↦ (fNext 2 v.1, v.2)
private def f2TopTable : Fin 3 → Fin 6 → List (Fin 2 × Fin 6)
  | 0, 0 => f2Fig7Case 7 | 0, 1 => f2Fig7Case 4 | 0, 2 => f2Fig7Case 3
  | 0, 3 => f2Fig7Case 2 | 0, 4 => f2Fig7Case 6 | 0, 5 => f2Fig7Case 0
  | 1, 0 => f2FlipL (f2Fig7Case 4) | 1, 1 => f2SwapL (f2Fig7Case 10)
  | 1, 2 => f2SwapL (f2Fig7Case 8) | 1, 3 => f2FlipL (f2SwapL (f2Fig7Case 6))
  | 1, 4 => f2FlipL (f2Fig7Case 11) | 1, 5 => f2SwapL (f2Fig7Case 9)
  | 2, 0 => f2FlipL (f2Fig7Case 3) | 2, 1 => f2FlipL (f2SwapL (f2Fig7Case 8))
  | 2, 2 => f2SwapL (f2Fig7Case 5) | 2, 3 => f2FlipL (f2SwapL (f2Fig7Case 0))
  | 2, 4 => f2FlipL (f2Fig7Case 9) | 2, 5 => f2SwapL (f2Fig7Case 1)
private def f2InterTable : Fin 6 → Fin 6 → List (Fin 2 × Fin 6)
  | 0, q => f2TopTable 0 q | 1, q => f2TopTable 1 q | 2, q => f2TopTable 2 q
  | 3, q => f2SwapL (f2TopTable 0 (gaRowSwap q))
  | 4, q => f2SwapL (f2TopTable 1 (gaRowSwap q))
  | 5, q => f2SwapL (f2TopTable 2 (gaRowSwap q))
private lemma f2InterTable_spec : ∀ p q : Fin 6,
    (f2InterTable p q).head? = some (0, p) ∧ (f2InterTable p q).getLast? = some (1, q) ∧
      (f2InterTable p q).length = 12 ∧ (f2InterTable p q).Nodup ∧
      IsEdgeChain (FGraph 2) (f2InterTable p q) := by decide
private lemma exists_isHamiltonian_inter_two {u w : Fin 2 × Fin 6} (huw : u.1 ≠ w.1) :
    ∃ p : (FGraph 2).Walk u w, p.IsHamiltonian := by
  rcases u with ⟨i, p⟩; rcases w with ⟨j, q⟩; fin_cases i <;> fin_cases j
  · exact (huw rfl).elim
  · obtain ⟨hH, hL, hLen, hNd, hCh⟩ := f2InterTable_spec p q
    exact Seg.toWalk ⟨hH, hL, hCh, hNd⟩ (by simpa [Fintype.card_prod, Fintype.card_fin] using hLen)
  · obtain ⟨hH, hL, hLen, hNd, hCh⟩ := f2InterTable_spec q p
    exact exists_isHamiltonian_symm
      (Seg.toWalk ⟨hH, hL, hCh, hNd⟩ (by simpa [Fintype.card_prod, Fintype.card_fin] using hLen))
  · exact (huw rfl).elim
private def fLift (k : ℕ) (x : Fin k × Fin 6) : Fin (k + 1) × Fin 6 :=
  (⟨x.1.val, Nat.lt_succ_of_lt x.1.isLt⟩, x.2)
private lemma fLift_injective (k : ℕ) : Function.Injective (fLift k) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Prod.ext (Fin.ext (congrArg (Fin.val (n := k + 1)) (Prod.mk.inj h).1)) (Prod.mk.inj h).2
private lemma fLift_adj_or_wrap {k : ℕ} (hk : 2 ≤ k) {a b : Fin k × Fin 6}
    (hadj : (FGraph k).Adj a b) :
    (FGraph (k + 1)).Adj (fLift k a) (fLift k b) ∨
      s(a, b) = s((⟨k - 1, by omega⟩, 2), (⟨0, by omega⟩, 0)) ∨
      s(a, b) = s((⟨k - 1, by omega⟩, 5), (⟨0, by omega⟩, 3)) := by
  have hdir : ∀ x y : Fin k × Fin 6, fInterDir k x y →
      fInterDir (k + 1) (fLift k x) (fLift k y) ∨
        (x = (⟨k - 1, by omega⟩, 2) ∧ y = (⟨0, by omega⟩, 0)) ∨
        (x = (⟨k - 1, by omega⟩, 5) ∧ y = (⟨0, by omega⟩, 3)) := by
    rintro ⟨i, p⟩ ⟨j, q⟩ hxy; rw [fInterDir_iff] at hxy; dsimp only at hxy
    by_cases hlast : i.val = k - 1
    · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext hlast
      have hj : j = ⟨0, by omega⟩ := Fin.ext <| by
        change j.val = 0; rw [hxy.1, val_fNext, hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
      exact hxy.2.elim (fun ⟨hp, hq⟩ ↦ .inr (.inl ⟨Prod.ext hi hp, Prod.ext hj hq⟩))
        (fun ⟨hp, hq⟩ ↦ .inr (.inr ⟨Prod.ext hi hp, Prod.ext hj hq⟩))
    · left; rw [fInterDir_iff]; refine ⟨Fin.ext ?_, hxy.2⟩
      have hval_j : j.val = i.val + 1 := by
        rw [hxy.1, val_fNext, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      simp only [fLift, val_fNext, hval_j]
      exact (Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val + 1 < k + 1)).symm
  rcases (fGraph_adj k a b).mp hadj with ⟨h1, h2⟩ | hd | hd
  · exact .inl ((fGraph_adj (k + 1) _ _).mpr (.inl ⟨by simp [fLift, h1], h2⟩))
  · exact (hdir a b hd).elim (fun hd' ↦ .inl ((fGraph_adj (k + 1) _ _).mpr (.inr (.inl hd'))))
      fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ .inr (.inl rfl)) (fun ⟨rfl, rfl⟩ ↦ .inr (.inr rfl))
  · exact (hdir b a hd).elim (fun hd' ↦ .inl ((fGraph_adj (k + 1) _ _).mpr (.inr (.inr hd'))))
      fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ .inr (.inl Sym2.eq_swap))
        (fun ⟨rfl, rfl⟩ ↦ .inr (.inr Sym2.eq_swap))
private lemma fGraph_adj_two_iff (k : ℕ) (i : Fin k) (v : Fin k × Fin 6) :
    (FGraph k).Adj (i, 2) v ↔ v = (i, 1) ∨ v = (i, 5) ∨ v = (fNext k i, 0) := by
  have hga : ∀ q : Fin 6, gadgetGA.Adj 2 q ↔ q = 1 ∨ q = 5 := by decide
  rcases v with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff]; dsimp only; rw [hga q]
  fin_cases q <;> simp [Prod.ext_iff] <;> tauto
private lemma fGraph_adj_five_iff (k : ℕ) (i : Fin k) (v : Fin k × Fin 6) :
    (FGraph k).Adj (i, 5) v ↔ v = (i, 2) ∨ v = (i, 4) ∨ v = (fNext k i, 3) := by
  have hga : ∀ q : Fin 6, gadgetGA.Adj 5 q ↔ q = 2 ∨ q = 4 := by decide
  rcases v with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff]; dsimp only; rw [hga q]
  fin_cases q <;> simp [Prod.ext_iff] <;> tauto

/-- Case 3 forced-edge lemma (`revision.tex:1834`): if an inter-gadget Hamiltonian path `L` in
`FGraph k` avoids both wrap-around edges, then `L` traverses `s((k-1, 2), (k-1, 5))`. -/
private lemma mem_consecPairs_rung_of_not_wrap {k : ℕ} (hk : 2 ≤ k)
    {u' w' : Fin k × Fin 6} (huw : u'.1 ≠ w'.1) {L : List (Fin k × Fin 6)}
    (hseg : Seg (FGraph k) u' w' L) (hlen : L.length = Fintype.card (Fin k × Fin 6))
    (hnoTop : s((⟨k - 1, by omega⟩, 2), (⟨0, by omega⟩, 0)) ∉ consecPairs L)
    (hnoBot : s((⟨k - 1, by omega⟩, 5), (⟨0, by omega⟩, 3)) ∉ consecPairs L) :
    s((⟨k - 1, by omega⟩, 2), (⟨k - 1, by omega⟩, 5)) ∈ consecPairs L := by
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let xTop : Fin k × Fin 6 := (iLast, 2); let xBot : Fin k × Fin 6 := (iLast, 5)
  have hfNext_last : fNext k iLast = ⟨0, by omega⟩ :=
    Fin.ext (by rw [val_fNext]; simp [iLast, Nat.sub_add_cancel (by omega : 1 ≤ k)])
  have hint : (xTop ≠ u' ∧ xTop ≠ w') ∨ (xBot ≠ u' ∧ xBot ≠ w') := by
    rcases ne_or_eq xTop u' with htu | rfl
    · rcases ne_or_eq xTop w' with htw | rfl
      · exact .inl ⟨htu, htw⟩
      · exact .inr ⟨fun h ↦ huw (by rw [← congrArg Prod.fst h]), by simp [xTop, xBot]⟩
    · exact .inr ⟨by simp [xTop, xBot], fun h ↦ huw (by rw [← congrArg Prod.fst h])⟩
  rcases hint with ⟨hxu, hxw⟩ | ⟨hxu, hxw⟩
  · obtain ⟨prev, next, hp_ne_n, hadj_p, hadj_n, hmem_p, hmem_n⟩ :=
      internal_neighbors_of_seg hseg hlen hxu hxw
    rw [fGraph_adj_two_iff, hfNext_last] at hadj_p hadj_n
    rcases hadj_p with rfl | rfl | rfl
    · exact hadj_n.elim (fun h ↦ (hp_ne_n h.symm).elim)
        fun h ↦ h.elim (fun h ↦ h ▸ hmem_n) (fun h ↦ (hnoTop (h ▸ hmem_n)).elim)
    · exact hmem_p
    · exact (hnoTop hmem_p).elim
  · obtain ⟨prev, next, hp_ne_n, hadj_p, hadj_n, hmem_p, hmem_n⟩ :=
      internal_neighbors_of_seg hseg hlen hxu hxw
    rw [fGraph_adj_five_iff, hfNext_last] at hadj_p hadj_n; rw [Sym2.eq_swap]
    rcases hadj_p with rfl | rfl | rfl
    · exact hmem_p
    · exact hadj_n.elim (fun h ↦ h ▸ hmem_n)
        fun h ↦ h.elim (fun h ↦ (hp_ne_n h.symm).elim) (fun h ↦ (hnoBot (h ▸ hmem_n)).elim)
    · exact (hnoBot hmem_p).elim

/-- Core splicing step (`revision.tex:1822-1836`): extends an inter-gadget Hamiltonian path in
`FGraph k` (`k ≥ 2`) to `FGraph (k + 1)` across copy `k`. -/
private lemma exists_isHamiltonian_lift_step {k : ℕ} (hk : 2 ≤ k)
    {u' w' : Fin k × Fin 6} (huw : u'.1 ≠ w'.1)
    (hIH : ∃ p : (FGraph k).Walk u' w', p.IsHamiltonian) :
    ∃ p : (FGraph (k + 1)).Walk (fLift k u') (fLift k w'), p.IsHamiltonian := by
  obtain ⟨p₀, hp₀⟩ := hIH; obtain ⟨hsegL, hlenL⟩ := seg_of_isHamiltonian hp₀
  let L := p₀.support; let M₀ := L.map (fLift k); let iNew : Fin (k + 1) := ⟨k, lt_add_one k⟩
  let xTop : Fin k × Fin 6 := (⟨k - 1, by omega⟩, 2); let zTop : Fin k × Fin 6 := (⟨0, by omega⟩, 0)
  let xBot : Fin k × Fin 6 := (⟨k - 1, by omega⟩, 5); let zBot : Fin k × Fin 6 := (⟨0, by omega⟩, 3)
  let eTop' : Sym2 (Fin (k + 1) × Fin 6) := s(fLift k xTop, fLift k zTop)
  let eBot' : Sym2 (Fin (k + 1) × Fin 6) := s(fLift k xBot, fLift k zBot)
  have heTop_ne_eBot : eBot' ≠ eTop' := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hsnd : (5 : Fin 6) = 2 := congrArg Prod.snd h1; exact absurd hsnd (by decide)
    · have hsnd : (5 : Fin 6) = 0 := congrArg Prod.snd h1; exact absurd hsnd (by decide)
  have hM₀_head : M₀.head? = some (fLift k u') := by simp [M₀, L, hsegL.1]
  have hM₀_last : M₀.getLast? = some (fLift k w') := by simp [M₀, L, hsegL.2.1]
  have hM₀_nodup : M₀.Nodup := hsegL.2.2.2.map (fLift_injective k)
  have hM₀_len : M₀.length = 6 * k := by
    dsimp only [M₀, L]; rw [List.length_map, hlenL, Fintype.card_prod]; simp; omega
  have hM₀_lt : ∀ z ∈ M₀, z.1 ≠ iNew := by
    intro z hz; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz; exact Fin.ne_of_lt x.1.isLt
  have mem_map_lift : ∀ a b, s(fLift k a, fLift k b) ∈ consecPairs M₀ ↔ s(a, b) ∈ consecPairs L :=
    fun a b ↦ by
      change Sym2.map (fLift k) s(a, b) ∈ consecPairs M₀ ↔ _
      rw [consecPairs_map, List.mem_map_of_injective (Sym2.map.injective (fLift_injective k))]
  have hM₀_edges : ∀ e ∈ consecPairs M₀,
      e ∈ (FGraph (k + 1)).edgeSet ∨ e = eTop' ∨ e = eBot' := by
    intro e he; rw [consecPairs_map, List.mem_map] at he; obtain ⟨e₀, hab, rfl⟩ := he
    refine Sym2.ind (fun a b hab ↦ ?_) e₀ hab
    rcases fLift_adj_or_wrap hk (by simpa using isEdgeChain_iff_consecPairs.mp hsegL.2.2.1 _ hab)
      with hadj' | htop | hbot
    · exact .inl (by simpa using hadj')
    · exact .inr (.inl (congrArg (Sym2.map (fLift k)) htop))
    · exact .inr (.inr (congrArg (Sym2.map (fLift k)) hbot))
  have hiNew_eq : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = iNew := Fin.ext (by simp [iNew]; omega)
  have hadj_xTop_new : (FGraph (k + 1)).Adj (fLift k xTop) (iNew, 0) := by
    rw [show fLift k xTop = (⟨k - 1, by omega⟩, 2) from rfl, ← hiNew_eq]
    exact fGraph_adj_step_top (by omega)
  have hadj_new_zTop : (FGraph (k + 1)).Adj (iNew, 2) (fLift k zTop) := fGraph_adj_wrap_top k
  have hadj_xBot_new : (FGraph (k + 1)).Adj (fLift k xBot) (iNew, 3) := by
    rw [show fLift k xBot = (⟨k - 1, by omega⟩, 5) from rfl, ← hiNew_eq]
    exact fGraph_adj_step_bot (by omega)
  have hadj_new_zBot : (FGraph (k + 1)).Adj (iNew, 5) (fLift k zBot) := fGraph_adj_wrap_bot k
  have singleSplice : ∀ {x y : Fin (k + 1) × Fin 6} {hq lq : Fin 6} {l : List (Fin 6)},
      s(x, y) ∈ consecPairs M₀ → l.length = 6 →
      Seg (FGraph (k + 1)) (iNew, hq) (iNew, lq) (l.map fun q ↦ (iNew, q)) →
      (FGraph (k + 1)).Adj x (iNew, hq) → (FGraph (k + 1)).Adj (iNew, lq) y →
      (∀ e ∈ consecPairs M₀, e ≠ s(x, y) → e ∈ (FGraph (k + 1)).edgeSet) →
      ∃ p : (FGraph (k + 1)).Walk (fLift k u') (fLift k w'), p.IsHamiltonian := by
    intro x y hq lq l hmem hlen6 hseg hx hy hrest
    obtain ⟨M₁, h1H, h1L, h1Nd, h1Len, _, h1Ed, _⟩ :=
      splice_consecPair hmem hM₀_nodup hseg (copyMap_disjoint_of_ne hM₀_lt l) hx hy
    exact Seg.toWalk ⟨h1H.trans hM₀_head, h1L.trans hM₀_last,
      isEdgeChain_iff_consecPairs.mpr fun e he ↦
        (h1Ed e he).elim id fun ⟨he₀, hne⟩ ↦ hrest e he₀ hne, h1Nd⟩
      (by simp [h1Len, hM₀_len, hlen6, Fintype.card_prod]; omega)
  by_cases hTop : eTop' ∈ consecPairs M₀
  · by_cases hBot : eBot' ∈ consecPairs M₀
    · obtain ⟨M₁, h1H, h1L, h1Nd, h1Len, h1Mem, h1Ed, h1Keep⟩ :=
        splice_consecPair hTop hM₀_nodup (seg_copyMap (k + 1) iNew [0, 1, 2] 0 2)
          (copyMap_disjoint_of_ne hM₀_lt [0, 1, 2]) hadj_xTop_new hadj_new_zTop
      have hdisj₂ : ∀ z ∈ ([3, 4, 5] : List (Fin 6)).map (fun q ↦ (iNew, q)), z ∉ M₁ :=
        fun z hz hzm₁ ↦ ((h1Mem z).mp hzm₁).elim (copyMap_disjoint_of_ne hM₀_lt [3, 4, 5] z hz)
          (copyMap_disjoint_fin6 _ _ (by decide) z hz)
      obtain ⟨M₂, h2H, h2L, h2Nd, h2Len, _, h2Ed, _⟩ :=
        splice_consecPair (h1Keep eBot' hBot heTop_ne_eBot) h1Nd
          (seg_copyMap (k + 1) iNew [3, 4, 5] 3 5) hdisj₂ hadj_xBot_new hadj_new_zBot
      exact Seg.toWalk ⟨h2H.trans h1H |>.trans hM₀_head, h2L.trans h1L |>.trans hM₀_last,
        isEdgeChain_iff_consecPairs.mpr fun e he ↦ (h2Ed e he).elim id fun ⟨he₁, hneBot⟩ ↦
          (h1Ed e he₁).elim id fun ⟨he₀, hneTop⟩ ↦
            (hM₀_edges e he₀).elim id fun h ↦ h.elim (absurd · hneTop) (absurd · hneBot),
        h2Nd⟩ (by simp [h2Len, h1Len, hM₀_len, Fintype.card_prod]; omega)
    · exact singleSplice hTop rfl (seg_copyMap (k + 1) iNew [0, 1, 3, 4, 5, 2] 0 2)
        hadj_xTop_new hadj_new_zTop fun e he₀ hne ↦
          (hM₀_edges e he₀).elim id fun h ↦ h.elim (absurd · hne) (fun hb ↦ (hBot (hb ▸ he₀)).elim)
  · by_cases hBot : eBot' ∈ consecPairs M₀
    · exact singleSplice hBot rfl (seg_copyMap (k + 1) iNew [3, 4, 0, 1, 2, 5] 3 5)
        hadj_xBot_new hadj_new_zBot fun e he₀ hne ↦
          (hM₀_edges e he₀).elim id fun h ↦ h.elim (fun ht ↦ (hTop (ht ▸ he₀)).elim) (absurd · hne)
    · have hrungL := mem_consecPairs_rung_of_not_wrap hk huw hsegL hlenL
        (fun h ↦ hTop ((mem_map_lift _ _).mpr h)) (fun h ↦ hBot ((mem_map_lift _ _).mpr h))
      exact singleSplice ((mem_map_lift _ _).mpr hrungL) rfl
        (seg_copyMap (k + 1) iNew [0, 1, 2, 5, 4, 3] 0 3) hadj_xTop_new hadj_xBot_new.symm
        fun e he₀ _ ↦ (hM₀_edges e he₀).elim id fun h ↦
          h.elim (fun ht ↦ (hTop (ht ▸ he₀)).elim) (fun hb ↦ (hBot (hb ▸ he₀)).elim)

/-- Part 2 of Lemma 4: every pair of vertices in distinct copies of `gadgetGA` is joined by a
Hamiltonian walk in `FGraph k` (`k ≥ 2`). -/
private lemma exists_isHamiltonian_inter : ∀ {k : ℕ} (_ : 2 ≤ k) {u w : Fin k × Fin 6},
    u.1 ≠ w.1 → ∃ p : (FGraph k).Walk u w, p.IsHamiltonian
  | 0, hk, _, _, _ | 1, hk, _, _, _ => absurd hk (by decide)
  | 2, _, _, _, huw => exists_isHamiltonian_inter_two huw
  | (m + 2) + 1, _, u, w, huw => by
    let k := m + 2; have hk : 2 ≤ k := Nat.le_add_left 2 m
    have hcard : 0 < ((Finset.univ.erase u.1).erase w.1).card := by
      have h2 := card_erase_of_mem (mem_erase.mpr ⟨huw.symm, mem_univ w.1⟩)
      rw [card_erase_of_mem (mem_univ u.1), card_univ, Fintype.card_fin] at h2; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard; have hcw : c ≠ w.1 := (Finset.mem_erase.mp hc).1
    have hcu : c ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    let r := k - c.val; let φ := fShiftIterIso (k + 1) r
    have hφ_c : (φ (c, 0)).1 = ⟨k, lt_add_one k⟩ := Fin.ext <| by
      rw [(fShiftIterIso_apply (k + 1) r c 0).1]; have := Nat.lt_succ_iff.mp c.isLt
      rw [show c.val + r = k by omega, Nat.mod_eq_of_lt (lt_add_one k)]
    have hφ_lt : ∀ x : Fin (k + 1) × Fin 6, x.1 ≠ c → (φ x).1.val < k := fun x hxc ↦
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (φ x).1.isLt) fun hval ↦
        hxc (fShiftIterIso_fst_injective (k + 1) r (q₁ := x.2) (q₂ := 0)
          (Fin.ext (hval.trans (congrArg Fin.val hφ_c).symm)))
    let u' : Fin k × Fin 6 := (⟨(φ u).1.val, hφ_lt u hcu.symm⟩, (φ u).2)
    let w' : Fin k × Fin 6 := (⟨(φ w).1.val, hφ_lt w hcw.symm⟩, (φ w).2)
    have huw' : u'.1 ≠ w'.1 := fun heq ↦ huw (fShiftIterIso_fst_injective (k + 1) r
      (q₁ := u.2) (q₂ := w.2) (Fin.ext (congrArg (Fin.val (n := k)) heq)))
    have hstep := exists_isHamiltonian_lift_step hk huw' (exists_isHamiltonian_inter hk huw')
    rw [show fLift k u' = φ u from Prod.ext (Fin.ext rfl) rfl,
      show fLift k w' = φ w from Prod.ext (Fin.ext rfl) rfl] at hstep
    exact exists_isHamiltonian_map_eq φ.symm (φ.symm_apply_apply u) (φ.symm_apply_apply w) hstep

/-! ### 5. Lemma 4: Hamiltonian-Connectedness of $F_k$ -/

/-- **Lemma 4** (`\label{lem:FHamConn}`, `revision.tex:629-1839`): for every integer `k ≥ 2`, the
cubic graph `FGraph k` on `6 * k` vertices is Hamiltonian-connected. -/
theorem isHamiltonianConnected_fGraph {k : ℕ} (hk : 2 ≤ k) :
    (FGraph k).IsHamiltonianConnected := by
  rw [SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian]; intro u w huw
  by_cases hcopy : u.1 = w.1
  · rcases u with ⟨i, p⟩; rcases w with ⟨j, q⟩; dsimp only at hcopy; subst hcopy
    exact exists_isHamiltonian_intra hk i (fun hpq ↦ huw (Prod.ext rfl hpq))
  · exact exists_isHamiltonian_inter hk hcopy

end Papers.arxiv_2506_09667
