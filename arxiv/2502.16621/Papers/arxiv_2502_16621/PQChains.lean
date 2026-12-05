module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.PQNormalized

import Mathlib.Tactic.Linarith

/-!
# Binary-Node Lifting, 2-Fixedness, Chain Interleaving, and Linear-Time Tree Walks

This module completes the pure PQ-tree structural toolkit for the Bläsius–Rutter pyramid solver:

* `NormalizedArc.binaryNode_split_lifts` and `NormalizedArc.binaryNode_single_pair_suffices`:
  binary-node lifting and single-pair orientation sufficiency.
* `at_most_one_pNode_hits_two`: the 2-Fixedness uniqueness lemma for P-nodes.
* `mergeTwoChains` and `mergeTwoChains_spec`: the Two-Chain Interleaving Theorem.
* Linear-time `Cslib.Algorithms.Lean.TimeM ℕ` tree walks (`foldMTime`, `PQTree.mapM`,
  `PQTree.pNodes3M`, `PQTree.binaryNodesM`, `findSplitNodeM`, `childIndexArrayM`) with exact
  specifications and `O(nodeCount)` time bounds.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Binary-Node Lifting and Single-Pair Sufficiency -/

/-- If a binary node `q` of `T` splits `f x` and `f y` along `NormalizedArc f U T`, then the
split node `v` of `x` and `y` in `U` is a binary node (`v.IsBinaryNode`). -/
theorem NormalizedArc.binaryNode_split_lifts {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T q : PQTree β} (harc : NormalizedArc f U T)
    (hq_sub : q.IsSubtreeOf T) (hq_bin : q.IsBinaryNode)
    {v : PQTree α} (hv_sub : v.IsSubtreeOf U)
    {x y : α} (hv_sp : IsSplitNode v x y) (hq_sp : IsSplitNode q (f x) (f y)) :
    v.IsBinaryNode := by
  have harc' := (normalizedArc_iff f U T).mp harc
  obtain ⟨hUc, hTc, hUne, _, _, _, _⟩ := harc'
  have hUcs : U.IsCanonicalSubtree := by
    have h := (PQTree.isCanonical_iff U).mp hUc
    rcases h.2 with rfl | rfl | hs
    · exact absurd rfl hUne
    · rw [PQTree.isSubtreeOf_empty] at hv_sub; subst hv_sub
      rw [isSplitNode_iff] at hv_sp; obtain ⟨_, _, hi, _⟩ := hv_sp; simp at hi
    · exact hs
  have hTnd := ((PQTree.isCanonical_iff T).mp hTc).1
  have hv_notleaf : ∀ a, v ≠ .leaf a := fun a heq ↦ by
    subst heq; rw [isSplitNode_iff] at hv_sp; obtain ⟨_, _, hi, _⟩ := hv_sp; simp at hi
  rcases PQTree.isBinaryNode_or_isPNode3 (hv_sub.isCanonicalSubtree hUcs) hv_notleaf with hb | hp3
  · exact hb
  · exfalso
    rw [PQTree.isPNode3_iff] at hp3
    obtain ⟨ds, rfl, h3⟩ := hp3
    obtain ⟨cs, hcs_sub, hcs3, hsplit⟩ := harc.pNode3_lifts hv_sub h3
    rw [isSplitNode_iff] at hv_sp
    simp only [PQTree.children_pNode] at hv_sp
    obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := hv_sp
    have hsp_cs := hsplit i j hi hj hij x hxi y hyj
    have hq_eq : q = .pNode cs := unique_splitNode hTnd hq_sub hq_sp hcs_sub hsp_cs
    subst hq_eq
    exact PQTree.not_isBinaryNode_and_isPNode3 hq_bin ((PQTree.isPNode3_iff _).mpr ⟨cs, rfl, hcs3⟩)

/-- **Single-Pair Sufficiency for Binary Nodes**: If `lU` is represented by `U` and
`T.realize flipT pIdxT` agrees with `lU` on ONE pair `(x₀, y₀)` split by binary node `q` of `T`
(along `NormalizedArc f U T`), then `T.realize flipT pIdxT` agrees with `lU` on EVERY pair
`(x, y)` split by `q`. -/
theorem NormalizedArc.binaryNode_single_pair_suffices {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T q : PQTree β} (harc : NormalizedArc f U T)
    (hq_sub : q.IsSubtreeOf T) (hq_bin : q.IsBinaryNode)
    {lU : List α} (hlU : U.Represents lU)
    {flipT : PQTree β → Bool} {pIdxT : PQTree β → List ℕ} (hvT : ValidPIdx T pIdxT)
    {x₀ y₀ : α} (hx₀ : x₀ ∈ U.leavesList) (hy₀ : y₀ ∈ U.leavesList)
    (hsp₀ : IsSplitNode q (f x₀) (f y₀))
    (hagree₀ : Precedes lU x₀ y₀ ↔ Precedes (T.realize flipT pIdxT) (f x₀) (f y₀))
    {x y : α} (hx : x ∈ U.leavesList) (hy : y ∈ U.leavesList)
    (hsp : IsSplitNode q (f x) (f y)) :
    Precedes lU x y ↔ Precedes (T.realize flipT pIdxT) (f x) (f y) := by
  have hTc := ((normalizedArc_iff f U T).mp harc).2.1
  have hTne := ((normalizedArc_iff f U T).mp harc).2.2.2.1
  have hTnd := ((PQTree.isCanonical_iff T).mp hTc).1
  have hTcs : T.IsCanonicalSubtree := by
    rcases ((PQTree.isCanonical_iff T).mp hTc).2 with rfl | rfl | hs
    · exact absurd rfl hTne
    · rw [PQTree.isSubtreeOf_empty] at hq_sub; subst hq_sub
      rw [isSplitNode_iff] at hsp₀; obtain ⟨_, _, hi, _⟩ := hsp₀; simp at hi
    · exact hs
  obtain ⟨L, hLrep, _, hprec⟩ := harc.exists_lift hlU
  obtain ⟨flipS, pIdxS, hvS, rfl⟩ := PQTree.exists_realize_of_represents hTc hLrep
  rw [isSplitNode_iff] at hsp₀ hsp
  obtain ⟨i₀, j₀, hi₀, hj₀, hij₀, hxi₀, hyj₀⟩ := hsp₀
  obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := hsp
  have h0_S := precedes_realize_iff_binary (flip := flipS) hTnd hTcs hq_sub hq_bin hvS
    hi₀ hj₀ hij₀ hxi₀ hyj₀
  have h0_T := precedes_realize_iff_binary (flip := flipT) hTnd hTcs hq_sub hq_bin hvT
    hi₀ hj₀ hij₀ hxi₀ hyj₀
  have hflip_eq : flipT q = flipS q := by
    have hiff : xor (decide (i₀ < j₀)) (flipT q) = true ↔
        xor (decide (i₀ < j₀)) (flipS q) = true :=
      h0_T.symm.trans (hagree₀.symm.trans ((hprec x₀ hx₀ y₀ hy₀).trans h0_S))
    cases hlt : decide (i₀ < j₀) <;> cases hft : flipT q <;> cases hfs : flipS q <;>
      simp [hlt, hft, hfs] at hiff ⊢
  rw [hprec x hx y hy,
    precedes_realize_iff_binary (flip := flipS) hTnd hTcs hq_sub hq_bin hvS hi hj hij hxi hyj,
    precedes_realize_iff_binary (flip := flipT) hTnd hTcs hq_sub hq_bin hvT hi hj hij hxi hyj,
    hflip_eq]

/-! ### 2-Fixedness Uniqueness Lemma (`at_most_one_pNode_hits_two`) -/

/-- **2-Fixedness Uniqueness Lemma**: Let `NormalizedArc g T M` and let `v = .pNode vs` be any
P-node (degree `≥ 2`) of `T`. Suppose two subtrees `μ₁, μ₂` of `M` each have two leaves of `T`
in distinct children of `v` that map into distinct children of `μ₁` (resp. `μ₂`). Then
`μ₁ = μ₂`. -/
theorem at_most_one_pNode_hits_two {α β : Type*} [DecidableEq β] {g : α → β}
    {T : PQTree α} {M μ₁ μ₂ : PQTree β} (harc : NormalizedArc g T M)
    (hμ₁_sub : μ₁.IsSubtreeOf M) (hμ₂_sub : μ₂.IsSubtreeOf M)
    {vs : List (PQTree α)} (hv_sub : (PQTree.pNode vs).IsSubtreeOf T)
    {x₁ y₁ x₂ y₂ : α} {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ < vs.length) (hj₁ : j₁ < vs.length) (hij₁ : i₁ ≠ j₁)
    (hi₂ : i₂ < vs.length) (hj₂ : j₂ < vs.length) (hij₂ : i₂ ≠ j₂)
    (hx₁ : x₁ ∈ (vs[i₁]'hi₁).leavesList) (hy₁ : y₁ ∈ (vs[j₁]'hj₁).leavesList)
    (hx₂ : x₂ ∈ (vs[i₂]'hi₂).leavesList) (hy₂ : y₂ ∈ (vs[j₂]'hj₂).leavesList)
    (hfx₁ : g x₁ ∈ μ₁.leavesList) (hfy₁ : g y₁ ∈ μ₁.leavesList)
    (hfx₂ : g x₂ ∈ μ₂.leavesList) (hfy₂ : g y₂ ∈ μ₂.leavesList)
    (hsep₁ : ∀ c ∈ μ₁.children, g x₁ ∈ c.leavesList → g y₁ ∉ c.leavesList)
    (hsep₂ : ∀ c ∈ μ₂.children, g x₂ ∈ c.leavesList → g y₂ ∉ c.leavesList) :
    μ₁ = μ₂ := by
  have harc' := (normalizedArc_iff g T M).mp harc
  obtain ⟨hTc, hMc, hTne, _, _, _, _⟩ := harc'
  have hTnd := ((PQTree.isCanonical_iff T).mp hTc).1
  have hMnd := ((PQTree.isCanonical_iff M).mp hMc).1
  have hTcs : T.IsCanonicalSubtree := by
    rcases ((PQTree.isCanonical_iff T).mp hTc).2 with rfl | rfl | hs
    · exact absurd rfl hTne
    · rw [PQTree.isSubtreeOf_empty] at hv_sub; cases hv_sub
    · exact hs
  have hall₁ : ∀ z ∈ (PQTree.pNode vs).leavesList, g z ∈ μ₁.leavesList := fun z hz ↦
    of_decide_eq_true (consecIn_pNode_full hTnd hTcs hv_sub
      (fun L hL ↦ harc.subtree_consecIn hμ₁_sub hL) hi₁ hj₁ hij₁ hx₁ hy₁
      (decide_eq_true hfx₁) (decide_eq_true hfy₁) z hz)
  have hall₂ : ∀ z ∈ (PQTree.pNode vs).leavesList, g z ∈ μ₂.leavesList := fun z hz ↦
    of_decide_eq_true (consecIn_pNode_full hTnd hTcs hv_sub
      (fun L hL ↦ harc.subtree_consecIn hμ₂_sub hL) hi₂ hj₂ hij₂ hx₂ hy₂
      (decide_eq_true hfx₂) (decide_eq_true hfy₂) z hz)
  have hx₁v : x₁ ∈ (PQTree.pNode vs).leavesList := by
    rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hi₁, hx₁⟩
  have hy₁v : y₁ ∈ (PQTree.pNode vs).leavesList := by
    rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hj₁, hy₁⟩
  have hx₂v : x₂ ∈ (PQTree.pNode vs).leavesList := by
    rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hi₂, hx₂⟩
  have hy₂v : y₂ ∈ (PQTree.pNode vs).leavesList := by
    rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hj₂, hy₂⟩
  rcases PQTree.isSubtreeOf_or_disjoint hMnd hμ₁_sub hμ₂_sub with h12 | h21 | hdisj
  · cases h12 with
    | refl => rfl
    | @pChild cs c hc hsub' =>
      simp only [PQTree.children_pNode] at hsep₂
      exact absurd (hsub'.leavesList_subset _ (hall₁ y₂ hy₂v))
        (hsep₂ c hc (hsub'.leavesList_subset _ (hall₁ x₂ hx₂v)))
    | @qChild cs c hc hsub' =>
      simp only [PQTree.children_qNode] at hsep₂
      exact absurd (hsub'.leavesList_subset _ (hall₁ y₂ hy₂v))
        (hsep₂ c hc (hsub'.leavesList_subset _ (hall₁ x₂ hx₂v)))
  · cases h21 with
    | refl => rfl
    | @pChild cs c hc hsub' =>
      simp only [PQTree.children_pNode] at hsep₁
      exact absurd (hsub'.leavesList_subset _ (hall₂ y₁ hy₁v))
        (hsep₁ c hc (hsub'.leavesList_subset _ (hall₂ x₁ hx₁v)))
    | @qChild cs c hc hsub' =>
      simp only [PQTree.children_qNode] at hsep₁
      exact absurd (hsub'.leavesList_subset _ (hall₂ y₁ hy₁v))
        (hsep₁ c hc (hsub'.leavesList_subset _ (hall₂ x₁ hx₁v)))
  · exact absurd (hall₂ x₁ hx₁v) (hdisj (g x₁) hfx₁)

/-! ### Two-Chain Interleaving Lemma (`mergeTwoChains`) -/

/-- Interleave two duplicate-free chains `a` and `b` that agree on all common elements. -/
def interleaveChains : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a :: as, b =>
    if a ∈ b then
      let pre := b.takeWhile (fun x ↦ decide (x ≠ a))
      let suf := (b.dropWhile (fun x ↦ decide (x ≠ a))).tail
      pre ++ a :: interleaveChains as suf
    else
      a :: interleaveChains as b

/-- Splitting a list at a member `a` using `takeWhile`/`dropWhile`. -/
private theorem split_takeWhile_dropWhile {l : List ℕ} {a : ℕ} (hmem : a ∈ l) :
    l = l.takeWhile (fun x ↦ decide (x ≠ a)) ++
      a :: (l.dropWhile (fun x ↦ decide (x ≠ a))).tail ∧
    a ∉ l.takeWhile (fun x ↦ decide (x ≠ a)) := by
  induction l with
  | nil => exact absurd hmem List.not_mem_nil
  | cons x rest ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [List.mem_cons] at hmem
      have hmr : a ∈ rest := hmem.resolve_left (Ne.symm hxa)
      obtain ⟨hsplit, hnot⟩ := ih hmr
      simp only [List.takeWhile_cons, List.dropWhile_cons, hxa, ne_eq, not_false_eq_true,
        decide_true, ↓reduceIte, List.cons_append, List.mem_cons, not_or]
      exact ⟨congrArg (x :: ·) hsplit, ⟨Ne.symm hxa, hnot⟩⟩

/-- Specification of `interleaveChains`: duplicate-free, union of elements, preserves `Precedes`
from both `a` and `b`. -/
theorem interleaveChains_spec (a b : List ℕ) (ha : a.Nodup) (hb : b.Nodup)
    (hagree : ∀ x ∈ a, ∀ y ∈ a, x ∈ b → y ∈ b → (Precedes a x y ↔ Precedes b x y)) :
    (interleaveChains a b).Nodup ∧
    (∀ x, x ∈ interleaveChains a b ↔ x ∈ a ∨ x ∈ b) ∧
    (∀ x y, Precedes a x y → Precedes (interleaveChains a b) x y) ∧
    (∀ x y, Precedes b x y → Precedes (interleaveChains a b) x y) := by
  induction a generalizing b with
  | nil =>
    refine ⟨hb, fun x ↦ by simp [interleaveChains],
      fun _ _ h ↦ absurd h.mem_left List.not_mem_nil, fun _ _ h ↦ h⟩
  | cons a₀ as ih =>
    rw [List.nodup_cons] at ha
    rw [interleaveChains]
    by_cases hmem : a₀ ∈ b
    · simp only [hmem, ↓reduceIte]
      set pre := b.takeWhile (fun x ↦ decide (x ≠ a₀))
      set suf := (b.dropWhile (fun x ↦ decide (x ≠ a₀))).tail
      obtain ⟨hb_eq, ha₀_not_pre⟩ := split_takeWhile_dropWhile hmem
      change b = pre ++ a₀ :: suf at hb_eq
      change a₀ ∉ pre at ha₀_not_pre
      have hb_nd : (pre ++ a₀ :: suf).Nodup := hb_eq ▸ hb
      have hpre_nd : pre.Nodup := (List.nodup_append.mp hb_nd).1
      have ha₀_not_suf : a₀ ∉ suf := (List.nodup_cons.mp (List.nodup_append.mp hb_nd).2.1).1
      have hsuf_nd : suf.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hb_nd).2.1).2
      have hpre_disj_suf : ∀ x ∈ pre, x ∉ suf := fun x hx hxs ↦
        (List.nodup_append.mp hb_nd).2.2 x hx x (List.mem_cons_of_mem _ hxs) rfl
      have hpre_disj_as : ∀ x ∈ pre, x ∉ as := fun x hx hxa ↦ by
        have hxb : x ∈ b := hb_eq ▸ List.mem_append_left _ hx
        have h1 : Precedes (a₀ :: as) a₀ x := by
          obtain ⟨l₁, l₂, has⟩ := List.append_of_mem hxa
          exact precedes_iff.mpr ⟨[], l₁, l₂, by rw [List.nil_append, List.cons_append, has]⟩
        have h2 : Precedes b x a₀ := by
          rw [hb_eq]; obtain ⟨l₁, l₂, hpre⟩ := List.append_of_mem hx
          exact precedes_iff.mpr ⟨l₁, l₂, suf, by
            rw [hpre, List.append_assoc, List.cons_append]⟩
        exact ((hagree a₀ List.mem_cons_self x (List.mem_cons_of_mem _ hxa) hmem hxb).mp
          h1).not_symm hb h2
      have hagree_sub : ∀ x ∈ as, ∀ y ∈ as, x ∈ suf → y ∈ suf →
          (Precedes as x y ↔ Precedes suf x y) := by
        intro x hx y hy hxs hys
        have hxb : x ∈ b := hb_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hxs)
        have hyb : y ∈ b := hb_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hys)
        have hxa₀ : x ≠ a₀ := fun h ↦ ha.1 (h ▸ hx)
        have h1 : Precedes (a₀ :: as) x y ↔ Precedes as x y := by
          constructor
          · intro hp; rw [precedes_iff] at hp; obtain ⟨l₁, l₂, l₃, heq⟩ := hp
            cases l₁ with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              exact absurd heq.1.symm hxa₀
            | cons c l₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact precedes_iff.mpr ⟨l₁', l₂, l₃, heq.2⟩
          · intro hp; rw [precedes_iff] at hp; obtain ⟨l₁, l₂, l₃, rfl⟩ := hp
            exact precedes_iff.mpr ⟨a₀ :: l₁, l₂, l₃, rfl⟩
        have h2 : Precedes b x y ↔ Precedes suf x y := by
          constructor
          · intro hxy
            have hne : x ≠ y := hxy.ne hb
            rcases precedes_or_precedes_of_ne hxs hys hne with h | hyx
            · exact h
            · exfalso
              have hyxb : Precedes b y x := by
                rw [hb_eq]
                have h := hyx.append_left (a := pre ++ [a₀])
                simpa [List.append_assoc] using h
              exact hxy.not_symm hb hyxb
          · intro hxy
            rw [hb_eq]
            have h := hxy.append_left (a := pre ++ [a₀])
            simpa [List.append_assoc] using h
        exact h1.symm.trans
          ((hagree x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxb hyb).trans h2)
      obtain ⟨hnd_rec, hmem_rec, hpa_rec, hpb_rec⟩ := ih suf ha.2 hsuf_nd hagree_sub
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hpre_nd, List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd_rec⟩, fun x hx y hy hxy ↦ ?_⟩
        · rcases (hmem_rec a₀).mp hm with h | h
          · exact ha.1 h
          · exact ha₀_not_suf h
        · subst hxy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ha₀_not_pre hx
          · rcases (hmem_rec x).mp hy with h | h
            · exact hpre_disj_as x hx h
            · exact hpre_disj_suf x hx h
      · intro x
        simp only [List.mem_append, List.mem_cons, hmem_rec]
        rw [hb_eq]
        simp only [List.mem_append, List.mem_cons]
        tauto
      · intro x y hxy
        rw [precedes_iff] at hxy
        obtain ⟨l₁, l₂, l₃, heq⟩ := hxy
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, has_eq⟩ := heq
          have hy_rec : y ∈ interleaveChains as suf :=
            (hmem_rec y).mpr (Or.inl (by rw [has_eq]; simp))
          obtain ⟨d₁, d₂, hd⟩ := List.append_of_mem hy_rec
          exact precedes_iff.mpr ⟨pre, d₁, d₂, by
            rw [hd]; simp only [List.append_assoc, List.cons_append]⟩
        | cons c l₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have hxy_as : Precedes as x y := precedes_iff.mpr ⟨l₁', l₂, l₃, heq.2⟩
          have h := (hpa_rec x y hxy_as).append_left (a := pre ++ [a₀])
          simpa [List.append_assoc] using h
      · intro x y hxy
        have hxm : x ∈ pre ++ a₀ :: suf := hb_eq ▸ hxy.mem_left
        have hym : y ∈ pre ++ a₀ :: suf := hb_eq ▸ hxy.mem_right
        have hne : x ≠ y := hxy.ne hb
        simp only [List.mem_append, List.mem_cons] at hxm hym
        rcases hxm with hxpre | rfl | hxsuf
        · rcases hym with hypre | rfl | hysuf
          · rcases precedes_or_precedes_of_ne hxpre hypre hne with hp | hp
            · exact hp.append_right
            · exact absurd (hb_eq.symm ▸ hp.append_right) (fun h ↦ hxy.not_symm hb h)
          · exact precedes_append_of_mem hxpre List.mem_cons_self
          · exact precedes_append_of_mem hxpre
              (List.mem_cons_of_mem _ ((hmem_rec y).mpr (Or.inr hysuf)))
        · rcases hym with hypre | rfl | hysuf
          · exact absurd (hb_eq.symm ▸ precedes_append_of_mem hypre List.mem_cons_self)
              (fun h ↦ hxy.not_symm hb h)
          · exact absurd rfl hne
          · obtain ⟨d₁, d₂, hd⟩ := List.append_of_mem ((hmem_rec y).mpr (Or.inr hysuf))
            exact precedes_iff.mpr ⟨pre, d₁, d₂, by
              rw [hd]; simp only [List.append_assoc, List.cons_append]⟩
        · rcases hym with hypre | rfl | hysuf
          · exact absurd (hb_eq.symm ▸ precedes_append_of_mem hypre (List.mem_cons_of_mem _ hxsuf))
              (fun h ↦ hxy.not_symm hb h)
          · have h1 : Precedes b y x := by
              rw [hb_eq]; obtain ⟨d₁, d₂, hs⟩ := List.append_of_mem hxsuf
              exact precedes_iff.mpr ⟨pre, d₁, d₂, by
                rw [hs]; simp only [List.append_assoc, List.cons_append]⟩
            exact absurd h1 (fun h ↦ hxy.not_symm hb h)
          · rcases precedes_or_precedes_of_ne hxsuf hysuf hne with hp | hp
            · have h := (hpb_rec x y hp).append_left (a := pre ++ [a₀])
              simpa [List.append_assoc] using h
            · have h1 : Precedes b y x := by
                rw [hb_eq]; have h := hp.append_left (a := pre ++ [a₀])
                simpa [List.append_assoc] using h
              exact absurd h1 (fun h ↦ hxy.not_symm hb h)
    · simp only [hmem, ↓reduceIte]
      have hagree_sub : ∀ x ∈ as, ∀ y ∈ as, x ∈ b → y ∈ b → (Precedes as x y ↔ Precedes b x y) := by
        intro x hx y hy hxb hyb
        have hxa₀ : x ≠ a₀ := fun h ↦ ha.1 (h ▸ hx)
        have h1 : Precedes (a₀ :: as) x y ↔ Precedes as x y := by
          constructor
          · intro hp; rw [precedes_iff] at hp; obtain ⟨l₁, l₂, l₃, heq⟩ := hp
            cases l₁ with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              exact absurd heq.1.symm hxa₀
            | cons c l₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact precedes_iff.mpr ⟨l₁', l₂, l₃, heq.2⟩
          · intro hp; rw [precedes_iff] at hp; obtain ⟨l₁, l₂, l₃, rfl⟩ := hp
            exact precedes_iff.mpr ⟨a₀ :: l₁, l₂, l₃, rfl⟩
        exact h1.symm.trans
          (hagree x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxb hyb)
      obtain ⟨hnd_rec, hmem_rec, hpa_rec, hpb_rec⟩ := ih b ha.2 hb hagree_sub
      refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd_rec⟩, ?_, ?_, ?_⟩
      · rcases (hmem_rec a₀).mp hm with h | h
        · exact ha.1 h
        · exact hmem h
      · intro x; simp only [List.mem_cons, hmem_rec]; tauto
      · intro x y hxy
        rw [precedes_iff] at hxy
        obtain ⟨l₁, l₂, l₃, heq⟩ := hxy
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨d₁, d₂, hd⟩ := List.append_of_mem ((hmem_rec y).mpr (Or.inl (by simp)))
          exact precedes_iff.mpr ⟨[], d₁, d₂, by rw [List.nil_append, List.cons_append, hd]⟩
        | cons c l₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨d₁, d₂, d₃, hd⟩ := precedes_iff.mp
            (hpa_rec x y (precedes_iff.mpr ⟨l₁', l₂, l₃, heq.2⟩))
          exact precedes_iff.mpr ⟨a₀ :: d₁, d₂, d₃, by
            rw [List.cons_append, List.cons_append, hd]⟩
      · intro x y hxy
        obtain ⟨d₁, d₂, d₃, hd⟩ := precedes_iff.mp (hpb_rec x y hxy)
        exact precedes_iff.mpr ⟨a₀ :: d₁, d₂, d₃, by
          rw [List.cons_append, List.cons_append, hd]⟩

/-- Merge two compatible duplicate-free chains `ordA`, `ordB` on `List.range n` into a full
permutation of `List.range n` extending both chains. -/
def mergeTwoChains (n : ℕ) (ordA ordB : List ℕ) : List ℕ :=
  interleaveChains ordA ordB ++
    (List.range n).filter (fun x ↦ decide (x ∉ ordA ∧ x ∉ ordB))

/-- **Two-Chain Interleaving Theorem**: `mergeTwoChains n ordA ordB` is a permutation of
`List.range n` preserving `Precedes` from both `ordA` and `ordB`. -/
theorem mergeTwoChains_spec (n : ℕ) (ordA ordB : List ℕ)
    (hA_nd : ordA.Nodup) (hB_nd : ordB.Nodup)
    (hA_lt : ∀ x ∈ ordA, x < n) (hB_lt : ∀ x ∈ ordB, x < n)
    (hagree : ∀ x ∈ ordA, ∀ y ∈ ordA, x ∈ ordB → y ∈ ordB →
      (Precedes ordA x y ↔ Precedes ordB x y)) :
    (mergeTwoChains n ordA ordB).Perm (List.range n) ∧
    (∀ x y, Precedes ordA x y → Precedes (mergeTwoChains n ordA ordB) x y) ∧
    (∀ x y, Precedes ordB x y → Precedes (mergeTwoChains n ordA ordB) x y) := by
  obtain ⟨hnd, hmem, hpa, hpb⟩ := interleaveChains_spec ordA ordB hA_nd hB_nd hagree
  have hmerge_nd : (mergeTwoChains n ordA ordB).Nodup := by
    rw [mergeTwoChains, List.nodup_append]
    refine ⟨hnd, List.nodup_range.filter _, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    have hnot := of_decide_eq_true (List.mem_filter.mp hy).2
    rcases (hmem x).mp hx with h | h
    · exact hnot.1 h
    · exact hnot.2 h
  refine ⟨(List.perm_ext_iff_of_nodup hmerge_nd List.nodup_range).mpr fun x ↦ ?_,
    fun x y h ↦ (hpa x y h).append_right,
    fun x y h ↦ (hpb x y h).append_right⟩
  rw [mergeTwoChains, List.mem_append, hmem, List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ((h | h) | ⟨hlt, _⟩)
    · exact hA_lt x h
    · exact hB_lt x h
    · exact hlt
  · intro hlt
    by_cases hA : x ∈ ordA
    · exact Or.inl (Or.inl hA)
    · by_cases hB : x ∈ ordB
      · exact Or.inl (Or.inr hB)
      · exact Or.inr ⟨hlt, hA, hB⟩

/-! ### Linear-Time `TimeM` PQ-Tree Walks -/

/-- Left fold in `Cslib.Algorithms.Lean.TimeM ℕ`, charging `1` tick per element. -/
def foldMTime {α β : Type} (f : α → β → Cslib.Algorithms.Lean.TimeM ℕ β) :
    List α → β → Cslib.Algorithms.Lean.TimeM ℕ β
  | [], acc => pure acc
  | a :: as, acc => do
    let _ ← stepTick
    let acc₁ ← f a acc
    foldMTime f as acc₁

/-- Right fold in `Cslib.Algorithms.Lean.TimeM ℕ`, charging `1` tick per element. -/
def foldrMTime {α β : Type} (f : α → β → Cslib.Algorithms.Lean.TimeM ℕ β) :
    List α → β → Cslib.Algorithms.Lean.TimeM ℕ β
  | [], acc => pure acc
  | a :: as, acc => do
    let _ ← stepTick
    let acc₁ ← foldrMTime f as acc
    f a acc₁

/-- Helper: every PQ-tree has `1 ≤ T.nodeCount`. -/
theorem PQTree.one_le_nodeCount {α : Type*} (T : PQTree α) : 1 ≤ T.nodeCount := by
  cases T <;> simp [PQTree.nodeCount_pNode, PQTree.nodeCount_qNode]

/-- Helper: `cs.length ≤ (cs.map PQTree.nodeCount).sum`. -/
theorem length_le_sum_nodeCount {α : Type*} (cs : List (PQTree α)) :
    cs.length ≤ (cs.map PQTree.nodeCount).sum := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    have h1 := PQTree.one_le_nodeCount c
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Time-tracked map over a `PQTree α` (`≤ 3 * T.nodeCount`). -/
def PQTree.mapM {α β : Type} (f : α → β) : PQTree α → Cslib.Algorithms.Lean.TimeM ℕ (PQTree β)
  | .null => do let _ ← stepTick; pure .null
  | .empty => do let _ ← stepTick; pure .empty
  | .leaf x => do let _ ← stepTick; pure (.leaf (f x))
  | .pNode cs => do
    let _ ← stepTick
    let cs' ← mapMTime (fun ⟨c, _⟩ ↦ PQTree.mapM f c) cs.attach
    pure (.pNode cs')
  | .qNode cs => do
    let _ ← stepTick
    let cs' ← mapMTime (fun ⟨c, _⟩ ↦ PQTree.mapM f c) cs.attach
    pure (.qNode cs')
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Exact return value and linear time bound for `PQTree.mapM`. -/
theorem PQTree.mapM_spec {α β : Type} (f : α → β) (T : PQTree α) :
    (T.mapM f).ret = T.map f ∧ (T.mapM f).time + 1 ≤ 2 * T.nodeCount := by
  match T with
  | .null =>
    rw [mapM]; simp
  | .empty =>
    rw [mapM]; simp
  | .leaf x =>
    rw [mapM]; simp
  | .pNode cs =>
    rw [mapM, PQTree.map_pNode, PQTree.nodeCount_pNode]
    simp only [mapMTime_ret, mapMTime_time, List.length_attach, add_zero,
      Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hret : (cs.attach.map fun x ↦ (x.1.mapM f).ret) = cs.map (PQTree.map f) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_attach]
      exact (PQTree.mapM_spec f (cs[i]'(by simpa using hi₂))).1
    have htime : (cs.attach.map fun x ↦ (x.1.mapM f).time).sum + cs.length ≤
        2 * (cs.map PQTree.nodeCount).sum := by
      have hmap_att : (cs.attach.map fun x ↦ (x.1.mapM f).time) =
          cs.map fun c ↦ (c.mapM f).time :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hmap_att]
      have hgen : ∀ ds : List (PQTree α),
          (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
          (ds.map fun c ↦ (c.mapM f).time).sum + ds.length ≤ 2 * (ds.map PQTree.nodeCount).sum := by
        intro ds hsub
        induction ds with
        | nil => simp
        | cons c rest ih =>
          have h1 := (PQTree.mapM_spec f c).2
          have h2 := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact hgen cs fun c hc ↦ by
        have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega
    exact ⟨congrArg PQTree.pNode hret, by omega⟩
  | .qNode cs =>
    rw [mapM, PQTree.map_qNode, PQTree.nodeCount_qNode]
    simp only [mapMTime_ret, mapMTime_time, List.length_attach, add_zero,
      Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hret : (cs.attach.map fun x ↦ (x.1.mapM f).ret) = cs.map (PQTree.map f) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_attach]
      exact (PQTree.mapM_spec f (cs[i]'(by simpa using hi₂))).1
    have htime : (cs.attach.map fun x ↦ (x.1.mapM f).time).sum + cs.length ≤
        2 * (cs.map PQTree.nodeCount).sum := by
      have hmap_att : (cs.attach.map fun x ↦ (x.1.mapM f).time) =
          cs.map fun c ↦ (c.mapM f).time :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hmap_att]
      have hgen : ∀ ds : List (PQTree α),
          (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
          (ds.map fun c ↦ (c.mapM f).time).sum + ds.length ≤ 2 * (ds.map PQTree.nodeCount).sum := by
        intro ds hsub
        induction ds with
        | nil => simp
        | cons c rest ih =>
          have h1 := (PQTree.mapM_spec f c).2
          have h2 := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact hgen cs fun c hc ↦ by
        have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega
    exact ⟨congrArg PQTree.qNode hret, by omega⟩
termination_by sizeOf T
decreasing_by
  all_goals
    first
      | (have hlt := List.sizeOf_lt_of_mem (List.getElem_mem (by simpa using hi₂))
         first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
               | (simp only [PQTree.qNode.sizeOf_spec]; omega))
      | (have hlt := hsub c List.mem_cons_self
         first | (simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt)
               | (simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt))

/-- Time-tracked accumulator collecting all degree-`≥ 3` P-nodes of `T` in `O(nodeCount)`. -/
def PQTree.pNodes3AccM {α : Type} :
    PQTree α → List (PQTree α) → Cslib.Algorithms.Lean.TimeM ℕ (List (PQTree α))
  | .null, acc => do let _ ← stepTick; pure acc
  | .empty, acc => do let _ ← stepTick; pure acc
  | .leaf _, acc => do let _ ← stepTick; pure acc
  | .pNode cs, acc => do
    let _ ← stepTick
    let sub ← foldrMTime (fun ⟨c, _⟩ a ↦ PQTree.pNodes3AccM c a) cs.attach acc
    pure (if 3 ≤ cs.length then PQTree.pNode cs :: sub else sub)
  | .qNode cs, acc => do
    let _ ← stepTick
    foldrMTime (fun ⟨c, _⟩ a ↦ PQTree.pNodes3AccM c a) cs.attach acc
termination_by T _ => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Time-tracked `pNodes3` (`O(nodeCount)`). -/
def PQTree.pNodes3M {α : Type} (T : PQTree α) : Cslib.Algorithms.Lean.TimeM ℕ (List (PQTree α)) :=
  T.pNodes3AccM []

/-- Exact return value and linear time bound for `PQTree.pNodes3AccM`. -/
theorem PQTree.pNodes3AccM_spec {α : Type} (T : PQTree α) (acc : List (PQTree α)) :
    (T.pNodes3AccM acc).ret = T.pNodes3 ++ acc ∧
    (T.pNodes3AccM acc).time + 1 ≤ 2 * T.nodeCount := by
  match T with
  | .null =>
    rw [pNodes3AccM, pNodes3_null]; simp
  | .empty =>
    rw [pNodes3AccM, pNodes3_empty]; simp
  | .leaf _ =>
    rw [pNodes3AccM, pNodes3_leaf]; simp
  | .pNode cs =>
    rw [pNodes3AccM, pNodes3_pNode, nodeCount_pNode]
    simp only [add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hgo : ∀ (l : List {c : PQTree α // c ∈ cs}) (a : List (PQTree α)),
        (foldrMTime (fun x b ↦ x.1.pNodes3AccM b) l a).ret =
          (l.map Subtype.val).flatMap PQTree.pNodes3 ++ a ∧
        (foldrMTime (fun x b ↦ x.1.pNodes3AccM b) l a).time ≤
          2 * ((l.map Subtype.val).map PQTree.nodeCount).sum := by
      intro l a
      induction l generalizing a with
      | nil => simp [foldrMTime]
      | cons x rest ih =>
        obtain ⟨c, hc⟩ := x
        rw [foldrMTime]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
          stepTick_time]
        obtain ⟨h1r, h1t⟩ := ih a
        obtain ⟨h2r, h2t⟩ := PQTree.pNodes3AccM_spec c
          (foldrMTime (fun x b ↦ x.1.pNodes3AccM b) rest a).ret
        refine ⟨?_, ?_⟩
        · rw [h2r, h1r]
          simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
        · simp only [List.map_cons, List.sum_cons]; omega
    obtain ⟨hr, ht⟩ := hgo cs.attach acc
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    rw [hmap_val] at hr ht
    refine ⟨?_, by omega⟩
    rw [hr]; split_ifs <;> simp
  | .qNode cs =>
    rw [pNodes3AccM, pNodes3_qNode, nodeCount_qNode]
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      stepTick_time]
    have hgo : ∀ (l : List {c : PQTree α // c ∈ cs}) (a : List (PQTree α)),
        (foldrMTime (fun x b ↦ x.1.pNodes3AccM b) l a).ret =
          (l.map Subtype.val).flatMap PQTree.pNodes3 ++ a ∧
        (foldrMTime (fun x b ↦ x.1.pNodes3AccM b) l a).time ≤
          2 * ((l.map Subtype.val).map PQTree.nodeCount).sum := by
      intro l a
      induction l generalizing a with
      | nil => simp [foldrMTime]
      | cons x rest ih =>
        obtain ⟨c, hc⟩ := x
        rw [foldrMTime]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
          stepTick_time]
        obtain ⟨h1r, h1t⟩ := ih a
        obtain ⟨h2r, h2t⟩ := PQTree.pNodes3AccM_spec c
          (foldrMTime (fun x b ↦ x.1.pNodes3AccM b) rest a).ret
        refine ⟨?_, ?_⟩
        · rw [h2r, h1r]
          simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
        · simp only [List.map_cons, List.sum_cons]; omega
    obtain ⟨hr, ht⟩ := hgo cs.attach acc
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    rw [hmap_val] at hr ht
    exact ⟨hr, by omega⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Specification of `PQTree.pNodes3M`. -/
theorem PQTree.pNodes3M_spec {α : Type} (T : PQTree α) :
    T.pNodes3M.ret = T.pNodes3 ∧ T.pNodes3M.time ≤ 2 * T.nodeCount := by
  have h := PQTree.pNodes3AccM_spec T []
  exact ⟨by simpa [pNodes3M] using h.1, by have := h.2; simp only [pNodes3M]; omega⟩

/-- Time-tracked accumulator collecting all binary nodes of `T` in `O(nodeCount)`. -/
def PQTree.binaryNodesAccM {α : Type} :
    PQTree α → List (PQTree α) → Cslib.Algorithms.Lean.TimeM ℕ (List (PQTree α))
  | .null, acc => do let _ ← stepTick; pure acc
  | .empty, acc => do let _ ← stepTick; pure acc
  | .leaf _, acc => do let _ ← stepTick; pure acc
  | .pNode cs, acc => do
    let _ ← stepTick
    let sub ← foldrMTime (fun ⟨c, _⟩ a ↦ PQTree.binaryNodesAccM c a) cs.attach acc
    pure (if cs.length = 2 then PQTree.pNode cs :: sub else sub)
  | .qNode cs, acc => do
    let _ ← stepTick
    let sub ← foldrMTime (fun ⟨c, _⟩ a ↦ PQTree.binaryNodesAccM c a) cs.attach acc
    pure (if 3 ≤ cs.length then PQTree.qNode cs :: sub else sub)
termination_by T _ => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Time-tracked `binaryNodes` (`O(nodeCount)`). -/
def PQTree.binaryNodesM {α : Type} (T : PQTree α) :
    Cslib.Algorithms.Lean.TimeM ℕ (List (PQTree α)) :=
  T.binaryNodesAccM []

/-- Exact return value and linear time bound for `PQTree.binaryNodesAccM`. -/
theorem PQTree.binaryNodesAccM_spec {α : Type} (T : PQTree α) (acc : List (PQTree α)) :
    (T.binaryNodesAccM acc).ret = T.binaryNodes ++ acc ∧
    (T.binaryNodesAccM acc).time + 1 ≤ 2 * T.nodeCount := by
  match T with
  | .null =>
    rw [binaryNodesAccM, binaryNodes_null]; simp
  | .empty =>
    rw [binaryNodesAccM, binaryNodes_empty]; simp
  | .leaf _ =>
    rw [binaryNodesAccM, binaryNodes_leaf]; simp
  | .pNode cs =>
    rw [binaryNodesAccM, binaryNodes_pNode, nodeCount_pNode]
    simp only [add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hgo : ∀ (l : List {c : PQTree α // c ∈ cs}) (a : List (PQTree α)),
        (foldrMTime (fun x b ↦ x.1.binaryNodesAccM b) l a).ret =
          (l.map Subtype.val).flatMap PQTree.binaryNodes ++ a ∧
        (foldrMTime (fun x b ↦ x.1.binaryNodesAccM b) l a).time ≤
          2 * ((l.map Subtype.val).map PQTree.nodeCount).sum := by
      intro l a
      induction l generalizing a with
      | nil => simp [foldrMTime]
      | cons x rest ih =>
        obtain ⟨c, hc⟩ := x
        rw [foldrMTime]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
          stepTick_time]
        obtain ⟨h1r, h1t⟩ := ih a
        obtain ⟨h2r, h2t⟩ := PQTree.binaryNodesAccM_spec c
          (foldrMTime (fun x b ↦ x.1.binaryNodesAccM b) rest a).ret
        refine ⟨?_, ?_⟩
        · rw [h2r, h1r]
          simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
        · simp only [List.map_cons, List.sum_cons]; omega
    obtain ⟨hr, ht⟩ := hgo cs.attach acc
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    rw [hmap_val] at hr ht
    refine ⟨?_, by omega⟩
    rw [hr]; split_ifs <;> simp
  | .qNode cs =>
    rw [binaryNodesAccM, binaryNodes_qNode, nodeCount_qNode]
    simp only [add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    have hgo : ∀ (l : List {c : PQTree α // c ∈ cs}) (a : List (PQTree α)),
        (foldrMTime (fun x b ↦ x.1.binaryNodesAccM b) l a).ret =
          (l.map Subtype.val).flatMap PQTree.binaryNodes ++ a ∧
        (foldrMTime (fun x b ↦ x.1.binaryNodesAccM b) l a).time ≤
          2 * ((l.map Subtype.val).map PQTree.nodeCount).sum := by
      intro l a
      induction l generalizing a with
      | nil => simp [foldrMTime]
      | cons x rest ih =>
        obtain ⟨c, hc⟩ := x
        rw [foldrMTime]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
          stepTick_time]
        obtain ⟨h1r, h1t⟩ := ih a
        obtain ⟨h2r, h2t⟩ := PQTree.binaryNodesAccM_spec c
          (foldrMTime (fun x b ↦ x.1.binaryNodesAccM b) rest a).ret
        refine ⟨?_, ?_⟩
        · rw [h2r, h1r]
          simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
        · simp only [List.map_cons, List.sum_cons]; omega
    obtain ⟨hr, ht⟩ := hgo cs.attach acc
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    rw [hmap_val] at hr ht
    refine ⟨?_, by omega⟩
    rw [hr]; split_ifs <;> simp
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Specification of `PQTree.binaryNodesM`. -/
theorem PQTree.binaryNodesM_spec {α : Type} (T : PQTree α) :
    T.binaryNodesM.ret = T.binaryNodes ∧ T.binaryNodesM.time ≤ 2 * T.nodeCount := by
  have h := PQTree.binaryNodesAccM_spec T []
  exact ⟨by simpa [binaryNodesM] using h.1, by have := h.2; simp only [binaryNodesM]; omega⟩

/-- Result of bottom-up split-node search for two leaves `x, y`. -/
inductive SplitRes (α : Type) where
  | none : SplitRes α
  | onlyX : SplitRes α
  | onlyY : SplitRes α
  | both (v : PQTree α) (i j : ℕ) : SplitRes α

/-- Combine child `SplitRes` values at node `node`. -/
def scanSplitRes {α : Type} (node : PQTree α) :
    ℕ → Option ℕ → Option ℕ → List (SplitRes α) → SplitRes α
  | _, ix, iy, [] => match ix, iy with
    | some i, some j => .both node i j
    | some _, Option.none => .onlyX
    | Option.none, some _ => .onlyY
    | Option.none, Option.none => .none
  | _, _, _, .both v i j :: _ => .both v i j
  | idx, _, iy, .onlyX :: rest => scanSplitRes node (idx + 1) (some idx) iy rest
  | idx, ix, _, .onlyY :: rest => scanSplitRes node (idx + 1) ix (some idx) rest
  | idx, ix, iy, .none :: rest => scanSplitRes node (idx + 1) ix iy rest

/-- Bottom-up linear-time search for the unique split node of distinct leaves `x` and `y`. -/
def findSplitNodeM {α : Type} [DecidableEq α] (x y : α) :
    PQTree α → Cslib.Algorithms.Lean.TimeM ℕ (SplitRes α)
  | .null => do let _ ← stepTick; pure .none
  | .empty => do let _ ← stepTick; pure .none
  | .leaf a => do
    let _ ← stepTick
    if a = x then pure .onlyX
    else if a = y then pure .onlyY
    else pure .none
  | .pNode cs => do
    let _ ← stepTick
    let res ← mapMTime (fun ⟨c, _⟩ ↦ findSplitNodeM x y c) cs.attach
    let _ ← stepTicks cs.length
    pure (scanSplitRes (.pNode cs) 0 Option.none Option.none res)
  | .qNode cs => do
    let _ ← stepTick
    let res ← mapMTime (fun ⟨c, _⟩ ↦ findSplitNodeM x y c) cs.attach
    let _ ← stepTicks cs.length
    pure (scanSplitRes (.qNode cs) 0 Option.none Option.none res)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Linear time bound for `findSplitNodeM`: `(findSplitNodeM x y T).time + 2 ≤ 3 * T.nodeCount`. -/
theorem findSplitNodeM_time_le {α : Type} [DecidableEq α] (x y : α) (T : PQTree α) :
    (findSplitNodeM x y T).time + 2 ≤ 3 * T.nodeCount := by
  match T with
  | .null =>
    rw [findSplitNodeM]; simp
  | .empty =>
    rw [findSplitNodeM]; simp
  | .leaf a =>
    rw [findSplitNodeM]
    simp only [PQTree.nodeCount_leaf, Cslib.Algorithms.Lean.TimeM.time_bind, stepTick_time]
    split_ifs <;> simp
  | .pNode cs =>
    rw [findSplitNodeM, PQTree.nodeCount_pNode]
    simp only [mapMTime_time, List.length_attach, add_zero, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time, stepTicks_time]
    have htime : (cs.attach.map fun u ↦ (findSplitNodeM x y u.1).time).sum + 2 * cs.length ≤
        3 * (cs.map PQTree.nodeCount).sum := by
      have hmap_att : (cs.attach.map fun u ↦ (findSplitNodeM x y u.1).time) =
          cs.map fun c ↦ (findSplitNodeM x y c).time :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hmap_att]
      have hgen : ∀ ds : List (PQTree α),
          (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
          (ds.map fun c ↦ (findSplitNodeM x y c).time).sum + 2 * ds.length ≤
            3 * (ds.map PQTree.nodeCount).sum := by
        intro ds hsub
        induction ds with
        | nil => simp
        | cons c rest ih =>
          have h1 := findSplitNodeM_time_le x y c
          have h2 := ih (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact hgen cs fun c hc ↦ by
        have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega
    omega
  | .qNode cs =>
    rw [findSplitNodeM, PQTree.nodeCount_qNode]
    simp only [mapMTime_time, List.length_attach, add_zero, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time, stepTicks_time]
    have htime : (cs.attach.map fun u ↦ (findSplitNodeM x y u.1).time).sum + 2 * cs.length ≤
        3 * (cs.map PQTree.nodeCount).sum := by
      have hmap_att : (cs.attach.map fun u ↦ (findSplitNodeM x y u.1).time) =
          cs.map fun c ↦ (findSplitNodeM x y c).time :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hmap_att]
      have hgen : ∀ ds : List (PQTree α),
          (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
          (ds.map fun c ↦ (findSplitNodeM x y c).time).sum + 2 * ds.length ≤
            3 * (ds.map PQTree.nodeCount).sum := by
        intro ds hsub
        induction ds with
        | nil => simp
        | cons c rest ih =>
          have h1 := findSplitNodeM_time_le x y c
          have h2 := ih (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact hgen cs fun c hc ↦ by
        have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := hsub c List.mem_cons_self
    first | simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt
          | simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt

/-- Helper invariant for `scanSplitRes`. -/
private theorem scanSplitRes_spec {α : Type} {x y : α}
    (node : PQTree α) (cs : List (PQTree α)) (hch : node.children = cs)
    (hsub_c : ∀ c ∈ cs, c.IsSubtreeOf node)
    (rs : List (SplitRes α)) (hrlen : rs.length = cs.length)
    (hrs : ∀ k (hk : k < cs.length),
      (x ∉ (cs[k]'hk).leavesList → y ∉ (cs[k]'hk).leavesList → rs[k]'(hrlen ▸ hk) = .none) ∧
      (x ∈ (cs[k]'hk).leavesList → y ∉ (cs[k]'hk).leavesList → rs[k]'(hrlen ▸ hk) = .onlyX) ∧
      (x ∉ (cs[k]'hk).leavesList → y ∈ (cs[k]'hk).leavesList → rs[k]'(hrlen ▸ hk) = .onlyY) ∧
      (x ∈ (cs[k]'hk).leavesList → y ∈ (cs[k]'hk).leavesList →
        ∃ (v : PQTree α) (i j : ℕ) (hi : i < v.children.length) (hj : j < v.children.length),
          rs[k]'(hrlen ▸ hk) = .both v i j ∧ v.IsSubtreeOf (cs[k]'hk) ∧ i ≠ j ∧
          x ∈ (v.children[i]'hi).leavesList ∧ y ∈ (v.children[j]'hj).leavesList)) :
    (x ∉ cs.flatMap PQTree.leavesList → y ∉ cs.flatMap PQTree.leavesList →
      scanSplitRes node 0 Option.none Option.none rs = .none) ∧
    (x ∈ cs.flatMap PQTree.leavesList → y ∉ cs.flatMap PQTree.leavesList →
      scanSplitRes node 0 Option.none Option.none rs = .onlyX) ∧
    (x ∉ cs.flatMap PQTree.leavesList → y ∈ cs.flatMap PQTree.leavesList →
      scanSplitRes node 0 Option.none Option.none rs = .onlyY) ∧
    (x ∈ cs.flatMap PQTree.leavesList → y ∈ cs.flatMap PQTree.leavesList →
      ∃ (v : PQTree α) (i j : ℕ) (hi : i < v.children.length) (hj : j < v.children.length),
        scanSplitRes node 0 Option.none Option.none rs = .both v i j ∧ v.IsSubtreeOf node ∧ i ≠ j ∧
        x ∈ (v.children[i]'hi).leavesList ∧ y ∈ (v.children[j]'hj).leavesList) := by
  have hloop : ∀ (m k : ℕ) (_ : cs.length - k = m) (hk : k ≤ cs.length) (ix iy : Option ℕ),
      (∀ i, ix = some i → ∃ hi : i < cs.length, i < k ∧ x ∈ (cs[i]'hi).leavesList) →
      (∀ j, iy = some j → ∃ hj : j < cs.length, j < k ∧ y ∈ (cs[j]'hj).leavesList) →
      (∀ i j, ix = some i → iy = some j → i ≠ j) →
      (ix = Option.none → ∀ (i : ℕ) (hi : i < k), x ∉ (cs[i]'(by omega)).leavesList) →
      (iy = Option.none → ∀ (j : ℕ) (hj : j < k), y ∉ (cs[j]'(by omega)).leavesList) →
      ((∀ (i : ℕ) (hi : i < cs.length), x ∉ (cs[i]'hi).leavesList) →
        (∀ (j : ℕ) (hj : j < cs.length), y ∉ (cs[j]'hj).leavesList) →
        scanSplitRes node k ix iy (rs.drop k) = .none) ∧
      ((∃ (i : ℕ) (hi : i < cs.length), x ∈ (cs[i]'hi).leavesList) →
        (∀ (j : ℕ) (hj : j < cs.length), y ∉ (cs[j]'hj).leavesList) →
        scanSplitRes node k ix iy (rs.drop k) = .onlyX) ∧
      ((∀ (i : ℕ) (hi : i < cs.length), x ∉ (cs[i]'hi).leavesList) →
        (∃ (j : ℕ) (hj : j < cs.length), y ∈ (cs[j]'hj).leavesList) →
        scanSplitRes node k ix iy (rs.drop k) = .onlyY) ∧
      ((∃ (i : ℕ) (hi : i < cs.length), x ∈ (cs[i]'hi).leavesList) →
        (∃ (j : ℕ) (hj : j < cs.length), y ∈ (cs[j]'hj).leavesList) →
        ∃ (v : PQTree α) (i j : ℕ) (hi : i < v.children.length) (hj : j < v.children.length),
          scanSplitRes node k ix iy (rs.drop k) = .both v i j ∧ v.IsSubtreeOf node ∧ i ≠ j ∧
          x ∈ (v.children[i]'hi).leavesList ∧ y ∈ (v.children[j]'hj).leavesList) := by
    intro m
    induction m with
    | zero =>
      intro k hrem hk ix iy hix hiy hne_ij hixn hiyn
      have hdrop : rs.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      unfold scanSplitRes
      refine ⟨fun hnx hny ↦ ?_, fun ⟨i, hi, hxi⟩ hny ↦ ?_, fun hnx ⟨j, hj, hyj⟩ ↦ ?_,
        fun ⟨i, hi, hxi⟩ ⟨j, hj, hyj⟩ ↦ ?_⟩
      · cases ix with
        | none =>
          cases iy with
          | none => rfl
          | some j => obtain ⟨hj, _, hyj⟩ := hiy j rfl; exact absurd hyj (hny j hj)
        | some i => obtain ⟨hi, _, hxi⟩ := hix i rfl; exact absurd hxi (hnx i hi)
      · cases ix with
        | none => exact absurd hxi (hixn rfl i (by omega))
        | some i' =>
          cases iy with
          | none => rfl
          | some j => obtain ⟨hj, _, hyj⟩ := hiy j rfl; exact absurd hyj (hny j hj)
      · cases ix with
        | none =>
          cases iy with
          | none => exact absurd hyj (hiyn rfl j (by omega))
          | some _ => rfl
        | some i => obtain ⟨hi, _, hxi⟩ := hix i rfl; exact absurd hxi (hnx i hi)
      · cases ix with
        | none => exact absurd hxi (hixn rfl i (by omega))
        | some i' =>
          cases iy with
          | none => exact absurd hyj (hiyn rfl j (by omega))
          | some j' =>
            obtain ⟨hi', _, hxi'⟩ := hix i' rfl
            obtain ⟨hj', _, hyj'⟩ := hiy j' rfl
            have hij' := hne_ij i' j' rfl rfl
            exact ⟨node, i', j', hch.symm ▸ hi', hch.symm ▸ hj', rfl, .refl, hij',
              by simp only [hch]; exact hxi', by simp only [hch]; exact hyj'⟩
    | succ m' ih =>
      intro k hrem hk ix iy hix hiy hne_ij hixn hiyn
      have hk_lt : k < cs.length := by omega
      have hdrop : rs.drop k = rs[k]'(hrlen ▸ hk_lt) :: rs.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop]
      obtain ⟨h00, h10, h01, h11⟩ := hrs k hk_lt
      by_cases hx_k : x ∈ (cs[k]'hk_lt).leavesList
      · by_cases hy_k : y ∈ (cs[k]'hk_lt).leavesList
        · obtain ⟨v, i, j, hi, hj, hrb, hvsub, hij, hxv, hyv⟩ := h11 hx_k hy_k
          rw [hrb, scanSplitRes]
          exact ⟨fun hnx _ ↦ absurd hx_k (hnx k hk_lt),
            fun _ hny ↦ absurd hy_k (hny k hk_lt),
            fun hnx _ ↦ absurd hx_k (hnx k hk_lt),
            fun _ _ ↦ ⟨v, i, j, hi, hj, rfl, hvsub.trans (hsub_c _ (List.getElem_mem hk_lt)),
              hij, hxv, hyv⟩⟩
        · rw [h10 hx_k hy_k, scanSplitRes]
          exact ih (k + 1) (by omega) (by omega) (some k) iy
            (fun i heq ↦ by cases heq; exact ⟨hk_lt, by omega, hx_k⟩)
            (fun j heq ↦ by obtain ⟨hj, hjk, hyj⟩ := hiy j heq; exact ⟨hj, by omega, hyj⟩)
            (fun i j heq1 heq2 ↦ by
              cases heq1; obtain ⟨_, hjk, _⟩ := hiy j heq2; omega)
            (fun h ↦ by cases h)
            (fun h j hj ↦ by
              by_cases hjk : j = k
              · subst hjk; exact hy_k
              · exact hiyn h j (by omega))
      · by_cases hy_k : y ∈ (cs[k]'hk_lt).leavesList
        · rw [h01 hx_k hy_k, scanSplitRes]
          exact ih (k + 1) (by omega) (by omega) ix (some k)
            (fun i heq ↦ by obtain ⟨hi, hik, hxi⟩ := hix i heq; exact ⟨hi, by omega, hxi⟩)
            (fun j heq ↦ by cases heq; exact ⟨hk_lt, by omega, hy_k⟩)
            (fun i j heq1 heq2 ↦ by
              cases heq2; obtain ⟨_, hik, _⟩ := hix i heq1; omega)
            (fun h i hi ↦ by
              by_cases hik : i = k
              · subst hik; exact hx_k
              · exact hixn h i (by omega))
            (fun h ↦ by cases h)
        · rw [h00 hx_k hy_k, scanSplitRes]
          exact ih (k + 1) (by omega) (by omega) ix iy
            (fun i heq ↦ by obtain ⟨hi, hik, hxi⟩ := hix i heq; exact ⟨hi, by omega, hxi⟩)
            (fun j heq ↦ by obtain ⟨hj, hjk, hyj⟩ := hiy j heq; exact ⟨hj, by omega, hyj⟩)
            hne_ij
            (fun h i hi ↦ by
              by_cases hik : i = k
              · subst hik; exact hx_k
              · exact hixn h i (by omega))
            (fun h j hj ↦ by
              by_cases hjk : j = k
              · subst hjk; exact hy_k
              · exact hiyn h j (by omega))
  have h0 := hloop cs.length 0 (Nat.sub_zero _) (Nat.zero_le _) Option.none Option.none
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
    (fun _ _ hi ↦ by omega) (fun _ _ hj ↦ by omega)
  rw [List.drop_zero] at h0
  have hmem_iff : ∀ u, u ∈ cs.flatMap PQTree.leavesList ↔
      ∃ (i : ℕ) (hi : i < cs.length), u ∈ (cs[i]'hi).leavesList := fun u ↦ by
    rw [List.mem_flatMap]
    exact ⟨fun ⟨c, hc, hu⟩ ↦ let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hc; ⟨i, hi, heq ▸ hu⟩,
      fun ⟨i, hi, hu⟩ ↦ ⟨cs[i]'hi, List.getElem_mem hi, hu⟩⟩
  refine ⟨fun hx hy ↦ h0.1 (fun i hi h ↦ hx ((hmem_iff x).mpr ⟨i, hi, h⟩))
      (fun j hj h ↦ hy ((hmem_iff y).mpr ⟨j, hj, h⟩)),
    fun hx hy ↦ h0.2.1 ((hmem_iff x).mp hx) (fun j hj h ↦ hy ((hmem_iff y).mpr ⟨j, hj, h⟩)),
    fun hx hy ↦ h0.2.2.1 (fun i hi h ↦ hx ((hmem_iff x).mpr ⟨i, hi, h⟩)) ((hmem_iff y).mp hy),
    fun hx hy ↦ h0.2.2.2 ((hmem_iff x).mp hx) ((hmem_iff y).mp hy)⟩

/-- Exact specification of `findSplitNodeM` on any canonical `Nodup` subtree. -/
theorem findSplitNodeM_spec {α : Type} [DecidableEq α] {x y : α} (hne : x ≠ y)
    {T : PQTree α} (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree) :
    (x ∉ T.leavesList → y ∉ T.leavesList → (findSplitNodeM x y T).ret = .none) ∧
    (x ∈ T.leavesList → y ∉ T.leavesList → (findSplitNodeM x y T).ret = .onlyX) ∧
    (x ∉ T.leavesList → y ∈ T.leavesList → (findSplitNodeM x y T).ret = .onlyY) ∧
    (x ∈ T.leavesList → y ∈ T.leavesList →
      ∃ (v : PQTree α) (i j : ℕ) (hi : i < v.children.length) (hj : j < v.children.length),
        (findSplitNodeM x y T).ret = .both v i j ∧ v.IsSubtreeOf T ∧ i ≠ j ∧
        x ∈ (v.children[i]'hi).leavesList ∧ y ∈ (v.children[j]'hj).leavesList) := by
  match T with
  | .null => exact absurd hcan PQTree.not_isCanonicalSubtree_null
  | .empty => exact absurd hcan PQTree.not_isCanonicalSubtree_empty
  | .leaf a =>
    rw [findSplitNodeM]
    simp only [PQTree.leavesList_leaf, List.mem_singleton, Cslib.Algorithms.Lean.TimeM.ret_bind]
    by_cases hax : a = x
    · subst hax
      simp [hne.symm]
    · by_cases hay : a = y
      · subst hay
        simp [hax, Ne.symm hax]
      · simp [hax, hay, Ne.symm hax, Ne.symm hay]
  | .pNode cs =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    rw [PQTree.leavesList_pNode] at hnd ⊢
    rw [findSplitNodeM]
    simp only [mapMTime_ret, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure]
    refine scanSplitRes_spec (.pNode cs) cs (PQTree.children_pNode cs)
      (fun c hc ↦ .pChild hc .refl)
      (cs.attach.map fun u ↦ (findSplitNodeM x y u.1).ret) (by simp) fun k hk ↦ ?_
    simp only [List.getElem_map, List.getElem_attach]
    exact findSplitNodeM_spec hne (nodup_child_leavesList hnd (List.getElem_mem hk))
      (hcan.2 _ (List.getElem_mem hk))
  | .qNode cs =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    rw [PQTree.leavesList_qNode] at hnd ⊢
    rw [findSplitNodeM]
    simp only [mapMTime_ret, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure]
    refine scanSplitRes_spec (.qNode cs) cs (PQTree.children_qNode cs)
      (fun c hc ↦ .qChild hc .refl)
      (cs.attach.map fun u ↦ (findSplitNodeM x y u.1).ret) (by simp) fun k hk ↦ ?_
    simp only [List.getElem_map, List.getElem_attach]
    exact findSplitNodeM_spec hne (nodup_child_leavesList hnd (List.getElem_mem hk))
      (hcan.2 _ (List.getElem_mem hk))
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hk)
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Fill `arr[a] := some val` for every leaf `a` of `T`, in `O(T.nodeCount)` time. -/
def fillSubtreeIdxM (val : ℕ) :
    PQTree ℕ → Array (Option ℕ) → Cslib.Algorithms.Lean.TimeM ℕ (Array (Option ℕ))
  | .null, arr => do let _ ← stepTick; pure arr
  | .empty, arr => do let _ ← stepTick; pure arr
  | .leaf a, arr => do let _ ← stepTick; pure (arr.set! a (some val))
  | .pNode cs, arr => do
    let _ ← stepTick
    foldMTime (fun ⟨c, _⟩ cur ↦ fillSubtreeIdxM val c cur) cs.attach arr
  | .qNode cs, arr => do
    let _ ← stepTick
    foldMTime (fun ⟨c, _⟩ cur ↦ fillSubtreeIdxM val c cur) cs.attach arr
termination_by T _ => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Lookup helper for `Array (Option ℕ)`. -/
def optAt (arr : Array (Option ℕ)) (i : ℕ) : Option ℕ :=
  (arr[i]?).getD Option.none

/-- Unfolding equation for `optAt`. -/
theorem optAt_eq (arr : Array (Option ℕ)) (i : ℕ) :
    optAt arr i = (arr[i]?).getD Option.none := by rfl

/-- Specification and linear time bound of `fillSubtreeIdxM`. -/
theorem fillSubtreeIdxM_spec (val : ℕ) (T : PQTree ℕ) (arr : Array (Option ℕ)) :
    (fillSubtreeIdxM val T arr).ret.size = arr.size ∧
    (∀ a, a < arr.size →
      optAt (fillSubtreeIdxM val T arr).ret a =
        if a ∈ T.leavesList then some val else optAt arr a) ∧
    (fillSubtreeIdxM val T arr).time + 1 ≤ 2 * T.nodeCount := by
  match T with
  | .null =>
    rw [fillSubtreeIdxM]
    simp [optAt]
  | .empty =>
    rw [fillSubtreeIdxM]
    simp [optAt]
  | .leaf x =>
    rw [fillSubtreeIdxM]
    simp only [Array.size_set!, PQTree.leavesList_leaf, List.mem_singleton, PQTree.nodeCount_leaf,
      add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time]
    refine ⟨trivial, fun a ha ↦ ?_, by omega⟩
    unfold optAt
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hax : a = x
    · subst hax; simp [ha]
    · simp [hax, Ne.symm hax]
  | .pNode cs =>
    rw [fillSubtreeIdxM, PQTree.leavesList_pNode, PQTree.nodeCount_pNode]
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      stepTick_time]
    have hgo : ∀ (l : List {c : PQTree ℕ // c ∈ cs}) (cur : Array (Option ℕ)),
        (foldMTime (fun x a ↦ fillSubtreeIdxM val x.1 a) l cur).ret.size = cur.size ∧
        (∀ a, a < cur.size →
          optAt (foldMTime (fun x a ↦ fillSubtreeIdxM val x.1 a) l cur).ret a =
            if a ∈ (l.map Subtype.val).flatMap PQTree.leavesList then some val else optAt cur a) ∧
        (foldMTime (fun x a ↦ fillSubtreeIdxM val x.1 a) l cur).time ≤
          2 * ((l.map Subtype.val).map PQTree.nodeCount).sum := by
      intro l cur
      induction l generalizing cur with
      | nil => simp [foldMTime]
      | cons x rest ih =>
        obtain ⟨c, hc⟩ := x
        rw [foldMTime]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
          stepTick_time]
        obtain ⟨h1s, h1g, h1t⟩ := fillSubtreeIdxM_spec val c cur
        obtain ⟨h2s, h2g, h2t⟩ := ih (fillSubtreeIdxM val c cur).ret
        refine ⟨h2s.trans h1s, fun a ha ↦ ?_, ?_⟩
        · rw [h2g a (h1s.symm ▸ ha), h1g a ha]
          simp only [List.map_cons, List.flatMap_cons, List.mem_append]
          by_cases h1 : a ∈ c.leavesList <;>
            by_cases h2 : a ∈ (rest.map Subtype.val).flatMap PQTree.leavesList <;>
            simp only [h1, h2, or_true, or_false, ↓reduceIte]
        · simp only [List.map_cons, List.sum_cons]; omega
    obtain ⟨hs, hg, ht⟩ := hgo cs.attach arr
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    rw [hmap_val] at hg ht
    exact ⟨hs, hg, by omega⟩
  | .qNode cs =>
    rw [fillSubtreeIdxM, PQTree.leavesList_qNode, PQTree.nodeCount_qNode]
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      stepTick_time]
    have hgo : ∀ (l : List {c : PQTree ℕ // c ∈ cs}) (cur : Array (Option ℕ)),
        (foldMTime (fun x a ↦ fillSubtreeIdxM val x.1 a) l cur).ret.size = cur.size ∧
        (∀ a, a < cur.size →
          optAt (foldMTime (fun x a ↦ fillSubtreeIdxM val x.1 a) l cur).ret a =
            if a ∈ (l.map Subtype.val).flatMap PQTree.leavesList then some val else optAt cur a) ∧
        (foldMTime (fun x a ↦ fillSubtreeIdxM val x.1 a) l cur).time ≤
          2 * ((l.map Subtype.val).map PQTree.nodeCount).sum := by
      intro l cur
      induction l generalizing cur with
      | nil => simp [foldMTime]
      | cons x rest ih =>
        obtain ⟨c, hc⟩ := x
        rw [foldMTime]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
          stepTick_time]
        obtain ⟨h1s, h1g, h1t⟩ := fillSubtreeIdxM_spec val c cur
        obtain ⟨h2s, h2g, h2t⟩ := ih (fillSubtreeIdxM val c cur).ret
        refine ⟨h2s.trans h1s, fun a ha ↦ ?_, ?_⟩
        · rw [h2g a (h1s.symm ▸ ha), h1g a ha]
          simp only [List.map_cons, List.flatMap_cons, List.mem_append]
          by_cases h1 : a ∈ c.leavesList <;>
            by_cases h2 : a ∈ (rest.map Subtype.val).flatMap PQTree.leavesList <;>
            simp only [h1, h2, or_true, or_false, ↓reduceIte]
        · simp only [List.map_cons, List.sum_cons]; omega
    obtain ⟨hs, hg, ht⟩ := hgo cs.attach arr
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    rw [hmap_val] at hg ht
    exact ⟨hs, hg, by omega⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Loop helper filling each child `cs[k]` with `some k`. -/
def fillChildrenIdxM :
    ℕ → List (PQTree ℕ) → Array (Option ℕ) → Cslib.Algorithms.Lean.TimeM ℕ (Array (Option ℕ))
  | _, [], arr => pure arr
  | k, c :: rest, arr => do
    let _ ← stepTick
    let arr₁ ← fillSubtreeIdxM k c arr
    fillChildrenIdxM (k + 1) rest arr₁

/-- Build an array of size `n` mapping each leaf `a < n` of `μ` to the index `k` of the child
of `μ` containing `a`, in `O(n + μ.nodeCount)` time. -/
def childIndexArrayM (n : ℕ) (μ : PQTree ℕ) : Cslib.Algorithms.Lean.TimeM ℕ (Array (Option ℕ)) := do
  let _ ← stepTicks (n + 1)
  fillChildrenIdxM 0 μ.children (Array.replicate n Option.none)

/-- Exact specification and linear time bound for `childIndexArrayM`. -/
theorem childIndexArrayM_spec (n : ℕ) (μ : PQTree ℕ) (hnd : μ.leavesList.Nodup) :
    (childIndexArrayM n μ).ret.size = n ∧
    (∀ a, a < n → ∀ k (hk : k < μ.children.length),
      a ∈ (μ.children[k]'hk).leavesList → optAt (childIndexArrayM n μ).ret a = some k) ∧
    (∀ a, a < n → (∀ c ∈ μ.children, a ∉ c.leavesList) →
      optAt (childIndexArrayM n μ).ret a = Option.none) ∧
    (childIndexArrayM n μ).time ≤ n + 2 * μ.nodeCount := by
  have hgo : ∀ (k : ℕ) (ds : List (PQTree ℕ)) (arr : Array (Option ℕ)),
      (ds.flatMap PQTree.leavesList).Nodup →
      (fillChildrenIdxM k ds arr).ret.size = arr.size ∧
      (∀ a, a < arr.size →
        (∀ j (hj : j < ds.length), a ∈ (ds[j]'hj).leavesList →
          optAt (fillChildrenIdxM k ds arr).ret a = some (k + j)) ∧
        ((∀ c ∈ ds, a ∉ c.leavesList) →
          optAt (fillChildrenIdxM k ds arr).ret a = optAt arr a)) ∧
      (fillChildrenIdxM k ds arr).time ≤ 2 * (ds.map PQTree.nodeCount).sum := by
    intro k ds arr hds_nd
    induction ds generalizing k arr with
    | nil =>
      refine ⟨rfl, fun a _ ↦ ⟨fun j hj ↦ by simp at hj, fun _ ↦ rfl⟩, ?_⟩
      simp [fillChildrenIdxM]
    | cons c rest ih =>
      rw [List.flatMap_cons, List.nodup_append] at hds_nd
      rw [fillChildrenIdxM]
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
        stepTick_time]
      obtain ⟨h1s, h1g, h1t⟩ := fillSubtreeIdxM_spec k c arr
      obtain ⟨h2s, h2g, h2t⟩ := ih (k + 1) (fillSubtreeIdxM k c arr).ret hds_nd.2.1
      refine ⟨h2s.trans h1s, fun a ha ↦ ⟨fun j hj haj ↦ ?_, fun hnot ↦ ?_⟩, ?_⟩
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at haj
          have hnot_rest : ∀ d ∈ rest, a ∉ d.leavesList := fun d hd had ↦
            hds_nd.2.2 a haj a (List.mem_flatMap.mpr ⟨d, hd, had⟩) rfl
          rw [(h2g a (h1s.symm ▸ ha)).2 hnot_rest, h1g a ha, Nat.add_zero]
          simp only [haj, ↓reduceIte]
        | succ j' =>
          simp only [List.getElem_cons_succ] at haj
          have h := (h2g a (h1s.symm ▸ ha)).1 j' (Nat.lt_of_succ_lt_succ hj) haj
          rw [h]; congr 1; omega
      · have hnot_c : a ∉ c.leavesList := hnot c List.mem_cons_self
        have hnot_r : ∀ d ∈ rest, a ∉ d.leavesList := fun d hd ↦ hnot d (List.mem_cons_of_mem _ hd)
        rw [(h2g a (h1s.symm ▸ ha)).2 hnot_r, h1g a ha]
        simp only [hnot_c, ↓reduceIte]
      · simp only [List.map_cons, List.sum_cons]; omega
  rw [childIndexArrayM]
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
    stepTicks_time]
  have hch_nd : (μ.children.flatMap PQTree.leavesList).Nodup := by
    cases μ with
    | null | empty | leaf _ => simp
    | pNode cs => simpa [PQTree.leavesList_pNode] using hnd
    | qNode cs => simpa [PQTree.leavesList_qNode] using hnd
  obtain ⟨hs, hg, ht⟩ := hgo 0 μ.children (Array.replicate n Option.none) hch_nd
  have hrep_sz : (Array.replicate n (Option.none : Option ℕ)).size = n := Array.size_replicate
  have hrep_get : ∀ a, a < n → optAt (Array.replicate n Option.none) a = Option.none :=
    fun a ha ↦ by simp [optAt, ha]
  have hcost : 2 * (μ.children.map PQTree.nodeCount).sum + 1 ≤ 2 * μ.nodeCount := by
    cases μ with
    | null | empty | leaf _ => simp
    | pNode cs => simp only [PQTree.children_pNode, PQTree.nodeCount_pNode]; omega
    | qNode cs => simp only [PQTree.children_qNode, PQTree.nodeCount_qNode]; omega
  refine ⟨hs.trans hrep_sz, fun a ha k hk hak ↦ ?_, fun a ha hnot ↦ ?_, by omega⟩
  · simpa using (hg a (hrep_sz.symm ▸ ha)).1 k hk hak
  · rw [(hg a (hrep_sz.symm ▸ ha)).2 hnot, hrep_get a ha]

end Papers.arxiv_2502_16621
