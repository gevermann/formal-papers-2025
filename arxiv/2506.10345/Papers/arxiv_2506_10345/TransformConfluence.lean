module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Moe T. Wynn, Sander J. J.
   Leemans, "Technical Report with Proofs for A Full Picture in Conformance Checking:
   Efficiently Summarizing All Optimal Alignments", arXiv:2506.10345 (v1),
   https://arxiv.org/abs/2506.10345v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10345.Transform

/-!
# Confluence of Transformation Rules up to Parallel Skip Swaps

This module proves that any two `ModelTransformStepAt`-normal forms of the same mix execution
`u ∈ MixLangAt N pref` are related by `SkipParallelPermAt N pref` (adjacent swaps of parallel
model steps where at least one swapped step is a `.skip` step). This establishes the genuine,
non-circular coincidence property for the set $\mathcal{C}(\gamma)$ of corresponding skip
alignments in Lemma 13 under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2506_10345.skipParallelPermAt_of_hasNormalForm_modelTransformStepAt`:
  structural confluence of `ModelTransformStepAt N pref` up to `SkipParallelPermAt N pref`.
* `Papers.arxiv_2506_10345.skipParallelPerm_of_hasNormalForm_modelTransformStep`:
  root-level specialization proving `SkipParallelPerm N w₁ w₂` for any two `ModelTransformStep N`
  normal forms of `u ∈ MixLang N`.

## Source correspondence
* `sections/proofs.tex` (foundation for `\label{lem:unique}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2506_10345

variable {A : Type*}

/-! ### 1. Unique Sub-Block Decomposition Helpers -/

private lemma not_prefix_of_diff_branch {pref p : BlockAddr} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (h₁ : pref ++ [b₁] <+: p) (h₂ : pref ++ [b₂] <+: p) : False := by
  rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
  have heq : [b₁] ++ r₁ = [b₂] ++ r₂ :=
    @List.append_cancel_left _ pref _ _ (by simpa [List.append_assoc] using hr₁.trans hr₂.symm)
  exact hb (List.cons.inj heq).1

private lemma exists_cons_of_one_le_length {α : Type*} {l : List α} (h : 1 ≤ l.length) :
    ∃ x xs, l = x :: xs :=
  match l, h with
  | x :: xs, _ => ⟨x, xs, rfl⟩

private lemma eq_of_append_branch_split {pref : BlockAddr} {b : Bool}
    {u u' r r' : List (ModelStep A)}
    (hu : ∀ m ∈ u, pref ++ [b] <+: m.addr) (hu' : ∀ m ∈ u', pref ++ [b] <+: m.addr)
    (hr : r = [] ∨ ∃ x r₁, r = x :: r₁ ∧ pref ++ [!b] <+: x.addr)
    (hr' : r' = [] ∨ ∃ y r₁', r' = y :: r₁' ∧ pref ++ [!b] <+: y.addr)
    (heq : u ++ r = u' ++ r') : u = u' ∧ r = r' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact ⟨rfl, by simpa using heq⟩
    | cons y u'' =>
      simp only [List.nil_append, List.cons_append] at heq
      rcases hr with rfl | ⟨x, r₁, rfl, hx⟩
      · cases heq
      · rcases List.cons.inj heq with ⟨rfl, _⟩
        exact False.elim (not_prefix_of_diff_branch (by cases b <;> decide)
          (hu' x List.mem_cons_self) hx)
  | cons x u'' ih =>
    cases u' with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      rcases hr' with rfl | ⟨y, r₁', rfl, hy⟩
      · cases heq
      · rcases List.cons.inj heq with ⟨rfl, _⟩
        exact False.elim (not_prefix_of_diff_branch (by cases b <;> decide)
          (hu x List.mem_cons_self) hy)
    | cons y u''' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      rcases ih (fun m hm ↦ hu m (List.mem_cons_of_mem _ hm))
        (fun m hm ↦ hu' m (List.mem_cons_of_mem _ hm)) heq' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma seq_decomp_unique {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₁ v₁ u₂ v₂ : List (ModelStep A)}
    (hu₁ : u₁ ∈ MixLangAt N₁ (pref ++ [false])) (hv₁ : v₁ ∈ MixLangAt N₁ (pref ++ [false]))
    (hu₂ : u₂ ∈ MixLangAt N₂ (pref ++ [true])) (hv₂ : v₂ ∈ MixLangAt N₂ (pref ++ [true]))
    (heq : u₁ ++ u₂ = v₁ ++ v₂) : u₁ = v₁ ∧ u₂ = v₂ := by
  have hne₂ := one_le_length_of_mem_mixLangAt hu₂
  have hne₂' := one_le_length_of_mem_mixLangAt hv₂
  cases u₂ with
  | nil => simp at hne₂
  | cons x r₁ =>
    cases v₂ with
    | nil => simp at hne₂'
    | cons y r₁' =>
      exact eq_of_append_branch_split (b := false)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hu₁ hm)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hv₁ hm)
        (Or.inr ⟨x, r₁, rfl, prefix_addr_of_mem_mixLangAt hu₂ List.mem_cons_self⟩)
        (Or.inr ⟨y, r₁', rfl, prefix_addr_of_mem_mixLangAt hv₂ List.mem_cons_self⟩) heq

private lemma and_decomp_unique {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₁ v₁ u₂ v₂ w : List (ModelStep A)}
    (hu₁ : u₁ ∈ MixLangAt N₁ (pref ++ [false])) (hv₁ : v₁ ∈ MixLangAt N₁ (pref ++ [false]))
    (hu₂ : u₂ ∈ MixLangAt N₂ (pref ++ [true])) (hv₂ : v₂ ∈ MixLangAt N₂ (pref ++ [true]))
    (hw₁ : IsInterleaving u₁ u₂ w) (hw₂ : IsInterleaving v₁ v₂ w) : u₁ = v₁ ∧ u₂ = v₂ := by
  let pF : ModelStep A → Bool := fun m ↦ (pref ++ [false]).isPrefixOf m.addr
  have hF : ∀ {N' : SBWFNet A} {u : List (ModelStep A)}, u ∈ MixLangAt N' (pref ++ [false]) →
      ∀ m ∈ u, pF m = true := fun hu m hm ↦
    List.isPrefixOf_iff_prefix.mpr (prefix_addr_of_mem_mixLangAt hu hm)
  have hT : ∀ {N' : SBWFNet A} {u : List (ModelStep A)}, u ∈ MixLangAt N' (pref ++ [true]) →
      ∀ m ∈ u, pF m = false := fun hu m hm ↦ by
    cases h : pF m
    · rfl
    · exact False.elim (not_prefix_of_diff_branch Bool.false_ne_true
        (List.isPrefixOf_iff_prefix.mp h) (prefix_addr_of_mem_mixLangAt hu hm))
  have h1 : u₁ = v₁ :=
    (hw₁.filter_left pF (hF hu₁) (hT hu₂)).symm.trans (hw₂.filter_left pF (hF hv₁) (hT hv₂))
  let pT : ModelStep A → Bool := fun m ↦ (pref ++ [true]).isPrefixOf m.addr
  have hT' : ∀ {N' : SBWFNet A} {u : List (ModelStep A)}, u ∈ MixLangAt N' (pref ++ [true]) →
      ∀ m ∈ u, pT m = true := fun hu m hm ↦
    List.isPrefixOf_iff_prefix.mpr (prefix_addr_of_mem_mixLangAt hu hm)
  have hF' : ∀ {N' : SBWFNet A} {u : List (ModelStep A)}, u ∈ MixLangAt N' (pref ++ [false]) →
      ∀ m ∈ u, pT m = false := fun hu m hm ↦ by
    cases h : pT m
    · rfl
    · exact False.elim (not_prefix_of_diff_branch Bool.false_ne_true
        (prefix_addr_of_mem_mixLangAt hu hm) (List.isPrefixOf_iff_prefix.mp h))
  have h2 : u₂ = v₂ :=
    (hw₁.filter_right pT (hF' hu₁) (hT' hu₂)).symm.trans (hw₂.filter_right pT (hF' hv₁) (hT' hv₂))
  exact ⟨h1, h2⟩

private lemma loop_decomp_unique {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₀ u₀' : List (ModelStep A)}
    {pairs pairs' : List (List (ModelStep A) × List (ModelStep A))}
    (hu₀ : u₀ ∈ MixLangAt N₁ (pref ++ [false])) (hu₀' : u₀' ∈ MixLangAt N₁ (pref ++ [false]))
    (hp : MixPairs N₁ N₂ pref pairs) (hp' : MixPairs N₁ N₂ pref pairs')
    (heq : u₀ ++ loopFlat pairs = u₀' ++ loopFlat pairs') :
    u₀ = u₀' ∧ pairs = pairs' := by
  induction pairs generalizing u₀ u₀' pairs' with
  | nil =>
    cases pairs' with
    | nil => simpa using heq
    | cons p' rest' =>
      have hv' := (hp' p' List.mem_cons_self).1
      rcases exists_cons_of_one_le_length (one_le_length_of_mem_mixLangAt hv') with ⟨y, ys, hy⟩
      have hsplit := eq_of_append_branch_split (b := false)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hu₀ hm)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hu₀' hm)
        (Or.inl rfl)
        (Or.inr ⟨y, ys ++ p'.2 ++ loopFlat rest',
          by simp [List.flatMap_cons, hy, List.append_assoc],
          prefix_addr_of_mem_mixLangAt hv' (by simp [hy])⟩) heq
      have hnil := hsplit.2
      simp [List.flatMap_cons, hy] at hnil
  | cons p rest ih =>
    have hv := (hp p List.mem_cons_self).1
    have hu₁ := (hp p List.mem_cons_self).2
    have hrest : MixPairs N₁ N₂ pref rest := fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    rcases exists_cons_of_one_le_length (one_le_length_of_mem_mixLangAt hv) with ⟨x, xs, hx⟩
    cases pairs' with
    | nil =>
      have hsplit := eq_of_append_branch_split (b := false)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hu₀ hm)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hu₀' hm)
        (Or.inr ⟨x, xs ++ p.2 ++ loopFlat rest,
          by simp [List.flatMap_cons, hx, List.append_assoc],
          prefix_addr_of_mem_mixLangAt hv (by simp [hx])⟩)
        (Or.inl rfl) heq
      have hnil := hsplit.2
      simp [List.flatMap_cons, hx] at hnil
    | cons p' rest' =>
      have hv' := (hp' p' List.mem_cons_self).1
      have hu₁' := (hp' p' List.mem_cons_self).2
      have hrest' : MixPairs N₁ N₂ pref rest' := fun q hq ↦ hp' q (List.mem_cons_of_mem _ hq)
      rcases exists_cons_of_one_le_length (one_le_length_of_mem_mixLangAt hv') with ⟨y, ys, hy⟩
      have hsplit1 := eq_of_append_branch_split (b := false)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hu₀ hm)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hu₀' hm)
        (Or.inr ⟨x, xs ++ p.2 ++ loopFlat rest,
          by simp [List.flatMap_cons, hx, List.append_assoc],
          prefix_addr_of_mem_mixLangAt hv (by simp [hx])⟩)
        (Or.inr ⟨y, ys ++ p'.2 ++ loopFlat rest',
          by simp [List.flatMap_cons, hy, List.append_assoc],
          prefix_addr_of_mem_mixLangAt hv' (by simp [hy])⟩) heq
      rcases hsplit1 with ⟨rfl, htail⟩
      rcases exists_cons_of_one_le_length (one_le_length_of_mem_mixLangAt hu₁) with ⟨a, as, ha⟩
      rcases exists_cons_of_one_le_length (one_le_length_of_mem_mixLangAt hu₁') with ⟨b, bs, hb⟩
      have htail' : p.1 ++ (p.2 ++ loopFlat rest) = p'.1 ++ (p'.2 ++ loopFlat rest') := by
        simpa [List.flatMap_cons, List.append_assoc] using htail
      have hsplit2 := eq_of_append_branch_split (b := true)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hv hm)
        (fun m hm ↦ prefix_addr_of_mem_mixLangAt hv' hm)
        (Or.inr ⟨a, as ++ loopFlat rest, by simp [ha],
          prefix_addr_of_mem_mixLangAt hu₁ (by simp [ha])⟩)
        (Or.inr ⟨b, bs ++ loopFlat rest', by simp [hb],
          prefix_addr_of_mem_mixLangAt hu₁' (by simp [hb])⟩) htail'
      rcases hsplit2 with ⟨hv_eq, htail2⟩
      rcases ih hu₁ hu₁' hrest hrest' htail2 with ⟨hu₁_eq, hrest_eq⟩
      rcases p with ⟨pv, pu⟩; rcases p' with ⟨pv', pu'⟩
      simp only at hv_eq hu₁_eq
      subst hv_eq hu₁_eq hrest_eq
      exact ⟨rfl, rfl⟩

private lemma eq_root_skip_of_hasNormalForm_of_syncCount_zero {N : SBWFNet A} {pref : BlockAddr}
    {u w : List (ModelStep A)} (hu : u ∈ MixLangAt N pref)
    (h : Relation.HasNormalForm (ModelTransformStepAt N pref) u w) (h0 : syncCount u = 0) :
    w = [.skip pref] := by
  rcases reflTransGen_modelTransformStepAt_properties hu h.1 with ⟨hw_mix, _, hsync⟩
  have hw_skip := mem_skipLangAt_of_isNormalForm_modelTransformStepAt hw_mix h.2
  rcases eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt hw_skip with hEq | hpos
  · exact hEq
  · omega

/-! ### 2. Parallel Interleaving Swap Lemmas for `.and` -/

private lemma skipParallelPermAt_move_left_past {N : SBWFNet A} {pref : BlockAddr}
    (pre aPre suf : List (ModelStep A)) (y : ModelStep A) (hy : y.isSync = false)
    (hpar : ∀ m ∈ aPre, AreParallelAt N pref m.addr y.addr) :
    SkipParallelPermAt N pref (pre ++ aPre ++ [y] ++ suf) (pre ++ [y] ++ aPre ++ suf) := by
  induction aPre generalizing pre with
  | nil => simp [SkipParallelPermAt.refl]
  | cons x rest ih =>
    have h1 := ih (pre ++ [x]) (fun m hm ↦ hpar m (List.mem_cons_of_mem _ hm))
    have h2 : SkipParallelSwapAt N pref (pre ++ [x, y] ++ (rest ++ suf))
        (pre ++ [y, x] ++ (rest ++ suf)) :=
      .swap pre (rest ++ suf) x y (hpar x List.mem_cons_self) (Or.inr hy)
    have h1' : SkipParallelPermAt N pref
        (pre ++ (x :: rest) ++ [y] ++ suf) (pre ++ [x, y] ++ (rest ++ suf)) := by
      simpa [List.append_assoc] using h1
    exact h1'.tail (by simpa [List.append_assoc] using h2)

private lemma skipParallelPermAt_move_right_past {N : SBWFNet A} {pref : BlockAddr}
    (pre bMid suf : List (ModelStep A)) (x : ModelStep A) (hx : x.isSync = false)
    (hpar : ∀ m ∈ bMid, AreParallelAt N pref x.addr m.addr) :
    SkipParallelPermAt N pref (pre ++ [x] ++ bMid ++ suf) (pre ++ bMid ++ [x] ++ suf) :=
  (skipParallelPermAt_move_left_past pre bMid suf x hx
    (fun m hm ↦ (hpar m hm).symm)).symm

private lemma interleaving_extract_right_head {α : Type*} {a b w : List α} {y : α}
    (h : IsInterleaving a (y :: b) w) :
    ∃ aPre aSuf wRest, a = aPre ++ aSuf ∧ w = aPre ++ [y] ++ wRest ∧
      IsInterleaving aSuf b wRest ∧ IsInterleaving a b (aPre ++ wRest) := by
  generalize hb : y :: b = b' at h
  induction h generalizing b with
  | nil => cases hb
  | left x h' ih =>
    rcases ih hb with ⟨aPre, aSuf, wRest, rfl, rfl, hsuf, hint⟩
    exact ⟨x :: aPre, aSuf, wRest, rfl, by simp [List.append_assoc], hsuf, .left x hint⟩
  | right y' h' _ =>
    rcases List.cons.inj hb with ⟨rfl, rfl⟩
    exact ⟨[], _, _, rfl, by simp, h', h'⟩

private lemma interleaving_append_right_prefix {α : Type*} (bMid : List α)
    {u bSuf w : List α} (h : IsInterleaving u bSuf w) :
    IsInterleaving u (bMid ++ bSuf) (bMid ++ w) := by
  induction bMid with
  | nil => exact h
  | cons y rest ih => exact .right y ih

private lemma skipParallelPermAt_of_same_interleaving (N₁ N₂ : SBWFNet A) {pref : BlockAddr} :
    ∀ (n : ℕ) {a b w₁ w₂ : List (ModelStep A)},
      a.length + b.length = n →
      (∀ m ∈ a, pref ++ [false] <+: m.addr) → (∀ m ∈ b, pref ++ [true] <+: m.addr) →
      IsInterleaving a b w₁ → IsInterleaving a b w₂ →
      w₁.filter ModelStep.isSync = w₂.filter ModelStep.isSync →
      SkipParallelPermAt (.and N₁ N₂) pref w₁ w₂
  | 0, a, b, w₁, w₂, hlen, _, _, h₁, h₂, _ => by
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha hb; cases h₁; cases h₂; exact SkipParallelPermAt.refl _
  | n + 1, _, _, _, _, hlen, ha, hb, h₁, h₂, hsync => by
    match h₁, h₂ with
    | .nil, _ => simp at hlen
    | @IsInterleaving.left _ x a' b w₁' h₁', @IsInterleaving.left _ _ _ _ w₂' h₂' =>
      have hsync' : w₁'.filter ModelStep.isSync = w₂'.filter ModelStep.isSync := by
        cases hx : x.isSync <;> simpa [List.filter_cons, hx] using hsync
      have ih := skipParallelPermAt_of_same_interleaving N₁ N₂ n
        (by simp only [List.length_cons] at hlen ⊢; omega)
        (fun m hm ↦ ha m (List.mem_cons_of_mem _ hm)) hb h₁' h₂' hsync'
      simpa using ih.append_left [x]
    | @IsInterleaving.right _ y a b' w₁' h₁', @IsInterleaving.right _ _ _ _ w₂' h₂' =>
      have hsync' : w₁'.filter ModelStep.isSync = w₂'.filter ModelStep.isSync := by
        cases hy : y.isSync <;> simpa [List.filter_cons, hy] using hsync
      have ih := skipParallelPermAt_of_same_interleaving N₁ N₂ n
        (by simp only [List.length_cons] at hlen ⊢; omega)
        ha (fun m hm ↦ hb m (List.mem_cons_of_mem _ hm)) h₁' h₂' hsync'
      simpa using ih.append_left [y]
    | @IsInterleaving.left _ x a' (y :: b') w₁' h₁',
      @IsInterleaving.right _ _ _ _ w₂' h₂' =>
      by_cases hy : y.isSync = false
      · rcases interleaving_extract_right_head (.left x h₁') with
          ⟨aPre, _, wRest, ha_eq, hw₁_eq, _, hint₁⟩
        have hmove := skipParallelPermAt_move_left_past (N := .and N₁ N₂) (pref := pref)
          [] aPre wRest y hy (fun m hm ↦ areParallelAt_and_branches N₁ N₂ pref m.addr y.addr
            (ha m (by rw [ha_eq]; exact List.mem_append_left _ hm)) (hb y List.mem_cons_self))
        simp only [List.nil_append, List.singleton_append] at hmove
        have hfilt_eq := hmove.filter_isSync_eq
        rw [← hw₁_eq] at hfilt_eq
        have hsync_y : (y :: (aPre ++ wRest)).filter ModelStep.isSync =
            (y :: w₂').filter ModelStep.isSync := hfilt_eq.symm.trans hsync
        have hsync' : (aPre ++ wRest).filter ModelStep.isSync =
            w₂'.filter ModelStep.isSync := by
          simpa [List.filter_cons, hy] using hsync_y
        have ih := skipParallelPermAt_of_same_interleaving N₁ N₂ n
          (by simp only [List.length_cons] at hlen ⊢; omega)
          ha (fun m hm ↦ hb m (List.mem_cons_of_mem _ hm)) hint₁ h₂' hsync'
        rw [hw₁_eq]
        exact hmove.trans (by simpa using ih.append_left [y])
      · have hy_true : y.isSync = true := Bool.eq_true_of_not_eq_false hy
        have hx : x.isSync = false := by
          cases hx' : x.isSync
          · rfl
          · simp only [List.filter_cons, hx', hy_true, ↓reduceIte, List.cons.injEq] at hsync
            exact False.elim (not_prefix_of_diff_branch Bool.false_ne_true
              (ha x List.mem_cons_self) (hsync.1 ▸ hb y List.mem_cons_self))
        rcases interleaving_extract_right_head (IsInterleaving.right y h₂').symm with
          ⟨bPre, _, wRest, hb_eq, hw₂_eq, _, hint₂⟩
        have hmove := skipParallelPermAt_move_left_past (N := .and N₁ N₂) (pref := pref)
          [] bPre wRest x hx (fun m hm ↦ (areParallelAt_and_branches N₁ N₂ pref x.addr m.addr
            (ha x List.mem_cons_self)
            (hb m (by rw [hb_eq]; exact List.mem_append_left _ hm))).symm)
        simp only [List.nil_append, List.singleton_append] at hmove
        have hfilt_eq := hmove.filter_isSync_eq
        rw [← hw₂_eq] at hfilt_eq
        have hsync_x : (x :: w₁').filter ModelStep.isSync =
            (x :: (bPre ++ wRest)).filter ModelStep.isSync := hsync.trans hfilt_eq
        have hsync' : w₁'.filter ModelStep.isSync =
            (bPre ++ wRest).filter ModelStep.isSync := by
          simpa [List.filter_cons, hx] using hsync_x
        have ih := skipParallelPermAt_of_same_interleaving N₁ N₂ n
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (fun m hm ↦ ha m (List.mem_cons_of_mem _ hm)) hb h₁' hint₂.symm hsync'
        rw [hw₂_eq]
        exact SkipParallelPermAt.trans (by simpa using ih.append_left [x]) hmove.symm
    | @IsInterleaving.right _ y (x :: a') b' w₁' h₁',
      @IsInterleaving.left _ _ _ _ w₂' h₂' =>
      by_cases hx : x.isSync = false
      · rcases interleaving_extract_right_head (IsInterleaving.right y h₁').symm with
          ⟨bPre, _, wRest, hb_eq, hw₁_eq, _, hint₁⟩
        have hmove := skipParallelPermAt_move_left_past (N := .and N₁ N₂) (pref := pref)
          [] bPre wRest x hx (fun m hm ↦ (areParallelAt_and_branches N₁ N₂ pref x.addr m.addr
            (ha x List.mem_cons_self)
            (hb m (by rw [hb_eq]; exact List.mem_append_left _ hm))).symm)
        simp only [List.nil_append, List.singleton_append] at hmove
        have hfilt_eq := hmove.filter_isSync_eq
        rw [← hw₁_eq] at hfilt_eq
        have hsync_x : (x :: (bPre ++ wRest)).filter ModelStep.isSync =
            (x :: w₂').filter ModelStep.isSync := hfilt_eq.symm.trans hsync
        have hsync' : (bPre ++ wRest).filter ModelStep.isSync =
            w₂'.filter ModelStep.isSync := by
          simpa [List.filter_cons, hx] using hsync_x
        have ih := skipParallelPermAt_of_same_interleaving N₁ N₂ n
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (fun m hm ↦ ha m (List.mem_cons_of_mem _ hm)) hb hint₁.symm h₂' hsync'
        rw [hw₁_eq]
        exact hmove.trans (by simpa using ih.append_left [x])
      · have hx_true : x.isSync = true := Bool.eq_true_of_not_eq_false hx
        have hy : y.isSync = false := by
          cases hy' : y.isSync
          · rfl
          · simp only [List.filter_cons, hy', hx_true, ↓reduceIte, List.cons.injEq] at hsync
            exact False.elim (not_prefix_of_diff_branch Bool.false_ne_true
              (hsync.1 ▸ ha x List.mem_cons_self) (hb y List.mem_cons_self))
        rcases interleaving_extract_right_head (.left x h₂') with
          ⟨aPre, _, wRest, ha_eq, hw₂_eq, _, hint₂⟩
        have hmove := skipParallelPermAt_move_left_past (N := .and N₁ N₂) (pref := pref)
          [] aPre wRest y hy (fun m hm ↦ areParallelAt_and_branches N₁ N₂ pref m.addr y.addr
            (ha m (by rw [ha_eq]; exact List.mem_append_left _ hm)) (hb y List.mem_cons_self))
        simp only [List.nil_append, List.singleton_append] at hmove
        have hfilt_eq := hmove.filter_isSync_eq
        rw [← hw₂_eq] at hfilt_eq
        have hsync_y : (y :: w₁').filter ModelStep.isSync =
            (y :: (aPre ++ wRest)).filter ModelStep.isSync := hsync.trans hfilt_eq
        have hsync' : w₁'.filter ModelStep.isSync =
            (aPre ++ wRest).filter ModelStep.isSync := by
          simpa [List.filter_cons, hy] using hsync_y
        have ih := skipParallelPermAt_of_same_interleaving N₁ N₂ n
          (by simp only [List.length_cons] at hlen ⊢; omega)
          ha (fun m hm ↦ hb m (List.mem_cons_of_mem _ hm)) h₁' hint₂ hsync'
        rw [hw₂_eq]
        exact SkipParallelPermAt.trans (by simpa using ih.append_left [y]) hmove.symm

private lemma interleaving_extract_pair_left {α : Type*}
    {pre₁ suf₁ b w : List α} {m₁ m₂ : α}
    (h : IsInterleaving (pre₁ ++ [m₁, m₂] ++ suf₁) b w) :
    ∃ wPre bMid wSuf,
      (∀ y ∈ bMid, y ∈ b) ∧
      w = wPre ++ [m₁] ++ bMid ++ [m₂] ++ wSuf ∧
      IsInterleaving (pre₁ ++ [m₂, m₁] ++ suf₁) b (wPre ++ bMid ++ [m₂, m₁] ++ wSuf) ∧
      IsInterleaving (pre₁ ++ [m₂, m₁] ++ suf₁) b (wPre ++ [m₂, m₁] ++ bMid ++ wSuf) := by
  induction pre₁ generalizing b w with
  | nil =>
    simp only [List.nil_append, List.cons_append] at h ⊢
    generalize ha : m₁ :: m₂ :: suf₁ = a at h
    induction h generalizing suf₁ with
    | nil => cases ha
    | right y _ ih =>
      rcases ih ha with ⟨wPre, bMid, wSuf, hbMid, rfl, hR, hL⟩
      exact ⟨y :: wPre, bMid, wSuf, fun z hz ↦ List.mem_cons_of_mem y (hbMid z hz),
        by simp [List.append_assoc], .right y hR, .right y hL⟩
    | left x h1 _ =>
      rcases List.cons.inj ha with ⟨rfl, rfl⟩
      rcases interleaving_extract_right_head h1.symm with ⟨bMid, bSuf, wSuf, hb_eq, hw1, hsuf, _⟩
      refine ⟨[], bMid, wSuf, fun z hz ↦ by rw [hb_eq]; exact List.mem_append_left _ hz,
        by simp [hw1, List.append_assoc], ?_, ?_⟩
      · rw [hb_eq]
        simpa [List.append_assoc] using
          interleaving_append_right_prefix bMid (.left m₂ (.left m₁ hsuf.symm))
      · rw [hb_eq]
        simpa [List.append_assoc] using
          IsInterleaving.left m₂ (.left m₁ (interleaving_append_right_prefix bMid hsuf.symm))
  | cons x pre₁ ih_pre =>
    generalize ha : (x :: pre₁) ++ [m₁, m₂] ++ suf₁ = a at h
    induction h with
    | nil => simp at ha
    | right y _ ih =>
      rcases ih ha with ⟨wPre, bMid, wSuf, hbMid, rfl, hR, hL⟩
      exact ⟨y :: wPre, bMid, wSuf, fun z hz ↦ List.mem_cons_of_mem y (hbMid z hz),
        by simp [List.append_assoc], .right y hR, .right y hL⟩
    | left z h1 _ =>
      simp only [List.cons_append, List.cons.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      rcases ih_pre h1 with ⟨wPre, bMid, wSuf, hbMid, rfl, hR, hL⟩
      exact ⟨x :: wPre, bMid, wSuf, hbMid, by simp [List.append_assoc], .left x hR, .left x hL⟩

private lemma exists_interleaving_skipParallelPermAt_left {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {a₁ a₂ b w₁ : List (ModelStep A)}
    (ha₁ : ∀ m ∈ a₁, pref ++ [false] <+: m.addr) (hb : ∀ m ∈ b, pref ++ [true] <+: m.addr)
    (hperm : SkipParallelPermAt N₁ (pref ++ [false]) a₁ a₂) (hw₁ : IsInterleaving a₁ b w₁) :
    ∃ w', IsInterleaving a₂ b w' ∧ SkipParallelPermAt (.and N₁ N₂) pref w₁ w' := by
  induction hperm generalizing w₁ with
  | refl => exact ⟨w₁, hw₁, SkipParallelPermAt.refl _⟩
  | @tail aMid _ hprev hstep ih =>
    have ha_mid : ∀ m ∈ aMid, pref ++ [false] <+: m.addr := by
      clear ih hstep hw₁
      induction hprev with
      | refl => exact ha₁
      | tail _ hs ihp =>
        cases hs with
        | swap pre suf m₁ m₂ _ _ =>
          intro m hm; apply ihp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto
    rcases ih hw₁ with ⟨wMid, hwMid, hpmMid⟩
    cases hstep with
    | swap pre₁ suf₁ m₁ m₂ hpar hns =>
      rcases interleaving_extract_pair_left hwMid with ⟨wPre, bMid, wSuf, hbMid, rfl, hR, hL⟩
      have hpar' : AreParallelAt (.and N₁ N₂) pref m₁.addr m₂.addr :=
        hpar.lift_child (b := false) rfl
      have hm₁_pref : pref ++ [false] <+: m₁.addr := ha_mid m₁ (by simp)
      have hm₂_pref : pref ++ [false] <+: m₂.addr := ha_mid m₂ (by simp)
      rcases hns with hm₁ | hm₂
      · have hmove := skipParallelPermAt_move_right_past (N := .and N₁ N₂) (pref := pref)
          wPre bMid ([m₂] ++ wSuf) m₁ hm₁ (fun y hy ↦
            areParallelAt_and_branches N₁ N₂ pref m₁.addr y.addr hm₁_pref (hb y (hbMid y hy)))
        have hswap : SkipParallelSwapAt (.and N₁ N₂) pref
            ((wPre ++ bMid) ++ [m₁, m₂] ++ wSuf) ((wPre ++ bMid) ++ [m₂, m₁] ++ wSuf) :=
          .swap (wPre ++ bMid) wSuf m₁ m₂ hpar' (Or.inl hm₁)
        have hmove' : SkipParallelPermAt (.and N₁ N₂) pref
            (wPre ++ [m₁] ++ bMid ++ [m₂] ++ wSuf) ((wPre ++ bMid) ++ [m₁, m₂] ++ wSuf) := by
          simpa [List.append_assoc] using hmove
        refine ⟨wPre ++ bMid ++ [m₂, m₁] ++ wSuf, hR,
          hpmMid.trans (hmove'.tail (by simpa [List.append_assoc] using hswap))⟩
      · have hmove := skipParallelPermAt_move_left_past (N := .and N₁ N₂) (pref := pref)
          (wPre ++ [m₁]) bMid wSuf m₂ hm₂ (fun y hy ↦
            (areParallelAt_and_branches N₁ N₂ pref m₂.addr y.addr hm₂_pref
              (hb y (hbMid y hy))).symm)
        have hswap : SkipParallelSwapAt (.and N₁ N₂) pref
            (wPre ++ [m₁, m₂] ++ (bMid ++ wSuf)) (wPre ++ [m₂, m₁] ++ (bMid ++ wSuf)) :=
          .swap wPre (bMid ++ wSuf) m₁ m₂ hpar' (Or.inr hm₂)
        have hmove' : SkipParallelPermAt (.and N₁ N₂) pref
            (wPre ++ [m₁] ++ bMid ++ [m₂] ++ wSuf) (wPre ++ [m₁, m₂] ++ (bMid ++ wSuf)) := by
          simpa [List.append_assoc] using hmove
        refine ⟨wPre ++ [m₂, m₁] ++ bMid ++ wSuf, hL,
          hpmMid.trans (hmove'.tail (by simpa [List.append_assoc] using hswap))⟩

private lemma exists_interleaving_skipParallelPermAt_right {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {a b₁ b₂ w₁ : List (ModelStep A)}
    (ha : ∀ m ∈ a, pref ++ [false] <+: m.addr) (hb₁ : ∀ m ∈ b₁, pref ++ [true] <+: m.addr)
    (hperm : SkipParallelPermAt N₂ (pref ++ [true]) b₁ b₂) (hw₁ : IsInterleaving a b₁ w₁) :
    ∃ w', IsInterleaving a b₂ w' ∧ SkipParallelPermAt (.and N₁ N₂) pref w₁ w' := by
  induction hperm generalizing w₁ with
  | refl => exact ⟨w₁, hw₁, SkipParallelPermAt.refl _⟩
  | @tail bMid _ hprev hstep ih =>
    have hb_mid : ∀ m ∈ bMid, pref ++ [true] <+: m.addr := by
      clear ih hstep hw₁
      induction hprev with
      | refl => exact hb₁
      | tail _ hs ihp =>
        cases hs with
        | swap pre suf m₁ m₂ _ _ =>
          intro m hm; apply ihp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto
    rcases ih hw₁ with ⟨wMid, hwMid, hpmMid⟩
    cases hstep with
    | swap pre₂ suf₂ m₁ m₂ hpar hns =>
      rcases interleaving_extract_pair_left hwMid.symm with ⟨wPre, aMid, wSuf, haMid, rfl, hR, hL⟩
      have hpar' : AreParallelAt (.and N₁ N₂) pref m₁.addr m₂.addr :=
        hpar.lift_child (b := true) rfl
      have hm₁_pref : pref ++ [true] <+: m₁.addr := hb_mid m₁ (by simp)
      have hm₂_pref : pref ++ [true] <+: m₂.addr := hb_mid m₂ (by simp)
      rcases hns with hm₁ | hm₂
      · have hmove := skipParallelPermAt_move_right_past (N := .and N₁ N₂) (pref := pref)
          wPre aMid ([m₂] ++ wSuf) m₁ hm₁ (fun y hy ↦
            (areParallelAt_and_branches N₁ N₂ pref y.addr m₁.addr
              (ha y (haMid y hy)) hm₁_pref).symm)
        have hswap : SkipParallelSwapAt (.and N₁ N₂) pref
            ((wPre ++ aMid) ++ [m₁, m₂] ++ wSuf) ((wPre ++ aMid) ++ [m₂, m₁] ++ wSuf) :=
          .swap (wPre ++ aMid) wSuf m₁ m₂ hpar' (Or.inl hm₁)
        have hmove' : SkipParallelPermAt (.and N₁ N₂) pref
            (wPre ++ [m₁] ++ aMid ++ [m₂] ++ wSuf) ((wPre ++ aMid) ++ [m₁, m₂] ++ wSuf) := by
          simpa [List.append_assoc] using hmove
        refine ⟨wPre ++ aMid ++ [m₂, m₁] ++ wSuf, hR.symm,
          hpmMid.trans (hmove'.tail (by simpa [List.append_assoc] using hswap))⟩
      · have hmove := skipParallelPermAt_move_left_past (N := .and N₁ N₂) (pref := pref)
          (wPre ++ [m₁]) aMid wSuf m₂ hm₂ (fun y hy ↦
            areParallelAt_and_branches N₁ N₂ pref y.addr m₂.addr (ha y (haMid y hy)) hm₂_pref)
        have hswap : SkipParallelSwapAt (.and N₁ N₂) pref
            (wPre ++ [m₁, m₂] ++ (aMid ++ wSuf)) (wPre ++ [m₂, m₁] ++ (aMid ++ wSuf)) :=
          .swap wPre (aMid ++ wSuf) m₁ m₂ hpar' (Or.inr hm₂)
        have hmove' : SkipParallelPermAt (.and N₁ N₂) pref
            (wPre ++ [m₁] ++ aMid ++ [m₂] ++ wSuf) (wPre ++ [m₁, m₂] ++ (aMid ++ wSuf)) := by
          simpa [List.append_assoc] using hmove
        refine ⟨wPre ++ [m₂, m₁] ++ aMid ++ wSuf, hL.symm,
          hpmMid.trans (hmove'.tail (by simpa [List.append_assoc] using hswap))⟩

/-! ### 3. Stack-Cancellation Invariant (`LoopTok`) for `.loop` -/

private inductive LoopTok (A : Type*) where
  | skipB : LoopTok A
  | skipR : LoopTok A
  | liveB (u : List (ModelStep A)) : LoopTok A
  | liveR (v : List (ModelStep A)) : LoopTok A

private def mkBodyTok (u : List (ModelStep A)) : LoopTok A :=
  if syncCount u = 0 then .skipB else .liveB u

private def mkRedoTok (v : List (ModelStep A)) : LoopTok A :=
  if syncCount v = 0 then .skipR else .liveR v

private def loopToks (u₀ : List (ModelStep A))
    (pairs : List (List (ModelStep A) × List (ModelStep A))) : List (LoopTok A) :=
  mkBodyTok u₀ :: pairs.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2])

private def flatLoopTok (pref : BlockAddr) : LoopTok A → List (ModelStep A)
  | .skipB => [.skip (pref ++ [false])]
  | .skipR => [.skip (pref ++ [true])]
  | .liveB u => u
  | .liveR v => v

private def flatLoopToks (pref : BlockAddr) (ts : List (LoopTok A)) : List (ModelStep A) :=
  ts.flatMap (flatLoopTok pref)

private def NoAdjBR : List (LoopTok A) → Prop
  | [] => True
  | [_] => True
  | .skipB :: .skipR :: _ => False
  | .skipR :: .skipB :: _ => False
  | _ :: b :: rest => NoAdjBR (b :: rest)

private def pushTok : LoopTok A → List (LoopTok A) → List (LoopTok A)
  | .skipB, .skipR :: rest => rest
  | .skipR, .skipB :: rest => rest
  | t, rest => t :: rest

private def reduceToks : List (LoopTok A) → List (LoopTok A)
  | [] => []
  | t :: rest => pushTok t (reduceToks rest)

private lemma noAdjBR_tail {t : LoopTok A} {s : List (LoopTok A)} (h : NoAdjBR (t :: s)) :
    NoAdjBR s := by
  cases s with
  | nil => trivial
  | cons b rest =>
    cases t <;> cases b <;> first | exact False.elim h | exact h

private lemma noAdjBR_pushTok (t : LoopTok A) {s : List (LoopTok A)} (hs : NoAdjBR s) :
    NoAdjBR (pushTok t s) := by
  cases s with
  | nil => cases t <;> trivial
  | cons b rest =>
    cases t <;> cases b <;> first | exact noAdjBR_tail hs | exact hs

private lemma noAdjBR_reduceToks (ts : List (LoopTok A)) : NoAdjBR (reduceToks ts) := by
  induction ts with
  | nil => trivial
  | cons t rest ih => exact noAdjBR_pushTok t ih

private lemma pushTok_eq_cons_of_noAdjBR {t : LoopTok A} {s : List (LoopTok A)}
    (h : NoAdjBR (t :: s)) : pushTok t s = t :: s := by
  cases s with
  | nil => cases t <;> rfl
  | cons b rest =>
    cases t <;> cases b <;> first | exact False.elim h | rfl

private lemma reduceToks_eq_self_of_noAdjBR {ts : List (LoopTok A)} (h : NoAdjBR ts) :
    reduceToks ts = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [reduceToks, ih (noAdjBR_tail h)]
    exact pushTok_eq_cons_of_noAdjBR h

private lemma pushTok_skipB_skipR_of_noAdjBR {s : List (LoopTok A)} (h : NoAdjBR s) :
    pushTok .skipB (pushTok .skipR s) = s := by
  cases s with
  | nil => rfl
  | cons b rest =>
    cases b with
    | skipB =>
      simp only [pushTok]
      cases rest with
      | nil => rfl
      | cons c rest' =>
        cases c with
        | skipR => exact False.elim h
        | skipB | liveB _ | liveR _ => rfl
    | skipR | liveB _ | liveR _ => rfl

private lemma pushTok_skipR_skipB_of_noAdjBR {s : List (LoopTok A)} (h : NoAdjBR s) :
    pushTok .skipR (pushTok .skipB s) = s := by
  cases s with
  | nil => rfl
  | cons b rest =>
    cases b with
    | skipR =>
      simp only [pushTok]
      cases rest with
      | nil => rfl
      | cons c rest' =>
        cases c with
        | skipB => exact False.elim h
        | skipR | liveB _ | liveR _ => rfl
    | skipB | liveB _ | liveR _ => rfl

private lemma reduceToks_cancel_BR (pre suf : List (LoopTok A)) :
    reduceToks (pre ++ [.skipB, .skipR] ++ suf) = reduceToks (pre ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, reduceToks]
    exact pushTok_skipB_skipR_of_noAdjBR (noAdjBR_reduceToks suf)
  | cons t rest ih =>
    simp only [List.cons_append, reduceToks] at ih ⊢
    rw [ih]

private lemma reduceToks_cancel_RB (pre suf : List (LoopTok A)) :
    reduceToks (pre ++ [.skipR, .skipB] ++ suf) = reduceToks (pre ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, reduceToks]
    exact pushTok_skipR_skipB_of_noAdjBR (noAdjBR_reduceToks suf)
  | cons t rest ih =>
    simp only [List.cons_append, reduceToks] at ih ⊢
    rw [ih]

private inductive TokRel (N₁ N₂ : SBWFNet A) (pref : BlockAddr) :
    LoopTok A → LoopTok A → Prop where
  | skipB : TokRel N₁ N₂ pref .skipB .skipB
  | skipR : TokRel N₁ N₂ pref .skipR .skipR
  | liveB {u u' : List (ModelStep A)} :
      Relation.ReflTransGen (ModelTransformStepAt N₁ (pref ++ [false])) u u' →
      TokRel N₁ N₂ pref (.liveB u) (.liveB u')
  | liveR {v v' : List (ModelStep A)} :
      Relation.ReflTransGen (ModelTransformStepAt N₂ (pref ++ [true])) v v' →
      TokRel N₁ N₂ pref (.liveR v) (.liveR v')

private lemma tokRel_refl (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (t : LoopTok A) :
    TokRel N₁ N₂ pref t t := by
  cases t with
  | skipB => exact .skipB
  | skipR => exact .skipR
  | liveB _ => exact .liveB .refl
  | liveR _ => exact .liveR .refl

private lemma tokRel_trans {N₁ N₂ : SBWFNet A} {pref : BlockAddr} {t₁ t₂ t₃ : LoopTok A}
    (h₁₂ : TokRel N₁ N₂ pref t₁ t₂) (h₂₃ : TokRel N₁ N₂ pref t₂ t₃) :
    TokRel N₁ N₂ pref t₁ t₃ := by
  cases h₁₂ with
  | skipB => cases h₂₃; exact .skipB
  | skipR => cases h₂₃; exact .skipR
  | liveB h1 => cases h₂₃ with | liveB h2 => exact .liveB (h1.trans h2)
  | liveR h1 => cases h₂₃ with | liveR h2 => exact .liveR (h1.trans h2)

private lemma forall₂_tokRel_refl (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (ts : List (LoopTok A)) :
    List.Forall₂ (TokRel N₁ N₂ pref) ts ts :=
  List.forall₂_same.mpr fun t _ ↦ tokRel_refl N₁ N₂ pref t

private lemma forall₂_tokRel_trans {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {ts₁ ts₂ ts₃ : List (LoopTok A)}
    (h₁₂ : List.Forall₂ (TokRel N₁ N₂ pref) ts₁ ts₂)
    (h₂₃ : List.Forall₂ (TokRel N₁ N₂ pref) ts₂ ts₃) :
    List.Forall₂ (TokRel N₁ N₂ pref) ts₁ ts₃ := by
  induction h₁₂ generalizing ts₃ with
  | nil => cases h₂₃; exact .nil
  | cons h1 _ ih =>
    cases h₂₃ with
    | cons h2 h23' => exact .cons (tokRel_trans h1 h2) (ih h23')

private lemma forall₂_tokRel_append {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {a₁ a₂ b₁ b₂ : List (LoopTok A)}
    (ha : List.Forall₂ (TokRel N₁ N₂ pref) a₁ a₂)
    (hb : List.Forall₂ (TokRel N₁ N₂ pref) b₁ b₂) :
    List.Forall₂ (TokRel N₁ N₂ pref) (a₁ ++ b₁) (a₂ ++ b₂) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

private lemma forall₂_tokRel_pushTok {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {t₁ t₂ : LoopTok A} {s₁ s₂ : List (LoopTok A)}
    (ht : TokRel N₁ N₂ pref t₁ t₂) (hs : List.Forall₂ (TokRel N₁ N₂ pref) s₁ s₂) :
    List.Forall₂ (TokRel N₁ N₂ pref) (pushTok t₁ s₁) (pushTok t₂ s₂) := by
  cases hs with
  | nil =>
    cases ht with
    | skipB => exact .cons .skipB .nil
    | skipR => exact .cons .skipR .nil
    | liveB h => exact .cons (.liveB h) .nil
    | liveR h => exact .cons (.liveR h) .nil
  | cons hb hrest =>
    rcases ht with _ | _ | h1 | h1 <;> rcases hb with _ | _ | h2 | h2
    all_goals first
      | exact hrest
      | exact .cons .skipB (.cons .skipB hrest)
      | exact .cons .skipB (.cons (.liveB h2) hrest)
      | exact .cons .skipB (.cons (.liveR h2) hrest)
      | exact .cons .skipR (.cons .skipR hrest)
      | exact .cons .skipR (.cons (.liveB h2) hrest)
      | exact .cons .skipR (.cons (.liveR h2) hrest)
      | exact .cons (.liveB h1) (.cons .skipB hrest)
      | exact .cons (.liveB h1) (.cons .skipR hrest)
      | exact .cons (.liveB h1) (.cons (.liveB h2) hrest)
      | exact .cons (.liveB h1) (.cons (.liveR h2) hrest)
      | exact .cons (.liveR h1) (.cons .skipB hrest)
      | exact .cons (.liveR h1) (.cons .skipR hrest)
      | exact .cons (.liveR h1) (.cons (.liveB h2) hrest)
      | exact .cons (.liveR h1) (.cons (.liveR h2) hrest)

private lemma forall₂_tokRel_reduceToks {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {ts₁ ts₂ : List (LoopTok A)} (h : List.Forall₂ (TokRel N₁ N₂ pref) ts₁ ts₂) :
    List.Forall₂ (TokRel N₁ N₂ pref) (reduceToks ts₁) (reduceToks ts₂) := by
  induction h with
  | nil => exact .nil
  | cons ht _ ih => exact forall₂_tokRel_pushTok ht ih

private lemma tokRel_mkBodyTok_of_step {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u u' : List (ModelStep A)} (h : ModelTransformStepAt N₁ (pref ++ [false]) u u') :
    TokRel N₁ N₂ pref (mkBodyTok u) (mkBodyTok u') := by
  have hsync : syncCount u' = syncCount u := by
    rw [syncCount_eq_length_filter, syncCount_eq_length_filter, h.properties.2.2.1]
  unfold mkBodyTok; rw [hsync]
  split_ifs
  · exact .skipB
  · exact .liveB (.single h)

private lemma tokRel_mkRedoTok_of_step {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {v v' : List (ModelStep A)} (h : ModelTransformStepAt N₂ (pref ++ [true]) v v') :
    TokRel N₁ N₂ pref (mkRedoTok v) (mkRedoTok v') := by
  have hsync : syncCount v' = syncCount v := by
    rw [syncCount_eq_length_filter, syncCount_eq_length_filter, h.properties.2.2.1]
  unfold mkRedoTok; rw [hsync]
  split_ifs
  · exact .skipR
  · exact .liveR (.single h)

private lemma noAdjBR_loopToks_of_skipLang {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₀ : List (ModelStep A)} {pairs : List (List (ModelStep A) × List (ModelStep A))}
    (hu₀ : u₀ ∈ SkipLangAt N₁ (pref ++ [false]))
    (hpairs : ∀ p ∈ pairs, p.1 ∈ SkipLangAt N₂ (pref ++ [true]) ∧
      p.2 ∈ SkipLangAt N₁ (pref ++ [false]))
    (hnocyc : NoLoopSkipCycle (pref ++ [false]) (pref ++ [true]) u₀ pairs) :
    NoAdjBR (loopToks u₀ pairs) ∧ flatLoopToks pref (loopToks u₀ pairs) = u₀ ++ loopFlat pairs := by
  have hB : ∀ {u : List (ModelStep A)}, u ∈ SkipLangAt N₁ (pref ++ [false]) →
      (mkBodyTok u = .skipB ↔ u = [.skip (pref ++ [false])]) ∧
      flatLoopTok pref (mkBodyTok u) = u := fun hu ↦ by
    unfold mkBodyTok; split_ifs with h0
    · have heq :=
        (eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt hu).resolve_right (by omega)
      exact ⟨by simp [heq], by simp [flatLoopTok, heq]⟩
    · exact ⟨⟨(fun h ↦ by cases h), (fun heq ↦ by simp [heq] at h0)⟩, rfl⟩
  have hR : ∀ {v : List (ModelStep A)}, v ∈ SkipLangAt N₂ (pref ++ [true]) →
      (mkRedoTok v = .skipR ↔ v = [.skip (pref ++ [true])]) ∧
      flatLoopTok pref (mkRedoTok v) = v := fun hv ↦ by
    unfold mkRedoTok; split_ifs with h0
    · have heq :=
        (eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt hv).resolve_right (by omega)
      exact ⟨by simp [heq], by simp [flatLoopTok, heq]⟩
    · exact ⟨⟨(fun h ↦ by cases h), (fun heq ↦ by simp [heq] at h0)⟩, rfl⟩
  induction pairs generalizing u₀ with
  | nil =>
    simp only [loopToks, List.flatMap_nil, flatLoopToks, List.flatMap_cons, List.append_nil]
    exact ⟨trivial, (hB hu₀).2⟩
  | cons p rest ih =>
    rcases p with ⟨v, u₁⟩
    rcases hpairs (v, u₁) List.mem_cons_self with ⟨hv, hu₁⟩
    rcases hnocyc with ⟨hc1, hc2, hrest⟩
    rcases ih hu₁ (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq)) hrest with ⟨hnoadj, hflat⟩
    constructor
    · simp only [loopToks, List.flatMap_cons, List.cons_append, List.nil_append] at hnoadj ⊢
      have h1 : ¬(mkBodyTok u₀ = .skipB ∧ mkRedoTok v = .skipR) := fun ⟨hb, hr⟩ ↦
        hc1 ⟨(hB hu₀).1.mp hb, (hR hv).1.mp hr⟩
      have h2 : ¬(mkRedoTok v = .skipR ∧ mkBodyTok u₁ = .skipB) := fun ⟨hr, hb⟩ ↦
        hc2 ⟨(hR hv).1.mp hr, (hB hu₁).1.mp hb⟩
      have hB₀ : mkBodyTok u₀ = .skipB ∨ ∃ x, mkBodyTok u₀ = .liveB x := by
        unfold mkBodyTok; split_ifs <;> simp
      have hR₁ : mkRedoTok v = .skipR ∨ ∃ y, mkRedoTok v = .liveR y := by
        unfold mkRedoTok; split_ifs <;> simp
      have hB₁ : mkBodyTok u₁ = .skipB ∨ ∃ z, mkBodyTok u₁ = .liveB z := by
        unfold mkBodyTok; split_ifs <;> simp
      rcases hB₀ with hb0 | ⟨x, hb0⟩ <;> rcases hR₁ with hr1 | ⟨y, hr1⟩ <;>
        rcases hB₁ with hb1 | ⟨z, hb1⟩
      · exact False.elim (h1 ⟨hb0, hr1⟩)
      · exact False.elim (h1 ⟨hb0, hr1⟩)
      · rw [hb1] at hnoadj; rw [hb0, hr1, hb1]; exact hnoadj
      · rw [hb1] at hnoadj; rw [hb0, hr1, hb1]; exact hnoadj
      · exact False.elim (h2 ⟨hr1, hb1⟩)
      · rw [hb1] at hnoadj; rw [hb0, hr1, hb1]; exact hnoadj
      · rw [hb1] at hnoadj; rw [hb0, hr1, hb1]; exact hnoadj
      · rw [hb1] at hnoadj; rw [hb0, hr1, hb1]; exact hnoadj
    · simp only [loopToks, flatLoopToks, List.flatMap_cons, List.cons_append, List.nil_append,
        List.append_assoc] at hflat ⊢
      rw [(hB hu₀).2, (hR hv).2]
      simpa [List.append_assoc] using congrArg (u₀ ++ v ++ ·) hflat

/-! ### 4. Forward Simulation Lemmas per Block Operator -/

private lemma seq_reflTransGen_decomp {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ w : List (ModelStep A)}
    (hu₁ : u₁ ∈ MixLangAt N₁ (pref ++ [false])) (hu₂ : u₂ ∈ MixLangAt N₂ (pref ++ [true]))
    (hpos : 1 ≤ syncCount (u₁ ++ u₂))
    (h : Relation.ReflTransGen (ModelTransformStepAt (.seq N₁ N₂) pref) (u₁ ++ u₂) w) :
    ∃ w₁ w₂, Relation.ReflTransGen (ModelTransformStepAt N₁ (pref ++ [false])) u₁ w₁ ∧
      Relation.ReflTransGen (ModelTransformStepAt N₂ (pref ++ [true])) u₂ w₂ ∧
      w = w₁ ++ w₂ := by
  induction h with
  | refl => exact ⟨u₁, u₂, .refl, .refl, rfl⟩
  | tail hprev hstep ih =>
    rcases ih with ⟨w₁, w₂, hw₁, hw₂, heq⟩
    have hw₁_mix := (reflTransGen_modelTransformStepAt_properties hu₁ hw₁).1
    have hw₂_mix := (reflTransGen_modelTransformStepAt_properties hu₂ hw₂).1
    generalize hN : SBWFNet.seq N₁ N₂ = M at hstep
    cases hstep with
    | l1_seq _ _ _ =>
      have hs := (reflTransGen_modelTransformStepAt_properties
        (Or.inr ⟨u₁, hu₁, u₂, hu₂, rfl⟩ : u₁ ++ u₂ ∈ MixLangAt (.seq N₁ N₂) pref) hprev).2.2
      change 0 = syncCount (u₁ ++ u₂) at hs; omega
    | seq_left _ _ _ h1 hv₂ =>
      cases hN
      rcases seq_decomp_unique hw₁_mix h1.properties.1 hw₂_mix hv₂ heq.symm with ⟨rfl, rfl⟩
      exact ⟨_, w₂, hw₁.tail h1, hw₂, rfl⟩
    | seq_right _ _ _ hv₁ h2 =>
      cases hN
      rcases seq_decomp_unique hw₁_mix hv₁ hw₂_mix h2.properties.1 heq.symm with ⟨rfl, rfl⟩
      exact ⟨w₁, _, hw₁, hw₂.tail h2, rfl⟩
    | l2_xor_left | l2_xor_right | l3_and | l4_loop | c1_loop_head | c1_loop_inner | c2_loop
    | xor_left | xor_right | and_left | and_right | loop_head | loop_pair_redo | loop_pair_body =>
      cases hN

private lemma xor_reflTransGen_left {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u w : List (ModelStep A)} (hu : u ∈ MixLangAt N₁ (pref ++ [false])) (hpos : 1 ≤ syncCount u)
    (h : Relation.ReflTransGen (ModelTransformStepAt (.xor N₁ N₂) pref) u w) :
    Relation.ReflTransGen (ModelTransformStepAt N₁ (pref ++ [false])) u w := by
  induction h with
  | refl => exact .refl
  | tail hprev hstep ih =>
    have hw_mix := (reflTransGen_modelTransformStepAt_properties hu ih).1
    have hw_sync := (reflTransGen_modelTransformStepAt_properties hu ih).2.2
    generalize hN : SBWFNet.xor N₁ N₂ = M at hstep
    cases hstep with
    | l2_xor_left _ _ _ => simp at hw_sync; omega
    | l2_xor_right _ _ _ => simp at hw_sync; omega
    | xor_left _ _ _ h1 => cases hN; exact ih.tail h1
    | xor_right _ _ _ h2 =>
      cases hN
      rcases exists_cons_of_one_le_length (one_le_length_of_mem_mixLangAt hw_mix) with ⟨x, xs, hx⟩
      exact False.elim (not_prefix_of_diff_branch Bool.false_ne_true
        (prefix_addr_of_mem_mixLangAt hw_mix (hx ▸ List.mem_cons_self))
        (prefix_addr_of_mem_mixLangAt h2.properties.1 (hx ▸ List.mem_cons_self)))
    | l1_seq | l3_and | l4_loop | c1_loop_head | c1_loop_inner | c2_loop
    | seq_left | seq_right | and_left | and_right | loop_head | loop_pair_redo | loop_pair_body =>
      cases hN

private lemma xor_reflTransGen_right {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u w : List (ModelStep A)} (hu : u ∈ MixLangAt N₂ (pref ++ [true])) (hpos : 1 ≤ syncCount u)
    (h : Relation.ReflTransGen (ModelTransformStepAt (.xor N₁ N₂) pref) u w) :
    Relation.ReflTransGen (ModelTransformStepAt N₂ (pref ++ [true])) u w := by
  induction h with
  | refl => exact .refl
  | tail hprev hstep ih =>
    have hw_mix := (reflTransGen_modelTransformStepAt_properties hu ih).1
    have hw_sync := (reflTransGen_modelTransformStepAt_properties hu ih).2.2
    generalize hN : SBWFNet.xor N₁ N₂ = M at hstep
    cases hstep with
    | l2_xor_left _ _ _ => simp at hw_sync; omega
    | l2_xor_right _ _ _ => simp at hw_sync; omega
    | xor_right _ _ _ h2 => cases hN; exact ih.tail h2
    | xor_left _ _ _ h1 =>
      cases hN
      rcases exists_cons_of_one_le_length (one_le_length_of_mem_mixLangAt hw_mix) with ⟨x, xs, hx⟩
      exact False.elim (not_prefix_of_diff_branch Bool.false_ne_true
        (prefix_addr_of_mem_mixLangAt h1.properties.1 (hx ▸ List.mem_cons_self))
        (prefix_addr_of_mem_mixLangAt hw_mix (hx ▸ List.mem_cons_self)))
    | l1_seq | l3_and | l4_loop | c1_loop_head | c1_loop_inner | c2_loop
    | seq_left | seq_right | and_left | and_right | loop_head | loop_pair_redo | loop_pair_body =>
      cases hN

private lemma and_reflTransGen_decomp {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ u w : List (ModelStep A)}
    (hu₁ : u₁ ∈ MixLangAt N₁ (pref ++ [false])) (hu₂ : u₂ ∈ MixLangAt N₂ (pref ++ [true]))
    (hint : IsInterleaving u₁ u₂ u) (hpos : 1 ≤ syncCount u)
    (h : Relation.ReflTransGen (ModelTransformStepAt (.and N₁ N₂) pref) u w) :
    ∃ a b, Relation.ReflTransGen (ModelTransformStepAt N₁ (pref ++ [false])) u₁ a ∧
      Relation.ReflTransGen (ModelTransformStepAt N₂ (pref ++ [true])) u₂ b ∧
      IsInterleaving a b w := by
  induction h with
  | refl => exact ⟨u₁, u₂, .refl, .refl, hint⟩
  | tail hprev hstep ih =>
    rcases ih with ⟨a, b, ha, hb, hab⟩
    have ha_mix := (reflTransGen_modelTransformStepAt_properties hu₁ ha).1
    have hb_mix := (reflTransGen_modelTransformStepAt_properties hu₂ hb).1
    generalize hN : SBWFNet.and N₁ N₂ = M at hstep
    cases hstep with
    | l3_and _ _ _ _ hw =>
      have hs := (reflTransGen_modelTransformStepAt_properties
        (Or.inr ⟨u₁, hu₁, u₂, hu₂, hint⟩ : u ∈ MixLangAt (.and N₁ N₂) pref) hprev).2.2
      have := hw.syncCount_eq; simp at this; omega
    | and_left _ _ _ h1 hv₂ hw hw' _ =>
      cases hN
      rcases and_decomp_unique ha_mix h1.properties.1 hb_mix hv₂ hab hw with ⟨rfl, rfl⟩
      exact ⟨_, b, ha.tail h1, hb, hw'⟩
    | and_right _ _ _ hv₁ h2 hw hw' _ =>
      cases hN
      rcases and_decomp_unique ha_mix hv₁ hb_mix h2.properties.1 hab hw with ⟨rfl, rfl⟩
      exact ⟨a, _, ha, hb.tail h2, hw'⟩
    | l1_seq | l2_xor_left | l2_xor_right | l4_loop | c1_loop_head | c1_loop_inner | c2_loop
    | seq_left | seq_right | xor_left | xor_right | loop_head | loop_pair_redo | loop_pair_body =>
      cases hN

private lemma loop_reflTransGen_tokRel {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₀ : List (ModelStep A)} {pairs : List (List (ModelStep A) × List (ModelStep A))}
    {w : List (ModelStep A)}
    (hu₀ : u₀ ∈ MixLangAt N₁ (pref ++ [false])) (hp : MixPairs N₁ N₂ pref pairs)
    (hpos : 1 ≤ syncCount (u₀ ++ loopFlat pairs))
    (h : Relation.ReflTransGen (ModelTransformStepAt (.loop N₁ N₂) pref) (u₀ ++ loopFlat pairs) w) :
    ∃ u₀' pairs', u₀' ∈ MixLangAt N₁ (pref ++ [false]) ∧ MixPairs N₁ N₂ pref pairs' ∧
      w = u₀' ++ loopFlat pairs' ∧
      List.Forall₂ (TokRel N₁ N₂ pref)
        (reduceToks (loopToks u₀ pairs)) (reduceToks (loopToks u₀' pairs')) := by
  induction h with
  | refl => exact ⟨u₀, pairs, hu₀, hp, rfl, forall₂_tokRel_refl N₁ N₂ pref _⟩
  | tail hprev hstep ih =>
    rcases ih with ⟨a₀, ps, ha₀, hps, heq, hrel⟩
    have hsync_a := (reflTransGen_modelTransformStepAt_properties
      (Or.inr ⟨u₀, hu₀, pairs, hp, rfl⟩ : u₀ ++ loopFlat pairs ∈ MixLangAt (.loop N₁ N₂) pref)
      hprev).2.2
    generalize hN : SBWFNet.loop N₁ N₂ = M at hstep
    cases hstep with
    | l4_loop _ _ _ => rw [syncCount_singleton_skip] at hsync_a; omega
    | c1_loop_head _ _ _ u₁ rest hu₁ hrest =>
      cases hN
      have hps_c : MixPairs N₁ N₂ pref (([ModelStep.skip (pref ++ [true])], u₁) :: rest) := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        exacts [⟨skip_mem_mixLangAt _ _, hu₁⟩, hrest q hq']
      rcases loop_decomp_unique (skip_mem_mixLangAt _ _) ha₀ hps_c hps heq with ⟨rfl, rfl⟩
      have hred : reduceToks (loopToks [.skip (pref ++ [false])]
          (([ModelStep.skip (pref ++ [true])], u₁) :: rest)) =
          reduceToks (loopToks u₁ rest) := by
        simpa [loopToks, mkBodyTok, mkRedoTok] using
          reduceToks_cancel_BR [] (loopToks u₁ rest)
      rw [hred] at hrel
      exact ⟨u₁, rest, hu₁, hrest, rfl, hrel⟩
    | c1_loop_inner _ _ _ b₀ vᵢ uNext pre suf hb₀ hvᵢ huNext hpre hsuf =>
      cases hN
      have hps_c : MixPairs N₁ N₂ pref
          (pre ++ [(vᵢ, [.skip (pref ++ [false])]), ([.skip (pref ++ [true])], uNext)] ++ suf) := by
        intro q hq; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with (hq | rfl | rfl) | hq
        exacts [hpre q hq, ⟨hvᵢ, skip_mem_mixLangAt _ _⟩, ⟨skip_mem_mixLangAt _ _, huNext⟩,
          hsuf q hq]
      rcases loop_decomp_unique hb₀ ha₀ hps_c hps heq with ⟨rfl, rfl⟩
      have hred : reduceToks (loopToks b₀ (pre ++ [(vᵢ, [.skip (pref ++ [false])]),
          ([.skip (pref ++ [true])], uNext)] ++ suf)) =
          reduceToks (loopToks b₀ (pre ++ [(vᵢ, uNext)] ++ suf)) := by
        have h1 : loopToks b₀ (pre ++ [(vᵢ, [.skip (pref ++ [false])]),
            ([.skip (pref ++ [true])], uNext)] ++ suf) =
            (mkBodyTok b₀ :: pre.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2]) ++
              [mkRedoTok vᵢ]) ++ [.skipB, .skipR] ++
              (mkBodyTok uNext :: suf.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2])) := by
          simp [loopToks, List.flatMap_append, mkBodyTok, mkRedoTok, List.append_assoc]
        have h2 : loopToks b₀ (pre ++ [(vᵢ, uNext)] ++ suf) =
            (mkBodyTok b₀ :: pre.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2]) ++
              [mkRedoTok vᵢ]) ++
              (mkBodyTok uNext :: suf.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2])) := by
          simp [loopToks, List.flatMap_append, List.append_assoc]
        rw [h1, h2, reduceToks_cancel_BR]
      rw [hred] at hrel
      refine ⟨b₀, pre ++ [(vᵢ, uNext)] ++ suf, hb₀, ?_, rfl, hrel⟩
      intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | rfl) | hq; exacts [hpre q hq, ⟨hvᵢ, huNext⟩, hsuf q hq]
    | c2_loop _ _ _ b₀ pre suf hb₀ hpre hsuf =>
      cases hN
      have hps_c : MixPairs N₁ N₂ pref
          (pre ++ [([ModelStep.skip (A := A) (pref ++ [true])],
            [ModelStep.skip (A := A) (pref ++ [false])])] ++ suf) := by
        intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | rfl) | hq
        exacts [hpre q hq, ⟨skip_mem_mixLangAt _ _, skip_mem_mixLangAt _ _⟩, hsuf q hq]
      rcases loop_decomp_unique hb₀ ha₀ hps_c hps heq with ⟨rfl, rfl⟩
      have hred : reduceToks (loopToks b₀ (pre ++ [([.skip (pref ++ [true])],
          [.skip (pref ++ [false])])] ++ suf)) = reduceToks (loopToks b₀ (pre ++ suf)) := by
        have h1 : loopToks b₀ (pre ++ [([.skip (pref ++ [true])],
            [.skip (pref ++ [false])])] ++ suf) =
            (mkBodyTok b₀ :: pre.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2])) ++
              [.skipR, .skipB] ++ suf.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2]) := by
          simp [loopToks, List.flatMap_append, mkBodyTok, mkRedoTok, List.append_assoc]
        have h2 : loopToks b₀ (pre ++ suf) =
            (mkBodyTok b₀ :: pre.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2])) ++
              suf.flatMap (fun p ↦ [mkRedoTok p.1, mkBodyTok p.2]) := by
          simp [loopToks, List.flatMap_append]
        rw [h1, h2, reduceToks_cancel_RB]
      rw [hred] at hrel
      exact ⟨b₀, pre ++ suf, hb₀, fun q hq ↦ (List.mem_append.mp hq).elim (hpre q) (hsuf q),
        rfl, hrel⟩
    | @loop_head _ _ _ u₀a u₀b ps' h0 hps' =>
      cases hN
      rcases loop_decomp_unique h0.properties.1 ha₀ hps' hps heq with ⟨rfl, rfl⟩
      have hstep_rel : List.Forall₂ (TokRel N₁ N₂ pref)
          (loopToks u₀a ps') (loopToks u₀b ps') :=
        .cons (tokRel_mkBodyTok_of_step h0) (forall₂_tokRel_refl N₁ N₂ pref _)
      exact ⟨u₀b, ps', h0.properties.2.1, hps', rfl,
        forall₂_tokRel_trans hrel (forall₂_tokRel_reduceToks hstep_rel)⟩
    | @loop_pair_redo _ _ _ b₀ v v' u1 pre suf hb₀ hv hu1 hpre hsuf =>
      cases hN
      have hps_c : MixPairs N₁ N₂ pref (pre ++ [(v, u1)] ++ suf) := by
        intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | rfl) | hq; exacts [hpre q hq, ⟨hv.properties.1, hu1⟩, hsuf q hq]
      rcases loop_decomp_unique hb₀ ha₀ hps_c hps heq with ⟨rfl, rfl⟩
      have hstep_rel : List.Forall₂ (TokRel N₁ N₂ pref)
          (loopToks b₀ (pre ++ [(v, u1)] ++ suf))
          (loopToks b₀ (pre ++ [(v', u1)] ++ suf)) := by
        simp only [loopToks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact .cons (tokRel_refl N₁ N₂ pref _)
          (forall₂_tokRel_append
            (forall₂_tokRel_append (forall₂_tokRel_refl N₁ N₂ pref _)
              (.cons (tokRel_mkRedoTok_of_step hv) (.cons (tokRel_refl N₁ N₂ pref _) .nil)))
            (forall₂_tokRel_refl N₁ N₂ pref _))
      refine ⟨b₀, pre ++ [(v', u1)] ++ suf, hb₀, ?_, rfl,
        forall₂_tokRel_trans hrel (forall₂_tokRel_reduceToks hstep_rel)⟩
      intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | rfl) | hq; exacts [hpre q hq, ⟨hv.properties.2.1, hu1⟩, hsuf q hq]
    | @loop_pair_body _ _ _ b₀ v1 u1 u1' pre suf hb₀ hv1 hu hpre hsuf =>
      cases hN
      have hps_c : MixPairs N₁ N₂ pref (pre ++ [(v1, u1)] ++ suf) := by
        intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | rfl) | hq; exacts [hpre q hq, ⟨hv1, hu.properties.1⟩, hsuf q hq]
      rcases loop_decomp_unique hb₀ ha₀ hps_c hps heq with ⟨rfl, rfl⟩
      have hstep_rel : List.Forall₂ (TokRel N₁ N₂ pref)
          (loopToks b₀ (pre ++ [(v1, u1)] ++ suf))
          (loopToks b₀ (pre ++ [(v1, u1')] ++ suf)) := by
        simp only [loopToks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact .cons (tokRel_refl N₁ N₂ pref _)
          (forall₂_tokRel_append
            (forall₂_tokRel_append (forall₂_tokRel_refl N₁ N₂ pref _)
              (.cons (tokRel_refl N₁ N₂ pref _) (.cons (tokRel_mkBodyTok_of_step hu) .nil)))
            (forall₂_tokRel_refl N₁ N₂ pref _))
      refine ⟨b₀, pre ++ [(v1, u1')] ++ suf, hb₀, ?_, rfl,
        forall₂_tokRel_trans hrel (forall₂_tokRel_reduceToks hstep_rel)⟩
      intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | rfl) | hq; exacts [hpre q hq, ⟨hv1, hu.properties.2.1⟩, hsuf q hq]
    | l1_seq | l2_xor_left | l2_xor_right | l3_and | seq_left | seq_right | xor_left | xor_right
    | and_left | and_right =>
      cases hN

private lemma loop_tok_normalForms {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₀ : List (ModelStep A)} {pairs : List (List (ModelStep A) × List (ModelStep A))}
    (hu₀ : u₀ ∈ MixLangAt N₁ (pref ++ [false])) (hp : MixPairs N₁ N₂ pref pairs)
    (hnf : Relation.IsNormalForm (ModelTransformStepAt (.loop N₁ N₂) pref)
      (u₀ ++ loopFlat pairs)) :
    ∀ t ∈ loopToks u₀ pairs,
      (∀ u, t = .liveB u → Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) u) ∧
      (∀ v, t = .liveR v → Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) v) := by
  intro t ht
  simp only [loopToks, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | ⟨⟨pv, pu⟩, hp_mem, ht'⟩
  · refine ⟨fun u hu ↦ ?_, fun v hv ↦ by unfold mkBodyTok at hv; split_ifs at hv⟩
    unfold mkBodyTok at hu; split_ifs at hu with h0
    cases hu; exact fun _ hstep ↦ hnf _ (.loop_head N₁ N₂ pref pairs hstep hp)
  · rcases List.append_of_mem hp_mem with ⟨pre, suf, rfl⟩
    have hpre : MixPairs N₁ N₂ pref pre := fun q hq ↦ hp q (by simp [hq])
    have hsuf : MixPairs N₁ N₂ pref suf := fun q hq ↦ hp q (by simp [hq])
    have hcur := hp (pv, pu) (by simp)
    rcases ht' with rfl | rfl
    · refine ⟨fun u hu ↦ (by unfold mkRedoTok at hu; split_ifs at hu), fun v hv ↦ ?_⟩
      unfold mkRedoTok at hv; split_ifs at hv
      cases hv
      exact fun _ hstep ↦ hnf _ (by
        simpa [List.append_assoc] using ModelTransformStepAt.loop_pair_redo N₁ N₂ pref
          u₀ pu pre suf hu₀ hstep hcur.2 hpre hsuf)
    · refine ⟨fun u hu ↦ ?_, fun v hv ↦ by unfold mkBodyTok at hv; split_ifs at hv⟩
      unfold mkBodyTok at hu; split_ifs at hu
      cases hu
      exact fun _ hstep ↦ hnf _ (by
        simpa [List.append_assoc] using ModelTransformStepAt.loop_pair_body N₁ N₂ pref
          u₀ pv pre suf hu₀ hcur.1 hstep hpre hsuf)

private lemma mem_pushTok_subset {t hd : LoopTok A} {s : List (LoopTok A)}
    (ht : t ∈ pushTok hd s) : t = hd ∨ t ∈ s := by
  cases s with
  | nil =>
    cases hd <;> simp only [pushTok, List.mem_singleton] at ht <;> exact Or.inl ht
  | cons b bs =>
    cases hd <;> cases b <;> simp only [pushTok] at ht
    all_goals first
      | exact List.mem_cons.mp ht
      | exact Or.inr (List.mem_cons_of_mem _ ht)

private lemma mem_reduceToks_subset {ts : List (LoopTok A)} {t : LoopTok A}
    (ht : t ∈ reduceToks ts) : t ∈ ts := by
  induction ts with
  | nil => cases ht
  | cons hd rest ih =>
    rcases mem_pushTok_subset ht with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hrest)

/-! ### 5. Main Structural Confluence Theorem -/

/-- **Structural confluence of `ModelTransformStepAt` up to `SkipParallelPermAt`**: any two
`ModelTransformStepAt N pref`-normal forms `w₁` and `w₂` of the same mix execution
`u ∈ MixLangAt N pref` are related by `SkipParallelPermAt N pref w₁ w₂`. -/
theorem skipParallelPermAt_of_hasNormalForm_modelTransformStepAt
    {N : SBWFNet A} {pref : BlockAddr} {u w₁ w₂ : List (ModelStep A)}
    (hu : u ∈ MixLangAt N pref)
    (h₁ : Relation.HasNormalForm (ModelTransformStepAt N pref) u w₁)
    (h₂ : Relation.HasNormalForm (ModelTransformStepAt N pref) u w₂) :
    SkipParallelPermAt N pref w₁ w₂ := by
  by_cases h0 : syncCount u = 0
  · rw [eq_root_skip_of_hasNormalForm_of_syncCount_zero hu h₁ h0,
      eq_root_skip_of_hasNormalForm_of_syncCount_zero hu h₂ h0]
    exact SkipParallelPermAt.refl _
  · have hpos : 1 ≤ syncCount u := Nat.pos_of_ne_zero h0
    induction N generalizing pref u w₁ w₂ with
    | act a =>
      have hs₁ := (reflTransGen_modelTransformStepAt_properties hu h₁.1).2.2
      have hs₂ := (reflTransGen_modelTransformStepAt_properties hu h₂.1).2.2
      rcases hu with rfl | rfl
      · rcases (reflTransGen_modelTransformStepAt_properties (Or.inl rfl) h₁.1).1 with h1 | h1 <;>
          rcases (reflTransGen_modelTransformStepAt_properties (Or.inl rfl) h₂.1).1 with h2 | h2
        · rw [h1, h2]; exact SkipParallelPermAt.refl _
        · rw [h2] at hs₂; simp at hs₂
        · rw [h1] at hs₁; simp at hs₁
        · rw [h1] at hs₁; simp at hs₁
      · simp at h0
    | tau => rcases hu with rfl; simp at h0
    | seq N₁ N₂ ih₁ ih₂ =>
      rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      · simp at h0
      · rcases seq_reflTransGen_decomp hu₁ hu₂ hpos h₁.1 with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
        rcases seq_reflTransGen_decomp hu₁ hu₂ hpos h₂.1 with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        have ha₁_mix := (reflTransGen_modelTransformStepAt_properties hu₁ ha₁).1
        have hb₁_mix := (reflTransGen_modelTransformStepAt_properties hu₂ hb₁).1
        have ha₂_mix := (reflTransGen_modelTransformStepAt_properties hu₁ ha₂).1
        have hb₂_mix := (reflTransGen_modelTransformStepAt_properties hu₂ hb₂).1
        have hnf_a₁ : Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) a₁ :=
          fun _ hs ↦ h₁.2 _ (.seq_left N₁ N₂ pref hs hb₁_mix)
        have hnf_b₁ : Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) b₁ :=
          fun _ hs ↦ h₁.2 _ (.seq_right N₁ N₂ pref ha₁_mix hs)
        have hnf_a₂ : Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) a₂ :=
          fun _ hs ↦ h₂.2 _ (.seq_left N₁ N₂ pref hs hb₂_mix)
        have hnf_b₂ : Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) b₂ :=
          fun _ hs ↦ h₂.2 _ (.seq_right N₁ N₂ pref ha₂_mix hs)
        have hpa : SkipParallelPermAt N₁ (pref ++ [false]) a₁ a₂ := by
          by_cases h0a : syncCount u₁ = 0
          · rw [eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₁ ⟨ha₁, hnf_a₁⟩ h0a,
              eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₁ ⟨ha₂, hnf_a₂⟩ h0a]
            exact SkipParallelPermAt.refl _
          · exact ih₁ hu₁ ⟨ha₁, hnf_a₁⟩ ⟨ha₂, hnf_a₂⟩ h0a (Nat.pos_of_ne_zero h0a)
        have hpb : SkipParallelPermAt N₂ (pref ++ [true]) b₁ b₂ := by
          by_cases h0b : syncCount u₂ = 0
          · rw [eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₂ ⟨hb₁, hnf_b₁⟩ h0b,
              eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₂ ⟨hb₂, hnf_b₂⟩ h0b]
            exact SkipParallelPermAt.refl _
          · exact ih₂ hu₂ ⟨hb₁, hnf_b₁⟩ ⟨hb₂, hnf_b₂⟩ h0b (Nat.pos_of_ne_zero h0b)
        exact (hpa.lift_child (b := false) rfl).append (hpb.lift_child (b := true) rfl)
    | xor N₁ N₂ ih₁ ih₂ =>
      rcases hu with (rfl | hu₁) | hu₂
      · simp at h0
      · have h1' := xor_reflTransGen_left hu₁ hpos h₁.1
        have h2' := xor_reflTransGen_left hu₁ hpos h₂.1
        exact (ih₁ hu₁ ⟨h1', fun _ hs ↦ h₁.2 _ (.xor_left N₁ N₂ pref hs)⟩
          ⟨h2', fun _ hs ↦ h₂.2 _ (.xor_left N₁ N₂ pref hs)⟩ h0 hpos).lift_child (b := false) rfl
      · have h1' := xor_reflTransGen_right hu₂ hpos h₁.1
        have h2' := xor_reflTransGen_right hu₂ hpos h₂.1
        exact (ih₂ hu₂ ⟨h1', fun _ hs ↦ h₁.2 _ (.xor_right N₁ N₂ pref hs)⟩
          ⟨h2', fun _ hs ↦ h₂.2 _ (.xor_right N₁ N₂ pref hs)⟩ h0 hpos).lift_child (b := true) rfl
    | and N₁ N₂ ih₁ ih₂ =>
      rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, hint⟩
      · simp at h0
      · rcases and_reflTransGen_decomp hu₁ hu₂ hint hpos h₁.1 with ⟨a₁, b₁, ha₁, hb₁, hab₁⟩
        rcases and_reflTransGen_decomp hu₁ hu₂ hint hpos h₂.1 with ⟨a₂, b₂, ha₂, hb₂, hab₂⟩
        have ha₁_mix := (reflTransGen_modelTransformStepAt_properties hu₁ ha₁).1
        have hb₁_mix := (reflTransGen_modelTransformStepAt_properties hu₂ hb₁).1
        have ha₂_mix := (reflTransGen_modelTransformStepAt_properties hu₁ ha₂).1
        have hb₂_mix := (reflTransGen_modelTransformStepAt_properties hu₂ hb₂).1
        have hnf_a₁ : Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) a₁ :=
          fun _ hs ↦ let ⟨w', hw', hfilt⟩ :=
            exists_interleaving_filter_isSync_left hab₁ hs.properties.2.2.1
          h₁.2 w' (.and_left N₁ N₂ pref hs hb₁_mix hab₁ hw' hfilt)
        have hnf_b₁ : Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) b₁ :=
          fun _ hs ↦ let ⟨w', hw', hfilt⟩ :=
            exists_interleaving_filter_isSync_right hab₁ hs.properties.2.2.1
          h₁.2 w' (.and_right N₁ N₂ pref ha₁_mix hs hab₁ hw' hfilt)
        have hnf_a₂ : Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) a₂ :=
          fun _ hs ↦ let ⟨w', hw', hfilt⟩ :=
            exists_interleaving_filter_isSync_left hab₂ hs.properties.2.2.1
          h₂.2 w' (.and_left N₁ N₂ pref hs hb₂_mix hab₂ hw' hfilt)
        have hnf_b₂ : Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) b₂ :=
          fun _ hs ↦ let ⟨w', hw', hfilt⟩ :=
            exists_interleaving_filter_isSync_right hab₂ hs.properties.2.2.1
          h₂.2 w' (.and_right N₁ N₂ pref ha₂_mix hs hab₂ hw' hfilt)
        have hpa : SkipParallelPermAt N₁ (pref ++ [false]) a₁ a₂ := by
          by_cases h0a : syncCount u₁ = 0
          · rw [eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₁ ⟨ha₁, hnf_a₁⟩ h0a,
              eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₁ ⟨ha₂, hnf_a₂⟩ h0a]
            exact SkipParallelPermAt.refl _
          · exact ih₁ hu₁ ⟨ha₁, hnf_a₁⟩ ⟨ha₂, hnf_a₂⟩ h0a (Nat.pos_of_ne_zero h0a)
        have hpb : SkipParallelPermAt N₂ (pref ++ [true]) b₁ b₂ := by
          by_cases h0b : syncCount u₂ = 0
          · rw [eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₂ ⟨hb₁, hnf_b₁⟩ h0b,
              eq_root_skip_of_hasNormalForm_of_syncCount_zero hu₂ ⟨hb₂, hnf_b₂⟩ h0b]
            exact SkipParallelPermAt.refl _
          · exact ih₂ hu₂ ⟨hb₁, hnf_b₁⟩ ⟨hb₂, hnf_b₂⟩ h0b (Nat.pos_of_ne_zero h0b)
        rcases exists_interleaving_skipParallelPermAt_left
            (fun m hm ↦ prefix_addr_of_mem_mixLangAt ha₁_mix hm)
            (fun m hm ↦ prefix_addr_of_mem_mixLangAt hb₁_mix hm) hpa hab₁ with
          ⟨wMid, hwMid, hpm1⟩
        rcases exists_interleaving_skipParallelPermAt_right
            (fun m hm ↦ prefix_addr_of_mem_mixLangAt ha₂_mix hm)
            (fun m hm ↦ prefix_addr_of_mem_mixLangAt hb₁_mix hm) hpb hwMid with
          ⟨wStar, hwStar, hpm2⟩
        have hfilt1 := (reflTransGen_modelTransformStepAt_properties
          (Or.inr ⟨u₁, hu₁, u₂, hu₂, hint⟩) h₁.1).2.1
        have hfilt2 := (reflTransGen_modelTransformStepAt_properties
          (Or.inr ⟨u₁, hu₁, u₂, hu₂, hint⟩) h₂.1).2.1
        have hfiltStar : wStar.filter ModelStep.isSync = w₂.filter ModelStep.isSync :=
          (hpm1.trans hpm2).filter_isSync_eq.symm.trans (hfilt1.trans hfilt2.symm)
        have hpm3 := skipParallelPermAt_of_same_interleaving N₁ N₂ (a₂.length + b₂.length) rfl
          (fun m hm ↦ prefix_addr_of_mem_mixLangAt ha₂_mix hm)
          (fun m hm ↦ prefix_addr_of_mem_mixLangAt hb₂_mix hm) hwStar hab₂ hfiltStar
        exact (hpm1.trans hpm2).trans hpm3
    | loop N₁ N₂ ih₁ ih₂ =>
      rcases hu with rfl | ⟨u₀, hu₀, pairs, hpairs, rfl⟩
      · simp at h0
      · rcases loop_reflTransGen_tokRel hu₀ hpairs hpos h₁.1 with
          ⟨a₁, ps₁, ha₁, hps₁, rfl, hrel₁⟩
        rcases loop_reflTransGen_tokRel hu₀ hpairs hpos h₂.1 with
          ⟨a₂, ps₂, ha₂, hps₂, rfl, hrel₂⟩
        have hsync₁ := (reflTransGen_modelTransformStepAt_properties
          (Or.inr ⟨u₀, hu₀, pairs, hpairs, rfl⟩) h₁.1).2.2
        have hsync₂ := (reflTransGen_modelTransformStepAt_properties
          (Or.inr ⟨u₀, hu₀, pairs, hpairs, rfl⟩) h₂.1).2.2
        have hskip₁ := mem_skipLangAt_of_isNormalForm_modelTransformStepAt
          (Or.inr ⟨a₁, ha₁, ps₁, hps₁, rfl⟩) h₁.2
        have hskip₂ := mem_skipLangAt_of_isNormalForm_modelTransformStepAt
          (Or.inr ⟨a₂, ha₂, ps₂, hps₂, rfl⟩) h₂.2
        have hne₁ : a₁ ++ loopFlat ps₁ ≠ [.skip pref] := by
          intro heq; rw [heq, syncCount_singleton_skip] at hsync₁
          change 0 = syncCount (u₀ ++ List.flatMap (fun p ↦ p.1 ++ p.2) pairs) at hsync₁; omega
        have hne₂ : a₂ ++ loopFlat ps₂ ≠ [.skip pref] := by
          intro heq; rw [heq, syncCount_singleton_skip] at hsync₂
          change 0 = syncCount (u₀ ++ List.flatMap (fun p ↦ p.1 ++ p.2) pairs) at hsync₂; omega
        rcases hskip₁ with heq | ⟨a₁', ha₁', ps₁', hps₁', hnocyc₁, _, heq₁⟩
        · exact False.elim (hne₁ heq)
        rcases hskip₂ with heq | ⟨a₂', ha₂', ps₂', hps₂', hnocyc₂, _, heq₂⟩
        · exact False.elim (hne₂ heq)
        rcases loop_decomp_unique ha₁ (skipLangAt_subset_mixLangAt _ _ ha₁') hps₁
            (fun p hp ↦ ⟨skipLangAt_subset_mixLangAt _ _ (hps₁' p hp).1,
              skipLangAt_subset_mixLangAt _ _ (hps₁' p hp).2⟩) heq₁ with ⟨rfl, rfl⟩
        rcases loop_decomp_unique ha₂ (skipLangAt_subset_mixLangAt _ _ ha₂') hps₂
            (fun p hp ↦ ⟨skipLangAt_subset_mixLangAt _ _ (hps₂' p hp).1,
              skipLangAt_subset_mixLangAt _ _ (hps₂' p hp).2⟩) heq₂ with ⟨rfl, rfl⟩
        rcases noAdjBR_loopToks_of_skipLang ha₁' hps₁' hnocyc₁ with ⟨hnoadj₁, hflat₁⟩
        rcases noAdjBR_loopToks_of_skipLang ha₂' hps₂' hnocyc₂ with ⟨hnoadj₂, hflat₂⟩
        rw [reduceToks_eq_self_of_noAdjBR hnoadj₁] at hrel₁
        rw [reduceToks_eq_self_of_noAdjBR hnoadj₂] at hrel₂
        have hnf₁_tok := loop_tok_normalForms ha₁ hps₁ h₁.2
        have hnf₂_tok := loop_tok_normalForms ha₂ hps₂ h₂.2
        have hmem_orig : ∀ t ∈ loopToks u₀ pairs,
            (∀ u, t = .liveB u → u ∈ MixLangAt N₁ (pref ++ [false]) ∧ syncCount u ≠ 0) ∧
            (∀ v, t = .liveR v → v ∈ MixLangAt N₂ (pref ++ [true]) ∧ syncCount v ≠ 0) := by
          intro t ht
          simp only [loopToks, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | ⟨⟨pv, pu⟩, hp_mem, ht'⟩
          · refine ⟨fun u hu' ↦ ?_,
              fun v hv' ↦ (by unfold mkBodyTok at hv'; split_ifs at hv')⟩
            unfold mkBodyTok at hu'; split_ifs at hu' with h0u
            cases hu'; exact ⟨hu₀, h0u⟩
          · rcases ht' with rfl | rfl
            · refine ⟨fun u hu' ↦ (by unfold mkRedoTok at hu'; split_ifs at hu'),
                fun v hv' ↦ ?_⟩
              unfold mkRedoTok at hv'; split_ifs at hv' with h0v
              cases hv'; exact ⟨(hpairs _ hp_mem).1, h0v⟩
            · refine ⟨fun u hu' ↦ ?_,
                fun v hv' ↦ (by unfold mkBodyTok at hv'; split_ifs at hv')⟩
              unfold mkBodyTok at hu'; split_ifs at hu' with h0u
              cases hu'; exact ⟨(hpairs _ hp_mem).2, h0u⟩
        have hmem_red : ∀ t ∈ reduceToks (loopToks u₀ pairs),
            (∀ u, t = .liveB u → u ∈ MixLangAt N₁ (pref ++ [false]) ∧ syncCount u ≠ 0) ∧
            (∀ v, t = .liveR v → v ∈ MixLangAt N₂ (pref ++ [true]) ∧ syncCount v ≠ 0) :=
          fun t ht ↦ hmem_orig t (mem_reduceToks_subset ht)
        rw [← hflat₁, ← hflat₂]
        suffices hflat_perm : ∀ {ts₀ ts₁ ts₂ : List (LoopTok A)},
            List.Forall₂ (TokRel N₁ N₂ pref) ts₀ ts₁ →
            List.Forall₂ (TokRel N₁ N₂ pref) ts₀ ts₂ →
            (∀ t ∈ ts₀,
              (∀ u, t = .liveB u → u ∈ MixLangAt N₁ (pref ++ [false]) ∧ syncCount u ≠ 0) ∧
              (∀ v, t = .liveR v → v ∈ MixLangAt N₂ (pref ++ [true]) ∧ syncCount v ≠ 0)) →
            (∀ t ∈ ts₁,
              (∀ u, t = .liveB u →
                Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) u) ∧
              (∀ v, t = .liveR v →
                Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) v)) →
            (∀ t ∈ ts₂,
              (∀ u, t = .liveB u →
                Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) u) ∧
              (∀ v, t = .liveR v →
                Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) v)) →
            SkipParallelPermAt (.loop N₁ N₂) pref (flatLoopToks pref ts₁)
              (flatLoopToks pref ts₂) from
          hflat_perm hrel₁ hrel₂ hmem_red hnf₁_tok hnf₂_tok
        intro ts₀ ts₁ ts₂ hr₁ hr₂ hm₀ hnf₁ hnf₂
        induction hr₁ generalizing ts₂ with
        | nil => cases hr₂; exact SkipParallelPermAt.refl _
        | @cons t₀ t₁ _ _ ht₁ _ ih_f =>
          cases hr₂ with
          | @cons _ t₂ _ _ ht₂ hr₂' =>
            have hrest := ih_f hr₂' (fun t ht ↦ hm₀ t (List.mem_cons_of_mem _ ht))
              (fun t ht ↦ hnf₁ t (List.mem_cons_of_mem _ ht))
              (fun t ht ↦ hnf₂ t (List.mem_cons_of_mem _ ht))
            have hhd_perm : SkipParallelPermAt (.loop N₁ N₂) pref
                (flatLoopTok pref t₁) (flatLoopTok pref t₂) := by
              cases ht₁ with
              | skipB => cases ht₂; exact SkipParallelPermAt.refl _
              | skipR => cases ht₂; exact SkipParallelPermAt.refl _
              | liveB hu₁ =>
                cases ht₂ with
                | liveB hu₂ =>
                  rcases (hm₀ _ List.mem_cons_self).1 _ rfl with ⟨hum, h0u⟩
                  exact (ih₁ hum ⟨hu₁, (hnf₁ _ List.mem_cons_self).1 _ rfl⟩
                    ⟨hu₂, (hnf₂ _ List.mem_cons_self).1 _ rfl⟩ h0u
                    (Nat.pos_of_ne_zero h0u)).lift_child (b := false) rfl
              | liveR hv₁ =>
                cases ht₂ with
                | liveR hv₂ =>
                  rcases (hm₀ _ List.mem_cons_self).2 _ rfl with ⟨hvm, h0v⟩
                  exact (ih₂ hvm ⟨hv₁, (hnf₁ _ List.mem_cons_self).2 _ rfl⟩
                    ⟨hv₂, (hnf₂ _ List.mem_cons_self).2 _ rfl⟩ h0v
                    (Nat.pos_of_ne_zero h0v)).lift_child (b := true) rfl
            simpa [flatLoopToks, List.flatMap_cons] using hhd_perm.append hrest

/-- Root-level specialization: any two `ModelTransformStep N`-normal forms of `u ∈ MixLang N` are
related by `SkipParallelPerm N`. -/
theorem skipParallelPerm_of_hasNormalForm_modelTransformStep
    {N : SBWFNet A} {u w₁ w₂ : List (ModelStep A)} (hu : u ∈ MixLang N)
    (h₁ : Relation.HasNormalForm (ModelTransformStep N) u w₁)
    (h₂ : Relation.HasNormalForm (ModelTransformStep N) u w₂) :
    SkipParallelPerm N w₁ w₂ :=
  skipParallelPermAt_of_hasNormalForm_modelTransformStepAt hu h₁ h₂

end Papers.arxiv_2506_10345

end
