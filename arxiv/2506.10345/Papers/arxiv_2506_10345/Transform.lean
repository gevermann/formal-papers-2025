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

public import Papers.arxiv_2506_10345.SkipAlignments

/-!
# Transformation Rules (L1–L4, C1–C2) and Lemma 9

This module formalizes Section 4.2 (*Transforming Alignments to Skip Alignments*) of
`arXiv:2506.10345v1` under standard Lean axioms: lifting rules `(L1–L4)`, loop cycling rules
`(C1–C2)`, strong normalization, and Lemma 9.

## Main declarations
* `Papers.arxiv_2506_10345.ModelStep.skipWeight`, `Papers.arxiv_2506_10345.modelSkipWeight`,
  `Papers.arxiv_2506_10345.MixPairs`, `Papers.arxiv_2506_10345.loopFlat`,
  `Papers.arxiv_2506_10345.ModelTransformStepAt`, `Papers.arxiv_2506_10345.ModelTransformStep`.
* `Papers.arxiv_2506_10345.ModelTransformStepAt.properties`,
  `Papers.arxiv_2506_10345.reflTransGen_modelTransformStepAt_properties`,
  `Papers.arxiv_2506_10345.isTerminating_modelTransformStepAt`,
  `Papers.arxiv_2506_10345.mem_skipLangAt_of_isNormalForm_modelTransformStepAt`.
* `Papers.arxiv_2506_10345.weaveModel`, `Papers.arxiv_2506_10345.TransformStep`,
  `Papers.arxiv_2506_10345.alignSkipWeight`,
  `Papers.arxiv_2506_10345.isTerminating_transformStep`,
  `Papers.arxiv_2506_10345.isSkipAlignment_of_transformNormalForm`,
  `Papers.arxiv_2506_10345.isSkipAlignment_of_hasNormalForm_transformStep`,
  `Papers.arxiv_2506_10345.exists_skipAlignment_of_transform`:
  Lemma 9.

## Source correspondence
* `sections/proofs.tex`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2506_10345

variable {A : Type*}

/-! ### 1. Model-Level Transformation Rules (L1–L4, C1–C2) -/

/-- Skip weight of a single `ModelStep` (`0` on `.sync`, `1 + addr.length` on `.skip addr`). -/
@[simp, grind =] def ModelStep.skipWeight : ModelStep A → ℕ
  | .sync _ _ => 0
  | .skip addr => 1 + addr.length

/-- Total skip weight of a model step sequence `u`. -/
def modelSkipWeight (u : List (ModelStep A)) : ℕ := (u.map ModelStep.skipWeight).sum

/-- Definitional expansion of `modelSkipWeight`. -/
theorem modelSkipWeight_def (u : List (ModelStep A)) :
    modelSkipWeight u = (u.map ModelStep.skipWeight).sum := rfl

/-- `modelSkipWeight` of `[]` is `0`. -/
@[simp, grind =] theorem modelSkipWeight_nil : modelSkipWeight (A := A) [] = 0 := rfl

/-- `modelSkipWeight` of `m :: u`. -/
@[simp, grind =] theorem modelSkipWeight_cons (m : ModelStep A) (u : List (ModelStep A)) :
    modelSkipWeight (m :: u) = m.skipWeight + modelSkipWeight u := rfl

/-- `modelSkipWeight` distributes over list append. -/
@[simp, grind =] theorem modelSkipWeight_append (u v : List (ModelStep A)) :
    modelSkipWeight (u ++ v) = modelSkipWeight u + modelSkipWeight v := by simp [modelSkipWeight]

/-- `modelSkipWeight` is additive across any interleaving. -/
theorem IsInterleaving.modelSkipWeight_eq {u₁ u₂ w : List (ModelStep A)}
    (h : IsInterleaving u₁ u₂ w) : modelSkipWeight w = modelSkipWeight u₁ + modelSkipWeight u₂ := by
  induction h with | nil => rfl | left _ _ ih | right _ _ ih => simp [ih]; omega

/-- Predicate stating that every redo-body pair in `pairs` belongs to `MixLangAt`. -/
abbrev MixPairs (N₁ N₂ : SBWFNet A) (pref : BlockAddr)
    (pairs : List (List (ModelStep A) × List (ModelStep A))) : Prop :=
  ∀ p ∈ pairs, p.1 ∈ MixLangAt N₂ (pref ++ [true]) ∧ p.2 ∈ MixLangAt N₁ (pref ++ [false])

/-- Concatenation of redo-body execution pairs in a loop block. -/
abbrev loopFlat (pairs : List (List (ModelStep A) × List (ModelStep A))) :
    List (ModelStep A) := pairs.flatMap (fun p ↦ p.1 ++ p.2)

/-- Single-step transformation relation `ModelTransformStepAt N pref u u'` on model executions in
`MixLangAt N pref`, formalizing L1–L4, C1–C2, and structural congruence inside sub-blocks. -/
inductive ModelTransformStepAt :
    SBWFNet A → BlockAddr → List (ModelStep A) → List (ModelStep A) → Prop where
  | l1_seq (N₁ N₂ : SBWFNet A) (pref : BlockAddr) :
      ModelTransformStepAt (.seq N₁ N₂) pref
        ([.skip (pref ++ [false])] ++ [.skip (pref ++ [true])]) [.skip pref]
  | l2_xor_left (N₁ N₂ : SBWFNet A) (pref : BlockAddr) :
      ModelTransformStepAt (.xor N₁ N₂) pref [.skip (pref ++ [false])] [.skip pref]
  | l2_xor_right (N₁ N₂ : SBWFNet A) (pref : BlockAddr) :
      ModelTransformStepAt (.xor N₁ N₂) pref [.skip (pref ++ [true])] [.skip pref]
  | l3_and (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (w : List (ModelStep A)) :
      IsInterleaving [.skip (pref ++ [false])] [.skip (pref ++ [true])] w →
      ModelTransformStepAt (.and N₁ N₂) pref w [.skip pref]
  | l4_loop (N₁ N₂ : SBWFNet A) (pref : BlockAddr) :
      ModelTransformStepAt (.loop N₁ N₂) pref [.skip (pref ++ [false])] [.skip pref]
  | c1_loop_head (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (u₁ : List (ModelStep A))
      (rest : List (List (ModelStep A) × List (ModelStep A))) :
      u₁ ∈ MixLangAt N₁ (pref ++ [false]) → MixPairs N₁ N₂ pref rest →
      ModelTransformStepAt (.loop N₁ N₂) pref
        ([.skip (pref ++ [false])] ++ loopFlat (([ModelStep.skip (pref ++ [true])], u₁) :: rest))
        (u₁ ++ loopFlat rest)
  | c1_loop_inner (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (u₀ vᵢ uNext : List (ModelStep A))
      (pre suf : List (List (ModelStep A) × List (ModelStep A))) :
      u₀ ∈ MixLangAt N₁ (pref ++ [false]) → vᵢ ∈ MixLangAt N₂ (pref ++ [true]) →
      uNext ∈ MixLangAt N₁ (pref ++ [false]) →
      MixPairs N₁ N₂ pref pre → MixPairs N₁ N₂ pref suf →
      ModelTransformStepAt (.loop N₁ N₂) pref
        (u₀ ++ loopFlat (pre ++ [(vᵢ, [ModelStep.skip (pref ++ [false])]),
          ([ModelStep.skip (pref ++ [true])], uNext)] ++ suf))
        (u₀ ++ loopFlat (pre ++ [(vᵢ, uNext)] ++ suf))
  | c2_loop (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (u₀ : List (ModelStep A))
      (pre suf : List (List (ModelStep A) × List (ModelStep A))) :
      u₀ ∈ MixLangAt N₁ (pref ++ [false]) → MixPairs N₁ N₂ pref pre → MixPairs N₁ N₂ pref suf →
      ModelTransformStepAt (.loop N₁ N₂) pref
        (u₀ ++ loopFlat (pre ++ [([ModelStep.skip (A := A) (pref ++ [true])],
          [ModelStep.skip (A := A) (pref ++ [false])])] ++ suf)) (u₀ ++ loopFlat (pre ++ suf))
  | seq_left (N₁ N₂ : SBWFNet A) (pref : BlockAddr) {u₁ u₁' u₂ : List (ModelStep A)} :
      ModelTransformStepAt N₁ (pref ++ [false]) u₁ u₁' → u₂ ∈ MixLangAt N₂ (pref ++ [true]) →
      ModelTransformStepAt (.seq N₁ N₂) pref (u₁ ++ u₂) (u₁' ++ u₂)
  | seq_right (N₁ N₂ : SBWFNet A) (pref : BlockAddr) {u₁ u₂ u₂' : List (ModelStep A)} :
      u₁ ∈ MixLangAt N₁ (pref ++ [false]) → ModelTransformStepAt N₂ (pref ++ [true]) u₂ u₂' →
      ModelTransformStepAt (.seq N₁ N₂) pref (u₁ ++ u₂) (u₁ ++ u₂')
  | xor_left (N₁ N₂ : SBWFNet A) (pref : BlockAddr) {u u' : List (ModelStep A)} :
      ModelTransformStepAt N₁ (pref ++ [false]) u u' → ModelTransformStepAt (.xor N₁ N₂) pref u u'
  | xor_right (N₁ N₂ : SBWFNet A) (pref : BlockAddr) {u u' : List (ModelStep A)} :
      ModelTransformStepAt N₂ (pref ++ [true]) u u' → ModelTransformStepAt (.xor N₁ N₂) pref u u'
  | and_left (N₁ N₂ : SBWFNet A) (pref : BlockAddr) {u₁ u₁' u₂ w w' : List (ModelStep A)} :
      ModelTransformStepAt N₁ (pref ++ [false]) u₁ u₁' → u₂ ∈ MixLangAt N₂ (pref ++ [true]) →
      IsInterleaving u₁ u₂ w → IsInterleaving u₁' u₂ w' →
      w'.filter ModelStep.isSync = w.filter ModelStep.isSync →
      ModelTransformStepAt (.and N₁ N₂) pref w w'
  | and_right (N₁ N₂ : SBWFNet A) (pref : BlockAddr) {u₁ u₂ u₂' w w' : List (ModelStep A)} :
      u₁ ∈ MixLangAt N₁ (pref ++ [false]) → ModelTransformStepAt N₂ (pref ++ [true]) u₂ u₂' →
      IsInterleaving u₁ u₂ w → IsInterleaving u₁ u₂' w' →
      w'.filter ModelStep.isSync = w.filter ModelStep.isSync →
      ModelTransformStepAt (.and N₁ N₂) pref w w'
  | loop_head (N₁ N₂ : SBWFNet A) (pref : BlockAddr) {u₀ u₀' : List (ModelStep A)}
      (pairs : List (List (ModelStep A) × List (ModelStep A))) :
      ModelTransformStepAt N₁ (pref ++ [false]) u₀ u₀' → MixPairs N₁ N₂ pref pairs →
      ModelTransformStepAt (.loop N₁ N₂) pref (u₀ ++ loopFlat pairs) (u₀' ++ loopFlat pairs)
  | loop_pair_redo (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (u₀ : List (ModelStep A))
      {v v' : List (ModelStep A)} (u : List (ModelStep A))
      (pre suf : List (List (ModelStep A) × List (ModelStep A))) :
      u₀ ∈ MixLangAt N₁ (pref ++ [false]) → ModelTransformStepAt N₂ (pref ++ [true]) v v' →
      u ∈ MixLangAt N₁ (pref ++ [false]) → MixPairs N₁ N₂ pref pre → MixPairs N₁ N₂ pref suf →
      ModelTransformStepAt (.loop N₁ N₂) pref
        (u₀ ++ loopFlat (pre ++ [(v, u)] ++ suf)) (u₀ ++ loopFlat (pre ++ [(v', u)] ++ suf))
  | loop_pair_body (N₁ N₂ : SBWFNet A) (pref : BlockAddr) (u₀ v : List (ModelStep A))
      {u u' : List (ModelStep A)} (pre suf : List (List (ModelStep A) × List (ModelStep A))) :
      u₀ ∈ MixLangAt N₁ (pref ++ [false]) → v ∈ MixLangAt N₂ (pref ++ [true]) →
      ModelTransformStepAt N₁ (pref ++ [false]) u u' →
      MixPairs N₁ N₂ pref pre → MixPairs N₁ N₂ pref suf →
      ModelTransformStepAt (.loop N₁ N₂) pref
        (u₀ ++ loopFlat (pre ++ [(v, u)] ++ suf)) (u₀ ++ loopFlat (pre ++ [(v, u')] ++ suf))

/-- Root-level model transformation step relation `ModelTransformStep N`. -/
def ModelTransformStep (N : SBWFNet A) : List (ModelStep A) → List (ModelStep A) → Prop :=
  ModelTransformStepAt N []

/-- Definitional expansion of `ModelTransformStep`. -/
theorem modelTransformStep_def (N : SBWFNet A) :
    ModelTransformStep N = ModelTransformStepAt N [] := rfl

private lemma mixPairs_append_singleton {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {pre suf : List (List (ModelStep A) × List (ModelStep A))}
    {v u : List (ModelStep A)} (hpre : MixPairs N₁ N₂ pref pre) (hsuf : MixPairs N₁ N₂ pref suf)
    (hv : v ∈ MixLangAt N₂ (pref ++ [true])) (hu : u ∈ MixLangAt N₁ (pref ++ [false])) :
    MixPairs N₁ N₂ pref (pre ++ [(v, u)] ++ suf) := by
  intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with (hp | rfl) | hp; exacts [hpre p hp, ⟨hv, hu⟩, hsuf p hp]

/-- `ModelTransformStepAt` preserves `MixLangAt`, synchronous steps, and decreases skip weight. -/
theorem ModelTransformStepAt.properties {N : SBWFNet A} {pref : BlockAddr}
    {u u' : List (ModelStep A)} (h : ModelTransformStepAt N pref u u') :
    u ∈ MixLangAt N pref ∧ u' ∈ MixLangAt N pref ∧
      u'.filter ModelStep.isSync = u.filter ModelStep.isSync ∧
      modelSkipWeight u' < modelSkipWeight u := by
  induction h with
  | l1_seq _ _ _ =>
    exact ⟨Or.inr ⟨_, skip_mem_mixLangAt _ _, _, skip_mem_mixLangAt _ _, rfl⟩,
      skip_mem_mixLangAt _ _, rfl, by simp; omega⟩
  | l2_xor_left _ _ _ =>
    exact ⟨Or.inl (Or.inr (skip_mem_mixLangAt _ _)), skip_mem_mixLangAt _ _, rfl, by simp⟩
  | l2_xor_right _ _ _ =>
    exact ⟨Or.inr (skip_mem_mixLangAt _ _), skip_mem_mixLangAt _ _, rfl, by simp⟩
  | l3_and _ _ _ w hw =>
    have hsync : w.filter ModelStep.isSync = [] := List.filter_eq_nil_iff.mpr fun m hm ↦ by
      rcases (hw.mem_iff m).mp hm with h | h <;> { simp only [List.mem_singleton] at h; simp [h] }
    refine ⟨Or.inr ⟨_, skip_mem_mixLangAt _ _, _, skip_mem_mixLangAt _ _, hw⟩,
      skip_mem_mixLangAt _ _, hsync.symm, by rw [hw.modelSkipWeight_eq]; simp; omega⟩
  | l4_loop _ _ _ =>
    exact ⟨Or.inr ⟨_, skip_mem_mixLangAt _ _, [], by simp, by simp⟩,
      skip_mem_mixLangAt _ _, rfl, by simp⟩
  | c1_loop_head _ _ _ u₁ rest hu₁ hrest =>
    refine ⟨Or.inr ⟨_, skip_mem_mixLangAt _ _, (_, u₁) :: rest, ?_, rfl⟩,
      Or.inr ⟨u₁, hu₁, rest, hrest, rfl⟩, by simp [loopFlat, List.filter_append],
      by simp [loopFlat]; omega⟩
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    exacts [⟨skip_mem_mixLangAt _ _, hu₁⟩, hrest p hp']
  | c1_loop_inner _ _ _ u₀ vᵢ uNext pre suf hu₀ hvᵢ huNext hpre hsuf =>
    refine ⟨Or.inr ⟨u₀, hu₀, _, ?_, rfl⟩,
      Or.inr ⟨u₀, hu₀, _, mixPairs_append_singleton hpre hsuf hvᵢ huNext, rfl⟩,
      by simp [loopFlat, List.flatMap_append, List.filter_append, List.append_assoc],
      by simp [loopFlat, List.flatMap_append]; omega⟩
    intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | rfl | rfl) | hp
    exacts [hpre p hp, ⟨hvᵢ, skip_mem_mixLangAt _ _⟩, ⟨skip_mem_mixLangAt _ _, huNext⟩, hsuf p hp]
  | c2_loop _ _ _ u₀ pre suf hu₀ hpre hsuf =>
    refine ⟨Or.inr ⟨u₀, hu₀, _,
        mixPairs_append_singleton hpre hsuf (skip_mem_mixLangAt _ _) (skip_mem_mixLangAt _ _), rfl⟩,
      Or.inr ⟨u₀, hu₀, _, fun p hp ↦ (List.mem_append.mp hp).elim (hpre p) (hsuf p), rfl⟩,
      by simp [loopFlat, List.flatMap_append, List.filter_append, List.append_assoc],
      by simp [loopFlat, List.flatMap_append]; omega⟩
  | seq_left _ _ _ _ hu₂ ih =>
    rcases ih with ⟨hu₁, hu₁', hsync, hlt⟩
    exact ⟨Or.inr ⟨_, hu₁, _, hu₂, rfl⟩, Or.inr ⟨_, hu₁', _, hu₂, rfl⟩,
      by simp [List.filter_append, hsync], by simp; omega⟩
  | seq_right _ _ _ hu₁ _ ih =>
    rcases ih with ⟨hu₂, hu₂', hsync, hlt⟩
    exact ⟨Or.inr ⟨_, hu₁, _, hu₂, rfl⟩, Or.inr ⟨_, hu₁, _, hu₂', rfl⟩,
      by simp [List.filter_append, hsync], by simp; omega⟩
  | xor_left _ _ _ _ ih => exact ⟨Or.inl (Or.inr ih.1), Or.inl (Or.inr ih.2.1), ih.2.2⟩
  | xor_right _ _ _ _ ih => exact ⟨Or.inr ih.1, Or.inr ih.2.1, ih.2.2⟩
  | and_left _ _ _ _ hu₂ hw hw' hsync ih =>
    rcases ih with ⟨hu₁, hu₁', _, hlt⟩
    exact ⟨Or.inr ⟨_, hu₁, _, hu₂, hw⟩, Or.inr ⟨_, hu₁', _, hu₂, hw'⟩, hsync,
      by rw [hw.modelSkipWeight_eq, hw'.modelSkipWeight_eq]; omega⟩
  | and_right _ _ _ hu₁ _ hw hw' hsync ih =>
    rcases ih with ⟨hu₂, hu₂', _, hlt⟩
    exact ⟨Or.inr ⟨_, hu₁, _, hu₂, hw⟩, Or.inr ⟨_, hu₁, _, hu₂', hw'⟩, hsync,
      by rw [hw.modelSkipWeight_eq, hw'.modelSkipWeight_eq]; omega⟩
  | loop_head _ _ _ pairs _ hpairs ih =>
    rcases ih with ⟨hu₀, hu₀', hsync, hlt⟩
    exact ⟨Or.inr ⟨_, hu₀, pairs, hpairs, rfl⟩, Or.inr ⟨_, hu₀', pairs, hpairs, rfl⟩,
      by simp [List.filter_append, hsync], by simp; omega⟩
  | loop_pair_redo _ _ _ u₀ u pre suf hu₀ _ hu hpre hsuf ih =>
    rcases ih with ⟨hv, hv', hsync, hlt⟩
    exact ⟨Or.inr ⟨u₀, hu₀, _, mixPairs_append_singleton hpre hsuf hv hu, rfl⟩,
      Or.inr ⟨u₀, hu₀, _, mixPairs_append_singleton hpre hsuf hv' hu, rfl⟩,
      by simp [loopFlat, List.flatMap_append, List.filter_append, hsync, List.append_assoc],
      by simp [loopFlat, List.flatMap_append]; omega⟩
  | loop_pair_body _ _ _ u₀ v pre suf hu₀ hv _ hpre hsuf ih =>
    rcases ih with ⟨hu, hu', hsync, hlt⟩
    exact ⟨Or.inr ⟨u₀, hu₀, _, mixPairs_append_singleton hpre hsuf hv hu, rfl⟩,
      Or.inr ⟨u₀, hu₀, _, mixPairs_append_singleton hpre hsuf hv hu', rfl⟩,
      by simp [loopFlat, List.flatMap_append, List.filter_append, hsync, List.append_assoc],
      by simp [loopFlat, List.flatMap_append]; omega⟩

/-- Multi-step `ModelTransformStepAt` preserves `MixLangAt`, `filter isSync`, and `syncCount`. -/
theorem reflTransGen_modelTransformStepAt_properties {N : SBWFNet A} {pref : BlockAddr}
    {u u' : List (ModelStep A)} (hu : u ∈ MixLangAt N pref)
    (h : Relation.ReflTransGen (ModelTransformStepAt N pref) u u') :
    u' ∈ MixLangAt N pref ∧
      u'.filter ModelStep.isSync = u.filter ModelStep.isSync ∧
      syncCount u' = syncCount u := by
  induction h with
  | refl => exact ⟨hu, rfl, rfl⟩
  | tail _ hstep ih =>
    rcases hstep.properties with ⟨_, hu', hfilt, _⟩
    have hf := hfilt.trans ih.2.1
    exact ⟨hu', hf, by rw [syncCount_eq_length_filter, syncCount_eq_length_filter, hf]⟩

/-- `ModelTransformStepAt N pref` is terminating (strongly normalizing). -/
theorem isTerminating_modelTransformStepAt (N : SBWFNet A) (pref : BlockAddr) :
    Relation.IsTerminating (ModelTransformStepAt N pref) :=
  Subrelation.wf (fun h ↦ h.properties.2.2.2) (InvImage.wf modelSkipWeight wellFounded_lt)

private lemma interleaving_filter_left {u₁ u₂ w : List (ModelStep A)}
    (h : IsInterleaving u₁ u₂ w) :
    ∃ w₀, IsInterleaving (u₁.filter ModelStep.isSync) u₂ w₀ ∧
      w₀.filter ModelStep.isSync = w.filter ModelStep.isSync := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | left x _ ih =>
    rcases ih with ⟨w₀, hw₀, hfilt⟩; cases hx : x.isSync
    exacts [⟨w₀, by simpa [hx] using hw₀, by simp [hx, hfilt]⟩,
      ⟨x :: w₀, by simpa [hx] using IsInterleaving.left x hw₀, by simp [hx, hfilt]⟩]
  | right y _ ih =>
    rcases ih with ⟨w₀, hw₀, hfilt⟩
    exact ⟨y :: w₀, .right y hw₀, by cases hy : y.isSync <;> simp [hy, hfilt]⟩

private lemma interleaving_unfilter_left :
    ∀ (u₁' : List (ModelStep A)) {u₂ w₀ : List (ModelStep A)},
      IsInterleaving (u₁'.filter ModelStep.isSync) u₂ w₀ →
      ∃ w', IsInterleaving u₁' u₂ w' ∧ w'.filter ModelStep.isSync = w₀.filter ModelStep.isSync
  | [], _, _, hw₀ => ⟨_, .nil_left _, by rw [isInterleaving_nil_left_iff.mp hw₀]⟩
  | m :: u₁Rest, u₂, w₀, hw₀ => by
    cases hm : m.isSync
    · simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte] at hw₀
      rcases interleaving_unfilter_left u₁Rest hw₀ with ⟨wRest, hwRest, hfilt⟩
      exact ⟨m :: wRest, .left m hwRest, by simp [hm, hfilt]⟩
    · simp only [List.filter_cons, hm, ↓reduceIte] at hw₀
      suffices hinner : ∀ (u₂ w₀ : List (ModelStep A)),
          IsInterleaving (m :: u₁Rest.filter ModelStep.isSync) u₂ w₀ →
          ∃ w', IsInterleaving (m :: u₁Rest) u₂ w' ∧
            w'.filter ModelStep.isSync = w₀.filter ModelStep.isSync from hinner u₂ w₀ hw₀
      intro u₂; induction u₂ with
      | nil =>
        intro w₀ hw; have heq := isInterleaving_nil_right_iff.mp hw; subst heq
        rcases interleaving_unfilter_left u₁Rest (.nil_right _) with ⟨wRest, hwRest, hfilt⟩
        exact ⟨m :: wRest, .left m hwRest, by simp [hm, hfilt]⟩
      | cons y u₂' ih₂ =>
        intro w₀ hw; cases hw with
        | left _ hw' =>
          rcases interleaving_unfilter_left u₁Rest hw' with ⟨wRest, hwRest, hfilt⟩
          exact ⟨m :: wRest, .left m hwRest, by simp [hm, hfilt]⟩
        | right _ hw' =>
          rcases ih₂ _ hw' with ⟨wRest, hwRest, hfilt⟩
          exact ⟨y :: wRest, .right y hwRest, by cases hy : y.isSync <;> simp [hy, hfilt]⟩

/-- Given `IsInterleaving u₁ u₂ w` and `u₁'` with the same synchronous subsequence as `u₁`, there
exists an interleaving `w'` of `u₁'` and `u₂` preserving the synchronous subsequence of `w`. -/
theorem exists_interleaving_filter_isSync_left {u₁ u₂ w u₁' : List (ModelStep A)}
    (h : IsInterleaving u₁ u₂ w) (hs : u₁'.filter ModelStep.isSync = u₁.filter ModelStep.isSync) :
    ∃ w', IsInterleaving u₁' u₂ w' ∧ w'.filter ModelStep.isSync = w.filter ModelStep.isSync := by
  rcases interleaving_filter_left h with ⟨w₀, hw₀, hfilt₀⟩; rw [← hs] at hw₀
  rcases interleaving_unfilter_left u₁' hw₀ with ⟨w', hw', hfilt'⟩
  exact ⟨w', hw', hfilt'.trans hfilt₀⟩

/-- Symmetric right-branch counterpart of `exists_interleaving_filter_isSync_left`. -/
theorem exists_interleaving_filter_isSync_right {u₁ u₂ w u₂' : List (ModelStep A)}
    (h : IsInterleaving u₁ u₂ w) (hs : u₂'.filter ModelStep.isSync = u₂.filter ModelStep.isSync) :
    ∃ w', IsInterleaving u₁ u₂' w' ∧ w'.filter ModelStep.isSync = w.filter ModelStep.isSync := by
  rcases exists_interleaving_filter_isSync_left h.symm hs with ⟨w', hw', hfilt⟩
  exact ⟨w', hw'.symm, hfilt⟩

/-- In a `ModelTransformStepAt (.loop N₁ N₂) pref`-normal form, `NoLoopSkipCycle` holds. -/
theorem noLoopSkipCycle_of_not_loop_cycle {N₁ N₂ : SBWFNet A} {pref : BlockAddr}
    {u₀ : List (ModelStep A)} {pairs : List (List (ModelStep A) × List (ModelStep A))}
    (hu₀ : u₀ ∈ MixLangAt N₁ (pref ++ [false])) (hpairs : MixPairs N₁ N₂ pref pairs)
    (hnf : Relation.IsNormalForm (ModelTransformStepAt (.loop N₁ N₂) pref)
      (u₀ ++ loopFlat pairs)) :
    NoLoopSkipCycle (pref ++ [false]) (pref ++ [true]) u₀ pairs := by
  suffices haux :
      ∀ (rem pre : List (List (ModelStep A) × List (ModelStep A))) (uPrev : List (ModelStep A)),
        MixPairs N₁ N₂ pref pre → uPrev ∈ MixLangAt N₁ (pref ++ [false]) → MixPairs N₁ N₂ pref rem →
        ((pre = [] ∧ uPrev = u₀ ∧ rem = pairs) ∨
          ∃ pre₀ vPrev, pre = pre₀ ++ [(vPrev, uPrev)] ∧ pairs = pre ++ rem) →
        NoLoopSkipCycle (pref ++ [false]) (pref ++ [true]) uPrev rem from
    haux pairs [] u₀ (by simp) hu₀ hpairs (Or.inl ⟨rfl, rfl, rfl⟩)
  intro rem; induction rem with
  | nil => intros; trivial
  | cons pair rest ih =>
    rcases pair with ⟨v, uNext⟩; intro pre uPrev hpre huPrev hrem hsplit
    have hv := (hrem (v, uNext) List.mem_cons_self).1
    have huNext := (hrem (v, uNext) List.mem_cons_self).2
    have hrest : MixPairs N₁ N₂ pref rest := fun p hp ↦ hrem p (List.mem_cons_of_mem _ hp)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; rcases hsplit with ⟨rfl, rfl, rfl⟩ | ⟨pre₀, vPrev, rfl, hpairs_eq⟩
      · exact hnf _ (.c1_loop_head N₁ N₂ pref uNext rest huNext hrest)
      · have hpre₀ : MixPairs N₁ N₂ pref pre₀ := fun p hp ↦ hpre p (List.mem_append_left _ hp)
        have hvPrev := (hpre (vPrev, [.skip (pref ++ [false])]) (by simp)).1
        have hstep := ModelTransformStepAt.c1_loop_inner N₁ N₂ pref u₀ vPrev uNext pre₀ rest
          hu₀ hvPrev huNext hpre₀ hrest
        have heq_pairs : pairs =
            pre₀ ++ [(vPrev, [.skip (pref ++ [false])]), ([.skip (pref ++ [true])], uNext)] ++
              rest := by simpa [List.append_assoc] using hpairs_eq
        rw [← heq_pairs] at hstep; exact hnf _ hstep
    · rintro ⟨rfl, rfl⟩
      have hpairs_eq : pairs =
          pre ++ [([ModelStep.skip (A := A) (pref ++ [true])],
            [ModelStep.skip (A := A) (pref ++ [false])])] ++ rest := by
        rcases hsplit with ⟨rfl, _, rfl⟩ | ⟨_, _, _, hpeq⟩
        exacts [by simp, by simpa [List.append_assoc] using hpeq]
      have hstep := ModelTransformStepAt.c2_loop N₁ N₂ pref u₀ pre rest hu₀ hpre hrest
      rw [← hpairs_eq] at hstep; exact hnf _ hstep
    · refine ih (pre ++ [(v, uNext)]) uNext ?_ huNext hrest ?_
      · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl; exacts [hpre p hp, ⟨hv, huNext⟩]
      · right; rcases hsplit with ⟨rfl, rfl, rfl⟩ | ⟨pre₀, vPrev, rfl, hpairs_eq⟩
        exacts [⟨[], v, rfl, rfl⟩,
          ⟨pre₀ ++ [(vPrev, uPrev)], v, rfl, by simpa [List.append_assoc] using hpairs_eq⟩]

private abbrev SkipPairsAt (N₁ N₂ : SBWFNet A) (pref : BlockAddr)
    (pairs : List (List (ModelStep A) × List (ModelStep A))) : Prop :=
  ∀ p ∈ pairs, p.1 ∈ SkipLangAt N₂ (pref ++ [true]) ∧ p.2 ∈ SkipLangAt N₁ (pref ++ [false])

/-- Any `u ∈ MixLangAt N pref` in `ModelTransformStepAt N pref`-normal form is in `SkipLangAt`. -/
theorem mem_skipLangAt_of_isNormalForm_modelTransformStepAt
    {N : SBWFNet A} {pref : BlockAddr} {u : List (ModelStep A)} (hu : u ∈ MixLangAt N pref)
    (hnf : Relation.IsNormalForm (ModelTransformStepAt N pref) u) : u ∈ SkipLangAt N pref := by
  induction N generalizing pref u with
  | act _ | tau => exact hu
  | seq N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, rfl⟩; · exact Or.inl rfl
    · refine Or.inr ⟨u₁, ih₁ hu₁ (fun _ h₁ ↦ hnf _ (.seq_left N₁ N₂ pref h₁ hu₂)),
        u₂, ih₂ hu₂ (fun _ h₂ ↦ hnf _ (.seq_right N₁ N₂ pref hu₁ h₂)), ?_, rfl⟩
      rintro ⟨rfl, rfl⟩; exact hnf [.skip pref] (.l1_seq N₁ N₂ pref)
  | xor N₁ N₂ ih₁ ih₂ =>
    rcases hu with (rfl | hu₁) | hu₂; · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨ih₁ hu₁ (fun _ h₁ ↦ hnf _ (.xor_left N₁ N₂ pref h₁)),
        fun h ↦ hnf [.skip pref] (h ▸ .l2_xor_left N₁ N₂ pref)⟩)
    · exact Or.inr ⟨ih₂ hu₂ (fun _ h₂ ↦ hnf _ (.xor_right N₁ N₂ pref h₂)),
        fun h ↦ hnf [.skip pref] (h ▸ .l2_xor_right N₁ N₂ pref)⟩
  | and N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, hw⟩; · exact Or.inl rfl
    · have hnf₁ : Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) u₁ := fun _ h₁ ↦
        let ⟨w', hw', hs⟩ := exists_interleaving_filter_isSync_left hw h₁.properties.2.2.1
        hnf w' (.and_left N₁ N₂ pref h₁ hu₂ hw hw' hs)
      have hnf₂ : Relation.IsNormalForm (ModelTransformStepAt N₂ (pref ++ [true])) u₂ := fun _ h₂ ↦
        let ⟨w', hw', hs⟩ := exists_interleaving_filter_isSync_right hw h₂.properties.2.2.1
        hnf w' (.and_right N₁ N₂ pref hu₁ h₂ hw hw' hs)
      refine Or.inr ⟨u₁, ih₁ hu₁ hnf₁, u₂, ih₂ hu₂ hnf₂, ?_, hw⟩
      rintro ⟨rfl, rfl⟩; exact hnf [.skip pref] (.l3_and N₁ N₂ pref u hw)
  | loop N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₀, hu₀, pairs, hpairs, rfl⟩; · exact Or.inl rfl
    · have hnf₀ : Relation.IsNormalForm (ModelTransformStepAt N₁ (pref ++ [false])) u₀ :=
        fun _ h₀ ↦ hnf _ (.loop_head N₁ N₂ pref pairs h₀ hpairs)
      have hpairs_skip : SkipPairsAt N₁ N₂ pref pairs := by
        rintro ⟨pv, pu⟩ hp; rcases List.append_of_mem hp with ⟨pre, suf, rfl⟩
        have hpre : MixPairs N₁ N₂ pref pre := fun q hq ↦ hpairs q (by simp [hq])
        have hsuf : MixPairs N₁ N₂ pref suf := fun q hq ↦ hpairs q (by simp [hq])
        have hp_mix := hpairs (pv, pu) (by simp)
        refine ⟨ih₂ hp_mix.1 (fun _ hv' ↦ ?_), ih₁ hp_mix.2 (fun _ hu' ↦ ?_)⟩
        · have hstep := ModelTransformStepAt.loop_pair_redo N₁ N₂ pref u₀ pu pre suf
            hu₀ hv' hp_mix.2 hpre hsuf
          simp only [List.append_assoc, List.singleton_append] at hstep; exact hnf _ hstep
        · have hstep := ModelTransformStepAt.loop_pair_body N₁ N₂ pref u₀ pv pre suf
            hu₀ hp_mix.1 hu' hpre hsuf
          simp only [List.append_assoc, List.singleton_append] at hstep; exact hnf _ hstep
      refine Or.inr ⟨u₀, ih₁ hu₀ hnf₀, pairs, hpairs_skip,
        noLoopSkipCycle_of_not_loop_cycle hu₀ hpairs hnf, ?_, rfl⟩
      rintro ⟨rfl, rfl⟩; exact hnf [.skip pref] (.l4_loop N₁ N₂ pref)

/-! ### 2. Alignment-Level Transformation (`TransformStep`) and Lemma 9 -/

/-- Reconstruct a mix/skip alignment from a non-skip move sequence `ns` and execution `u'`. -/
def weaveModel : List (SkipAlignMove A) → List (ModelStep A) → List (SkipAlignMove A)
  | ns, [] => ns
  | ns, .skip addr :: uRest => .skip addr :: weaveModel ns uRest
  | [], .sync _ _ :: _ => []
  | .log e :: nsRest, .sync addr a :: uRest => .log e :: weaveModel nsRest (.sync addr a :: uRest)
  | .sync e addr' :: nsRest, .sync _ _ :: uRest => .sync e addr' :: weaveModel nsRest uRest
  | .skip _ :: nsRest, .sync addr a :: uRest => weaveModel nsRest (.sync addr a :: uRest)

private lemma modelProj_eq_nil_of_no_skip_of_filter_nil :
    ∀ (ns : List (SkipAlignMove A)), (∀ m ∈ ns, m.isSkip = false) →
      (modelProj ns).filter ModelStep.isSync = [] → modelProj ns = []
  | [], _, _ => rfl
  | .log _ :: rest, hns, hsync =>
    modelProj_eq_nil_of_no_skip_of_filter_nil rest
      (fun x hx ↦ hns x (List.mem_cons_of_mem _ hx)) hsync
  | .sync _ _ :: _, _, hsync => by simp at hsync
  | .skip p :: _, hns, _ => by have := hns (.skip p) List.mem_cons_self; cases this

private lemma weaveModel_spec :
    ∀ (ns : List (SkipAlignMove A)) (u' : List (ModelStep A)), (∀ m ∈ ns, m.isSkip = false) →
      u'.filter ModelStep.isSync = (modelProj ns).filter ModelStep.isSync →
      nonSkipProj (weaveModel ns u') = ns ∧ modelProj (weaveModel ns u') = u'
  | ns, [], hns, hsync => by
    have hns_proj : nonSkipProj ns = ns := by
      rw [nonSkipProj_def, List.filter_eq_self]; intro m hm; simp [hns m hm]
    simpa [weaveModel] using ⟨hns_proj, modelProj_eq_nil_of_no_skip_of_filter_nil ns hns hsync.symm⟩
  | ns, .skip addr :: uRest, hns, hsync => by
    simp only [List.filter_cons, ModelStep.isSync_skip, Bool.false_eq_true, ↓reduceIte] at hsync
    rcases weaveModel_spec ns uRest hns hsync with ⟨h1, h2⟩; simp [weaveModel, h1, h2]
  | [], .sync _ _ :: _, _, hsync => by simp at hsync
  | .log e :: nsRest, .sync addr a :: uRest, hns, hsync => by
    rcases weaveModel_spec nsRest (.sync addr a :: uRest)
      (fun m hm ↦ hns m (List.mem_cons_of_mem _ hm)) hsync with ⟨h1, h2⟩; simp [weaveModel, h1, h2]
  | .sync e addr' :: nsRest, .sync addr a :: uRest, hns, hsync => by
    have hsync' : ModelStep.sync addr a :: uRest.filter ModelStep.isSync =
        ModelStep.sync addr' e :: (modelProj nsRest).filter ModelStep.isSync := by
      simpa [List.filter_cons] using hsync
    simp only [List.cons.injEq, ModelStep.sync.injEq] at hsync'
    rcases hsync' with ⟨⟨rfl, rfl⟩, hsync''⟩
    rcases weaveModel_spec nsRest uRest
      (fun m hm ↦ hns m (List.mem_cons_of_mem _ hm)) hsync'' with ⟨h1, h2⟩
    simp [weaveModel, h1, h2]
  | .skip p :: _, .sync _ _ :: _, hns, _ => by have := hns (.skip p) List.mem_cons_self; cases this

/-- `weaveModel (nonSkipProj γ) u'` preserves `nonSkipProj` and sets `modelProj` to `u'`. -/
theorem weaveModel_nonSkipProj_spec (γ : List (SkipAlignMove A)) (u' : List (ModelStep A))
    (hsync : u'.filter ModelStep.isSync = (modelProj γ).filter ModelStep.isSync) :
    nonSkipProj (weaveModel (nonSkipProj γ) u') = nonSkipProj γ ∧
      modelProj (weaveModel (nonSkipProj γ) u') = u' := by
  apply weaveModel_spec
  · intro m hm; rw [nonSkipProj_def, List.mem_filter] at hm; simpa using hm.2
  · rw [modelProj_nonSkipProj, List.filter_filter]
    have hfun : (fun a : ModelStep A ↦ a.isSync && a.isSync) = ModelStep.isSync := by ext a; simp
    rw [hfun, hsync]

/-- Single-step transformation rule relation `TransformStep N γ₁ γ₂` on mix alignments. -/
def TransformStep (N : SBWFNet A) (γ₁ γ₂ : List (SkipAlignMove A)) : Prop :=
  nonSkipProj γ₂ = nonSkipProj γ₁ ∧ ModelTransformStep N (modelProj γ₁) (modelProj γ₂)

/-- Definitional expansion of `TransformStep`. -/
theorem transformStep_def (N : SBWFNet A) (γ₁ γ₂ : List (SkipAlignMove A)) :
    TransformStep N γ₁ γ₂ =
      (nonSkipProj γ₂ = nonSkipProj γ₁ ∧ ModelTransformStep N (modelProj γ₁) (modelProj γ₂)) := rfl

/-- Characterization of `TransformStep`. -/
@[simp, grind =] theorem transformStep_iff {N : SBWFNet A} {γ₁ γ₂ : List (SkipAlignMove A)} :
    TransformStep N γ₁ γ₂ ↔
      nonSkipProj γ₂ = nonSkipProj γ₁ ∧
      ModelTransformStep N (modelProj γ₁) (modelProj γ₂) := Iff.rfl

/-- Total skip weight `alignSkipWeight γ` of a mix alignment $\gamma$. -/
def alignSkipWeight (γ : List (SkipAlignMove A)) : ℕ := modelSkipWeight (modelProj γ)

/-- Definitional expansion of `alignSkipWeight`. -/
theorem alignSkipWeight_def (γ : List (SkipAlignMove A)) :
    alignSkipWeight γ = modelSkipWeight (modelProj γ) := rfl

/-- Every application of `TransformStep N` strictly decreases `alignSkipWeight`. -/
theorem TransformStep.alignSkipWeight_lt {N : SBWFNet A} {γ₁ γ₂ : List (SkipAlignMove A)}
    (h : TransformStep N γ₁ γ₂) : alignSkipWeight γ₂ < alignSkipWeight γ₁ := h.2.properties.2.2.2

/-- The transformation relation `TransformStep N` is terminating (strongly normalizing). -/
theorem isTerminating_transformStep (N : SBWFNet A) : Relation.IsTerminating (TransformStep N) :=
  Subrelation.wf (fun h ↦ h.alignSkipWeight_lt) (InvImage.wf alignSkipWeight wellFounded_lt)

/-- `TransformStep N` preserves `nonSkipProj`. -/
theorem TransformStep.nonSkipProj_eq {N : SBWFNet A} {γ₁ γ₂ : List (SkipAlignMove A)}
    (h : TransformStep N γ₁ γ₂) : nonSkipProj γ₂ = nonSkipProj γ₁ := h.1

/-- `TransformStep N` preserves `logProj`. -/
theorem TransformStep.logProj_eq {N : SBWFNet A} {γ₁ γ₂ : List (SkipAlignMove A)}
    (h : TransformStep N γ₁ γ₂) : logProj γ₂ = logProj γ₁ := logProj_eq_of_nonSkipProj_eq h.1

/-- `TransformStep N` preserves `IsMixAlignment N σ`. -/
theorem TransformStep.isMixAlignment {N : SBWFNet A} {σ : Trace A} {γ₁ γ₂ : List (SkipAlignMove A)}
    (hmix : IsMixAlignment N σ γ₁) (hstep : TransformStep N γ₁ γ₂) : IsMixAlignment N σ γ₂ :=
  ⟨hstep.logProj_eq.trans hmix.1, hstep.2.properties.2.1⟩

/-- Multi-step transformation `Relation.ReflTransGen (TransformStep N)` preserves `nonSkipProj`,
`IsMixAlignment N σ`, and projects to `ReflTransGen (ModelTransformStep N)`. -/
theorem isMixAlignment_and_nonSkipProj_of_reflTransGen_transformStep
    {N : SBWFNet A} {σ : Trace A} {γ₁ γ₂ : List (SkipAlignMove A)} (hmix : IsMixAlignment N σ γ₁)
    (hsteps : Relation.ReflTransGen (TransformStep N) γ₁ γ₂) :
    IsMixAlignment N σ γ₂ ∧ nonSkipProj γ₂ = nonSkipProj γ₁ ∧
      Relation.ReflTransGen (ModelTransformStep N) (modelProj γ₁) (modelProj γ₂) := by
  induction hsteps with
  | refl => exact ⟨hmix, rfl, .refl⟩
  | tail _ hstep ih =>
    exact ⟨hstep.isMixAlignment ih.1, hstep.nonSkipProj_eq.trans ih.2.1, ih.2.2.tail hstep.2⟩

/-- A `TransformStep N`-normal form has its `modelProj` in `ModelTransformStep N`-normal form. -/
theorem isNormalForm_modelTransformStep_of_transformNormalForm {N : SBWFNet A}
    {δ : List (SkipAlignMove A)} (hnf : Relation.IsNormalForm (TransformStep N) δ) :
    Relation.IsNormalForm (ModelTransformStep N) (modelProj δ) := fun u' hstep ↦ by
  rcases weaveModel_nonSkipProj_spec δ u' hstep.properties.2.2.1 with ⟨hns, hmod⟩
  exact hnf (weaveModel (nonSkipProj δ) u') ⟨hns, hmod.symm ▸ hstep⟩

/-- Any mix alignment $\delta$ in `TransformStep N`-normal form is a skip alignment for $\sigma$ on
$N$ (`IsSkipAlignment N σ δ`). -/
theorem isSkipAlignment_of_transformNormalForm {N : SBWFNet A} {σ : Trace A}
    {δ : List (SkipAlignMove A)} (hmix : IsMixAlignment N σ δ)
    (hnf : Relation.IsNormalForm (TransformStep N) δ) : IsSkipAlignment N σ δ :=
  ⟨hmix.1, mem_skipLangAt_of_isNormalForm_modelTransformStepAt hmix.2
    (isNormalForm_modelTransformStep_of_transformNormalForm hnf)⟩

/-- **Lemma 9**: For any trace $\sigma$, SBWF-net $N$, and alignment
$\gamma$ for $\sigma$ on $N$, any normal form $\delta$ reached by exhaustive application of
`TransformStep N` to `toMixAlignment γ` is a skip alignment for $\sigma$ on $N$ preserving
`nonSkipProj`. -/
theorem isSkipAlignment_of_hasNormalForm_transformStep
    {N : SBWFNet A} {σ : Trace A} {γ : List (AlignMove A)} {δ : List (SkipAlignMove A)}
    (hγ : IsAlignment N σ γ) (hδ : Relation.HasNormalForm (TransformStep N) (toMixAlignment γ) δ) :
    IsSkipAlignment N σ δ ∧ nonSkipProj δ = nonSkipProj (toMixAlignment γ) := by
  rcases isMixAlignment_and_nonSkipProj_of_reflTransGen_transformStep
    (isMixAlignment_toMixAlignment hγ) hδ.1 with ⟨hmix, hns, _⟩
  exact ⟨isSkipAlignment_of_transformNormalForm hmix hδ.2, hns⟩

/-- Existence form of Lemma 9: exhaustive application of `TransformStep N`
to `toMixAlignment γ` terminates in a skip alignment $\delta$ for $\sigma$ on $N$. -/
theorem exists_skipAlignment_of_transform
    {N : SBWFNet A} {σ : Trace A} {γ : List (AlignMove A)} (hγ : IsAlignment N σ γ) :
    ∃ δ : List (SkipAlignMove A),
      Relation.HasNormalForm (TransformStep N) (toMixAlignment γ) δ ∧
      IsSkipAlignment N σ δ ∧ nonSkipProj δ = nonSkipProj (toMixAlignment γ) := by
  rcases Relation.exists_hasNormalForm_of_isTerminating
    (isTerminating_transformStep N) (toMixAlignment γ) with ⟨δ, hδ⟩
  rcases isSkipAlignment_of_hasNormalForm_transformStep hγ hδ with ⟨hskip, hns⟩
  exact ⟨δ, hδ, hskip, hns⟩

end Papers.arxiv_2506_10345

end
