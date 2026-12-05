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

public import Papers.arxiv_2506_10345.Defs

/-!
# Skip Alignments, Parallel Swap Invariance, and Finiteness (Lemma 7)

This module proves the structural length bounds, prefix length bounds, parallel-branch swap
invariance for $\mathcal{S}(N)$ (`SkipLang`), and Lemma 7 of
`arXiv:2506.10345v1` under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2506_10345.eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt`:
  every non-skip execution in `SkipLangAt N pref` contains at least one synchronous step.
* `Papers.arxiv_2506_10345.skipLangMaxLen`,
  `Papers.arxiv_2506_10345.length_le_skipLangMaxLen`,
  `Papers.arxiv_2506_10345.skipLangPrefixMaxLen`,
  `Papers.arxiv_2506_10345.prefix_length_le_skipLangPrefixMaxLen`:
  bounds on complete skip executions and arbitrary prefixes of skip executions in terms of
  synchronous step count.
* `Papers.arxiv_2506_10345.skipLangAt_swap_of_areParallelAt`,
  `Papers.arxiv_2506_10345.skipLang_swap_of_areParallel`,
  `Papers.arxiv_2506_10345.SkipParallelPerm.mem_skipLang_iff`:
  parallel-branch swap invariance of `SkipLang`.
* `Papers.arxiv_2506_10345.finite_skipAlignments`:
  Lemma 7, proving that any trace $\sigma$ and SBWF-net $N$ admit finitely
  many skip alignments.

## Source correspondence
* `sections/proofs.tex`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2506_10345

variable {A : Type*}

/-! ### 1. Non-Skip Progress, Execution Length Bounds, and Prefix Length Bounds -/

/-- **Non-skip progress lemma**: every `u ∈ SkipLangAt N pref` is `[.skip pref]` or has
`1 ≤ syncCount u`. -/
theorem eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt
    {N : SBWFNet A} {pref : BlockAddr} {u : List (ModelStep A)}
    (hu : u ∈ SkipLangAt N pref) : u = [.skip pref] ∨ 1 ≤ syncCount u := by
  induction N generalizing pref u with
  | act _ => rcases hu with rfl | rfl; exacts [Or.inr (by simp), Or.inl rfl]
  | tau => rcases hu with rfl; exact Or.inl rfl
  | seq _ _ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, hnot, rfl⟩
    · exact Or.inl rfl
    · right; rw [syncCount_append]
      rcases ih₁ hu₁ with h1 | h1
      · rcases ih₂ hu₂ with h2 | h2; exacts [False.elim (hnot ⟨h1, h2⟩), by omega]
      · omega
  | xor _ _ ih₁ ih₂ =>
    rcases hu with (rfl | ⟨hu₁, hne₁⟩) | ⟨hu₂, hne₂⟩
    exacts [Or.inl rfl, Or.inr ((ih₁ hu₁).resolve_left hne₁), Or.inr ((ih₂ hu₂).resolve_left hne₂)]
  | and _ _ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, hnot, hw⟩
    · exact Or.inl rfl
    · right; rw [hw.syncCount_eq]
      rcases ih₁ hu₁ with h1 | h1
      · rcases ih₂ hu₂ with h2 | h2; exacts [False.elim (hnot ⟨h1, h2⟩), by omega]
      · omega
  | loop N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₀, hu₀, pairs, hpairs, hnocyc, hnot, rfl⟩
    · exact Or.inl rfl
    · right; rw [syncCount_append]
      rcases pairs with _ | ⟨⟨v₁, u₁⟩, rest⟩
      · have := (ih₁ hu₀).resolve_left (fun h ↦ hnot ⟨rfl, h⟩); omega
      · have hp1 : v₁ ∈ SkipLangAt N₂ (pref ++ [true]) := (hpairs (v₁, u₁) List.mem_cons_self).1
        have hp2 : u₁ ∈ SkipLangAt N₁ (pref ++ [false]) := (hpairs (v₁, u₁) List.mem_cons_self).2
        have hnot1 := not_both_skip_of_noLoopSkipCycle hnocyc (v₁, u₁) List.mem_cons_self
        have hpos : 1 ≤ syncCount v₁ + syncCount u₁ := by
          rcases ih₂ hp1 with hv | hv
          · rcases ih₁ hp2 with hu | hu; exacts [False.elim (hnot1 ⟨hv, hu⟩), by omega]
          · omega
        simp only [List.flatMap_cons, syncCount_append]; omega

/-- Upper bound `skipLangMaxLen N k` on execution length in `SkipLangAt N pref` for
`syncCount u ≤ k`. -/
def skipLangMaxLen : SBWFNet A → ℕ → ℕ
  | .act _, _ | .tau, _ => 1
  | .seq N₁ N₂, k | .xor N₁ N₂, k | .and N₁ N₂, k => skipLangMaxLen N₁ k + skipLangMaxLen N₂ k
  | .loop N₁ N₂, k => skipLangMaxLen N₁ k + k * (skipLangMaxLen N₂ k + skipLangMaxLen N₁ k)

/-- `skipLangMaxLen N k` is always at least `1`. -/
theorem one_le_skipLangMaxLen (N : SBWFNet A) (k : ℕ) : 1 ≤ skipLangMaxLen N k := by
  induction N <;> first | exact le_rfl | (simp only [skipLangMaxLen]; omega)

/-- `skipLangMaxLen N` is monotone in the synchronous-step bound `k`. -/
theorem skipLangMaxLen_mono (N : SBWFNet A) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    skipLangMaxLen N k₁ ≤ skipLangMaxLen N k₂ := by
  induction N with
  | act _ | tau => exact le_rfl
  | seq _ _ ih₁ ih₂ | xor _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp only [skipLangMaxLen]; omega
  | loop N₁ N₂ ih₁ ih₂ =>
    simp only [skipLangMaxLen]
    have := Nat.mul_le_mul hk (Nat.add_le_add ih₂ ih₁)
    omega

private lemma loop_pairs_length_and_flatMap_bound
    {pairs : List (List (ModelStep A) × List (ModelStep A))} {B₁ B₂ : ℕ}
    (hpos : ∀ p ∈ pairs, 1 ≤ syncCount p.1 + syncCount p.2)
    (hlen : ∀ p ∈ pairs, p.1.length ≤ B₂ ∧ p.2.length ≤ B₁) :
    pairs.length ≤ syncCount (pairs.flatMap (fun p ↦ p.1 ++ p.2)) ∧
      (pairs.flatMap (fun p ↦ p.1 ++ p.2)).length ≤ pairs.length * (B₂ + B₁) := by
  induction pairs with
  | nil => simp
  | cons p rest ih =>
    have := hpos p List.mem_cons_self; have := hlen p List.mem_cons_self
    have := ih (fun q hq ↦ hpos q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hlen q (List.mem_cons_of_mem p hq))
    simp only [List.flatMap_cons, List.length_cons, syncCount_append, List.length_append,
      Nat.succ_mul]
    omega

/-- **Length bound lemma**: every `u ∈ SkipLangAt N pref` has length at most
`skipLangMaxLen N (syncCount u)`. -/
theorem length_le_skipLangMaxLen {N : SBWFNet A} {pref : BlockAddr} {u : List (ModelStep A)}
    (hu : u ∈ SkipLangAt N pref) : u.length ≤ skipLangMaxLen N (syncCount u) := by
  induction N generalizing pref u with
  | act _ => rcases hu with rfl | rfl <;> simp [skipLangMaxLen]
  | tau => rcases hu with rfl; simp [skipLangMaxLen]
  | seq N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, _, rfl⟩
    · have := one_le_skipLangMaxLen N₁ 0; simp [skipLangMaxLen]; omega
    · have l1 := (ih₁ hu₁).trans (skipLangMaxLen_mono N₁ (k₂ := syncCount (u₁ ++ u₂))
        (by simp [syncCount_append]))
      have l2 := (ih₂ hu₂).trans (skipLangMaxLen_mono N₂ (k₂ := syncCount (u₁ ++ u₂))
        (by simp [syncCount_append]))
      simp only [List.length_append, skipLangMaxLen]; omega
  | xor N₁ N₂ ih₁ ih₂ =>
    rcases hu with (rfl | ⟨hu₁, _⟩) | ⟨hu₂, _⟩
    · have := one_le_skipLangMaxLen N₁ 0; simp [skipLangMaxLen]; omega
    · have := ih₁ hu₁; simp only [skipLangMaxLen]; omega
    · have := ih₂ hu₂; simp only [skipLangMaxLen]; omega
  | and N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, _, hw⟩
    · have := one_le_skipLangMaxLen N₁ 0; simp [skipLangMaxLen]; omega
    · have hs := hw.syncCount_eq
      have l1 := (ih₁ hu₁).trans (skipLangMaxLen_mono N₁ (k₂ := syncCount u) (by omega))
      have l2 := (ih₂ hu₂).trans (skipLangMaxLen_mono N₂ (k₂ := syncCount u) (by omega))
      have := hw.length_eq; simp only [skipLangMaxLen]; omega
  | loop N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₀, hu₀, pairs, hpairs, hnocyc, hnot_empty, rfl⟩
    · have := one_le_skipLangMaxLen N₁ 0; simp [skipLangMaxLen]; omega
    · set k := syncCount (u₀ ++ pairs.flatMap (fun p ↦ p.1 ++ p.2))
      have hk0 : syncCount u₀ ≤ k := by simp [k, syncCount_append]
      have hkp : syncCount (pairs.flatMap (fun p ↦ p.1 ++ p.2)) ≤ k := by simp [k, syncCount_append]
      have l0 := (ih₁ hu₀).trans (skipLangMaxLen_mono N₁ hk0)
      have hnot := not_both_skip_of_noLoopSkipCycle hnocyc
      have hpos : ∀ p ∈ pairs, 1 ≤ syncCount p.1 + syncCount p.2 := fun p hp ↦ by
        rcases eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt (hpairs p hp).1 with h1 | h1
        · rcases eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt (hpairs p hp).2 with
            h2 | h2; exacts [False.elim (hnot p hp ⟨h1, h2⟩), by omega]
        · omega
      have hsub_sync : ∀ p ∈ pairs, syncCount p.1 ≤ k ∧ syncCount p.2 ≤ k := fun p hp ↦ by
        have hle : syncCount p.1 + syncCount p.2 ≤
            syncCount (pairs.flatMap (fun q ↦ q.1 ++ q.2)) := by
          clear hnot_empty hpairs hnocyc hu₀ hnot hpos l0 hk0 hkp k
          induction pairs with
          | nil => cases hp
          | cons q rest ih_p =>
            simp only [List.flatMap_cons, syncCount_append]
            rcases List.mem_cons.mp hp with rfl | hp'
            exacts [by omega, by have := ih_p hp'; omega]
        omega
      have hlen_p : ∀ p ∈ pairs,
          p.1.length ≤ skipLangMaxLen N₂ k ∧ p.2.length ≤ skipLangMaxLen N₁ k :=
        fun p hp ↦ ⟨(ih₂ (hpairs p hp).1).trans (skipLangMaxLen_mono N₂ (hsub_sync p hp).1),
          (ih₁ (hpairs p hp).2).trans (skipLangMaxLen_mono N₁ (hsub_sync p hp).2)⟩
      rcases loop_pairs_length_and_flatMap_bound hpos hlen_p with ⟨hplen, hflen⟩
      have hmul := Nat.mul_le_mul_right (skipLangMaxLen N₂ k + skipLangMaxLen N₁ k)
        (hplen.trans hkp)
      simp only [List.length_append, skipLangMaxLen]; omega

/-- Upper bound `skipLangPrefixMaxLen N k` on the length of any prefix `w` of any execution
`u ∈ SkipLangAt N pref` in terms of `k ≥ syncCount w`. -/
def skipLangPrefixMaxLen : SBWFNet A → ℕ → ℕ
  | .act _, _ | .tau, _ => 1
  | .seq N₁ N₂, k | .xor N₁ N₂, k | .and N₁ N₂, k =>
      skipLangPrefixMaxLen N₁ k + skipLangPrefixMaxLen N₂ k
  | .loop N₁ N₂, k =>
      skipLangPrefixMaxLen N₁ k +
        (k + 1) * (skipLangPrefixMaxLen N₂ k + skipLangPrefixMaxLen N₁ k)

/-- `skipLangPrefixMaxLen N k` is always at least `1`. -/
theorem one_le_skipLangPrefixMaxLen (N : SBWFNet A) (k : ℕ) : 1 ≤ skipLangPrefixMaxLen N k := by
  induction N <;> first | exact le_rfl | (simp only [skipLangPrefixMaxLen]; omega)

/-- `skipLangPrefixMaxLen N` is monotone in `k`. -/
theorem skipLangPrefixMaxLen_mono (N : SBWFNet A) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    skipLangPrefixMaxLen N k₁ ≤ skipLangPrefixMaxLen N k₂ := by
  induction N with
  | act _ | tau => exact le_rfl
  | seq _ _ ih₁ ih₂ | xor _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp only [skipLangPrefixMaxLen]; omega
  | loop N₁ N₂ ih₁ ih₂ =>
    simp only [skipLangPrefixMaxLen]
    have := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add ih₂ ih₁)
    omega

private lemma prefix_append_cases {α : Type*} {w u₁ u₂ : List α} (h : w <+: u₁ ++ u₂) :
    w <+: u₁ ∨ ∃ w₂, w₂ <+: u₂ ∧ w = u₁ ++ w₂ := by
  rcases h with ⟨t, ht⟩
  induction u₁ generalizing w with
  | nil => exact Or.inr ⟨w, ⟨t, by simpa using ht⟩, rfl⟩
  | cons x u₁ ih =>
    cases w with
    | nil => exact Or.inl (List.nil_prefix)
    | cons y w =>
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, ht'⟩
      rcases ih ht' with h1 | ⟨w₂, hw₂, rfl⟩
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
      · exact Or.inr ⟨w₂, hw₂, rfl⟩

private lemma prefix_interleaving_decomp {α : Type*} {u₁ u₂ u w : List α}
    (hint : IsInterleaving u₁ u₂ u) (hpref : w <+: u) :
    ∃ w₁ w₂, w₁ <+: u₁ ∧ w₂ <+: u₂ ∧ IsInterleaving w₁ w₂ w := by
  induction hint generalizing w with
  | nil =>
    rcases hpref with ⟨t, ht⟩
    cases w with
    | nil => exact ⟨[], [], List.nil_prefix, List.nil_prefix, .nil⟩
    | cons _ _ => simp at ht
  | left x _ ih =>
    cases w with
    | nil => exact ⟨[], [], List.nil_prefix, List.nil_prefix, .nil⟩
    | cons y w' =>
      rcases hpref with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨hyx, ht'⟩
      subst hyx
      rcases ih ⟨t, ht'⟩ with ⟨w₁, w₂, h₁, h₂, h⟩
      exact ⟨y :: w₁, w₂, List.cons_prefix_cons.mpr ⟨rfl, h₁⟩, h₂, .left y h⟩
  | right y _ ih =>
    cases w with
    | nil => exact ⟨[], [], List.nil_prefix, List.nil_prefix, .nil⟩
    | cons x w' =>
      rcases hpref with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨hxy, ht'⟩
      subst hxy
      rcases ih ⟨t, ht'⟩ with ⟨w₁, w₂, h₁, h₂, h⟩
      exact ⟨w₁, x :: w₂, h₁, List.cons_prefix_cons.mpr ⟨rfl, h₂⟩, .right x h⟩

private lemma prefix_flatMap_pairs_bound
    {pairs : List (List (ModelStep A) × List (ModelStep A))} {w : List (ModelStep A)} {B₁ B₂ : ℕ}
    (hw : w <+: pairs.flatMap (fun p ↦ p.1 ++ p.2))
    (hpos : ∀ p ∈ pairs, 1 ≤ syncCount p.1 + syncCount p.2)
    (hlen_pref : ∀ p ∈ pairs,
      (∀ w₁, w₁ <+: p.1 → syncCount w₁ ≤ syncCount w → w₁.length ≤ B₂) ∧
      (∀ w₂, w₂ <+: p.2 → syncCount w₂ ≤ syncCount w → w₂.length ≤ B₁)) :
    w.length ≤ (syncCount w + 1) * (B₂ + B₁) := by
  suffices hgen : ∀ (k : ℕ) (pairs : List (List (ModelStep A) × List (ModelStep A)))
      (w : List (ModelStep A)),
      syncCount w ≤ k →
      w <+: pairs.flatMap (fun p ↦ p.1 ++ p.2) →
      (∀ p ∈ pairs, 1 ≤ syncCount p.1 + syncCount p.2) →
      (∀ p ∈ pairs,
        (∀ w₁, w₁ <+: p.1 → syncCount w₁ ≤ k → w₁.length ≤ B₂) ∧
        (∀ w₂, w₂ <+: p.2 → syncCount w₂ ≤ k → w₂.length ≤ B₁)) →
      w.length ≤ (k + 1) * (B₂ + B₁) from
    hgen (syncCount w) pairs w le_rfl hw hpos hlen_pref
  intro k pairs; induction pairs generalizing k with
  | nil =>
    intro w _ hw _ _
    simp only [List.flatMap_nil] at hw
    have : w = [] := List.prefix_nil.mp hw
    subst this; simp
  | cons p rest ih =>
    intro w hk hw hpos hlen
    simp only [List.flatMap_cons] at hw
    have hp_pos := hpos p List.mem_cons_self
    have hp_len := hlen p List.mem_cons_self
    rcases prefix_append_cases hw with hpref_p | ⟨wRest, hwRest, rfl⟩
    · rcases prefix_append_cases hpref_p with h1 | ⟨w₂, hw₂, rfl⟩
      · have l1 := hp_len.1 w h1 hk
        have : B₂ ≤ (k + 1) * (B₂ + B₁) := by
          have h1' : 1 * (B₂ + B₁) ≤ (k + 1) * (B₂ + B₁) := Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      · have hk1 : syncCount p.1 ≤ k := by simp [syncCount_append] at hk; omega
        have hk2 : syncCount w₂ ≤ k := by simp [syncCount_append] at hk; omega
        have l1 := hp_len.1 p.1 List.prefix_rfl hk1
        have l2 := hp_len.2 w₂ hw₂ hk2
        have hmul : 1 * (B₂ + B₁) ≤ (k + 1) * (B₂ + B₁) := Nat.mul_le_mul_right _ (by omega)
        simp only [List.length_append]; omega
    · simp only [syncCount_append] at hk
      have hk_p1 : syncCount p.1 ≤ k := by omega
      have hk_p2 : syncCount p.2 ≤ k := by omega
      have l1 := hp_len.1 p.1 List.prefix_rfl hk_p1
      have l2 := hp_len.2 p.2 List.prefix_rfl hk_p2
      have hk_ge : 1 ≤ k := by omega
      have hk_rest : syncCount wRest ≤ k - 1 := by omega
      have ih_res := ih (k - 1) wRest hk_rest hwRest
        (fun q hq ↦ hpos q (List.mem_cons_of_mem p hq))
        (fun q hq ↦ ⟨fun w₁ h₁ hle ↦ (hlen q (List.mem_cons_of_mem p hq)).1 w₁ h₁ (by omega),
          fun w₂ h₂ hle ↦ (hlen q (List.mem_cons_of_mem p hq)).2 w₂ h₂ (by omega)⟩)
      have hsub : (k - 1 + 1) = k := by omega
      rw [hsub] at ih_res
      simp only [List.length_append, Nat.add_one_mul]
      omega

/-- **Prefix length bound lemma**: every prefix `w <+: u` of an execution `u ∈ SkipLangAt N pref`
has length at most `skipLangPrefixMaxLen N (syncCount w)`. -/
theorem prefix_length_le_skipLangPrefixMaxLen {N : SBWFNet A} {pref : BlockAddr}
    {u w : List (ModelStep A)} (hu : u ∈ SkipLangAt N pref) (hw : w <+: u) :
    w.length ≤ skipLangPrefixMaxLen N (syncCount w) := by
  induction N generalizing pref u w with
  | act _ =>
    have hle := hw.length_le
    rcases hu with rfl | rfl <;> simp [skipLangPrefixMaxLen] at hle ⊢ <;> omega
  | tau =>
    have hle := hw.length_le; rcases hu with rfl; simp [skipLangPrefixMaxLen] at hle ⊢; omega
  | seq N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, _, rfl⟩
    · have hle := hw.length_le; simp only [List.length_singleton] at hle
      have := one_le_skipLangPrefixMaxLen N₁ (syncCount w)
      simp only [skipLangPrefixMaxLen]; omega
    · rcases prefix_append_cases hw with h1 | ⟨w₂, hw₂, rfl⟩
      · have l1 := ih₁ hu₁ h1; simp only [skipLangPrefixMaxLen]; omega
      · have l1 := (ih₁ hu₁ List.prefix_rfl).trans
          (skipLangPrefixMaxLen_mono N₁ (k₂ := syncCount (u₁ ++ w₂)) (by simp [syncCount_append]))
        have l2 := (ih₂ hu₂ hw₂).trans
          (skipLangPrefixMaxLen_mono N₂ (k₂ := syncCount (u₁ ++ w₂)) (by simp [syncCount_append]))
        simp only [List.length_append, skipLangPrefixMaxLen]; omega
  | xor N₁ N₂ ih₁ ih₂ =>
    rcases hu with (rfl | ⟨hu₁, _⟩) | ⟨hu₂, _⟩
    · have hle := hw.length_le; simp only [List.length_singleton] at hle
      have := one_le_skipLangPrefixMaxLen N₁ (syncCount w)
      simp only [skipLangPrefixMaxLen]; omega
    · have := ih₁ hu₁ hw; simp only [skipLangPrefixMaxLen]; omega
    · have := ih₂ hu₂ hw; simp only [skipLangPrefixMaxLen]; omega
  | and N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, _, hint⟩
    · have hle := hw.length_le; simp only [List.length_singleton] at hle
      have := one_le_skipLangPrefixMaxLen N₁ (syncCount w)
      simp only [skipLangPrefixMaxLen]; omega
    · rcases prefix_interleaving_decomp hint hw with ⟨w₁, w₂, hw₁, hw₂, hintw⟩
      have hs := hintw.syncCount_eq
      have l1 := (ih₁ hu₁ hw₁).trans (skipLangPrefixMaxLen_mono N₁ (k₂ := syncCount w) (by omega))
      have l2 := (ih₂ hu₂ hw₂).trans (skipLangPrefixMaxLen_mono N₂ (k₂ := syncCount w) (by omega))
      have := hintw.length_eq; simp only [skipLangPrefixMaxLen]; omega
  | loop N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₀, hu₀, pairs, hpairs, hnocyc, _, rfl⟩
    · have hle := hw.length_le; simp only [List.length_singleton] at hle
      have := one_le_skipLangPrefixMaxLen N₁ (syncCount w)
      simp only [skipLangPrefixMaxLen]; omega
    · rcases prefix_append_cases hw with h0 | ⟨wRest, hwRest, rfl⟩
      · have := ih₁ hu₀ h0; simp only [skipLangPrefixMaxLen]; omega
      · set k := syncCount (u₀ ++ wRest)
        have hk0 : syncCount u₀ ≤ k := by simp [k, syncCount_append]
        have hkr : syncCount wRest ≤ k := by simp [k, syncCount_append]
        have l0 := (ih₁ hu₀ List.prefix_rfl).trans (skipLangPrefixMaxLen_mono N₁ hk0)
        have hnot := not_both_skip_of_noLoopSkipCycle hnocyc
        have hpos : ∀ p ∈ pairs, 1 ≤ syncCount p.1 + syncCount p.2 := fun p hp ↦ by
          rcases eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt (hpairs p hp).1 with
            h1 | h1
          · rcases eq_singleton_skip_or_one_le_syncCount_of_mem_skipLangAt (hpairs p hp).2 with
              h2 | h2; exacts [False.elim (hnot p hp ⟨h1, h2⟩), by omega]
          · omega
        have hlen_p : ∀ p ∈ pairs,
            (∀ w₁, w₁ <+: p.1 → syncCount w₁ ≤ syncCount wRest →
              w₁.length ≤ skipLangPrefixMaxLen N₂ k) ∧
            (∀ w₂, w₂ <+: p.2 → syncCount w₂ ≤ syncCount wRest →
              w₂.length ≤ skipLangPrefixMaxLen N₁ k) := fun p hp ↦
          ⟨fun w₁ h₁ hle ↦ (ih₂ (hpairs p hp).1 h₁).trans
              (skipLangPrefixMaxLen_mono N₂ (hle.trans hkr)),
           fun w₂ h₂ hle ↦ (ih₁ (hpairs p hp).2 h₂).trans
              (skipLangPrefixMaxLen_mono N₁ (hle.trans hkr))⟩
        have hr := (prefix_flatMap_pairs_bound hwRest hpos hlen_p).trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right hkr 1))
        simp only [List.length_append, skipLangPrefixMaxLen]; omega

/-! ### 2. Parallel Swap Invariance in `SkipLang` -/

private lemma areParallelAt_child {N N' : SBWFNet A} {b : Bool} (hN : N.blockAt [b] = some N')
    {pref p₁ p₂ : BlockAddr} (h₁ : pref ++ [b] <+: p₁) (h₂ : pref ++ [b] <+: p₂)
    (hpar : AreParallelAt N pref p₁ p₂) : AreParallelAt N' (pref ++ [b]) p₁ p₂ := by
  rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
  rcases hpar with ⟨q₁, q₂, hq₁, hq₂, np₁, np₂, L, R, hblk⟩
  have e₁ : q₁ = b :: r₁ :=
    @List.append_cancel_left _ pref _ _ (by simpa [List.append_assoc] using hq₁.symm.trans hr₁.symm)
  have e₂ : q₂ = b :: r₂ :=
    @List.append_cancel_left _ pref _ _ (by simpa [List.append_assoc] using hq₂.symm.trans hr₂.symm)
  subst e₁ e₂
  have hblk' : N.blockAt ([b] ++ lcaAddr r₁ r₂) = some (.and L R) := by
    simpa [lcaAddr_cons_same] using hblk
  rw [N.blockAt_append, hN, Option.bind_some] at hblk'
  exact ⟨r₁, r₂, hr₁.symm, hr₂.symm, fun h ↦ np₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩),
    fun h ↦ np₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩), L, R, hblk'⟩

private lemma areParallelAt_of_mem_skipLangAt (N : SBWFNet A) (b : Bool) {N' : SBWFNet A}
    (hN : N.blockAt [b] = some N') {pref : BlockAddr} {u : List (ModelStep A)}
    (hu : u ∈ SkipLangAt N' (pref ++ [b])) {m₁ m₂ : ModelStep A} (hm₁ : m₁ ∈ u) (hm₂ : m₂ ∈ u)
    (hpar : AreParallelAt N pref m₁.addr m₂.addr) :
    AreParallelAt N' (pref ++ [b]) m₁.addr m₂.addr :=
  areParallelAt_child hN
    (prefix_addr_of_mem_mixLangAt (skipLangAt_subset_mixLangAt _ _ hu) hm₁)
    (prefix_addr_of_mem_mixLangAt (skipLangAt_subset_mixLangAt _ _ hu) hm₂) hpar

private lemma not_areParallelAt_of_mem_diff_branch (N : SBWFNet A) {N₁ N₂ : SBWFNet A}
    (hnot : ∀ L R, N ≠ .and L R) {pref : BlockAddr} (b₁ b₂ : Bool) (hb : b₁ ≠ b₂)
    {u₁ u₂ : List (ModelStep A)} (hu₁ : u₁ ∈ SkipLangAt N₁ (pref ++ [b₁]))
    (hu₂ : u₂ ∈ SkipLangAt N₂ (pref ++ [b₂])) {m₁ m₂ : ModelStep A}
    (hm₁ : m₁ ∈ u₁) (hm₂ : m₂ ∈ u₂) : ¬AreParallelAt N pref m₁.addr m₂.addr := by
  rcases prefix_addr_of_mem_mixLangAt (skipLangAt_subset_mixLangAt _ _ hu₁) hm₁ with ⟨r₁, hr₁⟩
  rcases prefix_addr_of_mem_mixLangAt (skipLangAt_subset_mixLangAt _ _ hu₂) hm₂ with ⟨r₂, hr₂⟩
  rintro ⟨q₁, q₂, hq₁, hq₂, _, _, L, R, hblk⟩
  have e₁ : q₁ = b₁ :: r₁ :=
    @List.append_cancel_left _ pref _ _ (by simpa [List.append_assoc] using hq₁.symm.trans hr₁.symm)
  have e₂ : q₂ = b₂ :: r₂ :=
    @List.append_cancel_left _ pref _ _ (by simpa [List.append_assoc] using hq₂.symm.trans hr₂.symm)
  subst e₁ e₂
  rw [lcaAddr_cons_ne hb, SBWFNet.blockAt_nil, Option.some.injEq] at hblk
  exact hnot L R hblk

private lemma append_eq_append_pair_iff {α : Type*} (u₁ u₂ pre suf : List α) (m₁ m₂ : α) :
    u₁ ++ u₂ = pre ++ [m₁, m₂] ++ suf ↔
      (∃ suf₁, u₁ = pre ++ [m₁, m₂] ++ suf₁ ∧ suf = suf₁ ++ u₂) ∨
      (∃ pre₁ suf₂, u₁ = pre₁ ++ [m₁] ∧ u₂ = [m₂] ++ suf₂ ∧ pre = pre₁ ∧ suf = suf₂) ∨
      (∃ pre₂, u₂ = pre₂ ++ [m₁, m₂] ++ suf ∧ pre = u₁ ++ pre₂) := by
  constructor
  · induction u₁ generalizing pre with
    | nil => exact fun h ↦ Or.inr (Or.inr ⟨pre, by simpa using h, by simp⟩)
    | cons x u₁ ih =>
      cases pre with
      | nil =>
        cases u₁ with
        | nil =>
          intro h; simp only [List.singleton_append, List.nil_append] at h
          rcases List.cons.inj h with ⟨rfl, h2⟩
          exact Or.inr (Or.inl ⟨[], suf, rfl, h2, rfl, rfl⟩)
        | cons y u₁' =>
          intro h; simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          exact Or.inl ⟨u₁', by simp [h.1, h.2.1], h.2.2.symm⟩
      | cons z pre' =>
        intro h; simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, h'⟩
        rcases ih pre' h' with ⟨suf₁, h1, h2⟩ | ⟨pre₁, suf₂, h1, h2, rfl, rfl⟩ | ⟨pre₂, h1, rfl⟩
        exacts [Or.inl ⟨suf₁, by simp [h1], h2⟩,
          Or.inr (Or.inl ⟨x :: pre', suf, by simp [h1], h2, rfl, rfl⟩),
          Or.inr (Or.inr ⟨pre₂, h1, by simp⟩)]
  · rintro (⟨suf₁, rfl, rfl⟩ | ⟨pre₁, suf₂, rfl, rfl, rfl, rfl⟩ | ⟨pre₂, rfl, rfl⟩) <;>
      simp [List.append_assoc]

private lemma interleaving_swap_decomp {α : Type*} {u₁ u₂ pre suf : List α} {m₁ m₂ : α}
    (h : IsInterleaving u₁ u₂ (pre ++ [m₁, m₂] ++ suf)) :
    IsInterleaving u₁ u₂ (pre ++ [m₂, m₁] ++ suf) ∨
    (∃ pre₁ suf₁, u₁ = pre₁ ++ [m₁, m₂] ++ suf₁ ∧
      ∀ a b, IsInterleaving (pre₁ ++ [a, b] ++ suf₁) u₂ (pre ++ [a, b] ++ suf)) ∨
    (∃ pre₂ suf₂, u₂ = pre₂ ++ [m₁, m₂] ++ suf₂ ∧
      ∀ a b, IsInterleaving u₁ (pre₂ ++ [a, b] ++ suf₂) (pre ++ [a, b] ++ suf)) := by
  induction pre generalizing u₁ u₂ with
  | nil =>
    simp only [List.nil_append] at h ⊢; cases h with
    | left _ h1 =>
      cases h1 with
      | left _ h2 => exact Or.inr (Or.inl ⟨[], _, rfl, fun a b ↦ .left a (.left b h2)⟩)
      | right _ h2 => exact Or.inl (.right _ (.left _ h2))
    | right _ h1 =>
      cases h1 with
      | left _ h2 => exact Or.inl (.left _ (.right _ h2))
      | right _ h2 => exact Or.inr (Or.inr ⟨[], _, rfl, fun a b ↦ .right a (.right b h2)⟩)
  | cons x pre ih =>
    simp only [List.cons_append] at h ⊢; cases h with
    | left _ h1 =>
      rcases ih h1 with hswap | ⟨pre₁, suf₁, rfl, hfn⟩ | ⟨pre₂, suf₂, rfl, hfn⟩
      exacts [Or.inl (.left x hswap),
        Or.inr (Or.inl ⟨x :: pre₁, suf₁, rfl, fun a b ↦ .left x (hfn a b)⟩),
        Or.inr (Or.inr ⟨pre₂, suf₂, rfl, fun a b ↦ .left x (hfn a b)⟩)]
    | right _ h1 =>
      rcases ih h1 with hswap | ⟨pre₁, suf₁, rfl, hfn⟩ | ⟨pre₂, suf₂, rfl, hfn⟩
      exacts [Or.inl (.right x hswap),
        Or.inr (Or.inl ⟨pre₁, suf₁, rfl, fun a b ↦ .right x (hfn a b)⟩),
        Or.inr (Or.inr ⟨x :: pre₂, suf₂, rfl, fun a b ↦ .right x (hfn a b)⟩)]

private lemma ne_singleton_of_eq_append_pair {α : Type*} {u pre suf : List α} {m₁ m₂ s : α}
    (h : u = pre ++ [m₁, m₂] ++ suf) : u ≠ [s] := by
  intro hs; have : u.length = 1 := by simp [hs]
  have : 2 ≤ u.length := by simp [h]; omega
  omega

private lemma head_mem_of_singleton_append_eq {α : Type*} {v rest suf : List α} {m : α}
    (hv : 1 ≤ v.length) (h : v ++ rest = [m] ++ suf) : m ∈ v := by
  cases v with | nil => simp at hv | cons _ _ =>
    rcases List.cons.inj h with ⟨rfl, _⟩; exact List.mem_cons_self

private abbrev SkipPairs (N₁ N₂ : SBWFNet A) (pref : BlockAddr)
    (pairs : List (List (ModelStep A) × List (ModelStep A))) : Prop :=
  ∀ p ∈ pairs, p.1 ∈ SkipLangAt N₂ (pref ++ [true]) ∧ p.2 ∈ SkipLangAt N₁ (pref ++ [false])

/-- General relative parallel swap invariance in `SkipLangAt N pref`. -/
theorem skipLangAt_swap_of_areParallelAt {N : SBWFNet A} {pref : BlockAddr}
    {pre suf : List (ModelStep A)} {m₁ m₂ : ModelStep A}
    (hu : pre ++ [m₁, m₂] ++ suf ∈ SkipLangAt N pref)
    (hpar : AreParallelAt N pref m₁.addr m₂.addr) :
    pre ++ [m₂, m₁] ++ suf ∈ SkipLangAt N pref := by
  induction N generalizing pref pre suf with
  | act _ =>
    rcases hu with h | h <;> exact False.elim (ne_singleton_of_eq_append_pair rfl h)
  | tau => exact False.elim (ne_singleton_of_eq_append_pair rfl hu)
  | seq N₁ N₂ ih₁ ih₂ =>
    rcases hu with h | ⟨u₁, hu₁, u₂, hu₂, _, heq⟩
    · exact False.elim (ne_singleton_of_eq_append_pair rfl h)
    · rcases (append_eq_append_pair_iff u₁ u₂ pre suf m₁ m₂).mp heq.symm with
        ⟨suf₁, rfl, rfl⟩ | ⟨pre₁, suf₂, rfl, rfl, rfl, rfl⟩ | ⟨pre₂, rfl, rfl⟩
      · exact Or.inr ⟨_, ih₁ hu₁
          (areParallelAt_of_mem_skipLangAt (.seq N₁ N₂) false rfl hu₁ (by simp) (by simp) hpar),
          u₂, hu₂, fun ⟨h1, _⟩ ↦ ne_singleton_of_eq_append_pair rfl h1, by simp [List.append_assoc]⟩
      · exact False.elim (not_areParallelAt_of_mem_diff_branch (.seq N₁ N₂)
          (by rintro _ _ ⟨⟩) false true Bool.false_ne_true hu₁ hu₂ (by simp) (by simp) hpar)
      · exact Or.inr ⟨u₁, hu₁, _, ih₂ hu₂
          (areParallelAt_of_mem_skipLangAt (.seq N₁ N₂) true rfl hu₂ (by simp) (by simp) hpar),
          fun ⟨_, h2⟩ ↦ ne_singleton_of_eq_append_pair rfl h2, by simp [List.append_assoc]⟩
  | xor N₁ N₂ ih₁ ih₂ =>
    rcases hu with (h | ⟨hu₁, _⟩) | ⟨hu₂, _⟩
    · exact False.elim (ne_singleton_of_eq_append_pair rfl h)
    · exact Or.inl (Or.inr ⟨ih₁ hu₁
        (areParallelAt_of_mem_skipLangAt (.xor N₁ N₂) false rfl hu₁ (by simp) (by simp) hpar),
        ne_singleton_of_eq_append_pair rfl⟩)
    · exact Or.inr ⟨ih₂ hu₂
        (areParallelAt_of_mem_skipLangAt (.xor N₁ N₂) true rfl hu₂ (by simp) (by simp) hpar),
        ne_singleton_of_eq_append_pair rfl⟩
  | and N₁ N₂ ih₁ ih₂ =>
    rcases hu with h | ⟨u₁, hu₁, u₂, hu₂, hnot, hw⟩
    · exact False.elim (ne_singleton_of_eq_append_pair rfl h)
    · rcases interleaving_swap_decomp hw with
        hswap | ⟨pre₁, suf₁, rfl, hfn⟩ | ⟨pre₂, suf₂, rfl, hfn⟩
      · exact Or.inr ⟨u₁, hu₁, u₂, hu₂, hnot, hswap⟩
      · exact Or.inr ⟨_, ih₁ hu₁
          (areParallelAt_of_mem_skipLangAt (.and N₁ N₂) false rfl hu₁ (by simp) (by simp) hpar),
          u₂, hu₂, fun ⟨h1, _⟩ ↦ ne_singleton_of_eq_append_pair rfl h1, hfn m₂ m₁⟩
      · exact Or.inr ⟨u₁, hu₁, _, ih₂ hu₂
          (areParallelAt_of_mem_skipLangAt (.and N₁ N₂) true rfl hu₂ (by simp) (by simp) hpar),
          fun ⟨_, h2⟩ ↦ ne_singleton_of_eq_append_pair rfl h2, hfn m₂ m₁⟩
  | loop N₁ N₂ ih₁ ih₂ =>
    rcases hu with h | ⟨u₀, hu₀, pairs, hpairs, hnocyc, hnot, heq⟩
    · exact False.elim (ne_singleton_of_eq_append_pair rfl h)
    · suffices hloop :
        ∀ (u₀ : List (ModelStep A))
          (pairs : List (List (ModelStep A) × List (ModelStep A))) (pre : List (ModelStep A)),
          u₀ ∈ SkipLangAt N₁ (pref ++ [false]) → SkipPairs N₁ N₂ pref pairs →
          NoLoopSkipCycle (pref ++ [false]) (pref ++ [true]) u₀ pairs →
          u₀ ++ pairs.flatMap (fun p ↦ p.1 ++ p.2) = pre ++ [m₁, m₂] ++ suf →
          ∃ u₀' ∈ SkipLangAt N₁ (pref ++ [false]),
            ∃ pairs' : List (List (ModelStep A) × List (ModelStep A)),
              SkipPairs N₁ N₂ pref pairs' ∧
              NoLoopSkipCycle (pref ++ [false]) (pref ++ [true]) u₀' pairs' ∧
              (u₀' = [.skip (pref ++ [false])] ↔ u₀ = [.skip (pref ++ [false])]) ∧
              (pairs' = [] ↔ pairs = []) ∧
              u₀' ++ pairs'.flatMap (fun p ↦ p.1 ++ p.2) = pre ++ [m₂, m₁] ++ suf by
        rcases hloop u₀ pairs pre hu₀ hpairs hnocyc heq.symm with
          ⟨u₀', hu₀', pairs', hpairs', hnocyc', heq_u₀, heq_p, hflat⟩
        exact Or.inr ⟨u₀', hu₀', pairs', hpairs', hnocyc',
          fun ⟨hp, hu⟩ ↦ hnot ⟨heq_p.mp hp, heq_u₀.mp hu⟩, hflat.symm⟩
      clear hu₀ hpairs hnocyc hnot heq u₀ pairs
      intro u₀ pairs; induction pairs generalizing u₀ with
      | nil =>
        intro pre hu₀ _ _ heq; simp only [List.flatMap_nil, List.append_nil] at heq; subst heq
        exact ⟨_, ih₁ hu₀ (areParallelAt_of_mem_skipLangAt
          (.loop N₁ N₂) false rfl hu₀ (by simp) (by simp) hpar), [], by simp, trivial,
          ⟨fun h ↦ False.elim (ne_singleton_of_eq_append_pair rfl h),
            fun h ↦ False.elim (ne_singleton_of_eq_append_pair rfl h)⟩, Iff.rfl, by simp⟩
      | cons pair rest ih_p =>
        rcases pair with ⟨v₁, u₁⟩; intro pre hu₀ hpairs hnocyc heq
        have hv₁ := (hpairs (v₁, u₁) List.mem_cons_self).1
        have hu₁ := (hpairs (v₁, u₁) List.mem_cons_self).2
        have hrest : SkipPairs N₁ N₂ pref rest := fun p hp ↦ hpairs p (List.mem_cons_of_mem _ hp)
        rcases hnocyc with ⟨hc1, hc2, hnocyc_rest⟩
        rw [List.flatMap_cons, List.append_assoc v₁ u₁] at heq
        rcases (append_eq_append_pair_iff u₀ (v₁ ++ (u₁ ++ rest.flatMap (fun p ↦ p.1 ++ p.2)))
            pre suf m₁ m₂).mp heq with
          ⟨suf₁, rfl, rfl⟩ | ⟨pre₁, suf₂, rfl, h, rfl, rfl⟩ | ⟨pre₂, heq₂, rfl⟩
        · have hu₀' := ih₁ hu₀ (areParallelAt_of_mem_skipLangAt
            (.loop N₁ N₂) false rfl hu₀ (by simp) (by simp) hpar)
          have hne' : pre ++ [m₂, m₁] ++ suf₁ ≠ [.skip (pref ++ [false])] :=
            ne_singleton_of_eq_append_pair rfl
          have hne : pre ++ [m₁, m₂] ++ suf₁ ≠ [.skip (pref ++ [false])] :=
            ne_singleton_of_eq_append_pair rfl
          exact ⟨_, hu₀', (v₁, u₁) :: rest, hpairs, ⟨fun ⟨h, _⟩ ↦ hne' h, hc2, hnocyc_rest⟩,
            ⟨fun h ↦ False.elim (hne' h), fun h ↦ False.elim (hne h)⟩,
            Iff.rfl, by simp [List.append_assoc]⟩
        · have hm₂ := head_mem_of_singleton_append_eq (one_le_length_of_mem_skipLangAt hv₁) h
          exact False.elim (not_areParallelAt_of_mem_diff_branch (.loop N₁ N₂)
            (by rintro _ _ ⟨⟩) false true Bool.false_ne_true hu₀ hv₁ (by simp) hm₂ hpar)
        · rcases (append_eq_append_pair_iff v₁ (u₁ ++ rest.flatMap (fun p ↦ p.1 ++ p.2))
              pre₂ suf m₁ m₂).mp heq₂ with
            ⟨suf₁, rfl, rfl⟩ | ⟨pre₁, suf₂, rfl, h, rfl, rfl⟩ | ⟨pre₃, heq₃, rfl⟩
          · have hv₁' := ih₂ hv₁ (areParallelAt_of_mem_skipLangAt
              (.loop N₁ N₂) true rfl hv₁ (by simp) (by simp) hpar)
            have hne' : pre₂ ++ [m₂, m₁] ++ suf₁ ≠ [.skip (pref ++ [true])] :=
              ne_singleton_of_eq_append_pair rfl
            refine ⟨u₀, hu₀, (pre₂ ++ [m₂, m₁] ++ suf₁, u₁) :: rest, ?_,
              ⟨fun ⟨_, h⟩ ↦ hne' h, fun ⟨h, _⟩ ↦ hne' h, hnocyc_rest⟩,
              Iff.rfl, by simp, by simp [List.append_assoc]⟩
            intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            exacts [⟨hv₁', hu₁⟩, hrest p hp']
          · have hm₂ := head_mem_of_singleton_append_eq (one_le_length_of_mem_skipLangAt hu₁) h
            exact False.elim (not_areParallelAt_of_mem_diff_branch (.loop N₁ N₂)
              (by rintro _ _ ⟨⟩) true false (Ne.symm Bool.false_ne_true) hv₁ hu₁ (by simp) hm₂ hpar)
          · rcases ih_p u₁ pre₃ hu₁ hrest hnocyc_rest heq₃ with
              ⟨u₁', hu₁', rest', hrest', hnocyc_rest', heq_u₁, _, hflat⟩
            refine ⟨u₀, hu₀, (v₁, u₁') :: rest', ?_,
              ⟨hc1, fun ⟨hv, hu⟩ ↦ hc2 ⟨hv, heq_u₁.mp hu⟩, hnocyc_rest'⟩, Iff.rfl, by simp, ?_⟩
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              exacts [⟨hv₁, hu₁'⟩, hrest' p hp']
            · simp only [List.flatMap_cons]
              rw [show u₀ ++ (v₁ ++ u₁' ++ rest'.flatMap (fun p ↦ p.1 ++ p.2)) =
                  u₀ ++ v₁ ++ (u₁' ++ rest'.flatMap (fun p ↦ p.1 ++ p.2)) by
                  simp [List.append_assoc], hflat]; simp [List.append_assoc]

/-- **Parallel swap invariance in `SkipLang`**: if `pre ++ [m₁, m₂] ++ suf ∈ SkipLang N` and
`AreParallel N m₁.addr m₂.addr`, then `pre ++ [m₂, m₁] ++ suf ∈ SkipLang N`. -/
theorem skipLang_swap_of_areParallel {N : SBWFNet A}
    {pre suf : List (ModelStep A)} {m₁ m₂ : ModelStep A}
    (hu : pre ++ [m₁, m₂] ++ suf ∈ SkipLang N) (hpar : AreParallel N m₁.addr m₂.addr) :
    pre ++ [m₂, m₁] ++ suf ∈ SkipLang N :=
  skipLangAt_swap_of_areParallelAt hu (areParallelAt_nil_iff.mpr hpar)

/-- `SkipParallelPerm N` preserves membership in `SkipLang N`. -/
theorem SkipParallelPerm.mem_skipLang_iff {N : SBWFNet A} {u₁ u₂ : List (ModelStep A)}
    (h : SkipParallelPerm N u₁ u₂) : u₁ ∈ SkipLang N ↔ u₂ ∈ SkipLang N := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
    cases hstep with
    | swap pre suf m₁ m₂ hpar _ =>
      have hpar' := areParallelAt_nil_iff.mp hpar
      exact ih.trans ⟨fun hu ↦ skipLang_swap_of_areParallel hu hpar',
        fun hu ↦ skipLang_swap_of_areParallel hu hpar'.symm⟩

/-! ### 3. Lemma 7: Finiteness of Skip Alignments -/

/-- Bounds on alignment length and `syncCount` in terms of `logProj` and `modelProj`. -/
theorem length_and_syncCount_le_of_proj (δ : List (SkipAlignMove A)) :
    δ.length ≤ (logProj δ).length + (modelProj δ).length ∧
      syncCount (modelProj δ) ≤ (logProj δ).length := by
  induction δ with
  | nil => simp
  | cons m _ ih =>
    rcases ih with ⟨ih1, ih2⟩; cases m <;> · simp [syncCount_def, List.countP_cons] at ih2 ⊢; omega

/-- Every move in `δ` has its activity in `logProj δ` and/or its model step in `modelProj δ`. -/
theorem mem_logProj_and_modelProj_of_mem {δ : List (SkipAlignMove A)} {m : SkipAlignMove A}
    (hm : m ∈ δ) :
    (∀ e, m = .log e → e ∈ logProj δ) ∧
    (∀ e p, m = .sync e p → e ∈ logProj δ ∧ ModelStep.sync p e ∈ modelProj δ) ∧
    (∀ p, m = .skip p → ModelStep.skip p ∈ modelProj δ) := by
  induction δ with
  | nil => cases hm
  | cons hd _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨fun _ h ↦ by subst h; simp, fun _ _ h ↦ by subst h; simp, fun _ h ↦ by subst h; simp⟩
    · rcases ih hm' with ⟨h1, h2, h3⟩
      exact ⟨fun e he ↦ by cases hd <;> simp [h1 e he],
        fun e p he ↦ by rcases h2 e p he with ⟨hl, hr⟩; cases hd <;> simp [hl, hr],
        fun p he ↦ by cases hd <;> simp [h3 p he]⟩

/-- Finite list of all `SkipAlignMove`s whose log events appear in `σ` and whose block addresses
belong to `N.blocks`. -/
def allowedSkipAlignMoves (N : SBWFNet A) (σ : Trace A) : List (SkipAlignMove A) :=
  σ.map SkipAlignMove.log ++ σ.flatMap (fun e ↦ N.blocks.map (SkipAlignMove.sync e)) ++
    N.blocks.map SkipAlignMove.skip

/-- Definitional expansion of `allowedSkipAlignMoves`. -/
theorem allowedSkipAlignMoves_def (N : SBWFNet A) (σ : Trace A) :
    allowedSkipAlignMoves N σ =
      σ.map SkipAlignMove.log ++ σ.flatMap (fun e ↦ N.blocks.map (SkipAlignMove.sync e)) ++
        N.blocks.map SkipAlignMove.skip := rfl

/-- Every move of a partial alignment whose `logProj` lies in `σ` and whose `modelProj` is a prefix
of an execution in `SkipLang N` belongs to `allowedSkipAlignMoves N σ`. -/
theorem mem_allowedSkipAlignMoves_of_prefix
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (hlog : ∀ e ∈ logProj δ, e ∈ σ)
    (hmod : ∃ u ∈ SkipLang N, modelProj δ <+: u)
    {m : SkipAlignMove A} (hm : m ∈ δ) :
    m ∈ allowedSkipAlignMoves N σ := by
  rcases hmod with ⟨u, hu, hpref⟩
  rcases mem_logProj_and_modelProj_of_mem hm with ⟨hlogm, hsyncm, hskipm⟩
  cases m with
  | log e =>
    simp only [allowedSkipAlignMoves, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨e, hlog e (hlogm e rfl), rfl⟩)
  | sync e p =>
    rcases hsyncm e p rfl with ⟨he, hmp⟩
    have hp : p ∈ N.blocks := addr_mem_blocks_of_mem_skipLang hu (hpref.subset hmp)
    simp only [allowedSkipAlignMoves, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨e, hlog e he, p, hp, rfl⟩)
  | skip p =>
    have hp : p ∈ N.blocks := addr_mem_blocks_of_mem_skipLang hu (hpref.subset (hskipm p rfl))
    simp only [allowedSkipAlignMoves, List.mem_append, List.mem_map]
    exact Or.inr ⟨p, hp, rfl⟩

/-- Finite list of all lists over `elems` of exact length `n`. -/
def listsOfLength {α : Type*} (elems : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => (listsOfLength elems n).flatMap (fun l ↦ elems.map (fun x ↦ x :: l))

/-- Membership characterization for `listsOfLength`. -/
theorem mem_listsOfLength {α : Type*} {elems : List α} {l : List α}
    (hl : ∀ x ∈ l, x ∈ elems) : l ∈ listsOfLength elems l.length := by
  induction l with
  | nil => simp [listsOfLength]
  | cons x rest ih =>
    simp only [List.length_cons, listsOfLength, List.mem_flatMap, List.mem_map]
    exact ⟨rest, ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)), x, hl x List.mem_cons_self, rfl⟩

/-- Finite list of all lists over `elems` of length at most `B`. -/
def listsUpToLength {α : Type*} (elems : List α) (B : ℕ) : List (List α) :=
  (List.range (B + 1)).flatMap (listsOfLength elems)

/-- Definitional expansion of `listsUpToLength`. -/
theorem listsUpToLength_def {α : Type*} (elems : List α) (B : ℕ) :
    listsUpToLength elems B = (List.range (B + 1)).flatMap (listsOfLength elems) := rfl

/-- Membership characterization for `listsUpToLength`. -/
theorem mem_listsUpToLength {α : Type*} {elems : List α} {B : ℕ} {l : List α}
    (hlen : l.length ≤ B) (hl : ∀ x ∈ l, x ∈ elems) : l ∈ listsUpToLength elems B := by
  simp only [listsUpToLength, List.mem_flatMap, List.mem_range]
  exact ⟨l.length, Nat.lt_succ_of_le hlen, mem_listsOfLength hl⟩

/-- **Lemma 7**: A trace $\sigma$ and an SBWF-net $N$ have finitely many
skip alignments. -/
theorem finite_skipAlignments (N : SBWFNet A) (σ : Trace A) :
    {δ : List (SkipAlignMove A) | IsSkipAlignment N σ δ}.Finite := by
  refine (listsUpToLength (allowedSkipAlignMoves N σ)
    (σ.length + skipLangMaxLen N σ.length)).finite_toSet.subset ?_
  intro δ hδ
  rcases length_and_syncCount_le_of_proj δ with ⟨hdlen, hdsync⟩
  rw [hδ.1] at hdlen hdsync
  have := (length_le_skipLangMaxLen hδ.2).trans (skipLangMaxLen_mono N hdsync)
  exact mem_listsUpToLength (by omega)
    (fun m hm ↦ mem_allowedSkipAlignMoves_of_prefix (by rw [hδ.1]; exact fun _ h ↦ h)
      ⟨modelProj δ, hδ.2, List.prefix_rfl⟩ hm)

end Papers.arxiv_2506_10345

end
