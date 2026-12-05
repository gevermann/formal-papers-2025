module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, Michael Lucas, Steven J.
   Miller, Iana Vranesko, Ren Watson, Cameron White, "The Ordered Zeckendorf Game",
   arXiv:2508.20222, https://arxiv.org/abs/2508.20222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20222.Game

/-!
# The Ordered Zeckendorf Game: Shortest Game Length

This module formalizes the sharp lower bound and optimal merge-only attainment for the shortest
possible play of the Ordered Zeckendorf Game (`arXiv:2508.20222`, Section 1.2 and Section 3).

Using the list length `s.length` as a monovariant, every `.split`, `.splitTwos`, and `.switch`
move preserves the number of summands while every `.merge` and `.mergeOnes` move decreases it by
`1`. Since every play from `initialState n` to a terminal sink reaches `orderedZeckendorf n` of
length `zeckendorfCount n`, any complete play has length at least `n - zeckendorfCount n`.
Conversely, recursively merging `initialState (paperFib k)` into `[k]` from right to left and
concatenating across `orderedZeckendorf n` produces a merge-only play of exact length
`n - zeckendorfCount n`.

## Main declarations

- `Papers.arxiv_2508_20222.minGameLength`, `minGameLength_def`: minimal length of a complete
  play from `initialState n` to a terminal sink.
- `Papers.arxiv_2508_20222.length_eq_of_stepAt`, `length_le_add_of_move`,
  `length_le_add_of_play`, `zeckendorfCount_le`, `sub_zeckendorfCount_le_of_play`: list-length
  monovariant and the lower bound `n - zeckendorfCount n ≤ len` for every terminating play.
- `Papers.arxiv_2508_20222.IsMergeOnlyMove`, `MergeOnlyPlay`, `mergeOnlyPlay_to_play`,
  `mergeOnlyPlay_trans`, `mergeOnlyPlay_append_left`, `mergeOnlyPlay_append_right`:
  merge-only move sequences and append/concatenation combinators.
- `Papers.arxiv_2508_20222.exists_mergeOnlyPlay_singleton`, `exists_mergeOnlyPlay_list`,
  `exists_shortest_mergeOnlyPlay`, `exists_shortest_play`: explicit greedy merge-only play from
  `initialState n` to `orderedZeckendorf n` of length `n - zeckendorfCount n`.
- `Papers.arxiv_2508_20222.isSink_orderedZeckendorf`, `shortest_game_length`,
  `minGameLength_le_maxGameLength`: exact shortest game length
  `minGameLength n = n - zeckendorfCount n` and comparison with `maxGameLength n`.

## Source correspondence

- `finilized.tex` (up to `\end{document}` at line 602):
  - Proposition (`\label{Shortest Game}`, lines 172-175, proof lines 502-509):
    `minGameLength`, `length_eq_of_stepAt`, `length_le_add_of_play`,
    `sub_zeckendorfCount_le_of_play`, `IsMergeOnlyMove`, `MergeOnlyPlay`,
    `exists_mergeOnlyPlay_singleton`, `exists_mergeOnlyPlay_list`,
    `exists_shortest_mergeOnlyPlay`, `exists_shortest_play`, `shortest_game_length`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_20222

/-! ### Minimal game length and the list-length monovariant -/

/-- Minimal number of moves among all complete plays of the Ordered Zeckendorf Game starting from
`initialState n` and terminating at a sink in `gameDigraph`. -/
noncomputable def minGameLength (n : ℕ) : ℕ :=
  sInf {len : ℕ | ∃ t, gameDigraph.IsSink t ∧ Play (initialState n) t len}

/-- Definitional unfolding of `minGameLength`. -/
theorem minGameLength_def (n : ℕ) :
    minGameLength n = sInf {len : ℕ | ∃ t, gameDigraph.IsSink t ∧ Play (initialState n) t len} :=
  rfl

/-- Exact effect of each legal move rule on the number of summands: `.merge` and `.mergeOnes`
reduce `s.length` by `1`, whereas `.split`, `.splitTwos`, and `.switch` preserve `s.length`. -/
theorem length_eq_of_stepAt {kind : MoveKind} {p : ℕ} {s t : List ℕ}
    (hstep : StepAt kind p s t) :
    match kind with
    | .merge => t.length + 1 = s.length
    | .mergeOnes => t.length + 1 = s.length
    | .split => t.length = s.length
    | .splitTwos => t.length = s.length
    | .switch => t.length = s.length := by
  cases kind with
  | merge =>
    rcases hstep with ⟨pre, post, i, -, -, rfl, rfl⟩
    simp [Nat.add_assoc]
  | mergeOnes =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp [Nat.add_assoc]
  | split =>
    rcases hstep with ⟨pre, post, i, -, -, rfl, rfl⟩
    simp
  | splitTwos =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp
  | switch =>
    rcases hstep with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
    simp

/-- A single legal move decreases list length by at most `1`. -/
theorem length_le_add_of_move {s t : List ℕ} (hmove : Move s t) : s.length ≤ t.length + 1 := by
  rw [move_def] at hmove
  rcases hmove with ⟨kind, p, hstep⟩
  have hlen := length_eq_of_stepAt hstep
  cases kind with
  | merge | mergeOnes | split | splitTwos | switch => omega

/-- Along any legal play `Play s t len`, list length decreases by at most `len`. -/
theorem length_le_add_of_play {s t : List ℕ} {len : ℕ} (hplay : Play s t len) :
    s.length ≤ t.length + len := by
  induction hplay with
  | refl => omega
  | step hmove _ ih =>
    have hstep := length_le_add_of_move hmove
    omega

private lemma length_le_sumFib {l : List ℕ} (hl : IsValidState l) : l.length ≤ sumFib l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [isValidState_cons] at hl
    rw [List.length_cons, sumFib_cons]
    have ha : 1 ≤ paperFib a := one_le_paperFib hl.1
    have ht : t.length ≤ sumFib t := ih hl.2
    omega

/-- The Zeckendorf summand count `zeckendorfCount n` never exceeds `n`. -/
theorem zeckendorfCount_le (n : ℕ) : zeckendorfCount n ≤ n := by
  have h := length_le_sumFib (isValidState_orderedZeckendorf n)
  simpa [length_orderedZeckendorf, sumFib_orderedZeckendorf] using h

/-- Every terminating play starting from `initialState n` takes at least `n - zeckendorfCount n`
moves. -/
theorem sub_zeckendorfCount_le_of_play {n : ℕ} {t : List ℕ} {len : ℕ}
    (hplay : Play (initialState n) t len) (hsink : gameDigraph.IsSink t) :
    n - zeckendorfCount n ≤ len := by
  have hreach : Relation.ReflTransGen Move (initialState n) t :=
    play_iff_reflTransGen.mp ⟨len, hplay⟩
  have ht : t = orderedZeckendorf n := (termination_and_final_state n).2.1 t hreach hsink
  have hlen : (initialState n).length ≤ t.length + len := length_le_add_of_play hplay
  rw [length_initialState, ht, length_orderedZeckendorf] at hlen
  omega

/-! ### Merge-only plays and greedy construction -/

/-- A single move restricted to adjacent merge operations (`.merge` or `.mergeOnes`). -/
def IsMergeOnlyMove (s t : List ℕ) : Prop :=
  ∃ p, StepAt .merge p s t ∨ StepAt .mergeOnes p s t

/-- Definitional unfolding of `IsMergeOnlyMove`. -/
theorem isMergeOnlyMove_def (s t : List ℕ) :
    IsMergeOnlyMove s t = ∃ p, StepAt .merge p s t ∨ StepAt .mergeOnes p s t :=
  rfl

/-- Every merge-only move is a legal move in the Ordered Zeckendorf Game. -/
theorem isMergeOnlyMove_to_move {s t : List ℕ} (h : IsMergeOnlyMove s t) : Move s t := by
  rw [isMergeOnlyMove_def] at h
  rw [move_def]
  rcases h with ⟨p, hstep | hstep⟩
  · exact ⟨.merge, p, hstep⟩
  · exact ⟨.mergeOnes, p, hstep⟩

/-- A sequence of merge-only moves from `s` to `t`, indexed by its exact move count. -/
inductive MergeOnlyPlay : List ℕ → List ℕ → ℕ → Prop
  | refl (s : List ℕ) : MergeOnlyPlay s s 0
  | step {s u t : List ℕ} {len : ℕ} :
      IsMergeOnlyMove s u → MergeOnlyPlay u t len → MergeOnlyPlay s t (len + 1)

/-- Every merge-only play is a legal play of the same length. -/
theorem mergeOnlyPlay_to_play {s t : List ℕ} {len : ℕ} (h : MergeOnlyPlay s t len) :
    Play s t len := by
  induction h with
  | refl s => exact Play.refl s
  | step hmove _ ih => exact Play.step (isMergeOnlyMove_to_move hmove) ih

/-- Transitivity of merge-only plays adds move counts. -/
theorem mergeOnlyPlay_trans {s u t : List ℕ} {len₁ len₂ : ℕ}
    (h₁ : MergeOnlyPlay s u len₁) (h₂ : MergeOnlyPlay u t len₂) :
    MergeOnlyPlay s t (len₁ + len₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step hmove _ ih =>
    rw [Nat.succ_add]
    exact MergeOnlyPlay.step hmove (ih h₂)

private lemma isMergeOnlyMove_append_left {s t : List ℕ} (h : IsMergeOnlyMove s t)
    (post : List ℕ) : IsMergeOnlyMove (s ++ post) (t ++ post) := by
  rw [isMergeOnlyMove_def] at h ⊢
  rcases h with ⟨p, ⟨pre, suf, i, hi, hp, rfl, rfl⟩ | ⟨pre, suf, hp, rfl, rfl⟩⟩
  · refine ⟨p, .inl ⟨pre, suf ++ post, i, hi, hp, ?_, ?_⟩⟩ <;> simp [List.append_assoc]
  · refine ⟨p, .inr ⟨pre, suf ++ post, hp, ?_, ?_⟩⟩ <;> simp [List.append_assoc]

private lemma isMergeOnlyMove_append_right (pre : List ℕ) {s t : List ℕ}
    (h : IsMergeOnlyMove s t) : IsMergeOnlyMove (pre ++ s) (pre ++ t) := by
  rw [isMergeOnlyMove_def] at h ⊢
  rcases h with ⟨p, ⟨pre', suf, i, hi, hp, rfl, rfl⟩ | ⟨pre', suf, hp, rfl, rfl⟩⟩
  · refine ⟨pre.length + p, .inl ⟨pre ++ pre', suf, i, hi, ?_, ?_, ?_⟩⟩
    · simp [hp]
    · simp [List.append_assoc]
    · simp [List.append_assoc]
  · refine ⟨pre.length + p, .inr ⟨pre ++ pre', suf, ?_, ?_, ?_⟩⟩
    · simp [hp]
    · simp [List.append_assoc]
    · simp [List.append_assoc]

/-- Lifting a merge-only play on the left factor across right concatenation `· ++ post`. -/
theorem mergeOnlyPlay_append_left {s t : List ℕ} {len : ℕ}
    (h : MergeOnlyPlay s t len) (post : List ℕ) :
    MergeOnlyPlay (s ++ post) (t ++ post) len := by
  induction h with
  | refl s => exact MergeOnlyPlay.refl (s ++ post)
  | step hmove _ ih => exact MergeOnlyPlay.step (isMergeOnlyMove_append_left hmove post) ih

/-- Lifting a merge-only play on the right factor across left concatenation `pre ++ ·`,
shifting each move position by `pre.length`. -/
theorem mergeOnlyPlay_append_right (pre : List ℕ) {s t : List ℕ} {len : ℕ}
    (h : MergeOnlyPlay s t len) : MergeOnlyPlay (pre ++ s) (pre ++ t) len := by
  induction h with
  | refl s => exact MergeOnlyPlay.refl (pre ++ s)
  | step hmove _ ih => exact MergeOnlyPlay.step (isMergeOnlyMove_append_right pre hmove) ih

private lemma initialState_add (a b : ℕ) :
    initialState (a + b) = initialState a ++ initialState b := by
  rw [initialState_def, initialState_def, initialState_def, List.replicate_add]

/-- For every `1 ≤ k`, the initial configuration of `paperFib k` ones merges in `paperFib k - 1`
merge-only moves to the singleton `[k]`. -/
theorem exists_mergeOnlyPlay_singleton {k : ℕ} (hk : 1 ≤ k) :
    MergeOnlyPlay (initialState (paperFib k)) [k] (paperFib k - 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
    · have hkeq : k = 1 := by omega
      subst hkeq
      rw [paperFib_one, initialState_def]
      exact MergeOnlyPlay.refl [1]
    · rw [paperFib_two, initialState_def]
      refine MergeOnlyPlay.step ⟨0, .inr ⟨[], [], rfl, rfl, rfl⟩⟩ (MergeOnlyPlay.refl [2])
    · have hk1 : 1 ≤ k - 2 := by omega
      have hk2 : 1 ≤ k - 1 := by omega
      have hfib : paperFib k = paperFib (k - 2) + paperFib (k - 1) := by
        simpa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] using
          paperFib_add_two hk1
      have h1 : MergeOnlyPlay (initialState (paperFib (k - 2))) [k - 2] (paperFib (k - 2) - 1) :=
        ih (k - 2) (by omega) hk1
      have h2 : MergeOnlyPlay (initialState (paperFib (k - 1))) [k - 1] (paperFib (k - 1) - 1) :=
        ih (k - 1) (by omega) hk2
      have h1' := mergeOnlyPlay_append_left h1 (initialState (paperFib (k - 1)))
      have h2' := mergeOnlyPlay_append_right [k - 2] h2
      have h3 : MergeOnlyPlay ([k - 2] ++ [k - 1]) [k] 1 := by
        refine MergeOnlyPlay.step ⟨0, .inl ⟨[], [], k - 2, hk1, rfl, ?_, ?_⟩⟩
          (MergeOnlyPlay.refl [k])
        · simp [show k - 2 + 1 = k - 1 by omega]
        · simp [show k - 2 + 2 = k by omega]
      have hcomp := mergeOnlyPlay_trans (mergeOnlyPlay_trans h1' h2') h3
      have hpos1 : 1 ≤ paperFib (k - 2) := one_le_paperFib hk1
      have hpos2 : 1 ≤ paperFib (k - 1) := one_le_paperFib hk2
      rw [hfib, initialState_add]
      rwa [show paperFib (k - 2) - 1 + (paperFib (k - 1) - 1) + 1 =
          paperFib (k - 2) + paperFib (k - 1) - 1 by omega] at hcomp

/-- Every valid state `l` is reachable from `initialState (sumFib l)` in `sumFib l - l.length`
merge-only moves. -/
theorem exists_mergeOnlyPlay_list {l : List ℕ} (hl : IsValidState l) :
    MergeOnlyPlay (initialState (sumFib l)) l (sumFib l - l.length) := by
  induction l with
  | nil =>
    rw [sumFib_nil, initialState_def]
    exact MergeOnlyPlay.refl []
  | cons a t ih =>
    rw [isValidState_cons] at hl
    have h1 := exists_mergeOnlyPlay_singleton hl.1
    have h2 := ih hl.2
    have h1' := mergeOnlyPlay_append_left h1 (initialState (sumFib t))
    have h2' := mergeOnlyPlay_append_right [a] h2
    have hcomp := mergeOnlyPlay_trans h1' h2'
    have ha_pos : 1 ≤ paperFib a := one_le_paperFib hl.1
    have ht_len : t.length ≤ sumFib t := length_le_sumFib hl.2
    rw [sumFib_cons, initialState_add]
    simpa [show paperFib a - 1 + (sumFib t - t.length) =
        paperFib a + sumFib t - (t.length + 1) by omega] using hcomp

/-- From `initialState n`, there exists a merge-only play reaching `orderedZeckendorf n` in
exactly `n - zeckendorfCount n` moves. -/
theorem exists_shortest_mergeOnlyPlay (n : ℕ) :
    MergeOnlyPlay (initialState n) (orderedZeckendorf n) (n - zeckendorfCount n) := by
  have h := exists_mergeOnlyPlay_list (isValidState_orderedZeckendorf n)
  rwa [sumFib_orderedZeckendorf, length_orderedZeckendorf] at h

/-- From `initialState n`, there exists a legal play reaching `orderedZeckendorf n` in exactly
`n - zeckendorfCount n` moves. -/
theorem exists_shortest_play (n : ℕ) :
    Play (initialState n) (orderedZeckendorf n) (n - zeckendorfCount n) :=
  mergeOnlyPlay_to_play (exists_shortest_mergeOnlyPlay n)

/-! ### Shortest game length characterization -/

/-- The ordered Zeckendorf decomposition `orderedZeckendorf n` is always a terminal sink in
`gameDigraph`. -/
theorem isSink_orderedZeckendorf (n : ℕ) : gameDigraph.IsSink (orderedZeckendorf n) :=
  (isSink_iff_orderedZeckendorf (isValidState_orderedZeckendorf n)).mpr
    (by rw [sumFib_orderedZeckendorf])

/-- Exact shortest game length characterization: `minGameLength n` equals `n - zeckendorfCount n`,
every terminating play from `initialState n` has length at least `n - zeckendorfCount n`, and this
lower bound is attained by a merge-only play to `orderedZeckendorf n`. -/
theorem shortest_game_length (n : ℕ) :
    minGameLength n = n - zeckendorfCount n ∧
    (∀ t len, Play (initialState n) t len → gameDigraph.IsSink t → n - zeckendorfCount n ≤ len) ∧
    MergeOnlyPlay (initialState n) (orderedZeckendorf n) (n - zeckendorfCount n) := by
  have hmop : MergeOnlyPlay (initialState n) (orderedZeckendorf n) (n - zeckendorfCount n) :=
    exists_shortest_mergeOnlyPlay n
  have hplay : Play (initialState n) (orderedZeckendorf n) (n - zeckendorfCount n) :=
    mergeOnlyPlay_to_play hmop
  have hsink : gameDigraph.IsSink (orderedZeckendorf n) := isSink_orderedZeckendorf n
  have hlower :
      ∀ t len, Play (initialState n) t len → gameDigraph.IsSink t → n - zeckendorfCount n ≤ len :=
    fun _ _ hp hs ↦ sub_zeckendorfCount_le_of_play hp hs
  have hmin : minGameLength n = n - zeckendorfCount n := by
    apply le_antisymm
    · rw [minGameLength_def]
      exact Nat.sInf_le ⟨orderedZeckendorf n, hsink, hplay⟩
    · rw [minGameLength_def]
      refine le_csInf ⟨n - zeckendorfCount n, orderedZeckendorf n, hsink, hplay⟩ ?_
      rintro len ⟨t, ht_sink, ht_play⟩
      exact hlower t len ht_play ht_sink
  exact ⟨hmin, hlower, hmop⟩

/-- The minimal game length never exceeds the maximal game length `maxGameLength n`. -/
theorem minGameLength_le_maxGameLength (n : ℕ) : minGameLength n ≤ maxGameLength n := by
  have hmax := (maxGameLength_characterization n).1
  have hsink := isSink_orderedZeckendorf n
  have hge := (shortest_game_length n).2.1 (orderedZeckendorf n) (maxGameLength n) hmax hsink
  rw [(shortest_game_length n).1]
  exact hge

end Papers.arxiv_2508_20222
