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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2508_20222.HigherRepetitions
public import Papers.arxiv_2508_20222.ShortestGame
public import Papers.arxiv_2508_20222.UpperBound

/-!
# The Ordered Zeckendorf Game: Open Conjectures, Small-`n` Strategies, and Errata Witnesses

This module formalizes the remaining mathematical statements and explicit computational witnesses
of Bortnovskyi, Lucas, Miller, Vranesko, Watson, and White (*The Ordered Zeckendorf Game*,
`arXiv:2508.20222`, Sections 1.2, 3, and 4):

1. **Conjecture 1.7 (`Longest strategy`)**: `LongestStrategyConjecture` states as a `Prop` that
   `lgsLength n = maxGameLength n` for all `n : ℕ`. We verify `lgsLength n` for `0 ≤ n ≤ 6`,
   prove `lgsLength n = maxGameLength n` unconditionally for all `n ≤ 5` under standard Lean
   axioms, and derive the conditional refined upper bound on `lgsLength n` assuming
   `LongestStrategyConjecture`.
2. **Conjecture 3.1 (`conj:log-gaussian`)**: Using well-founded recursion on `gameWF` and the
   finite out-neighbor finset `gameOutFinset`, we prove that distinct legal moves from a state
   always produce distinct successors (`stepAt_unique_of_eq`), define the exact uniform random play
   length distribution `randomPlayLengthProb n k` and Player 1 win probability
   `randomPlayer1WinProb n`, prove that `randomPlayLengthProb n` is a genuine probability
   distribution summing to `1` on `Finset.Icc 1 (n * (n - 1) / 2)` for every `n ≥ 2`
   (`sum_randomPlayLengthProb_Icc_eq_one`), establish base cases (`n = 1, 2`), and state
   `LogGaussianConjecture : Prop` on Mathlib's canonical Gaussian measure
   `ProbabilityTheory.gaussianReal 0 1`.
3. **Section 4 Winning Strategy Verifications**: We certify on `gameDigraph` that `initialState 1`
   is a P-position (Player 2 wins) and `initialState n` is an N-position (Player 1 wins) for
   `n = 2, 3, 4, 5`.
4. **Compiled-Source Discrepancies & Non-Vacuity Witnesses**: We construct explicit `LGSPlay` and
   `LGSMacroStep` witnesses in Lean 4 for the two endgame transitions `(noRepetitions, stateTwo)`
   (from `initialState 10` at `[2, 3, 4] → [4, 4]`) and `(noRepetitions, stateThree)` (from
   `initialState 16` at `[3, 4, 5] → [5, 5]`) omitted from Figure 1 (`finilized.tex`, lines
   229-255, 349), the swapped odd/even Phase 1 move counts and terminal `F_1` counts at
   `finilized.tex` line 369 (`n = 4` vs `n = 5`), and a positive non-degenerate joint-hypothesis
   witness `fig1Adj_macroStep_witness` for `fig1Adj_of_lgsMacroStep_of_two_le_count` (`n = 7`).

## Main declarations

- `Papers.arxiv_2508_20222.LongestStrategyConjecture`, `longestStrategyConjecture_iff`,
  `lgsLength_eq_maxGameLength_of_le_five`, `lgsLength_refined_upper_bound_of_conjecture`:
  Conjecture 1.7 (`Prop`), small-`n` exactness, and conditional asymptotic upper bound.
- `Papers.arxiv_2508_20222.gameOutFinset`, `stepAt_unique_of_eq`, `randomPlayLengthProbFrom`,
  `randomPlayLengthProb`, `sum_randomPlayLengthProbFrom_eq_one`,
  `sum_randomPlayLengthProb_Icc_eq_one`, `randomPlayer1WinProbFrom`, `randomPlayer1WinProb`,
  `LogGaussianConjecture`, `logGaussianConjecture_iff`: uniform random game probabilities,
  normalization proofs, and Conjecture 3.1 (`Prop`).
- `Papers.arxiv_2508_20222.isPPosition_initialState_one`, `isNPosition_initialState_two`,
  `isNPosition_initialState_three`, `isNPosition_initialState_four`,
  `isNPosition_initialState_five`: exact P/N-position certificates for `1 ≤ n ≤ 5`.
- `Papers.arxiv_2508_20222.errata_fig1_noRepetitions_to_stateTwo`,
  `errata_fig1_noRepetitions_to_stateThree`, `errata_phase1_parity_swap`,
  `fig1Adj_macroStep_witness`: explicit errata counterexample and Figure 1 transition witnesses.

## Source correspondence

- `finilized.tex` (up to `\end{document}` at line 602):
  - Conjecture (`\label{Longest strategy}`, lines 202-205): `LongestStrategyConjecture`,
    `longestStrategyConjecture_iff`, `lgsLength_eq_maxGameLength_of_le_five`,
    `lgsLength_refined_upper_bound_of_conjecture`.
  - Conjecture (`\label{conj:log-gaussian}`, lines 513-515): `gameOutFinset`,
    `stepAt_unique_of_eq`, `randomPlayLengthProbFrom`, `randomPlayLengthProb`,
    `sum_randomPlayLengthProbFrom_eq_one`, `sum_randomPlayLengthProb_Icc_eq_one`,
    `randomPlayer1WinProbFrom`, `randomPlayer1WinProb`, `LogGaussianConjecture`,
    `logGaussianConjecture_iff`.
  - Section 4 (`Game Winning Strategy`, lines 523-532): `isPPosition_initialState_one`,
    `isNPosition_initialState_two`, `isNPosition_initialState_three`,
    `isNPosition_initialState_four`, `isNPosition_initialState_five`.
  - Errata and Figure 1 witnesses (Figure `\label{fig:higher-repetitions}`, lines 229-255,
    line 349, and line 369): `errata_fig1_noRepetitions_to_stateTwo`,
    `errata_fig1_noRepetitions_to_stateThree`, `errata_phase1_parity_swap`,
    `fig1Adj_macroStep_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2508_20222

open Nat List

/-! ### Conjecture 1.7: Optimality of the Long Game Strategy (`Longest strategy`) -/

/-- **Conjecture 1.7 (`Longest strategy`, `finilized.tex` lines 202-205)**: The Long Game Strategy
achieves the maximal game length `lgsLength n = maxGameLength n` for every `n : ℕ`. -/
def LongestStrategyConjecture : Prop :=
  ∀ n : ℕ, lgsLength n = maxGameLength n

/-- Definitional characterization of `LongestStrategyConjecture`. -/
theorem longestStrategyConjecture_iff :
    LongestStrategyConjecture ↔ ∀ n : ℕ, lgsLength n = maxGameLength n :=
  Iff.rfl

private def trySwitch : List ℕ → Option (List ℕ)
  | a :: b :: rest =>
    if 1 ≤ b ∧ b < a then some (b :: a :: rest)
    else (trySwitch (b :: rest)).map (a :: ·)
  | _ => none

private def tryMergeOnes : List ℕ → Option (List ℕ)
  | 1 :: 1 :: rest => some (2 :: rest)
  | a :: rest => (tryMergeOnes rest).map (a :: ·)
  | [] => none

private def trySplit : List ℕ → Option (List ℕ)
  | a :: b :: rest =>
    match trySplit (b :: rest) with
    | some r => some (a :: r)
    | none =>
      if a = b ∧ 2 ≤ a then
        some ((if a = 2 then [1, 3] else [a - 2, a + 1]) ++ rest)
      else none
  | _ => none

private def tryMerge : List ℕ → Option (List ℕ)
  | a :: b :: rest =>
    if 1 ≤ a ∧ b = a + 1 then some ((a + 2) :: rest)
    else (tryMerge (b :: rest)).map (a :: ·)
  | _ => none

private def lgsStepFun (s : List ℕ) : Option (List ℕ) :=
  trySwitch s <|> tryMergeOnes s <|> trySplit s <|> tryMerge s

private def lgsIter : ℕ → List ℕ → Option (List ℕ)
  | 0, s => some s
  | k + 1, s => (lgsStepFun s).bind (lgsIter k)

private lemma trySwitch_some {s t : List ℕ} (h : trySwitch s = some t) :
    ∃ p, StepAt .switch p s t := by
  induction s generalizing t with
  | nil => simp [trySwitch] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [trySwitch] at h
    | cons b post =>
      unfold trySwitch at h
      split_ifs at h with hab
      · obtain rfl := Option.some.inj h
        exact ⟨0, [], post, a, b, hab.1, hab.2, rfl, rfl, rfl⟩
      · rcases Option.map_eq_some_iff.mp h with ⟨r, hr, rfl⟩
        rcases ih hr with ⟨p, pre, suf, i, j, hj, hji, rfl, hs, rfl⟩
        exact ⟨(a :: pre).length, a :: pre, suf, i, j, hj, hji, rfl,
          by simp [hs, List.append_assoc], by simp [List.append_assoc]⟩

private lemma trySwitch_none {s : List ℕ} (h : trySwitch s = none) : ¬ HasSwitch s := by
  rintro ⟨p, t, pre, post, i, j, hj, hji, -, rfl, -⟩
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, trySwitch] at h
    split_ifs at h with hab
    exact hab ⟨hj, hji⟩
  | cons a pre ih =>
    cases htail : pre ++ [i, j] ++ post with
    | nil => simp at htail
    | cons b rest =>
      have h' : trySwitch (a :: b :: rest) = none := by
        simpa only [List.cons_append, htail] using h
      unfold trySwitch at h'
      split_ifs at h'
      simp only [Option.map_eq_none_iff, ← htail] at h'
      exact ih h'

private lemma tryMergeOnes_some {s t : List ℕ} (h : tryMergeOnes s = some t) :
    ∃ p, StepAt .mergeOnes p s t ∧ ∀ p' t', StepAt .mergeOnes p' s t' → p ≤ p' := by
  induction s generalizing t with
  | nil => simp [tryMergeOnes] at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases a <;> simp [tryMergeOnes] at h
    | cons b post =>
      by_cases hab : a = 1 ∧ b = 1
      · rcases hab with ⟨rfl, rfl⟩
        simp only [tryMergeOnes, Option.some.injEq] at h
        subst h
        exact ⟨0, ⟨[], post, rfl, rfl, rfl⟩, fun p' _ _ ↦ Nat.zero_le p'⟩
      · have hstep : tryMergeOnes (a :: b :: post) = (tryMergeOnes (b :: post)).map (a :: ·) := by
          cases a with
          | zero => rfl
          | succ m =>
            cases m with
            | zero =>
              cases b with
              | zero => rfl
              | succ k => cases k with | zero => exact absurd ⟨rfl, rfl⟩ hab | succ _ => rfl
            | succ _ => rfl
        rw [hstep] at h
        rcases Option.map_eq_some_iff.mp h with ⟨r, hr, rfl⟩
        rcases ih hr with ⟨p, ⟨pre, suf, rfl, hs, rfl⟩, hmin⟩
        refine ⟨(a :: pre).length, ⟨a :: pre, suf, rfl, by simp [hs], by simp⟩, ?_⟩
        rintro p' t' ⟨pre', suf', rfl, hs', -⟩
        cases pre' with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs'
          exact absurd ⟨hs'.1, hs'.2.1⟩ hab
        | cons x pre'' =>
          simp only [List.cons_append, List.cons.injEq] at hs'
          have hle := hmin pre''.length (pre'' ++ [2] ++ suf') ⟨pre'', suf', rfl, hs'.2, rfl⟩
          simp only [List.length_cons] at hle ⊢
          omega

private lemma tryMergeOnes_none {s : List ℕ} (h : tryMergeOnes s = none) : ¬ HasMergeOnes s := by
  rintro ⟨p, t, pre, post, -, rfl, -⟩
  induction pre with
  | nil => simp [tryMergeOnes] at h
  | cons a pre ih =>
    simp only [List.cons_append] at h
    cases a with
    | zero => simp only [tryMergeOnes, Option.map_eq_none_iff] at h; exact ih h
    | succ m =>
      cases m with
      | zero =>
        cases pre with
        | nil => cases h
        | cons b pre' =>
          cases b with
          | zero =>
            change (tryMergeOnes (0 :: pre' ++ [1, 1] ++ post)).map (1 :: ·) = none at h
            rw [Option.map_eq_none_iff] at h; exact ih h
          | succ k =>
            cases k with
            | zero => cases h
            | succ l =>
              change (tryMergeOnes ((l + 1 + 1) :: pre' ++ [1, 1] ++ post)).map (1 :: ·) = none at h
              rw [Option.map_eq_none_iff] at h; exact ih h
      | succ _ => simp only [tryMergeOnes, Option.map_eq_none_iff] at h; exact ih h

private lemma trySplit_none {s : List ℕ} (h : trySplit s = none) : ¬ HasSplit s := by
  rintro ⟨p, t, hsp⟩
  have hex : ∃ pre post i, 2 ≤ i ∧ s = pre ++ [i, i] ++ post := by
    rcases hsp with ⟨pre, post, i, hi, -, hs, -⟩ | ⟨pre, post, -, hs, -⟩
    · exact ⟨pre, post, i, by omega, hs⟩
    · exact ⟨pre, post, 2, le_rfl, hs⟩
  rcases hex with ⟨pre, post, i, hi, rfl⟩
  suffices h : ∀ p t, IsSplitAt p (pre ++ [i, i] ++ post) t → False from h p t hsp
  induction pre generalizing p t with
  | nil =>
    intro _ _ _
    simp only [List.nil_append, List.cons_append, trySplit] at h
    cases hts : trySplit (i :: post) with
    | some _ => rw [hts] at h; simp at h
    | none =>
      rw [hts] at h
      split_ifs at h with hab
      exact hab ⟨trivial, hi⟩
  | cons a pre ih =>
    intro _ _ _
    cases htail : pre ++ [i, i] ++ post with
    | nil => simp at htail
    | cons b rest =>
      have h' : trySplit (a :: b :: rest) = none := by
        simpa only [List.cons_append, htail] using h
      unfold trySplit at h'
      cases hts : trySplit (b :: rest) with
      | some _ => rw [hts] at h'; simp at h'
      | none =>
        rw [← htail] at hts
        by_cases hi2 : i = 2
        · subst hi2
          exact ih _ _ hts (Or.inr ⟨pre, post, rfl, rfl, rfl⟩) _ _
            (Or.inr ⟨pre, post, rfl, rfl, rfl⟩)
        · exact ih _ _ hts (Or.inl ⟨pre, post, i, by omega, rfl, rfl, rfl⟩) _ _
            (Or.inl ⟨pre, post, i, by omega, rfl, rfl, rfl⟩)

private lemma trySplit_some {s t : List ℕ} (h : trySplit s = some t) :
    ∃ p, IsSplitAt p s t ∧ ∀ p' t', IsSplitAt p' s t' → p' ≤ p := by
  induction s generalizing t with
  | nil => simp [trySplit] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [trySplit] at h
    | cons b post =>
      unfold trySplit at h
      cases hts : trySplit (b :: post) with
      | some r =>
        rw [hts] at h
        obtain rfl := Option.some.inj h
        rcases ih hts with ⟨p, hsp, hmax⟩
        have hsp' : IsSplitAt (p + 1) (a :: b :: post) (a :: r) := by
          rcases hsp with ⟨pre, suf, i, hi, rfl, hs, rfl⟩ | ⟨pre, suf, rfl, hs, rfl⟩
          · exact Or.inl ⟨a :: pre, suf, i, hi, rfl, by simp [hs], by simp⟩
          · exact Or.inr ⟨a :: pre, suf, rfl, by simp [hs], by simp⟩
        refine ⟨p + 1, hsp', fun p' t' hp' ↦ ?_⟩
        cases p' with
        | zero => exact Nat.zero_le _
        | succ q' =>
          have hq' : IsSplitAt q' (b :: post) (t'.drop 1) := by
            rcases hp' with ⟨pre, suf, i, hi, hlen, hs, rfl⟩ | ⟨pre, suf, hlen, hs, rfl⟩
            · cases pre with
              | nil => simp at hlen
              | cons x pre' =>
                simp only [List.cons_append, List.cons.injEq] at hs
                exact Or.inl ⟨pre', suf, i, hi, by simp at hlen; omega, hs.2, by simp⟩
            · cases pre with
              | nil => simp at hlen
              | cons x pre' =>
                simp only [List.cons_append, List.cons.injEq] at hs
                exact Or.inr ⟨pre', suf, by simp at hlen; omega, hs.2, by simp⟩
          have := hmax q' (t'.drop 1) hq'
          omega
      | none =>
        rw [hts] at h
        split_ifs at h with hab ha2
        · obtain rfl := Option.some.inj h
          rcases hab with ⟨rfl, -⟩
          subst ha2
          refine ⟨0, Or.inr ⟨[], post, rfl, rfl, rfl⟩, fun p' t' hp' ↦ ?_⟩
          by_contra hgt
          apply trySplit_none hts
          rcases hp' with ⟨pre, suf, i, hi, hlen, hs, rfl⟩ | ⟨pre, suf, hlen, hs, rfl⟩
          · cases pre with
            | nil => simp at hlen; omega
            | cons x pre' =>
              simp only [List.cons_append, List.cons.injEq] at hs
              exact ⟨pre'.length, pre' ++ [i - 2, i + 1] ++ suf,
                Or.inl ⟨pre', suf, i, hi, rfl, hs.2, rfl⟩⟩
          · cases pre with
            | nil => simp at hlen; omega
            | cons x pre' =>
              simp only [List.cons_append, List.cons.injEq] at hs
              exact ⟨pre'.length, pre' ++ [1, 3] ++ suf,
                Or.inr ⟨pre', suf, rfl, hs.2, rfl⟩⟩
        · obtain rfl := Option.some.inj h
          rcases hab with ⟨rfl, ha_ge⟩
          refine ⟨0, Or.inl ⟨[], post, a, by omega, rfl, rfl, rfl⟩, fun p' t' hp' ↦ ?_⟩
          by_contra hgt
          apply trySplit_none hts
          rcases hp' with ⟨pre, suf, i, hi, hlen, hs, rfl⟩ | ⟨pre, suf, hlen, hs, rfl⟩
          · cases pre with
            | nil => simp at hlen; omega
            | cons x pre' =>
              simp only [List.cons_append, List.cons.injEq] at hs
              exact ⟨pre'.length, pre' ++ [i - 2, i + 1] ++ suf,
                Or.inl ⟨pre', suf, i, hi, rfl, hs.2, rfl⟩⟩
          · cases pre with
            | nil => simp at hlen; omega
            | cons x pre' =>
              simp only [List.cons_append, List.cons.injEq] at hs
              exact ⟨pre'.length, pre' ++ [1, 3] ++ suf,
                Or.inr ⟨pre', suf, rfl, hs.2, rfl⟩⟩

private lemma tryMerge_some {s t : List ℕ} (h : tryMerge s = some t) :
    ∃ p, StepAt .merge p s t ∧ ∀ p' t', StepAt .merge p' s t' → p ≤ p' := by
  induction s generalizing t with
  | nil => simp [tryMerge] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [tryMerge] at h
    | cons b post =>
      unfold tryMerge at h
      split_ifs at h with hab
      · obtain rfl := Option.some.inj h
        rcases hab with ⟨ha, rfl⟩
        exact ⟨0, ⟨[], post, a, ha, rfl, rfl, rfl⟩, fun p' _ _ ↦ Nat.zero_le p'⟩
      · rcases Option.map_eq_some_iff.mp h with ⟨r, hr, rfl⟩
        rcases ih hr with ⟨p, ⟨pre, suf, i, hi, rfl, hs, rfl⟩, hmin⟩
        refine ⟨(a :: pre).length, ⟨a :: pre, suf, i, hi, rfl, by simp [hs], by simp⟩, ?_⟩
        rintro p' t' ⟨pre', suf', i', hi', rfl, hs', -⟩
        cases pre' with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs'
          exact absurd ⟨hs'.1 ▸ hi', hs'.2.1 ▸ hs'.1 ▸ rfl⟩ hab
        | cons x pre'' =>
          simp only [List.cons_append, List.cons.injEq] at hs'
          have hle := hmin pre''.length (pre'' ++ [i' + 2] ++ suf')
            ⟨pre'', suf', i', hi', rfl, hs'.2, rfl⟩
          simp only [List.length_cons] at hle ⊢
          omega

private lemma tryMerge_none {s : List ℕ} (h : tryMerge s = none) : ¬ HasMerge s := by
  rintro ⟨p, t, pre, post, i, hi, -, rfl, -⟩
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, tryMerge] at h
    split_ifs at h with hab
    exact hab ⟨hi, trivial⟩
  | cons a pre ih =>
    cases htail : pre ++ [i, i + 1] ++ post with
    | nil => simp at htail
    | cons b rest =>
      have h' : tryMerge (a :: b :: rest) = none := by
        simpa only [List.cons_append, htail] using h
      unfold tryMerge at h'
      split_ifs at h'
      simp only [Option.map_eq_none_iff, ← htail] at h'
      exact ih h'

private lemma lgsStepFun_some {s t : List ℕ} (h : lgsStepFun s = some t) : IsLGSStep s t := by
  unfold lgsStepFun at h
  cases hsw : trySwitch s with
  | some u =>
    rw [hsw] at h
    obtain rfl := Option.some.inj h
    exact Or.inl (trySwitch_some hsw)
  | none =>
    rw [hsw] at h
    have hnsw := trySwitch_none hsw
    cases hmo : tryMergeOnes s with
    | some u =>
      rw [hmo] at h
      obtain rfl := Option.some.inj h
      exact Or.inr (Or.inl ⟨hnsw, tryMergeOnes_some hmo⟩)
    | none =>
      rw [hmo] at h
      have hnmo := tryMergeOnes_none hmo
      cases hsp : trySplit s with
      | some u =>
        rw [hsp] at h
        obtain rfl := Option.some.inj h
        exact Or.inr (Or.inr (Or.inl ⟨hnsw, hnmo, trySplit_some hsp⟩))
      | none =>
        rw [hsp] at h
        have hnsp := trySplit_none hsp
        exact Or.inr (Or.inr (Or.inr ⟨hnsw, hnmo, hnsp, tryMerge_some h⟩))

private lemma lgsStepFun_none_isSink {s : List ℕ} (h : lgsStepFun s = none) :
    gameDigraph.IsSink s := by
  unfold lgsStepFun at h
  cases hsw : trySwitch s with
  | some _ => rw [hsw] at h; simp at h
  | none =>
    rw [hsw] at h
    cases hmo : tryMergeOnes s with
    | some _ => rw [hmo] at h; simp at h
    | none =>
      rw [hmo] at h
      cases hsp : trySplit s with
      | some _ => rw [hsp] at h; simp at h
      | none =>
        rw [hsp] at h
        intro t ⟨kind, p, hstep⟩
        cases kind with
        | merge => exact tryMerge_none h ⟨p, t, hstep⟩
        | mergeOnes => exact tryMergeOnes_none hmo ⟨p, t, hstep⟩
        | split => exact trySplit_none hsp ⟨p, t, Or.inl hstep⟩
        | splitTwos => exact trySplit_none hsp ⟨p, t, Or.inr hstep⟩
        | switch => exact trySwitch_none hsw ⟨p, t, hstep⟩

private lemma lgsPlay_of_lgsIter {k : ℕ} {s t : List ℕ} (h : lgsIter k s = some t) :
    LGSPlay s t k := by
  induction k generalizing s with
  | zero =>
    obtain rfl := Option.some.inj h
    exact LGSPlay.refl s
  | succ k ih =>
    simp only [lgsIter, Option.bind_eq_some_iff] at h
    rcases h with ⟨u, hstep, hrest⟩
    exact LGSPlay.step (lgsStepFun_some hstep) (ih hrest)

private lemma lgsLength_eq_of_lgsIter {n k : ℕ} (t : List ℕ)
    (hiter : lgsIter k (initialState n) = some t) (hsink : lgsStepFun t = none) :
    lgsLength n = k :=
  (length_eq_lgsLength_of_isMaximalLGSPlay
    ⟨t, lgsPlay_of_lgsIter hiter, lgsStepFun_none_isSink hsink⟩).symm

/-- `lgsLength 0 = 0`. -/
theorem lgsLength_zero : lgsLength 0 = 0 :=
  lgsLength_eq_of_lgsIter [] (by decide) (by decide)

/-- `lgsLength 1 = 0`. -/
theorem lgsLength_one : lgsLength 1 = 0 :=
  lgsLength_eq_of_lgsIter [1] (by decide) (by decide)

/-- `lgsLength 2 = 1`. -/
theorem lgsLength_two : lgsLength 2 = 1 :=
  lgsLength_eq_of_lgsIter [2] (by decide) (by decide)

/-- `lgsLength 3 = 3`. -/
theorem lgsLength_three : lgsLength 3 = 3 :=
  lgsLength_eq_of_lgsIter [3] (by decide) (by decide)

/-- `lgsLength 4 = 5`. -/
theorem lgsLength_four : lgsLength 4 = 5 :=
  lgsLength_eq_of_lgsIter [1, 3] (by decide) (by decide)

/-- `lgsLength 5 = 9`. -/
theorem lgsLength_five : lgsLength 5 = 9 :=
  lgsLength_eq_of_lgsIter [4] (by decide) (by decide)

/-- `lgsLength 6 = 13`. -/
theorem lgsLength_six : lgsLength 6 = 13 :=
  lgsLength_eq_of_lgsIter [1, 4] (by decide) (by decide)

private lemma maxGameLength_eq_lgsLength_of_le {n : ℕ} (hup : maxGameLength n ≤ lgsLength n) :
    maxGameLength n = lgsLength n :=
  le_antisymm hup (lgsLength_le_maxGameLength n)

/-- `maxGameLength 0 = 0`. -/
theorem maxGameLength_zero : maxGameLength 0 = 0 :=
  (maxGameLength_eq_lgsLength_of_le (by have h := maxGameLength_le 0; omega)).trans lgsLength_zero

/-- `maxGameLength 1 = 0`. -/
theorem maxGameLength_one : maxGameLength 1 = 0 :=
  (maxGameLength_eq_lgsLength_of_le (by have h := maxGameLength_le 1; omega)).trans lgsLength_one

/-- `maxGameLength 2 = 1`. -/
theorem maxGameLength_two : maxGameLength 2 = 1 :=
  (maxGameLength_eq_lgsLength_of_le
    (by have h := maxGameLength_le 2; rw [lgsLength_two]; omega)).trans lgsLength_two

/-- `maxGameLength 3 = 3`. -/
theorem maxGameLength_three : maxGameLength 3 = 3 :=
  (maxGameLength_eq_lgsLength_of_le
    (by have h := maxGameLength_le 3; rw [lgsLength_three]; omega)).trans lgsLength_three

/-- `maxGameLength 4 = 5`. -/
theorem maxGameLength_four : maxGameLength 4 = 5 := by
  rw [← lgsLength_four]
  refine maxGameLength_eq_lgsLength_of_le ?_
  obtain ⟨hplay, -⟩ := maxGameLength_characterization 4
  have hmono := play_length_add_monovariant_le hplay
  have hoz : orderedZeckendorf 4 = [1, 3] :=
    (eq_orderedZeckendorf_of_isChain (by intro x hx; simp at hx; omega) (by decide)
      (by decide)).symm
  have hm4 : monovariant (initialState 4) = 10 := by decide
  have hm13 : monovariant [1, 3] = 5 := by decide
  rw [hoz, hm4, hm13] at hmono
  rw [lgsLength_four]
  omega

private lemma monovariant_drop_ge_two_of_creates_four {kind : MoveKind} {p : ℕ} {u v : List ℕ}
    (hstep : StepAt kind p u v) (hu : ∀ x ∈ u, x ≤ 3) (hv : ¬ ∀ x ∈ v, x ≤ 3) :
    monovariant v + 2 ≤ monovariant u := by
  cases kind with
  | merge =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    have hi3 : i + 1 ≤ 3 := hu (i + 1) (by simp)
    have hi2 : ¬ (i + 2 ≤ 3) := by
      intro hle; apply hv; intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (hx | rfl) | hx
      · exact hu x (by simp [hx])
      · exact hle
      · exact hu x (by simp [hx])
    have hi_eq : i = 2 := by omega
    subst hi_eq
    simp only [monovariant_append, List.length_cons, List.length_nil, monovariant_cons,
      monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil, paperFib_two, add_zero, zero_add]
    have hp3 : paperFib (2 + 1) = 3 := rfl
    have hp4 : paperFib (2 + 2) = 5 := rfl
    rw [hp3, hp4]
    nlinarith
  | mergeOnes =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    exfalso; apply hv; intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl) | hx
    · exact hu x (by simp [hx])
    · omega
    · exact hu x (by simp [hx])
  | split =>
    have hdrop := monovariant_stepAt_drop hstep
    rcases hdrop with ⟨pre, post, i, hi, rfl, heq⟩
    have hi3 : i ≤ 3 := hu i (by simp)
    have hi_eq : i = 3 := by omega
    subst hi_eq
    have : paperFib (3 - 1) = 2 := rfl
    omega
  | splitTwos =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    exfalso; apply hv; intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl | rfl) | hx
    · exact hu x (by simp [hx])
    · omega
    · omega
    · exact hu x (by simp [hx])
  | switch =>
    rcases hstep with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
    exfalso; apply hv; intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl | rfl) | hx
    · exact hu x (by simp [hx])
    · exact hu _ (by simp)
    · exact hu _ (by simp)
    · exact hu x (by simp [hx])

private lemma play_monovariant_drop_four {s t : List ℕ} {len : ℕ} (hplay : Play s t len)
    (hs : ∀ x ∈ s, x ≤ 3) (ht : ¬ ∀ x ∈ t, x ≤ 3) :
    monovariant t + len + 1 ≤ monovariant s := by
  induction hplay with
  | refl => exact absurd hs ht
  | @step s u t len hmove hrest ih =>
    by_cases hu : ∀ x ∈ u, x ≤ 3
    · have hih := ih hu ht
      have hlt := monovariant_lt_of_move hmove
      omega
    · rcases hmove with ⟨kind, p, hstep⟩
      have h2 := monovariant_drop_ge_two_of_creates_four hstep hs hu
      have h1 := play_length_add_monovariant_le hrest
      omega

/-- `maxGameLength 5 = 9`. -/
theorem maxGameLength_five : maxGameLength 5 = 9 := by
  rw [← lgsLength_five]
  refine maxGameLength_eq_lgsLength_of_le ?_
  obtain ⟨hplay, -⟩ := maxGameLength_characterization 5
  have hoz : orderedZeckendorf 5 = [4] :=
    (eq_orderedZeckendorf_of_isChain (by intro x hx; simp at hx; omega) (by decide)
      (by decide)).symm
  rw [hoz] at hplay
  have hdrop := play_monovariant_drop_four hplay
    (fun x hx ↦ by simp only [initialState_def, List.mem_replicate] at hx; omega)
    (fun h ↦ by have := h 4 (by simp); omega)
  have hm5 : monovariant (initialState 5) = 15 := by decide
  have hm4 : monovariant [4] = 5 := by decide
  rw [hm5, hm4] at hdrop
  rw [lgsLength_five]
  omega

/-- Conjecture 1.7 holds unconditionally for all `n ≤ 5` under standard Lean axioms. -/
theorem lgsLength_eq_maxGameLength_of_le_five : ∀ n ≤ 5, lgsLength n = maxGameLength n := by
  intro n hn
  match n with
  | 0 => exact lgsLength_zero.trans maxGameLength_zero.symm
  | 1 => exact lgsLength_one.trans maxGameLength_one.symm
  | 2 => exact lgsLength_two.trans maxGameLength_two.symm
  | 3 => exact lgsLength_three.trans maxGameLength_three.symm
  | 4 => exact lgsLength_four.trans maxGameLength_four.symm
  | 5 => exact lgsLength_five.trans maxGameLength_five.symm
  | k + 6 => omega

/-- Conditional corollary of Conjecture 1.7: assuming `LongestStrategyConjecture`, the LGS play
length satisfies `lgsLength n ≤ n^2 / 2 - (1/32) n log_φ n + o(n log_φ n)`. -/
theorem lgsLength_refined_upper_bound_of_conjecture (h : LongestStrategyConjecture) :
    ∃ err : ℕ → ℝ,
      err =o[Filter.atTop] (fun n ↦ (n : ℝ) * (Real.log n / Real.log Real.goldenRatio)) ∧
      ∀ n : ℕ, (lgsLength n : ℝ) ≤
        (n : ℝ) ^ 2 / 2 - (1 / 32 : ℝ) * (n : ℝ) * (Real.log n / Real.log Real.goldenRatio) +
          err n := by
  have h' : ∀ n, maxGameLength n = lgsLength n := fun n ↦ (h n).symm
  simpa only [h'] using refined_upper_bound_termination

/-! ### Conjecture 3.1: Log-Gaussian Play Length and Asymptotic Parity (`conj:log-gaussian`) -/

/-- Finite set of legal successor states of `s` in `gameDigraph`. -/
noncomputable def gameOutFinset (s : List ℕ) : Finset (List ℕ) :=
  (gameOutFinite s).toFinset

@[simp]
theorem mem_gameOutFinset {s t : List ℕ} : t ∈ gameOutFinset s ↔ Move s t :=
  (gameOutFinite s).mem_toFinset

private def pairMoveKind (a b : ℕ) : Option MoveKind :=
  if 1 ≤ a ∧ b = a + 1 then some .merge
  else if a = 1 ∧ b = 1 then some .mergeOnes
  else if a = b ∧ 2 < a then some .split
  else if a = 2 ∧ b = 2 then some .splitTwos
  else if 1 ≤ b ∧ b < a then some .switch
  else none

private lemma stepAt_decomp {kind : MoveKind} {p : ℕ} {s t : List ℕ} (h : StepAt kind p s t) :
    ∃ pre post a b c r, p = pre.length ∧ s = pre ++ [a, b] ++ post ∧
      t = pre ++ (c :: r) ++ post ∧ a ≠ c ∧ pairMoveKind a b = some kind := by
  cases kind with
  | merge =>
    rcases h with ⟨pre, post, i, hi, rfl, rfl, rfl⟩
    exact ⟨pre, post, i, i + 1, i + 2, [], rfl, rfl, rfl, by omega, by simp [pairMoveKind, hi]⟩
  | mergeOnes =>
    rcases h with ⟨pre, post, rfl, rfl, rfl⟩
    exact ⟨pre, post, 1, 1, 2, [], rfl, rfl, rfl, by decide, by decide⟩
  | split =>
    rcases h with ⟨pre, post, i, hi, rfl, rfl, rfl⟩
    refine ⟨pre, post, i, i, i - 2, [i + 1], rfl, rfl, rfl, by omega, ?_⟩
    unfold pairMoveKind; split_ifs <;> first | rfl | omega
  | splitTwos =>
    rcases h with ⟨pre, post, rfl, rfl, rfl⟩
    exact ⟨pre, post, 2, 2, 1, [3], rfl, rfl, rfl, by decide, by decide⟩
  | switch =>
    rcases h with ⟨pre, post, i, j, hj, hji, rfl, rfl, rfl⟩
    refine ⟨pre, post, i, j, j, [i], rfl, rfl, rfl, by omega, ?_⟩
    unfold pairMoveKind; split_ifs <;> first | rfl | omega

/-- Distinct legal moves `(kind, p)` from a state `s` always produce distinct successor states `t`,
so uniform random selection over `gameOutFinset s` coincides with uniform random selection over
all legal moves available at `s`. -/
theorem stepAt_unique_of_eq {k₁ k₂ : MoveKind} {p₁ p₂ : ℕ} {s t : List ℕ}
    (h₁ : StepAt k₁ p₁ s t) (h₂ : StepAt k₂ p₂ s t) : k₁ = k₂ ∧ p₁ = p₂ := by
  obtain ⟨pre₁, post₁, a₁, b₁, c₁, r₁, rfl, hs₁, ht₁, hne₁, hk₁⟩ := stepAt_decomp h₁
  obtain ⟨pre₂, post₂, a₂, b₂, c₂, r₂, rfl, hs₂, ht₂, hne₂, hk₂⟩ := stepAt_decomp h₂
  have hdiff₁ : s[pre₁.length]? ≠ t[pre₁.length]? := by
    rw [hs₁, ht₁]; simp [List.append_assoc, hne₁]
  have hdiff₂ : s[pre₂.length]? ≠ t[pre₂.length]? := by
    rw [hs₂, ht₂]; simp [List.append_assoc, hne₂]
  have hp : pre₁.length = pre₂.length := by
    rcases lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · exact False.elim (hdiff₁ (by
        rw [hs₂, ht₂, List.append_assoc, List.append_assoc,
          List.getElem?_append_left hlt, List.getElem?_append_left hlt]))
    · exact heq
    · exact False.elim (hdiff₂ (by
        rw [hs₁, ht₁, List.append_assoc, List.append_assoc,
          List.getElem?_append_left hgt, List.getElem?_append_left hgt]))
  have ha : a₁ = a₂ := Option.some.inj <| by
    have := congrArg (·[pre₁.length]?) (hs₁.symm.trans hs₂)
    simpa [List.append_assoc, hp] using this
  have hb : b₁ = b₂ := Option.some.inj <| by
    have := congrArg (·[pre₁.length + 1]?) (hs₁.symm.trans hs₂)
    simpa [List.append_assoc, hp] using this
  subst ha; subst hb
  exact ⟨Option.some.inj (hk₁.symm.trans hk₂), hp⟩

/-- Probability that a uniformly random play starting from state `s` terminates in exactly `k`
moves, defined by well-founded recursion on `gameWF`. -/
noncomputable def randomPlayLengthProbFrom : List ℕ → ℕ → ℝ :=
  gameWF.fix fun s f k ↦ by
    classical
    exact if gameDigraph.IsSink s then (if k = 0 then 1 else 0)
    else if k = 0 then 0
    else ((gameOutFinset s).card : ℝ)⁻¹ *
      ∑ t ∈ (gameOutFinset s).attach, f t.1 (mem_gameOutFinset.mp t.2) (k - 1)

/-- Definitional unfolding of `randomPlayLengthProbFrom`. -/
theorem randomPlayLengthProbFrom_eq (s : List ℕ) (k : ℕ) :
    randomPlayLengthProbFrom s k =
      @ite _ (gameDigraph.IsSink s) (Classical.propDecidable _) (if k = 0 then 1 else 0)
        (if k = 0 then 0
        else ((gameOutFinset s).card : ℝ)⁻¹ *
          ∑ t ∈ gameOutFinset s, randomPlayLengthProbFrom t (k - 1)) := by
  classical
  conv_lhs => rw [randomPlayLengthProbFrom, WellFounded.fix_eq]
  by_cases hs : gameDigraph.IsSink s
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      congr 1
      exact Finset.sum_attach (gameOutFinset s) (fun t ↦ randomPlayLengthProbFrom t (k - 1))

/-- Probability that a uniformly random play from `initialState n` has exact length `k`. -/
noncomputable def randomPlayLengthProb (n k : ℕ) : ℝ :=
  randomPlayLengthProbFrom (initialState n) k

theorem randomPlayLengthProb_def (n k : ℕ) :
    randomPlayLengthProb n k = randomPlayLengthProbFrom (initialState n) k := rfl

/-- `randomPlayLengthProbFrom s k` is always nonnegative. -/
theorem randomPlayLengthProbFrom_nonneg (s : List ℕ) (k : ℕ) :
    0 ≤ randomPlayLengthProbFrom s k := by
  induction s using gameWF.induction generalizing k with
  | h s ih =>
    rw [randomPlayLengthProbFrom_eq]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
    · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      exact Finset.sum_nonneg fun t ht ↦ ih t (mem_gameOutFinset.mp ht) (k - 1)

/-- `randomPlayLengthProb n k` is always nonnegative. -/
theorem randomPlayLengthProb_nonneg (n k : ℕ) : 0 ≤ randomPlayLengthProb n k :=
  randomPlayLengthProbFrom_nonneg (initialState n) k

/-- If no legal play of length `k` starts at `s`, then `randomPlayLengthProbFrom s k = 0`. -/
theorem randomPlayLengthProbFrom_eq_zero_of_not_play {s : List ℕ} {k : ℕ}
    (h : ∀ t, ¬ Play s t k) : randomPlayLengthProbFrom s k = 0 := by
  induction s using gameWF.induction generalizing k with
  | h s ih =>
    rw [randomPlayLengthProbFrom_eq]
    by_cases hs : gameDigraph.IsSink s
    · by_cases hk : k = 0
      · subst hk; exact absurd (Play.refl s) (h s)
      · simp [hs, hk]
    · by_cases hk : k = 0
      · simp [hs, hk]
      · simp only [hs, hk, ↓reduceIte]
        have hzero : ∀ t ∈ gameOutFinset s, randomPlayLengthProbFrom t (k - 1) = 0 := by
          intro t ht
          have hmove : Move s t := mem_gameOutFinset.mp ht
          refine ih t hmove fun u hu ↦ h u ?_
          have hstep := Play.step hmove hu
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] at hstep
        rw [Finset.sum_eq_zero hzero, mul_zero]

/-- `randomPlayLengthProbFrom s k` vanishes whenever `k > monovariant s`. -/
theorem randomPlayLengthProbFrom_eq_zero_of_gt {s : List ℕ} {k : ℕ}
    (hk : monovariant s < k) : randomPlayLengthProbFrom s k = 0 :=
  randomPlayLengthProbFrom_eq_zero_of_not_play fun _ hplay ↦ by
    have := play_length_add_monovariant_le hplay; omega

/-- From every state `s`, the play-length probabilities sum to `1` over `0 ≤ k ≤ monovariant s`. -/
theorem sum_randomPlayLengthProbFrom_eq_one (s : List ℕ) :
    ∑ k ∈ Finset.range (monovariant s + 1), randomPlayLengthProbFrom s k = 1 := by
  induction s using gameWF.induction with
  | h s ih =>
    rw [Finset.sum_range_succ']
    by_cases hs : gameDigraph.IsSink s
    · have h0 : randomPlayLengthProbFrom s 0 = 1 := by
        rw [randomPlayLengthProbFrom_eq]; simp [hs]
      have hsucc : ∀ k ∈ Finset.range (monovariant s),
          randomPlayLengthProbFrom s (k + 1) = 0 := fun k _ ↦ by
        rw [randomPlayLengthProbFrom_eq]; simp [hs]
      rw [Finset.sum_eq_zero hsucc, zero_add, h0]
    · have h0 : randomPlayLengthProbFrom s 0 = 0 := by
        rw [randomPlayLengthProbFrom_eq]; simp [hs]
      have hne : (gameOutFinset s).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hs fun t hmove ↦ by
          have := mem_gameOutFinset.mpr hmove; simp [hempty] at this
      have hcard_ne : ((gameOutFinset s).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      rw [h0, add_zero]
      have hterm : ∀ k ∈ Finset.range (monovariant s),
          randomPlayLengthProbFrom s (k + 1) =
            ((gameOutFinset s).card : ℝ)⁻¹ *
              ∑ t ∈ gameOutFinset s, randomPlayLengthProbFrom t k := fun k _ ↦ by
        rw [randomPlayLengthProbFrom_eq]; simp [hs]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ t ∈ gameOutFinset s,
          ∑ k ∈ Finset.range (monovariant s), randomPlayLengthProbFrom t k = 1 := by
        intro t ht
        have hmove : Move s t := mem_gameOutFinset.mp ht
        have hlt : monovariant t < monovariant s := monovariant_lt_of_move hmove
        have hsub : Finset.range (monovariant t + 1) ⊆ Finset.range (monovariant s) :=
          Finset.range_mono (by omega)
        have hzero : ∀ k ∈ Finset.range (monovariant s),
            k ∉ Finset.range (monovariant t + 1) → randomPlayLengthProbFrom t k = 0 := by
          intro k _ hnot
          rw [Finset.mem_range] at hnot
          exact randomPlayLengthProbFrom_eq_zero_of_gt (by omega)
        rw [← Finset.sum_subset hsub hzero, ih t hmove]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hcard_ne]

/-- For every `n ≥ 2`, `initialState n` is non-terminal, so `randomPlayLengthProb n 0 = 0`. -/
theorem randomPlayLengthProb_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    randomPlayLengthProb n 0 = 0 := by
  rw [randomPlayLengthProb_def, randomPlayLengthProbFrom_eq]
  have hns : ¬ gameDigraph.IsSink (initialState n) := by
    intro hsink
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hrep : initialState (m + 2) = [] ++ [1, 1] ++ List.replicate m 1 := by
      simp [initialState_def, List.replicate_succ]
    exact hsink ([2] ++ List.replicate m 1)
      ⟨.mergeOnes, 0, [], List.replicate m 1, rfl, hrep, rfl⟩
  simp [hns]

/-- `randomPlayLengthProb n k` vanishes whenever `k > n * (n - 1) / 2`. -/
theorem randomPlayLengthProb_eq_zero_of_gt_upper {n k : ℕ} (hk : n * (n - 1) / 2 < k) :
    randomPlayLengthProb n k = 0 :=
  randomPlayLengthProbFrom_eq_zero_of_not_play fun _ hplay ↦ by
    have := play_length_le_upper hplay; omega

/-- For every `n ≥ 2`, the finite sum in `LogGaussianConjecture` over
`Finset.Icc 1 (n * (n - 1) / 2)` is a normalized probability distribution summing to `1`. -/
theorem sum_randomPlayLengthProb_Icc_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (n * (n - 1) / 2), randomPlayLengthProb n k = 1 := by
  have hsub : Finset.Icc (1 : ℕ) (n * (n - 1) / 2) ⊆
      Finset.range (monovariant (initialState n) + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range, monovariant_initialState]
    have hle : n * (n - 1) / 2 ≤ n * (n + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left n (by omega))
    omega
  have hzero : ∀ k ∈ Finset.range (monovariant (initialState n) + 1),
      k ∉ Finset.Icc (1 : ℕ) (n * (n - 1) / 2) → randomPlayLengthProb n k = 0 := by
    intro k _ hnot
    rw [Finset.mem_Icc] at hnot
    by_cases hk0 : k = 0
    · subst hk0; exact randomPlayLengthProb_zero_of_two_le hn
    · exact randomPlayLengthProb_eq_zero_of_gt_upper (by omega)
  exact (Finset.sum_subset hsub hzero).trans
    (sum_randomPlayLengthProbFrom_eq_one (initialState n))

/-- Probability that the player to move wins from state `s` under uniformly random legal moves,
defined by well-founded recursion on `gameWF`. -/
noncomputable def randomPlayer1WinProbFrom : List ℕ → ℝ :=
  gameWF.fix fun s f ↦ by
    classical
    exact if gameDigraph.IsSink s then 0
    else ((gameOutFinset s).card : ℝ)⁻¹ *
      ∑ t ∈ (gameOutFinset s).attach, (1 - f t.1 (mem_gameOutFinset.mp t.2))

/-- Definitional unfolding of `randomPlayer1WinProbFrom`. -/
theorem randomPlayer1WinProbFrom_eq (s : List ℕ) :
    randomPlayer1WinProbFrom s =
      @ite _ (gameDigraph.IsSink s) (Classical.propDecidable _) 0
        (((gameOutFinset s).card : ℝ)⁻¹ *
          ∑ t ∈ gameOutFinset s, (1 - randomPlayer1WinProbFrom t)) := by
  classical
  conv_lhs => rw [randomPlayer1WinProbFrom, WellFounded.fix_eq]
  by_cases hs : gameDigraph.IsSink s
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    congr 1
    exact Finset.sum_attach (gameOutFinset s) (fun t ↦ 1 - randomPlayer1WinProbFrom t)

/-- Probability that Player 1 wins from `initialState n` when both players select uniformly among
legal moves. -/
noncomputable def randomPlayer1WinProb (n : ℕ) : ℝ :=
  randomPlayer1WinProbFrom (initialState n)

theorem randomPlayer1WinProb_def (n : ℕ) :
    randomPlayer1WinProb n = randomPlayer1WinProbFrom (initialState n) := rfl

/-- `randomPlayer1WinProbFrom s` lies in `[0, 1]` for every state `s`. -/
theorem randomPlayer1WinProbFrom_bounds (s : List ℕ) :
    0 ≤ randomPlayer1WinProbFrom s ∧ randomPlayer1WinProbFrom s ≤ 1 := by
  induction s using gameWF.induction with
  | h s ih =>
    rw [randomPlayer1WinProbFrom_eq]
    by_cases hs : gameDigraph.IsSink s
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      have hne : (gameOutFinset s).Nonempty := by
        have hex : ∃ t, Move s t := by
          by_contra hnone
          push Not at hnone
          exact hs hnone
        obtain ⟨t, ht⟩ := hex
        exact ⟨t, mem_gameOutFinset.mpr ht⟩
      have hcard_pos : (0 : ℝ) < (gameOutFinset s).card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      refine ⟨mul_nonneg (inv_nonneg.mpr hcard_pos.le) ?_, ?_⟩
      · refine Finset.sum_nonneg fun t ht ↦ ?_
        have htb := (ih t (mem_gameOutFinset.mp ht)).2
        linarith
      · have hsum_le : ∑ t ∈ gameOutFinset s, (1 - randomPlayer1WinProbFrom t) ≤
            ((gameOutFinset s).card : ℝ) := by
          calc
            ∑ t ∈ gameOutFinset s, (1 - randomPlayer1WinProbFrom t) ≤
                ∑ _t ∈ gameOutFinset s, (1 : ℝ) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have htb := (ih t (mem_gameOutFinset.mp ht)).1
              linarith
            _ = ((gameOutFinset s).card : ℝ) := by simp
        calc
          ((gameOutFinset s).card : ℝ)⁻¹ *
              ∑ t ∈ gameOutFinset s, (1 - randomPlayer1WinProbFrom t) ≤
              ((gameOutFinset s).card : ℝ)⁻¹ * ((gameOutFinset s).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
          _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

/-- `randomPlayer1WinProb n` lies in `[0, 1]`. -/
theorem randomPlayer1WinProb_nonneg (n : ℕ) : 0 ≤ randomPlayer1WinProb n :=
  (randomPlayer1WinProbFrom_bounds (initialState n)).1

/-- `randomPlayer1WinProb n ≤ 1`. -/
theorem randomPlayer1WinProb_le_one (n : ℕ) : randomPlayer1WinProb n ≤ 1 :=
  (randomPlayer1WinProbFrom_bounds (initialState n)).2

private def adjOptions (a b : ℕ) : List (List ℕ) :=
  (if 1 ≤ a ∧ b = a + 1 then [[a + 2]] else []) ++
  (if a = 1 ∧ b = 1 then [[2]] else []) ++
  (if a = b ∧ 2 < a then [[a - 2, a + 1]] else []) ++
  (if a = 2 ∧ b = 2 then [[1, 3]] else []) ++
  (if 1 ≤ b ∧ b < a then [[b, a]] else [])

private def moveListAt (s : List ℕ) (p : ℕ) : List (List ℕ) :=
  if _ : p + 1 < s.length then
    (adjOptions s[p] s[p + 1]).map fun rep ↦ s.take p ++ rep ++ s.drop (p + 2)
  else []

private def moveList (s : List ℕ) : List (List ℕ) :=
  (List.range s.length).flatMap (moveListAt s)

private lemma split_pair_at_idx {s : List ℕ} {p : ℕ} (hp : p + 1 < s.length) :
    s = s.take p ++ [s[p], s[p + 1]] ++ s.drop (p + 2) := by
  have h1 : s.take (p + 2) = s.take p ++ [s[p], s[p + 1]] := by
    rw [show p + 2 = (p + 1) + 1 by rfl, List.take_succ_eq_append_getElem hp,
      List.take_succ_eq_append_getElem (by omega : p < s.length), List.append_assoc]
    rfl
  rw [List.append_assoc, ← List.append_assoc (s.take p) [s[p], s[p + 1]], ← h1,
    List.take_append_drop]

private lemma mem_adjOptions_iff {a b : ℕ} {rep : List ℕ} :
    rep ∈ adjOptions a b ↔
      (1 ≤ a ∧ b = a + 1 ∧ rep = [a + 2]) ∨
      (a = 1 ∧ b = 1 ∧ rep = [2]) ∨
      (a = b ∧ 2 < a ∧ rep = [a - 2, a + 1]) ∨
      (a = 2 ∧ b = 2 ∧ rep = [1, 3]) ∨
      (1 ≤ b ∧ b < a ∧ rep = [b, a]) := by
  simp only [adjOptions, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, and_assoc,
    or_assoc]

private lemma mem_moveList_iff {s t : List ℕ} : t ∈ moveList s ↔ Move s t := by
  constructor
  · intro h
    simp only [moveList, List.mem_flatMap, List.mem_range] at h
    rcases h with ⟨p, _, ht⟩
    unfold moveListAt at ht
    split_ifs at ht with hp
    · rw [List.mem_map] at ht
      rcases ht with ⟨rep, hrep, rfl⟩
      have hs := split_pair_at_idx hp
      have hplen : p = (s.take p).length := by simp; omega
      rcases mem_adjOptions_iff.mp hrep with
        ⟨ha, hb, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨hab, ha, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨hb, hba, rfl⟩
      · refine ⟨.merge, p, s.take p, s.drop (p + 2), s[p], ha, hplen, ?_, rfl⟩
        rw [← hb]; exact hs
      · refine ⟨.mergeOnes, p, s.take p, s.drop (p + 2), hplen, ?_, rfl⟩
        rw [ha, hb] at hs; exact hs
      · refine ⟨.split, p, s.take p, s.drop (p + 2), s[p], ha, hplen, ?_, rfl⟩
        conv_lhs => rw [hs, ← hab]
      · refine ⟨.splitTwos, p, s.take p, s.drop (p + 2), hplen, ?_, rfl⟩
        rw [ha, hb] at hs; exact hs
      · refine ⟨.switch, p, s.take p, s.drop (p + 2), s[p], s[p + 1], hb, hba, hplen, hs, rfl⟩
    · simp at ht
  · rintro ⟨kind, p, hstep⟩
    have hp_and_mem : ∃ pre post a b rep, p = pre.length ∧
        s = pre ++ [a, b] ++ post ∧ t = pre ++ rep ++ post ∧ rep ∈ adjOptions a b := by
      cases kind with
      | merge =>
        rcases hstep with ⟨pre, post, i, hi, hp, hs, ht⟩
        exact ⟨pre, post, i, i + 1, [i + 2], hp, hs, ht,
          mem_adjOptions_iff.mpr (.inl ⟨hi, rfl, rfl⟩)⟩
      | mergeOnes =>
        rcases hstep with ⟨pre, post, hp, hs, ht⟩
        exact ⟨pre, post, 1, 1, [2], hp, hs, ht,
          mem_adjOptions_iff.mpr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
      | split =>
        rcases hstep with ⟨pre, post, i, hi, hp, hs, ht⟩
        exact ⟨pre, post, i, i, [i - 2, i + 1], hp, hs, ht,
          mem_adjOptions_iff.mpr (.inr (.inr (.inl ⟨rfl, hi, rfl⟩)))⟩
      | splitTwos =>
        rcases hstep with ⟨pre, post, hp, hs, ht⟩
        exact ⟨pre, post, 2, 2, [1, 3], hp, hs, ht,
          mem_adjOptions_iff.mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))⟩
      | switch =>
        rcases hstep with ⟨pre, post, i, j, hj, hji, hp, hs, ht⟩
        exact ⟨pre, post, i, j, [j, i], hp, hs, ht,
          mem_adjOptions_iff.mpr (.inr (.inr (.inr (.inr ⟨hj, hji, rfl⟩))))⟩
    rcases hp_and_mem with ⟨pre, post, a, b, rep, rfl, rfl, rfl, hrep⟩
    simp only [moveList, List.mem_flatMap, List.mem_range]
    refine ⟨pre.length, by simp, ?_⟩
    have hp : pre.length + 1 < (pre ++ [a, b] ++ post).length := by simp
    unfold moveListAt
    rw [dite_eq_left hp, List.mem_map]
    have ha : (pre ++ [a, b] ++ post)[pre.length] = a := by simp [List.append_assoc]
    have hb : (pre ++ [a, b] ++ post)[pre.length + 1] = b := by simp [List.append_assoc]
    refine ⟨rep, ?_, ?_⟩
    · rwa [ha, hb]
    · simp [List.append_assoc, List.take_left']

private lemma isSink_iff_moveList_eq_nil {s : List ℕ} :
    gameDigraph.IsSink s ↔ moveList s = [] := by
  rw [Digraph.isSink_iff_outNeighborSet_eq_empty, Set.eq_empty_iff_forall_notMem,
    List.eq_nil_iff_forall_not_mem]
  simp only [Digraph.mem_outNeighborSet_iff, gameDigraph_adj, ← mem_moveList_iff]

/-- At `n = 1`, the initial state `[1]` is terminal, so Player 1 wins with probability `0`. -/
theorem randomPlayer1WinProb_one : randomPlayer1WinProb 1 = 0 := by
  rw [randomPlayer1WinProb_def, randomPlayer1WinProbFrom_eq]
  have hs : gameDigraph.IsSink (initialState 1) :=
    isSink_iff_moveList_eq_nil.mpr (by decide)
  simp [hs]

/-- At `n = 2`, the unique legal move from `[1, 1]` leads to the terminal state `[2]`, so
Player 1 wins with probability `1`. -/
theorem randomPlayer1WinProb_two : randomPlayer1WinProb 2 = 1 := by
  rw [randomPlayer1WinProb_def, randomPlayer1WinProbFrom_eq]
  have hns : ¬ gameDigraph.IsSink (initialState 2) := by
    rw [isSink_iff_moveList_eq_nil]; decide
  have hml2 : moveList (initialState 2) = [[2]] := by decide
  have hout : gameOutFinset (initialState 2) = {[2]} := by
    ext t
    simp only [mem_gameOutFinset, ← mem_moveList_iff, hml2, List.mem_singleton,
      Finset.mem_singleton]
  have hsink2 : gameDigraph.IsSink [2] := isSink_iff_moveList_eq_nil.mpr (by decide)
  have hp2 : randomPlayer1WinProbFrom [2] = 0 := by
    rw [randomPlayer1WinProbFrom_eq]; simp [hsink2]
  simp [hns, hout, hp2]

/-- **Conjecture 3.1 (`conj:log-gaussian`, `finilized.tex` lines 513-515)**: Under uniformly random
legal moves, the logarithm of the game length converges in distribution as `n → ∞` to a standard
normal distribution after centering and scaling, and Player 1's win probability converges to
`1 / 2`. -/
def LogGaussianConjecture : Prop :=
  ∃ μ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
    (∀ x : ℝ, Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.Icc (1 : ℕ) (n * (n - 1) / 2),
        if Real.log (k : ℝ) ≤ μ n + σ n * x then randomPlayLengthProb n k else 0)
      Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)))) ∧
    Filter.Tendsto randomPlayer1WinProb Filter.atTop (nhds (1 / 2))

/-- Definitional characterization of `LogGaussianConjecture`. -/
theorem logGaussianConjecture_iff :
    LogGaussianConjecture ↔
      ∃ μ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
        (∀ x : ℝ, Filter.Tendsto
          (fun n ↦ ∑ k ∈ Finset.Icc (1 : ℕ) (n * (n - 1) / 2),
            if Real.log (k : ℝ) ≤ μ n + σ n * x then randomPlayLengthProb n k else 0)
          Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)))) ∧
        Filter.Tendsto randomPlayer1WinProb Filter.atTop (nhds (1 / 2)) :=
  Iff.rfl

/-! ### Section 4: Small-`n` P/N-Position Winning Strategy Verifications -/

private lemma isPPosition_of_moveList {s : List ℕ}
    (h : ∀ t ∈ moveList s, ¬ gameDigraph.IsPPosition gameWF t) :
    gameDigraph.IsPPosition gameWF s := by
  rw [Digraph.isPPosition_iff]
  intro t hst
  exact h t (mem_moveList_iff.mpr hst)

private lemma isNPosition_of_mem_moveList {s t : List ℕ} (ht : t ∈ moveList s)
    (hp : gameDigraph.IsPPosition gameWF t) :
    gameDigraph.IsNPosition gameWF s :=
  Digraph.isNPosition_iff.mpr ⟨t, mem_moveList_iff.mp ht, hp⟩

/-- At `n = 1`, `initialState 1 = [1]` is a P-position (Player 2 wins). -/
theorem isPPosition_initialState_one : gameDigraph.IsPPosition gameWF (initialState 1) := by
  refine isPPosition_of_moveList ?_
  have hml : moveList (initialState 1) = [] := by decide
  simp [hml]

/-- At `n = 2`, `initialState 2 = [1, 1]` is an N-position (Player 1 wins via `[1, 1] → [2]`). -/
theorem isNPosition_initialState_two : gameDigraph.IsNPosition gameWF (initialState 2) := by
  refine isNPosition_of_mem_moveList (t := [2]) (by decide) ?_
  refine isPPosition_of_moveList ?_
  have hml : moveList [2] = [] := by decide
  simp [hml]

/-- At `n = 3`, `initialState 3 = [1, 1, 1]` is an N-position (Player 1 wins via
`[1, 1, 1] → [2, 1]`). -/
theorem isNPosition_initialState_three : gameDigraph.IsNPosition gameWF (initialState 3) := by
  have hp3 : gameDigraph.IsPPosition gameWF [3] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [3] = [] := by decide
    simp [hml]
  have hn12 : gameDigraph.IsNPosition gameWF [1, 2] :=
    isNPosition_of_mem_moveList (t := [3]) (by decide) hp3
  have hp21 : gameDigraph.IsPPosition gameWF [2, 1] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [2, 1] = [[1, 2]] := by decide
    simp only [hml, List.mem_singleton, forall_eq]
    exact Digraph.isNPosition_iff_not_isPPosition.mp hn12
  exact isNPosition_of_mem_moveList (t := [2, 1]) (by decide) hp21

/-- At `n = 4`, `initialState 4 = [1, 1, 1, 1]` is an N-position (Player 1 wins via
`[1, 1, 1, 1] → [1, 2, 1]`). -/
theorem isNPosition_initialState_four : gameDigraph.IsNPosition gameWF (initialState 4) := by
  have hp13 : gameDigraph.IsPPosition gameWF [1, 3] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [1, 3] = [] := by decide
    simp [hml]
  have hn112 : gameDigraph.IsNPosition gameWF [1, 1, 2] :=
    isNPosition_of_mem_moveList (t := [1, 3]) (by decide) hp13
  have hn31 : gameDigraph.IsNPosition gameWF [3, 1] :=
    isNPosition_of_mem_moveList (t := [1, 3]) (by decide) hp13
  have hp121 : gameDigraph.IsPPosition gameWF [1, 2, 1] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [1, 2, 1] = [[3, 1], [1, 1, 2]] := by decide
    simp only [hml, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact Digraph.isNPosition_iff_not_isPPosition.mp hn31
    · exact Digraph.isNPosition_iff_not_isPPosition.mp hn112
  exact isNPosition_of_mem_moveList (t := [1, 2, 1]) (by decide) hp121

/-- At `n = 5`, `initialState 5 = [1, 1, 1, 1, 1]` is an N-position (Player 1 wins via
`[1, 1, 1, 1, 1] → [1, 1, 2, 1]`). -/
theorem isNPosition_initialState_five : gameDigraph.IsNPosition gameWF (initialState 5) := by
  have hp4 : gameDigraph.IsPPosition gameWF [4] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [4] = [] := by decide
    simp [hml]
  have hn23 : gameDigraph.IsNPosition gameWF [2, 3] :=
    isNPosition_of_mem_moveList (t := [4]) (by decide) hp4
  have hp113 : gameDigraph.IsPPosition gameWF [1, 1, 3] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [1, 1, 3] = [[2, 3]] := by decide
    simp only [hml, List.mem_singleton, forall_eq]
    exact Digraph.isNPosition_iff_not_isPPosition.mp hn23
  have hn122 : gameDigraph.IsNPosition gameWF [1, 2, 2] :=
    isNPosition_of_mem_moveList (t := [1, 1, 3]) (by decide) hp113
  have hp212 : gameDigraph.IsPPosition gameWF [2, 1, 2] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [2, 1, 2] = [[1, 2, 2], [2, 3]] := by decide
    simp only [hml, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact Digraph.isNPosition_iff_not_isPPosition.mp hn122
    · exact Digraph.isNPosition_iff_not_isPPosition.mp hn23
  have hn1112 : gameDigraph.IsNPosition gameWF [1, 1, 1, 2] :=
    isNPosition_of_mem_moveList (t := [1, 1, 3]) (by decide) hp113
  have hn131 : gameDigraph.IsNPosition gameWF [1, 3, 1] :=
    isNPosition_of_mem_moveList (t := [1, 1, 3]) (by decide) hp113
  have hn221 : gameDigraph.IsNPosition gameWF [2, 2, 1] :=
    isNPosition_of_mem_moveList (t := [2, 1, 2]) (by decide) hp212
  have hp1121 : gameDigraph.IsPPosition gameWF [1, 1, 2, 1] := by
    refine isPPosition_of_moveList ?_
    have hml : moveList [1, 1, 2, 1] = [[2, 2, 1], [1, 3, 1], [1, 1, 1, 2]] := by decide
    simp only [hml, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl)
    · exact Digraph.isNPosition_iff_not_isPPosition.mp hn221
    · exact Digraph.isNPosition_iff_not_isPPosition.mp hn131
    · exact Digraph.isNPosition_iff_not_isPPosition.mp hn1112
  exact isNPosition_of_mem_moveList (t := [1, 1, 2, 1]) (by decide) hp1121

/-! ### Compiled-Source Discrepancy Counterexample Witnesses -/

private lemma not_mergeOnes_of_forall_two_le {s : List ℕ} (h : ∀ x ∈ s, 2 ≤ x) :
    ¬ ∃ p t, StepAt .mergeOnes p s t := by
  rintro ⟨p, t, pre, post, -, rfl, -⟩
  have h1 := h 1 (by simp)
  omega

/-- **Errata witness 1 (`finilized.tex` lines 229-255, 349)**: Along the LGS play from
`initialState 10`, the normalized state `[2, 3, 4]` (with only one copy of `F_2`) transitions in
one macro-step to `[4, 4]`, taking higher-index terms from `.noRepetitions` to `.stateTwo`, which
is absent from Figure 1 (`Fig1Adj`). -/
theorem errata_fig1_noRepetitions_to_stateTwo :
    (∃ len, LGSPlay (initialState 10) [2, 3, 4] len) ∧
    LGSMacroStep [2, 3, 4] [4, 4] ∧
    HasHigherRepetition (higherTerms [2, 3, 4]) .noRepetitions ∧
    HasHigherRepetition (higherTerms [4, 4]) .stateTwo ∧
    ¬ Fig1Adj .noRepetitions .stateTwo := by
  have hnorm234 : IsNormalizedLGSState [2, 3, 4] :=
    ⟨by intro x hx; simp at hx; omega, by decide,
      not_mergeOnes_of_forall_two_le (by intro x hx; simp at hx; omega)⟩
  have hnorm44 : IsNormalizedLGSState [4, 4] :=
    ⟨by intro x hx; simp at hx; omega, by decide,
      not_mergeOnes_of_forall_two_le (by intro x hx; simp at hx; omega)⟩
  refine ⟨⟨37, lgsPlay_of_lgsIter (by decide)⟩, ?_, ?_, ?_, not_false⟩
  · exact ⟨hnorm234, [4, 4], 0,
      lgsStepFun_some (by decide : lgsStepFun [2, 3, 4] = some [4, 4]),
      NormStep.done hnorm44⟩
  · exact ⟨by intro x hx; simp [higherTerms_def] at hx; omega, by decide⟩
  · exact ⟨[], rfl, by decide, by intro x hx; simp at hx⟩

/-- **Errata witness 2 (`finilized.tex` lines 229-255, 349)**: Along the LGS play from
`initialState 16`, the normalized state `[3, 4, 5]` (with zero copies of `F_2`) transitions in one
macro-step to `[5, 5]`, taking higher-index terms from `.noRepetitions` to `.stateThree`, which is
also absent from Figure 1 (`Fig1Adj`). -/
theorem errata_fig1_noRepetitions_to_stateThree :
    (∃ len, LGSPlay (initialState 16) [3, 4, 5] len) ∧
    LGSMacroStep [3, 4, 5] [5, 5] ∧
    HasHigherRepetition (higherTerms [3, 4, 5]) .noRepetitions ∧
    HasHigherRepetition (higherTerms [5, 5]) .stateThree ∧
    ¬ Fig1Adj .noRepetitions .stateThree := by
  have hnorm345 : IsNormalizedLGSState [3, 4, 5] :=
    ⟨by intro x hx; simp at hx; omega, by decide,
      not_mergeOnes_of_forall_two_le (by intro x hx; simp at hx; omega)⟩
  have hnorm55 : IsNormalizedLGSState [5, 5] :=
    ⟨by intro x hx; simp at hx; omega, by decide,
      not_mergeOnes_of_forall_two_le (by intro x hx; simp at hx; omega)⟩
  refine ⟨⟨104, lgsPlay_of_lgsIter (by decide)⟩, ?_, ?_, ?_, not_false⟩
  · exact ⟨hnorm345, [5, 5], 0,
      lgsStepFun_some (by decide : lgsStepFun [3, 4, 5] = some [5, 5]),
      NormStep.done hnorm55⟩
  · exact ⟨by intro x hx; simp [higherTerms_def] at hx; omega, by decide⟩
  · exact ⟨[], 5, [], le_rfl, by decide, by intro x hx; simp at hx, rfl, by decide,
      by intro x hx; simp at hx⟩

/-- **Errata witness 3 (`finilized.tex` line 369)**: In Phase 1 of the LGS lower-bound analysis,
the odd and even move counts and terminal `F_1` counts are swapped in prose: for even `n = 4`,
Phase 1 takes `4 = 4 ^ 2 / 4` steps to `[2, 2]` (no `F_1`), whereas for odd `n = 5`, Phase 1
takes `6 = (5 ^ 2 - 1) / 4` steps to `[1, 2, 2]` (one `F_1`). -/
theorem errata_phase1_parity_swap :
    LGSPlay (initialState 4) [2, 2] (4 ^ 2 / 4) ∧
    [2, 2].count 1 = 0 ∧
    LGSPlay (initialState 5) [1, 2, 2] ((5 ^ 2 - 1) / 4) ∧
    [1, 2, 2].count 1 = 1 :=
  ⟨lgsPlay_of_lgsIter (by decide), rfl, lgsPlay_of_lgsIter (by decide), rfl⟩

/-- **Non-vacuity witness for Lemma 1.9 / Figure 1 (`fig1Adj_of_lgsMacroStep_of_two_le_count`)**:
for `n = 7`, the Long Game Strategy reaches the normalized state `[2, 2, 3]` (which satisfies
`2 ≤ [2, 2, 3].count 2`), transitions in one `LGSMacroStep` to `[1, 3, 3]`, and takes higher-index
terms from `.noRepetitions` to `.stateOne` along `Fig1Adj .noRepetitions .stateOne`. -/
theorem fig1Adj_macroStep_witness :
    LGSPlay (initialState 7) [2, 2, 3] 15 ∧
    2 ≤ [2, 2, 3].count 2 ∧
    LGSMacroStep [2, 2, 3] [1, 3, 3] ∧
    HasHigherRepetition (higherTerms [2, 2, 3]) .noRepetitions ∧
    HasHigherRepetition (higherTerms [1, 3, 3]) .stateOne ∧
    Fig1Adj .noRepetitions .stateOne := by
  have hnorm223 : IsNormalizedLGSState [2, 2, 3] :=
    ⟨by intro x hx; simp at hx; omega, by decide,
      not_mergeOnes_of_forall_two_le (by intro x hx; simp at hx; omega)⟩
  have hnorm133 : IsNormalizedLGSState [1, 3, 3] := by
    refine ⟨by intro x hx; simp at hx; omega, by decide, ?_⟩
    rintro ⟨p, t, pre, post, -, hpre, -⟩
    rcases pre with _ | ⟨a, _ | ⟨b, _ | ⟨c, pre'⟩⟩⟩ <;> simp at hpre
  refine ⟨lgsPlay_of_lgsIter (by decide), by decide, ?_, ?_, ?_, trivial⟩
  · exact ⟨hnorm223, [1, 3, 3], 0,
      lgsStepFun_some (by decide : lgsStepFun [2, 2, 3] = some [1, 3, 3]),
      NormStep.done hnorm133⟩
  · exact ⟨by intro x hx; simp [higherTerms_def] at hx; omega, by decide⟩
  · exact ⟨[], rfl, by decide, by intro x hx; simp at hx⟩

end Papers.arxiv_2508_20222

