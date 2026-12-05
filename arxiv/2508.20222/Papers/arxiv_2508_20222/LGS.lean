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
# The Long Game Strategy (LGS) for the Ordered Zeckendorf Game

This module formalizes the Long Game Strategy (LGS), its computable deterministic stepper,
Priority-1 switch confluence, and well-definedness of the LGS play length for `arXiv:2508.20222`
(Section 1.2).

## Main declarations

- `Papers.arxiv_2508_20222.IsSplitAt`, `HasSwitch`, `HasMergeOnes`, `HasSplit`, `HasMerge`,
  `IsLGSStep`: the four-tier priority move relation defining the Long Game Strategy.
- `Papers.arxiv_2508_20222.LGSPlay`, `IsMaximalLGSPlay`, `isLGSStep_move`, `lgsPlay_play`:
  LGS play sequences and embedding into legal game plays.
- `Papers.arxiv_2508_20222.lgsNext`, `lgsNext_some_implies_isLGSStep`,
  `isLGSStep_unique_of_not_hasSwitch`: computable deterministic stepper and determinism away
  from Priority-1 switches.
- `Papers.arxiv_2508_20222.invCount`, `sortState`, `SwitchChain`,
  `switchChain_maximal_eq_sortState`, `lgsLengthFrom`, `lgsLength`,
  `length_eq_lgsLength_of_isMaximalLGSPlay`, `lgsLength_le_maxGameLength`: inversion count,
  Priority-1 switch confluence, invariance of total LGS play length across all switch orderings,
  and comparison with `maxGameLength`.

## Source correspondence

- `finilized.tex` (up to `\end{document}` at line 602):
  - Definition (`\label{def:long-strat}`, lines 191-200): `IsSplitAt`, `HasSwitch`,
    `HasMergeOnes`, `HasSplit`, `HasMerge`, `IsLGSStep`, `LGSPlay`, `IsMaximalLGSPlay`,
    `lgsNext`, `lgsLength`, `length_eq_lgsLength_of_isMaximalLGSPlay`.

## Formalization Notes

None for the definitions and theorems in this module.
-/

namespace Papers.arxiv_2508_20222

open Nat List

@[expose] public section

/-! ### StepAt helpers and LGS priority definitions -/

private lemma stepAt_merge_iff {p : ℕ} {s t : List ℕ} :
    StepAt .merge p s t ↔ ∃ pre post i, 1 ≤ i ∧ p = pre.length ∧
      s = pre ++ [i, i + 1] ++ post ∧ t = pre ++ [i + 2] ++ post :=
  Iff.rfl

private lemma stepAt_mergeOnes_iff {p : ℕ} {s t : List ℕ} :
    StepAt .mergeOnes p s t ↔ ∃ pre post, p = pre.length ∧
      s = pre ++ [1, 1] ++ post ∧ t = pre ++ [2] ++ post :=
  Iff.rfl

private lemma stepAt_split_iff {p : ℕ} {s t : List ℕ} :
    StepAt .split p s t ↔ ∃ pre post i, 2 < i ∧ p = pre.length ∧
      s = pre ++ [i, i] ++ post ∧ t = pre ++ [i - 2, i + 1] ++ post :=
  Iff.rfl

private lemma stepAt_splitTwos_iff {p : ℕ} {s t : List ℕ} :
    StepAt .splitTwos p s t ↔ ∃ pre post, p = pre.length ∧
      s = pre ++ [2, 2] ++ post ∧ t = pre ++ [1, 3] ++ post :=
  Iff.rfl

private lemma stepAt_switch_iff {p : ℕ} {s t : List ℕ} :
    StepAt .switch p s t ↔ ∃ pre post i j, 1 ≤ j ∧ j < i ∧ p = pre.length ∧
      s = pre ++ [i, j] ++ post ∧ t = pre ++ [j, i] ++ post :=
  Iff.rfl

/-- Combined split step at `0`-based index `p`, covering both `split` (`i > 2`) and
`splitTwos` (`i = 2`). -/
def IsSplitAt (p : ℕ) (s t : List ℕ) : Prop :=
  StepAt .split p s t ∨ StepAt .splitTwos p s t

theorem isSplitAt_def (p : ℕ) (s t : List ℕ) :
    IsSplitAt p s t = (StepAt .split p s t ∨ StepAt .splitTwos p s t) := rfl

@[simp, grind =]
theorem isSplitAt_iff {p : ℕ} {s t : List ℕ} :
    IsSplitAt p s t ↔ StepAt .split p s t ∨ StepAt .splitTwos p s t := Iff.rfl

/-- Whether state `s` admits at least one legal `switch` move. -/
def HasSwitch (s : List ℕ) : Prop :=
  ∃ p t, StepAt .switch p s t

/-- Whether state `s` admits at least one legal `mergeOnes` move. -/
def HasMergeOnes (s : List ℕ) : Prop :=
  ∃ p t, StepAt .mergeOnes p s t

/-- Whether state `s` admits at least one legal `split` or `splitTwos` move. -/
def HasSplit (s : List ℕ) : Prop :=
  ∃ p t, IsSplitAt p s t

/-- Whether state `s` admits at least one legal `merge` move. -/
def HasMerge (s : List ℕ) : Prop :=
  ∃ p t, StepAt .merge p s t

@[simp, grind =]
theorem hasSwitch_iff {s : List ℕ} : HasSwitch s ↔ ∃ p t, StepAt .switch p s t := Iff.rfl

@[simp, grind =]
theorem hasMergeOnes_iff {s : List ℕ} :
    HasMergeOnes s ↔ ∃ p t, StepAt .mergeOnes p s t := Iff.rfl

@[simp, grind =]
theorem hasSplit_iff {s : List ℕ} : HasSplit s ↔ ∃ p t, IsSplitAt p s t := Iff.rfl

@[simp, grind =]
theorem hasMerge_iff {s : List ℕ} : HasMerge s ↔ ∃ p t, StepAt .merge p s t := Iff.rfl

/-- Single move relation `s → t` under the Long Game Strategy (LGS):
1. perform any `switch` move (in any order);
2. else combine adjacent `1`s from the left (`mergeOnes` at smallest index);
3. else perform a `split` or `splitTwos` move from the right (at largest index);
4. else perform a `merge` move from the left (at smallest index). -/
def IsLGSStep (s t : List ℕ) : Prop :=
  (∃ p, StepAt .switch p s t) ∨
  (¬ HasSwitch s ∧ ∃ p, StepAt .mergeOnes p s t ∧
    ∀ p' t', StepAt .mergeOnes p' s t' → p ≤ p') ∨
  (¬ HasSwitch s ∧ ¬ HasMergeOnes s ∧ ∃ p, IsSplitAt p s t ∧
    ∀ p' t', IsSplitAt p' s t' → p' ≤ p) ∨
  (¬ HasSwitch s ∧ ¬ HasMergeOnes s ∧ ¬ HasSplit s ∧ ∃ p, StepAt .merge p s t ∧
    ∀ p' t', StepAt .merge p' s t' → p ≤ p')

theorem isLGSStep_def (s t : List ℕ) :
    IsLGSStep s t =
      ((∃ p, StepAt .switch p s t) ∨
      (¬ HasSwitch s ∧ ∃ p, StepAt .mergeOnes p s t ∧
        ∀ p' t', StepAt .mergeOnes p' s t' → p ≤ p') ∨
      (¬ HasSwitch s ∧ ¬ HasMergeOnes s ∧ ∃ p, IsSplitAt p s t ∧
        ∀ p' t', IsSplitAt p' s t' → p' ≤ p) ∨
      (¬ HasSwitch s ∧ ¬ HasMergeOnes s ∧ ¬ HasSplit s ∧ ∃ p, StepAt .merge p s t ∧
        ∀ p' t', StepAt .merge p' s t' → p ≤ p')) :=
  rfl

/-- Every LGS step is a legal move in the Ordered Zeckendorf Game. -/
theorem isLGSStep_move {s t : List ℕ} (h : IsLGSStep s t) : Move s t := by
  rw [move_def]
  rcases h with ⟨p, hsw⟩ | ⟨-, p, hmo, -⟩ | ⟨-, -, p, hsp, -⟩ | ⟨-, -, -, p, hmg, -⟩
  · exact ⟨.switch, p, hsw⟩
  · exact ⟨.mergeOnes, p, hmo⟩
  · rcases hsp with hsp | hsp
    · exact ⟨.split, p, hsp⟩
    · exact ⟨.splitTwos, p, hsp⟩
  · exact ⟨.merge, p, hmg⟩

/-- Explicit sequence of LGS steps from `s` to `t`, indexed by its move count. -/
inductive LGSPlay : List ℕ → List ℕ → ℕ → Prop
  | refl (s : List ℕ) : LGSPlay s s 0
  | step {s u t : List ℕ} {len : ℕ} : IsLGSStep s u → LGSPlay u t len → LGSPlay s t (len + 1)

/-- Whether `len` is the move count of a complete (sink-terminating) LGS play from `s`. -/
def IsMaximalLGSPlay (s : List ℕ) (len : ℕ) : Prop :=
  ∃ t, LGSPlay s t len ∧ gameDigraph.IsSink t

/-- Every LGS play is a legal play of the same length. -/
theorem lgsPlay_play {s t : List ℕ} {len : ℕ} (h : LGSPlay s t len) : Play s t len := by
  induction h with
  | refl s => exact Play.refl s
  | step hstep _ ih => exact Play.step (isLGSStep_move hstep) ih

/-! ### Computable deterministic LGS stepper and priority-2/3/4 determinism -/

private lemma append_pair_eq_inj {pre₁ pre₂ post₁ post₂ : List ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (hlen : pre₁.length = pre₂.length)
    (heq : pre₁ ++ [a₁, b₁] ++ post₁ = pre₂ ++ [a₂, b₂] ++ post₂) :
    pre₁ = pre₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ post₁ = post₂ := by
  have h1 : pre₁ = pre₂ := by
    have ht := congrArg (List.take pre₁.length) heq
    simpa [List.append_assoc, hlen] using ht
  subst h1
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
    List.cons.injEq] at heq
  exact ⟨rfl, heq.1, heq.2.1, heq.2.2⟩

private lemma stepAt_deterministic {kind : MoveKind} {p : ℕ} {s t₁ t₂ : List ℕ}
    (h₁ : StepAt kind p s t₁) (h₂ : StepAt kind p s t₂) : t₁ = t₂ := by
  cases kind with
  | merge =>
    rcases (stepAt_merge_iff).mp h₁ with ⟨pre₁, post₁, i₁, -, hp₁, hs₁, ht₁⟩
    rcases (stepAt_merge_iff).mp h₂ with ⟨pre₂, post₂, i₂, -, hp₂, hs₂, ht₂⟩
    obtain ⟨rfl, rfl, -, rfl⟩ := append_pair_eq_inj (hp₁.symm.trans hp₂) (hs₁.symm.trans hs₂)
    exact ht₁.trans ht₂.symm
  | mergeOnes =>
    rcases (stepAt_mergeOnes_iff).mp h₁ with ⟨pre₁, post₁, hp₁, hs₁, ht₁⟩
    rcases (stepAt_mergeOnes_iff).mp h₂ with ⟨pre₂, post₂, hp₂, hs₂, ht₂⟩
    obtain ⟨rfl, -, -, rfl⟩ := append_pair_eq_inj (hp₁.symm.trans hp₂) (hs₁.symm.trans hs₂)
    exact ht₁.trans ht₂.symm
  | split =>
    rcases (stepAt_split_iff).mp h₁ with ⟨pre₁, post₁, i₁, -, hp₁, hs₁, ht₁⟩
    rcases (stepAt_split_iff).mp h₂ with ⟨pre₂, post₂, i₂, -, hp₂, hs₂, ht₂⟩
    obtain ⟨rfl, rfl, -, rfl⟩ := append_pair_eq_inj (hp₁.symm.trans hp₂) (hs₁.symm.trans hs₂)
    exact ht₁.trans ht₂.symm
  | splitTwos =>
    rcases (stepAt_splitTwos_iff).mp h₁ with ⟨pre₁, post₁, hp₁, hs₁, ht₁⟩
    rcases (stepAt_splitTwos_iff).mp h₂ with ⟨pre₂, post₂, hp₂, hs₂, ht₂⟩
    obtain ⟨rfl, -, -, rfl⟩ := append_pair_eq_inj (hp₁.symm.trans hp₂) (hs₁.symm.trans hs₂)
    exact ht₁.trans ht₂.symm
  | switch =>
    rcases (stepAt_switch_iff).mp h₁ with ⟨pre₁, post₁, i₁, j₁, -, -, hp₁, hs₁, ht₁⟩
    rcases (stepAt_switch_iff).mp h₂ with ⟨pre₂, post₂, i₂, j₂, -, -, hp₂, hs₂, ht₂⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := append_pair_eq_inj (hp₁.symm.trans hp₂) (hs₁.symm.trans hs₂)
    exact ht₁.trans ht₂.symm

private lemma isSplitAt_deterministic {p : ℕ} {s t₁ t₂ : List ℕ}
    (h₁ : IsSplitAt p s t₁) (h₂ : IsSplitAt p s t₂) : t₁ = t₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact stepAt_deterministic h₁ h₂
  · rcases (stepAt_split_iff).mp h₁ with ⟨_, _, i, hi, hp₁, hs₁, -⟩
    rcases (stepAt_splitTwos_iff).mp h₂ with ⟨_, _, hp₂, hs₂, -⟩
    obtain ⟨-, rfl, -, -⟩ := append_pair_eq_inj (hp₁.symm.trans hp₂) (hs₁.symm.trans hs₂); omega
  · rcases (stepAt_splitTwos_iff).mp h₁ with ⟨_, _, hp₁, hs₁, -⟩
    rcases (stepAt_split_iff).mp h₂ with ⟨_, _, i, hi, hp₂, hs₂, -⟩
    obtain ⟨-, heq, -, -⟩ := append_pair_eq_inj (hp₁.symm.trans hp₂) (hs₁.symm.trans hs₂); omega
  · exact stepAt_deterministic h₁ h₂

/-- When no `switch` move is available from `s`, the LGS next state (if any) is unique. -/
theorem isLGSStep_unique_of_not_hasSwitch {s t₁ t₂ : List ℕ} (hns : ¬ HasSwitch s)
    (h₁ : IsLGSStep s t₁) (h₂ : IsLGSStep s t₂) : t₁ = t₂ := by
  rcases h₁ with ⟨p, hsw⟩ | ⟨-, p₁, hmo₁, hm₁⟩ | ⟨-, hnm₁, p₁, hsp₁, hm₁⟩ |
      ⟨-, hnm₁, hns₁, p₁, hmg₁, hm₁⟩
  · exact False.elim (hns ⟨p, t₁, hsw⟩)
  · rcases h₂ with ⟨p, hsw⟩ | ⟨-, p₂, hmo₂, hm₂⟩ | ⟨-, hnm₂, -⟩ | ⟨-, hnm₂, -⟩
    · exact False.elim (hns ⟨p, t₂, hsw⟩)
    · have hp : p₁ = p₂ := le_antisymm (hm₁ p₂ t₂ hmo₂) (hm₂ p₁ t₁ hmo₁)
      subst hp; exact stepAt_deterministic hmo₁ hmo₂
    · exact False.elim (hnm₂ ⟨p₁, t₁, hmo₁⟩)
    · exact False.elim (hnm₂ ⟨p₁, t₁, hmo₁⟩)
  · rcases h₂ with ⟨p, hsw⟩ | ⟨-, p₂, hmo₂, -⟩ | ⟨-, -, p₂, hsp₂, hm₂⟩ | ⟨-, -, hns₂, -⟩
    · exact False.elim (hns ⟨p, t₂, hsw⟩)
    · exact False.elim (hnm₁ ⟨p₂, t₂, hmo₂⟩)
    · have hp : p₁ = p₂ := le_antisymm (hm₂ p₁ t₁ hsp₁) (hm₁ p₂ t₂ hsp₂)
      subst hp; exact isSplitAt_deterministic hsp₁ hsp₂
    · exact False.elim (hns₂ ⟨p₁, t₁, hsp₁⟩)
  · rcases h₂ with ⟨p, hsw⟩ | ⟨-, p₂, hmo₂, -⟩ | ⟨-, -, p₂, hsp₂, -⟩ |
        ⟨-, -, -, p₂, hmg₂, hm₂⟩
    · exact False.elim (hns ⟨p, t₂, hsw⟩)
    · exact False.elim (hnm₁ ⟨p₂, t₂, hmo₂⟩)
    · exact False.elim (hns₁ ⟨p₂, t₂, hsp₂⟩)
    · have hp : p₁ = p₂ := le_antisymm (hm₁ p₂ t₂ hmg₂) (hm₂ p₁ t₁ hmg₁)
      subst hp; exact stepAt_deterministic hmg₁ hmg₂

private def adjReplace (f : ℕ → ℕ → Option (List ℕ)) (s : List ℕ) (p : ℕ) : Option (List ℕ) :=
  if _ : p + 1 < s.length then
    (f s[p] s[p + 1]).map fun rep ↦ s.take p ++ rep ++ s.drop (p + 2)
  else none

private def switchFn (a b : ℕ) : Option (List ℕ) :=
  if 1 ≤ b ∧ b < a then some [b, a] else none

private def mergeOnesFn (a b : ℕ) : Option (List ℕ) :=
  if a = 1 ∧ b = 1 then some [2] else none

private def splitFn (a b : ℕ) : Option (List ℕ) :=
  if a = b ∧ 2 ≤ a then if a = 2 then some [1, 3] else some [a - 2, a + 1] else none

private def mergeFn (a b : ℕ) : Option (List ℕ) :=
  if 1 ≤ a ∧ b = a + 1 then some [a + 2] else none

private lemma split_pair_at {s : List ℕ} {p : ℕ} (hp : p + 1 < s.length) :
    s = s.take p ++ [s[p], s[p + 1]] ++ s.drop (p + 2) := by
  have h1 : s.take (p + 2) = s.take p ++ [s[p], s[p + 1]] := by
    rw [show p + 2 = (p + 1) + 1 by rfl, List.take_succ_eq_append_getElem hp,
      List.take_succ_eq_append_getElem (by omega : p < s.length), List.append_assoc]; rfl
  rw [List.append_assoc, ← List.append_assoc (s.take p) [s[p], s[p + 1]], ← h1,
    List.take_append_drop]

private lemma adjReplace_eq_some_iff {f : ℕ → ℕ → Option (List ℕ)} {s t : List ℕ} {p : ℕ} :
    adjReplace f s p = some t ↔ ∃ pre post a b rep, p = pre.length ∧ f a b = some rep ∧
      s = pre ++ [a, b] ++ post ∧ t = pre ++ rep ++ post := by
  constructor
  · intro h
    unfold adjReplace at h; split_ifs at h with hp
    rcases Option.map_eq_some_iff.mp h with ⟨rep, hf, rfl⟩
    exact ⟨s.take p, s.drop (p + 2), s[p], s[p + 1], rep,
      by simp; omega, hf, split_pair_at hp, rfl⟩
  · rintro ⟨pre, post, a, b, rep, rfl, hf, rfl, rfl⟩
    have hp : pre.length + 1 < (pre ++ [a, b] ++ post).length := by simp
    have hs1 : (pre ++ [a, b] ++ post)[pre.length] = a := by simp [List.append_assoc]
    have hs2 : (pre ++ [a, b] ++ post)[pre.length + 1] = b := by simp [List.append_assoc]
    unfold adjReplace; rw [dite_eq_left hp, hs1, hs2, hf]
    simp [List.append_assoc, List.take_left']

private lemma switchAt_eq_some_iff {s t : List ℕ} {p : ℕ} :
    adjReplace switchFn s p = some t ↔ StepAt .switch p s t := by
  rw [adjReplace_eq_some_iff, stepAt_switch_iff]
  constructor
  · rintro ⟨pre, post, a, b, rep, rfl, hf, rfl, rfl⟩
    unfold switchFn at hf; split_ifs at hf with h
    obtain rfl := Option.some.inj hf
    exact ⟨pre, post, a, b, h.1, h.2, rfl, rfl, rfl⟩
  · rintro ⟨pre, post, i, j, hj, hji, rfl, rfl, rfl⟩
    exact ⟨pre, post, i, j, [j, i], rfl, by simp [switchFn, hj, hji], rfl, rfl⟩

private lemma mergeOnesAt_eq_some_iff {s t : List ℕ} {p : ℕ} :
    adjReplace mergeOnesFn s p = some t ↔ StepAt .mergeOnes p s t := by
  rw [adjReplace_eq_some_iff, stepAt_mergeOnes_iff]
  constructor
  · rintro ⟨pre, post, a, b, rep, rfl, hf, rfl, rfl⟩
    unfold mergeOnesFn at hf; split_ifs at hf with h
    obtain rfl := Option.some.inj hf
    exact ⟨pre, post, rfl, by simp [h.1, h.2], rfl⟩
  · rintro ⟨pre, post, rfl, rfl, rfl⟩
    exact ⟨pre, post, 1, 1, [2], rfl, by simp [mergeOnesFn], rfl, rfl⟩

private lemma splitAt?_eq_some_iff {s t : List ℕ} {p : ℕ} :
    adjReplace splitFn s p = some t ↔ IsSplitAt p s t := by
  rw [adjReplace_eq_some_iff, isSplitAt_iff, stepAt_split_iff, stepAt_splitTwos_iff]
  constructor
  · rintro ⟨pre, post, a, b, rep, rfl, hf, rfl, rfl⟩
    unfold splitFn at hf; split_ifs at hf with h h2
    · obtain rfl := Option.some.inj hf; exact Or.inr ⟨pre, post, rfl, by simp [← h.1, h2], rfl⟩
    · obtain rfl := Option.some.inj hf
      exact Or.inl ⟨pre, post, a, by omega, rfl, by simp [← h.1], rfl⟩
  · rintro (⟨pre, post, i, hi, rfl, rfl, rfl⟩ | ⟨pre, post, rfl, rfl, rfl⟩)
    · refine ⟨pre, post, i, i, [i - 2, i + 1], rfl, ?_, rfl, rfl⟩
      unfold splitFn; rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_right (by omega)]
    · exact ⟨pre, post, 2, 2, [1, 3], rfl, by simp [splitFn], rfl, rfl⟩

private lemma mergeAt_eq_some_iff {s t : List ℕ} {p : ℕ} :
    adjReplace mergeFn s p = some t ↔ StepAt .merge p s t := by
  rw [adjReplace_eq_some_iff, stepAt_merge_iff]
  constructor
  · rintro ⟨pre, post, a, b, rep, rfl, hf, rfl, rfl⟩
    unfold mergeFn at hf; split_ifs at hf with h
    obtain rfl := Option.some.inj hf
    exact ⟨pre, post, a, h.1, rfl, by simp [h.2], rfl⟩
  · rintro ⟨pre, post, i, hi, rfl, rfl, rfl⟩
    exact ⟨pre, post, i, i + 1, [i + 2], rfl,
      by unfold mergeFn; rw [ite_eq_left ⟨hi, rfl⟩], rfl, rfl⟩

private def firstBelow {α : Type*} (f : ℕ → Option α) : ℕ → Option α
  | 0 => none
  | k + 1 => match firstBelow f k with | some x => some x | none => f k

private def lastBelow {α : Type*} (f : ℕ → Option α) : ℕ → Option α
  | 0 => none
  | k + 1 => match f k with | some x => some x | none => lastBelow f k

private lemma firstBelow_eq_none_iff {α : Type*} {f : ℕ → Option α} {n : ℕ} :
    firstBelow f n = none ↔ ∀ p < n, f p = none := by
  induction n with
  | zero => simp [firstBelow]
  | succ k ih =>
    unfold firstBelow
    cases hfb : firstBelow f k with
    | some _ =>
      exact ⟨(fun h ↦ nomatch h), fun hall ↦ by
        have hnone := ih.mpr (fun p hp ↦ hall p (by omega)); simp [hnone] at hfb⟩
    | none =>
      rw [ih] at hfb
      refine ⟨fun hfk p hp ↦ ?_, fun h ↦ h k (Nat.lt_succ_self k)⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
      · exact hfb p hlt
      · exact hfk

private lemma lastBelow_eq_none_iff {α : Type*} {f : ℕ → Option α} {n : ℕ} :
    lastBelow f n = none ↔ ∀ p < n, f p = none := by
  induction n with
  | zero => simp [lastBelow]
  | succ k ih =>
    unfold lastBelow
    cases hfk : f k with
    | some _ =>
      exact ⟨(fun h ↦ nomatch h), fun hall ↦ by simp [hall k (Nat.lt_succ_self k)] at hfk⟩
    | none =>
      rw [ih]
      refine ⟨fun h p hp ↦ ?_, fun h p hpk ↦ h p (by omega)⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
      · exact h p hlt
      · exact hfk

private lemma firstBelow_eq_some {α : Type*} {f : ℕ → Option α} {n : ℕ} {x : α}
    (h : firstBelow f n = some x) :
    ∃ p < n, f p = some x ∧ ∀ q < p, f q = none := by
  induction n with
  | zero => simp [firstBelow] at h
  | succ k ih =>
    unfold firstBelow at h
    cases hfb : firstBelow f k with
    | some z =>
      rw [hfb] at h; cases h
      obtain ⟨p, hpk, hfp, hmin⟩ := ih hfb
      exact ⟨p, by omega, hfp, hmin⟩
    | none =>
      rw [hfb] at h
      exact ⟨k, Nat.lt_succ_self k, h, fun q hq ↦ firstBelow_eq_none_iff.mp hfb q hq⟩

private lemma lastBelow_eq_some {α : Type*} {f : ℕ → Option α} {n : ℕ} {x : α}
    (h : lastBelow f n = some x) :
    ∃ p < n, f p = some x ∧ ∀ q, p < q → q < n → f q = none := by
  induction n with
  | zero => simp [lastBelow] at h
  | succ k ih =>
    unfold lastBelow at h
    cases hfk : f k with
    | some z =>
      rw [hfk] at h; cases h
      exact ⟨k, Nat.lt_succ_self k, hfk, fun q _ _ ↦ by omega⟩
    | none =>
      rw [hfk] at h
      obtain ⟨p, hpk, hfp, hmax⟩ := ih h
      exact ⟨p, by omega, hfp, fun q hqp hqn ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hqn) with hqk | rfl
        · exact hmax q hqp hqk
        · exact hfk⟩

private lemma stepAt_lt_length {kind : MoveKind} {p : ℕ} {s t : List ℕ}
    (h : StepAt kind p s t) : p < s.length := by
  cases kind with
  | merge => rcases (stepAt_merge_iff).mp h with ⟨pre, -, -, -, rfl, rfl, -⟩; simp
  | mergeOnes => rcases (stepAt_mergeOnes_iff).mp h with ⟨pre, -, rfl, rfl, -⟩; simp
  | split => rcases (stepAt_split_iff).mp h with ⟨pre, -, -, -, rfl, rfl, -⟩; simp
  | splitTwos => rcases (stepAt_splitTwos_iff).mp h with ⟨pre, -, rfl, rfl, -⟩; simp
  | switch => rcases (stepAt_switch_iff).mp h with ⟨pre, -, -, -, -, -, rfl, rfl, -⟩; simp

private lemma isSplitAt_lt_length {p : ℕ} {s t : List ℕ} (h : IsSplitAt p s t) :
    p < s.length := by rcases h with h | h <;> exact stepAt_lt_length h

private lemma exists_iff_below_ne_none {P : ℕ → List ℕ → Prop} {s : List ℕ}
    {f : ℕ → Option (List ℕ)} {g : Option (List ℕ)}
    (hiff : ∀ p t, f p = some t ↔ P p t) (hlt : ∀ p t, P p t → p < s.length)
    (hnone : g = none ↔ ∀ p < s.length, f p = none) :
    (∃ p t, P p t) ↔ g ≠ none := by
  rw [ne_eq, hnone]
  refine ⟨fun ⟨p, t, hp⟩ hall ↦ by have h1 := (hiff p t).mpr hp; simp [hall p (hlt p t hp)] at h1,
    fun h ↦ ?_⟩
  rw [not_forall] at h; rcases h with ⟨p, hp⟩; rw [not_imp] at hp
  cases hfp : f p with
  | none => exact False.elim (hp.2 hfp)
  | some t => exact ⟨p, t, (hiff p t).mp hfp⟩

private lemma hasSwitch_iff_firstBelow {s : List ℕ} :
    HasSwitch s ↔ firstBelow (adjReplace switchFn s) s.length ≠ none :=
  exists_iff_below_ne_none (fun _ _ ↦ switchAt_eq_some_iff) (fun _ _ ↦ stepAt_lt_length)
    firstBelow_eq_none_iff

private lemma hasMergeOnes_iff_firstBelow {s : List ℕ} :
    HasMergeOnes s ↔ firstBelow (adjReplace mergeOnesFn s) s.length ≠ none :=
  exists_iff_below_ne_none (fun _ _ ↦ mergeOnesAt_eq_some_iff) (fun _ _ ↦ stepAt_lt_length)
    firstBelow_eq_none_iff

private lemma hasSplit_iff_lastBelow {s : List ℕ} :
    HasSplit s ↔ lastBelow (adjReplace splitFn s) s.length ≠ none :=
  exists_iff_below_ne_none (fun _ _ ↦ splitAt?_eq_some_iff) (fun _ _ ↦ isSplitAt_lt_length)
    lastBelow_eq_none_iff

private lemma hasMerge_iff_firstBelow {s : List ℕ} :
    HasMerge s ↔ firstBelow (adjReplace mergeFn s) s.length ≠ none :=
  exists_iff_below_ne_none (fun _ _ ↦ mergeAt_eq_some_iff) (fun _ _ ↦ stepAt_lt_length)
    firstBelow_eq_none_iff

end
public section

/-- Computable deterministic stepper implementing the Long Game Strategy (choosing the leftmost
legal `switch` in Priority 1, leftmost `mergeOnes` in Priority 2, rightmost split in Priority 3,
and leftmost `merge` in Priority 4). -/
def lgsNext (s : List ℕ) : Option (List ℕ) :=
  match firstBelow (adjReplace switchFn s) s.length with
  | some t => some t
  | none =>
    match firstBelow (adjReplace mergeOnesFn s) s.length with
    | some t => some t
    | none =>
      match lastBelow (adjReplace splitFn s) s.length with
      | some t => some t
      | none => firstBelow (adjReplace mergeFn s) s.length

end
@[expose] public section

/-- Every output of the deterministic stepper `lgsNext` is a valid LGS step. -/
theorem lgsNext_some_implies_isLGSStep {s t : List ℕ} (h : lgsNext s = some t) :
    IsLGSStep s t := by
  unfold lgsNext at h
  cases hsw : firstBelow (adjReplace switchFn s) s.length with
  | some u =>
    rw [hsw] at h; obtain rfl := Option.some.inj h
    obtain ⟨p, -, hswp, -⟩ := firstBelow_eq_some hsw
    exact Or.inl ⟨p, switchAt_eq_some_iff.mp hswp⟩
  | none =>
    rw [hsw] at h
    have hns : ¬ HasSwitch s := by rw [hasSwitch_iff_firstBelow]; simp [hsw]
    cases hmo : firstBelow (adjReplace mergeOnesFn s) s.length with
    | some u =>
      rw [hmo] at h; obtain rfl := Option.some.inj h
      obtain ⟨p, -, hmop, hmin⟩ := firstBelow_eq_some hmo
      refine Or.inr (Or.inl ⟨hns, p, mergeOnesAt_eq_some_iff.mp hmop, fun p' t' ht' ↦ ?_⟩)
      by_contra hlt; have h1 := mergeOnesAt_eq_some_iff.mpr ht'
      rw [hmin p' (by omega)] at h1; cases h1
    | none =>
      rw [hmo] at h
      have hnmo : ¬ HasMergeOnes s := by rw [hasMergeOnes_iff_firstBelow]; simp [hmo]
      cases hsp : lastBelow (adjReplace splitFn s) s.length with
      | some u =>
        rw [hsp] at h; obtain rfl := Option.some.inj h
        obtain ⟨p, -, hspp, hmax⟩ := lastBelow_eq_some hsp
        refine Or.inr (Or.inr (Or.inl ⟨hns, hnmo, p, splitAt?_eq_some_iff.mp hspp,
          fun p' t' ht' ↦ ?_⟩))
        by_contra hlt; have h1 := splitAt?_eq_some_iff.mpr ht'
        rw [hmax p' (by omega) (isSplitAt_lt_length ht')] at h1; cases h1
      | none =>
        rw [hsp] at h
        have hnsp : ¬ HasSplit s := by rw [hasSplit_iff_lastBelow]; simp [hsp]
        obtain ⟨p, -, hmgp, hmin⟩ := firstBelow_eq_some h
        refine Or.inr (Or.inr (Or.inr ⟨hns, hnmo, hnsp, p, mergeAt_eq_some_iff.mp hmgp,
          fun p' t' ht' ↦ ?_⟩))
        by_contra hlt; have h1 := mergeAt_eq_some_iff.mpr ht'
        rw [hmin p' (by omega)] at h1; cases h1

/-- `lgsNext s = none` if and only if `s` is a terminal sink in `gameDigraph`. -/
theorem lgsNext_none_iff_isSink {s : List ℕ} :
    lgsNext s = none ↔ gameDigraph.IsSink s := by
  constructor
  · intro h t ⟨kind, p, hstep⟩
    unfold lgsNext at h
    cases hsw : firstBelow (adjReplace switchFn s) s.length with
    | some _ => rw [hsw] at h; cases h
    | none =>
      rw [hsw] at h
      cases hmo : firstBelow (adjReplace mergeOnesFn s) s.length with
      | some _ => rw [hmo] at h; cases h
      | none =>
        rw [hmo] at h
        cases hsp : lastBelow (adjReplace splitFn s) s.length with
        | some _ => rw [hsp] at h; cases h
        | none =>
          rw [hsp] at h
          cases kind with
          | merge => exact (hasMerge_iff_firstBelow.mp ⟨p, t, hstep⟩) h
          | mergeOnes => exact (hasMergeOnes_iff_firstBelow.mp ⟨p, t, hstep⟩) hmo
          | split => exact (hasSplit_iff_lastBelow.mp ⟨p, t, Or.inl hstep⟩) hsp
          | splitTwos => exact (hasSplit_iff_lastBelow.mp ⟨p, t, Or.inr hstep⟩) hsp
          | switch => exact (hasSwitch_iff_firstBelow.mp ⟨p, t, hstep⟩) hsw
  · intro hsink; by_contra hne
    cases hnx : lgsNext s with
    | none => exact hne hnx
    | some t => exact hsink t (isLGSStep_move (lgsNext_some_implies_isLGSStep hnx))

/-- A state `s` is a sink if and only if no LGS step exits `s`. -/
theorem isSink_iff_not_exists_isLGSStep {s : List ℕ} :
    gameDigraph.IsSink s ↔ ¬ ∃ t, IsLGSStep s t := by
  refine ⟨fun h ⟨t, ht⟩ ↦ h t (isLGSStep_move ht), fun hno ↦ ?_⟩
  rw [← lgsNext_none_iff_isSink]
  cases hnx : lgsNext s with
  | none => rfl
  | some t => exact False.elim (hno ⟨t, lgsNext_some_implies_isLGSStep hnx⟩)

/-- Away from Priority-1 `switch` moves, `IsLGSStep s t` coincides with `lgsNext s = some t`. -/
theorem isLGSStep_iff_lgsNext_eq_some_of_not_hasSwitch {s t : List ℕ} (hns : ¬ HasSwitch s) :
    IsLGSStep s t ↔ lgsNext s = some t := by
  refine ⟨fun hstep ↦ ?_, lgsNext_some_implies_isLGSStep⟩
  cases hnx : lgsNext s with
  | none => exact False.elim ((lgsNext_none_iff_isSink.mp hnx) t (isLGSStep_move hstep))
  | some u => rw [isLGSStep_unique_of_not_hasSwitch hns hstep (lgsNext_some_implies_isLGSStep hnx)]

/-! ### Inversion count, Priority-1 confluence, and well-defined LGS length -/

/-- Number of inversions in `s`: pairs of indices `p < q` with `s[q] < s[p]`. -/
def invCount : List ℕ → ℕ
  | [] => 0
  | a :: s => s.countP (fun x ↦ decide (x < a)) + invCount s

theorem invCount_def (s : List ℕ) :
    invCount s = match s with
      | [] => 0
      | a :: t => t.countP (fun x ↦ decide (x < a)) + invCount t := by
  cases s <;> rfl

@[simp, grind =] theorem invCount_nil : invCount [] = 0 := rfl
@[simp, grind =] theorem invCount_cons (a : ℕ) (s : List ℕ) :
    invCount (a :: s) = s.countP (fun x ↦ decide (x < a)) + invCount s := rfl

/-- `invCount s = 0` if and only if `s` is sorted in non-decreasing order. -/
theorem invCount_eq_zero_iff (s : List ℕ) : invCount s = 0 ↔ s.Pairwise (· ≤ ·) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [invCount_cons, Nat.add_eq_zero_iff, List.countP_eq_zero, List.pairwise_cons, ih]; simp

private lemma invCount_append_perm_eq {pre u v : List ℕ} (hp : u ~ v) :
    invCount (pre ++ u) + invCount v = invCount (pre ++ v) + invCount u := by
  induction pre with
  | nil => simp [add_comm]
  | cons x pre ih =>
    simp only [List.cons_append, invCount_cons, List.countP_append]
    rw [hp.countP_eq (fun y ↦ decide (y < x))]; omega

/-- Every Priority-1 `switch` move decreases `invCount` by exactly `1`. -/
theorem invCount_stepAt_switch {p : ℕ} {s t : List ℕ} (h : StepAt .switch p s t) :
    invCount s = invCount t + 1 := by
  rcases (stepAt_switch_iff).mp h with ⟨pre, post, i, j, -, hji, -, rfl, rfl⟩
  have hperm : [i, j] ++ post ~ [j, i] ++ post := by
    simpa [List.append_assoc] using List.Perm.swap j i post
  have hcross := invCount_append_perm_eq (pre := pre) hperm
  rw [← List.append_assoc pre [i, j] post, ← List.append_assoc pre [j, i] post] at hcross
  have h1 : invCount ([i, j] ++ post) = 1 + post.countP (fun x ↦ decide (x < i)) +
      post.countP (fun x ↦ decide (x < j)) + invCount post := by simp [invCount_cons, hji]; omega
  have h2 : invCount ([j, i] ++ post) = post.countP (fun x ↦ decide (x < j)) +
      post.countP (fun x ↦ decide (x < i)) + invCount post := by
    simp [invCount_cons, show ¬ (i < j) by omega]; omega
  omega

/-- On a valid state, a `switch` move is available if and only if the state is not sorted. -/
theorem hasSwitch_iff_not_pairwise {s : List ℕ} (hs : IsValidState s) :
    HasSwitch s ↔ ¬ s.Pairwise (· ≤ ·) := by
  constructor
  · rintro ⟨p, t, hsw⟩ hpw
    have h0 := (invCount_eq_zero_iff s).mpr hpw; have h1 := invCount_stepAt_switch hsw; omega
  · intro hnpw
    have hnc : ¬ s.IsChain (· ≤ ·) := fun hc ↦ hnpw hc.pairwise
    rw [List.isChain_iff_getElem] at hnc; push Not at hnc; rcases hnc with ⟨p, hp, hgt⟩
    refine ⟨p, s.take p ++ [s[p + 1], s[p]] ++ s.drop (p + 2), (stepAt_switch_iff).mpr
      ⟨s.take p, s.drop (p + 2), s[p], s[p + 1], hs s[p + 1] (List.getElem_mem _), hgt,
        by simp; omega, split_pair_at hp, rfl⟩⟩

/-- Canonical non-decreasing sorting of a state `s`. -/
def sortState (s : List ℕ) : List ℕ :=
  s.mergeSort (fun a b ↦ decide (a ≤ b))

theorem sortState_perm (s : List ℕ) : sortState s ~ s :=
  List.mergeSort_perm s (fun a b ↦ decide (a ≤ b))

theorem sortState_pairwise (s : List ℕ) : (sortState s).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun _ _ _ ↦ by simp only [decide_eq_true_eq]; omega)
    (fun _ _ ↦ by simp only [decide_eq_true_eq, Bool.or_eq_true]; omega) s).imp
      fun h ↦ by simpa using h

theorem eq_sortState_of_perm_of_pairwise {s t : List ℕ} (hp : t ~ s)
    (hw : t.Pairwise (· ≤ ·)) : t = sortState s :=
  (hp.trans (sortState_perm s).symm).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hw (sortState_pairwise s)

/-- Sequence of Priority-1 `switch` moves from `s` to `t` of exact length `len`. -/
inductive SwitchChain : List ℕ → List ℕ → ℕ → Prop
  | refl (s : List ℕ) : SwitchChain s s 0
  | step {s u t : List ℕ} {len : ℕ} :
      (∃ p, StepAt .switch p s u) → SwitchChain u t len → SwitchChain s t (len + 1)

private lemma perm_of_stepAt_switch {p : ℕ} {s u : List ℕ} (h : StepAt .switch p s u) : u ~ s := by
  rcases (stepAt_switch_iff).mp h with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
  simpa [List.append_assoc] using (List.Perm.swap i j post).append_left pre

private lemma switchChain_perm {s t : List ℕ} {len : ℕ} (h : SwitchChain s t len) : t ~ s := by
  induction h with
  | refl => exact List.Perm.refl _
  | step hsw _ ih => exact ih.trans (perm_of_stepAt_switch hsw.choose_spec)

private lemma switchChain_isValidState {s t : List ℕ} {len : ℕ} (hs : IsValidState s)
    (h : SwitchChain s t len) : IsValidState t := by
  induction h with
  | refl => exact hs
  | step hsw _ ih => exact ih (isValidState_of_stepAt hs hsw.choose_spec)

private lemma switchChain_invCount {s t : List ℕ} {len : ℕ} (h : SwitchChain s t len) :
    invCount s = invCount t + len := by
  induction h with
  | refl => simp
  | step hsw _ ih => have h1 := invCount_stepAt_switch hsw.choose_spec; omega

/-- Any maximal chain of Priority-1 switches from a valid state `s` terminates at `sortState s`
in exactly `invCount s` moves. -/
theorem switchChain_maximal_eq_sortState {s t : List ℕ} {len : ℕ} (hs : IsValidState s)
    (hc : SwitchChain s t len) (ht : ¬ HasSwitch t) :
    t = sortState s ∧ len = invCount s := by
  have hval := switchChain_isValidState hs hc
  have hpw : t.Pairwise (· ≤ ·) := by rwa [hasSwitch_iff_not_pairwise hval, not_not] at ht
  have hinv0 := (invCount_eq_zero_iff t).mpr hpw; have hinv := switchChain_invCount hc
  exact ⟨eq_sortState_of_perm_of_pairwise (switchChain_perm hc) hpw, by omega⟩

/-- Every valid state admits a maximal Priority-1 switch chain to `sortState s` of length
`invCount s`. -/
theorem exists_switchChain_to_sortState {s : List ℕ} (hs : IsValidState s) :
    SwitchChain s (sortState s) (invCount s) := by
  suffices h : ∀ k s, invCount s = k → IsValidState s → SwitchChain s (sortState s) k from
    h (invCount s) s rfl hs
  intro k
  induction k with
  | zero =>
    intro s hk _
    have heq := eq_sortState_of_perm_of_pairwise (List.Perm.refl s) ((invCount_eq_zero_iff s).mp hk)
    rw [← heq]; exact SwitchChain.refl s
  | succ m ih =>
    intro s hk hs_val
    have hnpw : ¬ s.Pairwise (· ≤ ·) := fun hpw ↦ by
      have h0 := (invCount_eq_zero_iff s).mpr hpw; omega
    obtain ⟨p, u, hsw⟩ := (hasSwitch_iff_not_pairwise hs_val).mpr hnpw
    have hinv := invCount_stepAt_switch hsw
    have hsort : sortState u = sortState s := eq_sortState_of_perm_of_pairwise
      ((sortState_perm u).trans (perm_of_stepAt_switch hsw)) (sortState_pairwise u)
    have hchain := ih u (by omega) (isValidState_of_stepAt hs_val hsw)
    rw [hsort] at hchain; exact SwitchChain.step ⟨p, hsw⟩ hchain

/-- Deterministic LGS play length from state `s`, defined by well-founded recursion on
`monovariant s`. -/
def lgsLengthFrom (s : List ℕ) : ℕ :=
  match h : lgsNext s with
  | none => 0
  | some u =>
    have _hdec : monovariant u < monovariant s :=
      monovariant_lt_of_move (isLGSStep_move (lgsNext_some_implies_isLGSStep h))
    lgsLengthFrom u + 1
termination_by monovariant s

/-- The total number of moves taken by the Long Game Strategy from `initialState n`. -/
def lgsLength (n : ℕ) : ℕ := lgsLengthFrom (initialState n)

theorem lgsLength_def (n : ℕ) : lgsLength n = lgsLengthFrom (initialState n) := rfl

/-- `lgsLengthFrom s` is realized by a maximal LGS play starting from `s`. -/
theorem exists_isMaximalLGSPlay (s : List ℕ) : IsMaximalLGSPlay s (lgsLengthFrom s) := by
  suffices h : ∀ m s, monovariant s = m → IsMaximalLGSPlay s (lgsLengthFrom s) from
    h (monovariant s) s rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s rfl; rw [lgsLengthFrom]
    split
    · rename_i hnx; exact ⟨s, LGSPlay.refl s, lgsNext_none_iff_isSink.mp hnx⟩
    · rename_i u hnx
      have hstep := lgsNext_some_implies_isLGSStep hnx
      obtain ⟨t, hplay, hsink⟩ :=
        ih (monovariant u) (monovariant_lt_of_move (isLGSStep_move hstep)) u rfl
      exact ⟨t, LGSPlay.step hstep hplay, hsink⟩

private lemma lgsPlay_split_first_not_hasSwitch {s t : List ℕ} {len : ℕ}
    (hs : IsValidState s) (hplay : LGSPlay s t len) (ht : ¬ HasSwitch t) :
    ∃ len', invCount s + len' = len ∧ LGSPlay (sortState s) t len' := by
  induction hplay with
  | refl s =>
    have hpw : s.Pairwise (· ≤ ·) := by rwa [hasSwitch_iff_not_pairwise hs, not_not] at ht
    have h0 := (invCount_eq_zero_iff s).mpr hpw
    exact ⟨0, by omega, eq_sortState_of_perm_of_pairwise (List.Perm.refl s) hpw ▸ LGSPlay.refl s⟩
  | @step s u t len₀ hstep hrest ih =>
    by_cases hsw : HasSwitch s
    · have hsw_step : ∃ p, StepAt .switch p s u := by
        rcases hstep with ⟨p, hp⟩ | ⟨hns, -⟩ | ⟨hns, -⟩ | ⟨hns, -⟩ <;>
          first | exact ⟨p, hp⟩ | exact False.elim (hns hsw)
      rcases hsw_step with ⟨p, hp⟩
      obtain ⟨len', hlen, hplay'⟩ := ih (isValidState_of_stepAt hs hp) ht
      have hinv := invCount_stepAt_switch hp
      have hsort : sortState u = sortState s := eq_sortState_of_perm_of_pairwise
        ((sortState_perm u).trans (perm_of_stepAt_switch hp)) (sortState_pairwise u)
      rw [hsort] at hplay'; exact ⟨len', by omega, hplay'⟩
    · have hpw : s.Pairwise (· ≤ ·) := by rwa [hasSwitch_iff_not_pairwise hs, not_not] at hsw
      have h0 := (invCount_eq_zero_iff s).mpr hpw
      exact ⟨len₀ + 1, by omega,
        eq_sortState_of_perm_of_pairwise (List.Perm.refl s) hpw ▸ LGSPlay.step hstep hrest⟩

private lemma monovariant_le_of_perm_of_pairwise {s : List ℕ} (hs : IsValidState s) :
    monovariant (sortState s) ≤ monovariant s := by
  suffices h : ∀ {a b : List ℕ} {k : ℕ}, SwitchChain a b k → monovariant b ≤ monovariant a from
    h (exists_switchChain_to_sortState hs)
  intro a b k hc; induction hc with
  | refl => exact le_refl _
  | step hsw _ ih =>
    have hlt := monovariant_lt_of_move (by rw [move_def]; exact ⟨.switch, _, hsw.choose_spec⟩)
    omega

/-- Priority-1 confluence: any maximal LGS play starting from a valid state `s` (under any
switch order) has exact length `lgsLengthFrom s`. -/
theorem length_eq_lgsLengthFrom_of_isMaximalLGSPlay {s : List ℕ} {len : ℕ}
    (hs : IsValidState s) (h : IsMaximalLGSPlay s len) : len = lgsLengthFrom s := by
  suffices hgen : ∀ m s len₁ len₂, monovariant s = m → IsValidState s →
      IsMaximalLGSPlay s len₁ → IsMaximalLGSPlay s len₂ → len₁ = len₂ from
    hgen (monovariant s) s len (lgsLengthFrom s) rfl hs h (exists_isMaximalLGSPlay s)
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s len₁ len₂ rfl hs_val ⟨t₁, hplay₁, hsink₁⟩ ⟨t₂, hplay₂, hsink₂⟩
    have hnt₁ : ¬ HasSwitch t₁ := fun ⟨p, u, hp⟩ ↦ hsink₁ u ⟨.switch, p, hp⟩
    have hnt₂ : ¬ HasSwitch t₂ := fun ⟨p, u, hp⟩ ↦ hsink₂ u ⟨.switch, p, hp⟩
    obtain ⟨len₁', hlen₁, hsort₁⟩ := lgsPlay_split_first_not_hasSwitch hs_val hplay₁ hnt₁
    obtain ⟨len₂', hlen₂, hsort₂⟩ := lgsPlay_split_first_not_hasSwitch hs_val hplay₂ hnt₂
    have hw_val : IsValidState (sortState s) := fun i hi ↦ hs_val i ((sortState_perm s).subset hi)
    have hnw : ¬ HasSwitch (sortState s) := by
      rw [hasSwitch_iff_not_pairwise hw_val]; exact fun hnpw ↦ hnpw (sortState_pairwise s)
    cases hsort₁ with
    | refl =>
      cases hsort₂ with
      | refl => omega
      | step hstep _ => exact False.elim (hsink₁ _ (isLGSStep_move hstep))
    | @step _ u₁ _ k₁ hstep₁ hrest₁ =>
      cases hsort₂ with
      | refl => exact False.elim (hsink₂ _ (isLGSStep_move hstep₁))
      | @step _ u₂ _ k₂ hstep₂ hrest₂ =>
        obtain rfl := isLGSStep_unique_of_not_hasSwitch hnw hstep₁ hstep₂
        have hu_val := isValidState_of_move hw_val (isLGSStep_move hstep₁)
        have hlt := monovariant_lt_of_move (isLGSStep_move hstep₁)
        have hle := monovariant_le_of_perm_of_pairwise hs_val
        have hk := ih (monovariant u₁) (by omega) u₁ k₁ k₂ rfl hu_val
          ⟨t₁, hrest₁, hsink₁⟩ ⟨t₂, hrest₂, hsink₂⟩
        omega

/-- Every maximal LGS play from `initialState n` has exact length `lgsLength n`. -/
theorem length_eq_lgsLength_of_isMaximalLGSPlay {n len : ℕ}
    (h : IsMaximalLGSPlay (initialState n) len) : len = lgsLength n :=
  length_eq_lgsLengthFrom_of_isMaximalLGSPlay (isValidState_initialState n) h

/-- The LGS play length `lgsLength n` never exceeds `maxGameLength n`. -/
theorem lgsLength_le_maxGameLength (n : ℕ) : lgsLength n ≤ maxGameLength n := by
  obtain ⟨t, hplay, -⟩ := exists_isMaximalLGSPlay (initialState n)
  exact (maxGameLength_characterization n).2 t (lgsLength n) (lgsPlay_play hplay)

end

end Papers.arxiv_2508_20222
