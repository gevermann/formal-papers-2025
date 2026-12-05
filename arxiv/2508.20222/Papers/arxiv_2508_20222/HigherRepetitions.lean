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

public import Papers.arxiv_2508_20222.LGS

/-!
# Repetitions in Higher-Index Terms under the Long Game Strategy

This module formalizes the lower/higher-index partition, the higher-repetition state invariant,
and the state-transition graph for `arXiv:2508.20222` (Section 1.2 and Section 3).

## Main declarations

- `Papers.arxiv_2508_20222.lowerTerms`, `higherTerms`, `eq_lowerTerms_append_higherTerms`:
  lower-index (`i ≤ 2`) and higher-index (`i ≥ 3`) subtuples.
- `Papers.arxiv_2508_20222.HigherRepState`, `HasHigherRepetition`, `hasHigherRepetition_unique`,
  `atMostOneRepetition_of_hasHigherRepetition`, `adj_eq_unique_of_hasHigherRepetition`:
  the four higher-repetition structural states and uniqueness of repeated terms.
- `Papers.arxiv_2508_20222.IsNormalizedLGSState`, `NormStep`, `LGSMacroStep`, `Fig1Adj`,
  `FullLGSHigherAdj`: normalized LGS states, normalization runs, macro-steps, and transition
  graphs.
- `Papers.arxiv_2508_20222.higher_repetitions_invariant`, `higherTerms_atMostOneRepetition`,
  `fig1Adj_of_lgsMacroStep_of_two_le_count`, `fullLGSHigherAdj_of_lgsMacroStep`: unconditional
  higher-repetition invariant (at most one repeated higher-index term) and transition theorems.

## Source correspondence

- `finilized.tex` (up to `\end{document}` at line 602):
  - Definition (Higher-Index Terms and Lower-Index Terms, lines 209-211): `lowerTerms`,
    `higherTerms`, `eq_lowerTerms_append_higherTerms`.
  - Lemma (`\label{lem:higher-repetitions}`, lines 213-228, proof lines 344-365):
    `HigherRepState`, `HasHigherRepetition`, `IsNormalizedLGSState`, `NormStep`, `LGSMacroStep`,
    `higher_repetitions_invariant`, `higherTerms_atMostOneRepetition`.
  - Figure (`\label{fig:higher-repetitions}`, lines 229-255): `Fig1Adj`, `FullLGSHigherAdj`,
    `fig1Adj_of_lgsMacroStep_of_two_le_count`, `fullLGSHigherAdj_of_lgsMacroStep`.

## Formalization Notes

In `finilized.tex` (`arXiv:2508.20222`), the proof of Lemma 1.9 (`\label{lem:higher-repetitions}`,
lines 346-365) assumes at line 349 that at least two consecutive $F_2$ terms are present
(`2 ≤ s.count 2`), under which the eight directed transitions in Figure 1
(`\label{fig:higher-repetitions}`, lines 229-255) are exact (`Fig1Adj`). In the endgame when
fewer than two copies of $F_2$ remain (`s.count 2 < 2`) and Priority 4 merges occur, two
additional transitions from `noRepetitions` also arise: `(noRepetitions, stateTwo)` (witnessed on
the LGS play from `initialState 10` at `[2, 3, 4] -> [4, 4]`) and `(noRepetitions, stateThree)`
(witnessed on the LGS play from `initialState 16` at `[3, 4, 5] -> [5, 5]`). Including these
two edges (`FullLGSHigherAdj`) makes the transition graph valid unconditionally, and the
invariant of at most one repeated higher-index term holds for all `n`.
-/

namespace Papers.arxiv_2508_20222

open Nat List

@[expose] public section

/-! ### Lower/higher-index partition and higher-repetition states -/

/-- Subtuple of lower-index terms `F_i` (`i ≤ 2`). -/
def lowerTerms (s : List ℕ) : List ℕ :=
  s.filter (fun x ↦ decide (x ≤ 2))

/-- Subtuple of higher-index terms `F_i` (`i ≥ 3`). -/
def higherTerms (s : List ℕ) : List ℕ :=
  s.filter (fun x ↦ decide (3 ≤ x))

theorem lowerTerms_def (s : List ℕ) :
    lowerTerms s = s.filter (fun x ↦ decide (x ≤ 2)) := rfl

theorem higherTerms_def (s : List ℕ) :
    higherTerms s = s.filter (fun x ↦ decide (3 ≤ x)) := rfl

@[simp, grind =] theorem lowerTerms_nil : lowerTerms [] = [] := rfl
@[simp, grind =] theorem higherTerms_nil : higherTerms [] = [] := rfl

@[simp] theorem mem_lowerTerms {s : List ℕ} {x : ℕ} : x ∈ lowerTerms s ↔ x ∈ s ∧ x ≤ 2 := by
  simp [lowerTerms]

@[simp] theorem mem_higherTerms {s : List ℕ} {x : ℕ} : x ∈ higherTerms s ↔ x ∈ s ∧ 3 ≤ x := by
  simp [higherTerms]

@[simp] theorem lowerTerms_append (u v : List ℕ) :
    lowerTerms (u ++ v) = lowerTerms u ++ lowerTerms v := by simp [lowerTerms]

@[simp] theorem higherTerms_append (u v : List ℕ) :
    higherTerms (u ++ v) = higherTerms u ++ higherTerms v := by simp [higherTerms]

private lemma higherTerms_eq_nil_of_forall {s : List ℕ} (h : ∀ x ∈ s, x ≤ 2) :
    higherTerms s = [] := by
  rw [higherTerms, List.filter_eq_nil_iff]
  intro x hx; have := h x hx; simp; omega

private lemma lowerTerms_eq_nil_of_forall {s : List ℕ} (h : ∀ x ∈ s, 3 ≤ x) :
    lowerTerms s = [] := by
  rw [lowerTerms, List.filter_eq_nil_iff]
  intro x hx; have := h x hx; simp; omega

private lemma higherTerms_eq_self_of_forall {s : List ℕ} (h : ∀ x ∈ s, 3 ≤ x) :
    higherTerms s = s := by
  rw [higherTerms, List.filter_eq_self]
  intro x hx; simp [h x hx]

/-- Every non-decreasing state splits cleanly into its lower-index and higher-index subtuples. -/
theorem eq_lowerTerms_append_higherTerms {s : List ℕ} (hpw : s.Pairwise (· ≤ ·)) :
    s = lowerTerms s ++ higherTerms s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    by_cases ha : a ≤ 2
    · have hl : lowerTerms (a :: t) = a :: lowerTerms t := by simp [lowerTerms, ha]
      have hh : higherTerms (a :: t) = higherTerms t := by
        simp [higherTerms, show ¬ (3 ≤ a) by omega]
      rw [hl, hh, List.cons_append, ← ih hpw.2]
    · have h3 : ∀ x ∈ a :: t, 3 ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx <;> [omega; exact le_trans (by omega) (hpw.1 x hx)]
      rw [lowerTerms_eq_nil_of_forall h3, higherTerms_eq_self_of_forall h3, List.nil_append]

private lemma higherTerms_append_of_bounds {low high : List ℕ}
    (hlow : ∀ x ∈ low, x ≤ 2) (hhigh : ∀ x ∈ high, 3 ≤ x) :
    higherTerms (low ++ high) = high := by
  rw [higherTerms_append, higherTerms_eq_nil_of_forall hlow, higherTerms_eq_self_of_forall hhigh,
    List.nil_append]

/-- The four structural repetition states for higher-index terms (`i ≥ 3`). -/
inductive HigherRepState : Type
  | noRepetitions
  | stateOne
  | stateTwo
  | stateThree
  deriving DecidableEq, Repr

/-- Characterization of the higher-index subtuple `h` in one of the four structural states:
no repetitions, repeated `F_3`, repeated `F_4`, or repeated `F_j` (`j ≥ 5`) separated from
preceding terms by at least `3`. -/
def HasHigherRepetition (h : List ℕ) : HigherRepState → Prop
  | .noRepetitions => (∀ x ∈ h, 3 ≤ x) ∧ h.Pairwise (· < ·)
  | .stateOne => ∃ rest, h = 3 :: 3 :: rest ∧ rest.Pairwise (· < ·) ∧ ∀ x ∈ rest, 4 ≤ x
  | .stateTwo => ∃ rest, h = 4 :: 4 :: rest ∧ rest.Pairwise (· < ·) ∧ ∀ x ∈ rest, 5 ≤ x
  | .stateThree => ∃ pre j post, 5 ≤ j ∧ pre.Pairwise (· < ·) ∧
      (∀ x ∈ pre, 3 ≤ x ∧ x + 3 ≤ j) ∧ h = pre ++ [j, j] ++ post ∧
      post.Pairwise (· < ·) ∧ (∀ x ∈ post, j + 1 ≤ x)

private lemma pairwise_lt_not_dup_pair {l : List ℕ} (hl : l.Pairwise (· < ·))
    {a : ℕ} (pre post : List ℕ) (heq : l = pre ++ [a, a] ++ post) : False := by
  subst heq
  rw [List.append_assoc, List.pairwise_append] at hl
  have := (List.pairwise_cons.mp hl.2.1).1 a (by simp)
  omega

private lemma not_cons_pair_eq_stateThree {a : ℕ} {rest pre post : List ℕ} {j : ℕ}
    (hj : a ≠ j) (hpre : pre.Pairwise (· < ·))
    (heq : a :: a :: rest = pre ++ [j, j] ++ post) : False := by
  cases pre with
  | nil =>
    simp only [List.nil_append] at heq
    exact hj (List.cons.inj heq).1
  | cons x pre' =>
    cases pre' with
    | nil =>
      simp only [List.cons_append, List.nil_append] at heq
      exact hj (List.cons.inj (List.cons.inj heq).2).1
    | cons y pre'' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have := (List.pairwise_cons.mp hpre).1 y (by simp)
      omega

/-- The higher-repetition state of a list `h` is unique whenever it exists. -/
theorem hasHigherRepetition_unique {h : List ℕ} {st₁ st₂ : HigherRepState}
    (h₁ : HasHigherRepetition h st₁) (h₂ : HasHigherRepetition h st₂) : st₁ = st₂ := by
  have not_np : ∀ {st}, HasHigherRepetition h .noRepetitions →
      HasHigherRepetition h st → st = .noRepetitions := by
    intro st ha hb
    cases st with
    | noRepetitions => rfl
    | stateOne =>
      rcases hb with ⟨r, rfl, -⟩; exact False.elim (pairwise_lt_not_dup_pair ha.2 [] r rfl)
    | stateTwo =>
      rcases hb with ⟨r, rfl, -⟩; exact False.elim (pairwise_lt_not_dup_pair ha.2 [] r rfl)
    | stateThree =>
      rcases hb with ⟨pre, j, post, -, -, -, rfl, -, -⟩
      exact False.elim (pairwise_lt_not_dup_pair ha.2 pre post rfl)
  cases st₁ <;> cases st₂
  · rfl
  · exact (not_np h₁ h₂).symm
  · exact (not_np h₁ h₂).symm
  · exact (not_np h₁ h₂).symm
  · exact not_np h₂ h₁
  · rfl
  · rcases h₁ with ⟨r₁, rfl, -⟩; rcases h₂ with ⟨r₂, heq, -⟩; simp at heq
  · rcases h₁ with ⟨r, rfl, -⟩; rcases h₂ with ⟨pre, j, post, hj, hp, -, heq, -, -⟩
    exact False.elim (not_cons_pair_eq_stateThree (by omega) hp heq)
  · exact not_np h₂ h₁
  · rcases h₁ with ⟨r₁, rfl, -⟩; rcases h₂ with ⟨r₂, heq, -⟩; simp at heq
  · rfl
  · rcases h₁ with ⟨r, rfl, -⟩; rcases h₂ with ⟨pre, j, post, hj, hp, -, heq, -, -⟩
    exact False.elim (not_cons_pair_eq_stateThree (by omega) hp heq)
  · exact not_np h₂ h₁
  · rcases h₂ with ⟨r, rfl, -⟩; rcases h₁ with ⟨pre, j, post, hj, hp, -, heq, -, -⟩
    exact False.elim (not_cons_pair_eq_stateThree (by omega) hp heq)
  · rcases h₂ with ⟨r, rfl, -⟩; rcases h₁ with ⟨pre, j, post, hj, hp, -, heq, -, -⟩
    exact False.elim (not_cons_pair_eq_stateThree (by omega) hp heq)
  · rfl

private lemma count_le_one_of_pairwise_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) (x : ℕ) :
    l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rw [List.count_cons]
    by_cases hxa : a = x
    · subst hxa
      have h0 : t.count a = 0 := List.count_eq_zero.mpr fun hm ↦ (hl.1 a hm).ne rfl
      simp [h0]
    · simp only [beq_false_of_ne hxa]
      exact ih hl.2

private lemma count_pair_cons_le {a : ℕ} {rest : List ℕ} (hpw : rest.Pairwise (· < ·))
    (hgt : ∀ x ∈ rest, a < x) (x : ℕ) :
    (a :: a :: rest).count x ≤ if x = a then 2 else 1 := by
  by_cases hxa : x = a
  · subst hxa
    have h0 : rest.count x = 0 := List.count_eq_zero.mpr fun hm ↦ (hgt x hm).ne rfl
    simp [h0]
  · simp only [List.count_cons, beq_false_of_ne (Ne.symm hxa), ite_eq_right hxa]
    exact count_le_one_of_pairwise_lt hpw x

/-- Every state satisfying `HasHigherRepetition` has multiplicity at most `2` for every index
and at most one repeated higher-index value. -/
theorem atMostOneRepetition_of_hasHigherRepetition {h : List ℕ} {st : HigherRepState}
    (hr : HasHigherRepetition h st) :
    (∀ x, h.count x ≤ 2) ∧ ∀ x y, 2 ≤ h.count x → 2 ≤ h.count y → x = y := by
  have hbound : ∃ j, ∀ x, h.count x ≤ if x = j then 2 else 1 := by
    cases st with
    | noRepetitions =>
      exact ⟨0, fun x ↦ le_trans (count_le_one_of_pairwise_lt hr.2 x) (by split_ifs <;> omega)⟩
    | stateOne =>
      rcases hr with ⟨rest, rfl, hpw, hrest⟩
      exact ⟨3, count_pair_cons_le hpw (fun x hx ↦ by have := hrest x hx; omega)⟩
    | stateTwo =>
      rcases hr with ⟨rest, rfl, hpw, hrest⟩
      exact ⟨4, count_pair_cons_le hpw (fun x hx ↦ by have := hrest x hx; omega)⟩
    | stateThree =>
      rcases hr with ⟨pre, j, post, -, hpre, hpreb, rfl, hpost, hpostb⟩
      refine ⟨j, fun x ↦ ?_⟩
      simp only [List.count_append, List.count_cons, List.count_nil]
      have h1 := count_le_one_of_pairwise_lt hpre x
      have h2 := count_le_one_of_pairwise_lt hpost x
      by_cases hxj : x = j
      · subst hxj
        have hp0 : pre.count x = 0 := List.count_eq_zero.mpr fun hm ↦ by
          have := (hpreb x hm).2; omega
        have hq0 : post.count x = 0 := List.count_eq_zero.mpr fun hm ↦ by
          have := hpostb x hm; omega
        simp [hp0, hq0]
      · simp only [beq_false_of_ne (Ne.symm hxj), ite_eq_right hxj, Bool.false_eq_true, ↓reduceIte]
        by_cases hxp : x ∈ pre
        · have hq0 : post.count x = 0 := List.count_eq_zero.mpr fun hm ↦ by
            have := (hpreb x hxp).2; have := hpostb x hm; omega
          omega
        · have hp0 : pre.count x = 0 := List.count_eq_zero.mpr hxp
          omega
  rcases hbound with ⟨j, hj⟩
  refine ⟨fun x ↦ by have := hj x; split_ifs at this <;> omega, fun x y hx hy ↦ ?_⟩
  have hcx := hj x; have hcy := hj y
  split_ifs at hcx hcy with h1 h2 <;> omega

private lemma adj_eq_pairwise_lt_false {l : List ℕ} (hl : l.Pairwise (· < ·)) {p : ℕ}
    (hp : p + 1 < l.length) (heq : l[p] = l[p + 1]) : False := by
  have := (List.pairwise_iff_getElem.mp hl) p (p + 1) (by omega) hp (by omega)
  omega

private lemma adj_eq_pair_cons_zero {a : ℕ} {rest : List ℕ} (hpw : rest.Pairwise (· < ·))
    (hgt : ∀ x ∈ rest, a < x) {p : ℕ} (hp : p + 1 < (a :: a :: rest).length)
    (heq : (a :: a :: rest)[p] = (a :: a :: rest)[p + 1]) : p = 0 := by
  match p with
  | 0 => rfl
  | 1 =>
    simp only [List.length_cons] at hp
    have hlt := hgt rest[0] (List.getElem_mem _)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at heq
    omega
  | k + 2 =>
    simp only [List.length_cons, List.getElem_cons_succ] at hp heq
    exact False.elim (adj_eq_pairwise_lt_false hpw (by omega) heq)

/-- At most one adjacent pair in `h` can be equal whenever `HasHigherRepetition h st` holds. -/
theorem adj_eq_unique_of_hasHigherRepetition {h : List ℕ} {st : HigherRepState}
    (hr : HasHigherRepetition h st) {p q : ℕ} (hp : p + 1 < h.length) (hq : q + 1 < h.length)
    (hep : h[p] = h[p + 1]) (heq : h[q] = h[q + 1]) : p = q := by
  cases st with
  | noRepetitions => exact False.elim (adj_eq_pairwise_lt_false hr.2 hp hep)
  | stateOne =>
    rcases hr with ⟨rest, rfl, hpw, hrest⟩
    have hgt : ∀ x ∈ rest, 3 < x := fun x hx ↦ by have := hrest x hx; omega
    exact (adj_eq_pair_cons_zero hpw hgt hp hep).trans
      (adj_eq_pair_cons_zero hpw hgt hq heq).symm
  | stateTwo =>
    rcases hr with ⟨rest, rfl, hpw, hrest⟩
    have hgt : ∀ x ∈ rest, 4 < x := fun x hx ↦ by have := hrest x hx; omega
    exact (adj_eq_pair_cons_zero hpw hgt hp hep).trans
      (adj_eq_pair_cons_zero hpw hgt hq heq).symm
  | stateThree =>
    rcases hr with ⟨pre, j, post, -, hpre, hpreb, rfl, hpost, hpostb⟩
    have h1 : (pre ++ [j]).Pairwise (· < ·) := List.pairwise_append.mpr
      ⟨hpre, List.pairwise_singleton _ _, fun x hx y hy ↦ by
        simp only [List.mem_singleton] at hy; subst hy; have := (hpreb x hx).2; omega⟩
    have h2 : (j :: post).Pairwise (· < ·) := List.pairwise_cons.mpr
      ⟨fun y hy ↦ by have := hpostb y hy; omega, hpost⟩
    have hpos : ∀ r, r + 1 < (pre ++ [j, j] ++ post).length →
        (pre ++ [j, j] ++ post)[r]! = (pre ++ [j, j] ++ post)[r + 1]! → r = pre.length := by
      intro r hr hreq!
      have heq_split : pre ++ [j, j] ++ post = (pre ++ [j]) ++ (j :: post) := by
        simp [List.append_assoc]
      rw [heq_split] at hreq! hr
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1' : ((pre ++ [j]) ++ (j :: post))[r]! = (pre ++ [j])[r]'(by simp; omega) := by
          rw [getElem!_pos ((pre ++ [j]) ++ (j :: post)) r (by simp at hr ⊢; omega),
            List.getElem_append_left (by simp; omega)]
        have h2' : ((pre ++ [j]) ++ (j :: post))[r + 1]! =
            (pre ++ [j])[r + 1]'(by simp; omega) := by
          rw [getElem!_pos ((pre ++ [j]) ++ (j :: post)) (r + 1) hr,
            List.getElem_append_left (by simp; omega)]
        have hl := (List.pairwise_iff_getElem.mp h1) r (r + 1) (by simp; omega)
          (by simp; omega) (by omega)
        omega
      · have hlen : (pre ++ [j]).length ≤ r := by simp; omega
        have hrlen : r + 1 - (pre ++ [j]).length < (j :: post).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hr ⊢; omega
        have h1' : ((pre ++ [j]) ++ (j :: post))[r]! =
            (j :: post)[r - (pre ++ [j]).length]'(by omega) := by
          rw [getElem!_pos ((pre ++ [j]) ++ (j :: post)) r (by omega),
            List.getElem_append_right hlen]
        have h2' : ((pre ++ [j]) ++ (j :: post))[r + 1]! =
            (j :: post)[r + 1 - (pre ++ [j]).length]'hrlen := by
          rw [getElem!_pos ((pre ++ [j]) ++ (j :: post)) (r + 1) hr,
            List.getElem_append_right (by omega)]
        have hl := (List.pairwise_iff_getElem.mp h2) (r - (pre ++ [j]).length)
          (r - (pre ++ [j]).length + 1) (by omega) (by omega) (by omega)
        have hidx : (j :: post)[r + 1 - (pre ++ [j]).length]'hrlen =
            (j :: post)[r - (pre ++ [j]).length + 1]'(by omega) := by
          congr 1; simp; omega
        omega
    exact (hpos p hp (by rw [getElem!_pos (pre ++ [j, j] ++ post) p (by omega),
      getElem!_pos (pre ++ [j, j] ++ post) (p + 1) hp, hep])).trans
      (hpos q hq (by rw [getElem!_pos (pre ++ [j, j] ++ post) q (by omega),
      getElem!_pos (pre ++ [j, j] ++ post) (q + 1) hq, heq])).symm

/-! ### Normalized LGS states, macro-steps, and higher-repetition transition graph -/

/-- Normalized LGS state: valid, non-decreasing (no `switch` moves), and free of adjacent
`1`s (no `mergeOnes` moves). -/
def IsNormalizedLGSState (s : List ℕ) : Prop :=
  IsValidState s ∧ s.Pairwise (· ≤ ·) ∧ ¬ (∃ p t, StepAt .mergeOnes p s t)

/-- Normalization phase under LGS: steps through Priority-1 `switch` and Priority-2 `mergeOnes`
moves until reaching the first normalized state. -/
inductive NormStep : List ℕ → List ℕ → ℕ → Prop
  | done {s : List ℕ} (hs : IsNormalizedLGSState s) : NormStep s s 0
  | step {s u t : List ℕ} {len : ℕ} (hns : ¬ IsNormalizedLGSState s)
      (hstep : IsLGSStep s u) (hrest : NormStep u t len) : NormStep s t (len + 1)

/-- Normalized-to-normalized LGS macro-step: one non-normalization LGS step from a normalized
state `s` followed by normalization to the first subsequent normalized state `t`. -/
def LGSMacroStep (s t : List ℕ) : Prop :=
  IsNormalizedLGSState s ∧ ∃ u len, IsLGSStep s u ∧ NormStep u t len

/-- Directed adjacency relation for the eight transitions in the higher-repetition state-transition
diagram. -/
def Fig1Adj : HigherRepState → HigherRepState → Prop
  | .noRepetitions, .noRepetitions => True
  | .noRepetitions, .stateOne => True
  | .stateOne, .noRepetitions => True
  | .stateOne, .stateTwo => True
  | .stateTwo, .noRepetitions => True
  | .stateTwo, .stateThree => True
  | .stateThree, .noRepetitions => True
  | .stateThree, .stateThree => True
  | _, _ => False

/-- Complete directed adjacency relation for higher-repetition state transitions along all
normalized LGS macro-steps, extending `Fig1Adj` with `(noRepetitions, stateTwo)` and
`(noRepetitions, stateThree)`. -/
def FullLGSHigherAdj (a b : HigherRepState) : Prop :=
  Fig1Adj a b ∨ (a = .noRepetitions ∧ (b = .stateTwo ∨ b = .stateThree))

private lemma isNormalized_iff_not_sw_mo {s : List ℕ} (hs : IsValidState s) :
    IsNormalizedLGSState s ↔ ¬ HasSwitch s ∧ ¬ HasMergeOnes s := by
  simp only [IsNormalizedLGSState, hasSwitch_iff_not_pairwise hs, not_not, hasMergeOnes_iff]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hs, h.1, h.2⟩⟩

private lemma pairwise_le_one_two_eq {l : List ℕ} (hpw : l.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ l, x = 1 ∨ x = 2) :
    l = List.replicate (l.count 1) 1 ++ List.replicate (l.count 2) 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    have ha := hb a (List.mem_cons_self ..)
    have htb : ∀ x ∈ t, x = 1 ∨ x = 2 := fun x hx ↦ hb x (List.mem_cons_of_mem a hx)
    have iht := ih hpw.2 htb
    rcases ha with rfl | rfl
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2),
        List.replicate_succ, List.cons_append]
      congr 1
    · have ht2 : ∀ x ∈ t, x = 2 := fun x hx ↦ by
        rcases htb x hx with h1 | h2
        · have := hpw.1 x hx; omega
        · exact h2
      have hc1 : t.count 1 = 0 := List.count_eq_zero.mpr (fun hm ↦ by have := ht2 1 hm; omega)
      simp only [List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), List.count_cons_self, hc1,
        List.replicate_zero, List.nil_append, List.replicate_succ] at iht ⊢
      congr 1

private lemma normalized_lowerTerms_decomp {s : List ℕ} (hnorm : IsNormalizedLGSState s) :
    s.count 1 ≤ 1 ∧
      lowerTerms s = List.replicate (s.count 1) 1 ++ List.replicate (s.count 2) 2 := by
  have hlow_pw : (lowerTerms s).Pairwise (· ≤ ·) := hnorm.2.1.filter _
  have hlow_b : ∀ x ∈ lowerTerms s, x = 1 ∨ x = 2 := fun x hx ↦ by
    rw [mem_lowerTerms] at hx; have := hnorm.1 x hx.1; omega
  have hdec := pairwise_le_one_two_eq hlow_pw hlow_b
  have hc1_eq : (lowerTerms s).count 1 = s.count 1 := by simp [lowerTerms, List.count_filter]
  have hc2_eq : (lowerTerms s).count 2 = s.count 2 := by simp [lowerTerms, List.count_filter]
  rw [hc1_eq, hc2_eq] at hdec
  have hc1_le : s.count 1 ≤ 1 := by
    by_contra hgt
    obtain ⟨k, hk⟩ : ∃ k, s.count 1 = k + 2 := ⟨s.count 1 - 2, by omega⟩
    have hs_eq : s = [] ++ [1, 1] ++ (List.replicate k 1 ++ List.replicate (s.count 2) 2 ++
        higherTerms s) := by
      conv_lhs => rw [eq_lowerTerms_append_higherTerms hnorm.2.1, hdec, hk,
        show k + 2 = 2 + k by omega, List.replicate_add]
      simp [List.replicate_succ, List.append_assoc]
    exact hnorm.2.2 ⟨0, [] ++ [2] ++ (List.replicate k 1 ++ List.replicate (s.count 2) 2 ++
        higherTerms s), ⟨[], _, rfl, hs_eq, rfl⟩⟩
  exact ⟨hc1_le, hdec⟩

private lemma step_le_two_of_not_normalized {s v : List ℕ} (hs : IsValidState s)
    (hns : ¬ IsNormalizedLGSState s) (hle : ∀ x ∈ s, x ≤ 2) (hstep : IsLGSStep s v) :
    ∀ y ∈ v, y ≤ 2 := by
  have hsw_or_mo : HasSwitch s ∨ HasMergeOnes s := by
    by_contra hnone; rw [not_or] at hnone
    exact hns ((isNormalized_iff_not_sw_mo hs).mpr hnone)
  rcases hstep with ⟨p, hsw⟩ | ⟨-, p, hmo, -⟩ | ⟨hnsw, hnmo, -⟩ | ⟨hnsw, hnmo, -⟩
  · rcases hsw with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
    intro y hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (hy | rfl | rfl) | hy
    · exact hle y (by simp [hy])
    · exact hle _ (by simp)
    · exact hle _ (by simp)
    · exact hle y (by simp [hy])
  · rcases hmo with ⟨pre, post, -, rfl, rfl⟩
    intro y hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (hy | rfl) | hy
    · exact hle y (by simp [hy])
    · omega
    · exact hle y (by simp [hy])
  · rcases hsw_or_mo with h | h <;> [exact False.elim (hnsw h); exact False.elim (hnmo h)]
  · rcases hsw_or_mo with h | h <;> [exact False.elim (hnsw h); exact False.elim (hnmo h)]

private lemma sortState_append_high {low high : List ℕ}
    (hlow : ∀ x ∈ low, x ≤ 2) (hhigh3 : ∀ x ∈ high, 3 ≤ x) (hhighpw : high.Pairwise (· ≤ ·)) :
    sortState (low ++ high) = sortState low ++ high := by
  symm
  refine eq_sortState_of_perm_of_pairwise ((sortState_perm low).append_right high) ?_
  rw [List.pairwise_append]
  refine ⟨sortState_pairwise low, hhighpw, fun a ha b hb ↦ ?_⟩
  have ha2 := hlow a ((sortState_perm low).subset ha)
  have hb3 := hhigh3 b hb; omega

private lemma perm_of_stepAt_switch {p : ℕ} {s u : List ℕ} (h : StepAt .switch p s u) : u ~ s := by
  rcases h with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
  simpa [List.append_assoc] using (List.Perm.swap i j post).append_left pre

private lemma normStep_append_eq_higherTerms {u low high t : List ℕ} {len : ℕ}
    (hperm : u ~ low ++ high) (hval : IsValidState low) (hlow : ∀ x ∈ low, x ≤ 2)
    (hc1 : low.count 1 ≤ 2) (hhigh3 : ∀ x ∈ high, 3 ≤ x) (hhighpw : high.Pairwise (· ≤ ·))
    (hnorm : NormStep u t len) :
    higherTerms t = high := by
  suffices hgen : ∀ {u t len}, NormStep u t len → u ~ low ++ high → higherTerms t = high from
    hgen hnorm hperm
  intro u₀ t₀ len₀ hnorm₀
  induction hnorm₀ with
  | done hu_norm =>
    intro hpm
    have heq := eq_sortState_of_perm_of_pairwise hpm hu_norm.2.1
    rw [sortState_append_high hlow hhigh3 hhighpw] at heq
    rw [heq]
    exact higherTerms_append_of_bounds
      (fun x hx ↦ hlow x ((sortState_perm low).subset hx)) hhigh3
  | @step u₀ v₀ t₀ len₁ hns hstep hrest ih =>
    intro hpm
    have hval_u : IsValidState u₀ := fun x hx ↦ by
      rcases List.mem_append.mp (hpm.subset hx) with hl | hh
      · exact hval x hl
      · exact le_trans (by omega) (hhigh3 x hh)
    by_cases hsw : HasSwitch u₀
    · have hsw_step : ∃ p, StepAt .switch p u₀ v₀ := by
        rcases hstep with ⟨p, hp⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨p, hp⟩
        · exact False.elim (h hsw)
        · exact False.elim (h hsw)
        · exact False.elim (h hsw)
      exact ih ((perm_of_stepAt_switch hsw_step.choose_spec).trans hpm)
    · have hpw : u₀.Pairwise (· ≤ ·) := by rwa [hasSwitch_iff_not_pairwise hval_u, not_not] at hsw
      have hueq : u₀ = sortState low ++ high := by
        rw [← sortState_append_high hlow hhigh3 hhighpw]
        exact eq_sortState_of_perm_of_pairwise hpm hpw
      have hmo : HasMergeOnes u₀ := by
        by_contra hnmo; exact hns ((isNormalized_iff_not_sw_mo hval_u).mpr ⟨hsw, hnmo⟩)
      have hslow_b : ∀ x ∈ sortState low, x = 1 ∨ x = 2 := fun x hx ↦ by
        have hx' := (sortState_perm low).subset hx
        have := hval x hx'; have := hlow x hx'; omega
      have hslow_eq := pairwise_le_one_two_eq (sortState_pairwise low) hslow_b
      rw [(sortState_perm low).count_eq 1, (sortState_perm low).count_eq 2] at hslow_eq
      have hc1_eq_two : low.count 1 = 2 := by
        by_contra hne
        have hnmo : ¬ HasMergeOnes u₀ := by
          rintro ⟨p, w, hp⟩
          rcases hp with ⟨pre, post, -, hs_eq, -⟩
          rw [hueq, hslow_eq] at hs_eq
          have hcnt := congrArg (List.count 1) hs_eq
          have hch : high.count 1 = 0 :=
            List.count_eq_zero.mpr (fun hm ↦ by have := hhigh3 1 hm; omega)
          simp only [List.count_append, List.count_replicate, List.count_cons,
            List.count_nil, beq_self_eq_true, ↓reduceIte, hch] at hcnt
          have h21 : (if (2 : ℕ) == 1 then low.count 2 else 0) = 0 := by simp
          rw [h21] at hcnt; omega
        exact hnmo hmo
      have hs_eq' : u₀ = [] ++ [1, 1] ++ (List.replicate (low.count 2) 2 ++ high) := by
        rw [hueq, hslow_eq, hc1_eq_two]; simp [List.replicate_succ]
      have hstep0 : IsLGSStep u₀ ([2] ++ (List.replicate (low.count 2) 2 ++ high)) :=
        Or.inr (Or.inl ⟨hsw, 0, ⟨[], _, rfl, hs_eq', rfl⟩,
          fun p' _ _ ↦ Nat.zero_le p'⟩)
      obtain rfl := isLGSStep_unique_of_not_hasSwitch hsw hstep hstep0
      have hv₀_norm : IsNormalizedLGSState ([2] ++ (List.replicate (low.count 2) 2 ++ high)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [List.singleton_append, List.mem_cons, List.mem_append,
            List.mem_replicate] at hx
          rcases hx with rfl | ⟨-, rfl⟩ | hx
          · omega
          · omega
          · exact le_trans (by omega) (hhigh3 x hx)
        · simp only [List.singleton_append, List.pairwise_cons, List.mem_append, List.mem_replicate]
          refine ⟨fun x hx ↦ ?_, List.pairwise_append.mpr
            ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hhighpw, fun a ha b hb ↦ ?_⟩⟩
          · rcases hx with ⟨-, rfl⟩ | hx <;> [exact le_rfl; exact le_trans (by omega) (hhigh3 x hx)]
          · rcases List.mem_replicate.mp ha with ⟨-, rfl⟩; exact le_trans (by omega) (hhigh3 b hb)
        · rintro ⟨p, w, hp⟩
          rcases hp with ⟨pre, post, -, hs_eq, -⟩
          have h1mem : 1 ∈ [2] ++ (List.replicate (low.count 2) 2 ++ high) := by rw [hs_eq]; simp
          simp only [List.singleton_append, List.mem_cons, List.mem_append,
            List.mem_replicate] at h1mem
          rcases h1mem with h1 | ⟨-, h1⟩ | h1
          · omega
          · omega
          · have := hhigh3 1 h1; omega
      cases hrest with
      | done =>
        exact higherTerms_append_of_bounds (fun x hx ↦ by
          rcases List.mem_replicate.mp hx with ⟨-, rfl⟩; omega) hhigh3
      | step hns' _ _ => exact False.elim (hns' hv₀_norm)

private lemma split_rightmost_of_tail_strict {pre₀ post₀ : List ℕ} {a : ℕ}
    (hhead : ∀ y ∈ post₀, a < y) (htail : post₀.Pairwise (· < ·))
    {q : ℕ} {t' : List ℕ} (hq : IsSplitAt q (pre₀ ++ [a, a] ++ post₀) t') :
    q ≤ pre₀.length := by
  have hpair : ∃ b, (pre₀ ++ [a, a] ++ post₀)[q]! = b ∧
      (pre₀ ++ [a, a] ++ post₀)[q + 1]! = b ∧ q + 1 < (pre₀ ++ [a, a] ++ post₀).length := by
    rcases hq with hq | hq
    · rcases hq with ⟨p₁, q₁, b, -, rfl, hs, -⟩
      exact ⟨b, by conv_lhs => rw [hs]; simp [List.append_assoc],
        by conv_lhs => rw [hs]; simp [List.append_assoc], by rw [hs]; simp⟩
    · rcases hq with ⟨p₁, q₁, rfl, hs, -⟩
      exact ⟨2, by conv_lhs => rw [hs]; simp [List.append_assoc],
        by conv_lhs => rw [hs]; simp [List.append_assoc], by rw [hs]; simp⟩
  rcases hpair with ⟨b, hq1, hq2, hlt⟩
  by_contra hgt
  have hdrop : pre₀ ++ [a, a] ++ post₀ = (pre₀ ++ [a]) ++ (a :: post₀) := by
    simp [List.append_assoc]
  have hapw : (a :: post₀).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hhead, htail⟩
  rw [hdrop] at hq1 hq2 hlt
  have h1 := getElem!_pos ((pre₀ ++ [a]) ++ (a :: post₀)) q (by simp at hlt ⊢; omega)
  have h2 := getElem!_pos ((pre₀ ++ [a]) ++ (a :: post₀)) (q + 1) (by simp at hlt ⊢; omega)
  rw [h1, List.getElem_append_right (by simp; omega)] at hq1
  rw [h2, List.getElem_append_right (by simp; omega)] at hq2
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hlt hq1 hq2
  have hidx : (a :: post₀)[q + 1 - (pre₀.length + 1)]'(by simp; omega) =
      (a :: post₀)[q - (pre₀.length + 1) + 1]'(by simp; omega) := by
    congr 1; omega
  have hlt' := (List.pairwise_iff_getElem.mp hapw) (q - (pre₀.length + 1))
    (q - (pre₀.length + 1) + 1) (by simp; omega) (by simp; omega) (by omega)
  omega

private lemma isLGSStep_eq_of_isSplitAt_max {s u₀ u : List ℕ} {p : ℕ}
    (hnorm : IsNormalizedLGSState s) (hsp : IsSplitAt p s u₀)
    (hmax : ∀ q t', IsSplitAt q s t' → q ≤ p) (hstep : IsLGSStep s u) : u = u₀ := by
  obtain ⟨hnsw, hnmo⟩ := (isNormalized_iff_not_sw_mo hnorm.1).mp hnorm
  exact isLGSStep_unique_of_not_hasSwitch hnsw hstep
    (Or.inr (Or.inr (Or.inl ⟨hnsw, hnmo, p, hsp, hmax⟩)))

private lemma hasHigherRepetition_cons_split {a : ℕ} (ha : 3 ≤ a) {rest : List ℕ}
    (hpw : rest.Pairwise (· < ·)) (hle : ∀ x ∈ rest, a ≤ x) :
    HasHigherRepetition (a :: rest) .noRepetitions ∨
    (a = 3 ∧ HasHigherRepetition (a :: rest) .stateOne) ∨
    (a = 4 ∧ HasHigherRepetition (a :: rest) .stateTwo) ∨
    (5 ≤ a ∧ HasHigherRepetition (a :: rest) .stateThree) := by
  cases rest with
  | nil => exact Or.inl ⟨fun x hx ↦ by simp at hx; omega, List.pairwise_singleton _ _⟩
  | cons b rest' =>
    have hb := hle b (List.mem_cons_self ..)
    rcases Nat.lt_or_eq_of_le hb with hlt | rfl
    · refine Or.inl ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpw⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx <;> [exact ha; exact le_trans ha (hle x hx)]
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt
        · exact lt_trans hlt ((List.pairwise_cons.mp hpw).1 x hx)
    · rw [List.pairwise_cons] at hpw
      rcases (by omega : a = 3 ∨ a = 4 ∨ 5 ≤ a) with rfl | rfl | ha5
      · exact Or.inr (Or.inl ⟨rfl, ⟨rest', rfl, hpw.2, fun x hx ↦ by have := hpw.1 x hx; omega⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨rest', rfl, hpw.2,
          fun x hx ↦ by have := hpw.1 x hx; omega⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ha5, ⟨[], a, rest', ha5, List.Pairwise.nil,
          fun _ hx ↦ by simp at hx, rfl, hpw.2, fun x hx ↦ by have := hpw.1 x hx; omega⟩⟩))

private lemma hasHigherRepetition_append_tail {pre post : List ℕ} {j : ℕ}
    (hj : 5 ≤ j) (hpre : pre.Pairwise (· < ·)) (hpreb : ∀ x ∈ pre, 3 ≤ x ∧ x + 3 ≤ j)
    (hpost : post.Pairwise (· < ·)) (hpostb : ∀ y ∈ post, j ≤ y) :
    HasHigherRepetition (pre ++ [j] ++ post) .noRepetitions ∨
    HasHigherRepetition (pre ++ [j] ++ post) .stateThree := by
  have hpre_j : (pre ++ [j]).Pairwise (· < ·) := List.pairwise_append.mpr
    ⟨hpre, List.pairwise_singleton _ _, fun a ha b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; have := (hpreb a ha).2; omega⟩
  have h3 : ∀ y ∈ pre ++ [j] ++ post, 3 ≤ y := fun y hy ↦ by
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | rfl) | hy
    · exact (hpreb y hy).1
    · omega
    · exact le_trans (by omega) (hpostb y hy)
  cases post with
  | nil => exact Or.inl ⟨fun y hy ↦ h3 y (by simpa using hy), by simpa using hpre_j⟩
  | cons b post' =>
    rcases Nat.lt_or_eq_of_le (hpostb b (List.mem_cons_self ..)) with hlt | rfl
    · refine Or.inl ⟨h3, ?_⟩
      rw [List.pairwise_append]
      refine ⟨hpre_j, hpost, fun a ha y hy ↦ ?_⟩
      have haj : a ≤ j := by
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · have := (hpreb a ha).2; omega
        · exact le_rfl
      have hyb : b ≤ y := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpost).1 y hy)
      omega
    · rw [List.pairwise_cons] at hpost
      exact Or.inr ⟨pre, j, post', hj, hpre, hpreb, by simp [List.append_assoc], hpost.2,
        fun y hy ↦ by have := hpost.1 y hy; omega⟩

private lemma macroStep_pair_head {s u t low rest : List ℕ} {len i : ℕ}
    (hnorm : IsNormalizedLGSState s) (hi : i = 3 ∨ i = 4)
    (hs_eq : s = low ++ [i, i] ++ rest) (hlow_val : IsValidState low)
    (hlow_le2 : ∀ x ∈ low, x ≤ 2) (hlow_c1 : low.count 1 ≤ 1)
    (hrest : ∀ x ∈ rest, i + 1 ≤ x) (hpw : rest.Pairwise (· < ·))
    (hstep : IsLGSStep s u) (hnormStep : NormStep u t len) :
    higherTerms t = (i + 1) :: rest := by
  have hsp : IsSplitAt low.length s ((low ++ [i - 2]) ++ ((i + 1) :: rest)) := by
    refine Or.inl ⟨low, rest, i, by omega, rfl, hs_eq, ?_⟩
    simp [List.append_assoc]
  have hmax : ∀ q t', IsSplitAt q s t' → q ≤ low.length := by
    intro q t' hq
    rw [hs_eq] at hq
    exact split_rightmost_of_tail_strict (pre₀ := low) (a := i)
      (fun y hy ↦ by have := hrest y hy; omega) hpw hq
  obtain rfl := isLGSStep_eq_of_isSplitAt_max hnorm hsp hmax hstep
  have hhigh_pw : ((i + 1) :: rest).Pairwise (· ≤ ·) := List.pairwise_cons.mpr
    ⟨fun x hx ↦ hrest x hx, hpw.imp le_of_lt⟩
  have hhigh_3 : ∀ x ∈ (i + 1) :: rest, 3 ≤ x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx <;> [omega; exact le_trans (by omega) (hrest x hx)]
  refine normStep_append_eq_higherTerms (List.Perm.refl _) ?_ ?_
    (by simp [List.count_append, List.count_cons]; split_ifs <;> omega) hhigh_3 hhigh_pw hnormStep
  · intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact hlow_val x hx
    · simp at hx; omega
  · intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact hlow_le2 x hx
    · simp at hx; omega

private lemma lgsMacroStep_higherRep_transition {s t : List ℕ} {st : HigherRepState}
    (hm : LGSMacroStep s t) (hr : HasHigherRepetition (higherTerms s) st) :
    ∃ st', HasHigherRepetition (higherTerms t) st' ∧
      (2 ≤ s.count 2 → Fig1Adj st st') ∧ FullLGSHigherAdj st st' := by
  rcases hm with ⟨hnorm, u, len, hstep, hnormStep⟩
  obtain ⟨hc1, hlow_eq⟩ := normalized_lowerTerms_decomp hnorm
  let low := lowerTerms s
  let high₀ := higherTerms s
  have hlow_val : IsValidState low := fun x hx ↦ hnorm.1 x (mem_lowerTerms.mp hx).1
  have hlow_le2 : ∀ x ∈ low, x ≤ 2 := fun x hx ↦ (mem_lowerTerms.mp hx).2
  have hlow_c1 : low.count 1 ≤ 1 := by
    have : low.count 1 = s.count 1 := by simp [low, lowerTerms, List.count_filter]
    omega
  have hs_eq : s = low ++ high₀ := eq_lowerTerms_append_higherTerms hnorm.2.1
  cases st with
  | stateOne =>
    rcases hr with ⟨rest, hhr, hpw, hrest⟩
    have hs_eq' : s = low ++ [3, 3] ++ rest := by
      change high₀ = 3 :: 3 :: rest at hhr
      rw [hs_eq, hhr]; simp [List.append_assoc]
    have ht_eq := macroStep_pair_head hnorm (Or.inl rfl) hs_eq' hlow_val hlow_le2 hlow_c1
      hrest hpw hstep hnormStep
    rw [ht_eq]
    rcases hasHigherRepetition_cons_split (a := 4) (by omega) hpw hrest with h | h | h | h
    · exact ⟨.noRepetitions, h, fun _ ↦ trivial, Or.inl trivial⟩
    · omega
    · exact ⟨.stateTwo, h.2, fun _ ↦ trivial, Or.inl trivial⟩
    · omega
  | stateTwo =>
    rcases hr with ⟨rest, hhr, hpw, hrest⟩
    have hs_eq' : s = low ++ [4, 4] ++ rest := by
      change high₀ = 4 :: 4 :: rest at hhr
      rw [hs_eq, hhr]; simp [List.append_assoc]
    have ht_eq := macroStep_pair_head hnorm (Or.inr rfl) hs_eq' hlow_val hlow_le2 hlow_c1
      hrest hpw hstep hnormStep
    rw [ht_eq]
    rcases hasHigherRepetition_cons_split (a := 5) (by omega) hpw hrest with h | h | h | h
    · exact ⟨.noRepetitions, h, fun _ ↦ trivial, Or.inl trivial⟩
    · omega
    · omega
    · exact ⟨.stateThree, h.2, fun _ ↦ trivial, Or.inl trivial⟩
  | stateThree =>
    rcases hr with ⟨pre, j, post, hj, hpre, hpreb, hhr, hpost, hpostb⟩
    change high₀ = pre ++ [j, j] ++ post at hhr
    have hsp : IsSplitAt (low ++ pre).length s
        (low ++ (pre ++ [j - 2, j + 1] ++ post)) := by
      refine Or.inl ⟨low ++ pre, post, j, by omega, rfl, ?_, ?_⟩
      · rw [hs_eq, hhr]; simp [List.append_assoc]
      · simp [List.append_assoc]
    have hmax : ∀ q t', IsSplitAt q s t' → q ≤ (low ++ pre).length := by
      intro q t' hq
      rw [hs_eq, hhr] at hq
      exact split_rightmost_of_tail_strict (pre₀ := low ++ pre) (a := j)
        (fun y hy ↦ by have := hpostb y hy; omega) hpost (by simpa [List.append_assoc] using hq)
    obtain rfl := isLGSStep_eq_of_isSplitAt_max hnorm hsp hmax hstep
    have hhigh_pw : (pre ++ [j - 2, j + 1] ++ post).Pairwise (· ≤ ·) := by
      rw [List.append_assoc, List.pairwise_append]
      refine ⟨hpre.imp le_of_lt, ?_, fun a ha b hb ↦ ?_⟩
      · change ((j - 2) :: (j + 1) :: post).Pairwise (· ≤ ·)
        rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ le_trans (by omega) (hpostb x hx), hpost.imp le_of_lt⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact le_trans (by omega) (hpostb x hx)
      · have ha3 := (hpreb a ha).2
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · have := hpostb b hb; omega
    have hhigh_3 : ∀ x ∈ pre ++ [j - 2, j + 1] ++ post, 3 ≤ x := fun x hx ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (hx | rfl | rfl) | hx
      · exact (hpreb x hx).1
      · omega
      · omega
      · exact le_trans (by omega) (hpostb x hx)
    have ht_eq := normStep_append_eq_higherTerms (List.Perm.refl _) hlow_val hlow_le2
      (by omega) hhigh_3 hhigh_pw hnormStep
    rw [ht_eq]
    have hpre2_pw : (pre ++ [j - 2]).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨hpre, List.pairwise_singleton _ _, fun a ha x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; have := (hpreb a ha).2; omega⟩
    have htail := hasHigherRepetition_append_tail (pre := pre ++ [j - 2]) (j := j + 1)
      (by omega) hpre2_pw (fun x hx ↦ by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hpreb x hx).1, by have := (hpreb x hx).2; omega⟩
        · simp only [List.mem_singleton] at hx; subst hx; omega) hpost hpostb
    simp only [List.append_assoc, List.cons_append, List.nil_append] at htail ⊢
    rcases htail with h | h
    · exact ⟨.noRepetitions, h, fun _ ↦ trivial, Or.inl trivial⟩
    · exact ⟨.stateThree, h, fun _ ↦ trivial, Or.inl trivial⟩
  | noRepetitions =>
    by_cases hc2 : 2 ≤ s.count 2
    · obtain ⟨k₂, hk₂⟩ : ∃ k₂, s.count 2 = k₂ + 2 := ⟨s.count 2 - 2, by omega⟩
      let preLow := List.replicate (s.count 1) 1 ++ List.replicate k₂ 2
      have hlow_rep : low = preLow ++ [2, 2] := by
        change lowerTerms s = preLow ++ [2, 2]
        rw [hlow_eq, hk₂, List.replicate_add]
        simp [preLow, List.replicate_succ, List.append_assoc]
      have hsp : IsSplitAt preLow.length s ((preLow ++ [1]) ++ (3 :: high₀)) := by
        refine Or.inr ⟨preLow, high₀, rfl, ?_, ?_⟩
        · rw [hs_eq, hlow_rep, List.append_assoc]
        · simp [List.append_assoc]
      have hmax : ∀ q t', IsSplitAt q s t' → q ≤ preLow.length := by
        intro q t' hq
        rw [hs_eq, hlow_rep] at hq
        exact split_rightmost_of_tail_strict (pre₀ := preLow) (a := 2)
          (fun y hy ↦ by have := hr.1 y hy; omega) hr.2 (by simpa [List.append_assoc] using hq)
      obtain rfl := isLGSStep_eq_of_isSplitAt_max hnorm hsp hmax hstep
      have hhigh_pw : (3 :: high₀).Pairwise (· ≤ ·) := List.pairwise_cons.mpr
        ⟨fun x hx ↦ hr.1 x hx, hr.2.imp le_of_lt⟩
      have hhigh_3 : ∀ x ∈ 3 :: high₀, 3 ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx <;> [exact le_rfl; exact hr.1 x hx]
      have hpl_val : IsValidState (preLow ++ [1]) := fun x hx ↦ by
        simp only [preLow, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with (⟨-, rfl⟩ | ⟨-, rfl⟩) | rfl <;> omega
      have hpl_le2 : ∀ x ∈ preLow ++ [1], x ≤ 2 := fun x hx ↦ by
        simp only [preLow, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with (⟨-, rfl⟩ | ⟨-, rfl⟩) | rfl <;> omega
      have hpl_c1 : (preLow ++ [1]).count 1 ≤ 2 := by
        simp [preLow, List.count_append, List.count_replicate]; omega
      have ht_eq := normStep_append_eq_higherTerms (List.Perm.refl _) hpl_val hpl_le2 hpl_c1
        hhigh_3 hhigh_pw hnormStep
      rw [ht_eq]
      rcases hasHigherRepetition_cons_split (a := 3) le_rfl hr.2 hr.1 with h | h | h | h
      · exact ⟨.noRepetitions, h, fun _ ↦ trivial, Or.inl trivial⟩
      · exact ⟨.stateOne, h.2, fun _ ↦ trivial, Or.inl trivial⟩
      · omega
      · omega
    · have hc2_lt : s.count 2 ≤ 1 := by omega
      have hspw_lt : s.Pairwise (· < ·) := by
        rw [hs_eq, List.pairwise_append]
        refine ⟨?_, hr.2, fun a ha b hb ↦ lt_of_le_of_lt (hlow_le2 a ha) (hr.1 b hb)⟩
        change (lowerTerms s).Pairwise (· < ·)
        rw [hlow_eq, List.pairwise_append]
        refine ⟨?_, ?_, fun a ha b hb ↦ ?_⟩
        · cases hs1 : s.count 1 with
          | zero => simp
          | succ m =>
            obtain rfl : m = 0 := by omega
            exact List.pairwise_singleton _ _
        · cases hs2 : s.count 2 with
          | zero => simp
          | succ m =>
            obtain rfl : m = 0 := by omega
            exact List.pairwise_singleton _ _
        · rcases List.mem_replicate.mp ha with ⟨-, rfl⟩
          rcases List.mem_replicate.mp hb with ⟨-, rfl⟩; omega
      have hnsp : ¬ HasSplit s := by
        rintro ⟨q, w, hq⟩
        have hpair : ∃ b, s[q]! = b ∧ s[q + 1]! = b ∧ q + 1 < s.length := by
          rcases hq with hq | hq
          · rcases hq with ⟨p₁, q₁, b, -, rfl, hs', -⟩
            exact ⟨b, by rw [hs']; simp [List.append_assoc], by rw [hs']; simp [List.append_assoc],
              by rw [hs']; simp⟩
          · rcases hq with ⟨p₁, q₁, rfl, hs', -⟩
            exact ⟨2, by rw [hs']; simp [List.append_assoc], by rw [hs']; simp [List.append_assoc],
              by rw [hs']; simp⟩
        rcases hpair with ⟨b, hq1, hq2, hlt⟩
        rw [getElem!_pos s q (by omega)] at hq1
        rw [getElem!_pos s (q + 1) (by omega)] at hq2
        exact adj_eq_pairwise_lt_false hspw_lt hlt (hq1.trans hq2.symm)
      obtain ⟨hnsw, hnmo⟩ := (isNormalized_iff_not_sw_mo hnorm.1).mp hnorm
      rcases hstep with ⟨p, hsw⟩ | ⟨-, p, hmo, -⟩ | ⟨-, -, p, hsp, -⟩ | ⟨-, -, -, p, hmg, hmin⟩
      · exact False.elim (hnsw ⟨p, u, hsw⟩)
      · exact False.elim (hnmo ⟨p, u, hmo⟩)
      · exact False.elim (hnsp ⟨p, u, hsp⟩)
      · rcases hmg with ⟨pre, post, i, hi, hp_len, hs_pre, rfl⟩
        have hs_lt_pre := hspw_lt
        rw [hs_pre, List.append_assoc] at hs_lt_pre
        obtain ⟨hpre_pw, hmid_pw, hpre_mid⟩ := List.pairwise_append.mp hs_lt_pre
        simp only [List.cons_append, List.nil_append] at hmid_pw
        obtain ⟨hi_lt_post, hpost_pw⟩ := (List.pairwise_cons.mp (List.pairwise_cons.mp hmid_pw).2)
        have hpost_gt : ∀ y ∈ post, i + 1 < y := hi_lt_post
        have hpre_lt : ∀ x ∈ pre, x < i := fun x hx ↦ hpre_mid x hx i (by simp)
        rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | hi3
        · have hpre_nil : pre = [] := by
            cases pre with
            | nil => rfl
            | cons a _ =>
              have := hnorm.1 a (by rw [hs_pre]; simp)
              have := hpre_lt a (by simp); omega
          subst hpre_nil
          have hhigh_pw : (3 :: post).Pairwise (· ≤ ·) := List.pairwise_cons.mpr
            ⟨fun y hy ↦ by have := hpost_gt y hy; omega, hpost_pw.imp le_of_lt⟩
          have hhigh_3 : ∀ y ∈ 3 :: post, 3 ≤ y := fun y hy ↦ by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact le_rfl
            · exact le_trans (by omega) (hpost_gt y hy)
          have ht_eq := normStep_append_eq_higherTerms (low := []) (List.Perm.refl _)
            isValidState_nil (fun _ hx ↦ by simp at hx) (by simp) hhigh_3 hhigh_pw hnormStep
          rw [ht_eq]
          rcases hasHigherRepetition_cons_split (a := 3) le_rfl hpost_pw
            (fun y hy ↦ le_trans (by omega) (hpost_gt y hy)) with h | h | h | h
          · exact ⟨.noRepetitions, h, fun h2 ↦ False.elim (by omega), Or.inl trivial⟩
          · exact ⟨.stateOne, h.2, fun h2 ↦ False.elim (by omega), Or.inl trivial⟩
          · omega
          · omega
        · have hpre_nil : pre = [] := by
            cases pre with
            | nil => rfl
            | cons a pre' =>
              have hpre_eq_one : a :: pre' = [1] := by
                cases pre' with
                | nil =>
                  have ha1 := hnorm.1 a (by rw [hs_pre]; simp)
                  have ha2 := hpre_lt a (by simp); simp; omega
                | cons b _ =>
                  have ha1 := hnorm.1 a (by rw [hs_pre]; simp)
                  have hb2 := hpre_lt b (by simp)
                  have hab := (List.pairwise_cons.mp hpre_pw).1 b (by simp)
                  omega
              rw [hpre_eq_one] at hs_pre hp_len
              have h0 : StepAt .merge 0 s ([3, 3] ++ post) :=
                ⟨[], 3 :: post, 1, le_rfl, rfl, by simpa [List.append_assoc] using hs_pre, rfl⟩
              have hle0 := hmin 0 _ h0
              simp at hp_len; omega
          subst hpre_nil
          have hhigh_pw : (4 :: post).Pairwise (· ≤ ·) := List.pairwise_cons.mpr
            ⟨fun y hy ↦ by have := hpost_gt y hy; omega, hpost_pw.imp le_of_lt⟩
          have hhigh_3 : ∀ y ∈ 4 :: post, 3 ≤ y := fun y hy ↦ by
            rcases List.mem_cons.mp hy with rfl | hy
            · omega
            · exact le_trans (by omega) (hpost_gt y hy)
          have ht_eq := normStep_append_eq_higherTerms (low := []) (List.Perm.refl _)
            isValidState_nil (fun _ hx ↦ by simp at hx) (by simp) hhigh_3 hhigh_pw hnormStep
          rw [ht_eq]
          rcases hasHigherRepetition_cons_split (a := 4) (by omega) hpost_pw
            (fun y hy ↦ le_trans (by omega) (hpost_gt y hy)) with h | h | h | h
          · exact ⟨.noRepetitions, h, fun h2 ↦ False.elim (by omega), Or.inl trivial⟩
          · omega
          · exact ⟨.stateTwo, h.2, fun h2 ↦ False.elim (by omega), Or.inr ⟨rfl, Or.inl rfl⟩⟩
          · omega
        · have hpre_eq := eq_lowerTerms_append_higherTerms (hpre_pw.imp le_of_lt)
          let lowPre := lowerTerms pre
          let highPre := higherTerms pre
          have hpre_lt_pw : highPre.Pairwise (· < ·) := hpre_pw.filter _
          have hpre_3 : ∀ x ∈ highPre, 3 ≤ x := fun x hx ↦ (mem_higherTerms.mp hx).2
          have hpre_gap : ∀ x ∈ highPre, x + 2 ≤ i := by
            intro x hx
            have hxp : x ∈ pre := (mem_higherTerms.mp hx).1
            have hxlt := hpre_lt x hxp
            by_contra hnot
            have hxi : x = i - 1 := by omega
            obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxp
            have hk_last : k + 1 = pre.length := by
              by_contra hne
              have hk1 : k + 1 < pre.length := by omega
              have hlt1 := (List.pairwise_iff_getElem.mp hpre_pw) k (k + 1) hk hk1 (by omega)
              have hlt2 := hpre_lt pre[k + 1] (List.getElem_mem hk1)
              omega
            have hsp_pre : pre = pre.take k ++ [pre[k]] := by
              have ht := List.take_succ_eq_append_getElem hk
              rw [hk_last, List.take_length] at ht; exact ht
            have h3k : 3 ≤ pre[k] := by have := hpre_3 x hx; omega
            have hmerge_k :
                StepAt .merge k s (pre.take k ++ [pre[k] + 2] ++ ((i + 1) :: post)) := by
              refine ⟨pre.take k, (i + 1) :: post, pre[k], by omega, by simp; omega, ?_, rfl⟩
              conv_lhs => rw [hs_pre, hsp_pre]
              simp only [List.append_assoc, List.cons_append, List.nil_append, hkx, hxi,
                show i - 1 + 1 = i by omega]
            have hle_k := hmin k _ hmerge_k
            omega
          have hlowPre_val : IsValidState lowPre := fun x hx ↦
            hnorm.1 x (by rw [hs_pre]; simp [(mem_lowerTerms.mp hx).1])
          have hlowPre_le2 : ∀ x ∈ lowPre, x ≤ 2 := fun x hx ↦ (mem_lowerTerms.mp hx).2
          have hlowPre_c1 : lowPre.count 1 ≤ 2 :=
            le_trans (count_le_one_of_pairwise_lt (hpre_pw.filter _) 1) (by omega)
          let high := highPre ++ [i + 2] ++ post
          have hhigh_3 : ∀ y ∈ high, 3 ≤ y := fun y hy ↦ by
            simp only [high, List.mem_append, List.mem_singleton] at hy
            rcases hy with (hy | rfl) | hy
            · exact hpre_3 y hy
            · omega
            · exact le_trans (by omega) (hpost_gt y hy)
          have hhigh_pw : high.Pairwise (· ≤ ·) := by
            rw [show high = highPre ++ ((i + 2) :: post) by simp [high, List.append_assoc],
              List.pairwise_append]
            refine ⟨hpre_lt_pw.imp le_of_lt, List.pairwise_cons.mpr
              ⟨fun y hy ↦ le_trans (by omega) (hpost_gt y hy), hpost_pw.imp le_of_lt⟩,
              fun a ha b hb ↦ ?_⟩
            have ha_lt := hpre_lt a (mem_higherTerms.mp ha).1
            rcases List.mem_cons.mp hb with rfl | hb
            · omega
            · exact le_of_lt (lt_trans ha_lt (lt_trans (Nat.lt_succ_self i) (hpost_gt b hb)))
          have hu_perm : pre ++ [i + 2] ++ post ~ lowPre ++ high := by
            rw [hpre_eq]; simp [high, lowPre, highPre, List.append_assoc]
          have ht_eq := normStep_append_eq_higherTerms hu_perm hlowPre_val hlowPre_le2
            hlowPre_c1 hhigh_3 hhigh_pw hnormStep
          rw [ht_eq]
          rcases hasHigherRepetition_append_tail (pre := highPre) (j := i + 2) (by omega) hpre_lt_pw
            (fun x hx ↦ ⟨hpre_3 x hx, by have := hpre_gap x hx; omega⟩) hpost_pw
            (fun y hy ↦ hpost_gt y hy) with h | h
          · exact ⟨.noRepetitions, h, fun h2 ↦ False.elim (by omega), Or.inl trivial⟩
          · exact ⟨.stateThree, h, fun h2 ↦ False.elim (by omega), Or.inr ⟨rfl, Or.inr rfl⟩⟩

private lemma lgsPlay_split_first_norm {u t : List ℕ} {len : ℕ}
    (hplay : LGSPlay u t len) (ht : IsNormalizedLGSState t) :
    ∃ v len₁ len₂, len₁ + len₂ = len ∧ IsNormalizedLGSState v ∧
      NormStep u v len₁ ∧ LGSPlay v t len₂ := by
  induction hplay with
  | refl s => exact ⟨s, 0, 0, rfl, ht, NormStep.done ht, LGSPlay.refl s⟩
  | @step s w t len₀ hstep hrest ih =>
    by_cases hns : IsNormalizedLGSState s
    · exact ⟨s, 0, len₀ + 1, Nat.zero_add _, hns, NormStep.done hns, LGSPlay.step hstep hrest⟩
    · obtain ⟨v, len₁, len₂, hsum, hv, hnorm, htail⟩ := ih ht
      exact ⟨v, len₁ + 1, len₂, by omega, hv, NormStep.step hns hstep hnorm, htail⟩

private lemma higherRep_of_lgsPlay_aux : ∀ len s t, LGSPlay s t len →
    IsValidState s → IsNormalizedLGSState t →
    ((∀ x ∈ s, x ≤ 2) ∨ (IsNormalizedLGSState s ∧ ∃ st, HasHigherRepetition (higherTerms s) st)) →
    ∃ st, HasHigherRepetition (higherTerms t) st := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro s t hplay hs_val ht_norm hinv
    cases hplay with
    | refl =>
      rcases hinv with hle2 | ⟨-, hhr⟩
      · rw [higherTerms_eq_nil_of_forall hle2]
        exact ⟨.noRepetitions, fun _ hx ↦ by simp at hx, List.Pairwise.nil⟩
      · exact hhr
    | @step _ u _ len₀ hstep hrest =>
      have hu_val := isValidState_of_move hs_val (isLGSStep_move hstep)
      by_cases hns : IsNormalizedLGSState s
      · have hs_hr : ∃ st, HasHigherRepetition (higherTerms s) st := by
          rcases hinv with hle2 | ⟨-, hhr⟩
          · rw [higherTerms_eq_nil_of_forall hle2]
            exact ⟨.noRepetitions, fun _ hx ↦ by simp at hx, List.Pairwise.nil⟩
          · exact hhr
        obtain ⟨v, len₁, len₂, hsum, hv_norm, hnormStep, htail⟩ :=
          lgsPlay_split_first_norm hrest ht_norm
        obtain ⟨st, hst⟩ := hs_hr
        obtain ⟨st', hst', -, -⟩ :=
          lgsMacroStep_higherRep_transition ⟨hns, u, len₁, hstep, hnormStep⟩ hst
        exact ih len₂ (by omega) v t htail hv_norm.1 ht_norm (Or.inr ⟨hv_norm, st', hst'⟩)
      · have hle2 : ∀ x ∈ s, x ≤ 2 := by
          rcases hinv with hle2 | ⟨hs', -⟩
          · exact hle2
          · exact False.elim (hns hs')
        exact ih len₀ (Nat.lt_succ_self len₀) u t hrest hu_val ht_norm
          (Or.inl (step_le_two_of_not_normalized hs_val hns hle2 hstep))

/-- Every normalized state reached along an LGS play from `initialState n` satisfies one of the
four higher-repetition configurations (`HasHigherRepetition`). -/
theorem higher_repetitions_invariant {n len : ℕ} {s : List ℕ}
    (hplay : LGSPlay (initialState n) s len) (hnorm : IsNormalizedLGSState s) :
    ∃ st, HasHigherRepetition (higherTerms s) st :=
  higherRep_of_lgsPlay_aux len (initialState n) s hplay (isValidState_initialState n) hnorm
    (Or.inl fun x hx ↦ by
      simp only [initialState_def, List.mem_replicate] at hx
      omega)

/-- At every normalized state reached along an LGS play from `initialState n`, every higher-index
term appears at most twice and at most one higher-index value is repeated. -/
theorem higherTerms_atMostOneRepetition {n len : ℕ} {s : List ℕ}
    (hplay : LGSPlay (initialState n) s len) (hnorm : IsNormalizedLGSState s) :
    (∀ x, (higherTerms s).count x ≤ 2) ∧
      ∀ x y, 2 ≤ (higherTerms s).count x → 2 ≤ (higherTerms s).count y → x = y := by
  obtain ⟨st, hst⟩ := higher_repetitions_invariant hplay hnorm
  exact atMostOneRepetition_of_hasHigherRepetition hst

/-- Under the standing assumption `2 ≤ s.count 2`, every normalized LGS macro-step transitions
along one of the eight directed edges of `Fig1Adj`. -/
theorem fig1Adj_of_lgsMacroStep_of_two_le_count {s t : List ℕ} {st : HigherRepState}
    (hm : LGSMacroStep s t) (hc2 : 2 ≤ s.count 2)
    (hs : HasHigherRepetition (higherTerms s) st) :
    ∃ st', HasHigherRepetition (higherTerms t) st' ∧ Fig1Adj st st' := by
  obtain ⟨st', hst', hfig, -⟩ := lgsMacroStep_higherRep_transition hm hs
  exact ⟨st', hst', hfig hc2⟩

/-- Unconditionally along any normalized LGS macro-step (including endgame states with
`s.count 2 < 2`), the higher-repetition transition satisfies `FullLGSHigherAdj`. -/
theorem fullLGSHigherAdj_of_lgsMacroStep {s t : List ℕ} {st : HigherRepState}
    (hm : LGSMacroStep s t) (hs : HasHigherRepetition (higherTerms s) st) :
    ∃ st', HasHigherRepetition (higherTerms t) st' ∧ FullLGSHigherAdj st st' := by
  obtain ⟨st', hst', -, hfull⟩ := lgsMacroStep_higherRep_transition hm hs
  exact ⟨st', hst', hfull⟩

end

end Papers.arxiv_2508_20222
