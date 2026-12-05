module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Chung-Graham and Zeckendorf
   representations", arXiv:2502.18870, https://arxiv.org/abs/2502.18870. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18870.Addition

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Fib.Basic

/-!
# Normalizing Arbitrary Strings into Zeckendorf and Chung–Graham Forms

This module formalizes the Fibonacci representation converters `fibrepmsd` (Figure `\ref{bfsc}`)
and `fibreplsd` (Figure `\ref{frlsd}`), the `reverse fibreplsd fibrepmsd` relation, and the
Chung–Graham normalizer `cgrep` from Section 3 of Rob Burns,
*Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`).

## Main declarations

* `Papers.arxiv_2502_18870.fibreplsdLanguage`,
  `Papers.arxiv_2502_18870.mem_fibreplsdLanguage_iff`,
  `Papers.arxiv_2502_18870.fibreplsdDFA`,
  `Papers.arxiv_2502_18870.fibreplsdDFA_accepts_eq`,
  `Papers.arxiv_2502_18870.isRegular_fibreplsdLanguage`: the 5-state LSD automaton `fibreplsd`
  converting arbitrary binary Fibonacci strings into valid Zeckendorf representations.
* `Papers.arxiv_2502_18870.fibrepmsdLanguage`,
  `Papers.arxiv_2502_18870.mem_fibrepmsdLanguage_iff`,
  `Papers.arxiv_2502_18870.fibrepmsdLanguage_eq_reverse_fibreplsd`,
  `Papers.arxiv_2502_18870.fibrepmsdDFA`,
  `Papers.arxiv_2502_18870.fibrepmsdDFA_accepts_eq`,
  `isRegular_fibrepmsdLanguage`: the MSD automaton `fibrepmsd` and its exact reversal
  correspondence with `fibreplsd`.
* `Papers.arxiv_2502_18870.cgrepLanguage`, `Papers.arxiv_2502_18870.mem_cgrepLanguage_iff`,
  `Papers.arxiv_2502_18870.isRegular_cgrepLanguage`: the `cgrep` automaton converting arbitrary
  ternary strings over `{0, 1, 2}` into valid Chung–Graham representations.
* `Papers.arxiv_2502_18870.existsUnique_mem_cgrepLanguage_of_three_zero_pad`: existence and
  uniqueness of the Chung–Graham normal form of any triple-zero-padded ternary word.

## Source correspondence

* Section 3 (`\label{cgarb}`, `fibrepmsd`, `reverse fibreplsd fibrepmsd`, `fibreplsd`):
  `fibreplsdLanguage`, `mem_fibreplsdLanguage_iff`,
  `fibreplsdStep`, `fibreplsdDFA`, `fibreplsdDFA_accepts_eq`, `isRegular_fibreplsdLanguage`,
  `fibrepmsdLanguage`, `mem_fibrepmsdLanguage_iff`, `fibrepmsdLanguage_eq_reverse_fibreplsd`,
  `fibrepmsdStep`, `fibrepmsdDFA`, `fibrepmsdDFA_accepts_eq`, `isRegular_fibrepmsdLanguage`.
* Section 3 (`cgrep`): `cgrepLanguage`, `mem_cgrepLanguage_iff`, `isRegular_cgrepLanguage`,
  `existsUnique_mem_cgrepLanguage_of_three_zero_pad`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_18870

/-! ### `fibreplsd` LSD binary Fibonacci normalizer -/

/-- The LSD binary-to-Zeckendorf conversion language `fibreplsd` over `Fin 2 × Fin 2`, accepting
equal-length pairs `(x, y)` where `y` is a valid Zeckendorf word and
`finWordEval x = finWordEval y`. -/
def fibreplsdLanguage : Language (Fin 2 × Fin 2) :=
  { p | IsValidZeckWord (p.map Prod.snd) ∧
        finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd) }

/-- Definitional unfolding of `fibreplsdLanguage`. -/
theorem fibreplsdLanguage_def :
    fibreplsdLanguage =
      { p : List (Fin 2 × Fin 2) |
        IsValidZeckWord (p.map Prod.snd) ∧
        finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd) } := by
  unfold fibreplsdLanguage; rfl

/-- Membership characterization for `fibreplsdLanguage` on equal-length binary words. -/
@[simp, grind =]
theorem mem_fibreplsdLanguage_iff {x y : List (Fin 2)} (hxy : x.length = y.length) :
    List.zip x y ∈ fibreplsdLanguage ↔ IsValidZeckWord y ∧ finWordEval x = finWordEval y := by
  rw [fibreplsdLanguage_def]
  change IsValidZeckWord ((List.zip x y).map Prod.snd) ∧
      finWordEval ((List.zip x y).map Prod.fst) =
        finWordEval ((List.zip x y).map Prod.snd) ↔ _
  rw [map_fst_zip_eq hxy, map_snd_zip_eq hxy]

/-- Transition function of the 5-state LSD binary-to-Zeckendorf converter `fibreplsd` (with state
`2` as the dead sink and states `0`, `3` accepting). -/
def fibreplsdStep (q : Fin 5) (a : Fin 2 × Fin 2) : Fin 5 :=
  match q, a with
  | 0, (0, 0) => 0
  | 0, (1, 1) => 3
  | 0, (1, 0) => 1
  | 1, (1, 0) => 4
  | 3, (0, 0) => 0
  | 3, (1, 0) => 1
  | 4, (0, 0) => 1
  | 4, (1, 1) => 1
  | 4, (0, 1) => 3
  | _, _ => 2

/-- Definitional unfolding of `fibreplsdStep`. -/
theorem fibreplsdStep_def (q : Fin 5) (a : Fin 2 × Fin 2) :
    fibreplsdStep q a =
      match q, a with
      | 0, (0, 0) => 0
      | 0, (1, 1) => 3
      | 0, (1, 0) => 1
      | 1, (1, 0) => 4
      | 3, (0, 0) => 0
      | 3, (1, 0) => 1
      | 4, (0, 0) => 1
      | 4, (1, 1) => 1
      | 4, (0, 1) => 3
      | _, _ => 2 := by
  unfold fibreplsdStep; rfl

/-- The explicit 5-state LSD binary-to-Zeckendorf DFA `fibreplsd`. -/
def fibreplsdDFA : DFA (Fin 2 × Fin 2) (Fin 5) where
  step := fibreplsdStep
  start := 0
  accept := {0, 3}

/-- Definitional unfolding of `fibreplsdDFA`. -/
theorem fibreplsdDFA_def : fibreplsdDFA = ⟨fibreplsdStep, 0, {0, 3}⟩ := by
  unfold fibreplsdDFA; rfl

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  omega

private lemma fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  omega

private lemma fin5_cases (q : Fin 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  omega

private lemma isValidZeckWord_append_singleton {y : List (Fin 2)} {b : Fin 2}
    (hy : IsValidZeckWord y) (hb : b = 1 → y.getLast? ≠ some 1) :
    IsValidZeckWord (y ++ [b]) := by
  rw [isValidZeckWord_def] at hy ⊢
  intro i hi ⟨h1, h2⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
  · rw [List.getElem_append_left (by omega)] at h1
    rw [List.getElem_append_left hlt] at h2
    exact hy i hlt ⟨h1, h2⟩
  · have hi_lt : i < y.length := by omega
    rw [List.getElem_append_left hi_lt] at h1
    rw [List.getElem_append_right (by omega)] at h2
    simp only [show i + 1 - y.length = 0 by omega, List.getElem_singleton] at h2
    have hlast : y.getLast? = some (y[i]'hi_lt) := by
      rw [List.getLast?_eq_getElem?]
      simp [show y.length - 1 = i by omega, hi_lt]
    exact hb h2 (hlast.trans (congrArg some h1))

private def FibreplsdInv (p : List (Fin 2 × Fin 2)) (q : Fin 5) : Prop :=
  let x := p.map Prod.fst
  let y := p.map Prod.snd
  match q with
  | 0 => IsValidZeckWord y ∧ finWordEval x = finWordEval y ∧ y.getLast? ≠ some 1
  | 1 => IsValidZeckWord y ∧ finWordEval x = finWordEval y + Nat.fib (p.length + 1)
  | 2 => True
  | 3 => IsValidZeckWord y ∧ finWordEval x = finWordEval y
  | 4 => IsValidZeckWord y ∧ finWordEval x = finWordEval y + Nat.fib (p.length + 2) ∧
      y.getLast? ≠ some 1

private lemma fibreplsdDFA_eval_inv (p : List (Fin 2 × Fin 2)) :
    FibreplsdInv p (fibreplsdDFA.eval p) := by
  induction p using List.reverseRecOn with
  | nil =>
    exact ⟨isValidZeckWord_nil, rfl, by simp⟩
  | append_singleton p ab ih =>
    rcases ab with ⟨a, b⟩
    rw [DFA.eval_append_singleton]
    have hstep : fibreplsdDFA.step (fibreplsdDFA.eval p) (a, b) =
        fibreplsdStep (fibreplsdDFA.eval p) (a, b) := rfl
    rw [hstep]
    generalize hq : fibreplsdDFA.eval p = q at ih ⊢
    have hlen2 : p.length + 1 + 1 = p.length + 2 := rfl
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      rcases fin5_cases q with rfl | rfl | rfl | rfl | rfl <;>
      simp only [fibreplsdStep, FibreplsdInv, List.map_append, List.map_singleton,
        List.length_append, List.length_singleton, finWordEval_append_singleton,
        List.length_map, Fin.val_zero, Fin.val_one, zero_mul, one_mul, add_zero, hlen2,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        ne_eq, Option.some.injEq] at ih ⊢
    all_goals try exact ⟨isValidZeckWord_append_singleton ih.1 (fun h ↦ absurd h (by decide)),
      by have := ih.2.1; omega, by decide⟩
    all_goals try exact ⟨isValidZeckWord_append_singleton ih.1 (fun _ ↦ ih.2.2),
      by have := ih.2.1; omega⟩
    all_goals try exact ⟨isValidZeckWord_append_singleton ih.1 (fun h ↦ absurd h (by decide)),
      by have := ih.2; omega, by decide⟩
    all_goals try exact ⟨isValidZeckWord_append_singleton ih.1 (fun h ↦ absurd h (by decide)),
      by have := ih.2; omega⟩
    · refine ⟨isValidZeckWord_append_singleton ih.1 (fun h ↦ absurd h (by decide)), ?_, by decide⟩
      have hrec : Nat.fib (p.length + 1 + 2) =
          Nat.fib (p.length + 1) + Nat.fib (p.length + 2) := Nat.fib_add_two
      omega

private lemma fibreplsdDFA_reachable_cases (x : List (Fin 2)) :
    (∃ y : List (Fin 2), y.length = x.length ∧ fibreplsdDFA.eval (List.zip x y) = 0) ∨
    ((∃ y₁ : List (Fin 2), y₁.length = x.length ∧ fibreplsdDFA.eval (List.zip x y₁) = 1) ∧
     (∃ y₃ : List (Fin 2), y₃.length = x.length ∧ fibreplsdDFA.eval (List.zip x y₃) = 3)) ∨
    ((∃ y₁ : List (Fin 2), y₁.length = x.length ∧ fibreplsdDFA.eval (List.zip x y₁) = 1) ∧
     (∃ y₄ : List (Fin 2), y₄.length = x.length ∧ fibreplsdDFA.eval (List.zip x y₄) = 4)) := by
  induction x using List.reverseRecOn with
  | nil =>
    exact Or.inl ⟨[], rfl, rfl⟩
  | append_singleton x a ih =>
    have hzip : ∀ (y : List (Fin 2)) (b : Fin 2), y.length = x.length →
        List.zip (x ++ [a]) (y ++ [b]) = List.zip x y ++ [(a, b)] := fun y b hlen ↦ by
      rw [List.zip_append hlen.symm]; rfl
    rcases ih with ⟨y₀, hlen₀, hev₀⟩ |
      ⟨⟨y₁, hlen₁, hev₁⟩, ⟨y₃, hlen₃, hev₃⟩⟩ |
      ⟨⟨y₁, hlen₁, hev₁⟩, ⟨y₄, hlen₄, hev₄⟩⟩
    · rcases fin2_cases a with rfl | rfl
      · refine Or.inl ⟨y₀ ++ [0], by simp [hlen₀], ?_⟩
        rw [hzip y₀ 0 hlen₀, DFA.eval_append_singleton, hev₀]; rfl
      · refine Or.inr (Or.inl ⟨⟨y₀ ++ [0], by simp [hlen₀], ?_⟩, ⟨y₀ ++ [1], by simp [hlen₀], ?_⟩⟩)
        · rw [hzip y₀ 0 hlen₀, DFA.eval_append_singleton, hev₀]; rfl
        · rw [hzip y₀ 1 hlen₀, DFA.eval_append_singleton, hev₀]; rfl
    · rcases fin2_cases a with rfl | rfl
      · refine Or.inl ⟨y₃ ++ [0], by simp [hlen₃], ?_⟩
        rw [hzip y₃ 0 hlen₃, DFA.eval_append_singleton, hev₃]; rfl
      · refine Or.inr (Or.inr ⟨⟨y₃ ++ [0], by simp [hlen₃], ?_⟩, ⟨y₁ ++ [0], by simp [hlen₁], ?_⟩⟩)
        · rw [hzip y₃ 0 hlen₃, DFA.eval_append_singleton, hev₃]; rfl
        · rw [hzip y₁ 0 hlen₁, DFA.eval_append_singleton, hev₁]; rfl
    · rcases fin2_cases a with rfl | rfl
      · refine Or.inr (Or.inl ⟨⟨y₄ ++ [0], by simp [hlen₄], ?_⟩, ⟨y₄ ++ [1], by simp [hlen₄], ?_⟩⟩)
        · rw [hzip y₄ 0 hlen₄, DFA.eval_append_singleton, hev₄]; rfl
        · rw [hzip y₄ 1 hlen₄, DFA.eval_append_singleton, hev₄]; rfl
      · refine Or.inr (Or.inr ⟨⟨y₄ ++ [1], by simp [hlen₄], ?_⟩, ⟨y₁ ++ [0], by simp [hlen₁], ?_⟩⟩)
        · rw [hzip y₄ 1 hlen₄, DFA.eval_append_singleton, hev₄]; rfl
        · rw [hzip y₁ 0 hlen₁, DFA.eval_append_singleton, hev₁]; rfl

/-- `fibreplsdDFA` accepts precisely `fibreplsdLanguage`. -/
@[simp, grind =]
theorem fibreplsdDFA_accepts_eq : fibreplsdDFA.accepts = fibreplsdLanguage := by
  ext p
  rw [DFA.mem_accepts, fibreplsdLanguage_def]
  constructor
  · intro hacc
    have hinv := fibreplsdDFA_eval_inv p
    rcases hacc with h0 | h3
    · rw [h0] at hinv
      exact ⟨hinv.1, hinv.2.1⟩
    · rw [Set.mem_singleton_iff] at h3
      rw [h3] at hinv
      exact hinv
  · rintro ⟨hy, heval⟩
    let x := p.map Prod.fst
    let y := p.map Prod.snd
    change IsValidZeckWord y at hy
    change finWordEval x = finWordEval y at heval
    have hp_zip : List.zip x y = p := by
      apply List.ext_getElem (by simp [x, y])
      intro i hi1 hi2
      simp [x, y]
    rcases fibreplsdDFA_reachable_cases x with
      ⟨y', hlen', hev'⟩ | ⟨_, ⟨y', hlen', hev'⟩⟩ | ⟨_, ⟨y₄, hlen₄, hev₄⟩⟩
    · have hinv := fibreplsdDFA_eval_inv (List.zip x y')
      rw [hev'] at hinv
      simp only [FibreplsdInv, map_fst_zip_eq hlen'.symm, map_snd_zip_eq hlen'.symm] at hinv
      have hy'_eq : y' = y := by
        rw [eq_zeckendorfWord_of_isValidZeckWord hinv.1,
          eq_zeckendorfWord_of_isValidZeckWord hy, ← hinv.2.1, heval, hlen']
        simp [x, y]
      rw [← hp_zip, ← hy'_eq, hev']
      exact Or.inl rfl
    · have hinv := fibreplsdDFA_eval_inv (List.zip x y')
      rw [hev'] at hinv
      simp only [FibreplsdInv, map_fst_zip_eq hlen'.symm, map_snd_zip_eq hlen'.symm] at hinv
      have hy'_eq : y' = y := by
        rw [eq_zeckendorfWord_of_isValidZeckWord hinv.1,
          eq_zeckendorfWord_of_isValidZeckWord hy, ← hinv.2, heval, hlen']
        simp [x, y]
      rw [← hp_zip, ← hy'_eq, hev']
      exact Or.inr rfl
    · have hinv := fibreplsdDFA_eval_inv (List.zip x y₄)
      rw [hev₄] at hinv
      simp only [FibreplsdInv, map_fst_zip_eq hlen₄.symm, map_snd_zip_eq hlen₄.symm,
        List.length_zip, hlen₄, min_self] at hinv
      have hlt : finWordEval y < Nat.fib (y.length + 2) := finWordEval_lt_fib_of_isValidZeckWord hy
      have hlen_xy : x.length = y.length := by simp [x, y]
      rw [hlen_xy] at hinv
      omega

/-- Regularity of `fibreplsdLanguage`, witnessed directly by `fibreplsdDFA`. -/
theorem isRegular_fibreplsdLanguage : Language.IsRegular fibreplsdLanguage :=
  ⟨Fin 5, inferInstance, fibreplsdDFA, fibreplsdDFA_accepts_eq⟩

/-! ### `fibrepmsd` MSD binary Fibonacci normalizer -/

/-- The MSD binary-to-Zeckendorf conversion language `fibrepmsd` over `Fin 2 × Fin 2`, accepting
equal-length MSD pairs `(x, y)` whose reversals belong to `fibreplsdLanguage`. -/
def fibrepmsdLanguage : Language (Fin 2 × Fin 2) :=
  { p | p.reverse ∈ fibreplsdLanguage }

/-- Definitional unfolding of `fibrepmsdLanguage`. -/
theorem fibrepmsdLanguage_def :
    fibrepmsdLanguage = { p : List (Fin 2 × Fin 2) | p.reverse ∈ fibreplsdLanguage } := by
  unfold fibrepmsdLanguage; rfl

/-- Exact reversal identity (`reverse fibreplsd fibrepmsd`) between `fibrepmsdLanguage` and
`fibreplsdLanguage`. -/
theorem fibrepmsdLanguage_eq_reverse_fibreplsd :
    fibrepmsdLanguage = { p | p.reverse ∈ fibreplsdLanguage } :=
  fibrepmsdLanguage_def

/-- Membership characterization for `fibrepmsdLanguage` on equal-length MSD binary words. -/
@[simp, grind =]
theorem mem_fibrepmsdLanguage_iff {x y : List (Fin 2)} (hxy : x.length = y.length) :
    List.zip x y ∈ fibrepmsdLanguage ↔
      IsValidZeckWord y.reverse ∧ finWordEval x.reverse = finWordEval y.reverse := by
  rw [fibrepmsdLanguage_def]
  change (List.zip x y).reverse ∈ fibreplsdLanguage ↔ _
  rw [fibreplsdLanguage_def]
  change IsValidZeckWord ((List.zip x y).reverse.map Prod.snd) ∧
      finWordEval ((List.zip x y).reverse.map Prod.fst) =
        finWordEval ((List.zip x y).reverse.map Prod.snd) ↔ _
  rw [List.map_reverse, List.map_reverse, map_fst_zip_eq hxy, map_snd_zip_eq hxy]

/-- Transition function of the MSD binary-to-Zeckendorf converter `fibrepmsd` (with `none` as the
dead sink and `some 0`, `some 3` accepting). -/
def fibrepmsdStep (q : Option (Fin 4)) (a : Fin 2 × Fin 2) : Option (Fin 4) :=
  match q, a with
  | some 0, (0, 0) => some 0
  | some 0, (0, 1) => some 1
  | some 0, (1, 1) => some 3
  | some 1, (1, 0) => some 2
  | some 2, (0, 0) => some 1
  | some 2, (1, 1) => some 1
  | some 2, (1, 0) => some 0
  | some 3, (0, 0) => some 0
  | _, _ => none

/-- Definitional unfolding of `fibrepmsdStep`. -/
theorem fibrepmsdStep_def (q : Option (Fin 4)) (a : Fin 2 × Fin 2) :
    fibrepmsdStep q a =
      match q, a with
      | some 0, (0, 0) => some 0
      | some 0, (0, 1) => some 1
      | some 0, (1, 1) => some 3
      | some 1, (1, 0) => some 2
      | some 2, (0, 0) => some 1
      | some 2, (1, 1) => some 1
      | some 2, (1, 0) => some 0
      | some 3, (0, 0) => some 0
      | _, _ => none := by
  unfold fibrepmsdStep; rfl

/-- The explicit MSD binary-to-Zeckendorf DFA `fibrepmsd`. -/
def fibrepmsdDFA : DFA (Fin 2 × Fin 2) (Option (Fin 4)) where
  step := fibrepmsdStep
  start := some 0
  accept := {some 0, some 3}

/-- Definitional unfolding of `fibrepmsdDFA`. -/
theorem fibrepmsdDFA_def : fibrepmsdDFA = ⟨fibrepmsdStep, some 0, {some 0, some 3}⟩ := by
  unfold fibrepmsdDFA; rfl

private def fibrepmsdStateSet : Option (Fin 4) → Fin 5 → Bool
  | some 0, r => r == 0 || r == 3
  | some 1, r => r == 4
  | some 2, r => r == 1
  | some 3, r => r == 0
  | none, _ => false

private lemma fibrepmsdStateSet_step (q : Option (Fin 4)) (a : Fin 2 × Fin 2) (r : Fin 5) :
    fibrepmsdStateSet (fibrepmsdStep q a) r = fibrepmsdStateSet q (fibreplsdStep r a) := by
  decide +revert

private lemma fibrepmsdStateSet_eval_iff (w : List (Fin 2 × Fin 2)) (r : Fin 5) :
    fibrepmsdStateSet (fibrepmsdDFA.eval w) r = true ↔
      fibreplsdDFA.evalFrom r w.reverse ∈ fibreplsdDFA.accept := by
  induction w using List.reverseRecOn generalizing r with
  | nil =>
    change (r == 0 || r == 3) = true ↔ r ∈ ({0, 3} : Set (Fin 5))
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton]
    change fibrepmsdStateSet (fibrepmsdStep (fibrepmsdDFA.eval w) a) r = true ↔ _
    rw [fibrepmsdStateSet_step, ih (fibreplsdStep r a)]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      DFA.evalFrom_cons]
    rfl

/-- `fibrepmsdDFA` accepts precisely `fibrepmsdLanguage`. -/
@[simp, grind =]
theorem fibrepmsdDFA_accepts_eq : fibrepmsdDFA.accepts = fibrepmsdLanguage := by
  ext w
  rw [DFA.mem_accepts, fibrepmsdLanguage_def, ← fibreplsdDFA_accepts_eq]
  change fibrepmsdDFA.eval w ∈ ({some 0, some 3} : Set (Option (Fin 4))) ↔
    fibreplsdDFA.evalFrom 0 w.reverse ∈ fibreplsdDFA.accept
  rw [← fibrepmsdStateSet_eval_iff w 0]
  generalize fibrepmsdDFA.eval w = q
  rcases q with _ | q
  · simp [fibrepmsdStateSet]
  · rcases fin4_cases q with rfl | rfl | rfl | rfl <;> decide

/-- Regularity of `fibrepmsdLanguage`, witnessed directly by `fibrepmsdDFA`. -/
theorem isRegular_fibrepmsdLanguage : Language.IsRegular fibrepmsdLanguage :=
  ⟨Option (Fin 4), inferInstance, fibrepmsdDFA, fibrepmsdDFA_accepts_eq⟩

/-! ### The `cgrep` Chung–Graham normalizer -/

/-- The `cgrep` language over `Fin 3 × Fin 3` accepting equal-length LSD ternary pairs `(r, z)`
where `z` is a valid Chung–Graham representation and `finWordEval r = finWordEval z`. -/
def cgrepLanguage : Language (Fin 3 × Fin 3) :=
  { p | IsValidCGWord (p.map Prod.snd) ∧
        finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd) }

/-- Definitional unfolding of `cgrepLanguage`. -/
theorem cgrepLanguage_def :
    cgrepLanguage =
      { p : List (Fin 3 × Fin 3) |
        IsValidCGWord (p.map Prod.snd) ∧
        finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd) } := by
  unfold cgrepLanguage; rfl

/-- Membership characterization for `cgrepLanguage` on equal-length ternary words `(r, z)`. -/
@[simp, grind =]
theorem mem_cgrepLanguage_iff {r z : List (Fin 3)} (hrz : r.length = z.length) :
    List.zip r z ∈ cgrepLanguage ↔ IsValidCGWord z ∧ finWordEval r = finWordEval z := by
  rw [cgrepLanguage_def]
  change IsValidCGWord ((List.zip r z).map Prod.snd) ∧
      finWordEval ((List.zip r z).map Prod.fst) = finWordEval ((List.zip r z).map Prod.snd) ↔ _
  rw [map_fst_zip_eq hrz, map_snd_zip_eq hrz]

private lemma finWordEval_lt_fib_add_three_binary (w : List (Fin 2)) :
    finWordEval w < Nat.fib (w.length + 3) := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    subst hn
    rcases w.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
    · decide
    · rw [List.concat_eq_append]
      have h1 := ih u.length (by simp) u rfl
      have hrec : Nat.fib (u.length + 1 + 3) =
          Nat.fib (u.length + 2) + Nat.fib (u.length + 3) := Nat.fib_add_two
      rcases fin2_cases b with rfl | rfl <;>
        simp only [finWordEval_append_singleton, List.length_append, List.length_singleton,
          Fin.val_zero, Fin.val_one, zero_mul, one_mul, add_zero] <;>
        omega

private lemma finWordEval_lt_fib_add_five_ternary (r : List (Fin 3)) :
    finWordEval r < Nat.fib (r.length + 5) := by
  have hsplit := zip_cgSplit_mem_cgsplit r
  have hev := finWordEval_eq_add_of_mem_cgsplit (by simp) (by simp) hsplit
  have h1 := finWordEval_lt_fib_add_three_binary (cgSplitLeft r)
  have h2 := finWordEval_lt_fib_add_three_binary (cgSplitRight r)
  simp only [length_cgSplitLeft, length_cgSplitRight] at h1 h2
  have hrec : Nat.fib (r.length + 5) = Nat.fib (r.length + 3) + Nat.fib (r.length + 4) :=
    Nat.fib_add_two
  have hle : Nat.fib (r.length + 3) ≤ Nat.fib (r.length + 4) := Nat.fib_le_fib_succ
  omega

/-- Regularity of `cgrepLanguage`, proved via the paper's Walnut construction
`"Es,t,u,v,w $cgsplit(r,s,t) & $fibreplsd(s,u) & $fibreplsd(t,v) & ?lsd_fib w=u+v & $fibcg(w,z)"`
with 3-digit trailing zero padding. -/
theorem isRegular_cgrepLanguage : Language.IsRegular cgrepLanguage := by
  let Aux := (Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)
  let L1 : Language ((Fin 3 × Fin 3) × Aux) :=
    (List.map fun q : (Fin 3 × Fin 3) × Aux ↦ (q.1.1, q.2.1)) ⁻¹' cgsplitRegEx.matches'
  let L2 : Language ((Fin 3 × Fin 3) × Aux) :=
    (List.map fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.1, q.2.2.1)) ⁻¹' fibreplsdLanguage
  let L3 : Language ((Fin 3 × Fin 3) × Aux) :=
    (List.map fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.2, q.2.2.2.1)) ⁻¹' fibreplsdLanguage
  let L4 : Language ((Fin 3 × Fin 3) × Aux) :=
    (List.map fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.2.2.1, q.2.2.2.1)) ⁻¹'
      zeckAddLanguage
  let L5 : Language ((Fin 3 × Fin 3) × Aux) :=
    (List.map fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.1.2)) ⁻¹' fibcgLanguage
  have hpad : Language.IsRegular
      { p : List (Fin 3 × Fin 3) | ∃ aux : List Aux,
        p.length = aux.length ∧
          List.zip p aux ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 ∧ q ∈ L4 ∧ q ∈ L5 } } :=
    isRegular_exists_snd
      (isRegular_inter (isRegular_comap _ isRegular_cgsplitLanguage)
        (isRegular_inter (isRegular_comap _ isRegular_fibreplsdLanguage)
          (isRegular_inter (isRegular_comap _ isRegular_fibreplsdLanguage)
            (isRegular_inter (isRegular_comap _ isRegular_zeckAddLanguage)
              (isRegular_comap _ isRegular_fibcgLanguage)))))
  have hquot := isRegular_preimage_append hpad (List.replicate 3 ((0, 0) : Fin 3 × Fin 3))
  suffices hlang : cgrepLanguage =
      { w : List (Fin 3 × Fin 3) |
        w ++ List.replicate 3 ((0, 0) : Fin 3 × Fin 3) ∈
          { p : List (Fin 3 × Fin 3) | ∃ aux : List Aux,
            p.length = aux.length ∧
              List.zip p aux ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 ∧ q ∈ L4 ∧ q ∈ L5 } } } by
    rwa [hlang]
  ext p
  rw [cgrepLanguage_def]
  let pad := List.replicate 3 ((0, 0) : Fin 3 × Fin 3)
  change (IsValidCGWord (p.map Prod.snd) ∧
      finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd)) ↔
    ∃ aux : List Aux, (p ++ pad).length = aux.length ∧
      ((List.zip (p ++ pad) aux).map
        fun q : (Fin 3 × Fin 3) × Aux ↦ (q.1.1, q.2.1)) ∈ cgsplitRegEx.matches' ∧
      ((List.zip (p ++ pad) aux).map
        fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.1, q.2.2.1)) ∈ fibreplsdLanguage ∧
      ((List.zip (p ++ pad) aux).map
        fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.2, q.2.2.2.1)) ∈ fibreplsdLanguage ∧
      ((List.zip (p ++ pad) aux).map
        fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.2.2.1, q.2.2.2.1)) ∈ zeckAddLanguage ∧
      ((List.zip (p ++ pad) aux).map
        fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.1.2)) ∈ fibcgLanguage
  constructor
  · rintro ⟨hz, heval⟩
    let L := p.length
    let r := p.map Prod.fst
    let r' := r ++ List.replicate 3 (0 : Fin 3)
    let z' := p.map Prod.snd ++ List.replicate 3 (0 : Fin 3)
    let s := cgSplitLeft r ++ List.replicate 3 (0 : Fin 2)
    let t := cgSplitRight r ++ List.replicate 3 (0 : Fin 2)
    let u := zeckendorfWord (finWordEval s) (L + 3)
    let v := zeckendorfWord (finWordEval t) (L + 3)
    let w := zeckendorfWord (finWordEval r') (L + 3)
    have hs_len : s.length = L + 3 := by simp [s, r, L]
    have ht_len : t.length = L + 3 := by simp [t, r, L]
    have hu_len : u.length = L + 3 := length_zeckendorfWord _ _
    have hv_len : v.length = L + 3 := length_zeckendorfWord _ _
    have hw_len : w.length = L + 3 := length_zeckendorfWord _ _
    have hlt_s : finWordEval s < Nat.fib ((L + 3) + 2) := by
      have h1 : finWordEval (cgSplitLeft r) < Nat.fib (L + 3) := by
        simpa [r, L] using finWordEval_lt_fib_add_three_binary (cgSplitLeft r)
      have hmono : Nat.fib (L + 3) ≤ Nat.fib ((L + 3) + 2) := Nat.fib_mono (by omega)
      dsimp only [s]
      rw [finWordEval_append_replicate_zero]
      exact lt_of_lt_of_le h1 hmono
    have hlt_t : finWordEval t < Nat.fib ((L + 3) + 2) := by
      have h1 : finWordEval (cgSplitRight r) < Nat.fib (L + 3) := by
        simpa [r, L] using finWordEval_lt_fib_add_three_binary (cgSplitRight r)
      have hmono : Nat.fib (L + 3) ≤ Nat.fib ((L + 3) + 2) := Nat.fib_mono (by omega)
      dsimp only [t]
      rw [finWordEval_append_replicate_zero]
      exact lt_of_lt_of_le h1 hmono
    have hsplit_r' : List.zip r' (List.zip s t) ∈ cgsplitRegEx.matches' := by
      rw [mem_cgsplit_iff]
      have hzip_st : List.zip s t =
          List.zip (cgSplitLeft r) (cgSplitRight r) ++ List.replicate 3 ((0, 0) : Fin 2 × Fin 2) :=
        by rw [List.zip_append (by simp)]; rfl
      have hzip_rst : List.zip r' (List.zip s t) =
          List.zip r (List.zip (cgSplitLeft r) (cgSplitRight r)) ++
            List.replicate 3 ((0, (0, 0)) : Fin 3 × Fin 2 × Fin 2) := by
        rw [hzip_st, List.zip_append (by simp)]; rfl
      rw [hzip_rst]
      intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · exact (mem_cgsplit_iff _).mp (zip_cgSplit_mem_cgsplit r) q hq1
      · rw [List.mem_replicate] at hq2
        exact Or.inl hq2.2
    have hev_r' : finWordEval r' = finWordEval s + finWordEval t :=
      finWordEval_eq_add_of_mem_cgsplit (by simp [r', s, r]) (by simp [r', t, r]) hsplit_r'
    have hlt_r' : finWordEval r' < Nat.fib ((L + 3) + 2) := by
      dsimp only [r']
      rw [finWordEval_append_replicate_zero]
      simpa [r, L] using finWordEval_lt_fib_add_five_ternary r
    let aux : List ((Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) :=
      List.zip (List.zip s t) (List.zip u (List.zip v w))
    have haux_len : aux.length = L + 3 := by
      simp only [aux, List.length_zip, hs_len, ht_len, hu_len, hv_len, hw_len, min_self]
    have hlen_aux : (p ++ pad).length = aux.length := by
      simp [haux_len, L, pad]
    have haux_get : ∀ i (hi : i < aux.length),
        aux[i] = ((s[i]'(by omega), t[i]'(by omega)),
          (u[i]'(by omega), v[i]'(by omega), w[i]'(by omega))) := fun i hi ↦ by
      simp only [aux, List.getElem_zip]
    refine ⟨aux, hlen_aux, ?_, ?_, ?_, ?_, ?_⟩
    · have hmap : (List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.1.1, q.2.1)) =
          List.zip r' (List.zip s t) := by
        apply List.ext_getElem (by simp [r', r, L, pad, haux_len, hs_len, ht_len])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, haux_get, r', r, pad, List.getElem_append,
          List.length_map, List.getElem_replicate]
        split_ifs <;> rfl
      rw [hmap]; exact hsplit_r'
    · have hmap : (List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.1, q.2.2.1)) = List.zip s u := by
        apply List.ext_getElem (by simp [L, pad, haux_len, hs_len, hu_len])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, haux_get]
      rw [hmap, mem_fibreplsdLanguage_iff (by omega)]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, (finWordEval_zeckendorfWord_of_lt_fib hlt_s).symm⟩
    · have hmap : (List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.2, q.2.2.2.1)) = List.zip t v := by
        apply List.ext_getElem (by simp [L, pad, haux_len, ht_len, hv_len])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, haux_get]
      rw [hmap, mem_fibreplsdLanguage_iff (by omega)]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, (finWordEval_zeckendorfWord_of_lt_fib hlt_t).symm⟩
    · have hmap : (List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.2.2.1, q.2.2.2.1)) =
          List.zip w (List.zip u v) := by
        apply List.ext_getElem (by simp [L, pad, haux_len, hu_len, hv_len, hw_len])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, haux_get]
      rw [hmap, mem_zeckAddLanguage_iff (by omega) (by omega)]
      refine ⟨isValidZeckWord_zeckendorfWord _ _, isValidZeckWord_zeckendorfWord _ _,
        isValidZeckWord_zeckendorfWord _ _, ?_⟩
      rw [finWordEval_zeckendorfWord_of_lt_fib hlt_r',
        finWordEval_zeckendorfWord_of_lt_fib hlt_s,
        finWordEval_zeckendorfWord_of_lt_fib hlt_t, hev_r']
    · have hmap : (List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.1.2)) = List.zip w z' := by
        apply List.ext_getElem (by simp [z', L, pad, haux_len, hw_len])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, haux_get, z', pad, List.getElem_append,
          List.length_map, List.getElem_replicate]
        split_ifs <;> rfl
      rw [hmap, mem_fibcgLanguage_iff (by simp [z', L, hw_len])]
      have hev_z' : finWordEval z' = finWordEval r' := by
        dsimp only [z', r', r]
        rw [finWordEval_append_replicate_zero, finWordEval_append_replicate_zero, heval]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, (isValidCGWord_append_replicate_zero _ 3).mpr hz,
        (finWordEval_zeckendorfWord_of_lt_fib hlt_r').trans hev_z'.symm⟩
  · rintro ⟨aux, hlen, h1, h2, h3, h4, h5⟩
    rw [fibreplsdLanguage_def] at h2 h3
    rw [zeckAddLanguage_def] at h4
    rw [fibcgLanguage_def] at h5
    obtain ⟨_, hev_su⟩ := h2
    obtain ⟨_, hev_tv⟩ := h3
    obtain ⟨_, _, _, hev_wuv⟩ := h4
    obtain ⟨_, hz', hev_wz'⟩ := h5
    have hz_map : ((List.zip (p ++ pad) aux).map
        (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.1.2))).map Prod.snd =
        p.map Prod.snd ++ List.replicate 3 0 := by
      apply List.ext_getElem (by simp [← hlen, pad]); intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_zip, pad, List.getElem_append, List.length_map,
        List.getElem_replicate]
      split_ifs <;> rfl
    have hu_map : ((List.zip (p ++ pad) aux).map
        (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.2.2.1, q.2.2.2.1))).map
        (fun x ↦ x.2.1) =
        ((List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.1, q.2.2.1))).map Prod.snd := by
      apply List.ext_getElem (by simp [← hlen]); intro i hi1 hi2; simp
    have hv_map : ((List.zip (p ++ pad) aux).map
        (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.2.2.1, q.2.2.2.1))).map
        (fun x ↦ x.2.2) =
        ((List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.2, q.2.2.2.1))).map Prod.snd := by
      apply List.ext_getElem (by simp [← hlen]); intro i hi1 hi2; simp
    have hw_map : ((List.zip (p ++ pad) aux).map
        (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.2.2.1, q.2.2.2.1))).map Prod.fst =
        ((List.zip (p ++ pad) aux).map
          (fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.2.2.2, q.1.2))).map Prod.fst := by
      apply List.ext_getElem (by simp [← hlen]); intro i hi1 hi2; simp
    have hzip_split :
        List.zip (p.map Prod.fst ++ List.replicate 3 0)
          (List.zip
            (((List.zip (p ++ pad) aux).map
              fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.1, q.2.2.1)).map Prod.fst)
            (((List.zip (p ++ pad) aux).map
              fun q : (Fin 3 × Fin 3) × Aux ↦ (q.2.1.2, q.2.2.2.1)).map Prod.fst)) =
        (List.zip (p ++ pad) aux).map
          fun q : (Fin 3 × Fin 3) × Aux ↦ (q.1.1, q.2.1) := by
      apply List.ext_getElem (by simp [← hlen, pad]); intro i hi1 hi2
      simp only [List.getElem_zip, List.getElem_map, pad, List.getElem_append, List.length_map,
        List.getElem_replicate]
      split_ifs <;> rfl
    have hsplit := finWordEval_eq_add_of_mem_cgsplit (by simp [← hlen, pad])
      (by simp [← hlen, pad]) (hzip_split ▸ h1)
    rw [finWordEval_append_replicate_zero] at hsplit
    rw [hz_map, isValidCGWord_append_replicate_zero] at hz'
    rw [hz_map, finWordEval_append_replicate_zero] at hev_wz'
    rw [hu_map, hv_map, hw_map] at hev_wuv
    refine ⟨hz', ?_⟩
    omega

/-- Existence and uniqueness of the Chung–Graham normalization `z` of any triple-zero-padded
ternary word `r' ++ [0, 0, 0]`. -/
theorem existsUnique_mem_cgrepLanguage_of_three_zero_pad (r' : List (Fin 3)) :
    ∃! z : List (Fin 3),
      (r' ++ [0, 0, 0]).length = z.length ∧
      List.zip (r' ++ [0, 0, 0]) z ∈ cgrepLanguage := by
  have hevr : finWordEval (r' ++ [0, 0, 0]) = finWordEval r' := by
    simpa [show [0, 0, 0] = List.replicate 3 (0 : Fin 3) by rfl] using
      finWordEval_append_replicate_zero r' 3
  have hlt_fib : finWordEval (r' ++ [0, 0, 0]) <
      Nat.fib (2 * (((r' ++ [0, 0, 0]).length + 1) / 2) + 2) := by
    rw [hevr]
    refine lt_of_lt_of_le (finWordEval_lt_fib_add_five_ternary r') (Nat.fib_mono ?_)
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  let n := finWordEval (r' ++ [0, 0, 0])
  let len := (r' ++ [0, 0, 0]).length
  refine ⟨cgWord n len, ⟨(length_cgWord n len).symm, ?_⟩, ?_⟩
  · rw [mem_cgrepLanguage_iff (length_cgWord n len).symm]
    exact ⟨isValidCGWord_cgWord n len, (finWordEval_cgWord_of_lt_fib hlt_fib).symm⟩
  · rintro z ⟨hlen, hmem⟩
    rw [mem_cgrepLanguage_iff hlen] at hmem
    rw [eq_cgWord_of_isValidCGWord hmem.1, ← hmem.2, ← hlen]

end Papers.arxiv_2502_18870
