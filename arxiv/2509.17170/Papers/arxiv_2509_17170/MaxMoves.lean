module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2509_17170.Defs
public import Papers.arxiv_2509_17170.Basic
public import Papers.arxiv_2509_17170.Poset
public import Papers.arxiv_2509_17170.Labelings
public import Papers.arxiv_2509_17170.Room

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maximum Number of Kohnert Moves

Exact combinatorial formula and bottom-most greedy algorithm for the maximum number of nontrivial
Kohnert moves `MC(D)` (equivalently, the Kohnert poset rank `rk(D)`) for an arbitrary diagram `D`.

## Main declarations

- **Bottom-most greedy algorithm and tightness (Proposition 3.4)**:
  `Papers.arxiv_2509_17170.movableRows`, `Papers.arxiv_2509_17170.minMovableRow?`,
  `Papers.arxiv_2509_17170.greedyMaxStep`, `Papers.arxiv_2509_17170.greedyMaxChain`,
  `Papers.arxiv_2509_17170.greedyMaxSeq`,
  `Papers.arxiv_2509_17170.card_movedRows_greedyMaxChain_eq_room`.
- **Main theorem and algorithm optimality (Theorem 3.1)**:
  `Papers.arxiv_2509_17170.maxKohnertMoves_eq_sum_room`,
  `Papers.arxiv_2509_17170.kohnertPosetRank_eq_sum_room`,
  `Papers.arxiv_2509_17170.length_greedyMaxSeq_eq_maxKohnertMoves`.
- **Worked examples**: `Papers.arxiv_2509_17170.exampleDiagramMC`,
  `Papers.arxiv_2509_17170.maxKohnertMoves_exampleDiagramMC`,
  `Papers.arxiv_2509_17170.sum_room_exampleDiagram₀`.

## Source correspondence

- `Paper.tex` (Section `\label{sec:max}`, lines 383–582):
  - Main theorem (`\label{thm:max}`, lines 322–330, 430–439): `maxKohnertMoves_eq_sum_room`,
    `kohnertPosetRank_eq_sum_room`.
  - Bottom-most greedy chain, tightness (`\label{prop:upperboundtight}`, lines 383–411), and
    solution algorithm (lines 572–581): `movableRows`, `minMovableRow?`, `greedyMaxStep`,
    `greedyMaxChain`, `greedyMaxSeq`, `card_movedRows_greedyMaxChain_eq_room`,
    `length_greedyMaxSeq_eq_maxKohnertMoves`.
  - Worked 17-cell example (`\label{fig:MCex}`, lines 442–568): `exampleDiagramMC`,
    `maxKohnertMoves_exampleDiagramMC`.

## Source notes

- In the proof of `\label{prop:upperboundtight}` (Case 1, line 402), the first subcase inequality
  is printed as `r_m < \widehat{r}` instead of `\widehat{r} < r_m` (the complementary subcase
  immediately following is `\widehat{r} > r_m`), and `r_{m+1}` is printed as `r_m + 1` in two
  places; the formal proof handles the exact subcases `\widehat{r} < r_m` and `r_m < \widehat{r}`.
- In the algorithm box (line 578), `\mathcal{K}(D_i, r) = D_0` is a typographical slip for
  `\mathcal{K}(D_i, r) = D_i` (minimality of `D_i`).
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### Bottom-Most Greedy Algorithm and Tightness (Proposition 3.4) -/

/-- The finite set of rows of diagram `D` at which a nontrivial Kohnert move can be applied. -/
@[expose] def movableRows (D : Diagram) : Finset ℕ+ :=
  (nonemptyRows D).filter (fun r ↦ kohnertMove D r ≠ D)

theorem movableRows_def (D : Diagram) :
    movableRows D = (nonemptyRows D).filter (fun r ↦ kohnertMove D r ≠ D) := rfl

@[simp, grind =]
theorem mem_movableRows_iff {D : Diagram} {r : ℕ+} :
    r ∈ movableRows D ↔ kohnertMove D r ≠ D := by
  simp only [movableRows, Finset.mem_filter, mem_nonemptyRows_iff, and_iff_right_iff_imp]
  intro hne; obtain ⟨c, _, hrm, _⟩ := kohnertMove_ne_self_iff.mp hne; exact ⟨c, hrm.mem⟩

/-- The smallest row `r_D` of diagram `D` at which a nontrivial Kohnert move can be applied, or
`none` if `D` is minimal. -/
@[expose] def minMovableRow? (D : Diagram) : Option ℕ+ :=
  if h : (movableRows D).Nonempty then some ((movableRows D).min' h) else none

theorem minMovableRow?_def (D : Diagram) :
    minMovableRow? D =
      if h : (movableRows D).Nonempty then some ((movableRows D).min' h) else none := rfl

theorem minMovableRow?_eq_none_iff {D : Diagram} :
    minMovableRow? D = none ↔ IsMinimalDiagram D := by
  rw [minMovableRow?_def]
  split_ifs with h
  · constructor
    · intro hEq; cases hEq
    · intro hmin; obtain ⟨r, hr⟩ := h; exact absurd (hmin r) (mem_movableRows_iff.mp hr)
  · simp only [true_iff, isMinimalDiagram_def]
    intro r; by_contra hne; exact h ⟨r, mem_movableRows_iff.mpr hne⟩

theorem minMovableRow?_eq_some_iff {D : Diagram} {r : ℕ+} :
    minMovableRow? D = some r ↔ kohnertMove D r ≠ D ∧ ∀ r' : ℕ+, r' < r → kohnertMove D r' = D := by
  rw [minMovableRow?_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun hEq ↦ hEq ▸ ⟨mem_movableRows_iff.mp (Finset.min'_mem _ h), fun r' hlt ↦ by
      by_contra hne
      exact not_le_of_gt hlt (Finset.min'_le _ r' (mem_movableRows_iff.mpr hne))⟩,
      fun ⟨hne, hmin⟩ ↦ le_antisymm (Finset.min'_le _ r (mem_movableRows_iff.mpr hne)) ?_⟩
    by_contra hgt
    exact mem_movableRows_iff.mp (Finset.min'_mem _ h) (hmin _ (lt_of_not_ge hgt))
  · constructor
    · intro hEq; cases hEq
    · intro ⟨hne, _⟩; exact absurd ⟨r, mem_movableRows_iff.mpr hne⟩ h

/-- One step of the bottom-most greedy algorithm: applies the Kohnert move at the smallest movable
row `minMovableRow? D`, or fixes `D` if `D` is minimal. -/
@[expose] def greedyMaxStep (D : Diagram) : Diagram :=
  match minMovableRow? D with | some r => kohnertMove D r | none => D
theorem greedyMaxStep_def (D : Diagram) :
    greedyMaxStep D = match minMovableRow? D with | some r => kohnertMove D r | none => D := rfl

/-- `greedyMaxStep D` strictly decreases `rowSum` whenever `D` is not minimal. -/
theorem rowSum_greedyMaxStep_lt {D : Diagram} (h : ¬ IsMinimalDiagram D) :
    rowSum (greedyMaxStep D) < rowSum D := by
  rw [greedyMaxStep_def]
  cases hmin : minMovableRow? D with
  | none => exact absurd (minMovableRow?_eq_none_iff.mp hmin) h
  | some r => exact rowSum_kohnertMove_lt (minMovableRow?_eq_some_iff.mp hmin).1

/-- `greedyMaxStep D` is a single nontrivial Kohnert step whenever `D` is not minimal. -/
theorem kohnertStep_greedyMaxStep {D : Diagram} (h : ¬ IsMinimalDiagram D) :
    KohnertStep D (greedyMaxStep D) := by
  rw [greedyMaxStep_def]
  cases hmin : minMovableRow? D with
  | none => exact absurd (minMovableRow?_eq_none_iff.mp hmin) h
  | some r => exact ⟨r, rfl, (minMovableRow?_eq_some_iff.mp hmin).1⟩

/-- The bottom-most greedy Kohnert chain `Γ(D)` starting at `D` and ending at a minimal diagram. -/
@[expose] def greedyMaxChain (D : Diagram) : List Diagram :=
  if IsMinimalDiagram D then [D] else D :: greedyMaxChain (greedyMaxStep D)
termination_by rowSum D
decreasing_by exact rowSum_greedyMaxStep_lt ‹_›

theorem greedyMaxChain_of_isMinimalDiagram {D : Diagram} (h : IsMinimalDiagram D) :
    greedyMaxChain D = [D] := by rw [greedyMaxChain, ite_eq_left h]

theorem greedyMaxChain_of_not_isMinimalDiagram {D : Diagram} (h : ¬ IsMinimalDiagram D) :
    greedyMaxChain D = D :: greedyMaxChain (greedyMaxStep D) := by
  rw [greedyMaxChain, ite_eq_right h]

/-- `greedyMaxChain D` always has head `D`. -/
theorem head?_greedyMaxChain (D : Diagram) : (greedyMaxChain D).head? = some D := by
  by_cases h : IsMinimalDiagram D
  · rw [greedyMaxChain_of_isMinimalDiagram h]; rfl
  · rw [greedyMaxChain_of_not_isMinimalDiagram h]; rfl

/-- `greedyMaxChain D` is a valid Kohnert chain. -/
theorem isKohnertChain_greedyMaxChain (D : Diagram) : IsKohnertChain (greedyMaxChain D) := by
  suffices ∀ n (D : Diagram), rowSum D = n → IsKohnertChain (greedyMaxChain D) from
    this (rowSum D) D rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn
    by_cases h : IsMinimalDiagram D
    · rw [greedyMaxChain_of_isMinimalDiagram h]; exact isKohnertChain_singleton D
    · rw [greedyMaxChain_of_not_isMinimalDiagram h]
      have htail := ih _ (hn ▸ rowSum_greedyMaxStep_lt h) (greedyMaxStep D) rfl
      have hhead := head?_greedyMaxChain (greedyMaxStep D)
      cases hEq : greedyMaxChain (greedyMaxStep D) with
      | nil => rw [hEq] at htail; exact absurd rfl htail.1
      | cons D' rest =>
        rw [hEq] at hhead htail
        have hD' : D' = greedyMaxStep D := by
          simpa only [List.head?_cons, Option.some.injEq] using hhead
        subst hD'
        exact isKohnertChain_cons_cons.mpr ⟨kohnertStep_greedyMaxStep h, htail⟩

/-- The final diagram of `greedyMaxChain D` lies in `Min(D)`. -/
theorem getLast_greedyMaxChain_mem_minimalDiagrams (D : Diagram) :
    (greedyMaxChain D).getLast (isKohnertChain_greedyMaxChain D).1 ∈ minimalDiagrams D := by
  suffices ∀ n (D : Diagram), rowSum D = n →
      (greedyMaxChain D).getLast (isKohnertChain_greedyMaxChain D).1 ∈ minimalDiagrams D from
    this (rowSum D) D rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn
    by_cases h : IsMinimalDiagram D
    · simp only [greedyMaxChain_of_isMinimalDiagram h, List.getLast_singleton,
        mem_minimalDiagrams_iff]
      exact ⟨kohnertLe_refl D, h⟩
    · obtain ⟨hle, hmin⟩ :=
        mem_minimalDiagrams_iff.mp (ih _ (hn ▸ rowSum_greedyMaxStep_lt h) (greedyMaxStep D) rfl)
      have hlast : (greedyMaxChain D).getLast (isKohnertChain_greedyMaxChain D).1 =
          (greedyMaxChain (greedyMaxStep D)).getLast
            (isKohnertChain_greedyMaxChain (greedyMaxStep D)).1 := by
        simp only [greedyMaxChain_of_not_isMinimalDiagram h,
          List.getLast_cons (isKohnertChain_greedyMaxChain (greedyMaxStep D)).1]
      rw [hlast, mem_minimalDiagrams_iff]
      exact ⟨hle.trans (kohnertStep_greedyMaxStep h).kohnertLe, hmin⟩

/-- The sequence of rows selected by the bottom-most greedy algorithm starting from `D`. -/
@[expose] def greedyMaxSeq (D : Diagram) : List ℕ+ :=
  if h : (minMovableRow? D).isSome then
    let r := (minMovableRow? D).get h
    r :: greedyMaxSeq (kohnertMove D r)
  else []
termination_by rowSum D
decreasing_by
  exact rowSum_kohnertMove_lt (minMovableRow?_eq_some_iff.mp (Option.some_get h).symm).1

/-- When `D` has no movable rows (`minMovableRow? D = none`), `greedyMaxSeq D` is empty. -/
theorem greedyMaxSeq_eq_nil_of_none {D : Diagram} (h : minMovableRow? D = none) :
    greedyMaxSeq D = [] := by
  rw [greedyMaxSeq, dite_eq_right (by simp [h])]

/-- When `minMovableRow? D = some r`, `greedyMaxSeq D` begins with `r` followed by the greedy
sequence from `kohnertMove D r`. -/
theorem greedyMaxSeq_eq_cons_of_some {D : Diagram} {r : ℕ+}
    (h : minMovableRow? D = some r) :
    greedyMaxSeq D = r :: greedyMaxSeq (kohnertMove D r) := by
  have hs : (minMovableRow? D).isSome := by simp [h]
  rw [greedyMaxSeq, dite_eq_left hs]
  have hget : (minMovableRow? D).get hs = r := Option.some.inj (by simp [h])
  simp only [hget]

/-- `greedyMaxSeq D` is a valid Kohnert sequence from `D` to `applyMoves D (greedyMaxSeq D)`. -/
theorem isValidKohnertSeq_greedyMaxSeq (D : Diagram) :
    IsValidKohnertSeq D (applyMoves D (greedyMaxSeq D)) (greedyMaxSeq D) := by
  suffices ∀ n (D : Diagram), rowSum D = n →
      IsValidKohnertSeq D (applyMoves D (greedyMaxSeq D)) (greedyMaxSeq D) from
    this (rowSum D) D rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro D hn
    cases hmin : minMovableRow? D with
    | none => rw [greedyMaxSeq_eq_nil_of_none hmin]; rfl
    | some r =>
      have hne := (minMovableRow?_eq_some_iff.mp hmin).1
      rw [greedyMaxSeq_eq_cons_of_some hmin, applyMoves_cons, isValidKohnertSeq_cons]
      exact ⟨hne, ih _ (hn ▸ rowSum_kohnertMove_lt hne) (kohnertMove D r) rfl⟩

/-- Applying `greedyMaxSeq D` to `D` produces a minimal diagram in `Min(D)`. -/
theorem applyMoves_greedyMaxSeq_mem_minimalDiagrams (D : Diagram) :
    applyMoves D (greedyMaxSeq D) ∈ minimalDiagrams D := by
  suffices ∀ n (D : Diagram), rowSum D = n →
      applyMoves D (greedyMaxSeq D) ∈ minimalDiagrams D from this (rowSum D) D rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro D hn
    cases hmin : minMovableRow? D with
    | none =>
      rw [greedyMaxSeq_eq_nil_of_none hmin, applyMoves_nil, mem_minimalDiagrams_iff]
      exact ⟨kohnertLe_refl D, minMovableRow?_eq_none_iff.mp hmin⟩
    | some r =>
      have hne := (minMovableRow?_eq_some_iff.mp hmin).1
      rw [greedyMaxSeq_eq_cons_of_some hmin, applyMoves_cons, mem_minimalDiagrams_iff]
      obtain ⟨hle, hmin'⟩ :=
        mem_minimalDiagrams_iff.mp (ih _ (hn ▸ rowSum_kohnertMove_lt hne) (kohnertMove D r) rfl)
      exact ⟨hle.trans (kohnertLe_kohnertMove D r), hmin'⟩

/-- The length of `greedyMaxSeq D` is one less than the length of `greedyMaxChain D`. -/
theorem length_greedyMaxSeq_add_one (D : Diagram) :
    (greedyMaxSeq D).length + 1 = (greedyMaxChain D).length := by
  suffices ∀ n (D : Diagram), rowSum D = n →
      (greedyMaxSeq D).length + 1 = (greedyMaxChain D).length from this (rowSum D) D rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro D hn
    cases hmin : minMovableRow? D with
    | none =>
      rw [greedyMaxSeq_eq_nil_of_none hmin,
        greedyMaxChain_of_isMinimalDiagram (minMovableRow?_eq_none_iff.mp hmin)]; rfl
    | some r =>
      have hne := (minMovableRow?_eq_some_iff.mp hmin).1
      have hnotMin : ¬ IsMinimalDiagram D := fun hm ↦ hne (hm r)
      have hstepEq : greedyMaxStep D = kohnertMove D r := by rw [greedyMaxStep_def, hmin]
      rw [greedyMaxSeq_eq_cons_of_some hmin, greedyMaxChain_of_not_isMinimalDiagram hnotMin,
        hstepEq, List.length_cons, List.length_cons]
      have hih := ih _ (hn ▸ rowSum_kohnertMove_lt hne) (kohnertMove D r) rfl; omega

private theorem card_movedRows_greedyMaxChain_eq_room_aux (D₀ : Diagram) :
    ∀ n (D : Diagram), rowSum D = n → ∀ (hD : KohnertLe D D₀) (r c : ℕ+) (hrc : (r, c) ∈ D₀),
      (movedRows D₀ (greedyMaxChain D)
        (fun D' hD' ↦ (isKohnertChain_kohnertLe (isKohnertChain_greedyMaxChain D)
          (head?_greedyMaxChain D) D' hD').trans hD) r c).card =
        room D (standardCellRow D₀ D hD r c hrc) c := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro D hn hD r c hrc
    set r₁ := standardCellRow D₀ D hD r c hrc; have hmem₁ := standardCellRow_mem D₀ D hD r c hrc
    by_cases hmin : IsMinimalDiagram D
    · have hchainEq : greedyMaxChain D = [D] := greedyMaxChain_of_isMinimalDiagram hmin
      have hsubSing : ∀ X ∈ [D], KohnertLe X D₀ := fun X hX ↦ (List.mem_singleton.mp hX) ▸ hD
      rw [movedRows_congr hchainEq _ hsubSing r c, movedRows_singleton, Finset.card_empty,
        room_eq_zero_of_kohnertMove_eq_self hmem₁ (hmin r₁)]
    · cases hmr : minMovableRow? D with
      | none => exact absurd (minMovableRow?_eq_none_iff.mp hmr) hmin
      | some s =>
        obtain ⟨hne, hleast⟩ := minMovableRow?_eq_some_iff.mp hmr
        have hstepEq : greedyMaxStep D = kohnertMove D s := by rw [greedyMaxStep_def, hmr]
        set D' := kohnertMove D s
        have hD' : KohnertLe D' D₀ := (kohnertLe_kohnertMove D s).trans hD
        have hchain' := isKohnertChain_greedyMaxChain D'; have hhead' := head?_greedyMaxChain D'
        cases hEq' : greedyMaxChain D' with
        | nil => rw [hEq'] at hchain'; exact absurd rfl hchain'.1
        | cons D'' rest =>
          rw [hEq'] at hhead'
          have hD'' : D'' = D' := by simpa only [List.head?_cons, Option.some.injEq] using hhead'
          subst hD''
          have hchainEq : greedyMaxChain D = D :: D' :: rest := by
            rw [greedyMaxChain_of_not_isMinimalDiagram hmin, hstepEq, hEq']
          have hih := ih _ (hn ▸ rowSum_kohnertMove_lt hne) D' rfl hD' r c hrc
          have hsubAll : ∀ X ∈ D :: D' :: rest, KohnertLe X D₀ := fun X hX ↦
            (isKohnertChain_kohnertLe (isKohnertChain_greedyMaxChain D)
              (head?_greedyMaxChain D) X (hchainEq ▸ hX)).trans hD
          have hsubTail : ∀ X ∈ D' :: rest, KohnertLe X D₀ :=
            fun X hX ↦ hsubAll X (List.mem_cons_of_mem D hX)
          have hchainList : IsKohnertChain (D :: D' :: rest) :=
            hchainEq ▸ isKohnertChain_greedyMaxChain D
          rw [movedRows_congr hchainEq _ hsubAll r c]
          rw [movedRows_congr hEq' _ hsubTail r c] at hih
          obtain ⟨d, s', hrm, htgt, hIns⟩ :=
            exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
          rcases lt_trichotomy s r₁ with hlt | hsEq | hgt
          · have hmiss : ¬ (D' = kohnertMove D r₁ ∧ D' ≠ D ∧ IsRightmostInRow D r₁ c) :=
              fun ⟨hEq'', _, _⟩ ↦ ne_of_lt hlt (kohnertMove_injective_row hEq'' hne)
            rw [movedRows_cons_cons_miss hrc hmiss, hih]
            exact room_eq_of_kohnertStep_of_row_le hD hD' hrc hrm htgt hIns (le_of_lt hlt)
              (fun h ↦ ne_of_lt hlt (Prod.mk.inj h).1)
          · by_cases hdc : d = c
            · subst hdc
              have hs_step : D' = kohnertMove D r₁ := hsEq ▸ rfl
              have hs_rm : IsRightmostInRow D r₁ d := hsEq ▸ hrm
              have hs_tgt : IsKohnertTarget D r₁ s' d := hsEq ▸ htgt
              have hs_ins : D' = insert (s', d) (D.erase (r₁, d)) := hsEq ▸ hIns
              rw [card_movedRows_cons_cons_hit hchainList hsubAll hrc hs_step hne hs_rm, hih]
              exact room_add_one_of_kohnertStep_hit hD hD' hrc hs_rm hs_tgt hs_ins
            · have hmiss : ¬ (D' = kohnertMove D r₁ ∧ D' ≠ D ∧ IsRightmostInRow D r₁ c) :=
                fun ⟨_, _, hrm'⟩ ↦ hdc (hrm.unique (hsEq.symm ▸ hrm'))
              rw [movedRows_cons_cons_miss hrc hmiss, hih]
              exact room_eq_of_kohnertStep_of_row_le hD hD' hrc hrm htgt hIns (le_of_eq hsEq)
                (fun h ↦ hdc (Prod.mk.inj h).2)
          · have hmiss : ¬ (D' = kohnertMove D r₁ ∧ D' ≠ D ∧ IsRightmostInRow D r₁ c) :=
              fun ⟨hEq'', _, _⟩ ↦ ne_of_gt hgt (kohnertMove_injective_row hEq'' hne)
            have hzero : room D r₁ c = 0 :=
              room_eq_zero_of_kohnertMove_eq_self hmem₁ (hleast r₁ hgt)
            have hle : room D' (standardCellRow D₀ D' hD' r c hrc) c ≤ room D r₁ c :=
              room_le_of_kohnertStep hD ⟨s, rfl, hne⟩ r c hrc
            rw [movedRows_cons_cons_miss hrc hmiss, hih]; omega

/-- Tightness of the room upper bound: along the bottom-most greedy chain `Γ(D₀)`, every cell
`(r, c) ∈ D₀` achieves `|R_{Γ(D₀)}(D₀, r, c)| = room_{D₀}(r, c)`. -/
theorem card_movedRows_greedyMaxChain_eq_room (D₀ : Diagram) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    (movedRows D₀ (greedyMaxChain D₀)
      (isKohnertChain_kohnertLe (isKohnertChain_greedyMaxChain D₀) (head?_greedyMaxChain D₀))
      r c).card = room D₀ r c := by
  simpa only [standardCellRow_self] using
    card_movedRows_greedyMaxChain_eq_room_aux D₀ (rowSum D₀) D₀ rfl (kohnertLe_refl D₀) r c hrc

/-! ### Main Formula for `MC(D)` and `rk(D)` (Theorem 3.1) -/

private theorem length_greedyMaxChain_sub_one_eq_sum_room (D : Diagram) :
    (greedyMaxChain D).length - 1 = ∑ p ∈ D, room D p.1 p.2 := by
  have hsum := length_sub_one_eq_sum_card_movedRows (isKohnertChain_greedyMaxChain D)
    (isKohnertChain_kohnertLe (isKohnertChain_greedyMaxChain D) (head?_greedyMaxChain D))
  have heq := Finset.sum_congr rfl fun p (hp : p ∈ D) ↦
    card_movedRows_greedyMaxChain_eq_room D p.1 p.2 hp
  omega

/-- For every diagram `D`, the maximum number of nontrivial Kohnert moves `MC(D)` equals the sum
of `room_D(r, c)` over all cells `(r, c) ∈ D`. -/
theorem maxKohnertMoves_eq_sum_room (D : Diagram) :
    maxKohnertMoves D = ∑ p ∈ D, room D p.1 p.2 := by
  apply maxKohnertMoves_eq_of_le_of_exists
  · intro _ _ seq hseq
    obtain ⟨L, hL, hhead, _, hlen⟩ := exists_isKohnertChain_of_isValidKohnertSeq hseq
    have hhead? : L.head? = some D := by
      cases L with | nil => exact absurd rfl hL.1 | cons _ _ =>
        simp only [List.head_cons] at hhead; simp only [List.head?_cons, hhead]
    have hsum := length_sub_one_eq_sum_card_movedRows hL (isKohnertChain_kohnertLe hL hhead?)
    have hle := Finset.sum_le_sum fun p (hp : p ∈ D) ↦
      card_movedRows_le_room D L hL hhead? p.1 p.2 hp
    omega
  · refine ⟨applyMoves D (greedyMaxSeq D), applyMoves_greedyMaxSeq_mem_minimalDiagrams D,
      greedyMaxSeq D, isValidKohnertSeq_greedyMaxSeq D, ?_⟩
    have h1 := length_greedyMaxSeq_add_one D
    have h2 := length_greedyMaxChain_sub_one_eq_sum_room D; omega

/-- The bottom-most greedy move sequence `greedyMaxSeq D` achieves the maximum possible number of
nontrivial Kohnert moves `MC(D)`. -/
theorem length_greedyMaxSeq_eq_maxKohnertMoves (D : Diagram) :
    (greedyMaxSeq D).length = maxKohnertMoves D := by
  rw [maxKohnertMoves_eq_sum_room]
  have h1 := length_greedyMaxSeq_add_one D
  have h2 := length_greedyMaxChain_sub_one_eq_sum_room D; omega

/-- For every diagram `D`, the rank `rk(D)` of the Kohnert poset `P(D)` equals the sum of
`room_D(r, c)` over all cells `(r, c) ∈ D`. -/
theorem kohnertPosetRank_eq_sum_room (D : Diagram) :
    kohnertPosetRank D = ∑ p ∈ D, room D p.1 p.2 := by
  rw [← maxKohnertMoves_eq_kohnertPosetRank, maxKohnertMoves_eq_sum_room]

/-! ### Worked Examples -/

/-- The 17-cell diagram illustrating the room formula for `MC(D)`. -/
@[expose] def exampleDiagramMC : Diagram :=
  {(2, 1), (2, 2), (2, 4), (3, 3), (3, 6), (3, 8), (4, 2), (4, 4), (4, 5),
   (5, 2), (5, 3), (5, 4), (6, 6), (6, 7), (6, 8), (7, 2), (7, 3)}

/-- For the 17-cell diagram `exampleDiagramMC`, the maximum number of Kohnert moves is `41`. -/
theorem maxKohnertMoves_exampleDiagramMC : maxKohnertMoves exampleDiagramMC = 41 := by
  rw [maxKohnertMoves_eq_sum_room]; decide

/-- The room sum of `exampleDiagram₀` equals `3`, matching `maxKohnertMoves_exampleDiagram₀`. -/
theorem sum_room_exampleDiagram₀ : ∑ p ∈ exampleDiagram₀, room exampleDiagram₀ p.1 p.2 = 3 := by
  decide

end Papers.arxiv_2509_17170
