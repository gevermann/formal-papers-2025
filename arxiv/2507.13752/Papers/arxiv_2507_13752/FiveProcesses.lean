module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Xueliang Li, "On the local
   metric dimension of $K_5$-free graphs", arXiv:2507.13752, https://arxiv.org/abs/2507.13752.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13752.Decomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Five Greedy Resolving-Set Processes and Cardinality Bound `(3/2)|S| ≤ |V|`

This module formalizes the interaction sets `\tau_{i,4}`, the five resolving-set construction
processes `(1.1)–(5.3)` from `DA18483R1.tex:227-362`, their
existence under `G.CliqueFree 5`, the structural cover invariants needed for resolving adjacent
pairs, and the cardinality bound `3 * S.card ≤ 2 * Fintype.card V`.

It distinguishes the repaired five-process result `IsRepairedFiveProcessResult` (omitting `V_7`
from `(5.2)` so `S ⊆ V \ V_7` satisfies `3 * |S| ≤ 2 * |V|`) from the literal `DA18483R1.tex`
statement `IsLiteralFiveProcessResult` (which appends `activeVerts d.packs 6` in `(5.2)`), and
provides the single-`H_3` cardinality helpers used to certify the `(5.2)` erratum.

## Main declarations

* `Papers.arxiv_2507_13752.tau`, `Papers.arxiv_2507_13752.mem_tau_iff`,
  `Papers.arxiv_2507_13752.tau_subset`, `Papers.arxiv_2507_13752.disjoint_sdiff_tau`.
* `Papers.arxiv_2507_13752.StepH1`, `Papers.arxiv_2507_13752.StepH2`,
  `Papers.arxiv_2507_13752.StepH3`, `Papers.arxiv_2507_13752.ProcessSeq`,
  `Papers.arxiv_2507_13752.process4Set`, `Papers.arxiv_2507_13752.process5Core`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult`,
  `Papers.arxiv_2507_13752.IsLiteralFiveProcessResult`.
* `Papers.arxiv_2507_13752.exists_repairedFiveProcessResult`,
  `Papers.arxiv_2507_13752.exists_literalFiveProcessResult`.
* `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.XFinal_subset`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.not_adj_of_mem_XFinal`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.disjoint_v7`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.subset_sdiff_v7`,
  `Papers.arxiv_2507_13752.IsLiteralFiveProcessResult.card_eq_add_v7`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.cover_H1`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.cover_H2`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.cover_H3`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.cover_H4_consumed`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.cover_H5`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.cover_H6`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.three_mul_card_le_two_mul_card`,
  `Papers.arxiv_2507_13752.IsRepairedFiveProcessResult.card_eq_three_of_single_H3`,
  `Papers.arxiv_2507_13752.IsLiteralFiveProcessResult.card_eq_three_add_v7_of_single_H3`.

## Source correspondence

* `DA18483R1.tex:227`: interaction set `\tau_{i,4}(H, \mathcal{X})`.
* `DA18483R1.tex:232-358`: processes `1`–`5` (`StepH1`, `StepH2`, `StepH3`, `process4Set`,
  `process5Core`, `IsRepairedFiveProcessResult`, `IsLiteralFiveProcessResult`), repairing the
  line 310 typo `H_i^2 → H_i^3`.
* `DA18483R1.tex:360-361`: cardinality bound `3 * |S| ≤ 2 * |V|`.

## Formalization Notes

* Line 310 (`(3.4)`): `τ_{3,4}(H_i^2, X)` corrected to `τ_{3,4}(H_i^3, X)` in `StepH3`.
* Line 351 (`(5.2)`): `S = S ∪ H_7(G)` preserved verbatim in `IsLiteralFiveProcessResult` and
  omitted in `IsRepairedFiveProcessResult`.
-/

public section

namespace Papers.arxiv_2507_13752

open SimpleGraph

/-! ### 1. Interaction set `\tau_{i,4}(H, \mathcal{X})` -/

section Tau

/-- Interaction set `\tau(H, X)` (`DA18483R1.tex:227`): elements `f ∈ X` having at least one
edge in `G` to `H`. -/
noncomputable def tau {V : Type*} {G : SimpleGraph V} {k : Fin 6} (H : graphH k ↪g G)
    (X : Finset (graphH 3 ↪g G)) : Finset (graphH 3 ↪g G) := by
  classical
  exact X.filter fun f ↦ ∃ (a : Fin (modelOrder k)) (b : Fin 4), G.Adj (H a) (f b)

/-- Membership characterization of `tau H X` in terms of `embVerts`. -/
theorem mem_tau_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {H : graphH k ↪g G} {X : Finset (graphH 3 ↪g G)} {f : graphH 3 ↪g G} :
    f ∈ tau H X ↔ f ∈ X ∧ ∃ a ∈ embVerts H, ∃ b ∈ embVerts f, G.Adj a b := by
  classical
  unfold tau
  rw [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨H a, apply_mem_embVerts H a, f b, apply_mem_embVerts f b, hab⟩
  · rintro ⟨_, ha, _, hb, hab⟩
    rw [mem_embVerts_iff] at ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a', b', hab⟩

/-- `tau H X` is a subset of `X`. -/
theorem tau_subset {V : Type*} {G : SimpleGraph V} {k : Fin 6} (H : graphH k ↪g G)
    (X : Finset (graphH 3 ↪g G)) : tau H X ⊆ X := by
  classical
  unfold tau
  exact Finset.filter_subset _ X

/-- `X \ tau H X` and `tau H X` are disjoint. -/
theorem disjoint_sdiff_tau {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (H : graphH k ↪g G) (X : Finset (graphH 3 ↪g G)) : Disjoint (X \ tau H X) (tau H X) :=
  Finset.sdiff_disjoint

end Tau

/-! ### 2. Faithful step and sequence relations for Processes 1–5 -/

section ProcessDefs

/-- Single step `(1.3)–(1.6)` of Process 1 for `H : graphH 0 ↪g G`. -/
inductive StepH1 {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    graphH 0 ↪g G → Finset V → Finset (graphH 3 ↪g G) →
      Finset V → Finset (graphH 3 ↪g G) → Prop
  | zero (H : graphH 0 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G)) :
      (tau H X).card = 0 →
      StepH1 G H S X (S ∪ (embVerts H \ {H (3 : Fin 5), H (4 : Fin 5)})) (X \ tau H X)
  | one (H : graphH 0 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (X₁ : graphH 3 ↪g G) (l₁ l₂ : Fin 5) (x₁ x₂ : V) :
      (tau H X).card = 1 → X₁ ∈ tau H X → l₁ ≠ l₂ →
      x₁ ∈ embVerts X₁ → x₂ ∈ embVerts X₁ → x₁ ≠ x₂ →
      Nonempty ((G.induce ({H l₁, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      StepH1 G H S X
        (S ∪ (embVerts H \ {H l₂}) ∪ (embVerts X₁ \ {x₁, x₂})) (X \ tau H X)
  | two (H : graphH 0 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (X₁ X₂ : graphH 3 ↪g G) (l z₁ z₂ : Fin 5) (x₁₁ x₁₂ x₂₁ x₂₂ : V) :
      (tau H X).card = 2 → X₁ ∈ tau H X → X₂ ∈ tau H X → X₁ ≠ X₂ →
      (G.induce ((embVerts H \ {H l} ∪ embVerts X₁ ∪ embVerts X₂ : Finset V) :
        Set V)).Connected →
      z₁ ≠ l → z₂ ≠ l →
      x₁₁ ∈ embVerts X₁ → x₁₂ ∈ embVerts X₁ → x₁₁ ≠ x₁₂ →
      Nonempty ((G.induce ({H z₁, x₁₁, x₁₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      x₂₁ ∈ embVerts X₂ → x₂₂ ∈ embVerts X₂ → x₂₁ ≠ x₂₂ →
      Nonempty ((G.induce ({H z₂, x₂₁, x₂₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      StepH1 G H S X
        (S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁₁, x₁₂}) ∪
          (embVerts X₂ \ {x₂₁, x₂₂}))
        (X \ tau H X)
  | geThree (H : graphH 0 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (x₁ x₂ : (graphH 3 ↪g G) → V) (z : (graphH 3 ↪g G) → Fin 5) :
      3 ≤ (tau H X).card →
      (∀ Y ∈ tau H X, x₁ Y ∈ embVerts Y ∧ x₂ Y ∈ embVerts Y ∧ x₁ Y ≠ x₂ Y ∧
        Nonempty ((G.induce ({H (z Y), x₁ Y, x₂ Y} : Set V) : SimpleGraph _) ≃g pathGraph 3)) →
      StepH1 G H S X
        (S ∪ embVerts H ∪ (tau H X).biUnion fun Y ↦ embVerts Y \ {x₁ Y, x₂ Y})
        (X \ tau H X)

/-- Single step `(2.3)–(2.6)` of Process 2 for `H : graphH 1 ↪g G`. -/
inductive StepH2 {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    graphH 1 ↪g G → Finset V → Finset (graphH 3 ↪g G) →
      Finset V → Finset (graphH 3 ↪g G) → Prop
  | zero (H : graphH 1 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G)) :
      (tau H X).card = 0 →
      StepH2 G H S X (S ∪ (embVerts H \ {H (1 : Fin 5), H (2 : Fin 5)})) (X \ tau H X)
  | one (H : graphH 1 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (X₁ : graphH 3 ↪g G) (l₁ : Fin 4) (l₂ : Fin 5) (x₁ x₂ : V) :
      (tau H X).card = 1 → X₁ ∈ tau H X →
      (G.induce ((embVerts H \ {H l₁.castSucc} ∪ embVerts X₁ : Finset V) :
        Set V)).Connected →
      l₂ ≠ l₁.castSucc →
      x₁ ∈ embVerts X₁ → x₂ ∈ embVerts X₁ → x₁ ≠ x₂ →
      Nonempty ((G.induce ({H l₂, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      StepH2 G H S X
        (S ∪ (embVerts H \ {H l₁.castSucc}) ∪ (embVerts X₁ \ {x₁, x₂})) (X \ tau H X)
  | two (H : graphH 1 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (X₁ X₂ : graphH 3 ↪g G) (l₁ : Fin 4) (l₂ l₃ : Fin 5) (x₁₁ x₁₂ x₂₁ x₂₂ : V) :
      (tau H X).card = 2 → X₁ ∈ tau H X → X₂ ∈ tau H X → X₁ ≠ X₂ →
      (G.induce ((embVerts H \ {H l₁.castSucc} ∪ embVerts X₁ ∪ embVerts X₂ : Finset V) :
        Set V)).Connected →
      l₂ ≠ l₁.castSucc → l₃ ≠ l₁.castSucc →
      x₁₁ ∈ embVerts X₁ → x₁₂ ∈ embVerts X₁ → x₁₁ ≠ x₁₂ →
      Nonempty ((G.induce ({H l₂, x₁₁, x₁₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      x₂₁ ∈ embVerts X₂ → x₂₂ ∈ embVerts X₂ → x₂₁ ≠ x₂₂ →
      Nonempty ((G.induce ({H l₃, x₂₁, x₂₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      StepH2 G H S X
        (S ∪ (embVerts H \ {H l₁.castSucc}) ∪ (embVerts X₁ \ {x₁₁, x₁₂}) ∪
          (embVerts X₂ \ {x₂₁, x₂₂}))
        (X \ tau H X)
  | geThree (H : graphH 1 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (x₁ x₂ : (graphH 3 ↪g G) → V) (z : (graphH 3 ↪g G) → Fin 5) :
      3 ≤ (tau H X).card →
      (∀ Y ∈ tau H X, x₁ Y ∈ embVerts Y ∧ x₂ Y ∈ embVerts Y ∧ x₁ Y ≠ x₂ Y ∧
        Nonempty ((G.induce ({H (z Y), x₁ Y, x₂ Y} : Set V) : SimpleGraph _) ≃g pathGraph 3)) →
      StepH2 G H S X
        (S ∪ embVerts H ∪ (tau H X).biUnion fun Y ↦ embVerts Y \ {x₁ Y, x₂ Y})
        (X \ tau H X)

/-- Single step `(3.3)–(3.6)` of Process 3 for `H : graphH 2 ↪g G` (repairing L310
`H_i^2 → H_i^3`). -/
inductive StepH3 {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    graphH 2 ↪g G → Finset V → Finset (graphH 3 ↪g G) →
      Finset V → Finset (graphH 3 ↪g G) → Prop
  | zero (H : graphH 2 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G)) :
      (tau H X).card = 0 →
      StepH3 G H S X (S ∪ (embVerts H \ {H (0 : Fin 5), H (1 : Fin 5)})) (X \ tau H X)
  | one (H : graphH 2 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (X₁ : graphH 3 ↪g G) (l₁ : Fin 4) (l₂ : Fin 5) (x₁ x₂ : V) :
      (tau H X).card = 1 → X₁ ∈ tau H X →
      (∃ a ∈ embVerts H \ {H l₁.castSucc}, ∃ b ∈ embVerts X₁, G.Adj a b) →
      l₂ ≠ l₁.castSucc →
      x₁ ∈ embVerts X₁ → x₂ ∈ embVerts X₁ → x₁ ≠ x₂ →
      Nonempty ((G.induce ({H l₂, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      StepH3 G H S X
        (S ∪ (embVerts H \ {H l₁.castSucc}) ∪ (embVerts X₁ \ {x₁, x₂})) (X \ tau H X)
  | two (H : graphH 2 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (X₁ X₂ : graphH 3 ↪g G) (l₁ : Fin 4) (l₂ l₃ : Fin 5) (x₁₁ x₁₂ x₂₁ x₂₂ : V) :
      (tau H X).card = 2 → X₁ ∈ tau H X → X₂ ∈ tau H X → X₁ ≠ X₂ →
      (∃ a ∈ embVerts H \ {H l₁.castSucc}, ∃ b ∈ embVerts X₁, G.Adj a b) →
      (∃ a ∈ embVerts H \ {H l₁.castSucc}, ∃ b ∈ embVerts X₂, G.Adj a b) →
      l₂ ≠ l₁.castSucc → l₃ ≠ l₁.castSucc →
      x₁₁ ∈ embVerts X₁ → x₁₂ ∈ embVerts X₁ → x₁₁ ≠ x₁₂ →
      Nonempty ((G.induce ({H l₂, x₁₁, x₁₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      x₂₁ ∈ embVerts X₂ → x₂₂ ∈ embVerts X₂ → x₂₁ ≠ x₂₂ →
      Nonempty ((G.induce ({H l₃, x₂₁, x₂₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) →
      StepH3 G H S X
        (S ∪ (embVerts H \ {H l₁.castSucc}) ∪ (embVerts X₁ \ {x₁₁, x₁₂}) ∪
          (embVerts X₂ \ {x₂₁, x₂₂}))
        (X \ tau H X)
  | geThree (H : graphH 2 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
      (x₁ x₂ : (graphH 3 ↪g G) → V) (z : (graphH 3 ↪g G) → Fin 5) :
      3 ≤ (tau H X).card →
      (∀ Y ∈ tau H X, x₁ Y ∈ embVerts Y ∧ x₂ Y ∈ embVerts Y ∧ x₁ Y ≠ x₂ Y ∧
        Nonempty ((G.induce ({H (z Y), x₁ Y, x₂ Y} : Set V) : SimpleGraph _) ≃g pathGraph 3)) →
      StepH3 G H S X
        (S ∪ embVerts H ∪ (tau H X).biUnion fun Y ↦ embVerts Y \ {x₁ Y, x₂ Y})
        (X \ tau H X)

/-- Sequential execution of `step` over a list `packs` from initial state `(S₀, X₀)` to
final state `(S₁, X₁)`. -/
inductive ProcessSeq {α β γ : Type*} (step : α → β → γ → β → γ → Prop) :
    List α → β → γ → β → γ → Prop
  | nil (S : β) (X : γ) : ProcessSeq step [] S X S X
  | cons {H : α} {rest : List α} {S₀ S₁ S₂ : β} {X₀ X₁ X₂ : γ} :
      step H S₀ X₀ S₁ X₁ → ProcessSeq step rest S₁ X₁ S₂ X₂ →
      ProcessSeq step (H :: rest) S₀ X₀ S₂ X₂

/-- Vertices contributed by Process 4 (`(4.1)–(4.3)`): `{H 0, H 1}` for each `H ∈ d.packs 4`. -/
def process4Set {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) : Finset V :=
  (d.packs 4).foldr (fun H acc ↦ {H (0 : Fin 3), H (1 : Fin 3)} ∪ acc) ∅

/-- Vertices contributed by Process 5 (`(5.3)`): `{H 0}` for each `H ∈ d.packs 5`. -/
def process5Core {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) : Finset V :=
  (d.packs 5).foldr (fun H acc ↦ {H (0 : Fin 2)} ∪ acc) ∅

/-- Repaired five-process outcome `(S, XFinal)` (Processes 1–3 followed by Process 4 and
Process 5 without appending `H_7(G)` in `(5.2)`). -/
def IsRepairedFiveProcessResult {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (S : Finset V) (XFinal : Finset (graphH 3 ↪g G)) : Prop :=
  ∃ (S₁ S₂ S₃ : Finset V) (X₁ X₂ : Finset (graphH 3 ↪g G)),
    ProcessSeq (StepH1 G) (d.packs 0) ∅ (d.packs 3).toFinset S₁ X₁ ∧
    ProcessSeq (StepH2 G) (d.packs 1) S₁ X₁ S₂ X₂ ∧
    ProcessSeq (StepH3 G) (d.packs 2) S₂ X₂ S₃ XFinal ∧
    S = S₃ ∪ process4Set d ∪ process5Core d

/-- Literal `DA18483R1.tex` `(5.2)` outcome `S_lit = S ∪ activeVerts d.packs 6`. -/
def IsLiteralFiveProcessResult {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (S_lit : Finset V) : Prop :=
  ∃ S XFinal, IsRepairedFiveProcessResult d S XFinal ∧ S_lit = S ∪ activeVerts d.packs 6

end ProcessDefs

/-! ### 3. Connectivity helpers and existence under `G.CliqueFree 5` -/

section Existence

private lemma stepH1_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 0 ↪g G} {S X S' X'} (h : StepH1 G H S X S' X') : S ⊆ S' ∧ X' ⊆ X := by
  cases h <;> exact ⟨by intro v hv; simp [hv], Finset.sdiff_subset⟩

private lemma stepH2_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 1 ↪g G} {S X S' X'} (h : StepH2 G H S X S' X') : S ⊆ S' ∧ X' ⊆ X := by
  cases h <;> exact ⟨by intro v hv; simp [hv], Finset.sdiff_subset⟩

private lemma stepH3_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 2 ↪g G} {S X S' X'} (h : StepH3 G H S X S' X') : S ⊆ S' ∧ X' ⊆ X := by
  cases h <;> exact ⟨by intro v hv; simp [hv], Finset.sdiff_subset⟩

private lemma processSeq_mono {α β γ : Type*} [PartialOrder β] [PartialOrder γ]
    {step : α → β → γ → β → γ → Prop}
    (hstep : ∀ H S X S' X', step H S X S' X' → S ≤ S' ∧ X' ≤ X)
    {l S₀ X₀ S₁ X₁} (hp : ProcessSeq step l S₀ X₀ S₁ X₁) : S₀ ≤ S₁ ∧ X₁ ≤ X₀ := by
  induction hp with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons h1 _ ih =>
    obtain ⟨hs1, hx1⟩ := hstep _ _ _ _ _ h1
    exact ⟨hs1.trans ih.1, ih.2.trans hx1⟩

private lemma mem_embVerts_sdiff_singleton {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : Fin 6} (H : graphH k ↪g G) {z l : Fin (modelOrder k)} (hzl : z ≠ l) :
    H z ∈ embVerts H \ {H l} :=
  Finset.mem_sdiff.mpr
    ⟨apply_mem_embVerts H z, fun h ↦ hzl (H.injective (Finset.mem_singleton.mp h))⟩

private lemma induced_connected_of_cliqueFour {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (X : graphH 3 ↪g G) : (G.induce (embVerts X : Set V)).Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨X (0 : Fin 4), apply_mem_embVerts X _⟩⟩ }
  by_cases huv : u = v
  · subst huv; rfl
  · refine Adj.reachable ?_
    obtain ⟨a, ha⟩ := mem_embVerts_iff X u.1 |>.mp u.2
    obtain ⟨b, hb⟩ := mem_embVerts_iff X v.1 |>.mp v.2
    change G.Adj u.1 v.1; rw [← ha, ← hb]
    refine X.map_adj_iff.mpr ?_; rw [graphH_three]
    let a' : Fin 4 := a; let b' : Fin 4 := b
    have hadj : graphH4.Adj a' b' := by
      rw [graphH4_adj]
      exact fun hab ↦ huv (Subtype.ext (ha.symm.trans ((congrArg X hab).trans hb)))
    exact hadj

private lemma induced_connected_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : (G.induce (A : Set V)).Connected)
    (hB : (G.induce (B : Set V)).Connected)
    {a₀ b₀ : V} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hadj : G.Adj a₀ b₀) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Connected := by
  let liftA : (G.induce (A : Set V)) →g (G.induce ((A ∪ B : Finset V) : Set V)) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_left B x.2)⟩
      map_rel' := fun h ↦ h }
  let liftB : (G.induce (B : Set V)) →g (G.induce ((A ∪ B : Finset V) : Set V)) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_right A x.2)⟩
      map_rel' := fun h ↦ h }
  let a₀' : ((A ∪ B : Finset V) : Set V) := liftA ⟨a₀, ha₀⟩
  have hbridge : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable a₀' (liftB ⟨b₀, hb₀⟩) :=
    Adj.reachable hadj
  have hto_a0 : ∀ x : ((A ∪ B : Finset V) : Set V),
      (G.induce ((A ∪ B : Finset V) : Set V)).Reachable x a₀' := by
    rintro ⟨x, hx⟩; rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hxA | hxB
    · exact (hA ⟨x, hxA⟩ ⟨a₀, ha₀⟩).map liftA
    · exact ((hB ⟨x, hxB⟩ ⟨b₀, hb₀⟩).map liftB).trans hbridge.symm
  exact { preconnected := fun u v ↦ (hto_a0 u).trans (hto_a0 v).symm, nonempty := ⟨a₀'⟩ }

private lemma graphH_delete_connected_01 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : Fin 6} (H : graphH k ↪g G)
    (huniv : ∀ a b : Fin (modelOrder k), a ≠ b → (b : ℕ) ≤ 1 → G.Adj (H a) (H b))
    {l c : Fin (modelOrder k)} (hcl : c ≠ l) (hc1 : (c : ℕ) ≤ 1) :
    (G.induce ((embVerts H \ {H l} : Finset V) : Set V)).Connected := by
  let root : ((embVerts H \ {H l} : Finset V) : Set V) :=
    ⟨H c, mem_embVerts_sdiff_singleton H hcl⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨root⟩ }
  have hreach : ∀ x : ((embVerts H \ {H l} : Finset V) : Set V),
      (G.induce ((embVerts H \ {H l} : Finset V) : Set V)).Reachable x root := by
    rintro ⟨x, hx⟩
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_embVerts_iff] at hx
    obtain ⟨⟨a, rfl⟩, _⟩ := hx
    by_cases hac : a = c
    · subst hac; rfl
    · exact Adj.reachable (huniv a c hac hc1)
  exact (hreach u).trans (hreach v).symm

private lemma graphH1_delete_connected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 0 ↪g G) (l : Fin 5) :
    (G.induce ((embVerts H \ {H l} : Finset V) : Set V)).Connected := by
  let c : Fin 5 := if l = 0 then 1 else 0
  have hcl : c ≠ l := by dsimp [c]; split_ifs with h0 <;> [intro h; exact Ne.symm h0]; omega
  refine graphH_delete_connected_01 H (fun a b hab hb1 ↦ ?_) hcl
    (by dsimp [c]; split_ifs <;> decide)
  refine H.map_adj_iff.mpr ?_; rw [graphH_zero]
  let a' : Fin 5 := a; let b' : Fin 5 := b
  have hadj : graphH1.Adj a' b' := by
    rw [graphH1_adj]; refine ⟨hab, fun hs ↦ ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨_, hb4⟩ | ⟨hb3, _⟩ <;> omega
  exact hadj

private lemma graphH2_delete_connected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 1 ↪g G) (l : Fin 4) :
    (G.induce ((embVerts H \ {H l.castSucc} : Finset V) : Set V)).Connected := by
  let c : Fin 5 := if l = 0 then 1 else 0
  have hcl : c ≠ l.castSucc := by
    dsimp [c]; split_ifs with h0
    · subst h0; decide
    · intro h; exact h0 (Fin.ext (Fin.mk.inj h).symm)
  refine graphH_delete_connected_01 H (fun a b hab hb1 ↦ ?_) hcl
    (by dsimp [c]; split_ifs <;> decide)
  refine H.map_adj_iff.mpr ?_; rw [graphH_one]
  let a' : Fin 5 := a; let b' : Fin 5 := b
  have hadj : graphH2.Adj a' b' := by
    rw [graphH2_adj]; refine ⟨hab, ?_, ?_⟩ <;> intro hs <;>
      rcases Sym2.eq_iff.mp hs with ⟨_, hb4⟩ | ⟨hb23, _⟩ <;> omega
  exact hadj

private lemma propV_from_tau {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {k : Fin 6} (hk : k.val ≤ 2)
    {H : graphH k ↪g G} (hH : H ∈ d.packs k) {X_cur : Finset (graphH 3 ↪g G)}
    (hX_sub : X_cur ⊆ (d.packs 3).toFinset) {Y : graphH 3 ↪g G} (hY : Y ∈ tau H X_cur) :
    ∃ (z : Fin (modelOrder k)) (x₁ x₂ : V),
      x₁ ∈ embVerts Y ∧ x₂ ∈ embVerts Y ∧ x₁ ≠ x₂ ∧ G.Adj (H z) x₁ ∧
      Nonempty ((G.induce ({H z, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  obtain ⟨hYX, _, ha, _, hb, hadj⟩ := mem_tau_iff.mp hY
  rw [mem_embVerts_iff] at ha hb
  obtain ⟨z, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  have hYd : Y ∈ d.packs 3 := List.mem_toFinset.mp (hX_sub hYX)
  have hnot3 : H z ∉ activeVerts d.packs 3 := by
    intro h3
    have hz_u : H z ∈ unionVerts (d.packs k) :=
      embVerts_subset_unionVerts hH (apply_mem_embVerts H z)
    have hksucc : k.succ ≤ (3 : Fin 7) := by rw [Fin.le_def]; simp; omega
    have h3k := activeVerts_subset hksucc h3
    rw [activeVerts_succ] at h3k
    exact (Finset.mem_sdiff.mp h3k).2 hz_u
  obtain ⟨l, hlj, _, hiso⟩ := d.propV hcf hYd j hnot3 hadj.symm
  have hset : ({Y j, Y l, H z} : Set V) = {H z, Y j, Y l} := by
    ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset] at hiso
  exact ⟨z, Y j, Y l, apply_mem_embVerts Y j, apply_mem_embVerts Y l,
    fun h ↦ hlj.symm (Y.injective h), hadj, hiso⟩

private lemma exists_fin4_castSucc_ne_pair (z₁ z₂ : Fin 5) :
    ∃ l : Fin 4, z₁ ≠ l.castSucc ∧ z₂ ≠ l.castSucc := by
  let bad : Finset (Fin 4) :=
    Finset.univ.filter fun a : Fin 4 ↦ a.castSucc = z₁ ∨ a.castSucc = z₂
  have hbad_le : bad.card ≤ 2 := by
    have hmap : bad.image Fin.castSucc ⊆ ({z₁, z₂} : Finset (Fin 5)) := fun u hu ↦ by
      rw [Finset.mem_image] at hu; obtain ⟨a, ha, rfl⟩ := hu
      rw [Finset.mem_filter] at ha; simpa using ha.2
    rw [← Finset.card_image_of_injOn fun a _ b _ h ↦ Fin.castSucc_injective 4 h]
    exact (Finset.card_le_card hmap).trans Finset.card_le_two
  have hlt : bad.card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨l, fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Or.inl h.symm⟩),
    fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Or.inr h.symm⟩)⟩

private lemma exists_geThree_choices {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {k : Fin 6} (hk : k.val ≤ 2)
    (hk5 : modelOrder k = 5) {H : graphH k ↪g G} (hH : H ∈ d.packs k)
    {X : Finset (graphH 3 ↪g G)} (hX : X ⊆ (d.packs 3).toFinset) :
    ∃ (x₁ x₂ : (graphH 3 ↪g G) → V) (z : (graphH 3 ↪g G) → Fin (modelOrder k)),
      ∀ Y ∈ tau H X, x₁ Y ∈ embVerts Y ∧ x₂ Y ∈ embVerts Y ∧ x₁ Y ≠ x₂ Y ∧
        Nonempty ((G.induce ({H (z Y), x₁ Y, x₂ Y} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  classical
  have hex : ∀ Y ∈ tau H X, ∃ p : V × V × Fin (modelOrder k),
      p.1 ∈ embVerts Y ∧ p.2.1 ∈ embVerts Y ∧ p.1 ≠ p.2.1 ∧
      Nonempty ((G.induce ({H p.2.2, p.1, p.2.1} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
    intro Y hY
    obtain ⟨z, x₁, x₂, hx₁, hx₂, hxne, _, hiso⟩ := propV_from_tau d hcf hk hH hX hY
    exact ⟨(x₁, x₂, z), hx₁, hx₂, hxne, hiso⟩
  let fz : Fin (modelOrder k) := ⟨0, by rw [hk5]; decide⟩
  let x₁ : (graphH 3 ↪g G) → V :=
    fun Y ↦ if hY : Y ∈ tau H X then (Classical.choose (hex Y hY)).1 else Y (0 : Fin 4)
  let x₂ : (graphH 3 ↪g G) → V :=
    fun Y ↦ if hY : Y ∈ tau H X then (Classical.choose (hex Y hY)).2.1 else Y (0 : Fin 4)
  let zf : (graphH 3 ↪g G) → Fin (modelOrder k) :=
    fun Y ↦ if hY : Y ∈ tau H X then (Classical.choose (hex Y hY)).2.2 else fz
  refine ⟨x₁, x₂, zf, fun Y hY ↦ ?_⟩
  have hx₁ : x₁ Y = (Classical.choose (hex Y hY)).1 := by dsimp only [x₁]; split_ifs; rfl
  have hx₂ : x₂ Y = (Classical.choose (hex Y hY)).2.1 := by dsimp only [x₂]; split_ifs; rfl
  have hzf : zf Y = (Classical.choose (hex Y hY)).2.2 := by dsimp only [zf]; split_ifs; rfl
  rw [hx₁, hx₂, hzf]
  exact Classical.choose_spec (hex Y hY)

private lemma exists_fin5_ne (z : Fin 5) : ∃ l : Fin 5, z ≠ l :=
  ⟨if z = 0 then 1 else 0, by fin_cases z <;> decide⟩

private lemma exists_fin4_castSucc_ne (z : Fin 5) : ∃ l : Fin 4, z ≠ l.castSucc :=
  ⟨if z = 0 then 1 else 0, by fin_cases z <;> decide⟩

private lemma exists_stepH1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {H : graphH 0 ↪g G} (hH : H ∈ d.packs 0)
    (S : Finset V) {X : Finset (graphH 3 ↪g G)} (hX : X ⊆ (d.packs 3).toFinset) :
    ∃ S' X', StepH1 G H S X S' X' := by
  let T := tau H X
  rcases Nat.lt_trichotomy T.card 2 with hlt2 | h2 | hgt2
  · rcases Nat.lt_trichotomy T.card 1 with hlt1 | h1 | hgt1
    · exact ⟨_, _, StepH1.zero H S X (Nat.lt_one_iff.mp hlt1)⟩
    · obtain ⟨X₁, hX₁_eq⟩ := Finset.card_eq_one.mp h1
      have hX₁ : X₁ ∈ T := hX₁_eq ▸ Finset.mem_singleton_self X₁
      obtain ⟨z, x₁, x₂, hx₁, hx₂, hx₁₂, _, hiso⟩ :=
        propV_from_tau d hcf (by decide : (0 : Fin 6).val ≤ 2) hH hX hX₁
      obtain ⟨l₂, hzl₂⟩ := exists_fin5_ne z
      exact ⟨_, _, StepH1.one H S X X₁ z l₂ x₁ x₂ h1 hX₁ hzl₂ hx₁ hx₂ hx₁₂ hiso⟩
    · omega
  · obtain ⟨X₁, X₂, hne, hT⟩ := Finset.card_eq_two.mp h2
    have hX₁ : X₁ ∈ T := hT ▸ Finset.mem_insert_self X₁ {X₂}
    have hX₂ : X₂ ∈ T := hT ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self X₂)
    obtain ⟨z₁, x₁₁, x₁₂, hx₁₁, hx₁₂, hx₁_ne, hadj₁, hiso₁⟩ :=
      propV_from_tau d hcf (by decide : (0 : Fin 6).val ≤ 2) hH hX hX₁
    obtain ⟨z₂, x₂₁, x₂₂, hx₂₁, hx₂₂, hx₂_ne, hadj₂, hiso₂⟩ :=
      propV_from_tau d hcf (by decide : (0 : Fin 6).val ≤ 2) hH hX hX₂
    let z₁' : Fin 5 := z₁; let z₂' : Fin 5 := z₂
    have hlt : ({z₁', z₂'} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_two (by decide)
    obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have hz₁l : z₁' ≠ l := Ne.symm hl.1; have hz₂l : z₂' ≠ l := Ne.symm hl.2
    have hconn1 := induced_connected_union (graphH1_delete_connected H l)
      (induced_connected_of_cliqueFour X₁) (mem_embVerts_sdiff_singleton H hz₁l) hx₁₁ hadj₁
    have hconn2 := induced_connected_union hconn1 (induced_connected_of_cliqueFour X₂)
      (Finset.mem_union_left _ (mem_embVerts_sdiff_singleton H hz₂l)) hx₂₁ hadj₂
    exact ⟨_, _, StepH1.two H S X X₁ X₂ l z₁' z₂' x₁₁ x₁₂ x₂₁ x₂₂ h2 hX₁ hX₂ hne hconn2
      hz₁l hz₂l hx₁₁ hx₁₂ hx₁_ne hiso₁ hx₂₁ hx₂₂ hx₂_ne hiso₂⟩
  · obtain ⟨x₁, x₂, z, hz⟩ :=
      exists_geThree_choices d hcf (by decide : (0 : Fin 6).val ≤ 2) modelOrder_zero hH hX
    exact ⟨_, _, StepH1.geThree H S X x₁ x₂ z (Nat.succ_le_of_lt hgt2) hz⟩

private lemma exists_stepH2 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {H : graphH 1 ↪g G} (hH : H ∈ d.packs 1)
    (S : Finset V) {X : Finset (graphH 3 ↪g G)} (hX : X ⊆ (d.packs 3).toFinset) :
    ∃ S' X', StepH2 G H S X S' X' := by
  let T := tau H X
  rcases Nat.lt_trichotomy T.card 2 with hlt2 | h2 | hgt2
  · rcases Nat.lt_trichotomy T.card 1 with hlt1 | h1 | hgt1
    · exact ⟨_, _, StepH2.zero H S X (Nat.lt_one_iff.mp hlt1)⟩
    · obtain ⟨X₁, hX₁_eq⟩ := Finset.card_eq_one.mp h1
      have hX₁ : X₁ ∈ T := hX₁_eq ▸ Finset.mem_singleton_self X₁
      obtain ⟨z, x₁, x₂, hx₁, hx₂, hx₁₂, hadj, hiso⟩ :=
        propV_from_tau d hcf (by decide : (1 : Fin 6).val ≤ 2) hH hX hX₁
      obtain ⟨l₁, hzl₁⟩ := exists_fin4_castSucc_ne z
      have hconn := induced_connected_union (graphH2_delete_connected H l₁)
        (induced_connected_of_cliqueFour X₁) (mem_embVerts_sdiff_singleton H hzl₁) hx₁ hadj
      exact ⟨_, _, StepH2.one H S X X₁ l₁ z x₁ x₂ h1 hX₁ hconn hzl₁ hx₁ hx₂ hx₁₂ hiso⟩
    · omega
  · obtain ⟨X₁, X₂, hne, hT⟩ := Finset.card_eq_two.mp h2
    have hX₁ : X₁ ∈ T := hT ▸ Finset.mem_insert_self X₁ {X₂}
    have hX₂ : X₂ ∈ T := hT ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self X₂)
    obtain ⟨z₁, x₁₁, x₁₂, hx₁₁, hx₁₂, hx₁_ne, hadj₁, hiso₁⟩ :=
      propV_from_tau d hcf (by decide : (1 : Fin 6).val ≤ 2) hH hX hX₁
    obtain ⟨z₂, x₂₁, x₂₂, hx₂₁, hx₂₂, hx₂_ne, hadj₂, hiso₂⟩ :=
      propV_from_tau d hcf (by decide : (1 : Fin 6).val ≤ 2) hH hX hX₂
    obtain ⟨l₁, hz₁l, hz₂l⟩ := exists_fin4_castSucc_ne_pair z₁ z₂
    have hconn1 := induced_connected_union (graphH2_delete_connected H l₁)
      (induced_connected_of_cliqueFour X₁) (mem_embVerts_sdiff_singleton H hz₁l) hx₁₁ hadj₁
    have hconn2 := induced_connected_union hconn1 (induced_connected_of_cliqueFour X₂)
      (Finset.mem_union_left _ (mem_embVerts_sdiff_singleton H hz₂l)) hx₂₁ hadj₂
    exact ⟨_, _, StepH2.two H S X X₁ X₂ l₁ z₁ z₂ x₁₁ x₁₂ x₂₁ x₂₂ h2 hX₁ hX₂ hne hconn2
      hz₁l hz₂l hx₁₁ hx₁₂ hx₁_ne hiso₁ hx₂₁ hx₂₂ hx₂_ne hiso₂⟩
  · obtain ⟨x₁, x₂, z, hz⟩ :=
      exists_geThree_choices d hcf (by decide : (1 : Fin 6).val ≤ 2) modelOrder_one hH hX
    exact ⟨_, _, StepH2.geThree H S X x₁ x₂ z (Nat.succ_le_of_lt hgt2) hz⟩

private lemma exists_stepH3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {H : graphH 2 ↪g G} (hH : H ∈ d.packs 2)
    (S : Finset V) {X : Finset (graphH 3 ↪g G)} (hX : X ⊆ (d.packs 3).toFinset) :
    ∃ S' X', StepH3 G H S X S' X' := by
  let T := tau H X
  rcases Nat.lt_trichotomy T.card 2 with hlt2 | h2 | hgt2
  · rcases Nat.lt_trichotomy T.card 1 with hlt1 | h1 | hgt1
    · exact ⟨_, _, StepH3.zero H S X (Nat.lt_one_iff.mp hlt1)⟩
    · obtain ⟨X₁, hX₁_eq⟩ := Finset.card_eq_one.mp h1
      have hX₁ : X₁ ∈ T := hX₁_eq ▸ Finset.mem_singleton_self X₁
      obtain ⟨z, x₁, x₂, hx₁, hx₂, hx₁₂, hadj, hiso⟩ :=
        propV_from_tau d hcf (by decide : (2 : Fin 6).val ≤ 2) hH hX hX₁
      obtain ⟨l₁, hzl₁⟩ := exists_fin4_castSucc_ne z
      exact ⟨_, _, StepH3.one H S X X₁ l₁ z x₁ x₂ h1 hX₁
        ⟨H z, mem_embVerts_sdiff_singleton H hzl₁, x₁, hx₁, hadj⟩ hzl₁ hx₁ hx₂ hx₁₂ hiso⟩
    · omega
  · obtain ⟨X₁, X₂, hne, hT⟩ := Finset.card_eq_two.mp h2
    have hX₁ : X₁ ∈ T := hT ▸ Finset.mem_insert_self X₁ {X₂}
    have hX₂ : X₂ ∈ T := hT ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self X₂)
    obtain ⟨z₁, x₁₁, x₁₂, hx₁₁, hx₁₂, hx₁_ne, hadj₁, hiso₁⟩ :=
      propV_from_tau d hcf (by decide : (2 : Fin 6).val ≤ 2) hH hX hX₁
    obtain ⟨z₂, x₂₁, x₂₂, hx₂₁, hx₂₂, hx₂_ne, hadj₂, hiso₂⟩ :=
      propV_from_tau d hcf (by decide : (2 : Fin 6).val ≤ 2) hH hX hX₂
    obtain ⟨l₁, hz₁l, hz₂l⟩ := exists_fin4_castSucc_ne_pair z₁ z₂
    exact ⟨_, _, StepH3.two H S X X₁ X₂ l₁ z₁ z₂ x₁₁ x₁₂ x₂₁ x₂₂ h2 hX₁ hX₂ hne
      ⟨H z₁, mem_embVerts_sdiff_singleton H hz₁l, x₁₁, hx₁₁, hadj₁⟩
      ⟨H z₂, mem_embVerts_sdiff_singleton H hz₂l, x₂₁, hx₂₁, hadj₂⟩
      hz₁l hz₂l hx₁₁ hx₁₂ hx₁_ne hiso₁ hx₂₁ hx₂₂ hx₂_ne hiso₂⟩
  · obtain ⟨x₁, x₂, z, hz⟩ :=
      exists_geThree_choices d hcf (by decide : (2 : Fin 6).val ≤ 2) modelOrder_two hH hX
    exact ⟨_, _, StepH3.geThree H S X x₁ x₂ z (Nat.succ_le_of_lt hgt2) hz⟩

private lemma exists_processSeq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {α : Type*}
    {step : α → Finset V → Finset (graphH 3 ↪g G) → Finset V → Finset (graphH 3 ↪g G) → Prop}
    (hsub : ∀ H S X S' X', step H S X S' X' → X' ⊆ X)
    (l : List α) (hstep : ∀ H ∈ l, ∀ S : Finset V, ∀ X : Finset (graphH 3 ↪g G),
      X ⊆ (d.packs 3).toFinset → ∃ S' X', step H S X S' X')
    (S₀ : Finset V) {X₀ : Finset (graphH 3 ↪g G)} (hX₀ : X₀ ⊆ (d.packs 3).toFinset) :
    ∃ S₁ X₁, ProcessSeq step l S₀ X₀ S₁ X₁ := by
  induction l generalizing S₀ X₀ with
  | nil => exact ⟨S₀, X₀, ProcessSeq.nil S₀ X₀⟩
  | cons H rest ih =>
    obtain ⟨S₁, X₁, h1⟩ := hstep H List.mem_cons_self S₀ X₀ hX₀
    obtain ⟨S₂, X₂, h2⟩ := ih (fun a ha ↦ hstep a (List.mem_cons_of_mem H ha)) S₁
      ((hsub H S₀ X₀ S₁ X₁ h1).trans hX₀)
    exact ⟨S₂, X₂, ProcessSeq.cons h1 h2⟩

/-- Existence of a valid repaired five-process run `(S, XFinal)` for every `K_5`-free graph. -/
theorem exists_repairedFiveProcessResult {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) (hcf : G.CliqueFree 5) :
    ∃ S XFinal, IsRepairedFiveProcessResult d S XFinal := by
  obtain ⟨S₁, X₁, hp1⟩ :=
    exists_processSeq d (fun _ _ _ _ _ h ↦ (stepH1_mono h).2) (d.packs 0)
      (fun H hH S X hX ↦ exists_stepH1 d hcf hH S hX) ∅ Finset.Subset.rfl
  have hX₁ := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH1_mono h) hp1).2
  obtain ⟨S₂, X₂, hp2⟩ :=
    exists_processSeq d (fun _ _ _ _ _ h ↦ (stepH2_mono h).2) (d.packs 1)
      (fun H hH S X hX ↦ exists_stepH2 d hcf hH S hX) S₁ hX₁
  have hX₂ := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH2_mono h) hp2).2.trans hX₁
  obtain ⟨S₃, XFinal, hp3⟩ :=
    exists_processSeq d (fun _ _ _ _ _ h ↦ (stepH3_mono h).2) (d.packs 2)
      (fun H hH S X hX ↦ exists_stepH3 d hcf hH S hX) S₂ hX₂
  exact ⟨S₃ ∪ process4Set d ∪ process5Core d, XFinal, S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, rfl⟩

/-- Existence of a literal five-process outcome `S_lit` (`DA18483R1.tex:351`). -/
theorem exists_literalFiveProcessResult {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) (hcf : G.CliqueFree 5) :
    ∃ S_lit, IsLiteralFiveProcessResult d S_lit := by
  obtain ⟨S, XFinal, hrep⟩ := exists_repairedFiveProcessResult d hcf
  exact ⟨S ∪ activeVerts d.packs 6, S, XFinal, hrep, rfl⟩

end Existence

/-! ### 4. Structural invariants, cover properties, and cardinality bound -/

section Invariants

/-- Every element of `XFinal` belongs to `(d.packs 3).toFinset`. -/
theorem IsRepairedFiveProcessResult.XFinal_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) : XFinal ⊆ (d.packs 3).toFinset := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, _⟩ := hres
  have h1 := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH1_mono h) hp1).2
  have h2 := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH2_mono h) hp2).2
  have h3 := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH3_mono h) hp3).2
  exact h3.trans (h2.trans h1)

private lemma processSeq_not_mem_tau {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {step : (graphH k ↪g G) → Finset V → Finset (graphH 3 ↪g G) →
      Finset V → Finset (graphH 3 ↪g G) → Prop}
    (hmono : ∀ H S X S' X', step H S X S' X' → S ⊆ S' ∧ X' ⊆ X)
    (htau : ∀ H S X S' X', step H S X S' X' → X' = X \ tau H X)
    {l S₀ X₀ S₁ X₁} (hp : ProcessSeq step l S₀ X₀ S₁ X₁) :
    ∀ H ∈ l, ∀ Y ∈ X₁, ¬ ∃ a ∈ embVerts H, ∃ b ∈ embVerts Y, G.Adj a b := by
  induction hp with
  | nil => intro _ hH; simp at hH
  | cons h1 hrest ih =>
    intro H hH Y hY
    rcases List.mem_cons.mp hH with rfl | hrest_mem
    · have hYX₁ := (processSeq_mono hmono hrest).2 hY
      rw [htau _ _ _ _ _ h1, Finset.mem_sdiff] at hYX₁
      intro hadj; exact hYX₁.2 (mem_tau_iff.mpr ⟨hYX₁.1, hadj⟩)
    · exact ih H hrest_mem Y hY

/-- No `X ∈ XFinal` has any edge to any `H ∈ d.packs k` for `k ≤ 2`. -/
theorem IsRepairedFiveProcessResult.not_adj_of_mem_XFinal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) {k : Fin 6} (hk : k.val ≤ 2)
    {H : graphH k ↪g G} (hH : H ∈ d.packs k) {X : graphH 3 ↪g G} (hX : X ∈ XFinal) :
    ∀ a ∈ embVerts H, ∀ b ∈ embVerts X, ¬ G.Adj a b := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, _⟩ := hres
  have h3_sub := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH3_mono h) hp3).2
  have h2_sub := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH2_mono h) hp2).2
  have h1_not := processSeq_not_mem_tau (fun _ _ _ _ _ h ↦ stepH1_mono h)
    (fun _ _ _ _ _ h ↦ by cases h <;> rfl) hp1
  have h2_not := processSeq_not_mem_tau (fun _ _ _ _ _ h ↦ stepH2_mono h)
    (fun _ _ _ _ _ h ↦ by cases h <;> rfl) hp2
  have h3_not := processSeq_not_mem_tau (fun _ _ _ _ _ h ↦ stepH3_mono h)
    (fun _ _ _ _ _ h ↦ by cases h <;> rfl) hp3
  intro a ha b hb hab
  revert hk; fin_cases k <;> intro hk
  · exact h1_not H hH X (h2_sub (h3_sub hX)) ⟨a, ha, b, hb, hab⟩
  · exact h2_not H hH X (h3_sub hX) ⟨a, ha, b, hb, hab⟩
  · exact h3_not H hH X hX ⟨a, ha, b, hb, hab⟩
  all_goals exact absurd hk (by decide)

private lemma mem_process4Set {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {v : V} :
    v ∈ process4Set d ↔ ∃ H ∈ d.packs 4, v = H (0 : Fin 3) ∨ v = H (1 : Fin 3) := by
  unfold process4Set; generalize d.packs 4 = l
  induction l with
  | nil => exact ⟨fun h ↦ absurd h (Finset.notMem_empty v), fun ⟨_, h, _⟩ ↦ by cases h⟩
  | cons a rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_cons, ih]
    constructor
    · rintro ((rfl | rfl) | ⟨H, hH, h⟩)
      · exact ⟨a, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨a, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨H, Or.inr hH, h⟩
    · rintro ⟨H, rfl | hH, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨H, hH, h⟩

private lemma mem_process5Core {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {v : V} :
    v ∈ process5Core d ↔ ∃ H ∈ d.packs 5, v = H (0 : Fin 2) := by
  unfold process5Core; generalize d.packs 5 = l
  induction l with
  | nil => exact ⟨fun h ↦ absurd h (Finset.notMem_empty v), fun ⟨_, h, _⟩ ↦ by cases h⟩
  | cons a rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, Finset.mem_singleton, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨H, hH, h⟩)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨H, Or.inr hH, h⟩
    · rintro ⟨H, rfl | hH, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨H, hH, rfl⟩

private lemma disjoint_v7_of_step_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) {k : Fin 6} {H : graphH k ↪g G}
    {S S' : Finset V} {X : Finset (graphH 3 ↪g G)} (hH : H ∈ d.packs k)
    (hX : X ⊆ (d.packs 3).toFinset) (hS : Disjoint S (activeVerts d.packs 6))
    (hsub : S' ⊆ S ∪ embVerts H ∪ (tau H X).biUnion embVerts) :
    Disjoint S' (activeVerts d.packs 6) := by
  have hHv7 : Disjoint (embVerts H) (activeVerts d.packs 6) :=
    (d.disjoint_unionVerts_v7 k).mono_left (embVerts_subset_unionVerts hH)
  have hXv7 : Disjoint ((tau H X).biUnion embVerts) (activeVerts d.packs 6) := by
    rw [Finset.disjoint_biUnion_left]; intro Y hY
    exact (d.disjoint_unionVerts_v7 3).mono_left
      (embVerts_subset_unionVerts (List.mem_toFinset.mp (hX (tau_subset H X hY))))
  exact Disjoint.mono_left hsub
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hS, hHv7⟩, hXv7⟩)

private lemma subset_union_zero {V : Type*} [DecidableEq V] {S E B A : Finset V}
    (hA : A ⊆ E) : S ∪ A ⊆ S ∪ E ∪ B :=
  Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
    ((hA.trans Finset.subset_union_right).trans Finset.subset_union_left)

private lemma su_one {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {H : graphH k ↪g G} {S : Finset V} {X : Finset (graphH 3 ↪g G)} {X₁ : graphH 3 ↪g G}
    {l x₁ x₂} (hX₁ : X₁ ∈ tau H X) :
    S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁, x₂}) ⊆
      S ∪ embVerts H ∪ (tau H X).biUnion embVerts :=
  Finset.union_subset (subset_union_zero Finset.sdiff_subset)
    ((Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem embVerts hX₁)).trans
      Finset.subset_union_right)

private lemma su_two {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {H : graphH k ↪g G} {S : Finset V} {X : Finset (graphH 3 ↪g G)} {X₁ X₂ : graphH 3 ↪g G}
    {l x₁₁ x₁₂ x₂₁ x₂₂} (hX₁ : X₁ ∈ tau H X) (hX₂ : X₂ ∈ tau H X) :
    S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁₁, x₁₂}) ∪ (embVerts X₂ \ {x₂₁, x₂₂}) ⊆
      S ∪ embVerts H ∪ (tau H X).biUnion embVerts :=
  Finset.union_subset (su_one hX₁)
    ((Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem embVerts hX₂)).trans
      Finset.subset_union_right)

private lemma su_geThree {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {H : graphH k ↪g G} {S : Finset V} {X : Finset (graphH 3 ↪g G)}
    {x₁ x₂ : (graphH 3 ↪g G) → V} :
    S ∪ embVerts H ∪ (tau H X).biUnion (fun Y ↦ embVerts Y \ {x₁ Y, x₂ Y}) ⊆
      S ∪ embVerts H ∪ (tau H X).biUnion embVerts :=
  Finset.union_subset Finset.subset_union_left
    ((Finset.biUnion_mono fun _ _ ↦ Finset.sdiff_subset).trans Finset.subset_union_right)

private lemma stepH1_subset_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 0 ↪g G} {S S' : Finset V} {X X' : Finset (graphH 3 ↪g G)}
    (h : StepH1 G H S X S' X') : S' ⊆ S ∪ embVerts H ∪ (tau H X).biUnion embVerts := by
  cases h <;> [exact subset_union_zero Finset.sdiff_subset; (refine su_one ?_; assumption);
    (refine su_two ?_ ?_; all_goals assumption); exact su_geThree]

private lemma stepH2_subset_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 1 ↪g G} {S S' : Finset V} {X X' : Finset (graphH 3 ↪g G)}
    (h : StepH2 G H S X S' X') : S' ⊆ S ∪ embVerts H ∪ (tau H X).biUnion embVerts := by
  cases h <;> [exact subset_union_zero Finset.sdiff_subset; (refine su_one ?_; assumption);
    (refine su_two ?_ ?_; all_goals assumption); exact su_geThree]

private lemma stepH3_subset_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 2 ↪g G} {S S' : Finset V} {X X' : Finset (graphH 3 ↪g G)}
    (h : StepH3 G H S X S' X') : S' ⊆ S ∪ embVerts H ∪ (tau H X).biUnion embVerts := by
  cases h <;> [exact subset_union_zero Finset.sdiff_subset; (refine su_one ?_; assumption);
    (refine su_two ?_ ?_; all_goals assumption); exact su_geThree]

private lemma processSeq_disj_v7 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {α : Type*} {l₀ : List α}
    {step : α → Finset V → Finset (graphH 3 ↪g G) → Finset V → Finset (graphH 3 ↪g G) → Prop}
    (hstep_disj : ∀ H S X S' X', H ∈ l₀ → X ⊆ (d.packs 3).toFinset →
      Disjoint S (activeVerts d.packs 6) → step H S X S' X' →
      Disjoint S' (activeVerts d.packs 6))
    (hsub : ∀ H S X S' X', step H S X S' X' → X' ⊆ X)
    {l : List α} (hl : ∀ H ∈ l, H ∈ l₀) {S₀ X₀ S₁ X₁}
    (hX₀ : X₀ ⊆ (d.packs 3).toFinset) (hS₀ : Disjoint S₀ (activeVerts d.packs 6))
    (hp : ProcessSeq step l S₀ X₀ S₁ X₁) :
    Disjoint S₁ (activeVerts d.packs 6) := by
  induction hp with
  | nil => exact hS₀
  | cons h1 _ ih =>
    exact ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
      ((hsub _ _ _ _ _ h1).trans hX₀)
      (hstep_disj _ _ _ _ _ (hl _ List.mem_cons_self) hX₀ hS₀ h1)

/-- The repaired set `S` is disjoint from `V_7 = activeVerts d.packs 6`. -/
theorem IsRepairedFiveProcessResult.disjoint_v7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    Disjoint S (activeVerts d.packs 6) := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, rfl⟩ := hres
  have hS₁ : Disjoint S₁ (activeVerts d.packs 6) :=
    processSeq_disj_v7 (fun _ _ _ _ _ hH hX hS h ↦
        disjoint_v7_of_step_subset d hH hX hS (stepH1_subset_union h))
      (fun _ _ _ _ _ h ↦ (stepH1_mono h).2)
      (fun _ h ↦ h) Finset.Subset.rfl (Finset.disjoint_empty_left (activeVerts d.packs 6)) hp1
  have hX₁ := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH1_mono h) hp1).2
  have hS₂ : Disjoint S₂ (activeVerts d.packs 6) :=
    processSeq_disj_v7 (fun _ _ _ _ _ hH hX hS h ↦
        disjoint_v7_of_step_subset d hH hX hS (stepH2_subset_union h))
      (fun _ _ _ _ _ h ↦ (stepH2_mono h).2)
      (fun _ h ↦ h) hX₁ hS₁ hp2
  have hX₂ := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH2_mono h) hp2).2.trans hX₁
  have hS₃ : Disjoint S₃ (activeVerts d.packs 6) :=
    processSeq_disj_v7 (fun _ _ _ _ _ hH hX hS h ↦
        disjoint_v7_of_step_subset d hH hX hS (stepH3_subset_union h))
      (fun _ _ _ _ _ h ↦ (stepH3_mono h).2)
      (fun _ h ↦ h) hX₂ hS₂ hp3
  have h4_sub : process4Set d ⊆ unionVerts (d.packs 4) := fun v hv ↦ by
    obtain ⟨H, hH, rfl | rfl⟩ := mem_process4Set.mp hv <;>
      exact embVerts_subset_unionVerts hH (apply_mem_embVerts H _)
  have h5_sub : process5Core d ⊆ unionVerts (d.packs 5) := fun v hv ↦ by
    obtain ⟨H, hH, rfl⟩ := mem_process5Core.mp hv
    exact embVerts_subset_unionVerts hH (apply_mem_embVerts H _)
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hS₃, (d.disjoint_unionVerts_v7 4).mono_left h4_sub⟩,
      (d.disjoint_unionVerts_v7 5).mono_left h5_sub⟩

/-- Every vertex of the repaired set `S` lies in `Finset.univ \ activeVerts d.packs 6`. -/
theorem IsRepairedFiveProcessResult.subset_sdiff_v7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    S ⊆ Finset.univ \ activeVerts d.packs 6 :=
  Finset.subset_sdiff.mpr ⟨Finset.subset_univ S, hres.disjoint_v7⟩

/-- Literal `(5.2)` cardinality adds `|V_7|` to `S.card`. -/
theorem IsLiteralFiveProcessResult.card_eq_add_v7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S S_lit : Finset V}
    {XFinal : Finset (graphH 3 ↪g G)} (hrep : IsRepairedFiveProcessResult d S XFinal)
    (hlit : S_lit = S ∪ activeVerts d.packs 6) :
    S_lit.card = S.card + (activeVerts d.packs 6).card := by
  rw [hlit, Finset.card_union_of_disjoint hrep.disjoint_v7]

private lemma processSeq_step_mem {V : Type*} {G : SimpleGraph V} {α : Type*}
    {step : α → Finset V → Finset (graphH 3 ↪g G) → Finset V → Finset (graphH 3 ↪g G) → Prop}
    (hmono : ∀ H S X S' X', step H S X S' X' → S ⊆ S' ∧ X' ⊆ X)
    {P : α → Finset V → Prop} (hP_mono : ∀ H S S', S ⊆ S' → P H S → P H S')
    (hP_step : ∀ H S X S' X', step H S X S' X' → P H S')
    {l S₀ X₀ S₁ X₁} (hp : ProcessSeq step l S₀ X₀ S₁ X₁) :
    ∀ H ∈ l, P H S₁ := by
  induction hp with
  | nil => intro _ hH; simp at hH
  | cons h1 hrest ih =>
    intro H hH
    rcases List.mem_cons.mp hH with rfl | hrest_mem
    · exact hP_mono H _ _ (processSeq_mono hmono hrest).1 (hP_step _ _ _ _ _ h1)
    · exact ih H hrest_mem

private lemma embVerts_H1_sdiff_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 0 ↪g G) :
    embVerts H \ {H (3 : Fin 5), H (4 : Fin 5)} =
      {H (0 : Fin 5), H (1 : Fin 5), H (2 : Fin 5)} := by
  ext v; simp only [Finset.mem_sdiff, mem_embVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, h⟩; fin_cases a <;> tauto
  · rintro (rfl | rfl | rfl) <;> refine ⟨⟨_, rfl⟩, ?_⟩ <;>
      rintro (h | h) <;> exact absurd (congrArg Fin.val (H.injective h)) (by decide)

private lemma embVerts_H2_sdiff_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 1 ↪g G) :
    embVerts H \ {H (1 : Fin 5), H (2 : Fin 5)} =
      {H (0 : Fin 5), H (3 : Fin 5), H (4 : Fin 5)} := by
  ext v; simp only [Finset.mem_sdiff, mem_embVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, h⟩; fin_cases a <;> tauto
  · rintro (rfl | rfl | rfl) <;> refine ⟨⟨_, rfl⟩, ?_⟩ <;>
      rintro (h | h) <;> exact absurd (congrArg Fin.val (H.injective h)) (by decide)

private lemma embVerts_H3_sdiff_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 2 ↪g G) :
    embVerts H \ {H (0 : Fin 5), H (1 : Fin 5)} =
      {H (2 : Fin 5), H (3 : Fin 5), H (4 : Fin 5)} := by
  ext v; simp only [Finset.mem_sdiff, mem_embVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, h⟩; fin_cases a <;> tauto
  · rintro (rfl | rfl | rfl) <;> refine ⟨⟨_, rfl⟩, ?_⟩ <;>
      rintro (h | h) <;> exact absurd (congrArg Fin.val (H.injective h)) (by decide)

/-- Cover invariant for `H ∈ d.packs 0` (`H_1`). -/
theorem IsRepairedFiveProcessResult.cover_H1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    ∀ H ∈ d.packs 0, ({H (0 : Fin 5), H (1 : Fin 5), H (2 : Fin 5)} : Finset V) ⊆ S ∨
      ∃ l : Fin 5, embVerts H \ {H l} ⊆ S := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, rfl⟩ := hres
  have hS₁_sub : S₁ ⊆ S₃ ∪ process4Set d ∪ process5Core d :=
    ((processSeq_mono (fun _ _ _ _ _ h ↦ stepH2_mono h) hp2).1.trans
      (processSeq_mono (fun _ _ _ _ _ h ↦ stepH3_mono h) hp3).1).trans fun _ h ↦ by simp [h]
  have hcov := processSeq_step_mem (fun _ _ _ _ _ h ↦ stepH1_mono h)
    (P := fun (H : graphH 0 ↪g G) (S' : Finset V) ↦
      ({H (0 : Fin 5), H (1 : Fin 5), H (2 : Fin 5)} : Finset V) ⊆ S' ∨
        ∃ l : Fin 5, embVerts H \ {H l} ⊆ S')
    (fun H S S' hsub hP ↦ hP.imp (fun h ↦ h.trans hsub) (fun ⟨l, hl⟩ ↦ ⟨l, hl.trans hsub⟩))
    (fun H S X S' X' hstep ↦ by
      cases hstep with
      | zero => left; rw [← embVerts_H1_sdiff_eq H]; exact Finset.subset_union_right
      | one _ _ l₂ => right; exact ⟨l₂, Finset.subset_union_right.trans Finset.subset_union_left⟩
      | two _ _ l =>
        right; exact ⟨l, (Finset.subset_union_right.trans Finset.subset_union_left).trans
          Finset.subset_union_left⟩
      | geThree =>
        right; exact ⟨0, Finset.sdiff_subset.trans
          (Finset.subset_union_right.trans Finset.subset_union_left)⟩)
    hp1
  intro H hH
  exact (hcov H hH).imp (fun h ↦ h.trans hS₁_sub) (fun ⟨l, hl⟩ ↦ ⟨l, hl.trans hS₁_sub⟩)

/-- Cover invariant for `H ∈ d.packs 1` (`H_2`). -/
theorem IsRepairedFiveProcessResult.cover_H2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    ∀ H ∈ d.packs 1, ({H (0 : Fin 5), H (3 : Fin 5), H (4 : Fin 5)} : Finset V) ⊆ S ∨
      ∃ l : Fin 4, embVerts H \ {H l.castSucc} ⊆ S := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, _, hp2, hp3, rfl⟩ := hres
  have hS₂_sub : S₂ ⊆ S₃ ∪ process4Set d ∪ process5Core d :=
    (processSeq_mono (fun _ _ _ _ _ h ↦ stepH3_mono h) hp3).1.trans fun _ h ↦ by simp [h]
  have hcov := processSeq_step_mem (fun _ _ _ _ _ h ↦ stepH2_mono h)
    (P := fun (H : graphH 1 ↪g G) (S' : Finset V) ↦
      ({H (0 : Fin 5), H (3 : Fin 5), H (4 : Fin 5)} : Finset V) ⊆ S' ∨
        ∃ l : Fin 4, embVerts H \ {H l.castSucc} ⊆ S')
    (fun H S S' hsub hP ↦ hP.imp (fun h ↦ h.trans hsub) (fun ⟨l, hl⟩ ↦ ⟨l, hl.trans hsub⟩))
    (fun H S X S' X' hstep ↦ by
      cases hstep with
      | zero => left; rw [← embVerts_H2_sdiff_eq H]; exact Finset.subset_union_right
      | one _ l₁ => right; exact ⟨l₁, Finset.subset_union_right.trans Finset.subset_union_left⟩
      | two _ _ l₁ =>
        right; exact ⟨l₁, (Finset.subset_union_right.trans Finset.subset_union_left).trans
          Finset.subset_union_left⟩
      | geThree =>
        right; exact ⟨0, Finset.sdiff_subset.trans
          (Finset.subset_union_right.trans Finset.subset_union_left)⟩)
    hp2
  intro H hH
  exact (hcov H hH).imp (fun h ↦ h.trans hS₂_sub) (fun ⟨l, hl⟩ ↦ ⟨l, hl.trans hS₂_sub⟩)

/-- Cover invariant for `H ∈ d.packs 2` (`H_3`). -/
theorem IsRepairedFiveProcessResult.cover_H3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    ∀ H ∈ d.packs 2, ({H (2 : Fin 5), H (3 : Fin 5), H (4 : Fin 5)} : Finset V) ⊆ S ∨
      ∃ l : Fin 4, embVerts H \ {H l.castSucc} ⊆ S := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, _, _, hp3, rfl⟩ := hres
  have hS₃_sub : S₃ ⊆ S₃ ∪ process4Set d ∪ process5Core d := fun _ h ↦ by simp [h]
  have hcov := processSeq_step_mem (fun _ _ _ _ _ h ↦ stepH3_mono h)
    (P := fun (H : graphH 2 ↪g G) (S' : Finset V) ↦
      ({H (2 : Fin 5), H (3 : Fin 5), H (4 : Fin 5)} : Finset V) ⊆ S' ∨
        ∃ l : Fin 4, embVerts H \ {H l.castSucc} ⊆ S')
    (fun H S S' hsub hP ↦ hP.imp (fun h ↦ h.trans hsub) (fun ⟨l, hl⟩ ↦ ⟨l, hl.trans hsub⟩))
    (fun H S X S' X' hstep ↦ by
      cases hstep with
      | zero => left; rw [← embVerts_H3_sdiff_eq H]; exact Finset.subset_union_right
      | one _ l₁ => right; exact ⟨l₁, Finset.subset_union_right.trans Finset.subset_union_left⟩
      | two _ _ l₁ =>
        right; exact ⟨l₁, (Finset.subset_union_right.trans Finset.subset_union_left).trans
          Finset.subset_union_left⟩
      | geThree =>
        right; exact ⟨0, Finset.sdiff_subset.trans
          (Finset.subset_union_right.trans Finset.subset_union_left)⟩)
    hp3
  intro H hH
  exact (hcov H hH).imp (fun h ↦ h.trans hS₃_sub) (fun ⟨l, hl⟩ ↦ ⟨l, hl.trans hS₃_sub⟩)

private lemma adj_iff_not_adj_of_induce_pathGraph_three {V : Type*} {G : SimpleGraph V}
    {h x₁ x₂ : V} (hx₁₂ : G.Adj x₁ x₂) (hh₁ : h ≠ x₁) (hh₂ : h ≠ x₂)
    (he : Nonempty ((G.induce ({h, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3)) :
    G.Adj h x₁ ↔ ¬ G.Adj h x₂ := by
  obtain ⟨e⟩ := he
  let u₀ : ({h, x₁, x₂} : Set V) := ⟨h, by simp⟩
  let u₁ : ({h, x₁, x₂} : Set V) := ⟨x₁, by simp⟩
  let u₂ : ({h, x₁, x₂} : Set V) := ⟨x₂, by simp⟩
  have hu₀₁ : e u₀ ≠ e u₁ := fun heq ↦ hh₁ (congrArg Subtype.val (e.injective heq))
  have hu₀₂ : e u₀ ≠ e u₂ := fun heq ↦ hh₂ (congrArg Subtype.val (e.injective heq))
  have hu₁₂ : (pathGraph 3).Adj (e u₁) (e u₂) := (e.map_adj_iff (v := u₁) (w := u₂)).mpr hx₁₂
  have hadj₁ : G.Adj h x₁ ↔ (pathGraph 3).Adj (e u₀) (e u₁) :=
    (e.map_adj_iff (v := u₀) (w := u₁)).symm
  have hadj₂ : G.Adj h x₂ ↔ (pathGraph 3).Adj (e u₀) (e u₂) :=
    (e.map_adj_iff (v := u₀) (w := u₂)).symm
  rw [hadj₁, hadj₂]
  generalize e u₀ = i₀ at hu₀₁ hu₀₂ ⊢
  generalize e u₁ = i₁ at hu₀₁ hu₁₂ ⊢
  generalize e u₂ = i₂ at hu₀₂ hu₁₂ ⊢
  revert i₀ i₁ i₂ hu₀₁ hu₀₂ hu₁₂; decide

private lemma mem_pair_of_card_two {α : Type*} {T : Finset α}
    {X₁ X₂ Y : α} (hc : T.card = 2) (h1 : X₁ ∈ T) (h2 : X₂ ∈ T) (hne : X₁ ≠ X₂)
    (hY : Y ∈ T) : Y = X₁ ∨ Y = X₂ := by
  classical
  have hsub : ({X₁, X₂} : Finset α) ⊆ T := fun Z hZ ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hZ; rcases hZ with rfl | rfl <;> assumption
  have hmem : Y ∈ ({X₁, X₂} : Finset α) :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hc])) ▸ hY
  simpa using hmem

private lemma cons_one_witness {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {H : graphH k ↪g G} {S : Finset V} {X : Finset (graphH 3 ↪g G)}
    {X₁ Y : graphH 3 ↪g G} {l₁ l₂ : Fin (modelOrder k)} {x₁ x₂ : V}
    (h1 : (tau H X).card = 1) (hX₁ : X₁ ∈ tau H X) (hl : l₁ ≠ l₂)
    (hx₁ : x₁ ∈ embVerts X₁) (hx₂ : x₂ ∈ embVerts X₁) (hxne : x₁ ≠ x₂)
    (hiso : Nonempty ((G.induce ({H l₁, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3))
    (hY : Y ∈ tau H X) :
    ∃ a ∈ embVerts Y, ∃ b ∈ embVerts Y, a ≠ b ∧
      embVerts Y \ {a, b} ⊆ S ∪ (embVerts H \ {H l₂}) ∪ (embVerts X₁ \ {x₁, x₂}) ∧
      ∃ h ∈ S ∪ (embVerts H \ {H l₂}) ∪ (embVerts X₁ \ {x₁, x₂}), h ∈ embVerts H ∧
      Nonempty ((G.induce ({h, a, b} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  obtain rfl : Y = X₁ := Finset.card_le_one.mp h1.le Y hY X₁ hX₁
  exact ⟨x₁, hx₁, x₂, hx₂, hxne, Finset.subset_union_right, H l₁,
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_embVerts_sdiff_singleton H hl)),
    apply_mem_embVerts H l₁, hiso⟩

private lemma cons_two_witness {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {H : graphH k ↪g G} {S : Finset V} {X : Finset (graphH 3 ↪g G)}
    {X₁ X₂ Y : graphH 3 ↪g G} {l z₁ z₂ : Fin (modelOrder k)} {x₁₁ x₁₂ x₂₁ x₂₂ : V}
    (h2 : (tau H X).card = 2) (hX₁ : X₁ ∈ tau H X) (hX₂ : X₂ ∈ tau H X) (hne : X₁ ≠ X₂)
    (hz₁l : z₁ ≠ l) (hz₂l : z₂ ≠ l)
    (hx₁₁ : x₁₁ ∈ embVerts X₁) (hx₁₂ : x₁₂ ∈ embVerts X₁) (hx₁ne : x₁₁ ≠ x₁₂)
    (hiso₁ : Nonempty ((G.induce ({H z₁, x₁₁, x₁₂} : Set V) : SimpleGraph _) ≃g pathGraph 3))
    (hx₂₁ : x₂₁ ∈ embVerts X₂) (hx₂₂ : x₂₂ ∈ embVerts X₂) (hx₂ne : x₂₁ ≠ x₂₂)
    (hiso₂ : Nonempty ((G.induce ({H z₂, x₂₁, x₂₂} : Set V) : SimpleGraph _) ≃g pathGraph 3))
    (hY : Y ∈ tau H X) :
    ∃ a ∈ embVerts Y, ∃ b ∈ embVerts Y, a ≠ b ∧
      embVerts Y \ {a, b} ⊆ S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁₁, x₁₂}) ∪
        (embVerts X₂ \ {x₂₁, x₂₂}) ∧
      ∃ h ∈ S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁₁, x₁₂}) ∪
        (embVerts X₂ \ {x₂₁, x₂₂}), h ∈ embVerts H ∧
      Nonempty ((G.induce ({h, a, b} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  rcases mem_pair_of_card_two h2 hX₁ hX₂ hne hY with rfl | rfl
  · exact ⟨x₁₁, hx₁₁, x₁₂, hx₁₂, hx₁ne, Finset.subset_union_right.trans Finset.subset_union_left,
      H z₁, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_embVerts_sdiff_singleton H hz₁l))),
      apply_mem_embVerts H z₁, hiso₁⟩
  · exact ⟨x₂₁, hx₂₁, x₂₂, hx₂₂, hx₂ne, Finset.subset_union_right, H z₂,
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_embVerts_sdiff_singleton H hz₂l))),
      apply_mem_embVerts H z₂, hiso₂⟩

private lemma cons_geThree_witness {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    {H : graphH k ↪g G} {S : Finset V} {X : Finset (graphH 3 ↪g G)}
    {x₁ x₂ : (graphH 3 ↪g G) → V} {z : (graphH 3 ↪g G) → Fin (modelOrder k)}
    (hall : ∀ Y ∈ tau H X, x₁ Y ∈ embVerts Y ∧ x₂ Y ∈ embVerts Y ∧ x₁ Y ≠ x₂ Y ∧
      Nonempty ((G.induce ({H (z Y), x₁ Y, x₂ Y} : Set V) : SimpleGraph _) ≃g pathGraph 3))
    {Y : graphH 3 ↪g G} (hY : Y ∈ tau H X) :
    ∃ a ∈ embVerts Y, ∃ b ∈ embVerts Y, a ≠ b ∧
      embVerts Y \ {a, b} ⊆
        S ∪ embVerts H ∪ (tau H X).biUnion (fun Z ↦ embVerts Z \ {x₁ Z, x₂ Z}) ∧
      ∃ h ∈ S ∪ embVerts H ∪ (tau H X).biUnion (fun Z ↦ embVerts Z \ {x₁ Z, x₂ Z}),
        h ∈ embVerts H ∧
        Nonempty ((G.induce ({h, a, b} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  obtain ⟨hx₁, hx₂, hxne, hiso⟩ := hall Y hY
  exact ⟨x₁ Y, hx₁, x₂ Y, hx₂, hxne,
    (Finset.subset_biUnion_of_mem (fun Z ↦ embVerts Z \ {x₁ Z, x₂ Z}) hY).trans
      Finset.subset_union_right,
    H (z Y), Finset.mem_union_left _ (Finset.mem_union_right _ (apply_mem_embVerts H (z Y))),
    apply_mem_embVerts H (z Y), hiso⟩

private lemma stepH1_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 0 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
    (S' : Finset V) (X' : Finset (graphH 3 ↪g G)) (hstep : StepH1 G H S X S' X') :
    ∀ Y ∈ tau H X, ∃ x₁ ∈ embVerts Y, ∃ x₂ ∈ embVerts Y, x₁ ≠ x₂ ∧
      embVerts Y \ {x₁, x₂} ⊆ S' ∧ ∃ h ∈ S', h ∈ embVerts H ∧
      Nonempty ((G.induce ({h, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  intro Y hY; cases hstep with
  | zero hc => rw [Finset.card_eq_zero.mp hc] at hY; exact absurd hY (Finset.notMem_empty Y)
  | one X₁ l₁ l₂ x₁ x₂ h1 hX₁ hl₁₂ hx₁ hx₂ hxne hiso =>
    exact cons_one_witness h1 hX₁ hl₁₂ hx₁ hx₂ hxne hiso hY
  | two X₁ X₂ l z₁ z₂ x₁₁ x₁₂ x₂₁ x₂₂ h2 hX₁ hX₂ hne _ hz₁l hz₂l
      hx₁₁ hx₁₂ hx₁ne hiso₁ hx₂₁ hx₂₂ hx₂ne hiso₂ =>
    exact cons_two_witness h2 hX₁ hX₂ hne hz₁l hz₂l hx₁₁ hx₁₂ hx₁ne hiso₁ hx₂₁ hx₂₂ hx₂ne hiso₂ hY
  | geThree x₁ x₂ z _ hall => exact cons_geThree_witness hall hY

private lemma stepH2_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 1 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
    (S' : Finset V) (X' : Finset (graphH 3 ↪g G)) (hstep : StepH2 G H S X S' X') :
    ∀ Y ∈ tau H X, ∃ x₁ ∈ embVerts Y, ∃ x₂ ∈ embVerts Y, x₁ ≠ x₂ ∧
      embVerts Y \ {x₁, x₂} ⊆ S' ∧ ∃ h ∈ S', h ∈ embVerts H ∧
      Nonempty ((G.induce ({h, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  intro Y hY; cases hstep with
  | zero hc => rw [Finset.card_eq_zero.mp hc] at hY; exact absurd hY (Finset.notMem_empty Y)
  | one X₁ l₁ l₂ x₁ x₂ h1 hX₁ _ hl hx₁ hx₂ hxne hiso =>
    exact cons_one_witness h1 hX₁ hl hx₁ hx₂ hxne hiso hY
  | two X₁ X₂ l₁ l₂ l₃ x₁₁ x₁₂ x₂₁ x₂₂ h2 hX₁ hX₂ hne _ hl₂ hl₃
      hx₁₁ hx₁₂ hx₁ne hiso₁ hx₂₁ hx₂₂ hx₂ne hiso₂ =>
    exact cons_two_witness h2 hX₁ hX₂ hne hl₂ hl₃ hx₁₁ hx₁₂ hx₁ne hiso₁ hx₂₁ hx₂₂ hx₂ne hiso₂ hY
  | geThree x₁ x₂ z _ hall => exact cons_geThree_witness hall hY

private lemma stepH3_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : graphH 2 ↪g G) (S : Finset V) (X : Finset (graphH 3 ↪g G))
    (S' : Finset V) (X' : Finset (graphH 3 ↪g G)) (hstep : StepH3 G H S X S' X') :
    ∀ Y ∈ tau H X, ∃ x₁ ∈ embVerts Y, ∃ x₂ ∈ embVerts Y, x₁ ≠ x₂ ∧
      embVerts Y \ {x₁, x₂} ⊆ S' ∧ ∃ h ∈ S', h ∈ embVerts H ∧
      Nonempty ((G.induce ({h, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  intro Y hY; cases hstep with
  | zero hc => rw [Finset.card_eq_zero.mp hc] at hY; exact absurd hY (Finset.notMem_empty Y)
  | one X₁ l₁ l₂ x₁ x₂ h1 hX₁ _ hl hx₁ hx₂ hxne hiso =>
    exact cons_one_witness h1 hX₁ hl hx₁ hx₂ hxne hiso hY
  | two X₁ X₂ l₁ l₂ l₃ x₁₁ x₁₂ x₂₁ x₂₂ h2 hX₁ hX₂ hne _ _ hl₂ hl₃
      hx₁₁ hx₁₂ hx₁ne hiso₁ hx₂₁ hx₂₂ hx₂ne hiso₂ =>
    exact cons_two_witness h2 hX₁ hX₂ hne hl₂ hl₃ hx₁₁ hx₁₂ hx₁ne hiso₁ hx₂₁ hx₂₂ hx₂ne hiso₂ hY
  | geThree x₁ x₂ z _ hall => exact cons_geThree_witness hall hY

private lemma processSeq_consumed_H4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {k : Fin 6} (hk : k ≠ 3)
    {step : (graphH k ↪g G) → Finset V → Finset (graphH 3 ↪g G) →
      Finset V → Finset (graphH 3 ↪g G) → Prop}
    (hmono : ∀ H S X S' X', step H S X S' X' → S ⊆ S' ∧ X' ⊆ X)
    (htau : ∀ H S X S' X', step H S X S' X' → X' = X \ tau H X)
    (hcons : ∀ H S X S' X', step H S X S' X' →
      ∀ Y ∈ tau H X, ∃ x₁ ∈ embVerts Y, ∃ x₂ ∈ embVerts Y, x₁ ≠ x₂ ∧
        embVerts Y \ {x₁, x₂} ⊆ S' ∧ ∃ h ∈ S', h ∈ embVerts H ∧
        Nonempty ((G.induce ({h, x₁, x₂} : Set V) : SimpleGraph _) ≃g pathGraph 3))
    {l S₀ X₀ S₁ X₁} (hl : ∀ H ∈ l, H ∈ d.packs k) (hX₀ : X₀ ⊆ (d.packs 3).toFinset)
    (hp : ProcessSeq step l S₀ X₀ S₁ X₁) :
    ∀ Y ∈ X₀ \ X₁, ∃ x₁ ∈ embVerts Y, ∃ x₂ ∈ embVerts Y, x₁ ≠ x₂ ∧
      embVerts Y \ {x₁, x₂} ⊆ S₁ ∧ ∃ h ∈ S₁, h ∉ embVerts Y ∧
      (G.Adj h x₁ ↔ ¬ G.Adj h x₂) := by
  induction hp with
  | nil => intro Y hY; rw [Finset.mem_sdiff] at hY; exact absurd hY.1 hY.2
  | cons h1 hrest ih =>
    rename_i H rest S₀ S₁ S₂ X₀ X₁ X₂
    intro Y hY; rw [Finset.mem_sdiff] at hY
    by_cases hYX₁ : Y ∈ X₁
    · exact ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha)) ((hmono _ _ _ _ _ h1).2.trans hX₀)
        Y (Finset.mem_sdiff.mpr ⟨hYX₁, hY.2⟩)
    · have hX₁eq : X₁ = X₀ \ tau H X₀ := htau _ _ _ _ _ h1
      have hYT : Y ∈ tau H X₀ := by
        by_contra hn; exact hYX₁ (hX₁eq ▸ Finset.mem_sdiff.mpr ⟨hY.1, hn⟩)
      obtain ⟨x₁, hx₁, x₂, hx₂, hne, hsub, h, hhS₁, hhH, hiso⟩ := hcons H S₀ X₀ S₁ X₁ h1 Y hYT
      have hS₁S₂ := (processSeq_mono hmono hrest).1
      have hdisj : Disjoint (embVerts H) (embVerts Y) := (d.disjoint_unionVerts_of_ne hk).mono
        (embVerts_subset_unionVerts (hl H List.mem_cons_self))
        (embVerts_subset_unionVerts (List.mem_toFinset.mp (hX₀ hY.1)))
      have hhY : h ∉ embVerts Y := Finset.disjoint_left.mp hdisj hhH
      have hx₁₂ : G.Adj x₁ x₂ := by
        rw [mem_embVerts_iff] at hx₁ hx₂; obtain ⟨i, rfl⟩ := hx₁; obtain ⟨j, rfl⟩ := hx₂
        refine Y.map_adj_iff.mpr ?_; rw [graphH_three]
        let i' : Fin 4 := i; let j' : Fin 4 := j
        have hadj : graphH4.Adj i' j' := by rw [graphH4_adj]; exact fun hij ↦ hne (congrArg Y hij)
        exact hadj
      exact ⟨x₁, hx₁, x₂, hx₂, hne, hsub.trans hS₁S₂, h, hS₁S₂ hhS₁, hhY,
        adj_iff_not_adj_of_induce_pathGraph_three hx₁₂ (fun e ↦ hhY (e ▸ hx₁))
          (fun e ↦ hhY (e ▸ hx₂)) hiso⟩

/-- Cover invariant for every consumed `X ∈ (d.packs 3).toFinset \ XFinal`. -/
theorem IsRepairedFiveProcessResult.cover_H4_consumed
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    ∀ X ∈ (d.packs 3).toFinset \ XFinal,
      ∃ x₁ ∈ embVerts X, ∃ x₂ ∈ embVerts X, x₁ ≠ x₂ ∧
        embVerts X \ {x₁, x₂} ⊆ S ∧
        ∃ h ∈ S, h ∉ embVerts X ∧ (G.Adj h x₁ ↔ ¬ G.Adj h x₂) := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, rfl⟩ := hres
  have hS₃_sub : S₃ ⊆ S₃ ∪ process4Set d ∪ process5Core d := fun v hv ↦ by simp [hv]
  have hS₂_sub : S₂ ⊆ S₃ ∪ process4Set d ∪ process5Core d :=
    (processSeq_mono (fun _ _ _ _ _ h ↦ stepH3_mono h) hp3).1.trans hS₃_sub
  have hS₁_sub : S₁ ⊆ S₃ ∪ process4Set d ∪ process5Core d :=
    (processSeq_mono (fun _ _ _ _ _ h ↦ stepH2_mono h) hp2).1.trans hS₂_sub
  have hX₁_sub := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH1_mono h) hp1).2
  have hX₂_sub := (processSeq_mono (fun _ _ _ _ _ h ↦ stepH2_mono h) hp2).2.trans hX₁_sub
  intro X hX; rw [Finset.mem_sdiff] at hX
  by_cases hXX₁ : X ∈ X₁
  · by_cases hXX₂ : X ∈ X₂
    · obtain ⟨x₁, hx₁, x₂, hx₂, hne, hsub, h, hhS, hhX, hadj⟩ :=
        processSeq_consumed_H4 (by decide : (2 : Fin 6) ≠ 3)
          (fun _ _ _ _ _ h ↦ stepH3_mono h) (fun _ _ _ _ _ h ↦ by cases h <;> rfl)
          stepH3_cons (fun _ h ↦ h) hX₂_sub hp3 X (Finset.mem_sdiff.mpr ⟨hXX₂, hX.2⟩)
      exact ⟨x₁, hx₁, x₂, hx₂, hne, hsub.trans hS₃_sub, h, hS₃_sub hhS, hhX, hadj⟩
    · obtain ⟨x₁, hx₁, x₂, hx₂, hne, hsub, h, hhS, hhX, hadj⟩ :=
        processSeq_consumed_H4 (by decide : (1 : Fin 6) ≠ 3)
          (fun _ _ _ _ _ h ↦ stepH2_mono h) (fun _ _ _ _ _ h ↦ by cases h <;> rfl)
          stepH2_cons (fun _ h ↦ h) hX₁_sub hp2 X (Finset.mem_sdiff.mpr ⟨hXX₁, hXX₂⟩)
      exact ⟨x₁, hx₁, x₂, hx₂, hne, hsub.trans hS₂_sub, h, hS₂_sub hhS, hhX, hadj⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne, hsub, h, hhS, hhX, hadj⟩ :=
      processSeq_consumed_H4 (by decide : (0 : Fin 6) ≠ 3)
        (fun _ _ _ _ _ h ↦ stepH1_mono h) (fun _ _ _ _ _ h ↦ by cases h <;> rfl)
        stepH1_cons (fun _ h ↦ h) Finset.Subset.rfl hp1 X (Finset.mem_sdiff.mpr ⟨hX.1, hXX₁⟩)
    exact ⟨x₁, hx₁, x₂, hx₂, hne, hsub.trans hS₁_sub, h, hS₁_sub hhS, hhX, hadj⟩

/-- Cover invariant for `H ∈ d.packs 4` (`H_5`). -/
theorem IsRepairedFiveProcessResult.cover_H5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    ∀ H ∈ d.packs 4, H (0 : Fin 3) ∈ S ∧ H (1 : Fin 3) ∈ S := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, _, _, _, rfl⟩ := hres
  intro H hH
  have h0 := mem_process4Set.mpr ⟨H, hH, Or.inl rfl⟩
  have h1 := mem_process4Set.mpr ⟨H, hH, Or.inr rfl⟩
  exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h0),
    Finset.mem_union_left _ (Finset.mem_union_right _ h1)⟩

/-- Cover invariant for `H ∈ d.packs 5` (`H_6`). -/
theorem IsRepairedFiveProcessResult.cover_H6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    ∀ H ∈ d.packs 5, H (0 : Fin 2) ∈ S := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, _, _, _, rfl⟩ := hres
  intro H hH
  exact Finset.mem_union_right _ (mem_process5Core.mpr ⟨H, hH, rfl⟩)

private lemma card_sdiff_pair_le_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Y : graphH 3 ↪g G) {x₁ x₂ : V} (hx₁ : x₁ ∈ embVerts Y) (hx₂ : x₂ ∈ embVerts Y)
    (hne : x₁ ≠ x₂) : (embVerts Y \ {x₁, x₂}).card ≤ 2 := by
  have hsub : ({x₁, x₂} : Finset V) ⊆ embVerts Y := fun v hv ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
  have hsum := Finset.card_sdiff_add_card_inter (embVerts Y) ({x₁, x₂} : Finset V)
  rw [Finset.inter_eq_right.mpr hsub, card_embVerts, modelOrder_three,
    Finset.card_pair hne] at hsum
  omega

private lemma card_H_sdiff_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (hk : modelOrder k = 5) (H : graphH k ↪g G) {a b : Fin (modelOrder k)} (hne : H a ≠ H b) :
    (embVerts H \ {H a, H b}).card = 3 := by
  have hsub : ({H a, H b} : Finset V) ⊆ embVerts H := fun v hv ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact apply_mem_embVerts H _
  have hsum := Finset.card_sdiff_add_card_inter (embVerts H) ({H a, H b} : Finset V)
  have hcard : (embVerts H).card = 5 := by rw [card_embVerts, hk]
  rw [Finset.inter_eq_right.mpr hsub, Finset.card_pair hne] at hsum; omega

private lemma card_H_sdiff_singleton {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (hk : modelOrder k = 5) (H : graphH k ↪g G) (l : Fin (modelOrder k)) :
    (embVerts H \ {H l}).card = 4 := by
  have hsub : ({H l} : Finset V) ⊆ embVerts H :=
    Finset.singleton_subset_iff.mpr (apply_mem_embVerts H l)
  have hsum := Finset.card_sdiff_add_card_inter (embVerts H) ({H l} : Finset V)
  have hcard : (embVerts H).card = 5 := by rw [card_embVerts, hk]
  rw [Finset.inter_eq_right.mpr hsub, Finset.card_singleton] at hsum; omega

private lemma card_sdiff_tau_add {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (H : graphH k ↪g G) (X : Finset (graphH 3 ↪g G)) :
    (X \ tau H X).card + (tau H X).card = X.card := by
  have hsum := Finset.card_sdiff_add_card_inter X (tau H X)
  rwa [Finset.inter_eq_right.mpr (tau_subset H X)] at hsum

private lemma potential_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (hk : modelOrder k = 5) (H : graphH k ↪g G) (S : Finset V)
    (X : Finset (graphH 3 ↪g G)) (a b : Fin (modelOrder k)) (hab : H a ≠ H b)
    (hc : (tau H X).card = 0) :
    3 * (S ∪ (embVerts H \ {H a, H b})).card + 8 * (X \ tau H X).card ≤
      3 * S.card + 8 * X.card + 10 := by
  have h1 := Finset.card_union_le S (embVerts H \ {H a, H b})
  have h2 := card_H_sdiff_pair hk H hab
  have h3 := card_sdiff_tau_add H X; omega

private lemma potential_one {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (hk : modelOrder k = 5) (H : graphH k ↪g G) (S : Finset V)
    (X : Finset (graphH 3 ↪g G)) (l : Fin (modelOrder k)) (X₁ : graphH 3 ↪g G)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ embVerts X₁) (hx₂ : x₂ ∈ embVerts X₁) (hne : x₁ ≠ x₂)
    (hc : (tau H X).card = 1) :
    3 * (S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁, x₂})).card + 8 * (X \ tau H X).card ≤
      3 * S.card + 8 * X.card + 10 := by
  have h1 := Finset.card_union_le (S ∪ (embVerts H \ {H l})) (embVerts X₁ \ {x₁, x₂})
  have h2 := Finset.card_union_le S (embVerts H \ {H l})
  have h3 := card_H_sdiff_singleton hk H l
  have h4 := card_sdiff_pair_le_two X₁ hx₁ hx₂ hne
  have h5 := card_sdiff_tau_add H X; omega

private lemma potential_two {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (hk : modelOrder k = 5) (H : graphH k ↪g G) (S : Finset V)
    (X : Finset (graphH 3 ↪g G)) (l : Fin (modelOrder k)) (X₁ X₂ : graphH 3 ↪g G)
    {x₁₁ x₁₂ x₂₁ x₂₂ : V} (hx₁₁ : x₁₁ ∈ embVerts X₁) (hx₁₂ : x₁₂ ∈ embVerts X₁)
    (hne₁ : x₁₁ ≠ x₁₂) (hx₂₁ : x₂₁ ∈ embVerts X₂) (hx₂₂ : x₂₂ ∈ embVerts X₂)
    (hne₂ : x₂₁ ≠ x₂₂) (hc : (tau H X).card = 2) :
    3 * (S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁₁, x₁₂}) ∪
        (embVerts X₂ \ {x₂₁, x₂₂})).card + 8 * (X \ tau H X).card ≤
      3 * S.card + 8 * X.card + 10 := by
  have h1 := Finset.card_union_le
    (S ∪ (embVerts H \ {H l}) ∪ (embVerts X₁ \ {x₁₁, x₁₂})) (embVerts X₂ \ {x₂₁, x₂₂})
  have h2 := Finset.card_union_le (S ∪ (embVerts H \ {H l})) (embVerts X₁ \ {x₁₁, x₁₂})
  have h3 := Finset.card_union_le S (embVerts H \ {H l})
  have h4 := card_H_sdiff_singleton hk H l
  have h5 := card_sdiff_pair_le_two X₁ hx₁₁ hx₁₂ hne₁
  have h6 := card_sdiff_pair_le_two X₂ hx₂₁ hx₂₂ hne₂
  have h7 := card_sdiff_tau_add H X; omega

private lemma potential_geThree {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Fin 6}
    (hk : modelOrder k = 5) (H : graphH k ↪g G) (S : Finset V)
    (X : Finset (graphH 3 ↪g G)) (x₁ x₂ : (graphH 3 ↪g G) → V)
    (hall : ∀ Y ∈ tau H X, x₁ Y ∈ embVerts Y ∧ x₂ Y ∈ embVerts Y ∧ x₁ Y ≠ x₂ Y)
    (hc : 3 ≤ (tau H X).card) :
    3 * (S ∪ embVerts H ∪ (tau H X).biUnion fun Y ↦ embVerts Y \ {x₁ Y, x₂ Y}).card +
        8 * (X \ tau H X).card ≤
      3 * S.card + 8 * X.card + 10 := by
  have h1 := Finset.card_union_le (S ∪ embVerts H)
    ((tau H X).biUnion fun Y ↦ embVerts Y \ {x₁ Y, x₂ Y})
  have h2 := Finset.card_union_le S (embVerts H)
  have h3 : (embVerts H).card = 5 := by rw [card_embVerts, hk]
  have hbi : ((tau H X).biUnion fun Y ↦ embVerts Y \ {x₁ Y, x₂ Y}).card ≤ 2 * (tau H X).card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ Y ∈ tau H X, (embVerts Y \ {x₁ Y, x₂ Y}).card
      _ ≤ ∑ _ ∈ tau H X, 2 := Finset.sum_le_sum fun Y hY ↦
          let ⟨hx₁, hx₂, hne⟩ := hall Y hY; card_sdiff_pair_le_two Y hx₁ hx₂ hne
      _ = 2 * (tau H X).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h5 := card_sdiff_tau_add H X; omega

private lemma stepH1_potential {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 0 ↪g G} {S X S' X'} (h : StepH1 G H S X S' X') :
    3 * S'.card + 8 * X'.card ≤ 3 * S.card + 8 * X.card + 10 := by
  cases h with
  | zero hc =>
    exact potential_zero modelOrder_zero H S X (3 : Fin 5) (4 : Fin 5)
      (H.injective.ne (by decide : (3 : Fin 5) ≠ (4 : Fin 5))) hc
  | one X₁ l₁ l₂ x₁ x₂ hc _ _ hx₁ hx₂ hne _ =>
    exact potential_one modelOrder_zero H S X l₂ X₁ hx₁ hx₂ hne hc
  | two X₁ X₂ l z₁ z₂ x₁₁ x₁₂ x₂₁ x₂₂ hc _ _ _ _ _ _ hx₁₁ hx₁₂ hne₁ _ hx₂₁ hx₂₂ hne₂ _ =>
    exact potential_two modelOrder_zero H S X l X₁ X₂ hx₁₁ hx₁₂ hne₁ hx₂₁ hx₂₂ hne₂ hc
  | geThree x₁ x₂ _ hc hall =>
    exact potential_geThree modelOrder_zero H S X x₁ x₂
      (fun Y hY ↦ let ⟨a, b, c, _⟩ := hall Y hY; ⟨a, b, c⟩) hc

private lemma stepH2_potential {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 1 ↪g G} {S X S' X'} (h : StepH2 G H S X S' X') :
    3 * S'.card + 8 * X'.card ≤ 3 * S.card + 8 * X.card + 10 := by
  cases h with
  | zero hc =>
    exact potential_zero modelOrder_one H S X (1 : Fin 5) (2 : Fin 5)
      (H.injective.ne (by decide : (1 : Fin 5) ≠ (2 : Fin 5))) hc
  | one X₁ l₁ l₂ x₁ x₂ hc _ _ _ hx₁ hx₂ hne _ =>
    exact potential_one modelOrder_one H S X l₁.castSucc X₁ hx₁ hx₂ hne hc
  | two X₁ X₂ l₁ l₂ l₃ x₁₁ x₁₂ x₂₁ x₂₂ hc _ _ _ _ _ _ hx₁₁ hx₁₂ hne₁ _ hx₂₁ hx₂₂ hne₂ _ =>
    exact potential_two modelOrder_one H S X l₁.castSucc X₁ X₂ hx₁₁ hx₁₂ hne₁ hx₂₁ hx₂₂ hne₂ hc
  | geThree x₁ x₂ _ hc hall =>
    exact potential_geThree modelOrder_one H S X x₁ x₂
      (fun Y hY ↦ let ⟨a, b, c, _⟩ := hall Y hY; ⟨a, b, c⟩) hc

private lemma stepH3_potential {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : graphH 2 ↪g G} {S X S' X'} (h : StepH3 G H S X S' X') :
    3 * S'.card + 8 * X'.card ≤ 3 * S.card + 8 * X.card + 10 := by
  cases h with
  | zero hc =>
    exact potential_zero modelOrder_two H S X (0 : Fin 5) (1 : Fin 5)
      (H.injective.ne (by decide : (0 : Fin 5) ≠ (1 : Fin 5))) hc
  | one X₁ l₁ l₂ x₁ x₂ hc _ _ _ hx₁ hx₂ hne _ =>
    exact potential_one modelOrder_two H S X l₁.castSucc X₁ hx₁ hx₂ hne hc
  | two X₁ X₂ l₁ l₂ l₃ x₁₁ x₁₂ x₂₁ x₂₂ hc _ _ _ _ _ _ _ hx₁₁ hx₁₂ hne₁ _ hx₂₁ hx₂₂ hne₂ _ =>
    exact potential_two modelOrder_two H S X l₁.castSucc X₁ X₂ hx₁₁ hx₁₂ hne₁ hx₂₁ hx₂₂ hne₂ hc
  | geThree x₁ x₂ _ hc hall =>
    exact potential_geThree modelOrder_two H S X x₁ x₂
      (fun Y hY ↦ let ⟨a, b, c, _⟩ := hall Y hY; ⟨a, b, c⟩) hc

private lemma processSeq_potential {V : Type*} {G : SimpleGraph V} {α : Type*}
    {step : α → Finset V → Finset (graphH 3 ↪g G) → Finset V → Finset (graphH 3 ↪g G) → Prop}
    (hstep : ∀ H S X S' X', step H S X S' X' →
      3 * S'.card + 8 * X'.card ≤ 3 * S.card + 8 * X.card + 10)
    {l S₀ X₀ S₁ X₁} (hp : ProcessSeq step l S₀ X₀ S₁ X₁) :
    3 * S₁.card + 8 * X₁.card ≤ 3 * S₀.card + 8 * X₀.card + 10 * l.length := by
  induction hp with
  | nil => simp
  | cons h1 _ ih =>
    have h := hstep _ _ _ _ _ h1
    rw [List.length_cons]; linarith

private lemma card_process4Set_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) : (process4Set d).card ≤ 2 * (d.packs 4).length := by
  unfold process4Set; generalize d.packs 4 = l
  induction l with
  | nil => simp
  | cons H rest ih =>
    simp only [List.foldr_cons, List.length_cons]
    have hu := Finset.card_union_le ({H (0 : Fin 3), H (1 : Fin 3)} : Finset V)
      (rest.foldr (fun H acc ↦ {H (0 : Fin 3), H (1 : Fin 3)} ∪ acc) (∅ : Finset V))
    have hp : ({H (0 : Fin 3), H (1 : Fin 3)} : Finset V).card ≤ 2 := Finset.card_le_two
    omega

private lemma card_process5Core_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) : (process5Core d).card ≤ (d.packs 5).length := by
  unfold process5Core; generalize d.packs 5 = l
  induction l with
  | nil => simp
  | cons H rest ih =>
    simp only [List.foldr_cons, List.length_cons]
    have hu := Finset.card_union_le ({H (0 : Fin 2)} : Finset V)
      (rest.foldr (fun H acc ↦ {H (0 : Fin 2)} ∪ acc) (∅ : Finset V))
    rw [Finset.card_singleton] at hu
    omega

/-- Cardinality bound `3 * |S| ≤ 2 * |V|` for any repaired five-process result
(`DA18483R1.tex:360-361`). -/
theorem IsRepairedFiveProcessResult.three_mul_card_le_two_mul_card
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) :
    3 * S.card ≤ 2 * Fintype.card V := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, rfl⟩ := hres
  have hp1_bd := processSeq_potential (fun _ _ _ _ _ h ↦ stepH1_potential h) hp1
  have hp2_bd := processSeq_potential (fun _ _ _ _ _ h ↦ stepH2_potential h) hp2
  have hp3_bd := processSeq_potential (fun _ _ _ _ _ h ↦ stepH3_potential h) hp3
  have hX0 : (d.packs 3).toFinset.card = (d.packs 3).length :=
    List.toFinset_card_of_nodup (d.validPacking 3).nodup
  have hE : (∅ : Finset V).card = 0 := Finset.card_empty
  have hS3_bd : 3 * S₃.card ≤ 10 * (d.packs 0).length + 10 * (d.packs 1).length +
      10 * (d.packs 2).length + 8 * (d.packs 3).length := by
    rw [hE, hX0] at hp1_bd; linarith
  have h4 := card_process4Set_le d
  have h5 := card_process5Core_le d
  have hU1 := Finset.card_union_le (S₃ ∪ process4Set d) (process5Core d)
  have hU2 := Finset.card_union_le S₃ (process4Set d)
  have hV : Fintype.card V = 5 * (d.packs 0).length + 5 * (d.packs 1).length +
      5 * (d.packs 2).length + 4 * (d.packs 3).length + 3 * (d.packs 4).length +
      2 * (d.packs 5).length + (activeVerts d.packs 6).card := by
    rw [d.card_eq_sum_lengths_add_v7, Fin.sum_univ_six]
    change (d.packs 0).length * modelOrder 0 + (d.packs 1).length * modelOrder 1 +
      (d.packs 2).length * modelOrder 2 + (d.packs 3).length * modelOrder 3 +
      (d.packs 4).length * modelOrder 4 + (d.packs 5).length * modelOrder 5 +
      (activeVerts d.packs 6).card = _
    simp only [modelOrder_zero, modelOrder_one, modelOrder_two, modelOrder_three,
      modelOrder_four, modelOrder_five]
    ring
  omega

/-- Exact cardinality `S.card = 3` when the decomposition has a single `H_3` and no other
packed subgraphs (for the `(5.2)` erratum counterexample). -/
theorem IsRepairedFiveProcessResult.card_eq_three_of_single_H3
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    {H : graphH 2 ↪g G} (hres : IsRepairedFiveProcessResult d S XFinal)
    (h0 : d.packs 0 = []) (h1 : d.packs 1 = []) (h2 : d.packs 2 = [H])
    (h3 : d.packs 3 = []) (h4 : d.packs 4 = []) (h5 : d.packs 5 = []) :
    S.card = 3 := by
  obtain ⟨S₁, S₂, S₃, X₁, X₂, hp1, hp2, hp3, rfl⟩ := hres
  rw [h0, h3, List.toFinset_nil] at hp1
  cases hp1 with
  | nil =>
    rw [h1] at hp2
    cases hp2 with
    | nil =>
      rw [h2] at hp3
      cases hp3 with
      | cons hstep hrest =>
        cases hrest with
        | nil =>
          have htau_card : (tau H (∅ : Finset (graphH 3 ↪g G))).card = 0 := by
            rw [Finset.subset_empty.mp (tau_subset H ∅), Finset.card_empty]
          cases hstep with
          | zero =>
            have hp4 : process4Set d = ∅ := by simp [process4Set, h4]
            have hp5 : process5Core d = ∅ := by simp [process5Core, h5]
            rw [hp4, hp5, Finset.union_empty, Finset.union_empty, Finset.empty_union,
              embVerts_H3_sdiff_eq H]
            have h23 : H (2 : Fin 5) ∉ ({H (3 : Fin 5), H (4 : Fin 5)} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (heq | heq)
              · exact (by decide : (2 : Fin 5) ≠ 3) (H.injective heq)
              · exact (by decide : (2 : Fin 5) ≠ 4) (H.injective heq)
            have h34 : H (3 : Fin 5) ≠ H (4 : Fin 5) :=
              H.injective.ne (by decide : (3 : Fin 5) ≠ 4)
            rw [Finset.card_insert_of_notMem h23, Finset.card_pair h34]
          | one _ _ _ _ _ hc => omega
          | two _ _ _ _ _ _ _ _ _ hc => omega
          | geThree _ _ _ hc => omega

/-- Exact literal `(5.2)` cardinality `3 + |V_7|` on a single-`H_3` decomposition. -/
theorem IsLiteralFiveProcessResult.card_eq_three_add_v7_of_single_H3
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : GreedyDecomp G} {S_lit : Finset V} {H : graphH 2 ↪g G}
    (hlit : IsLiteralFiveProcessResult d S_lit)
    (h0 : d.packs 0 = []) (h1 : d.packs 1 = []) (h2 : d.packs 2 = [H])
    (h3 : d.packs 3 = []) (h4 : d.packs 4 = []) (h5 : d.packs 5 = []) :
    S_lit.card = 3 + (activeVerts d.packs 6).card := by
  obtain ⟨S, XFinal, hrep, rfl⟩ := hlit
  rw [Finset.card_union_of_disjoint hrep.disjoint_v7,
    hrep.card_eq_three_of_single_H3 h0 h1 h2 h3 h4 h5]

end Invariants

end Papers.arxiv_2507_13752
