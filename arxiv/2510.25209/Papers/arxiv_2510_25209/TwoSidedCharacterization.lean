module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25209.Defs

import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Section 6: Structural Characterization of Popular Matchings in `\TwoSd`

This module formalizes Section 6 (`sec:two-sd-struc`, `main.tex:310-408`) of Koustav De
(`arXiv:2510.25209`).

## Refutation of `thm:two-side-popular-chrc` (`main.tex:322-330`)

Theorem `thm:two-side-popular-chrc` asserts that a matching `M` in a `\TwoSd` instance `I` is
popular if and only if no alternating cycle contains a `(1, 0)` edge, no alternating path from an
unmatched vertex contains a `(1, 0)` edge, and no alternating path contains two or more `(1, 0)`
edges. Both directions are refuted unconditionally under standard Lean axioms:

- `twoSided_chrc_backward_false`: on `K_{1,2}` with `a₀ : b₁ ≻ b₀`, the maximum matching
  `M = {(0, 0)}` has no `(1, 0)` edges (its only non-`M` edge `(0, 1)` is labeled `(1, 1)`), so
  all three conditions hold vacuously, yet `M` is not popular.
- `twoSided_chrc_forward_cond1_false`: on `K_{2,2}`, a popular matching with an alternating cycle
  containing a `(1, 0)` edge.
- `twoSided_chrc_forward_cond2_false`: on `K_{2,1}`, a popular matching with an alternating path
  from an unmatched vertex containing a `(1, 0)` edge.
- `twoSided_chrc_forward_cond3_false`: on an 8-vertex bipartite path, a popular matching with an
  alternating path containing two `(1, 0)` edges.
- `twoSided_chrc_iff_false`: negation of the literal equivalence (even restricted to maximum
  matchings).

## True 3-Level Dual Characterization

To replace the broken characterization and power the polynomial-time algorithms of Section 7, we
prove the exact 3-level witness characterization `twoSided_popular_iff_exists_threeLevelWitness`
from Egerváry's assignment duality (`Cslib.Algorithms.Lean.MaxFlow.exists_perm_assignment`):
a matching `M` is popular in `\TwoSd` if and only if there exists a level assignment
`ℓ : B → Fin 3` satisfying `IsThreeLevelWitness I M ℓ`.

## Main definitions

- `edgeVoteA`, `edgeVoteB`, `IsOneZeroEdge`: Section 6 edge vote labels `(α_e, β_e)`.
- `bipEdge`, `inMatch`, `isMatchedVertex`, `IsAlternatingWalk`, `IsAltPath`, `IsAltCycle`,
  `IsAltPathFromUnmatched`, `PaperCond1`, `PaperCond2`, `PaperCond3`, `PaperTwoSidedChrc`:
  literal formalization of the conditions of `thm:two-side-popular-chrc`.
- `IsThreeLevelWitness`: exact 3-level dual witness characterization of popularity in `\TwoSd`.

## Main results

- `twoSided_chrc_backward_false`, `twoSided_chrc_forward_cond1_false`,
  `twoSided_chrc_forward_cond2_false`, `twoSided_chrc_forward_cond3_false`,
  `twoSided_chrc_iff_false`: refutations of `thm:two-side-popular-chrc`.
- `twoSided_popular_iff_exists_threeLevelWitness`: exact 3-level dual characterization of
  popularity in `\TwoSd`.
- `twoSided_standing_nonvacuity`: non-degenerate witness for Section 6.
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow

namespace TwoSidedOneTieInstance

variable {A B : Type*}

/-! ### 1. Section 6 Edge Vote Labels & Alternating Paths/Cycles (`main.tex:312-329`) -/

/-- The applicant vote `α_e = vote_a(b, M(a))` for an edge `(a, b)` relative to matching `M`
(`main.tex:316-318`): `+1` if `a` is unmatched or strictly prefers `b` to `M(a)`, `-1` if `a`
strictly prefers `M(a)` to `b`, and `0` if `M(a) = b`. -/
noncomputable def edgeVoteA (I : TwoSidedOneTieInstance A B) (M : Finset (A × B))
    (a : A) (b : B) : ℤ :=
  match partnerA M a with
  | none => 1
  | some b₀ =>
    if I.rankA a b < I.rankA a b₀ then 1
    else if I.rankA a b₀ < I.rankA a b then -1
    else 0

/-- Evaluation of `edgeVoteA` when `partnerA M a = none`. -/
theorem edgeVoteA_none (I : TwoSidedOneTieInstance A B) {M : Finset (A × B)} {a : A} {b : B}
    (h : partnerA M a = none) : I.edgeVoteA M a b = 1 := by
  simp [edgeVoteA, h]

/-- Evaluation of `edgeVoteA` when `partnerA M a = some b₀`. -/
theorem edgeVoteA_some (I : TwoSidedOneTieInstance A B) {M : Finset (A × B)} {a : A} {b b₀ : B}
    (h : partnerA M a = some b₀) :
    I.edgeVoteA M a b =
      if I.rankA a b < I.rankA a b₀ then 1
      else if I.rankA a b₀ < I.rankA a b then -1
      else 0 := by
  simp [edgeVoteA, h]

/-- The job vote `β_e = vote_b(a, M(b))` for an edge `(a, b)` relative to matching `M`
(`main.tex:316-318`): `+1` if `b` is unmatched under `M`, and `0` if `b` is matched (since every
job in `\TwoSd` is indifferent among all its neighbors). -/
noncomputable def edgeVoteB (M : Finset (A × B)) (b : B) : ℤ :=
  match partnerB M b with
  | none => 1
  | some _ => 0

/-- Evaluation of `edgeVoteB` when `partnerB M b = none`. -/
theorem edgeVoteB_none {M : Finset (A × B)} {b : B} (h : partnerB M b = none) :
    edgeVoteB M b = 1 := by
  simp [edgeVoteB, h]

/-- Evaluation of `edgeVoteB` when `partnerB M b = some a₀`. -/
theorem edgeVoteB_some {M : Finset (A × B)} {b : B} {a₀ : A} (h : partnerB M b = some a₀) :
    edgeVoteB M b = 0 := by
  simp [edgeVoteB, h]

/-- An edge `(a, b) ∈ E \ M` has Section 6 label `(1, 0)` with respect to `M`
(`main.tex:314-318, 326-328`). -/
def IsOneZeroEdge (I : TwoSidedOneTieInstance A B) (M : Finset (A × B)) (a : A) (b : B) : Prop :=
  I.adj (a, b) = true ∧ (a, b) ∉ M ∧ I.edgeVoteA M a b = 1 ∧ edgeVoteB M b = 0

/-- Characterization of `IsOneZeroEdge`. -/
theorem isOneZeroEdge_iff {I : TwoSidedOneTieInstance A B} {M : Finset (A × B)} {a : A} {b : B} :
    I.IsOneZeroEdge M a b ↔
      I.adj (a, b) = true ∧ (a, b) ∉ M ∧ I.edgeVoteA M a b = 1 ∧ edgeVoteB M b = 0 :=
  Iff.rfl

/-- Undirected bipartite adjacency on `A ⊕ B` induced by `G : A × B → Bool`. -/
def bipEdge (G : A × B → Bool) : A ⊕ B → A ⊕ B → Prop
  | Sum.inl a, Sum.inr b => G (a, b) = true
  | Sum.inr b, Sum.inl a => G (a, b) = true
  | _, _ => False

/-- Undirected membership in a matching `M : Finset (A × B)` on `A ⊕ B`. -/
def inMatch (M : Finset (A × B)) : A ⊕ B → A ⊕ B → Prop
  | Sum.inl a, Sum.inr b => (a, b) ∈ M
  | Sum.inr b, Sum.inl a => (a, b) ∈ M
  | _, _ => False

/-- Whether a vertex of `A ⊕ B` is matched by `M`. -/
def isMatchedVertex (M : Finset (A × B)) : A ⊕ B → Prop
  | Sum.inl a => ∃ b, (a, b) ∈ M
  | Sum.inr b => ∃ a, (a, b) ∈ M

/-- Whether an undirected step between vertices of `A ⊕ B` is a `(1, 0)` edge of `I` w.r.t. `M`. -/
def isOneZeroStep (I : TwoSidedOneTieInstance A B) (M : Finset (A × B)) :
    A ⊕ B → A ⊕ B → Prop
  | Sum.inl a, Sum.inr b => I.IsOneZeroEdge M a b
  | Sum.inr b, Sum.inl a => I.IsOneZeroEdge M a b
  | _, _ => False

/-- An alternating walk in `G` with respect to matching `M`: consecutive pairs are edges of `G`
alternating between edges in `M` and edges outside `M`. -/
def IsAlternatingWalk (G : A × B → Bool) (M : Finset (A × B)) (w : List (A ⊕ B)) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < w.length), bipEdge G w[i] w[i + 1]) ∧
  (∀ (i : ℕ) (hi : i + 2 < w.length),
    inMatch M w[i] w[i + 1] ↔ ¬ inMatch M w[i + 1] w[i + 2])

/-- A simple alternating path with respect to `M` (at least one edge, distinct vertices). -/
def IsAltPath (G : A × B → Bool) (M : Finset (A × B)) (w : List (A ⊕ B)) : Prop :=
  2 ≤ w.length ∧ w.Nodup ∧ IsAlternatingWalk G M w

/-- A simple alternating path starting from an unmatched vertex with respect to `M`. -/
def IsAltPathFromUnmatched (G : A × B → Bool) (M : Finset (A × B)) (w : List (A ⊕ B)) : Prop :=
  IsAltPath G M w ∧ ∃ h : 0 < w.length, ¬ isMatchedVertex M w[0]

/-- A simple alternating cycle with respect to `M` (even length `≥ 4`, distinct vertices, wrapping
edges alternating in and out of `M`). -/
def IsAltCycle (G : A × B → Bool) (M : Finset (A × B)) (w : List (A ⊕ B)) : Prop :=
  4 ≤ w.length ∧ w.length % 2 = 0 ∧ w.Nodup ∧
  (∀ (i : ℕ) (hi : i < w.length),
    bipEdge G w[i] (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega)))) ∧
  (∀ (i : ℕ) (hi : i < w.length),
    inMatch M w[i] (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega))) ↔
      ¬ inMatch M (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega)))
          (w[(i + 2) % w.length]'(Nat.mod_lt _ (by omega))))

/-- Condition (i) of `thm:two-side-popular-chrc` (`main.tex:326`): no alternating cycle contains a
`(1, 0)` edge. -/
def PaperCond1 (I : TwoSidedOneTieInstance A B) (M : Finset (A × B)) : Prop :=
  ∀ w, IsAltCycle I.adj M w →
    ¬ ∃ (i : ℕ) (hi : i < w.length),
      I.isOneZeroStep M w[i] (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega)))

/-- Condition (ii) of `thm:two-side-popular-chrc` (`main.tex:327`): no alternating path starting
from an unmatched vertex contains a `(1, 0)` edge. -/
def PaperCond2 (I : TwoSidedOneTieInstance A B) (M : Finset (A × B)) : Prop :=
  ∀ w, IsAltPathFromUnmatched I.adj M w →
    ¬ ∃ (i : ℕ) (hi : i + 1 < w.length), I.isOneZeroStep M w[i] w[i + 1]

/-- Condition (iii) of `thm:two-side-popular-chrc` (`main.tex:328`): no alternating path contains
two or more `(1, 0)` edges. -/
def PaperCond3 (I : TwoSidedOneTieInstance A B) (M : Finset (A × B)) : Prop :=
  ∀ w, IsAltPath I.adj M w →
    ¬ ∃ (i j : ℕ) (hi : i + 1 < w.length) (hj : j + 1 < w.length),
      i < j ∧ I.isOneZeroStep M w[i] w[i + 1] ∧ I.isOneZeroStep M w[j] w[j + 1]

/-- The combined characterization condition of `thm:two-side-popular-chrc` (`main.tex:322-330`). -/
def PaperTwoSidedChrc (I : TwoSidedOneTieInstance A B) (M : Finset (A × B)) : Prop :=
  IsMatching I.adj M ∧ I.PaperCond1 M ∧ I.PaperCond2 M ∧ I.PaperCond3 M

/-- Characterization of `PaperTwoSidedChrc`. -/
theorem paperTwoSidedChrc_iff {I : TwoSidedOneTieInstance A B} {M : Finset (A × B)} :
    I.PaperTwoSidedChrc M ↔
      IsMatching I.adj M ∧ I.PaperCond1 M ∧ I.PaperCond2 M ∧ I.PaperCond3 M :=
  Iff.rfl

/-! ### 2. Case-2 Refutations of `thm:two-side-popular-chrc` (`main.tex:322-330`) -/

private lemma neg_one_le_voteA (I : TwoSidedOneTieInstance A B)
    (M N : Finset (A × B)) (a : A) : -1 ≤ I.voteA M N a := by
  cases hM : partnerA M a with
  | none =>
    cases hN : partnerA N a with
    | none => rw [I.voteA_none_none hM hN]; omega
    | some _ => rw [I.voteA_none_some hM hN]
  | some _ =>
    cases hN : partnerA N a with
    | none => rw [I.voteA_some_none hM hN]; omega
    | some _ =>
      rw [I.voteA_some_some hM hN]
      split_ifs <;> omega

private lemma card_matchedLeft_eq [DecidableEq A] {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMatching G M) : (matchedLeft M).card = M.card := by
  rw [matchedLeft, Finset.card_image_of_injOn]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (ha : a₁ = a₂)
  subst ha
  rw [hM.2.1 a₁ b₁ b₂ h₁ h₂]

private lemma card_matchedRight_eq [DecidableEq B] {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMatching G M) : (matchedRight M).card = M.card := by
  rw [matchedRight, Finset.card_image_of_injOn]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (hb : b₁ = b₂)
  subst hb
  rw [hM.2.2 a₁ a₂ b₁ h₁ h₂]

/-- **Refutation of the backward (`⇐`) direction of `thm:two-side-popular-chrc`**
(`main.tex:322-330`): on `K_{1,2}` with `a₀ : b₁ ≻ b₀`, the maximum matching `M = {(0, 0)}` has
no `(1, 0)` edge (its only non-`M` edge `(0, 1)` is labeled `(1, 1)` because `b₁` is unmatched),
so conditions (i)–(iii) hold vacuously, yet `N = {(0, 1)}` defeats `M`. -/
theorem twoSided_chrc_backward_false :
    ∃ (I : TwoSidedOneTieInstance (Fin 1) (Fin 2)) (M : Finset (Fin 1 × Fin 2)),
      IsMaxMatching I.adj M ∧ I.PaperTwoSidedChrc M ∧ ¬ I.IsPopular M := by
  let rankI : Fin 1 → Fin 2 → ℕ := fun _ b => if b.val = 1 then 0 else 1
  let I : TwoSidedOneTieInstance (Fin 1) (Fin 2) :=
    { adj := fun _ => true
      rankA := rankI
      strictA := by decide }
  let M : Finset (Fin 1 × Fin 2) := {(0, 0)}
  have hM : IsMatching I.adj M := by decide
  have hmax : IsMaxMatching I.adj M := by
    refine ⟨hM, fun N hN => ?_⟩
    have hcard := card_matchedLeft_eq hN
    have hle : (matchedLeft N).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    have hMcard : M.card = 1 := by decide
    simp only [Fintype.card_fin] at hle
    omega
  have hno10 : ∀ a b, ¬ I.IsOneZeroEdge M a b := by
    intro a b ⟨_, hnotM, _, hB⟩
    fin_cases a
    fin_cases b
    · exact hnotM (by decide)
    · have hnone : partnerB M 1 = none := partnerB_eq_none_iff.mpr (by decide)
      change edgeVoteB M 1 = 0 at hB
      rw [edgeVoteB_none hnone] at hB
      omega
  have hnoStep : ∀ u v, ¬ I.isOneZeroStep M u v := by
    intro u v h
    cases u with
    | inl a => cases v with
      | inl _ => exact h
      | inr b => exact hno10 a b h
    | inr b => cases v with
      | inl a => exact hno10 a b h
      | inr _ => exact h
  have hchrc : I.PaperTwoSidedChrc M := by
    refine ⟨hM, ?_, ?_, ?_⟩
    · intro w _ ⟨i, hi, hstep⟩; exact hnoStep _ _ hstep
    · intro w _ ⟨i, hi, hstep⟩; exact hnoStep _ _ hstep
    · intro w _ ⟨i, _, hi, _, _, hstep, _⟩; exact hnoStep _ _ hstep
  have hnotpop : ¬ I.IsPopular M := by
    intro hpop
    let N : Finset (Fin 1 × Fin 2) := {(0, 1)}
    have hN : IsMatching I.adj N := by decide
    have hge := (I.isPopular_iff.mp hpop).2 N hN
    have hmA0 : partnerA M 0 = some 0 := (partnerA_eq_some_iff hM).mpr (by decide)
    have hnA0 : partnerA N 0 = some 1 := (partnerA_eq_some_iff hN).mpr (by decide)
    have hmB0 : partnerB M 0 = some 0 := (partnerB_eq_some_iff hM).mpr (by decide)
    have hmB1 : partnerB M 1 = none := partnerB_eq_none_iff.mpr (by decide)
    have hnB0 : partnerB N 0 = none := partnerB_eq_none_iff.mpr (by decide)
    have hnB1 : partnerB N 1 = some 0 := (partnerB_eq_some_iff hN).mpr (by decide)
    have hvA0 : I.voteA M N 0 = -1 := by rw [I.voteA_some_some hmA0 hnA0]; decide
    have hvB0 : voteB M N 0 = 1 := voteB_some_none hmB0 hnB0
    have hvB1 : voteB M N 1 = -1 := voteB_none_some hmB1 hnB1
    have hmargin : I.popMargin M N = -1 := by
      have hu1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
      have hu2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [I.popMargin_eq_sum, hu1, hu2]
      simp [hvA0, hvB0, hvB1]
    omega
  exact ⟨I, M, hmax, hchrc, hnotpop⟩

/-- **Refutation of the forward (`⇒`) direction of `thm:two-side-popular-chrc`, condition (i)**
(`main.tex:326`): on `K_{2,2}` with `a₀ : b₁ ≻ b₀` and `a₁ : b₁ ≻ b₀`, `M = {(0, 0), (1, 1)}` is
popular, yet `a₀ - b₁ - a₁ - b₀ - a₀` is an alternating cycle containing the `(1, 0)` edge
`(a₀, b₁)`. -/
theorem twoSided_chrc_forward_cond1_false :
    ∃ (I : TwoSidedOneTieInstance (Fin 2) (Fin 2)) (M : Finset (Fin 2 × Fin 2)),
      I.IsPopular M ∧ ¬ I.PaperCond1 M := by
  let rankI : Fin 2 → Fin 2 → ℕ := fun _ b => if b.val = 1 then 0 else 1
  let I : TwoSidedOneTieInstance (Fin 2) (Fin 2) :=
    { adj := fun _ => true
      rankA := rankI
      strictA := by decide }
  let M : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  have hM : IsMatching I.adj M := by decide
  have hmA0 : partnerA M 0 = some 0 := (partnerA_eq_some_iff hM).mpr (by decide)
  have hmA1 : partnerA M 1 = some 1 := (partnerA_eq_some_iff hM).mpr (by decide)
  have hmB0 : partnerB M 0 = some 0 := (partnerB_eq_some_iff hM).mpr (by decide)
  have hmB1 : partnerB M 1 = some 1 := (partnerB_eq_some_iff hM).mpr (by decide)
  have hpop : I.IsPopular M := by
    rw [I.isPopular_iff]
    refine ⟨hM, fun N hN => ?_⟩
    have hvB0 : 0 ≤ voteB M N 0 := by
      cases hn : partnerB N 0 with
      | none => rw [voteB_some_none hmB0 hn]; omega
      | some _ => rw [voteB_some_some hmB0 hn]
    have hvB1 : 0 ≤ voteB M N 1 := by
      cases hn : partnerB N 1 with
      | none => rw [voteB_some_none hmB1 hn]; omega
      | some _ => rw [voteB_some_some hmB1 hn]
    have hvA : 0 ≤ I.voteA M N 0 + I.voteA M N 1 := by
      cases hn0 : partnerA N 0 with
      | none =>
        rw [I.voteA_some_none hmA0 hn0]
        have := I.neg_one_le_voteA M N 1
        omega
      | some b0 =>
        fin_cases b0
        · have hv0 : I.voteA M N 0 = 0 := by rw [I.voteA_some_some hmA0 hn0]; decide
          cases hn1 : partnerA N 1 with
          | none => rw [hv0, I.voteA_some_none hmA1 hn1]; omega
          | some b1 =>
            fin_cases b1
            · have hv1 : I.voteA M N 1 = 1 := by rw [I.voteA_some_some hmA1 hn1]; decide
              omega
            · have hv1 : I.voteA M N 1 = 0 := by rw [I.voteA_some_some hmA1 hn1]; decide
              omega
        · have hv0 : I.voteA M N 0 = -1 := by rw [I.voteA_some_some hmA0 hn0]; decide
          have hn1ne : partnerA N 1 ≠ some 1 := fun h => by
            have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ N := (partnerA_eq_some_iff hN).mp hn0
            have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ N := (partnerA_eq_some_iff hN).mp h
            exact absurd (hN.2.2 0 1 1 h01 h11) (by decide)
          cases hn1 : partnerA N 1 with
          | none => rw [hv0, I.voteA_some_none hmA1 hn1]; omega
          | some b1 =>
            fin_cases b1
            · have hv1 : I.voteA M N 1 = 1 := by rw [I.voteA_some_some hmA1 hn1]; decide
              omega
            · exact absurd hn1 hn1ne
    have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [I.popMargin_eq_sum, hu]
    simp only [Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)]
    omega
  have hnot1 : ¬ I.PaperCond1 M := by
    intro hc1
    let w : List (Fin 2 ⊕ Fin 2) := [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0]
    have hcyc : IsAltCycle I.adj M w := by
      refine ⟨by decide, by decide, by decide, ?_, ?_⟩
      · intro i hi
        simp only [w, List.length_cons, List.length_nil] at hi
        interval_cases i <;> simp [w, bipEdge, I]
      · intro i hi
        simp only [w, List.length_cons, List.length_nil] at hi
        interval_cases i <;> simp [w, inMatch, M]
    have hstep : I.isOneZeroStep M (w[0]'(by decide)) (w[(0 + 1) % w.length]'(by decide)) := by
      change I.IsOneZeroEdge M 0 1
      refine ⟨rfl, by decide, ?_, ?_⟩
      · rw [I.edgeVoteA_some hmA0]; decide
      · exact edgeVoteB_some hmB1
    exact hc1 w hcyc ⟨0, by decide, hstep⟩
  exact ⟨I, M, hpop, hnot1⟩

/-- **Refutation of the forward (`⇒`) direction of `thm:two-side-popular-chrc`, condition (ii)**
(`main.tex:327`): on `K_{2,1}`, `M = {(0, 0)}` is popular, yet the alternating path
`a₁ - b₀ - a₀` starts at unmatched `a₁` and contains the `(1, 0)` edge `(a₁, b₀)`. -/
theorem twoSided_chrc_forward_cond2_false :
    ∃ (I : TwoSidedOneTieInstance (Fin 2) (Fin 1)) (M : Finset (Fin 2 × Fin 1)),
      I.IsPopular M ∧ ¬ I.PaperCond2 M := by
  let I : TwoSidedOneTieInstance (Fin 2) (Fin 1) :=
    { adj := fun _ => true
      rankA := fun _ _ => 0
      strictA := by decide }
  let M : Finset (Fin 2 × Fin 1) := {(0, 0)}
  have hM : IsMatching I.adj M := by decide
  have hmA0 : partnerA M 0 = some 0 := (partnerA_eq_some_iff hM).mpr (by decide)
  have hmA1 : partnerA M 1 = none := partnerA_eq_none_iff.mpr (by decide)
  have hmB0 : partnerB M 0 = some 0 := (partnerB_eq_some_iff hM).mpr (by decide)
  have hpop : I.IsPopular M := by
    rw [I.isPopular_iff]
    refine ⟨hM, fun N hN => ?_⟩
    have hvB0 : 0 ≤ voteB M N 0 := by
      cases hn : partnerB N 0 with
      | none => rw [voteB_some_none hmB0 hn]; omega
      | some _ => rw [voteB_some_some hmB0 hn]
    have hvA : 0 ≤ I.voteA M N 0 + I.voteA M N 1 := by
      cases hn1 : partnerA N 1 with
      | none =>
        rw [I.voteA_none_none hmA1 hn1]
        cases hn0 : partnerA N 0 with
        | none => rw [I.voteA_some_none hmA0 hn0]; omega
        | some b0 =>
          fin_cases b0
          have hv0 : I.voteA M N 0 = 0 := by rw [I.voteA_some_some hmA0 hn0]; decide
          omega
      | some b1 =>
        fin_cases b1
        have hv1 : I.voteA M N 1 = -1 := I.voteA_none_some hmA1 hn1
        have hn0 : partnerA N 0 = none := partnerA_eq_none_iff.mpr fun b0 hb0 => by
          fin_cases b0
          have h10 : ((1 : Fin 2), (0 : Fin 1)) ∈ N := (partnerA_eq_some_iff hN).mp hn1
          exact absurd (hN.2.2 0 1 0 hb0 h10) (by decide)
        rw [I.voteA_some_none hmA0 hn0, hv1]; omega
    have hu2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hu1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [I.popMargin_eq_sum, hu2, hu1]
    simp only [Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), Finset.sum_singleton]
    omega
  have hnot2 : ¬ I.PaperCond2 M := by
    intro hc2
    let w : List (Fin 2 ⊕ Fin 1) := [Sum.inl 1, Sum.inr 0, Sum.inl 0]
    have hpath : IsAltPathFromUnmatched I.adj M w := by
      refine ⟨⟨by decide, by decide, ?_, ?_⟩, by decide, ?_⟩
      · intro i hi
        simp only [w, List.length_cons, List.length_nil] at hi
        have hi' : i < 2 := by omega
        interval_cases i <;> simp [w, bipEdge, I]
      · intro i hi
        simp only [w, List.length_cons, List.length_nil] at hi
        have hi' : i < 1 := by omega
        interval_cases i
        simp [w, inMatch, M]
      · rintro ⟨b, hb⟩
        exact partnerA_eq_none_iff.mp hmA1 b hb
    have hstep : I.isOneZeroStep M (w[0]'(by decide)) (w[1]'(by decide)) := by
      change I.IsOneZeroEdge M 1 0
      exact ⟨rfl, by decide, I.edgeVoteA_none hmA1, edgeVoteB_some hmB0⟩
    exact hc2 w hpath ⟨0, by decide, hstep⟩
  exact ⟨I, M, hpop, hnot2⟩

/-- **Refutation of the forward (`⇒`) direction of `thm:two-side-popular-chrc`, condition (iii)**
(`main.tex:328`): on an 8-vertex bipartite path `b₀ - a₀ - b₁ - a₁ - b₂ - a₂ - b₃ - a₃` with
`a₀ : b₁ ≻ b₀`, `a₁ : b₁ ≻ b₂`, `a₂ : b₃ ≻ b₂`, the matching `M = {(aᵢ, bᵢ)}` is popular, yet
the alternating path contains two `(1, 0)` edges `(a₀, b₁)` and `(a₂, b₃)`. -/
theorem twoSided_chrc_forward_cond3_false :
    ∃ (I : TwoSidedOneTieInstance (Fin 4) (Fin 4)) (M : Finset (Fin 4 × Fin 4)),
      I.IsPopular M ∧ ¬ I.PaperCond3 M := by
  let adjI : Fin 4 × Fin 4 → Bool := fun e =>
    decide (e.1.val = e.2.val ∨ e.1.val + 1 = e.2.val)
  let rankI : Fin 4 → Fin 4 → ℕ := fun a b =>
    match a.val, b.val with
    | 0, 1 => 0 | 0, 0 => 1
    | 1, 1 => 0 | 1, 2 => 1
    | 2, 3 => 0 | 2, 2 => 1
    | 3, 3 => 0
    | _, _ => 2
  let I : TwoSidedOneTieInstance (Fin 4) (Fin 4) :=
    { adj := adjI
      rankA := rankI
      strictA := by decide }
  let M : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2), (3, 3)}
  have hM : IsMatching I.adj M := by decide
  have hmA0 : partnerA M 0 = some 0 := (partnerA_eq_some_iff hM).mpr (by decide)
  have hmA1 : partnerA M 1 = some 1 := (partnerA_eq_some_iff hM).mpr (by decide)
  have hmA2 : partnerA M 2 = some 2 := (partnerA_eq_some_iff hM).mpr (by decide)
  have hmA3 : partnerA M 3 = some 3 := (partnerA_eq_some_iff hM).mpr (by decide)
  have hmB1 : partnerB M 1 = some 1 := (partnerB_eq_some_iff hM).mpr (by decide)
  have hmB3 : partnerB M 3 = some 3 := (partnerB_eq_some_iff hM).mpr (by decide)
  have hpop : I.IsPopular M := by
    rw [I.isPopular_iff]
    refine ⟨hM, fun N hN => ?_⟩
    have hvB : ∀ b : Fin 4, 0 ≤ voteB M N b := by
      intro b
      have hmB : partnerB M b = some b := (partnerB_eq_some_iff hM).mpr (by fin_cases b <;> decide)
      cases hn : partnerB N b with
      | none => rw [voteB_some_none hmB hn]; omega
      | some _ => rw [voteB_some_some hmB hn]
    have hsumB : 0 ≤ ∑ b : Fin 4, voteB M N b := Finset.sum_nonneg fun b _ => hvB b
    have hpair01 : 0 ≤ I.voteA M N 0 + I.voteA M N 1 := by
      cases hn0 : partnerA N 0 with
      | none =>
        rw [I.voteA_some_none hmA0 hn0]
        have := I.neg_one_le_voteA M N 1
        omega
      | some b0 =>
        have hadj0 : I.adj (0, b0) = true := hN.1 _ ((partnerA_eq_some_iff hN).mp hn0)
        fin_cases b0
        · have hv0 : I.voteA M N 0 = 0 := by rw [I.voteA_some_some hmA0 hn0]; decide
          cases hn1 : partnerA N 1 with
          | none => rw [hv0, I.voteA_some_none hmA1 hn1]; omega
          | some b1 =>
            have hadj1 : I.adj (1, b1) = true := hN.1 _ ((partnerA_eq_some_iff hN).mp hn1)
            fin_cases b1
            · simp [I, adjI] at hadj1
            · have hv1 : I.voteA M N 1 = 0 := by rw [I.voteA_some_some hmA1 hn1]; decide
              omega
            · have hv1 : I.voteA M N 1 = 1 := by rw [I.voteA_some_some hmA1 hn1]; decide
              omega
            · simp [I, adjI] at hadj1
        · have hv0 : I.voteA M N 0 = -1 := by rw [I.voteA_some_some hmA0 hn0]; decide
          have hn1ne : partnerA N 1 ≠ some 1 := fun h => by
            have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ N := (partnerA_eq_some_iff hN).mp hn0
            have h11 : ((1 : Fin 4), (1 : Fin 4)) ∈ N := (partnerA_eq_some_iff hN).mp h
            exact absurd (hN.2.2 0 1 1 h01 h11) (by decide)
          cases hn1 : partnerA N 1 with
          | none => rw [hv0, I.voteA_some_none hmA1 hn1]; omega
          | some b1 =>
            have hadj1 : I.adj (1, b1) = true := hN.1 _ ((partnerA_eq_some_iff hN).mp hn1)
            fin_cases b1
            · simp [I, adjI] at hadj1
            · exact absurd hn1 hn1ne
            · have hv1 : I.voteA M N 1 = 1 := by rw [I.voteA_some_some hmA1 hn1]; decide
              omega
            · simp [I, adjI] at hadj1
        · simp [I, adjI] at hadj0
        · simp [I, adjI] at hadj0
    have hpair23 : 0 ≤ I.voteA M N 2 + I.voteA M N 3 := by
      cases hn2 : partnerA N 2 with
      | none =>
        rw [I.voteA_some_none hmA2 hn2]
        have := I.neg_one_le_voteA M N 3
        omega
      | some b2 =>
        have hadj2 : I.adj (2, b2) = true := hN.1 _ ((partnerA_eq_some_iff hN).mp hn2)
        fin_cases b2
        · simp [I, adjI] at hadj2
        · simp [I, adjI] at hadj2
        · have hv2 : I.voteA M N 2 = 0 := by rw [I.voteA_some_some hmA2 hn2]; decide
          cases hn3 : partnerA N 3 with
          | none => rw [hv2, I.voteA_some_none hmA3 hn3]; omega
          | some b3 =>
            have hadj3 : I.adj (3, b3) = true := hN.1 _ ((partnerA_eq_some_iff hN).mp hn3)
            fin_cases b3
            · simp [I, adjI] at hadj3
            · simp [I, adjI] at hadj3
            · simp [I, adjI] at hadj3
            · have hv3 : I.voteA M N 3 = 0 := by rw [I.voteA_some_some hmA3 hn3]; decide
              omega
        · have hv2 : I.voteA M N 2 = -1 := by rw [I.voteA_some_some hmA2 hn2]; decide
          have hn3ne : partnerA N 3 ≠ some 3 := fun h => by
            have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ N := (partnerA_eq_some_iff hN).mp hn2
            have h33 : ((3 : Fin 4), (3 : Fin 4)) ∈ N := (partnerA_eq_some_iff hN).mp h
            exact absurd (hN.2.2 2 3 3 h23 h33) (by decide)
          cases hn3 : partnerA N 3 with
          | none => rw [hv2, I.voteA_some_none hmA3 hn3]; omega
          | some b3 =>
            have hadj3 : I.adj (3, b3) = true := hN.1 _ ((partnerA_eq_some_iff hN).mp hn3)
            fin_cases b3
            · simp [I, adjI] at hadj3
            · simp [I, adjI] at hadj3
            · simp [I, adjI] at hadj3
            · exact absurd hn3 hn3ne
    have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have hsumA : ∑ a : Fin 4, I.voteA M N a =
        (I.voteA M N 0 + I.voteA M N 1) + (I.voteA M N 2 + I.voteA M N 3) := by
      rw [hu4]
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      omega
    rw [I.popMargin_eq_sum, hsumA]
    omega
  have hnot3 : ¬ I.PaperCond3 M := by
    intro hc3
    let w : List (Fin 4 ⊕ Fin 4) :=
      [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 3, Sum.inl 3]
    have hpath : IsAltPath I.adj M w := by
      refine ⟨by decide, by decide, ?_, ?_⟩
      · intro i hi
        simp only [w, List.length_cons, List.length_nil] at hi
        have hi' : i < 7 := by omega
        interval_cases i <;> simp [w, bipEdge, I, adjI]
      · intro i hi
        simp only [w, List.length_cons, List.length_nil] at hi
        have hi' : i < 6 := by omega
        interval_cases i <;> simp [w, inMatch, M]
    have hstep1 : I.isOneZeroStep M (w[1]'(by decide)) (w[2]'(by decide)) := by
      change I.IsOneZeroEdge M 0 1
      refine ⟨by decide, by decide, ?_, edgeVoteB_some hmB1⟩
      rw [I.edgeVoteA_some hmA0]; decide
    have hstep2 : I.isOneZeroStep M (w[5]'(by decide)) (w[6]'(by decide)) := by
      change I.IsOneZeroEdge M 2 3
      refine ⟨by decide, by decide, ?_, edgeVoteB_some hmB3⟩
      rw [I.edgeVoteA_some hmA2]; decide
    exact hc3 w hpath ⟨1, 5, by decide, by decide, by decide, hstep1, hstep2⟩
  exact ⟨I, M, hpop, hnot3⟩

/-- **Literal refutation of `thm:two-side-popular-chrc`** (`main.tex:322-330`): the claimed
equivalence `I.IsPopular M ↔ I.PaperTwoSidedChrc M` fails even when restricted to maximum
matchings on finite `\TwoSd` instances. -/
theorem twoSided_chrc_iff_false :
    ¬ (∀ (A B : Type) [Fintype A] [Fintype B] (I : TwoSidedOneTieInstance A B)
      (M : Finset (A × B)), IsMaxMatching I.adj M →
        (I.IsPopular M ↔ I.PaperTwoSidedChrc M)) := by
  intro hall
  obtain ⟨I, M, hmax, hchrc, hnotpop⟩ := twoSided_chrc_backward_false
  exact hnotpop ((hall (Fin 1) (Fin 2) I M hmax).mpr hchrc)

/-! ### 3. True 3-Level Dual Characterization of Popular Matchings in `\TwoSd` -/

/-- The popularity edge weight `w_M(a, b) ∈ {1, 2, 3}` relative to matching `M`:
- `3` if `a` is matched in `M` to `b₀` and strictly prefers `b` to `b₀`;
- `1` if `a` is matched in `M` to `b₀` and strictly prefers `b₀` to `b`;
- `2` if `(a, b) ∈ M` or `a` is unmatched in `M`. -/
noncomputable def popEdgeWeight (I : TwoSidedOneTieInstance A B) (M : Finset (A × B))
    (a : A) (b : B) : ℤ :=
  match partnerA M a with
  | none => 2
  | some b₀ =>
    if I.rankA a b < I.rankA a b₀ then 3
    else if I.rankA a b₀ < I.rankA a b then 1
    else 2

/-- **Vote-to-weight identity** for `\TwoSd`: for any two matchings `M` and `N` of `I`,
`I.popMargin M N = 2 * M.card - ∑ e ∈ N, I.popEdgeWeight M e.1 e.2`. -/
theorem popMargin_eq_two_mul_card_sub_sum_weight [Fintype A] [Fintype B]
    (I : TwoSidedOneTieInstance A B) {M N : Finset (A × B)}
    (hM : IsMatching I.adj M) (hN : IsMatching I.adj N) :
    I.popMargin M N = 2 * (M.card : ℤ) - ∑ e ∈ N, I.popEdgeWeight M e.1 e.2 := by
  classical
  have hvoteA : ∀ a : A,
      I.voteA M N a =
        (if a ∈ matchedLeft M then (1 : ℤ) else 0) +
        (if a ∈ matchedLeft N then (1 : ℤ) else 0) -
        (match partnerA N a with | none => 0 | some b => I.popEdgeWeight M a b) := by
    intro a
    cases hMa : partnerA M a with
    | none =>
      have haM : a ∉ matchedLeft M := fun h => by
        obtain ⟨b, hb⟩ := mem_matchedLeft.mp h
        exact partnerA_eq_none_iff.mp hMa b hb
      cases hNa : partnerA N a with
      | none =>
        have haN : a ∉ matchedLeft N := fun h => by
          obtain ⟨b, hb⟩ := mem_matchedLeft.mp h
          exact partnerA_eq_none_iff.mp hNa b hb
        simp [I.voteA_none_none hMa hNa, haM, haN]
      | some b =>
        have haN : a ∈ matchedLeft N := mem_matchedLeft.mpr ⟨b, (partnerA_eq_some_iff hN).mp hNa⟩
        simp [I.voteA_none_some hMa hNa, haM, haN, popEdgeWeight, hMa]
    | some b₀ =>
      have haM : a ∈ matchedLeft M := mem_matchedLeft.mpr ⟨b₀, (partnerA_eq_some_iff hM).mp hMa⟩
      cases hNa : partnerA N a with
      | none =>
        have haN : a ∉ matchedLeft N := fun h => by
          obtain ⟨b, hb⟩ := mem_matchedLeft.mp h
          exact partnerA_eq_none_iff.mp hNa b hb
        simp [I.voteA_some_none hMa hNa, haM, haN]
      | some b =>
        have haN : a ∈ matchedLeft N := mem_matchedLeft.mpr ⟨b, (partnerA_eq_some_iff hN).mp hNa⟩
        rw [I.voteA_some_some hMa hNa]
        simp only [haM, haN, ite_true, popEdgeWeight, hMa]
        by_cases h1 : I.rankA a b₀ < I.rankA a b
        · have h2 : ¬ I.rankA a b < I.rankA a b₀ := lt_asymm h1
          simp [h1, h2]
        · by_cases h2 : I.rankA a b < I.rankA a b₀
          · simp [h1, h2]
          · simp [h1, h2]
  have hvoteB : ∀ b : B,
      voteB M N b =
        (if b ∈ matchedRight M then (1 : ℤ) else 0) -
        (if b ∈ matchedRight N then (1 : ℤ) else 0) := by
    intro b
    cases hMb : partnerB M b with
    | none =>
      have hbM : b ∉ matchedRight M := fun h => by
        obtain ⟨a, ha⟩ := mem_matchedRight.mp h
        exact partnerB_eq_none_iff.mp hMb a ha
      cases hNb : partnerB N b with
      | none =>
        have hbN : b ∉ matchedRight N := fun h => by
          obtain ⟨a, ha⟩ := mem_matchedRight.mp h
          exact partnerB_eq_none_iff.mp hNb a ha
        simp [voteB_none_none hMb hNb, hbM, hbN]
      | some a =>
        have hbN : b ∈ matchedRight N := mem_matchedRight.mpr ⟨a, (partnerB_eq_some_iff hN).mp hNb⟩
        simp [voteB_none_some hMb hNb, hbM, hbN]
    | some a₀ =>
      have hbM : b ∈ matchedRight M := mem_matchedRight.mpr ⟨a₀, (partnerB_eq_some_iff hM).mp hMb⟩
      cases hNb : partnerB N b with
      | none =>
        have hbN : b ∉ matchedRight N := fun h => by
          obtain ⟨a, ha⟩ := mem_matchedRight.mp h
          exact partnerB_eq_none_iff.mp hNb a ha
        simp [voteB_some_none hMb hNb, hbM, hbN]
      | some a =>
        have hbN : b ∈ matchedRight N := mem_matchedRight.mpr ⟨a, (partnerB_eq_some_iff hN).mp hNb⟩
        simp [voteB_some_some hMb hNb, hbM, hbN]
  have hsumW :
      (∑ a : A, match partnerA N a with | none => (0 : ℤ) | some b => I.popEdgeWeight M a b) =
        ∑ e ∈ N, I.popEdgeWeight M e.1 e.2 := by
    have hsub :
        (∑ a : A, match partnerA N a with | none => (0 : ℤ) | some b => I.popEdgeWeight M a b) =
        ∑ a ∈ matchedLeft N,
          match partnerA N a with | none => (0 : ℤ) | some b => I.popEdgeWeight M a b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hnone : partnerA N a = none := partnerA_eq_none_iff.mpr fun b hb =>
        ha (mem_matchedLeft.mpr ⟨b, hb⟩)
      simp [hnone]
    rw [hsub, matchedLeft, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he => ?_
      have hNa : partnerA N e.1 = some e.2 := (partnerA_eq_some_iff hN).mpr he
      simp [hNa]
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (ha : a₁ = a₂)
      subst ha
      rw [hN.2.1 a₁ b₁ b₂ h₁ h₂]
  rw [I.popMargin_eq_sum]
  simp_rw [hvoteA, hvoteB]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumW]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter,
    card_matchedLeft_eq hM, card_matchedRight_eq hM,
    card_matchedLeft_eq hN, card_matchedRight_eq hN]
  omega

/-- **Exact 3-level dual witness** for popularity of a matching `M` in a `\TwoSd` instance `I`:
a level assignment `ℓ : B → Fin 3` such that:
1. `M` is a matching of `I`;
2. every unmatched job `b` has level `2`;
3. every neighbor `b` of an unmatched applicant `a` has level `0`;
4. for every matched pair `(a, b₀) ∈ M` and neighbor `b` of `a`, `b ≻_a b₀ → ℓ(b) < ℓ(b₀)` and
   `b₀ ≻_a b → ℓ(b) ≤ ℓ(b₀) + 1`. -/
def IsThreeLevelWitness (I : TwoSidedOneTieInstance A B) (M : Finset (A × B))
    (ℓ : B → Fin 3) : Prop :=
  IsMatching I.adj M ∧
  (∀ b, partnerB M b = none → (ℓ b).val = 2) ∧
  (∀ a, partnerA M a = none → ∀ b, I.adj (a, b) = true → (ℓ b).val = 0) ∧
  (∀ a b₀, (a, b₀) ∈ M → ∀ b, I.adj (a, b) = true →
    (I.rankA a b < I.rankA a b₀ → (ℓ b).val < (ℓ b₀).val) ∧
    (I.rankA a b₀ < I.rankA a b → (ℓ b).val ≤ (ℓ b₀).val + 1))

/-- Characterization of `IsThreeLevelWitness`. -/
theorem isThreeLevelWitness_iff {I : TwoSidedOneTieInstance A B} {M : Finset (A × B)}
    {ℓ : B → Fin 3} :
    I.IsThreeLevelWitness M ℓ ↔
      IsMatching I.adj M ∧
      (∀ b, partnerB M b = none → (ℓ b).val = 2) ∧
      (∀ a, partnerA M a = none → ∀ b, I.adj (a, b) = true → (ℓ b).val = 0) ∧
      (∀ a b₀, (a, b₀) ∈ M → ∀ b, I.adj (a, b) = true →
        (I.rankA a b < I.rankA a b₀ → (ℓ b).val < (ℓ b₀).val) ∧
        (I.rankA a b₀ < I.rankA a b → (ℓ b).val ≤ (ℓ b₀).val + 1)) :=
  Iff.rfl

private lemma finset_exists_max_image_int {α : Type*} (s : Finset α) (f : α → ℤ)
    (hs : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨x, hxt, hxmax⟩ := ih ht
      by_cases hfa : f x ≤ f a
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hxmax y hyt) hfa
      · refine ⟨x, Finset.mem_insert_of_mem hxt, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · omega
        · exact hxmax y hyt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => by
        rw [Finset.mem_singleton.mp hy]⟩

/-- **Exact 3-Level Characterization of Popular Matchings in `\TwoSd`**:
a matching `M` is popular in a `\TwoSd` instance `I` if and only if there exists a 3-level dual
witness `ℓ : B → Fin 3` satisfying `IsThreeLevelWitness I M ℓ`. -/
theorem twoSided_popular_iff_exists_threeLevelWitness [Fintype A] [Fintype B]
    {I : TwoSidedOneTieInstance A B} {M : Finset (A × B)} :
    I.IsPopular M ↔ ∃ ℓ : B → Fin 3, I.IsThreeLevelWitness M ℓ := by
  classical
  constructor
  · intro hpop
    obtain ⟨hM, hmargin⟩ := I.isPopular_iff.mp hpop
    -- Handle empty `B`, empty `A`, or empty `M` directly.
    by_cases hBne : Nonempty B
    swap
    · have : IsEmpty B := not_nonempty_iff.mp hBne
      refine ⟨isEmptyElim, hM, fun b => isEmptyElim b, fun _ _ b => isEmptyElim b,
        fun _ b₀ => isEmptyElim b₀⟩
    by_cases hMne : M.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hMne
      subst hMne
      have hnoEdge : ∀ a b, I.adj (a, b) = false := by
        intro a b
        cases h : I.adj (a, b)
        · rfl
        · let N : Finset (A × B) := {(a, b)}
          have hN : IsMatching I.adj N := by
            refine ⟨fun e he => by rw [Finset.mem_singleton.mp he]; exact h,
              fun u v₁ v₂ h1 h2 =>
                (Prod.mk.inj (Finset.mem_singleton.mp h1)).2.trans
                  (Prod.mk.inj (Finset.mem_singleton.mp h2)).2.symm,
              fun u₁ u₂ v h1 h2 =>
                (Prod.mk.inj (Finset.mem_singleton.mp h1)).1.trans
                  (Prod.mk.inj (Finset.mem_singleton.mp h2)).1.symm⟩
          have hge := hmargin N hN
          rw [I.popMargin_eq_two_mul_card_sub_sum_weight hM hN] at hge
          have hpa : partnerA (∅ : Finset (A × B)) a = none :=
            partnerA_eq_none_iff.mpr fun _ hm => absurd hm (Finset.notMem_empty _)
          simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, N,
            Finset.sum_singleton, popEdgeWeight, hpa] at hge
          omega
      refine ⟨fun _ => ⟨2, by omega⟩, hM, fun _ _ => rfl,
        fun a _ b hab => Bool.noConfusion ((hnoEdge a b).symm.trans hab),
        fun _ _ hmem => absurd hmem (Finset.notMem_empty _)⟩
    obtain ⟨⟨aStar, bStar⟩, hStar⟩ := hMne
    have hAne : Nonempty A := ⟨aStar⟩
    -- Build the square assignment problem on `(A ⊕ B) × (B ⊕ A)` and apply Egerváry's theorem.
    let eL : A ⊕ B ≃ Fin (Fintype.card (A ⊕ B)) := Fintype.equivFin (A ⊕ B)
    let eR : B ⊕ A ≃ Fin (Fintype.card (A ⊕ B)) := (Equiv.sumComm B A).trans eL
    let c₀ : (A ⊕ B) × (B ⊕ A) → ℤ := fun p =>
      match p with
      | (Sum.inl a, Sum.inl b) => if I.adj (a, b) = true then -I.popEdgeWeight M a b else 0
      | _ => 0
    let c : Fin (Fintype.card (A ⊕ B)) × Fin (Fintype.card (A ⊕ B)) → ℤ :=
      fun p => c₀ (eL.symm p.1, eR.symm p.2)
    -- Bijection `τM : (A ⊕ B) ≃ (B ⊕ A)` representing `M`.
    let toFun : A ⊕ B → B ⊕ A
      | Sum.inl a => match partnerA M a with | some b => Sum.inl b | none => Sum.inr a
      | Sum.inr b => match partnerB M b with | some a => Sum.inr a | none => Sum.inl b
    let invFun : B ⊕ A → A ⊕ B
      | Sum.inl b => match partnerB M b with | some a => Sum.inl a | none => Sum.inr b
      | Sum.inr a => match partnerA M a with | some b => Sum.inr b | none => Sum.inl a
    have hleft : Function.LeftInverse invFun toFun := by
      intro x
      cases x with
      | inl a =>
        cases hMa : partnerA M a with
        | none => simp [toFun, invFun, hMa]
        | some b =>
          have hMb : partnerB M b = some a :=
            (partnerB_eq_some_iff hM).mpr ((partnerA_eq_some_iff hM).mp hMa)
          simp [toFun, invFun, hMa, hMb]
      | inr b =>
        cases hMb : partnerB M b with
        | none => simp [toFun, invFun, hMb]
        | some a =>
          have hMa : partnerA M a = some b :=
            (partnerA_eq_some_iff hM).mpr ((partnerB_eq_some_iff hM).mp hMb)
          simp [toFun, invFun, hMb, hMa]
    have hright : Function.RightInverse invFun toFun := by
      intro y
      cases y with
      | inl b =>
        cases hMb : partnerB M b with
        | none => simp [toFun, invFun, hMb]
        | some a =>
          have hMa : partnerA M a = some b :=
            (partnerA_eq_some_iff hM).mpr ((partnerB_eq_some_iff hM).mp hMb)
          simp [toFun, invFun, hMb, hMa]
      | inr a =>
        cases hMa : partnerA M a with
        | none => simp [toFun, invFun, hMa]
        | some b =>
          have hMb : partnerB M b = some a :=
            (partnerB_eq_some_iff hM).mpr ((partnerA_eq_some_iff hM).mp hMa)
          simp [toFun, invFun, hMa, hMb]
    let τM : (A ⊕ B) ≃ (B ⊕ A) := ⟨toFun, invFun, hleft, hright⟩
    let τ₀ : Equiv.Perm (Fin (Fintype.card (A ⊕ B))) := (eL.symm.trans τM).trans eR
    obtain ⟨σ, y, z, hminσ, hfeas, hsumEq⟩ := exists_perm_assignment c
    -- Extract the real matching `N` from the optimal permutation `σ`.
    let π : (A ⊕ B) ≃ (B ⊕ A) := (eL.trans σ).trans eR.symm
    let N : Finset (A × B) :=
      (Finset.univ.product Finset.univ).filter fun e : A × B =>
        π (Sum.inl e.1) = Sum.inl e.2 ∧ I.adj e = true
    have hN : IsMatching I.adj N := by
      refine ⟨fun e he => (Finset.mem_filter.mp he).2.2, ?_, ?_⟩
      · intro u v₁ v₂ h1 h2
        exact Sum.inl.inj ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      · intro u₁ u₂ v h1 h2
        exact Sum.inl.inj (π.injective
          ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
    have hcost_π : ∑ u : A ⊕ B, c₀ (u, π u) = -(∑ e ∈ N, I.popEdgeWeight M e.1 e.2) := by
      rw [Fintype.sum_sum_type]
      have hR0 : ∑ b : B, c₀ (Sum.inr b, π (Sum.inr b)) = 0 :=
        Finset.sum_eq_zero fun b _ => rfl
      rw [hR0, add_zero]
      have hL : ∑ a : A, c₀ (Sum.inl a, π (Sum.inl a)) =
          ∑ a ∈ matchedLeft N, c₀ (Sum.inl a, π (Sum.inl a)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        cases hπ : π (Sum.inl a) with
        | inr _ => simp [c₀]
        | inl b =>
          cases hadj : I.adj (a, b) with
          | false => simp [c₀, hadj]
          | true =>
            exfalso
            exact ha (mem_matchedLeft.mpr ⟨b,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩,
                hπ, hadj⟩⟩)
      rw [hL, matchedLeft, Finset.sum_image, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨_, hπe, hadje⟩ := Finset.mem_filter.mp he
        simp [c₀, hπe, hadje]
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (ha : a₁ = a₂)
        subst ha
        rw [hN.2.1 a₁ b₁ b₂ h₁ h₂]
    have hcost_τM : ∑ u : A ⊕ B, c₀ (u, τM u) = -(2 * (M.card : ℤ)) := by
      rw [Fintype.sum_sum_type]
      have hR0 : ∑ b : B, c₀ (Sum.inr b, τM (Sum.inr b)) = 0 :=
        Finset.sum_eq_zero fun b _ => rfl
      rw [hR0, add_zero]
      have hL : ∑ a : A, c₀ (Sum.inl a, τM (Sum.inl a)) =
          ∑ a ∈ matchedLeft M, (-2 : ℤ) := by
        have hsub : ∑ a : A, c₀ (Sum.inl a, τM (Sum.inl a)) =
            ∑ a ∈ matchedLeft M, c₀ (Sum.inl a, τM (Sum.inl a)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
          have hnone : partnerA M a = none := partnerA_eq_none_iff.mpr fun b hb =>
            ha (mem_matchedLeft.mpr ⟨b, hb⟩)
          simp [τM, toFun, hnone, c₀]
        rw [hsub]
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨b, hab⟩ := mem_matchedLeft.mp ha
        have hMa : partnerA M a = some b := (partnerA_eq_some_iff hM).mpr hab
        have hadj : I.adj (a, b) = true := hM.1 (a, b) hab
        simp [τM, toFun, hMa, c₀, hadj, popEdgeWeight]
      rw [hL, Finset.sum_const, nsmul_eq_mul, card_matchedLeft_eq hM]
      ring
    -- Compare costs via `eL` reindexing.
    have hsum_σ_eq : ∑ u, c (u, σ u) = ∑ u : A ⊕ B, c₀ (u, π u) := by
      rw [← Equiv.sum_comp eL]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [c, π]
    have hsum_τ_eq : ∑ u, c (u, τ₀ u) = ∑ u : A ⊕ B, c₀ (u, τM u) := by
      rw [← Equiv.sum_comp eL]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [c, τ₀]
    have hge_pop : 0 ≤ I.popMargin M N := hmargin N hN
    rw [I.popMargin_eq_two_mul_card_sub_sum_weight hM hN] at hge_pop
    have hle_cost : ∑ u : A ⊕ B, c₀ (u, τM u) ≤ ∑ u : A ⊕ B, c₀ (u, π u) := by
      rw [hcost_τM, hcost_π]; omega
    -- Pull back potentials `y₀`, `z₀` to `A ⊕ B` and `B ⊕ A`.
    let y₀ : A ⊕ B → ℤ := fun u => y (eL u)
    let z₀ : B ⊕ A → ℤ := fun v => z (eR v)
    have hfeas₀ : ∀ u v, y₀ u + z₀ v ≤ c₀ (u, v) := by
      intro u v
      have h := hfeas (eL u) (eR v)
      simpa [c, y₀, z₀] using h
    have hpot_sum : ∑ u : A ⊕ B, (y₀ u + z₀ (τM u)) = ∑ u : A ⊕ B, c₀ (u, τM u) := by
      have h1 : ∑ u, y u = ∑ u : A ⊕ B, y₀ u := (Equiv.sum_comp eL (fun u => y u)).symm
      have h2 : ∑ v, z v = ∑ v : B ⊕ A, z₀ v := (Equiv.sum_comp eR (fun v => z v)).symm
      have h3 : ∑ u : A ⊕ B, z₀ (τM u) = ∑ v : B ⊕ A, z₀ v := Equiv.sum_comp τM z₀
      have hle_pot : ∑ u : A ⊕ B, (y₀ u + z₀ (τM u)) ≤ ∑ u : A ⊕ B, c₀ (u, τM u) :=
        Finset.sum_le_sum fun u _ => hfeas₀ u (τM u)
      have hge_pot : ∑ u : A ⊕ B, c₀ (u, τM u) ≤ ∑ u : A ⊕ B, (y₀ u + z₀ (τM u)) := by
        rw [Finset.sum_add_distrib, h3, ← h1, ← h2, ← hsumEq, hsum_σ_eq]
        exact hle_cost
      exact le_antisymm hle_pot hge_pot
    have htight : ∀ u : A ⊕ B, y₀ u + z₀ (τM u) = c₀ (u, τM u) := fun u =>
      (Finset.sum_eq_sum_iff_of_le (fun x _ => hfeas₀ x (τM x))).mp hpot_sum u (Finset.mem_univ u)
    -- Normalize potentials via `Y_max = max_{b} y₀ (inr b)` and `Z_max = max_{a} z₀ (inr a)`.
    obtain ⟨bMax, -, hbMax⟩ := finset_exists_max_image_int (Finset.univ : Finset B)
      (fun b => y₀ (Sum.inr b)) Finset.univ_nonempty
    obtain ⟨aMax, -, haMax⟩ := finset_exists_max_image_int (Finset.univ : Finset A)
      (fun a => z₀ (Sum.inr a)) Finset.univ_nonempty
    let Ymax : ℤ := y₀ (Sum.inr bMax)
    let Zmax : ℤ := z₀ (Sum.inr aMax)
    have hYZ_le : Ymax + Zmax ≤ 0 := hfeas₀ (Sum.inr bMax) (Sum.inr aMax)
    have hYZ_ge : 0 ≤ Ymax + Zmax := by
      have htStar := htight (Sum.inr bStar)
      have hmBStar : partnerB M bStar = some aStar := (partnerB_eq_some_iff hM).mpr hStar
      simp only [τM, Equiv.coe_fn_mk, toFun, hmBStar, c₀] at htStar
      have hy1 : y₀ (Sum.inr bStar) ≤ Ymax := hbMax bStar (Finset.mem_univ bStar)
      have hz1 : z₀ (Sum.inr aStar) ≤ Zmax := haMax aStar (Finset.mem_univ aStar)
      omega
    have hYZ_eq : Ymax + Zmax = 0 := le_antisymm hYZ_le hYZ_ge
    let α : A → ℤ := fun a => -y₀ (Sum.inl a) - Zmax
    let β : B → ℤ := fun b => -z₀ (Sum.inl b) - Ymax
    have hα_nonneg : ∀ a, 0 ≤ α a := fun a => by
      have h := hfeas₀ (Sum.inl a) (Sum.inr aMax)
      simp only [c₀] at h
      dsimp only [α, Zmax]; omega
    have hβ_nonneg : ∀ b, 0 ≤ β b := fun b => by
      have h := hfeas₀ (Sum.inr bMax) (Sum.inl b)
      simp only [c₀] at h
      dsimp only [β, Ymax]; omega
    have hαβ_edge : ∀ a b, I.adj (a, b) = true → I.popEdgeWeight M a b ≤ α a + β b := by
      intro a b hadj
      have h := hfeas₀ (Sum.inl a) (Sum.inl b)
      simp only [c₀, hadj, ite_true] at h
      dsimp only [α, β]; omega
    have hαβ_match : ∀ a b, (a, b) ∈ M → α a + β b = 2 := by
      intro a b hab
      have ht := htight (Sum.inl a)
      have hMa : partnerA M a = some b := (partnerA_eq_some_iff hM).mpr hab
      have hadj : I.adj (a, b) = true := hM.1 (a, b) hab
      simp only [τM, Equiv.coe_fn_mk, toFun, hMa, c₀, hadj, ite_true,
        popEdgeWeight, lt_irrefl, ite_false] at ht
      dsimp only [α, β]; omega
    have hα_unmatched : ∀ a, partnerA M a = none → α a = 0 := by
      intro a hMa
      have ht := htight (Sum.inl a)
      simp only [τM, Equiv.coe_fn_mk, toFun, hMa, c₀] at ht
      have hz := haMax a (Finset.mem_univ a)
      have h0 := hα_nonneg a
      dsimp only [α, Zmax] at h0 ⊢; omega
    have hβ_unmatched : ∀ b, partnerB M b = none → β b = 0 := by
      intro b hMb
      have ht := htight (Sum.inr b)
      simp only [τM, Equiv.coe_fn_mk, toFun, hMb, c₀] at ht
      have hy := hbMax b (Finset.mem_univ b)
      have h0 := hβ_nonneg b
      dsimp only [β, Ymax] at h0 ⊢; omega
    have hβ_le_two : ∀ b, β b ≤ 2 := by
      intro b
      cases hMb : partnerB M b with
      | none => rw [hβ_unmatched b hMb]; omega
      | some a =>
        have hsum := hαβ_match a b ((partnerB_eq_some_iff hM).mp hMb)
        have hα0 := hα_nonneg a
        omega
    let ℓ : B → Fin 3 := fun b =>
      ⟨(2 - β b).toNat, by have := hβ_nonneg b; have := hβ_le_two b; omega⟩
    have hℓ_val : ∀ b, ((ℓ b).val : ℤ) = 2 - β b := by
      intro b
      have h0 := hβ_nonneg b; have h2 := hβ_le_two b
      dsimp only [ℓ]; omega
    refine ⟨ℓ, hM, ?_, ?_, ?_⟩
    · intro b hMb
      have hval := hℓ_val b
      rw [hβ_unmatched b hMb] at hval
      omega
    · intro a hMa b hadj
      have hge := hαβ_edge a b hadj
      simp only [popEdgeWeight, hMa] at hge
      rw [hα_unmatched a hMa] at hge
      have hval := hℓ_val b
      have h2 := hβ_le_two b
      omega
    · intro a b₀ hab₀ b hadj
      have hMa : partnerA M a = some b₀ := (partnerA_eq_some_iff hM).mpr hab₀
      have hge := hαβ_edge a b hadj
      have hsum := hαβ_match a b₀ hab₀
      have hv0 := hℓ_val b₀
      have hvb := hℓ_val b
      constructor
      · intro hlt
        simp only [popEdgeWeight, hMa, hlt, ite_true] at hge
        omega
      · intro hgt
        have hnotlt : ¬ I.rankA a b < I.rankA a b₀ := lt_asymm hgt
        simp only [popEdgeWeight, hMa, hnotlt, hgt, ite_false, ite_true] at hge
        omega
  · rintro ⟨ℓ, hM, hUnmB, hUnmA, hMatch⟩
    rw [I.isPopular_iff]
    refine ⟨hM, fun N hN => ?_⟩
    rw [I.popMargin_eq_two_mul_card_sub_sum_weight hM hN]
    let β : B → ℤ := fun b => 2 - ((ℓ b).val : ℤ)
    let α : A → ℤ := fun a =>
      match partnerA M a with
      | none => 0
      | some b₀ => ((ℓ b₀).val : ℤ)
    have hα0 : ∀ a, 0 ≤ α a := fun a => by
      cases h : partnerA M a <;> simp [α, h]
    have hβ0 : ∀ b, 0 ≤ β b := fun b => by
      have := (ℓ b).isLt; dsimp only [β]; omega
    have hfeas : ∀ a b, I.adj (a, b) = true → I.popEdgeWeight M a b ≤ α a + β b := by
      intro a b hadj
      cases hMa : partnerA M a with
      | none =>
        have h0 := hUnmA a hMa b hadj
        simp only [popEdgeWeight, α, β, hMa, h0]; omega
      | some b₀ =>
        have hab₀ : (a, b₀) ∈ M := (partnerA_eq_some_iff hM).mp hMa
        obtain ⟨hlt_imp, hgt_imp⟩ := hMatch a b₀ hab₀ b hadj
        simp only [popEdgeWeight, α, β, hMa]
        by_cases h1 : I.rankA a b < I.rankA a b₀
        · have := hlt_imp h1; simp only [h1, ite_true]; omega
        · by_cases h2 : I.rankA a b₀ < I.rankA a b
          · have := hgt_imp h2; simp only [h1, h2, ite_false, ite_true]; omega
          · have heq : b = b₀ := I.strictA a b b₀ hadj (hM.1 _ hab₀) (by omega)
            subst heq; simp only [h1, ite_false]; omega
    have hN_le : ∑ e ∈ N, I.popEdgeWeight M e.1 e.2 ≤ ∑ a : A, α a + ∑ b : B, β b := by
      calc ∑ e ∈ N, I.popEdgeWeight M e.1 e.2
          ≤ ∑ e ∈ N, (α e.1 + β e.2) :=
            Finset.sum_le_sum fun e he => hfeas e.1 e.2 (hN.1 e he)
        _ = ∑ a ∈ matchedLeft N, α a + ∑ b ∈ matchedRight N, β b :=
            hN.sum_potential_eq α β
        _ ≤ ∑ a : A, α a + ∑ b : B, β b :=
            add_le_add
              (Finset.sum_le_univ_sum_of_nonneg hα0)
              (Finset.sum_le_univ_sum_of_nonneg hβ0)
    have hsum_eq : ∑ a : A, α a + ∑ b : B, β b = 2 * (M.card : ℤ) := by
      have hA_sub : ∑ a : A, α a = ∑ a ∈ matchedLeft M, α a := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        have hMa : partnerA M a = none := partnerA_eq_none_iff.mpr fun b hb =>
          ha (mem_matchedLeft.mpr ⟨b, hb⟩)
        simp [α, hMa]
      have hB_sub : ∑ b : B, β b = ∑ b ∈ matchedRight M, β b := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        have hMb : partnerB M b = none := partnerB_eq_none_iff.mpr fun a ha =>
          hb (mem_matchedRight.mpr ⟨a, ha⟩)
        have h2 := hUnmB b hMb
        simp [β, h2]
      rw [hA_sub, hB_sub, ← hM.sum_potential_eq α β]
      have h2 : ∑ e ∈ M, (α e.1 + β e.2) = ∑ _e ∈ M, (2 : ℤ) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hMa : partnerA M e.1 = some e.2 := (partnerA_eq_some_iff hM).mpr he
        simp only [α, β, hMa]; omega
      rw [h2, Finset.sum_const, nsmul_eq_mul]; ring
    omega

/-- Non-vacuity witness for Section 6: a non-degenerate `2 × 2` `\TwoSd` instance admitting a
popular matching certified by a 3-level witness. -/
theorem twoSided_standing_nonvacuity :
    ∃ (I : TwoSidedOneTieInstance (Fin 2) (Fin 2)) (M : Finset (Fin 2 × Fin 2))
      (ℓ : Fin 2 → Fin 3),
      I.IsThreeLevelWitness M ℓ ∧ I.IsPopular M ∧ M.card = 2 := by
  let rankI : Fin 2 → Fin 2 → ℕ := fun _ b => if b.val = 1 then 0 else 1
  let I : TwoSidedOneTieInstance (Fin 2) (Fin 2) :=
    { adj := fun _ => true
      rankA := rankI
      strictA := by decide }
  let M : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  let ℓ : Fin 2 → Fin 3 := fun b => if b.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hM : IsMatching I.adj M := by decide
  have hwit : I.IsThreeLevelWitness M ℓ := by
    refine ⟨hM, ?_, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · change partnerB M 0 = none at hb
        exact absurd ((partnerB_eq_some_iff hM).mpr (by decide : ((0 : Fin 2), 0) ∈ M))
          (by rw [hb]; decide)
      · change partnerB M 1 = none at hb
        exact absurd ((partnerB_eq_some_iff hM).mpr (by decide : ((1 : Fin 2), 1) ∈ M))
          (by rw [hb]; decide)
    · intro a ha
      fin_cases a
      · change partnerA M 0 = none at ha
        exact absurd ((partnerA_eq_some_iff hM).mpr (by decide : ((0 : Fin 2), 0) ∈ M))
          (by rw [ha]; decide)
      · change partnerA M 1 = none at ha
        exact absurd ((partnerA_eq_some_iff hM).mpr (by decide : ((1 : Fin 2), 1) ∈ M))
          (by rw [ha]; decide)
    · intro a b₀ hab₀ b _
      fin_cases a <;> fin_cases b₀ <;> fin_cases b <;> simp [I, rankI, ℓ, M] at hab₀ ⊢
  exact ⟨I, M, ℓ, hwit, twoSided_popular_iff_exists_threeLevelWitness.mpr ⟨ℓ, hwit⟩, by decide⟩

end TwoSidedOneTieInstance

end Papers.arxiv_2510_25209
