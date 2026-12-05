module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apekshya Bhattarai, Dinisha Uprety, Pooja
   Pathak, Safal Narshing Shrestha, Salina Narkarmi, Sanjog Sigdel, "A Study Of Sudoku Solving
   Algorithms: Backtracking and Heuristic", arXiv:2507.09708, https://arxiv.org/abs/2507.09708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09708.Defs
public import Papers.arxiv_2507_09708.Backtracking
public import Papers.arxiv_2507_09708.Heuristics
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Heuristic Cost Function, Separation Witnesses, and Joint Non-Vacuity (`arXiv:2507.09708`)

This module formalizes (under standard Lean axioms):

* the heuristic cost function $f(s) = g(s) + h(s)$ of Section 3.4.2 (`main.tex:403-433`), where
  $g(s) = 81 - |\mathrm{possibilities}|$ and
  $h(s) = \sum_{(i,j) \in \mathrm{possibilities}} 1 / |P(i,j)|$, with explicit dead-end guard
  `NoDeadEnd`, exact range bounds, attainment characterization $f(s) = 81$, and monotonicity /
  strict increase under consistent forward-checking moves;
* the speedup ratio $T_{\mathrm{backtrack}} / T_{\mathrm{heuristic}}$ of Section 4.1
  (`main.tex:457`);
* explicit valid $9 \times 9$ Sudoku separation witnesses (both unsolvable dead-end pruning and
  solvable zero-backtrack resolution) proving `solveWithHeuristicsSteps < solveSteps`;
* an unconditional non-degenerate joint-hypothesis witness simultaneously inhabiting all core
  predicates and evaluating $f(s) = 80.5 < 81 = f(s')$.

## Main definitions

* `Papers.arxiv_2507_09708.pathCost`, `Papers.arxiv_2507_09708.heuristicEstimate`,
  `Papers.arxiv_2507_09708.totalCost`, `Papers.arxiv_2507_09708.NoDeadEnd` (`main.tex:406-433`)
* `Papers.arxiv_2507_09708.speedupRatio` (`main.tex:457`)
* `Papers.arxiv_2507_09708.deadEndGrid`, `Papers.arxiv_2507_09708.swappedCanonicalSudoku`,
  `Papers.arxiv_2507_09708.solvableBranchGrid`

## Main results

* `Papers.arxiv_2507_09708.heuristicEstimate_bounds`,
  `Papers.arxiv_2507_09708.totalCost_bounds`,
  `Papers.arxiv_2507_09708.totalCost_eq_81_iff`
* `Papers.arxiv_2507_09708.totalCost_mono_propagateMove`,
  `Papers.arxiv_2507_09708.totalCost_lt_propagateMove_of_branch`,
  `Papers.arxiv_2507_09708.totalCost_lt_propagateMove_of_peer_elim`
* `Papers.arxiv_2507_09708.exists_valid_grid_heuristicsSteps_lt_solveSteps`,
  `Papers.arxiv_2507_09708.exists_solvable_grid_heuristicsSteps_lt_solveSteps`,
  `Papers.arxiv_2507_09708.nonvacuity_joint_witness`
-/

public section

namespace Papers.arxiv_2507_09708

/-- Path-progress term $g(s) = 81 - |\mathrm{possibilities}|$ of the heuristic cost function
(`main.tex:422`). -/
noncomputable def pathCost (P : Possibilities) : ℝ :=
  81 - ((possDom P).card : ℝ)

/-- Heuristic estimate term $h(s) = \sum_{(i,j) \in \mathrm{possibilities}} 1 / |P(i,j)|$
(`main.tex:425`). -/
noncomputable def heuristicEstimate (P : Possibilities) : ℝ :=
  ∑ p ∈ possDom P, (1 : ℝ) / ((possSet P p).card : ℝ)

/-- Total heuristic cost function $f(s) = g(s) + h(s)$ (`main.tex:407, 432`). -/
noncomputable def totalCost (P : Possibilities) : ℝ :=
  pathCost P + heuristicEstimate P

/-- Dead-end-free guard ensuring every active empty cell has $|P(i,j)| > 0$ so that no term
$1 / |P(i,j)|$ divides by zero (`main.tex:425`). -/
def NoDeadEnd (P : Possibilities) : Prop :=
  ∀ p ∈ possDom P, 0 < (possSet P p).card

lemma noDeadEnd_iff (P : Possibilities) :
    NoDeadEnd P ↔ ∀ p ∈ possDom P, 0 < (possSet P p).card :=
  Iff.rfl

/-- Under `PossibilitiesInvariant board P`, `pathCost P` equals the number of filled clues of
`board`. -/
theorem pathCost_eq_clueCount {board : PartialGrid} {P : Possibilities}
    (hinv : PossibilitiesInvariant board P) :
    pathCost P = (clueCount board : ℝ) := by
  unfold pathCost
  rw [possDom_eq_emptyCells_of_invariant hinv]
  have hsum : ((emptyCells board).card : ℝ) + (clueCount board : ℝ) = 81 := by
    exact_mod_cast card_emptyCells_add_clueCount board
  linarith

/-- For any possibilities map `P`, $0 \le g(s) \le 81$. -/
theorem pathCost_bounds (P : Possibilities) :
    0 ≤ pathCost P ∧ pathCost P ≤ 81 := by
  unfold pathCost
  have hle : (possDom P).card ≤ 81 := by
    have hcard : (possDom P).card ≤ (Finset.univ : Finset Cell).card :=
      Finset.card_le_univ (possDom P)
    have huniv : (Finset.univ : Finset Cell).card = 81 := by decide
    omega
  have hleR : ((possDom P).card : ℝ) ≤ 81 := by exact_mod_cast hle
  have hnn : (0 : ℝ) ≤ ((possDom P).card : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- On a completely filled state (`possDom P = ∅`), $g(s) = 81$, $h(s) = 0$, and $f(s) = 81$. -/
theorem totalCost_of_empty_dom {P : Possibilities} (h : possDom P = ∅) :
    pathCost P = 81 ∧ heuristicEstimate P = 0 ∧ totalCost P = 81 := by
  unfold totalCost pathCost heuristicEstimate
  rw [h]
  simp

private lemma possSet_card_le_nine (P : Possibilities) (p : Cell) :
    (possSet P p).card ≤ 9 := by
  have hle : (possSet P p).card ≤ Fintype.card Digit := Finset.card_le_univ (possSet P p)
  have h9 : Fintype.card Digit = 9 := by decide
  omega

/-- Exact lower and upper bounds on $h(s)$ for any dead-end-free state `P`:
$|\mathrm{possibilities}| / 9 \le h(s) \le |\mathrm{possibilities}|$. -/
theorem heuristicEstimate_bounds {P : Possibilities} (hnd : NoDeadEnd P) :
    ((possDom P).card : ℝ) / 9 ≤ heuristicEstimate P ∧
      heuristicEstimate P ≤ ((possDom P).card : ℝ) := by
  unfold heuristicEstimate
  constructor
  · have hlow :
        ∑ _p ∈ possDom P, ((1 : ℝ) / 9) ≤
          ∑ p ∈ possDom P, (1 : ℝ) / ((possSet P p).card : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpos : (0 : ℝ) < ((possSet P p).card : ℝ) := Nat.cast_pos.mpr (hnd p hp)
      have hle9 : ((possSet P p).card : ℝ) ≤ 9 := by exact_mod_cast possSet_card_le_nine P p
      exact one_div_le_one_div_of_le hpos hle9
    rw [Finset.sum_const, nsmul_eq_mul] at hlow
    linarith
  · have hhigh :
        ∑ p ∈ possDom P, (1 : ℝ) / ((possSet P p).card : ℝ) ≤
          ∑ _p ∈ possDom P, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hge1 : (1 : ℝ) ≤ ((possSet P p).card : ℝ) := by
        have := hnd p hp
        exact_mod_cast this
      exact div_le_one_of_le₀ hge1 (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hhigh
    exact hhigh

/-- Exact bounds on $f(s) = g(s) + h(s)$ for any dead-end-free state `P`:
$9 \le 81 - \frac{8}{9}|\mathrm{possibilities}| \le f(s) \le 81$. -/
theorem totalCost_bounds {P : Possibilities} (hnd : NoDeadEnd P) :
    9 ≤ totalCost P ∧
      81 - (8 / 9 : ℝ) * ((possDom P).card : ℝ) ≤ totalCost P ∧
      totalCost P ≤ 81 := by
  obtain ⟨hlow, hhigh⟩ := heuristicEstimate_bounds hnd
  have hle81 : ((possDom P).card : ℝ) ≤ 81 := by
    have hcard : (possDom P).card ≤ (Finset.univ : Finset Cell).card :=
      Finset.card_le_univ (possDom P)
    have huniv : (Finset.univ : Finset Cell).card = 81 := by decide
    have : (possDom P).card ≤ 81 := by omega
    exact_mod_cast this
  unfold totalCost pathCost
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Attainment characterization for the upper bound $f(s) = 81$: under `NoDeadEnd P`,
$f(s) = 81$ iff every remaining empty cell is a naked single ($|P(i,j)| = 1$). -/
theorem totalCost_eq_81_iff {P : Possibilities} (hnd : NoDeadEnd P) :
    totalCost P = 81 ↔ ∀ p ∈ possDom P, (possSet P p).card = 1 := by
  unfold totalCost pathCost heuristicEstimate
  have hle_each : ∀ p ∈ possDom P, (1 : ℝ) / ((possSet P p).card : ℝ) ≤ 1 := by
    intro p hp
    have hge1 : (1 : ℝ) ≤ ((possSet P p).card : ℝ) := by
      have := hnd p hp
      exact_mod_cast this
    exact div_le_one_of_le₀ hge1 (by linarith)
  constructor
  · intro h81 p hp
    have hsumEq :
        ∑ q ∈ possDom P, (1 : ℝ) / ((possSet P q).card : ℝ) = ∑ _q ∈ possDom P, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have hterm : (1 : ℝ) / ((possSet P p).card : ℝ) = 1 :=
      (Finset.sum_eq_sum_iff_of_le hle_each).mp hsumEq p hp
    have hpos : (0 : ℝ) < ((possSet P p).card : ℝ) := Nat.cast_pos.mpr (hnd p hp)
    have hcardR : ((possSet P p).card : ℝ) = 1 := by
      have h1 : (1 : ℝ) = 1 * ((possSet P p).card : ℝ) := (div_eq_iff (ne_of_gt hpos)).mp hterm
      linarith
    exact_mod_cast hcardR
  · intro hall
    have hsum :
        ∑ q ∈ possDom P, (1 : ℝ) / ((possSet P q).card : ℝ) = ((possDom P).card : ℝ) := by
      calc ∑ q ∈ possDom P, (1 : ℝ) / ((possSet P q).card : ℝ)
          = ∑ _q ∈ possDom P, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [hall q hq]
              norm_num
        _ = ((possDom P).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith

private lemma possSet_propagateMove_subset (P : Possibilities) (p : Cell) (d : Digit)
    {q : Cell} (hqp : q ≠ p) :
    possSet (propagateMove P p d) q ⊆ possSet P q := by
  by_cases hpeer : q ∈ getAffectedCells p
  · cases hPq : P q with
    | none =>
      have hnone : propagateMove P p d q = none := by
        rw [propagateMove_apply_peer P hpeer d, hPq]
        rfl
      rw [possSet_eq_empty_of_none hnone, possSet_eq_empty_of_none hPq]
    | some T =>
      have hsome : propagateMove P p d q = some (T.erase d) := by
        rw [propagateMove_apply_peer P hpeer d, hPq]
        rfl
      rw [possSet_eq_of_some hsome, possSet_eq_of_some hPq]
      exact Finset.erase_subset d T
  · have hEq : propagateMove P p d q = P q := propagateMove_apply_nonpeer P hqp hpeer d
    cases hPq : P q with
    | none =>
      rw [possSet_eq_empty_of_none (hEq.trans hPq), possSet_eq_empty_of_none hPq]
    | some T =>
      rw [possSet_eq_of_some (hEq.trans hPq), possSet_eq_of_some hPq]

private lemma totalCost_diff_propagateMove {P : Possibilities} {p : Cell} {S : Finset Digit}
    (hp : P p = some S) (d : Digit) :
    totalCost (propagateMove P p d) - totalCost P =
      (1 - (1 : ℝ) / (S.card : ℝ)) +
        ∑ q ∈ (possDom P).erase p,
          ((1 : ℝ) / ((possSet (propagateMove P p d) q).card : ℝ) -
            (1 : ℝ) / ((possSet P q).card : ℝ)) := by
  have hpMem : p ∈ possDom P := by rw [mem_possDom_iff, hp]; rfl
  unfold totalCost pathCost heuristicEstimate
  rw [possDom_propagateMove]
  have hcard : (((possDom P).erase p).card : ℝ) + 1 = ((possDom P).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hpMem
  have hsplit :
      ∑ q ∈ possDom P, (1 : ℝ) / ((possSet P q).card : ℝ) =
        (1 : ℝ) / (S.card : ℝ) +
          ∑ q ∈ (possDom P).erase p, (1 : ℝ) / ((possSet P q).card : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hpMem, possSet_eq_of_some hp]
  rw [Finset.sum_sub_distrib, hsplit]
  linarith

/-- Monotonicity of $f(s)$ along consistent forward-checking moves: placing $d \in P(p)$ at empty
cell `p` never decreases `totalCost` whenever the successor state remains dead-end-free. -/
theorem totalCost_mono_propagateMove {P : Possibilities} {p : Cell} {S : Finset Digit}
    (hp : P p = some S) {d : Digit} (hd : d ∈ S) (hnd' : NoDeadEnd (propagateMove P p d)) :
    totalCost P ≤ totalCost (propagateMove P p d) := by
  have hdiff := totalCost_diff_propagateMove hp d
  have hSpos : (1 : ℝ) ≤ (S.card : ℝ) := by
    have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨d, hd⟩
    exact_mod_cast this
  have hterm1 : (0 : ℝ) ≤ 1 - (1 : ℝ) / (S.card : ℝ) := by
    have hle1 : (1 : ℝ) / (S.card : ℝ) ≤ 1 := div_le_one_of_le₀ hSpos (by linarith)
    linarith
  have hterm2 :
      (0 : ℝ) ≤ ∑ q ∈ (possDom P).erase p,
        ((1 : ℝ) / ((possSet (propagateMove P p d) q).card : ℝ) -
          (1 : ℝ) / ((possSet P q).card : ℝ)) := by
    apply Finset.sum_nonneg
    intro q hq
    have hqDom' : q ∈ possDom (propagateMove P p d) := by
      rwa [possDom_propagateMove]
    have hpos' : (0 : ℝ) < ((possSet (propagateMove P p d) q).card : ℝ) :=
      Nat.cast_pos.mpr (hnd' q hqDom')
    have hsub : (possSet (propagateMove P p d) q).card ≤ (possSet P q).card :=
      Finset.card_le_card (possSet_propagateMove_subset P p d (Finset.ne_of_mem_erase hq))
    have hsubR :
        ((possSet (propagateMove P p d) q).card : ℝ) ≤ ((possSet P q).card : ℝ) := by
      exact_mod_cast hsub
    have hle := one_div_le_one_div_of_le hpos' hsubR
    linarith
  linarith

/-- Strict cost increase on branching moves: whenever a consistent move fills a cell with at least
`2` candidates (`2 ≤ S.card`), `totalCost` increases by at least `1 / 2`. -/
theorem totalCost_lt_propagateMove_of_branch {P : Possibilities} {p : Cell} {S : Finset Digit}
    (hp : P p = some S) (hbranch : 2 ≤ S.card) {d : Digit}
    (hnd' : NoDeadEnd (propagateMove P p d)) :
    totalCost P + (1 / 2 : ℝ) ≤ totalCost (propagateMove P p d) := by
  have hdiff := totalCost_diff_propagateMove hp d
  have hSge2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hbranch
  have hterm1 : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (S.card : ℝ) := by
    have hle : (1 : ℝ) / (S.card : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hSge2
    linarith
  have hterm2 :
      (0 : ℝ) ≤ ∑ q ∈ (possDom P).erase p,
        ((1 : ℝ) / ((possSet (propagateMove P p d) q).card : ℝ) -
          (1 : ℝ) / ((possSet P q).card : ℝ)) := by
    apply Finset.sum_nonneg
    intro q hq
    have hqDom' : q ∈ possDom (propagateMove P p d) := by rwa [possDom_propagateMove]
    have hpos' : (0 : ℝ) < ((possSet (propagateMove P p d) q).card : ℝ) :=
      Nat.cast_pos.mpr (hnd' q hqDom')
    have hsub :
        ((possSet (propagateMove P p d) q).card : ℝ) ≤ ((possSet P q).card : ℝ) := by
      exact_mod_cast
        Finset.card_le_card (possSet_propagateMove_subset P p d (Finset.ne_of_mem_erase hq))
    have hle := one_div_le_one_div_of_le hpos' hsub
    linarith
  linarith

/-- Strict cost increase on peer elimination: whenever placing `d ∈ S` at `p` eliminates `d` from
at least one affected empty peer's candidate set (while staying dead-end-free), `totalCost`
strictly increases. -/
theorem totalCost_lt_propagateMove_of_peer_elim {P : Possibilities} {p : Cell} {S : Finset Digit}
    (hp : P p = some S) {d : Digit} (hd : d ∈ S) (hnd' : NoDeadEnd (propagateMove P p d))
    {q₀ : Cell} {T₀ : Finset Digit} (hpeer : q₀ ∈ getAffectedCells p) (hq₀ : P q₀ = some T₀)
    (hdT : d ∈ T₀) :
    totalCost P < totalCost (propagateMove P p d) := by
  have hdiff := totalCost_diff_propagateMove hp d
  have hSpos : (1 : ℝ) ≤ (S.card : ℝ) := by
    have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨d, hd⟩
    exact_mod_cast this
  have hterm1 : (0 : ℝ) ≤ 1 - (1 : ℝ) / (S.card : ℝ) := by
    have hle1 : (1 : ℝ) / (S.card : ℝ) ≤ 1 := div_le_one_of_le₀ hSpos (by linarith)
    linarith
  have hq0_ne : q₀ ≠ p := by
    intro h
    rw [h] at hpeer
    exact not_mem_getAffectedCells_self p hpeer
  have hq0_mem : q₀ ∈ (possDom P).erase p := by
    rw [Finset.mem_erase, mem_possDom_iff, hq₀]
    exact ⟨hq0_ne, rfl⟩
  have hnonneg : ∀ q ∈ (possDom P).erase p,
      (0 : ℝ) ≤ (1 : ℝ) / ((possSet (propagateMove P p d) q).card : ℝ) -
        (1 : ℝ) / ((possSet P q).card : ℝ) := by
    intro q hq
    have hqDom' : q ∈ possDom (propagateMove P p d) := by rwa [possDom_propagateMove]
    have hpos' : (0 : ℝ) < ((possSet (propagateMove P p d) q).card : ℝ) :=
      Nat.cast_pos.mpr (hnd' q hqDom')
    have hsub :
        ((possSet (propagateMove P p d) q).card : ℝ) ≤ ((possSet P q).card : ℝ) := by
      exact_mod_cast
        Finset.card_le_card (possSet_propagateMove_subset P p d (Finset.ne_of_mem_erase hq))
    have hle := one_div_le_one_div_of_le hpos' hsub
    linarith
  have hstrict0 :
      (0 : ℝ) < (1 : ℝ) / ((possSet (propagateMove P p d) q₀).card : ℝ) -
        (1 : ℝ) / ((possSet P q₀).card : ℝ) := by
    have hq0Dom' : q₀ ∈ possDom (propagateMove P p d) := by rwa [possDom_propagateMove]
    have hpos' : (0 : ℝ) < ((possSet (propagateMove P p d) q₀).card : ℝ) :=
      Nat.cast_pos.mpr (hnd' q₀ hq0Dom')
    have hsome' : propagateMove P p d q₀ = some (T₀.erase d) := by
      rw [propagateMove_apply_peer P hpeer d, hq₀]
      rfl
    have hltNat : (possSet (propagateMove P p d) q₀).card < (possSet P q₀).card := by
      rw [possSet_eq_of_some hsome', possSet_eq_of_some hq₀]
      exact Finset.card_erase_lt_of_mem hdT
    have hltR :
        ((possSet (propagateMove P p d) q₀).card : ℝ) < ((possSet P q₀).card : ℝ) := by
      exact_mod_cast hltNat
    have hlt := one_div_lt_one_div_of_lt hpos' hltR
    linarith
  have hsum_pos :
      (0 : ℝ) < ∑ q ∈ (possDom P).erase p,
        ((1 : ℝ) / ((possSet (propagateMove P p d) q).card : ℝ) -
          (1 : ℝ) / ((possSet P q).card : ℝ)) := by
    have hsplit := Finset.add_sum_erase ((possDom P).erase p)
      (fun q ↦ (1 : ℝ) / ((possSet (propagateMove P p d) q).card : ℝ) -
        (1 : ℝ) / ((possSet P q).card : ℝ)) hq0_mem
    have hrest :
        (0 : ℝ) ≤ ∑ q ∈ ((possDom P).erase p).erase q₀,
          ((1 : ℝ) / ((possSet (propagateMove P p d) q).card : ℝ) -
            (1 : ℝ) / ((possSet P q).card : ℝ)) :=
      Finset.sum_nonneg (fun q hq ↦ hnonneg q (Finset.mem_of_mem_erase hq))
    linarith
  linarith

/-- Speedup ratio $R = T_{\mathrm{backtrack}} / T_{\mathrm{heuristic}}$ of Section 4.1
(`main.tex:457`). -/
noncomputable def speedupRatio (tBacktrack tHeuristic : ℝ) : ℝ :=
  tBacktrack / tHeuristic

/-- For positive heuristic runtime, `speedupRatio tBacktrack tHeuristic > 1` holds iff the
heuristic solver is strictly faster than backtracking. -/
theorem one_lt_speedupRatio_iff {tBacktrack tHeuristic : ℝ} (hpos : 0 < tHeuristic) :
    1 < speedupRatio tBacktrack tHeuristic ↔ tHeuristic < tBacktrack := by
  unfold speedupRatio
  rw [one_lt_div hpos]

/-- Explicit 9-clue valid partial $9 \times 9$ grid witnessing immediate dead-end pruning:
row `8` columns `0..7` contain digits `0..7` and cell `(0, 8)` contains digit `8`, leaving
`(8, 8)` with zero valid candidates while `(0, 0)` still admits valid moves. -/
def deadEndGrid : PartialGrid :=
  fun r c ↦
    if r = 8 ∧ c ≠ 8 then some c
    else if r = 0 ∧ c = 8 then some 8
    else none

/-- `deadEndGrid` is a valid partial $9 \times 9$ Sudoku grid. -/
theorem isValidPartial_deadEndGrid : IsValidPartial deadEndGrid := by
  rw [isValidPartial_iff]
  intro p q hpeer d hp hq
  unfold deadEndGrid at hp hq
  split at hp
  · rename_i hp8
    have hd1 : p.2 = d := Option.some.inj hp
    split at hq
    · rename_i hq8
      have hd2 : q.2 = d := Option.some.inj hq
      have hEq : q = p := Prod.ext (hq8.1.trans hp8.1.symm) (hd2.trans hd1.symm)
      exact ((isPeer_iff p q).mp ((mem_getAffectedCells_iff p q).mp hpeer)).1 hEq
    · split at hq
      · have hd2 : (8 : Digit) = d := Option.some.inj hq
        exact hp8.2 (hd1.trans hd2.symm)
      · simp at hq
  · split at hp
    · rename_i hp08
      have hd1 : (8 : Digit) = d := Option.some.inj hp
      split at hq
      · rename_i hq8
        have hd2 : q.2 = d := Option.some.inj hq
        exact hq8.2 (hd2.trans hd1.symm)
      · split at hq
        · rename_i hq08
          have hEq : q = p := Prod.ext (hq08.1.trans hp08.1.symm) (hq08.2.trans hp08.2.symm)
          exact ((isPeer_iff p q).mp ((mem_getAffectedCells_iff p q).mp hpeer)).1 hEq
        · simp at hq
    · simp at hp

/-- Strict step-count separation on a valid partial grid (dead-end pruning): on `deadEndGrid`,
MRV + forward checking terminates in `1` call for every sound value-ordering policy (including
canonical and LCV order), whereas deterministic backtracking `Solve` branches at `(0, 0)` and
executes at least `2` calls. -/
theorem exists_valid_grid_heuristicsSteps_lt_solveSteps (order : ValueOrder)
    (hsound : IsSoundValueOrder order) :
    ∃ G : PartialGrid, IsValidPartial G ∧
      solveWithHeuristicsSteps order G = 1 ∧
      solveWithHeuristicsSteps order G < solveSteps G := by
  have hinv := (possibilitiesInvariant_iff _ _).mp (initializePossibilities_invariant deadEndGrid)
  have hp88_none : deadEndGrid 8 8 = none := by simp [deadEndGrid]
  have hp00_none : deadEndGrid 0 0 = none := by simp [deadEndGrid]
  have hp88_empty : initializePossibilities deadEndGrid (8, 8) = some ∅ := by
    have hsome : (initializePossibilities deadEndGrid (8, 8)).isSome :=
      (hinv.1 (8, 8)).mpr hp88_none
    cases hP : initializePossibilities deadEndGrid (8, 8) with
    | none => simp [hP] at hsome
    | some S =>
      have hS : S = ∅ := by
        ext d
        simp only [Finset.notMem_empty, iff_false]
        intro hd
        have hval := (hinv.2 (8, 8) S hP d).mp hd
        have hpeers := (isValidMove_eq_true_of_empty_iff deadEndGrid 8 8 d hp88_none).mp hval
        by_cases hd8 : d = 8
        · subst hd8
          have hpeer : (0, 8) ∈ getAffectedCells (8, 8) := by
            rw [mem_getAffectedCells_iff, isPeer_iff]
            exact ⟨by decide, Or.inr (Or.inl rfl)⟩
          exact hpeers (0, 8) hpeer (by simp [deadEndGrid])
        · have hpeer : (8, d) ∈ getAffectedCells (8, 8) := by
            rw [mem_getAffectedCells_iff, isPeer_iff]
            exact ⟨by simp [hd8], Or.inl rfl⟩
          exact hpeers (8, d) hpeer (by simp [deadEndGrid, hd8])
      rw [hS]
  have hheur : solveWithHeuristicsSteps order deadEndGrid = 1 := by
    rw [solveWithHeuristicsSteps_eq]
    exact heuristicsSteps_eq_one_of_deadEnd order hsound deadEndGrid hp88_empty
  have hunsolv : ¬ ∃ M : CompleteGrid, IsSolutionOf deadEndGrid M := by
    rintro ⟨M, hM⟩
    have hval := isValidMove_of_isSolutionOf hM (p := (8, 8)) hp88_none
    have hmem : M 8 8 ∈ (∅ : Finset Digit) := (hinv.2 (8, 8) ∅ hp88_empty (M 8 8)).mpr hval
    cases hmem
  have hfind00 : findEmpty deadEndGrid = some (0, 0) := by
    rw [findEmpty_eq_some_iff]
    refine ⟨hp00_none, ?_⟩
    intro q hlt
    rw [cellIndex_zero] at hlt
    omega
  have hval1 : isValidMove deadEndGrid 0 0 1 = true := by
    rw [isValidMove_eq_true_of_empty_iff deadEndGrid 0 0 1 hp00_none]
    intro q hpeer hGq
    unfold deadEndGrid at hGq
    split at hGq
    · rename_i hq8
      have hq2 : q.2 = 1 := Option.some.inj hGq
      have hqEq : q = (8, 1) := Prod.ext hq8.1 hq2
      subst hqEq
      rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff] at hpeer
      rcases hpeer with ⟨_, hr | hc | ⟨hbr, _⟩⟩
      · simp at hr
      · simp at hc
      · simp at hbr
    · split at hGq
      · have h81 : (8 : Digit) = 1 := Option.some.inj hGq
        exact absurd h81 (by decide)
      · simp at hGq
  have hbt : 2 ≤ solveSteps deadEndGrid :=
    two_le_solveSteps_of_unsolvable_valid_move isValidPartial_deadEndGrid hunsolv hfind00 hval1
  exact ⟨deadEndGrid, isValidPartial_deadEndGrid, hheur, by omega⟩

/-- Relabeled canonical $9 \times 9$ Sudoku matrix obtained by swapping digits `0` and `1` in
`canonicalSudoku` (so `(0, 0) ↦ 1`, `(0, 1) ↦ 0`, and `(3, 0) ↦ 0`). -/
def swappedCanonicalSudoku : CompleteGrid :=
  fun r c ↦ Equiv.swap (0 : Digit) 1 (canonicalSudoku r c)

lemma isSudokuMatrixFinSq_swappedCanonicalSudoku :
    Matrix.IsSudokuMatrixFinSq (n := 3) swappedCanonicalSudoku := by
  rw [Matrix.isSudokuMatrixFinSq_iff]
  have hM := isSudokuMatrixFinSq_canonicalSudoku
  refine ⟨fun r ↦ (Equiv.swap (0 : Digit) 1).injective.comp (hM.row_injective r),
    fun c ↦ (Equiv.swap (0 : Digit) 1).injective.comp (hM.col_injective c),
    fun k l ↦ (Equiv.swap (0 : Digit) 1).injective.comp (hM.subblock_injective k l)⟩

private lemma swappedCanonicalSudoku_00 : swappedCanonicalSudoku 0 0 = 1 := by
  unfold swappedCanonicalSudoku
  rw [canonicalSudoku_00]
  decide

private lemma swappedCanonicalSudoku_01 : swappedCanonicalSudoku 0 1 = 0 := by
  unfold swappedCanonicalSudoku
  rw [canonicalSudoku_01]
  decide

private lemma swappedCanonicalSudoku_30 : swappedCanonicalSudoku 3 0 = 0 := by
  unfold swappedCanonicalSudoku
  rw [canonicalSudoku_30]
  decide

/-- Explicit solvable 78-clue valid partial $9 \times 9$ Sudoku grid (`swappedCanonicalSudoku`
with only `(0, 0)`, `(0, 1)`, and `(3, 0)` blanked) on which deterministic backtracking guesses
`0` at `(0, 0)` and backtracks, while MRV + forward checking resolves all three cells without
backtracking. -/
def solvableBranchGrid : PartialGrid :=
  clearCells (ofComplete swappedCanonicalSudoku) [(0, 0), (0, 1), (3, 0)]

private lemma solvableBranchGrid_emptyCells :
    emptyCells solvableBranchGrid = {(0, 0), (0, 1), (3, 0)} := by
  ext p
  rw [mem_emptyCells_iff]
  simp only [solvableBranchGrid, clearCells_apply, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false]
  by_cases hp : p = (0, 0) ∨ p = (0, 1) ∨ p = (3, 0)
  · simp [hp]
  · simp [hp, ofComplete_apply]

private lemma solvableBranchGrid_isSolution :
    IsSolutionOf solvableBranchGrid swappedCanonicalSudoku :=
  (isSolutionOf_iff _ _).mpr
    ⟨isSudokuMatrixFinSq_swappedCanonicalSudoku,
      extends_clearCells (ofComplete swappedCanonicalSudoku) [(0, 0), (0, 1), (3, 0)]⟩

private lemma solvableBranchGrid_unique {N : CompleteGrid}
    (hN : IsSolutionOf solvableBranchGrid N) : N = swappedCanonicalSudoku := by
  let M := swappedCanonicalSudoku
  let blanks : List Cell := [(0, 0), (0, 1), (3, 0)]
  have hMvalid := isSudokuMatrixFinSq_swappedCanonicalSudoku
  have hNvalid : Matrix.IsSudokuMatrixFinSq (n := 3) N := ((isSolutionOf_iff _ N).mp hN).1
  have hNext : Extends solvableBranchGrid (ofComplete N) := ((isSolutionOf_iff _ N).mp hN).2
  have hAgree : ∀ r c, (r, c) ∉ blanks → N r c = M r c := by
    intro r c hnot
    have hGrc : solvableBranchGrid r c = some (M r c) := by
      simp [solvableBranchGrid, clearCells_apply, blanks, hnot, ofComplete_apply, M]
    have hNrc := ((extends_iff _ _).mp hNext) r c (M r c) hGrc
    rw [ofComplete_apply] at hNrc
    exact Option.some.inj hNrc
  have hN01 : N 0 1 = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp (hNvalid.col_injective 1)) 0
    have hr0 : r ≠ 0 := fun h ↦ hne (h ▸ hr)
    have hnot : (r, (1 : Fin (3 ^ 2))) ∉ blanks := by
      intro hm
      simp only [blanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hr0 h1
      · exact hr0 h1
      · exact absurd h2 (by decide)
    have hMr1 : M r 1 = 0 := (hAgree r 1 hnot).symm.trans hr
    have hrEq : r = 0 := hMvalid.col_injective 1 (hMr1.trans swappedCanonicalSudoku_01.symm)
    exact hr0 hrEq
  have hN30 : N 3 0 = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp (hNvalid.row_injective 3)) 0
    have hc0 : c ≠ 0 := fun h ↦ hne (h ▸ hc)
    have hnot : ((3 : Fin (3 ^ 2)), c) ∉ blanks := by
      intro hm
      simp only [blanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact hc0 h2
    have hM3c : M 3 c = 0 := (hAgree 3 c hnot).symm.trans hc
    have hcEq : c = 0 := hMvalid.row_injective 3 (hM3c.trans swappedCanonicalSudoku_30.symm)
    exact hc0 hcEq
  have hN00 : N 0 0 = 1 := by
    by_contra hne
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp (hNvalid.row_injective 0)) 1
    have hc0 : c ≠ 0 := fun h ↦ hne (h ▸ hc)
    have hc1 : c ≠ 1 := by
      intro h
      rw [h, hN01] at hc
      exact absurd hc (by decide)
    have hnot : ((0 : Fin (3 ^ 2)), c) ∉ blanks := by
      intro hm
      simp only [blanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hc0 h2
      · exact hc1 h2
      · exact absurd h1 (by decide)
    have hM0c : M 0 c = 1 := (hAgree 0 c hnot).symm.trans hc
    have hcEq : c = 0 := hMvalid.row_injective 0 (hM0c.trans swappedCanonicalSudoku_00.symm)
    exact hc0 hcEq
  ext r c
  by_cases hmem : (r, c) ∈ blanks
  · simp only [blanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Fin.val (hN00.trans swappedCanonicalSudoku_00.symm)
    · exact congrArg Fin.val (hN01.trans swappedCanonicalSudoku_01.symm)
    · exact congrArg Fin.val (hN30.trans swappedCanonicalSudoku_30.symm)
  · exact congrArg Fin.val (hAgree r c hmem)

private lemma solvableBranchGrid_isValidMove_00_0 :
    isValidMove solvableBranchGrid 0 0 0 = true := by
  have hMvalid := isSudokuMatrixFinSq_swappedCanonicalSudoku
  have hP00_none : solvableBranchGrid 0 0 = none := by
    simp [solvableBranchGrid, clearCells_apply]
  rw [isValidMove_eq_true_of_empty_iff solvableBranchGrid 0 0 0 hP00_none]
  intro q hpeer hGq
  simp only [solvableBranchGrid, clearCells_apply] at hGq
  split at hGq
  · simp at hGq
  · rename_i hnot
    rw [ofComplete_apply] at hGq
    have hMq0 : swappedCanonicalSudoku q.1 q.2 = 0 := Option.some.inj hGq
    rw [mem_getAffectedCells_iff, isPeer_iff] at hpeer
    rcases hpeer with ⟨_, hr | hc | hsb⟩
    · dsimp only at hr
      rw [hr] at hMq0
      have hq2 : q.2 = 1 := hMvalid.row_injective 0 (hMq0.trans swappedCanonicalSudoku_01.symm)
      have hqEq : q = (0, 1) := Prod.ext hr hq2
      exact hnot (by simp [hqEq])
    · dsimp only at hc
      rw [hc] at hMq0
      have hq1 : q.1 = 3 := hMvalid.col_injective 0 (hMq0.trans swappedCanonicalSudoku_30.symm)
      have hqEq : q = (3, 0) := Prod.ext hq1 hc
      exact hnot (by simp [hqEq])
    · rw [sameBox_iff] at hsb
      have hq1_lt : q.1.val < 3 := by
        have h1 := hsb.1
        change 0 = q.1.val / 3 at h1
        omega
      have hq2_lt : q.2.val < 3 := by
        have h2 := hsb.2
        change 0 = q.2.val / 3 at h2
        omega
      have hq01_eq : q = (0, 1) := by
        have hsub := hMvalid.subblock_injective 0 0
        let p1 : Fin 3 × Fin 3 := (⟨q.1.val, hq1_lt⟩, ⟨q.2.val, hq2_lt⟩)
        let p2 : Fin 3 × Fin 3 := (0, 1)
        have h1 : Matrix.sudokuBlockEquiv 3 (0, p1.1) = q.1 := by
          ext; simp only [Matrix.sudokuBlockEquiv_apply_val, p1]; omega
        have h2 : Matrix.sudokuBlockEquiv 3 (0, p1.2) = q.2 := by
          ext; simp only [Matrix.sudokuBlockEquiv_apply_val, p1]; omega
        have h3 : Matrix.sudokuBlockEquiv 3 (0, p2.1) = 0 := by decide
        have h4 : Matrix.sudokuBlockEquiv 3 (0, p2.2) = 1 := by decide
        have hpEq : p1 = p2 := hsub (by
          dsimp only
          rw [h1, h2, h3, h4]
          exact hMq0.trans swappedCanonicalSudoku_01.symm)
        have hq1v := congrArg (fun x : Fin 3 × Fin 3 ↦ x.1.val) hpEq
        have hq2v := congrArg (fun x : Fin 3 × Fin 3 ↦ x.2.val) hpEq
        simp only [p1, p2] at hq1v hq2v
        ext
        · exact hq1v
        · exact hq2v
      exact hnot (by simp [hq01_eq])

private lemma solvableBranchGrid_poss :
    initializePossibilities solvableBranchGrid (0, 1) = some {0} ∧
      initializePossibilities solvableBranchGrid (3, 0) = some {0} ∧
      initializePossibilities solvableBranchGrid (0, 0) = some {0, 1} := by
  let M := swappedCanonicalSudoku
  let G := solvableBranchGrid
  let blanks : List Cell := [(0, 0), (0, 1), (3, 0)]
  have hMvalid := isSudokuMatrixFinSq_swappedCanonicalSudoku
  have hSol := solvableBranchGrid_isSolution
  have hinv := (possibilitiesInvariant_iff _ _).mp (initializePossibilities_invariant G)
  have hP00_none : G 0 0 = none := by simp [G, solvableBranchGrid, clearCells_apply]
  have hP01_none : G 0 1 = none := by simp [G, solvableBranchGrid, clearCells_apply]
  have hP30_none : G 3 0 = none := by simp [G, solvableBranchGrid, clearCells_apply]
  refine ⟨?_, ?_, ?_⟩
  · have hs : (initializePossibilities G (0, 1)).isSome := (hinv.1 (0, 1)).mpr hP01_none
    cases h : initializePossibilities G (0, 1) with
    | none => simp [h] at hs
    | some S =>
      have hSeq : S = {0} := by
        ext d
        rw [hinv.2 (0, 1) S h d, Finset.mem_singleton]
        constructor
        · intro hval
          by_contra hd0
          obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp (hMvalid.col_injective 1)) d
          have hr0 : r ≠ 0 := by
            intro hr0
            rw [hr0] at hr
            exact hd0 (swappedCanonicalSudoku_01.symm.trans hr).symm
          have hnot : (r, (1 : Fin (3 ^ 2))) ∉ blanks := by
            intro hm
            simp only [blanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
            rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hr0 h1
            · exact hr0 h1
            · exact absurd h2 (by decide)
          have hpeer : (r, (1 : Fin (3 ^ 2))) ∈ getAffectedCells (0, 1) := by
            rw [mem_getAffectedCells_iff, isPeer_iff]
            exact ⟨by simp [hr0], Or.inr (Or.inl rfl)⟩
          have hGr1 : G r 1 = some d := by
            have h1 : G r 1 = some (M r 1) := by
              simp [G, solvableBranchGrid, clearCells_apply, blanks, hnot, ofComplete_apply, M]
            exact h1.trans (congrArg some hr)
          exact (isValidMove_eq_true_of_empty_iff G 0 1 d hP01_none).mp hval (r, 1) hpeer hGr1
        · rintro rfl
          have h1 := isValidMove_of_isSolutionOf hSol (p := (0, 1)) hP01_none
          rwa [swappedCanonicalSudoku_01] at h1
      rw [hSeq]
  · have hs : (initializePossibilities G (3, 0)).isSome := (hinv.1 (3, 0)).mpr hP30_none
    cases h : initializePossibilities G (3, 0) with
    | none => simp [h] at hs
    | some S =>
      have hSeq : S = {0} := by
        ext d
        rw [hinv.2 (3, 0) S h d, Finset.mem_singleton]
        constructor
        · intro hval
          by_contra hd0
          obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp (hMvalid.row_injective 3)) d
          have hc0 : c ≠ 0 := by
            intro hc0
            rw [hc0] at hc
            exact hd0 (swappedCanonicalSudoku_30.symm.trans hc).symm
          have hnot : ((3 : Fin (3 ^ 2)), c) ∉ blanks := by
            intro hm
            simp only [blanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
            rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 (by decide)
            · exact absurd h1 (by decide)
            · exact hc0 h2
          have hpeer : ((3 : Fin (3 ^ 2)), c) ∈ getAffectedCells (3, 0) := by
            rw [mem_getAffectedCells_iff, isPeer_iff]
            exact ⟨by simp [hc0], Or.inl rfl⟩
          have hG3c : G 3 c = some d := by
            have h1 : G 3 c = some (M 3 c) := by
              simp [G, solvableBranchGrid, clearCells_apply, blanks, hnot, ofComplete_apply, M]
            exact h1.trans (congrArg some hc)
          exact (isValidMove_eq_true_of_empty_iff G 3 0 d hP30_none).mp hval (3, c) hpeer hG3c
        · rintro rfl
          have h1 := isValidMove_of_isSolutionOf hSol (p := (3, 0)) hP30_none
          rwa [swappedCanonicalSudoku_30] at h1
      rw [hSeq]
  · have hs : (initializePossibilities G (0, 0)).isSome := (hinv.1 (0, 0)).mpr hP00_none
    cases h : initializePossibilities G (0, 0) with
    | none => simp [h] at hs
    | some S =>
      have hSeq : S = {0, 1} := by
        ext d
        rw [hinv.2 (0, 0) S h d, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hval
          by_contra hd01
          push Not at hd01
          obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp (hMvalid.row_injective 0)) d
          have hc0 : c ≠ 0 := by
            intro hc0
            rw [hc0] at hc
            exact hd01.2 (swappedCanonicalSudoku_00.symm.trans hc).symm
          have hc1 : c ≠ 1 := by
            intro hc1
            rw [hc1] at hc
            exact hd01.1 (swappedCanonicalSudoku_01.symm.trans hc).symm
          have hnot : ((0 : Fin (3 ^ 2)), c) ∉ blanks := by
            intro hm
            simp only [blanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
            rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hc0 h2
            · exact hc1 h2
            · exact absurd h1 (by decide)
          have hpeer : ((0 : Fin (3 ^ 2)), c) ∈ getAffectedCells (0, 0) := by
            rw [mem_getAffectedCells_iff, isPeer_iff]
            exact ⟨by simp [hc0], Or.inl rfl⟩
          have hG0c : G 0 c = some d := by
            have h1 : G 0 c = some (M 0 c) := by
              simp [G, solvableBranchGrid, clearCells_apply, blanks, hnot, ofComplete_apply, M]
            exact h1.trans (congrArg some hc)
          exact (isValidMove_eq_true_of_empty_iff G 0 0 d hP00_none).mp hval (0, c) hpeer hG0c
        · rintro (rfl | rfl)
          · exact solvableBranchGrid_isValidMove_00_0
          · have h1 := isValidMove_of_isSolutionOf hSol (p := (0, 0)) hP00_none
            rwa [swappedCanonicalSudoku_00] at h1
      rw [hSeq]

/-- Concrete separation on `solvableBranchGrid`: both `Solve` and `SolveSudokuWithHeuristics`
find `swappedCanonicalSudoku`, yet for every sound, complete, duplicate-free value ordering
`order`, `solveWithHeuristicsSteps order solvableBranchGrid = 4 < 5 ≤ solveSteps`. -/
theorem solvableBranchGrid_separation (order : ValueOrder)
    (hsound : IsSoundValueOrder order) (hcomp : IsCompleteValueOrder order)
    (hnodup : IsNodupValueOrder order) :
    IsValidPartial solvableBranchGrid ∧
      IsSolutionOf solvableBranchGrid swappedCanonicalSudoku ∧
      solve solvableBranchGrid = some swappedCanonicalSudoku ∧
      solveSudokuWithHeuristics order solvableBranchGrid = some swappedCanonicalSudoku ∧
      solveWithHeuristicsSteps order solvableBranchGrid < solveSteps solvableBranchGrid := by
  let M := swappedCanonicalSudoku
  let G := solvableBranchGrid
  have hSol : IsSolutionOf G M := solvableBranchGrid_isSolution
  have hValid : IsValidPartial G := isValidPartial_of_isSolutionOf hSol
  have hinv := initializePossibilities_invariant G
  have hP00_none : G 0 0 = none := by simp [G, solvableBranchGrid, clearCells_apply]
  have hP01_none : G 0 1 = none := by simp [G, solvableBranchGrid, clearCells_apply]
  have hP30_none : G 3 0 = none := by simp [G, solvableBranchGrid, clearCells_apply]
  have hdomG : emptyCells G = {(0, 0), (0, 1), (3, 0)} := solvableBranchGrid_emptyCells
  have hdomCard : (emptyCells G).card = 3 := by rw [hdomG]; decide
  obtain ⟨Mbt, hMbt_eq, hMbt_sol⟩ := solve_complete hValid ⟨M, hSol⟩
  have hMbt_M : Mbt = M := solvableBranchGrid_unique hMbt_sol
  subst hMbt_M
  obtain ⟨Mh, hMh_eq, hMh_sol⟩ := solveSudokuWithHeuristics_complete order hcomp hValid ⟨M, hSol⟩
  have hMh_M : Mh = M := solvableBranchGrid_unique hMh_sol
  subst hMh_M
  have hfind00 : findEmpty G = some (0, 0) := by
    rw [findEmpty_eq_some_iff]
    refine ⟨hP00_none, ?_⟩
    intro q hlt
    rw [cellIndex_zero] at hlt
    omega
  have hval00_0 : isValidMove G 0 0 0 = true := solvableBranchGrid_isValidMove_00_0
  have hfail00_0 : solve (setCell G (0, 0) (some 0)) = none := by
    cases hres : solve (setCell G (0, 0) (some 0)) with
    | none => rfl
    | some N =>
      have hval' : IsValidPartial (setCell G (0, 0) (some 0)) :=
        (isValidPartial_setCell_some_iff hValid hP00_none 0).mpr hval00_0
      have hN' := (isSolutionOf_iff _ _).mp (solve_sound hval' hres)
      have hNG : IsSolutionOf G N := (isSolutionOf_iff G N).mpr
        ⟨hN'.1, extends_trans (extends_setCell_of_empty hP00_none 0) hN'.2⟩
      have hNM : N = M := solvableBranchGrid_unique hNG
      subst hNM
      have hM00 := ((extends_iff _ _).mp hN'.2) 0 0 0 (setCell_apply_self_mk G 0 0 (some 0))
      rw [ofComplete_apply] at hM00
      have h10 : (1 : Digit) = 0 := swappedCanonicalSudoku_00.symm.trans (Option.some.inj hM00)
      exact absurd h10 (by decide)
  have hbtSteps : 5 ≤ solveSteps G := by
    have := card_emptyCells_add_two_le_solveSteps_of_failed_zero hValid ⟨M, hSol⟩ hfind00
      hval00_0 hfail00_0
    omega
  obtain ⟨hP01, hP30, hP00⟩ := solvableBranchGrid_poss
  let P := initializePossibilities G
  change P (0, 1) = some {0} at hP01
  change P (3, 0) = some {0} at hP30
  change P (0, 0) = some {0, 1} at hP00
  have hheurSteps : solveWithHeuristicsSteps order G = 4 := by
    rw [solveWithHeuristicsSteps_eq]
    cases hfind : findMostConstrainedCell P with
    | none =>
      have hempty := (findMostConstrainedCell_eq_none_iff P).mp hfind
      have hmem : (0, 1) ∈ possDom P := by rw [mem_possDom_iff, hP01]; rfl
      rw [hempty] at hmem
      cases hmem
    | some pS =>
      rcases pS with ⟨p, S⟩
      rw [heuristicsSteps_eq_of_some order G P hfind]
      have hspec := findMostConstrainedCell_spec hfind
      have hScard_le : S.card ≤ 1 := by
        have := hspec.2 (0, 1) {0} hP01
        simpa using this
      have hpDom : p ∈ emptyCells G := by
        rw [← possDom_eq_emptyCells_of_invariant hinv, mem_possDom_iff]
        have hPp : initializePossibilities G p = some S := hspec.1
        simp [hPp]
      rw [hdomG] at hpDom
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpDom
      have hp00_ne : p ≠ (0, 0) := by
        intro hp00
        subst hp00
        have hEq : some S = some ({0, 1} : Finset Digit) := hspec.1.symm.trans hP00
        have hS1 := Option.some.inj hEq
        have h2 : ({(0 : Digit), 1} : Finset Digit).card = 2 := by decide
        rw [hS1, h2] at hScard_le
        omega
      have hpCases : p = (0, 1) ∨ p = (3, 0) := by
        rcases hpDom with h1 | h2 | h3
        · exact absurd h1 hp00_ne
        · exact Or.inl h2
        · exact Or.inr h3
      have hS0 : S = {0} := by
        rcases hpCases with rfl | rfl
        · exact Option.some.inj (hspec.1.symm.trans hP01)
        · exact Option.some.inj (hspec.1.symm.trans hP30)
      have hpEmpty : G p.1 p.2 = none := by
        rcases hpCases with rfl | rfl <;> assumption
      have hpSome : (P p).isSome := by simp [hspec.1]
      have hval0 : isValidMove G p.1 p.2 0 = true :=
        ((possibilitiesInvariant_iff G P).mp hinv).2 p S hspec.1 0 |>.mp (by rw [hS0]; simp)
      have hordList : order G P p S = [0] := by
        rw [hS0]
        exact valueOrder_singleton order hsound hcomp hnodup G P p 0
      rw [hordList, tryDigitsSteps_cons]
      simp only [hval0, ↓reduceIte]
      have hMp0 : M p.1 p.2 = 0 := by
        rcases hpCases with rfl | rfl
        · exact swappedCanonicalSudoku_01
        · exact swappedCanonicalSudoku_30
      have hvalid' : IsValidPartial (setCell G p (some 0)) :=
        (isValidPartial_setCell_some_iff hValid hpEmpty 0).mpr hval0
      have hinv' : PossibilitiesInvariant (setCell G p (some 0)) (propagateMove P p 0) :=
        propagateMove_invariant hinv hpSome 0
      have hM' : IsSolutionOf (setCell G p (some 0)) M := by
        rw [← hMp0]
        exact isSolutionOf_setCell_some hSol p
      obtain ⟨M', hM'eq, _⟩ := heuristics_complete order hcomp hvalid' hinv' ⟨M, hM'⟩
      rw [hM'eq]
      dsimp only
      have hSng' : ∀ q T, propagateMove P p 0 q = some T → T.card = 1 := by
        intro q T hq
        have hqMem : q ∈ emptyCells G := by
          have hqDom' : q ∈ possDom (propagateMove P p 0) := by
            rw [mem_possDom_iff, hq]; rfl
          rw [possDom_propagateMove] at hqDom'
          rw [← possDom_eq_emptyCells_of_invariant hinv]
          exact Finset.mem_of_mem_erase hqDom'
        rw [hdomG] at hqMem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqMem
        rcases hqMem with rfl | rfl | rfl
        · have hpeer00 : ((0 : Fin (3 ^ 2)), (0 : Fin (3 ^ 2))) ∈ getAffectedCells p := by
            rcases hpCases with rfl | rfl
            · rw [mem_getAffectedCells_iff, isPeer_iff]; exact ⟨by decide, Or.inl rfl⟩
            · rw [mem_getAffectedCells_iff, isPeer_iff]; exact ⟨by decide, Or.inr (Or.inl rfl)⟩
          rw [propagateMove_apply_peer P hpeer00 0, hP00] at hq
          have hT : ({(0 : Digit), 1} : Finset Digit).erase 0 = T := Option.some.inj hq
          rw [← hT]
          decide
        · by_cases hqp : ((0 : Fin (3 ^ 2)), (1 : Fin (3 ^ 2))) = p
          · rw [hqp, propagateMove_apply_self] at hq; simp at hq
          · have hnotpeer : ((0 : Fin (3 ^ 2)), (1 : Fin (3 ^ 2))) ∉ getAffectedCells p := by
              rcases hpCases with rfl | rfl
              · exact absurd rfl hqp
              · rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff]
                rintro ⟨_, hr | hc | ⟨hbr, _⟩⟩
                · simp at hr
                · simp at hc
                · simp at hbr
            rw [propagateMove_apply_nonpeer P hqp hnotpeer 0, hP01] at hq
            have hT : ({(0 : Digit)} : Finset Digit) = T := Option.some.inj hq
            rw [← hT]
            simp
        · by_cases hqp : ((3 : Fin (3 ^ 2)), (0 : Fin (3 ^ 2))) = p
          · rw [hqp, propagateMove_apply_self] at hq; simp at hq
          · have hnotpeer : ((3 : Fin (3 ^ 2)), (0 : Fin (3 ^ 2))) ∉ getAffectedCells p := by
              rcases hpCases with rfl | rfl
              · rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff]
                rintro ⟨_, hr | hc | ⟨hbr, _⟩⟩
                · simp at hr
                · simp at hc
                · simp at hbr
              · exact absurd rfl hqp
            rw [propagateMove_apply_nonpeer P hqp hnotpeer 0, hP30] at hq
            have hT : ({(0 : Digit)} : Finset Digit) = T := Option.some.inj hq
            rw [← hT]
            simp
      have hrestSteps := heuristicsSteps_eq_card_add_one_of_all_nakedSingles order hsound hcomp
        hnodup hvalid' hinv' ⟨M, hM'⟩ hSng'
      have hcard' : (possDom (propagateMove P p 0)).card = 2 := by
        have h1 : (possDom (propagateMove P p 0)).card + 1 = (possDom P).card := by
          rw [possDom_propagateMove, Finset.card_erase_add_one ((mem_possDom_iff P p).mpr hpSome)]
        rw [possDom_eq_emptyCells_of_invariant hinv, hdomCard] at h1
        omega
      rw [hrestSteps, hcard']
  have hlt : solveWithHeuristicsSteps order G < solveSteps G := by omega
  exact ⟨hValid, hSol, hMbt_eq, hMh_eq, hlt⟩

/-- Strict step-count separation on a **solvable** valid partial $9 \times 9$ Sudoku grid: both
`Solve` and `SolveSudokuWithHeuristics` find the same valid Sudoku completion, yet for every
sound, complete, duplicate-free value ordering (including canonical and LCV order),
`solveWithHeuristicsSteps order G < solveSteps G`. -/
theorem exists_solvable_grid_heuristicsSteps_lt_solveSteps (order : ValueOrder)
    (hsound : IsSoundValueOrder order) (hcomp : IsCompleteValueOrder order)
    (hnodup : IsNodupValueOrder order) :
    ∃ (G : PartialGrid) (M : CompleteGrid),
      IsValidPartial G ∧
      IsSolutionOf G M ∧
      solve G = some M ∧
      solveSudokuWithHeuristics order G = some M ∧
      solveWithHeuristicsSteps order G < solveSteps G :=
  ⟨solvableBranchGrid, swappedCanonicalSudoku,
    solvableBranchGrid_separation order hsound hcomp hnodup⟩

/-- Unconditional non-degenerate joint-hypothesis witness simultaneously inhabiting all core
predicates (`IsValidPartial`, `PossibilitiesInvariant`, `NoDeadEnd`, `IsSolutionOf`,
`lcvValueOrder`) on `solvableBranchGrid`, evaluating the heuristic cost function exactly
($f(s) = 161/2 = 80.5 < 81 = f(s')$ after forward-checking `(0, 1) ← 0`), and witnessing
`solveWithHeuristicsSteps < solveSteps`. -/
theorem nonvacuity_joint_witness :
    ∃ (G : PartialGrid) (M : CompleteGrid) (P P' : Possibilities),
      IsValidPartial G ∧
      PossibilitiesInvariant G P ∧
      NoDeadEnd P ∧
      NoDeadEnd P' ∧
      IsSolutionOf G M ∧
      clueCount G = 78 ∧
      totalCost P = 161 / 2 ∧
      totalCost P' = 81 ∧
      totalCost P < totalCost P' ∧
      solveWithHeuristicsSteps lcvValueOrder G < solveSteps G := by
  let G := solvableBranchGrid
  let M := swappedCanonicalSudoku
  let P := initializePossibilities G
  let P' := propagateMove P (0, 1) 0
  have hSol : IsSolutionOf G M := solvableBranchGrid_isSolution
  have hValid : IsValidPartial G := isValidPartial_of_isSolutionOf hSol
  have hinv : PossibilitiesInvariant G P := initializePossibilities_invariant G
  obtain ⟨hP01, hP30, hP00⟩ := solvableBranchGrid_poss
  change P (0, 1) = some {0} at hP01
  change P (3, 0) = some {0} at hP30
  change P (0, 0) = some {0, 1} at hP00
  have hdomP : possDom P = {(0, 0), (0, 1), (3, 0)} := by
    rw [possDom_eq_emptyCells_of_invariant hinv]
    exact solvableBranchGrid_emptyCells
  have hclue : clueCount G = 78 := by
    have hsum := card_emptyCells_add_clueCount G
    have h3 : (emptyCells G).card = 3 := by rw [solvableBranchGrid_emptyCells]; decide
    omega
  have hndP : NoDeadEnd P := by
    intro q hq
    rw [hdomP] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · rw [possSet_eq_of_some hP00]; decide
    · rw [possSet_eq_of_some hP01]; decide
    · rw [possSet_eq_of_some hP30]; decide
  have hdomP' : possDom P' = {(0, 0), (3, 0)} := by
    rw [possDom_propagateMove, hdomP]
    decide
  have hpeer00 : ((0 : Fin (3 ^ 2)), (0 : Fin (3 ^ 2))) ∈ getAffectedCells (0, 1) := by
    rw [mem_getAffectedCells_iff, isPeer_iff]
    exact ⟨by decide, Or.inl rfl⟩
  have hP'00 : P' (0, 0) = some {1} := by
    change propagateMove P (0, 1) 0 (0, 0) = some {1}
    rw [propagateMove_apply_peer P hpeer00 0, hP00]
    congr 1
  have hnotpeer30 : ((3 : Fin (3 ^ 2)), (0 : Fin (3 ^ 2))) ∉ getAffectedCells (0, 1) := by
    rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff]
    rintro ⟨_, hr | hc | ⟨hbr, _⟩⟩
    · simp at hr
    · simp at hc
    · simp at hbr
  have hP'30 : P' (3, 0) = some {0} := by
    change propagateMove P (0, 1) 0 (3, 0) = some {0}
    rw [propagateMove_apply_nonpeer P (by decide) hnotpeer30 0, hP30]
  have hndP' : NoDeadEnd P' := by
    intro q hq
    rw [hdomP'] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · rw [possSet_eq_of_some hP'00]; decide
    · rw [possSet_eq_of_some hP'30]; decide
  have hcostP : totalCost P = 161 / 2 := by
    unfold totalCost pathCost heuristicEstimate
    rw [hdomP]
    have hcard : ({((0 : Fin (3 ^ 2)), (0 : Fin (3 ^ 2))), (0, 1), (3, 0)} : Finset Cell).card =
        3 := by decide
    rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [possSet_eq_of_some hP00, possSet_eq_of_some hP01, possSet_eq_of_some hP30]
    have h2 : ({(0 : Digit), 1} : Finset Digit).card = 2 := by decide
    have h1a : ({(0 : Digit)} : Finset Digit).card = 1 := by decide
    rw [h2, h1a]
    norm_num
  have hcostP' : totalCost P' = 81 := by
    rw [totalCost_eq_81_iff hndP']
    intro q hq
    rw [hdomP'] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · rw [possSet_eq_of_some hP'00]; decide
    · rw [possSet_eq_of_some hP'30]; decide
  have hcostLt : totalCost P < totalCost P' :=
    totalCost_lt_propagateMove_of_peer_elim hP01 (by simp) hndP' hpeer00 hP00 (by simp)
  have hstepsG : solveWithHeuristicsSteps lcvValueOrder G < solveSteps G :=
    (solvableBranchGrid_separation lcvValueOrder isSoundValueOrder_lcv isCompleteValueOrder_lcv
      isNodupValueOrder_lcv).2.2.2.2
  exact ⟨G, M, P, P', hValid, hinv, hndP, hndP', hSol, hclue, hcostP, hcostP', hcostLt, hstepsG⟩

end Papers.arxiv_2507_09708
